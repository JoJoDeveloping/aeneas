/-
  Wave-3B Soundness of `ReorgOneWithEnv.splitPendingMutBorrow` &
  `ReorgOneWithEnv.splitPendingMutBorrowMulti` (`Aeneas.IrisWP.ReorgSoundSplitPending`, Module `M50`).

  Pre-staged for Barrier `B3a` (`OwnState.olean`) promotion into
  `Proofs/Aeneas/IrisWP/ReorgSoundSplitPending.lean` (building on
  `Proofs/Aeneas/IrisWP/ReorgSoundSplitPendingCore.lean`):
  - **Section 1 (`PureSplitPendingHelpers` & `SplitPendingB3aHooks`)**:
      `OwnValShrOnly_splitPendingByTy_absF` / `OwnValShrOnly_splitPendingByTyDag_multiF`
      shared-loan fraction conservation (zero `OwnValLoanFrac` / `v_in_llbc` / `ownRel` duplication),
      plus modular `SplitPendingB3aHooks` isolating `B3a` hooks.
  - **Section 2 (`ReorgOneWithEnv_splitPendingMutBorrow_sound`)**:
      Uniform `LUpd1` ghost-step soundness of `ReorgOneWithEnv.splitPendingMutBorrow`.
  - **Section 3 (`ReorgOneWithEnv_splitPendingMutBorrowMulti_sound` & Dispatcher)**:
      Uniform `LUpd1` ghost-step soundness of `ReorgOneWithEnv.splitPendingMutBorrowMulti`
      and combined `ReorgOneWithEnv_splitPending_sound{_ext}` dispatchers.
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStateDagSplitPending
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.ReorgSoundSplitPendingCore
import Proofs.Aeneas.IrisWP.ReorgSoundSplitPendingFrac
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.ReorgWF

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section PureSplitPendingHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_findAbs?_mem {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A ∈ Ω.abs := by
  dsimp only [SymState.findAbs?] at h; exact List.mem_of_find?_eq_some h

private theorem sp_findAbs?_map_preserve {xs : List RegionAbs} {f : RegionAbs → RegionAbs}
    (hf : ∀ B, (f B).id = B.id) (aid : AbsId) :
    (xs.map f).find? (fun B => B.id == aid) = (xs.find? (fun B => B.id == aid)).map f := by
  induction xs with
  | nil => rfl
  | cons B Bs ih => simp only [List.map_cons, List.find?_cons, hf B]; cases B.id == aid <;> simp [ih]

private theorem sp_updateAbsEntries_find_ne {Ω : SymState} {aid bid : AbsId}
    {es' : List AbsProjEntry} (hne : bid ≠ aid) :
    (Ω.updateAbsEntries aid es').findAbs? bid = Ω.findAbs? bid := by
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries]
  rw [sp_findAbs?_map_preserve (fun B => by split <;> rfl)]
  cases hf : Ω.abs.find? (fun B => B.id == bid) with
  | none => rfl
  | some B =>
    have hBid : B.id = bid := os_findAbs?_id (by simpa [SymState.findAbs?] using hf)
    have hneq : (B.id == aid) = false := beq_false_of_ne (hBid ▸ hne)
    dsimp only [Option.map]; rw [hneq]; rfl

private theorem sp_updateAbsEntries_find_self {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    {es' : List AbsProjEntry} (hfa : Ω.findAbs? aid = some A) :
    (Ω.updateAbsEntries aid es').findAbs? aid = some { A with entries := es' } := by
  have hAid : A.id = aid := os_findAbs?_id hfa
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries] at hfa ⊢
  rw [sp_findAbs?_map_preserve (fun B => by split <;> rfl), hfa]
  simp [hAid]

private theorem sp_zip_pipes_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (fss : List (List AbsEntryFrac)), fss.length = ts.length →
      let pipes := (ts.zip fss).map fun p => (p.1.pipeId, (splitPendingByTyDag p.1.R_reg v_inner ty_in).2, p.2)
      pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
        (pipes.map fun p => absEntriesShrFracSum owns' L' p.2.1 p.2.2 ℓ₀).sum =
        ovsTargetsFracSum owns' L' (fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2) ts fss ℓ₀) ∧
      ((∀ fs ∈ fss, ∀ f ∈ fs, f ≠ .parked) → ∀ p ∈ pipes, ∀ f ∈ p.2.2, f ≠ .parked) ∧
      (([∗list] p ∈ ts.zip fss, InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ⊢@{IProp GF}
        ([∗list] p ∈ pipes, InterpAbsEntriesF env L Γ Γ_symB S γt p.2.1 p.2.2))
  | [], [], _ => by
      refine ⟨rfl, fun _ _ _ => rfl, (fun _ _ hp => by cases hp), ?_⟩
      iintro _; simp only [List.zip_nil_left, List.map_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | _ :: _, [], hl | [], _ :: _, hl => by simp at hl
  | t :: ts, fs :: fss, hl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    have ⟨hfst, hsum, hnp, Hsep⟩ := sp_zip_pipes_aux env L Γ Γ_symB S γt v_inner ty_in ts fss hl
    refine ⟨by simpa [List.zip_cons_cons] using hfst, fun owns' L' ℓ₀ => ?_, fun hnp_all p hp => ?_, ?_⟩
    · simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum ⊢; congr 1; exact hsum owns' L' ℓ₀
    · simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact hnp_all fs (.head _)
      · exact hnp (fun g hg => hnp_all g (.tail _ hg)) p htl
    · simp only [List.zip_cons_cons, List.map_cons]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H1, H2⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; ihave H2' := Hsep $$ H2; iframe H1 H2'

private theorem sp_zip_mem_find? (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (fss : List (List AbsEntryFrac)), (ts.map SplitPendingTarget.pipeId).Nodup →
      ∀ t ∈ ts, ∀ fs_p, (t, fs_p) ∈ ts.zip fss → ((ts.zip fss).find? (fun q => q.1 == t)).elim [] Prod.snd = fs_p
  | [], _, _, _, ht, _, _ => by cases ht
  | _ :: _, [], _, _, _, _, hm => by simp at hm
  | x :: xs, fs :: fss, hnd, t, ht, fs_p, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.zip_cons_cons, List.mem_cons, List.find?_cons] at hm ⊢
    rcases hm with h_eq | h_tl
    · cases h_eq; simp
    · have hne_x : (x == t) = false := beq_false_of_ne fun h => by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨x, (List.mem_cons.mp ht).resolve_left (fun _ =>
          hnd.1 (List.mem_map.mpr ⟨x, (List.of_mem_zip h_tl).1, rfl⟩)), rfl⟩)
      simp only [hne_x]; exact sp_zip_mem_find? v_inner ty_in xs fss hnd.2 t
        ((List.mem_cons.mp ht).resolve_left (fun he => by subst he; simp at hne_x)) fs_p h_tl

private theorem sp_zip_mem_exists {α β : Type} :
    ∀ {xs : List α} {ys : List β} {x : α}, ys.length = xs.length → x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, hx => by
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ⟨_, .head _⟩
    · obtain ⟨y, hy⟩ := sp_zip_mem_exists (Nat.succ.inj hl) htl; exact ⟨y, .tail _ hy⟩

private theorem sp_targets_find_uniq :
    ∀ {ts : List SplitPendingTarget} {t : SplitPendingTarget},
      (ts.map SplitPendingTarget.pipeId).Nodup → t ∈ ts →
      ts.find? (fun t' => t'.pipeId == t.pipeId) = some t
  | [], _, _, ht => by cases ht
  | x :: xs, t, hnd, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.find?_cons]
    rcases List.mem_cons.mp ht with rfl | htl
    · simp
    · have hne_x : x.pipeId ≠ t.pipeId := fun he => hnd.1 (List.mem_map.mpr ⟨t, htl, he.symm⟩)
      simp only [beq_false_of_ne hne_x]; exact sp_targets_find_uniq hnd.2 htl


/- Modular Phase-2 `B3a` integration interface isolating cross-companion hooks (`[P1-RSP-1..3]`, `[P1.6]`, `[P1-XM-1]`):
    - Concretizes `P_pin` to `NestedInnerAddrPins` and passes `EvalSymVal`, `splitPendingArgOK{Dag}`,
      and concrete lengths into `relaySingle` / `relayMulti` (`[P1-RSP-1]`).
    - Replaces `OwnValLoanFrac ... v_in_llbc` in `detachMutBorrowHole` with linear shared-only
      `SplitPendingValShrOnly` (`[P1-RSP-2]`, eliminating value-ownership duplication).
    - Couples `(outerEs, pipes, ts)` directly to `h_bor` + `splitPendingByTy{,Dag}` inside
      `finishSplitPending` without `AbsBorrowMutPlain` (`[P1-RSP-2]`).
    - Includes `.symB` shared-loan fraction conservation (`valSymBShrFracSum`) in
      `detachMutBorrowHole` & `finishSplitPending` (`[P1-RSP-3]`).
    - Updates `CharonStateInterpBody` to Phase-2 (20 conjuncts, no `SplitPendingWireExact`,
      no stale `innerSnap?`, `[P1-XM-1]`, `[P1-B24-RSSP-3]`). -/

/-- Structural occurrence of a nested `.borrowMut ℓ_in _` of pointee type `ty'`
    along the recursive traversal of `splitPendingByTy{,Dag}`. -/
inductive SpNestedBorrowMutAt (ℓ_in : LLBC.Loan) (ty' : SymTy) : SymVal → SymTy → Prop where
  | here {ρ w_in} :
    SpNestedBorrowMutAt ℓ_in ty' (.borrowMut ℓ_in w_in) (.ref ρ ty' .Mut)
  | borrowMut {ρ ℓ₀ w_in ty₀} :
    SpNestedBorrowMutAt ℓ_in ty' w_in ty₀ →
    SpNestedBorrowMutAt ℓ_in ty' (.borrowMut ℓ₀ w_in) (.ref ρ ty₀ .Mut)
  | box {w_in ty₀} :
    SpNestedBorrowMutAt ℓ_in ty' w_in ty₀ →
    SpNestedBorrowMutAt ℓ_in ty' (.box w_in) (.box ty₀)
  | tuple {vs ts vᵢ tᵢ} :
    (vᵢ, tᵢ) ∈ vs.zip ts →
    SpNestedBorrowMutAt ℓ_in ty' vᵢ tᵢ →
    SpNestedBorrowMutAt ℓ_in ty' (.tuple vs) (.tuple ts)
  | array {et es len eᵢ ty₀} :
    eᵢ ∈ es →
    SpNestedBorrowMutAt ℓ_in ty' eᵢ ty₀ →
    SpNestedBorrowMutAt ℓ_in ty' (.array et es) (.array ty₀ len)
  | slice {et es eᵢ ty₀} :
    eᵢ ∈ es →
    SpNestedBorrowMutAt ℓ_in ty' eᵢ ty₀ →
    SpNestedBorrowMutAt ℓ_in ty' (.slice et es) (.slice ty₀)

/-- Pure compatibility of every nested `.borrowMut ℓ_in _` inside `(v_inner, ty_in)`
    against `Ω`'s `.loanMut` occurrences and `U`-pinned slice lengths. -/
def SpInnerBorrowMutCoherent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat) (Ω : SymState)
    (v_inner : SymVal) (ty_in : SymTy) : Prop :=
  ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in →
    (∀ e_sl, ovsStripPatternsCore ty' = .slice e_sl → U (L ℓ_in) = none ∨
      ∃ len, U (L ℓ_in) = some len ∧
        ∀ H_elem, sc.env.resolve? e_sl = some H_elem →
          (_root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat len)).Wf T pc.env.prog) ∧
    (∀ ty, hasLoanMutAt Ω ℓ_in ty →
      (ty'.eqUpToRegions ty = true ∧ ty'.eraseSlotTy = ty.eraseSlotTy) ∨
      (∃ e₁ e₂ len, ty' = .slice e₁ ∧ ty = .array e₂ len ∧
        e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧ U (L ℓ_in) = some len))

def SpDetachFracCond
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) (Ω₁ : SymState)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (F_bor : BorShrFracMap) (v_inner : SymVal) : Prop :=
  (∀ ℓ_phys,
    valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner +
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (F_loc' p.1) ℓ_phys v).sum +
    (Ω₁.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' p.1) ℓ_phys p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_phys v).sum +
    (Ω.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_phys p.2).sum) ∧
  (∀ ℓ_sym,
    valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner +
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
    (Ω₁.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
    (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum) ∧
  (∀ ℓ_phys,
    valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v_inner +
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
    (Ω₁.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
    (Ω.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum) ∧
  (∀ ℓ_sym,
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
    (Ω₁.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
    (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum)

def SpFinishFracCond
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) (Ω₁ : SymState)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (F_bor : BorShrFracMap) (v_inner : SymVal)
    (outerEs : List AbsProjEntry) (fs_out : List AbsEntryFrac)
    (pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)) : Prop :=
  (∀ ℓ_phys,
    valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner +
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (F_loc' p.1) ℓ_phys v).sum +
    (Ω₁.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' p.1) ℓ_phys p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_phys v).sum +
    (Ω.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_phys p.2).sum) ∧
  (∀ ℓ_sym,
    valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner +
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
    (Ω₁.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
    (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum) ∧
  (∀ ℓ_phys,
    valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v_inner +
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
    (Ω₁.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
    (Ω.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum) ∧
  (∀ ℓ_phys,
    valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner =
      absEntriesShrFracSum wit.S.ownsSnapFn wit.L outerEs fs_out ℓ_phys +
        (pipes.map fun p => absEntriesShrFracSum wit.S.ownsSnapFn wit.L p.2.1 p.2.2 ℓ_phys).sum) ∧
  (∀ ℓ_sym,
    valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner =
      absEntriesShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id outerEs fs_out ℓ_sym +
        (pipes.map fun p => absEntriesShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id p.2.1 p.2.2 ℓ_sym).sum) ∧
  (∀ ℓ_sym,
    (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
    (Ω₁.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
    (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum)

set_option linter.unusedVariables false in
structure SplitPendingB3aHooks {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) where
  SideWit :
    ∀ (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx),
      CharonStateWit sc γt Ω env_exec → Type 2
  sideAnonApp? :
    ∀ {γt Ω env_exec wit}, SideWit γt Ω env_exec wit → (LLBC.Unnamed → Option TyApp)
  sidePlacePin :
    ∀ {γt Ω env_exec wit}, SideWit γt Ω env_exec wit → (BackSlotKey → List MrPlace)
  SideRest :
    ∀ {γt Ω env_exec wit}, SideWit γt Ω env_exec wit → IProp GF
  DetachRelay :
    ∀ {γt Ω env_exec wit}, SideWit γt Ω env_exec wit → LLBC.Loan → SymTy → SymVal → IProp GF
  unfoldB3aSidecar :
    ∀ (extPin₁ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω : SymState) (env_exec : SymExecEnv sc.ctx),
      CharonStateInterp sc γt γf fr Ω env_exec extPin₁ ⊢@{IProp GF}
        ∃ (wit : CharonStateWit sc γt Ω env_exec) (sw : SideWit γt Ω env_exec wit),
          ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
            SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
              Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
            ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
            CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
            AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
            UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
            SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
            (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
            wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
            wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
              (some wit.callShrBag.addrPins) ∧
            CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
            CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
            extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
          sc.sglob.inv ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
          OwnAnonPolyVals sc.env γt wit.anonTy? (sideAnonApp? sw) wit.llbcAnon Ω ∗
          AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? (sidePlacePin sw) Ω env_exec (sideAnonApp? sw) wit.llbcAnon ∗
          BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
          InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
          InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
          wit.callShrBag.inv ∗
          wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
          ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
          LoanPlaceBounds T wit.loanTy? ∗
          CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ∗
          SideRest sw
  detachMutBorrowHole :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (sw : SideWit γt Ω env_exec wit)
      (outerId : AbsId) (idx : Nat)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal)
      (ts : List SplitPendingTarget)
      (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hborTy : ty_in.hasBorrows = true)
      (hvalid : v_inner.canSplitPendingMut = true)
      (hnoBdp : boxDerefPtrPlacesInVal v_inner = [])
      (hnoBoxDeref : ∀ bp ∈ Ω.allBoxDerefPtrPlaces, ∀ hb inner,
        ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) → ¬ ∃ C_tail, hb = h_bor.comp C_tail)
      (htargets_nd : (ts.map SplitPendingTarget.pipeId).Nodup)
      (htargets_disj : ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (htargets_reg : ∀ t ∈ ts, t.R_reg.Nodup ∧ .erased ∉ t.R_reg)
      (hsplitOK : splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true ∨
        splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
      (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
      (hwire : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
      (huns : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
      (hmut : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
      (hcount_pipes : ∀ t ∈ ts, ∀ r ∈ t.R_reg,
        Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
      (hpipe_regs : ∀ t ∈ ts, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents),
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
      OwnAnonPolyVals sc.env γt wit.anonTy? (sideAnonApp? sw) wit.llbcAnon Ω -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? (sidePlacePin sw) Ω env_exec (sideAnonApp? sw) wit.llbcAnon -∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω -∗
      wit.callShrBag.inv -∗
      LoanPlaceBounds T wit.loanTy? -∗
      wit.ectx.spWireInv -∗
      SideRest sw -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (a : sc.ctx.carrier ty_in) (F_bor : BorShrFracMap)
           (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
           (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
           (anonApp?' : LLBC.Unnamed → Option TyApp),
          ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a ∧
            SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a ∧
            SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in ∧
            SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in ∧
            SpDetachFracCond wit Ω₁ F_loc' F_anon' F_bor v_inner ∧
            (∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)⌝ ∗
          LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a ∗
          SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_bor v_inner ty_in ∗
          DetachRelay sw ℓ ty_in v_inner ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₁ ∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω₁ ∗
          OwnAnonPolyVals sc.env γt wit.anonTy? anonApp?' llbcAnon' Ω₁ ∗
          AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? (sidePlacePin sw) Ω₁ env_exec anonApp?' llbcAnon' ∗
          BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁ ∗
          wit.callShrBag.inv ∗
          (dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in)).spWireInv ∗
          SideRest sw)
  relaySingle :
    ∀ (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (sw : SideWit γt Ω env_exec wit)
      (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal) (R_reg : List RegionVar)
      (a : sc.ctx.carrier ty_in) (outerEs : List AbsProjEntry) (fs_outer fs_pipe : List AbsEntryFrac)
      (hR_nd : R_reg.Nodup) (hR_ne : .erased ∉ R_reg) (hcan : v_inner.canSplitPendingMut = true)
      (hok : splitPendingArgOK R_reg v_inner ty_in = true)
      (hve : valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs)
      (heval : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a)
      (hrel : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a)
      (hlen_out : outerEs.length = fs_outer.length)
      (hlen_pipe : (splitPendingByTy R_reg v_inner ty_in).2.length = fs_pipe.length)
      (hnil_out : outerEs.flatMap absOutKeysOfEntry = []),
      DetachRelay sw ℓ ty_in v_inner -∗
      (∃ (P_outer P_pipe : IProp GF), P_outer ∗ P_pipe ∗
        ⌜(∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_outer -∗ |={⊤}=>
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (outerEs.flatMap absOutKeysOfEntry)
              (if (splitPendingByTy R_reg v_inner ty_in).1.hasBorrows then (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out else m_out))) ∧
          (∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_pipe -∗
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in) m_out -∗
            |={⊤}=> InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
              (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out) (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe))⌝)
  relayMulti :
    ∀ (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (sw : SideWit γt Ω env_exec wit)
      (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal) (targets : List SplitPendingTarget)
      (a : sc.ctx.carrier ty_in) (outerEs : List AbsProjEntry)
      (fs_outer : List AbsEntryFrac) (fs_t_of : SplitPendingTarget → List AbsEntryFrac)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (htargets_reg : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg)
      (hcan : v_inner.canSplitPendingMut = true)
      (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
      (htargetNoOverlap : ∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true)
      (hve : valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs)
      (heval : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a)
      (hrel : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a)
      (hlen_out : outerEs.length = fs_outer.length)
      (hlen_pipes : ∀ t ∈ targets, (splitPendingByTyDag t.R_reg v_inner ty_in).2.length = (fs_t_of t).length)
      (hnil_out : outerEs.flatMap absOutKeysOfEntry = []),
      DetachRelay sw ℓ ty_in v_inner -∗
      (∃ (P_outer : IProp GF) (P_target : SplitPendingTarget → IProp GF), P_outer ∗ ([∗list] t ∈ targets, P_target t) ∗
        ⌜(∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_outer -∗ |={⊤}=>
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (outerEs.flatMap absOutKeysOfEntry)
              (if (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1.hasBorrows then
                (splitPendingOuterMap sc.ctx (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in a).union m_out
              else m_out))) ∧
          (∀ t ∈ targets, ∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_target t -∗
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in) m_out -∗
            |={⊤}=> InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
              (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in m_out)
              (splitPendingByTyDag t.R_reg v_inner ty_in).2 (fs_t_of t)))⌝)
  finishSplitPending :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
      {Ω Ω₁ Ω_fin : SymState} {env_exec env_fin : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
      (sw : SideWit γt Ω env_exec wit)
      {h_bor : SymHole}
      {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
      {F_abs' : AbsId → List AbsEntryFrac} {F_bor : BorShrFracMap}
      {llbcLoc' : LocalId → LLBCVal} {llbcAnon' : LLBC.Unnamed → LLBCVal}
      {anonApp?' : LLBC.Unnamed → Option TyApp}
      {ectx' : EdgeResCtx sc.ctx GF} {outerId : AbsId} {idx : Nat}
      {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
      {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
      {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)} {ts : List SplitPendingTarget}
      (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin)
      (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
      (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans) (henv_vals : env_fin.vals = env_exec.vals)
      (henv_orig : env_fin.innerOrigin = env_exec.innerOrigin)
      (hloans_sub : ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans)
      (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty')
      (hbor_Ω : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
      (hborTy : ty_in.hasBorrows = true)
      (hvalid : v_inner.canSplitPendingMut = true)
      (hnoloan_vin : v_inner.hasLoans = false)
      (hsb_orig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in)
      (hsplit_coupled :
        (∃ pipeId R_reg fs_pipe,
          splitPendingArgOK R_reg v_inner ty_in = true ∧ R_reg.Nodup ∧ .erased ∉ R_reg ∧
          valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs ∧
          pipes = [(pipeId, (splitPendingByTy R_reg v_inner ty_in).2, fs_pipe)] ∧
          ts = [{ pipeId := pipeId, R_reg := R_reg }]) ∨
        (ts ≠ [] ∧ (ts.map SplitPendingTarget.pipeId).Nodup ∧
          ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) ∧ (∀ t ∈ ts, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) ∧
          splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true ∧
          valToAbsEntries? (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs ∧
          pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
          ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (splitPendingByTyDag t.R_reg v_inner ty_in).2))
      (hfrac : SpFinishFracCond wit Ω₁ F_loc' F_anon' F_bor v_inner outerEs fs_out pipes)
      (hnoPark_out : ∀ f ∈ fs_out, f ≠ .parked)
      (hnoPark_pipes : ∀ p ∈ pipes, ∀ f ∈ p.2.2, f ≠ .parked)
      (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
      (hcount_pipes : ∀ t ∈ ts, ∀ r ∈ t.R_reg,
        Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
      (hpipe_regs : ∀ t ∈ ts, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents)
      (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
        ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ ts.flatMap SplitPendingTarget.R_reg)
      (hvo_no_out : outerEs.flatMap absOutKeysOfEntry = [])
      (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
      (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
      (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
      (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
        Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
      (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
        Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
      (hF_outer : F_abs' outerId = (wit.F_abs outerId).take idx ++ fs_out ++ (wit.F_abs outerId).drop (idx + 1))
      (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = wit.F_abs p.1 ++ p.2.2)
      (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = wit.F_abs bid)
      (hectx' : ectx' = dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in))
      (hanonApp_sub : ∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)
      (hExtPin : extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω_fin wit.L wit.S wit.slotRes wit.U wit.edges ectx' F_abs' wit.shrReqs wit.extShrRetired),
      ⊢@{IProp GF} iprop(InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out -∗
      ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) -∗
      symValErasedComplBag sc.env.krate wit.L wit.S γt wit.Γ_symB v_inner -∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U ectx' wit.edges F_abs' Ω_fin env_fin -∗
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
      wit.callShrBag.inv -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
      ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
      LoanPlaceBounds T wit.loanTy? -∗
      CharonExtRetInv wit.callShrBag.relays wit.extShrRetired ectx' -∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω_fin -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω_fin -∗
      OwnAnonPolyVals sc.env γt wit.anonTy? anonApp?' llbcAnon' Ω₁ -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? (sidePlacePin sw) Ω₁ env_exec anonApp?' llbcAnon' -∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω_fin -∗
      sc.sglob.inv -∗
      SideRest sw -∗
      ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
        CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
        AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
        UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
        SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
        (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
        wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
        wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
          (some wit.callShrBag.addrPins) ∧
        CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
        CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ -∗
      |={⊤}=> CharonStateInterp sc γt γf fr Ω_fin env_fin extPin₂)
  mutLoanCoherentFin :
    ∀ {γt : LLBCThreadId} {Ω Ω_fin : SymState} {env_exec : SymExecEnv sc.ctx}
      (wit : CharonStateWit sc γt Ω env_exec) {v_inner : SymVal} {ty_in : SymTy},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      StateWF krate sc.opaqueAdts sc.ext Ω_fin →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in →
      (∀ B ∈ Ω_fin.abs, ∀ e₁ ∈ B.entries, ∀ ℓ₀ v₀, e₁ = .borrowMut ℓ₀ v₀ → v₀.hasNoLoansOrBorrows = true →
        (∃ C ∈ Ω.abs, e₁ ∈ C.entries) ∨
        (∃ ℓ_in ty', e₁ = .borrowMut ℓ_in (.ignored ty') ∧ SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in)) →
      (∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty') →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω_fin

private theorem sp_mem_zip_of_attach_zip {vs : List SymVal} {ts : List SymTy}
    {x : SymVal} (hx : x ∈ vs) {y : SymTy}
    (hzip : (⟨x, hx⟩, y) ∈ vs.attach.zip ts) : (x, y) ∈ vs.zip ts := by
  induction vs generalizing ts with
  | nil => cases hx
  | cons v_hd vs' ih =>
    cases ts with
    | nil => simp at hzip
    | cons b bs =>
      simp only [List.attach_cons, List.zip_cons_cons, List.mem_cons, List.zip_map_left, List.mem_map] at hzip
      rcases hzip with heq | ⟨⟨⟨x', hx'⟩, y'⟩, hy, heq⟩
      · cases heq; exact .head _
      · cases heq; exact .tail _ (ih hx' hy)

private theorem sp_pipeEntries_borrowMut_nested (isDag : Bool) (R : List RegionVar) :
    ∀ (v : SymVal) (ty : SymTy) {ℓ₀ : LLBC.Loan} {v₀ : SymVal},
      AbsProjEntry.borrowMut ℓ₀ v₀ ∈
        (if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2) →
      ∃ ty', v₀ = .ignored ty' ∧ SpNestedBorrowMutAt ℓ₀ ty' v ty
  | .bool _, ty, _, _, h | .int _ _, ty, _, _, h | .char _, ty, _, _, h
  | .fnDef _, ty, _, _, h | .boxDerefPtr _ _, ty, _, _, h | .bot _, ty, _, _, h
  | .loanMut _ _, ty, _, _, h | .loanShr _ _, ty, _, _, h | .borrowRes _ _, ty, _, _, h
  | .borrowFake _, ty, _, _, h | .sym _ _, ty, _, _, h | .ignored _, ty, _, _, h
  | .variant _ _ _ _, ty, _, _, h => by
    cases ty <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
  | .borrowShr _ _, ty, _, _, h => by
    cases ty with
    | ref _ _ rk =>
      cases rk <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h <;> split at h <;> simp at h
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
  | .symB _ _, _, _, _, h => by
    cases isDag
    · simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [splitPendingByTy.eq_def] at h; dsimp only at h
      split at h <;> simp at h
    · simp only [↓reduceIte] at h; rw [splitPendingByTyDag.eq_def] at h; dsimp only at h
      split at h <;> simp at h
  | .box w, ty, ℓ₀, v₀, h => by
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested isDag R w ty'
        (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using h)
      exact ⟨ty₁, rfl, .box hsp⟩
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
  | .borrowMut ℓ_in w, ty, ℓ₀, v₀, h => by
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
      | Mut =>
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ_in w) := by simp_wf; omega
        cases isDag
        · simp only [Bool.false_eq_true, ↓reduceIte, splitPendingByTy] at h
          split at h
          · simp only [List.mem_singleton, AbsProjEntry.borrowMut.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ⟨ty', rfl, .here⟩
          · obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested false R w ty' h
            exact ⟨ty₁, rfl, .borrowMut hsp⟩
        · simp only [↓reduceIte, splitPendingByTyDag] at h
          split at h
          · rcases List.mem_cons.mp h with heq | htl
            · cases heq; exact ⟨ty', rfl, .here⟩
            · obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested true R w ty' htl
              exact ⟨ty₁, rfl, .borrowMut hsp⟩
          · obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested true R w ty' h
            exact ⟨ty₁, rfl, .borrowMut hsp⟩
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
  | .tuple vs, ty, ℓ₀, v₀, h => by
    cases ty with
    | tuple ts =>
      cases isDag
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [splitPendingByTy.eq_def] at h; dsimp only at h
        rw [List.map_map] at h; simp only [List.mem_flatten, List.mem_map, Function.comp_def] at h
        rcases h with ⟨_, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hzip, rfl⟩, h'⟩
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested false R vᵢ tᵢ h'
        exact ⟨ty₁, rfl, .tuple (sp_mem_zip_of_attach_zip hv hzip) hsp⟩
      · simp only [↓reduceIte] at h; rw [splitPendingByTyDag.eq_def] at h; dsimp only at h
        rw [List.map_map] at h; simp only [List.mem_flatten, List.mem_map, Function.comp_def] at h
        rcases h with ⟨_, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hzip, rfl⟩, h'⟩
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested true R vᵢ tᵢ h'
        exact ⟨ty₁, rfl, .tuple (sp_mem_zip_of_attach_zip hv hzip) hsp⟩
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
  | .array et es, ty, ℓ₀, v₀, h => by
    cases ty with
    | array ty' len =>
      cases isDag
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [splitPendingByTy.eq_def] at h; dsimp only at h
        rw [List.map_map] at h; simp only [List.mem_flatten, List.mem_map, Function.comp_def] at h
        rcases h with ⟨_, ⟨⟨vᵢ, hv⟩, hmem, rfl⟩, h'⟩
        have : sizeOf vᵢ < sizeOf (SymVal.array et es) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested false R vᵢ ty' h'
        exact ⟨ty₁, rfl, .array hv hsp⟩
      · simp only [↓reduceIte] at h; rw [splitPendingByTyDag.eq_def] at h; dsimp only at h
        rw [List.map_map] at h; simp only [List.mem_flatten, List.mem_map, Function.comp_def] at h
        rcases h with ⟨_, ⟨⟨vᵢ, hv⟩, hmem, rfl⟩, h'⟩
        have : sizeOf vᵢ < sizeOf (SymVal.array et es) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested true R vᵢ ty' h'
        exact ⟨ty₁, rfl, .array hv hsp⟩
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
  | .slice et es, ty, ℓ₀, v₀, h => by
    cases ty with
    | slice ty' =>
      cases isDag
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [splitPendingByTy.eq_def] at h; dsimp only at h
        rw [List.map_map] at h; simp only [List.mem_flatten, List.mem_map, Function.comp_def] at h
        rcases h with ⟨_, ⟨⟨vᵢ, hv⟩, hmem, rfl⟩, h'⟩
        have : sizeOf vᵢ < sizeOf (SymVal.slice et es) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested false R vᵢ ty' h'
        exact ⟨ty₁, rfl, .slice hv hsp⟩
      · simp only [↓reduceIte] at h; rw [splitPendingByTyDag.eq_def] at h; dsimp only at h
        rw [List.map_map] at h; simp only [List.mem_flatten, List.mem_map, Function.comp_def] at h
        rcases h with ⟨_, ⟨⟨vᵢ, hv⟩, hmem, rfl⟩, h'⟩
        have : sizeOf vᵢ < sizeOf (SymVal.slice et es) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        obtain ⟨ty₁, rfl, hsp⟩ := sp_pipeEntries_borrowMut_nested true R vᵢ ty' h'
        exact ⟨ty₁, rfl, .slice hv hsp⟩
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
termination_by v => sizeOf v

private theorem sp_outer_no_borrowMut_of_splitOK (isDag : Bool) (R : List RegionVar) :
    ∀ (v : SymVal) (ty : SymTy) {outerEs : List AbsProjEntry},
      (if isDag then splitPendingArgOKDag R v ty else splitPendingArgOK R v ty) = true →
      valToAbsEntries? (if isDag then (splitPendingByTyDag R v ty).1 else (splitPendingByTy R v ty).1) = some outerEs →
      ∀ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∉ outerEs
  | .bool _, _, _, _, hve, ℓ₀, v₀, hm => by
    cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> subst hve <;> cases hm
  | .int _ _, _, _, _, hve, ℓ₀, v₀, hm | .char _, _, _, _, hve, ℓ₀, v₀, hm
  | .fnDef _, _, _, _, hve, ℓ₀, v₀, hm => by
    cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> subst hve <;> cases hm
  | .boxDerefPtr _ _, ty, _, hok, _, _, _, _ | .bot _, ty, _, hok, _, _, _, _
  | .loanShr _ _, ty, _, hok, _, _, _, _ | .borrowRes _ _, ty, _, hok, _, _, _, _
  | .borrowFake _, ty, _, hok, _, _, _, _ | .ignored _, ty, _, hok, _, _, _, _
  | .variant _ _ _ _, ty, _, hok, _, _, _, _ => by
    cases ty <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | .sym _ _, _, _, _, hve, _, _, hm => by
    cases isDag
    · simp only [Bool.false_eq_true, ↓reduceIte] at hve; rw [splitPendingByTy.eq_def] at hve; dsimp only at hve
      rw [valToAbsEntries?.eq_def] at hve; simp only [Option.some.injEq] at hve; subst hve; cases hm
    · simp only [↓reduceIte] at hve; rw [splitPendingByTyDag.eq_def] at hve; dsimp only at hve
      rw [valToAbsEntries?.eq_def] at hve; simp only [Option.some.injEq] at hve; subst hve; cases hm
  | .loanMut _ _, _, _, _, hve, _, _, hm => by
    cases isDag
    · simp only [Bool.false_eq_true, ↓reduceIte] at hve; rw [splitPendingByTy.eq_def] at hve; dsimp only at hve
      rw [valToAbsEntries?.eq_def] at hve; simp only [Option.some.injEq] at hve; subst hve; simp at hm
    · simp only [↓reduceIte] at hve; rw [splitPendingByTyDag.eq_def] at hve; dsimp only at hve
      rw [valToAbsEntries?.eq_def] at hve; simp only [Option.some.injEq] at hve; subst hve; simp at hm
  | .borrowShr _ _, ty, _, hok, hve, _, _, hm => by
    cases ty with
    | ref _ _ rk =>
      cases rk <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      · simp [splitPendingByTy, hok.1.1, valToAbsEntries?] at hve; subst hve; cases hm
      · simp [splitPendingByTyDag, hok.1.1, valToAbsEntries?] at hve; subst hve; cases hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | .symB _ _, _, _, _, hve, _, _, hm => by
    cases isDag
    · simp only [Bool.false_eq_true, ↓reduceIte] at hve; rw [splitPendingByTy.eq_def] at hve; dsimp only at hve
      split at hve
      · simp [valToAbsEntries?] at hve; subst hve; cases hm
      · rw [valToAbsEntries?.eq_def] at hve; dsimp only at hve; split at hve <;> (cases hve; simp at hm)
    · simp only [↓reduceIte] at hve; rw [splitPendingByTyDag.eq_def] at hve; dsimp only at hve
      split at hve
      · simp [valToAbsEntries?] at hve; subst hve; cases hm
      · rw [valToAbsEntries?.eq_def] at hve; dsimp only at hve; split at hve <;> (cases hve; simp at hm)
  | .box w, ty, outerEs, hok, hve, ℓ₀, v₀, hm => by
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      exact sp_outer_no_borrowMut_of_splitOK isDag R w ty'
        (by cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok)
        (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] using hve) ℓ₀ v₀ hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | .borrowMut ℓ_b w, ty, outerEs, hok, hve, ℓ₀, v₀, hm => by
    cases ty with
    | ref _ ty' rk =>
      cases rk with
      | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | Mut =>
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ_b w) := by simp_wf; omega
        cases isDag
        · simp only [Bool.false_eq_true, ↓reduceIte, splitPendingArgOK, Bool.and_eq_true] at hok
          simp only [Bool.false_eq_true, ↓reduceIte, splitPendingByTy, hok.1.1, ↓reduceIte] at hve
          exact sp_outer_no_borrowMut_of_splitOK false R w ty' hok.2 hve ℓ₀ v₀ hm
        · simp only [↓reduceIte, splitPendingArgOKDag, Bool.and_eq_true] at hok
          simp only [↓reduceIte, splitPendingByTyDag, hok.1.1, ↓reduceIte] at hve
          exact sp_outer_no_borrowMut_of_splitOK true R w ty' hok.2 hve ℓ₀ v₀ hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | .tuple vs, ty, outerEs, hok, hve, ℓ₀, v₀, hm => by
    cases ty with
    | tuple ts =>
      have aux : ∀ (xs : List ({x // x ∈ vs} × SymTy)) (es : List AbsProjEntry),
          (∀ p ∈ xs, (if isDag then splitPendingArgOKDag R p.1.1 p.2 else splitPendingArgOK R p.1.1 p.2) = true) →
          valListToAbsEntries? (xs.map fun p => if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) = some es →
          AbsProjEntry.borrowMut ℓ₀ v₀ ∉ es := by
        intro xs; induction xs with
        | nil => intro es _ h; simp [valListToAbsEntries?] at h; subst h; exact fun h => by cases h
        | cons p ps ih =>
          intro es hp h; simp only [List.map_cons] at h; rw [valListToAbsEntries?.eq_def] at h
          cases hx : valToAbsEntries? (if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) with
          | none => simp [hx] at h
          | some ex =>
            cases hxs : valListToAbsEntries? (ps.map fun p => if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) with
            | none => dsimp only at h; rw [hx, hxs] at h; cases h
            | some exs =>
              dsimp only at h; rw [hx, hxs] at h; dsimp only [Bind.bind, Option.bind, Pure.pure] at h; injection h with h_es; subst h_es
              have : sizeOf p.1.1 < 1 + sizeOf vs := by have := list_mem_sizeOf_lt p.1.2; omega
              intro hmem; rcases List.mem_append.mp hmem with h1 | h2
              · exact sp_outer_no_borrowMut_of_splitOK isDag R p.1.1 p.2 (hp p (.head _)) hx ℓ₀ v₀ h1
              · exact ih exs (fun q hq => hp q (.tail _ hq)) hxs h2
      refine aux (vs.attach.zip ts) outerEs (fun p hp => ?_) ?_ hm
      · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
        · exact hok.2 p hp
        · exact hok.2 p hp
      · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve
        · rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve
        · rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | .array et es, ty, outerEs, hok, hve, ℓ₀, v₀, hm => by
    cases ty with
    | array ty' len =>
      have aux : ∀ (xs : List {x // x ∈ es}) (es_out : List AbsProjEntry),
          (∀ p ∈ xs, (if isDag then splitPendingArgOKDag R p.1 ty' else splitPendingArgOK R p.1 ty') = true) →
          valListToAbsEntries? (xs.map fun p => if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some es_out →
          AbsProjEntry.borrowMut ℓ₀ v₀ ∉ es_out := by
        intro xs; induction xs with
        | nil => intro es_out _ h; simp [valListToAbsEntries?] at h; subst h; exact fun h => by cases h
        | cons p ps ih =>
          intro es_out hp h; simp only [List.map_cons] at h; rw [valListToAbsEntries?.eq_def] at h
          cases hx : valToAbsEntries? (if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) with
          | none => simp [hx] at h
          | some ex =>
            cases hxs : valListToAbsEntries? (ps.map fun p => if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) with
            | none => dsimp only at h; rw [hx, hxs] at h; cases h
            | some exs =>
              dsimp only at h; rw [hx, hxs] at h; dsimp only [Bind.bind, Option.bind, Pure.pure] at h; injection h with h_es; subst h_es
              have : sizeOf p.1 < 1 + sizeOf et + sizeOf es := by have := list_mem_sizeOf_lt p.2; omega
              intro hmem; rcases List.mem_append.mp hmem with h1 | h2
              · exact sp_outer_no_borrowMut_of_splitOK isDag R p.1 ty' (hp p (.head _)) hx ℓ₀ v₀ h1
              · exact ih exs (fun q hq => hp q (.tail _ hq)) hxs h2
      refine aux es.attach outerEs (fun p hp => ?_) ?_ hm
      · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
        · exact hok.2 p hp
        · exact hok.2 p hp
      · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve
        · rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve
        · rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | .slice et es, ty, outerEs, hok, hve, ℓ₀, v₀, hm => by
    cases ty with
    | slice ty' =>
      have aux : ∀ (xs : List {x // x ∈ es}) (es_out : List AbsProjEntry),
          (∀ p ∈ xs, (if isDag then splitPendingArgOKDag R p.1 ty' else splitPendingArgOK R p.1 ty') = true) →
          valListToAbsEntries? (xs.map fun p => if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some es_out →
          AbsProjEntry.borrowMut ℓ₀ v₀ ∉ es_out := by
        intro xs; induction xs with
        | nil => intro es_out _ h; simp [valListToAbsEntries?] at h; subst h; exact fun h => by cases h
        | cons p ps ih =>
          intro es_out hp h; simp only [List.map_cons] at h; rw [valListToAbsEntries?.eq_def] at h
          cases hx : valToAbsEntries? (if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) with
          | none => simp [hx] at h
          | some ex =>
            cases hxs : valListToAbsEntries? (ps.map fun p => if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) with
            | none => dsimp only at h; rw [hx, hxs] at h; cases h
            | some exs =>
              dsimp only at h; rw [hx, hxs] at h; dsimp only [Bind.bind, Option.bind, Pure.pure] at h; injection h with h_es; subst h_es
              have : sizeOf p.1 < 1 + sizeOf et + sizeOf es := by have := list_mem_sizeOf_lt p.2; omega
              intro hmem; rcases List.mem_append.mp hmem with h1 | h2
              · exact sp_outer_no_borrowMut_of_splitOK isDag R p.1 ty' (hp p (.head _)) hx ℓ₀ v₀ h1
              · exact ih exs (fun q hq => hp q (.tail _ hq)) hxs h2
      refine aux es.attach outerEs (fun p hp => ?_) ?_ hm
      · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at hok
        · exact hok p hp
        · exact hok p hp
      · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve
        · rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve
        · rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
termination_by v => sizeOf v
decreasing_by all_goals (try simp_wf); all_goals omega

private theorem sp_symAbsOutKeys_eq : symAbsOutKeysOfEntry = absOutKeysOfEntry :=
  funext fun e => by cases e <;> rfl

private theorem sp_mem_abs_eq_of_nodup {xs : List RegionAbs} (hnd : (xs.map RegionAbs.id).Nodup)
    {A B : RegionAbs} (hA : A ∈ xs) (hB : B ∈ xs) (hid : A.id = B.id) : A = B := by
  induction xs with
  | nil => cases hA
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · exact False.elim (hnd.1 (hid ▸ List.mem_map_of_mem hB'))
    · exact False.elim (hnd.1 (hid.symm ▸ List.mem_map_of_mem hA'))
    · exact ih hnd.2 hA' hB'

private theorem sp_mutLoanCoherent_single_entries
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) :
    let Ω_fin := Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)
    ∀ B ∈ Ω_fin.abs, ∀ e₁ ∈ B.entries, ∀ ℓ₀ v₀, e₁ = .borrowMut ℓ₀ v₀ → v₀.hasNoLoansOrBorrows = true →
      (∃ C ∈ Ω.abs, e₁ ∈ C.entries) ∨
      (∃ ℓ_in ty', e₁ = .borrowMut ℓ_in (.ignored ty') ∧ SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in) := by
  intro Ω_fin B hB e₁ he₁ ℓ₀ v₀ rfl _
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, rfl⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have hAo_Ω : A_o ∈ Ω.abs := by rw [← SymHole.write?_abs_eq hupd₁]; exact sp_findAbs?_mem hfa_o
  have hpipe_Ω : Ω.findAbs? pipeId = some A_pipe := by
    have hf := hpipe; rw [sp_updateAbsEntries_find_ne hne.symm] at hf
    simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hf
  have hAp_Ω : A_pipe ∈ Ω.abs := sp_findAbs?_mem hpipe_Ω
  simp only [Ω_fin, SymState.updateAbsEntries, List.mem_map] at hB
  rcases hB with ⟨C, ⟨D, hD, rfl⟩, rfl⟩
  rw [SymHole.write?_abs_eq hupd₁] at hD
  by_cases hdo : D.id = outerId
  · have hnp : (D.id == pipeId) = false := beq_false_of_ne (hdo ▸ hne)
    simp only [beq_iff_eq.mpr hdo, hnp, ↓reduceIte, Bool.false_eq_true] at he₁
    have hD_eq : D = A_o := sp_mem_abs_eq_of_nodup hnd hD hAo_Ω (hdo.trans (os_findAbs?_id hfa_o).symm)
    cases hD_eq
    simp only [List.mem_append] at he₁
    rcases he₁ with (hp | ho) | hs
    · exact Or.inl ⟨A_o, hAo_Ω, List.take_subset idx A_o.entries hp⟩
    · exact absurd ho (sp_outer_no_borrowMut_of_splitOK false R_reg v_inner ty_in hsplitOK hve ℓ₀ v₀)
    · exact Or.inl ⟨A_o, hAo_Ω, List.drop_subset (idx + 1) A_o.entries hs⟩
  · by_cases hdp : D.id = pipeId
    · have hD_eq : D = A_pipe := sp_mem_abs_eq_of_nodup hnd hD hAp_Ω (hdp.trans (os_findAbs?_id hpipe_Ω).symm)
      cases hD_eq
      simp only [beq_false_of_ne hdo, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hdp, List.mem_append] at he₁
      rcases he₁ with hp | hs
      · exact Or.inl ⟨A_pipe, hAp_Ω, hp⟩
      · obtain ⟨ty', hty_eq, hsp⟩ := sp_pipeEntries_borrowMut_nested false R_reg v_inner ty_in hs
        exact Or.inr ⟨ℓ₀, ty', congrArg (AbsProjEntry.borrowMut ℓ₀) hty_eq, hsp⟩
    · simp only [beq_false_of_ne hdo, beq_false_of_ne hdp, Bool.false_eq_true, ↓reduceIte] at he₁
      exact Or.inl ⟨D, hD, he₁⟩

private theorem sp_mutLoanCoherent_multi_entries
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hnes : ∀ t ∈ targets, outerId ≠ t.pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents) :
    let Ω_fin := updateAbsListMultiSplit Ω₂ targets v_inner ty_in
    ∀ B ∈ Ω_fin.abs, ∀ e₁ ∈ B.entries, ∀ ℓ₀ v₀, e₁ = .borrowMut ℓ₀ v₀ → v₀.hasNoLoansOrBorrows = true →
      (∃ C ∈ Ω.abs, e₁ ∈ C.entries) ∨
      (∃ ℓ_in ty', e₁ = .borrowMut ℓ_in (.ignored ty') ∧ SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in) := by
  intro Ω_fin B hB e₁ he₁ ℓ₀ v₀ rfl _
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, rfl⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have hAo_Ω : A_o ∈ Ω.abs := by rw [← SymHole.write?_abs_eq hupd₁]; exact sp_findAbs?_mem hfa_o
  simp only [Ω_fin, updateAbsListMultiSplit, SymState.updateAbsEntries, List.mem_map] at hB
  rcases hB with ⟨C, ⟨D, hD, rfl⟩, rfl⟩
  rw [SymHole.write?_abs_eq hupd₁] at hD
  by_cases hdo : D.id = outerId
  · have hnone : targets.find? (fun t => t.pipeId == D.id) = none :=
      List.find?_eq_none.mpr fun t ht hb => hnes t ht (hdo ▸ (beq_iff_eq.mp hb).symm)
    simp only [beq_iff_eq.mpr hdo, ↓reduceIte, hnone] at he₁
    have hD_eq : D = A_o := sp_mem_abs_eq_of_nodup hnd hD hAo_Ω (hdo.trans (os_findAbs?_id hfa_o).symm)
    cases hD_eq
    simp only [List.mem_append] at he₁
    rcases he₁ with (hp | ho) | hs
    · exact Or.inl ⟨A_o, hAo_Ω, List.take_subset idx A_o.entries hp⟩
    · exact absurd ho (sp_outer_no_borrowMut_of_splitOK true (targets.flatMap SplitPendingTarget.R_reg)
        v_inner ty_in hsplitOK hve ℓ₀ v₀)
    · exact Or.inl ⟨A_o, hAo_Ω, List.drop_subset (idx + 1) A_o.entries hs⟩
  · simp only [beq_false_of_ne hdo, Bool.false_eq_true, ↓reduceIte] at he₁
    cases hfind : targets.find? (fun t => t.pipeId == D.id) with
    | none => simp only [hfind] at he₁; exact Or.inl ⟨D, hD, he₁⟩
    | some t =>
      simp only [hfind] at he₁
      have ht : t ∈ targets := List.mem_of_find?_eq_some hfind
      have htid : t.pipeId = D.id := beq_iff_eq.mp (List.find?_some (p := fun t : SplitPendingTarget => t.pipeId == D.id) hfind)
      obtain ⟨A_pipe, hpipe, _, _⟩ := hpipes t ht
      rw [sp_updateAbsEntries_find_ne (hnes t ht).symm] at hpipe
      have hpipe_Ω : Ω.findAbs? t.pipeId = some A_pipe := by
        simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hpipe
      have hAp_Ω : A_pipe ∈ Ω.abs := sp_findAbs?_mem hpipe_Ω
      have hD_eq : D = A_pipe := sp_mem_abs_eq_of_nodup hnd hD hAp_Ω (htid.symm.trans (os_findAbs?_id hpipe_Ω).symm)
      simp only [List.mem_append] at he₁
      rcases he₁ with hp | hs
      · exact Or.inl ⟨A_pipe, hAp_Ω, hD_eq ▸ hp⟩
      · obtain ⟨ty', hty_eq, hsp⟩ := sp_pipeEntries_borrowMut_nested true t.R_reg v_inner ty_in hs
        exact Or.inr ⟨ℓ₀, ty', congrArg (AbsProjEntry.borrowMut ℓ₀) hty_eq, hsp⟩

private theorem sp_evalSymVal_canSplit_hasLoans_false {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v τ a)
    (hcan : v.canSplitPendingMut = true) : v.hasLoans = false := by
  have h1 : ∀ {v₀ : SymVal} {τ₀ : SymTy} {a₀ : ctx.carrier τ₀},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v₀ τ₀ a₀ → ∀ ℓ, v₀.containsLoanMut ℓ = false := by
    intro v₀ τ₀ a₀ h
    exact EvalSymVal.rec (motive_1 := fun v₀ _ _ _ => ∀ ℓ, v₀.containsLoanMut ℓ = false)
      (motive_2 := fun vs _ _ _ => ∀ v ∈ vs, ∀ ℓ, v.containsLoanMut ℓ = false)
      (motive_3 := fun vs _ _ _ => ∀ v ∈ vs, ∀ ℓ, v.containsLoanMut ℓ = false)
      (fun _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ => by simp [SymVal.containsLoanMut])
      (fun _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ => by simp [SymVal.containsLoanMut])
      (fun _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ => by simp [SymVal.containsLoanMut])
      (fun _ ih ℓ => by simp only [SymVal.containsLoanMut]; exact ih ℓ)
      (fun _ ih ℓ => by simp only [SymVal.containsLoanMut]; exact ih ℓ)
      (fun _ _ _ _ ih _ => by simp [SymVal.containsLoanMut])
      (fun _ _ _ _ ih _ => by simp [SymVal.containsLoanMut])
      (fun _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ => by simp [SymVal.containsLoanMut])
      (fun _ ih ℓ => by simpa [SymVal.containsLoanMut] using ih ℓ)
      (fun _ _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ ih => ih)
      (fun _ _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ _ ih ℓ => by
        simp only [SymVal.containsLoanMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨u, hu⟩; exact ih u hu ℓ)
      (fun _ _ h => by cases h)
      (fun _ _ ih1 ih2 u hu ℓ => (List.mem_cons.mp hu).elim (fun h => h ▸ ih1 ℓ) (ih2 u · ℓ))
      (fun _ h => by cases h)
      (fun _ ih u hu ℓ => (List.mem_singleton.mp hu) ▸ ih ℓ)
      (fun _ _ ih1 ih2 u hu ℓ => (List.mem_cons.mp hu).elim (fun h => h ▸ ih1 ℓ) (ih2 u · ℓ)) h
  have h2 : ∀ v₀ : SymVal, v₀.canSplitPendingMut = true → (∀ ℓ, v₀.containsLoanMut ℓ = false) → v₀.hasLoans = false := by
    intro v₀; induction v₀ using SymVal.ind with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ =>
      intro _ _; simp [SymVal.hasLoans]
    | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ => intro hc _; simp [SymVal.canSplitPendingMut] at hc
    | loanMut ℓ _ => intro _ hn; have := hn ℓ; simp [SymVal.containsLoanMut] at this
    | box _ ih | borrowMut _ _ ih =>
      intro hc hn; simp only [SymVal.canSplitPendingMut] at hc
      simpa [SymVal.hasLoans] using ih hc (fun ℓ => by simpa [SymVal.containsLoanMut] using hn ℓ)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hc hn
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hc
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨f, hf⟩
      exact ih f hf (hc ⟨f, hf⟩) (fun ℓ => by
        have h0 := hn ℓ; rw [SymVal.containsLoanMut, List.any_eq_false] at h0
        exact Bool.eq_false_iff.mpr fun ht => h0 ⟨f, hf⟩ (List.mem_attach _ _) ht)
  exact h2 v hcan (h1 hev)

end PureSplitPendingHelpers

/-! ## Section 2: `ReorgOneWithEnv.splitPendingMutBorrow` Ghost-Step Soundness -/

section SplitPendingMutBorrowSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_push_inj {p₁ p₂ : SymPlace} {e₁ e₂ : SymProjElem}
    (h : SymPlace.push p₁ e₁ = SymPlace.push p₂ e₂) : p₁ = p₂ ∧ e₁ = e₂ := by
  have hpr : p₁.proj ++ [e₁] = p₂.proj ++ [e₂] := congrArg SymPlace.proj h
  have hlen : p₁.proj.length = p₂.proj.length := by have := congrArg List.length hpr; simp at this; omega
  obtain ⟨h1, h2⟩ := List.append_inj hpr hlen
  have he2 : e₁ = e₂ := (List.cons.inj h2).1
  have hroot : p₁.root = p₂.root := by simpa [SymPlace.push] using congrArg SymPlace.root h
  cases p₁; cases p₂; cases hroot; cases h1; exact ⟨rfl, he2⟩

private theorem sp_splitListAt?_inj {α : Type} {pre₁ pre₂ post₁ post₂ : List α} {x₁ x₂ : α}
    (hl : pre₁.length = pre₂.length) (he : pre₁ ++ x₁ :: post₁ = pre₂ ++ x₂ :: post₂) :
    pre₁ = pre₂ ∧ x₁ = x₂ ∧ post₁ = post₂ := by
  have h1 := splitListAt?_append_self pre₁ x₁ post₁
  have h2 := splitListAt?_append_self pre₂ x₂ post₂
  rw [hl, he, h2] at h1; injection h1 with h; injection h with hpre hrest; injection hrest with hx hpost
  exact ⟨hpre.symm, hx.symm, hpost.symm⟩

private theorem sp_resolvePlace_det {Ω : SymState} :
    ∀ {p : SymPlace} {h₁ h₂ : SymHole},
      ResolvePlace Ω p h₁ → ResolvePlace Ω p h₂ → h₁ = h₂ := by
  have go : ∀ {p₁ h₁}, ResolvePlace Ω p₁ h₁ → ∀ {p₂ h₂}, ResolvePlace Ω p₂ h₂ → p₁ = p₂ → h₁ = h₂ := by
    intro p₁ h₁ hr₁
    induction hr₁ with
    | @loc x v _ =>
      intro p₂ h₂ hr₂ hp_eq
      cases hr₂ with
      | loc _ => injection hp_eq with hr_eq; injection hr_eq with hx_eq; subst hx_eq; rfl
      | fieldTuple _ _ _ | fieldVariant _ _ _ | indexArray _ _ _ | indexSlice _ _ _
      | derefMut _ _ | derefBox _ _ | derefBoxPtr _ _ _ _ =>
        exfalso; have := congrArg (fun q => q.proj.length) hp_eq
        simp [SymPlace.ofLocal, SymPlace.push] at this
    | @fieldTuple p₁ h_a fid pre₁ post₁ f₁ hp₁ hr_a hlen₁ ih =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p
        simp [SymPlace.ofLocal, SymPlace.push] at this
      | @fieldTuple p₂' h_b fid₂ pre₂ post₂ f₂ hp₂ hr_b hlen₂ =>
        obtain ⟨hp_eq, helem_eq⟩ := sp_push_inj heq_p
        injection helem_eq with _ hf_eq; subst hf_eq
        obtain rfl := ih hp₂ hp_eq
        rw [hr_a] at hr_b; injection hr_b with h_tup; injection h_tup with hl_eq
        obtain ⟨rfl, _, rfl⟩ := sp_splitListAt?_inj (hlen₁.trans hlen₂.symm) hl_eq
        rfl
      | fieldVariant _ _ _ | indexArray _ _ _ | indexSlice _ _ _ | derefMut _ _ | derefBox _ _ | derefBoxPtr _ _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
    | @fieldVariant p₁ h_a tyId vid disc fid pre₁ post₁ f₁ hp₁ hr_a hlen₁ ih =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p; simp [SymPlace.ofLocal, SymPlace.push] at this
      | @fieldVariant p₂' h_b tyId₂ vid₂ disc₂ fid₂ pre₂ post₂ f₂ hp₂ hr_b hlen₂ =>
        obtain ⟨hp_eq, helem_eq⟩ := sp_push_inj heq_p
        injection helem_eq with hv_eq hf_eq; injection hv_eq with hv'; subst hv'; subst hf_eq
        obtain rfl := ih hp₂ hp_eq
        rw [hr_a] at hr_b; injection hr_b with h_var; injection h_var with hty_eq _ hdisc_eq hl_eq
        subst hty_eq hdisc_eq
        obtain ⟨rfl, _, rfl⟩ := sp_splitListAt?_inj (hlen₁.trans hlen₂.symm) hl_eq
        rfl
      | fieldTuple _ _ _ | indexArray _ _ _ | indexSlice _ _ _ | derefMut _ _ | derefBox _ _ | derefBoxPtr _ _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
    | @indexArray p₁ h_a el₁ idx₁ fe₁ pre₁ post₁ e₁ hp₁ hr_a hix₁ ih =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p; simp [SymPlace.ofLocal, SymPlace.push] at this
      | @indexArray p₂' h_b el₂ idx₂ fe₂ pre₂ post₂ e₂ hp₂ hr_b hix₂ =>
        obtain ⟨hp_eq, helem_eq⟩ := sp_push_inj heq_p
        injection helem_eq with hi_eq hfe_eq; injection hi_eq with hi'; subst hi'; subst hfe_eq
        obtain rfl := ih hp₂ hp_eq
        rw [hr_a] at hr_b; injection hr_b with h_arr; injection h_arr with hel_eq hl_eq; subst hel_eq
        have hlen_sum : pre₁.length + 1 + post₁.length = pre₂.length + 1 + post₂.length := by
          have := congrArg List.length hl_eq; simp [List.length_append] at this; omega
        rw [hlen_sum, hix₂] at hix₁; injection hix₁ with hlen_eq
        obtain ⟨hpre, _, hpost⟩ := sp_splitListAt?_inj hlen_eq.symm hl_eq; subst hpre hpost
        rfl
      | @indexSlice p₂' h_b _ _ _ _ _ _ hp₂ hr_b _ =>
        exfalso; obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; cases hr_b
      | fieldTuple _ _ _ | fieldVariant _ _ _ | derefMut _ _ | derefBox _ _ | derefBoxPtr _ _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
    | @indexSlice p₁ h_a el₁ idx₁ fe₁ pre₁ post₁ e₁ hp₁ hr_a hix₁ ih =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p; simp [SymPlace.ofLocal, SymPlace.push] at this
      | @indexArray p₂' h_b _ _ _ _ _ _ hp₂ hr_b _ =>
        exfalso; obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; cases hr_b
      | @indexSlice p₂' h_b el₂ idx₂ fe₂ pre₂ post₂ e₂ hp₂ hr_b hix₂ =>
        obtain ⟨hp_eq, helem_eq⟩ := sp_push_inj heq_p
        injection helem_eq with hi_eq hfe_eq; injection hi_eq with hi'; subst hi'; subst hfe_eq
        obtain rfl := ih hp₂ hp_eq
        rw [hr_a] at hr_b; injection hr_b with h_sl; injection h_sl with hel_eq hl_eq; subst hel_eq
        have hlen_sum : pre₁.length + 1 + post₁.length = pre₂.length + 1 + post₂.length := by
          have := congrArg List.length hl_eq; simp [List.length_append] at this; omega
        rw [hlen_sum, hix₂] at hix₁; injection hix₁ with hlen_eq
        obtain ⟨hpre, _, hpost⟩ := sp_splitListAt?_inj hlen_eq.symm hl_eq; subst hpre hpost
        rfl
      | fieldTuple _ _ _ | fieldVariant _ _ _ | derefMut _ _ | derefBox _ _ | derefBoxPtr _ _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
    | @derefMut p₁ h_a ℓ₁ _ hp₁ hr_a ih =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p; simp [SymPlace.ofLocal, SymPlace.push] at this
      | derefMut hp₂ hr_b =>
        obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; injection hr_b with h_bm; injection h_bm with hℓ _; subst hℓ; rfl
      | derefBox hp₂ hr_b | derefBoxPtr hp₂ hr_b _ _ =>
        exfalso; obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; cases hr_b
      | fieldTuple _ _ _ | fieldVariant _ _ _ | indexArray _ _ _ | indexSlice _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
    | @derefBox p₁ h_a _ hp₁ hr_a ih =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p; simp [SymPlace.ofLocal, SymPlace.push] at this
      | derefBox hp₂ hr_b =>
        obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        exact congrArg (·.comp (.box .hole)) (ih hp₂ hp_eq)
      | derefMut hp₂ hr_b | derefBoxPtr hp₂ hr_b _ _ =>
        exfalso; obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; cases hr_b
      | fieldTuple _ _ _ | fieldVariant _ _ _ | indexArray _ _ _ | indexSlice _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
    | @derefBoxPtr p₁ bp₁ h_a h_box₁ _ _ hp₁ hr_a hbox₁ _ ih ih_box =>
      intro p₂ h₂ hr₂ heq_p
      cases hr₂ with
      | loc =>
        exfalso; have := congrArg (fun q => q.proj.length) heq_p; simp [SymPlace.ofLocal, SymPlace.push] at this
      | derefBoxPtr hp₂ hr_b hbox₂ _ =>
        obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; injection hr_b with h_bdp; injection h_bdp with rfl _
        exact congrArg (·.comp (.box .hole)) (ih_box hbox₂ rfl)
      | derefMut hp₂ hr_b | derefBox hp₂ hr_b =>
        exfalso; obtain ⟨hp_eq, _⟩ := sp_push_inj heq_p
        obtain rfl := ih hp₂ hp_eq; rw [hr_a] at hr_b; cases hr_b
      | fieldTuple _ _ _ | fieldVariant _ _ _ | indexArray _ _ _ | indexSlice _ _ _ =>
        exfalso; have := (sp_push_inj heq_p).2; cases this
  intro p h₁ h₂ hr₁ hr₂
  exact go hr₁ hr₂ rfl

private theorem sp_noBoxDerefIntoMutHole_of_true {Ω : SymState} {h_bor : SymHole}
    (h : noBoxDerefIntoMutHole Ω h_bor = true) :
    ∀ bp ∈ Ω.allBoxDerefPtrPlaces, ∀ hb inner,
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) → ¬ ∃ C_tail, hb = h_bor.comp C_tail := by
  intro bp hbp hb' inner' hres' _ ⟨C_tail, hcmp⟩
  obtain ⟨hb, _, hresolve, _, hne⟩ := (noBoxDerefIntoMutHole_eq_true_iff.mp h) bp hbp
  have hhb_eq : hb' = hb := sp_resolvePlace_det hres' (resolvePlace?_sound hresolve)
  exact hne C_tail (hhb_eq ▸ hcmp)

private theorem sp_splitPending_finish_lupd1
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : SplitPendingB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω Ω₁ Ω_fin : SymState} {env_exec env_fin : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) (sw : hooks.SideWit γt Ω env_exec wit)
    {h_bor : SymHole}
    {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs' : AbsId → List AbsEntryFrac} {F_bor : BorShrFracMap}
    {llbcLoc' : LocalId → LLBCVal} {llbcAnon' : LLBC.Unnamed → LLBCVal}
    {anonApp?' : LLBC.Unnamed → Option TyApp}
    {ectx' : EdgeResCtx sc.ctx GF} {outerId : AbsId} {idx : Nat}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)} {ts : List SplitPendingTarget}
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω) (hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans)
    (henv_vals : env_fin.vals = env_exec.vals) (henv_orig : env_fin.innerOrigin = env_exec.innerOrigin)
    (hloans_sub : ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans)
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty')
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hborTy : ty_in.hasBorrows = true) (hvalid : v_inner.canSplitPendingMut = true)
    (hnoloan_vin : v_inner.hasLoans = false)
    (hsb_orig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in)
    (hsplit_coupled :
      (∃ pipeId R_reg fs_pipe,
        splitPendingArgOK R_reg v_inner ty_in = true ∧ R_reg.Nodup ∧ .erased ∉ R_reg ∧
        valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs ∧
        pipes = [(pipeId, (splitPendingByTy R_reg v_inner ty_in).2, fs_pipe)] ∧
        ts = [{ pipeId := pipeId, R_reg := R_reg }]) ∨
      (ts ≠ [] ∧ (ts.map SplitPendingTarget.pipeId).Nodup ∧
        ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) ∧ (∀ t ∈ ts, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) ∧
        splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true ∧
        valToAbsEntries? (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs ∧
        pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
        ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (splitPendingByTyDag t.R_reg v_inner ty_in).2))
    (hfrac : SpFinishFracCond wit Ω₁ F_loc' F_anon' F_bor v_inner outerEs fs_out pipes)
    (hnoPark_out : ∀ f ∈ fs_out, f ≠ .parked) (hnoPark_pipes : ∀ p ∈ pipes, ∀ f ∈ p.2.2, f ≠ .parked)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hcount_pipes : ∀ t ∈ ts, ∀ r ∈ t.R_reg,
      Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∀ t ∈ ts, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ ts.flatMap SplitPendingTarget.R_reg)
    (hvo_no_out : outerEs.flatMap absOutKeysOfEntry = [])
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (wit.F_abs outerId).take idx ++ fs_out ++ (wit.F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = wit.F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = wit.F_abs bid)
    (hectx' : ectx' = dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in))
    (hanonApp_sub : ∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)
    (hExtPin : extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω_fin wit.L wit.S wit.slotRes wit.U wit.edges ectx' F_abs' wit.shrReqs wit.extShrRetired)
    (hpure :
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    LLBCFrame sc.env.hκ.toInstCtx γt γf -∗
    Ψ env_fin -∗
    InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out -∗
    ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) -∗
    symValErasedComplBag sc.env.krate wit.L wit.S γt wit.Γ_symB v_inner -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U ectx' wit.edges F_abs' Ω_fin env_fin -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired ectx' -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω_fin -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω_fin -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? anonApp?' llbcAnon' Ω₁ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? (hooks.sidePlacePin sw) Ω₁ env_exec anonApp?' llbcAnon' -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω_fin -∗
    sc.sglob.inv -∗
    hooks.SideRest sw -∗
    |={⊤}=> LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
      ∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω_fin env' extPin₂ := by
  iintro Hframe' Hψ Hout_f Hpipes_f Hcompl Hdag_fin HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret'
    Hloc_fin Han_fin Hpoly₁ HanPay₁ Hbdp_fin Hsglob HsideRest
  imod (hooks.finishSplitPending extPin₁ extPin₂ wit sw hwf hwf_fin hloc_fin han_fin hstat_fin henv_vals henv_orig
      hloans_sub hmut_sub hbor hnotInBor hupd₁ hborTy hvalid hnoloan_vin hsb_orig hsplit_coupled hfrac
      hnoPark_out hnoPark_pipes houter_loan hcount_pipes hpipe_regs hcover_regs hvo_no_out hpipes_nd hpipes_ne
      hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other hectx' hanonApp_sub hExtPin) $$
      Hout_f Hpipes_f Hcompl Hdag_fin HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret' Hloc_fin Han_fin
      Hpoly₁ HanPay₁ Hbdp_fin Hsglob HsideRest %hpure with Hstate'
  imodintro; iframe Hframe'; iexists env_fin; iframe Hψ Hstate'

private theorem sp_splitPending_single_dag
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : SplitPendingB3aHooks GF sc)
    {γt : LLBCThreadId} {Ω Ω₁ Ω₂ Ω_fin : SymState} {env_exec env_fin : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) (sw : hooks.SideWit γt Ω env_exec wit)
    {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (a : sc.ctx.carrier ty_in) (outerEs : List AbsProjEntry) (fs_out fs_pipe : List AbsEntryFrac)
    (F_abs' : AbsId → List AbsEntryFrac)
    (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (huniqOuter₁ : Ω₁.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hborTy : ty_in.hasBorrows = true) (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hve : valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hpipe_Ω : Ω.findAbs? pipeId = some A_pipe) (hparent : outerId ∈ A_pipe.parents)
    (hcount_pipe : ∀ r ∈ R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hregs_reg : ∀ r ∈ R_reg, r ∈ A_pipe.regions)
    (hvo_no_out : outerEs.flatMap absOutKeysOfEntry = [])
    (hlen_out : outerEs.length = fs_out.length)
    (hlen_pipe : (splitPendingByTy R_reg v_inner ty_in).2.length = fs_pipe.length)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω) (hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin)
    (hwf_c : EdgeResCtxWF Ω wit.ectx) (hcoh_d : ProjSlotTyCoherent Ω) (hmut_d : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    (hsr_d : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans))
    (hio_d : ∀ ℓ' ∈ Ω.allLoans, env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins)
    (hloans_sub : ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans)
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty')
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (huns : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (heval_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a)
    (hrel_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a)
    (hInnerCoh : SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in)
    (hF_out : F_abs' outerId = (wit.F_abs outerId).take idx ++ fs_out ++ (wit.F_abs outerId).drop (idx + 1))
    (hF_pipe : F_abs' pipeId = wit.F_abs pipeId ++ fs_pipe)
    (hF_other : ∀ bid, bid ≠ outerId → bid ≠ pipeId → F_abs' bid = wit.F_abs bid)
    (hΩ_fin_eq : Ω_fin = Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2))
    (henv_fin_eq : env_fin =
      let vo := (splitPendingByTy R_reg v_inner ty_in).1
      let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
      let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out) else env_pa
      env₁.postMapBack pipeId (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in)) :
    LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a -∗
    hooks.DetachRelay sw ℓ ty_in v_inner -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    |={⊤}=> InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
      (dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) [{ pipeId := pipeId, R_reg := R_reg }] (some ty_in))
      wit.edges F_abs' Ω_fin env_fin := by
  iintro Hpay Hpin Hdag0
  let ts : List SplitPendingTarget := [{ pipeId := pipeId, R_reg := R_reg }]
  icases (hooks.relaySingle γt Ω env_exec wit sw ℓ ty_in v_inner R_reg a outerEs fs_out fs_pipe
      hreg.1 hreg.2 hvalid hsplitOK hve heval_a hrel_a hlen_out hlen_pipe hvo_no_out) $$ Hpin with
    ⟨%P_outer, %P_pipe, Hpo, Hpp, %⟨hrelay_out_p, hrelay_p⟩⟩
  ihave Hdag₁ := (splitPending_interpAbsDag_of_write_bot hbor hupd₁) $$ Hdag0
  have hwire_perm := splitPending_charonWire_hwire_perm hwf_c hwire hloan hborTy hpipe_Ω hparent hregs_reg hreg hcount_pipe
  have hdisj_out_p := splitPending_hdisj_out false R_reg R_reg wit.ectx (env_exec.innerOrigin ℓ) ts
    hwf.countingWF hbor hsplitOK hupd₁ hupd₂ hpipe hreg.2 hne
  have hcoh_fin_p := splitPending_projSlotTyCoherent_single hcoh_d hloan hbor hsplitOK hupd₁ hupd₂ hpipe
  have hmut_fin_p : MutLoanSlotTyCoherent sc.env wit.L wit.U
      (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)) :=
    hΩ_fin_eq ▸ hooks.mutLoanCoherentFin wit hwf hwf_fin hcoh huns hmut_d hInnerCoh
      (hΩ_fin_eq ▸ sp_mutLoanCoherent_single_entries hwf.partialWF.allUniqueAbs hne hloan hsplitOK hupd₁ hupd₂ hpipe)
      hmut_sub
  have hsr_fin_p : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U
      (· ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans) :=
    hΩ_fin_eq ▸ hsr_d.mono_active hloans_sub
  have hloans_fin_p : ∀ ℓ' ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans,
      env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins :=
    hΩ_fin_eq ▸ fun ℓ' hℓ' => hio_d ℓ' (hloans_sub ℓ' hℓ')
  have hdag_raw := InterpAbsDag_splitPendingMutBorrow (MSpecs := sc.MSpecs) (edges := wit.edges)
    (F_abs := wit.F_abs) (F_abs' := F_abs')
    a fs_out fs_pipe P_outer P_pipe hne hloan₁ huniqOuter₁
    hsplitOK hupd₂ hpipe huniqPipe (splitPending_hne_pre_suf hwf.countingWF hloan hupd₁)
    (fun outerEs' hve' => by rw [hve] at hve'; cases hve'; exact hlen_out)
    (splitPending_hm_outer_disj false R_reg hwf.countingWF hbor hsplitOK hupd₁) hrel_a
    (fun outerEs' hve' m_out => by rw [hve] at hve'; cases hve'; exact hrelay_out_p m_out) hlen_pipe
    hF_out hF_pipe hF_other hwire_perm hdisj_out_p hcoh_fin_p hmut_fin_p hsr_fin_p hloans_fin_p
    (fun m_out => hrelay_p m_out)
  ihave Hdag_fin := hdag_raw $$ Hpay Hpo Hpp Hdag₁
  imodintro; irevert Hdag_fin; rw [← hΩ_fin_eq, ← henv_fin_eq]; iintro Hdag_fin; iexact Hdag_fin

private theorem sp_splitPending_single_after_detach
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : SplitPendingB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω Ω₁ Ω₂ Ω_fin : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) (sw : hooks.SideWit γt Ω env_exec wit)
    {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_o A_pipe : RegionAbs}
    (a : sc.ctx.carrier ty_in) (F_bor : BorShrFracMap)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (anonApp?' : LLBC.Unnamed → Option TyApp)
    (outerEs : List AbsProjEntry) (fs_out fs_pipe : List AbsEntryFrac)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (huniqOuter₁ : Ω₁.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true)
    (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hfa_o : Ω₁.findAbs? outerId = some A_o)
    (hve : valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs)
    (hΩ₂ : Ω₂ = Ω₁.updateAbsEntries outerId (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1)))
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hpipe_Ω : Ω.findAbs? pipeId = some A_pipe) (hparent : outerId ∈ A_pipe.parents)
    (hcount_pipe : ∀ r ∈ R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hregs_reg : ∀ r ∈ R_reg, r ∈ A_pipe.regions)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ R_reg)
    (hvo_no_out : outerEs.flatMap absOutKeysOfEntry = [])
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω) (hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin)
    (hwf_c : EdgeResCtxWF Ω wit.ectx) (hcoh_d : ProjSlotTyCoherent Ω) (hmut_d : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    (hsr_d : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans))
    (hio_d : ∀ ℓ' ∈ Ω.allLoans, env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins)
    (hF_len : ∀ B ∈ Ω.abs, B.entries.length = (wit.F_abs B.id).length)
    (heval_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a)
    (hrel_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a)
    (hOrig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in)
    (hInnerCoh : SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in)
    (hdet_frac : SpDetachFracCond wit Ω₁ F_loc' F_anon' F_bor v_inner)
    (hanonApp_sub : ∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)
    (hnp_out : ∀ f₀ ∈ fs_out, f₀ ≠ .parked) (hnp_pipe : ∀ f₀ ∈ fs_pipe, f₀ ≠ .parked)
    (hsplit_frac_s : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
      valShrFracSum owns' L' F_bor ℓ₀ v_inner =
        absEntriesShrFracSum owns' L' outerEs fs_out ℓ₀ +
          absEntriesShrFracSum owns' L' (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe ℓ₀)
    (hΩ_fin_eq : Ω_fin = Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2))
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet (fs_out fs_pipe : List AbsEntryFrac),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ B₀ ∈ Ω.abs, B₀.entries.length = (F_abs B₀.id).length) →
      (Ω.abs.map RegionAbs.id).Nodup →
      (∀ outerEs, valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs → outerEs.length = fs_out.length) →
      let Ω_fin := Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)
      let ectx' := dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) [{ pipeId := pipeId, R_reg := R_reg }] (some ty_in)
      let F_abs' := fun bid =>
        if bid == outerId then (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1)
        else if bid == pipeId then F_abs pipeId ++ fs_pipe else F_abs bid
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω_fin L S slotRes U edges ectx' F_abs' shrReqs extRet)
    (hpure :
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let vo := (splitPendingByTy R_reg v_inner ty_in).1
    let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
    let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out) else env_pa
    let env_fin := env₁.postMapBack pipeId (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in)
    LLBCFrame sc.env.hκ.toInstCtx γt γf -∗
    Ψ env_fin -∗
    LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a -∗
    hooks.DetachRelay sw ℓ ty_in v_inner -∗
    InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out -∗
    InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe -∗
    symValErasedComplBag sc.env.krate wit.L wit.S γt wit.Γ_symB v_inner -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) -∗
    (dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) [{ pipeId := pipeId, R_reg := R_reg }] (some ty_in)).spWireInv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₁ -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω₁ -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? anonApp?' llbcAnon' Ω₁ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? (hooks.sidePlacePin sw) Ω₁ env_exec anonApp?' llbcAnon' -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁ -∗
    sc.sglob.inv -∗
    hooks.SideRest sw -∗
    |={⊤}=> LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
      ∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω_fin env' extPin₂ := by
  intro vo env_pa env₁ env_fin
  iintro Hframe' Hψ Hpay Hpin Hout_f Hpipe_f Hcompl Hdag0 HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb
    Hret_list HwireInv' Hloc₁ Han₁ Hpoly₁ HanPay₁ #Hbdp₁ Hsglob HsideRest
  let ts : List SplitPendingTarget := [{ pipeId := pipeId, R_reg := R_reg }]
  have ⟨hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩ := hpure
  obtain ⟨hbor_frac, hbor_frac_sym, hsb_frac, hres_frac_sym⟩ := hdet_frac
  ihave %hlen_out := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out $$ Hout_f
  ihave %hlen_pipe := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
    (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe $$ Hpipe_f
  have hloans_sub := splitPending_allLoans_sub_single hwf.partialWF hloan hbor hvalid hsplitOK hupd₁ hupd₂ hpipe
  have hmut_sub := splitPending_hasLoanMutAt_sub_single hloan hbor hsplitOK hupd₁ hupd₂ hpipe
  let F_abs' : AbsId → List AbsEntryFrac := fun bid =>
    if bid == outerId then (wit.F_abs outerId).take idx ++ fs_out ++ (wit.F_abs outerId).drop (idx + 1)
    else if bid == pipeId then wit.F_abs pipeId ++ fs_pipe else wit.F_abs bid
  imod (sp_splitPending_single_dag sc hooks wit sw a outerEs fs_out fs_pipe F_abs'
      hne hloan hloan₁ huniqOuter₁ hbor hborTy hvalid hsplitOK hreg hupd₁ hupd₂ hve hpipe huniqPipe
      hpipe_Ω hparent hcount_pipe hregs_reg hvo_no_out hlen_out hlen_pipe hwf hwf_fin hwf_c hcoh_d hmut_d
      hsr_d hio_d (hΩ_fin_eq ▸ hloans_sub) (hΩ_fin_eq ▸ hmut_sub) hcoh hwire huns heval_a hrel_a hInnerCoh
      (by simp [F_abs']) (by simp [F_abs', hne.symm]) (fun bid hb1 hb2 => by simp [F_abs', hb1, hb2])
      hΩ_fin_eq rfl) $$ Hpay Hpin Hdag0 with Hdag_fin
  have hloc_fin : Ω_fin.locals = Ω₁.locals := by rw [hΩ_fin_eq, hΩ₂]; rfl
  have han_fin : Ω_fin.anons = Ω₁.anons := by rw [hΩ_fin_eq, hΩ₂]; rfl
  have hstat_fin : Ω_fin.staticLoans = Ω.staticLoans := by
    rw [hΩ_fin_eq]; exact (SymLoanTarget.replaceWithVal?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  have henv_vals : env_fin.vals = env_exec.vals := by dsimp only [env_fin, env₁, env_pa]; cases vo.hasBorrows <;> rfl
  have henv_orig : env_fin.innerOrigin = env_exec.innerOrigin := by dsimp only [env_fin, env₁, env_pa]; cases vo.hasBorrows <;> rfl
  ihave Hloc_fin : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω_fin $$ [Hloc₁]
  · { unfold OwnLocalSlots; rw [hloc_fin]; iexact Hloc₁ }
  ihave Han_fin : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω_fin $$ [Han₁]
  · { unfold OwnAnonSlots; rw [han_fin]; iexact Han₁ }
  ihave Hbdp_fin := (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? llbcLoc' llbcAnon' hloc_fin.symm han_fin.symm) $$ Hbdp₁
  let pipes := [(pipeId, (splitPendingByTy R_reg v_inner ty_in).2, fs_pipe)]
  ihave Hpipes_f : ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) $$ [Hpipe_f]
  · { dsimp only [pipes]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hpipe_f]; · iexact Hpipe_f
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
  have hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
    rw [hΩ_fin_eq, hΩ₂]; simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
    rw [← SymHole.write?_abs_eq hupd₁]
    exact List.ext_getElem (by simp) fun i hi _ => by simp only [List.getElem_map]; split <;> split <;> rfl
  have hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid := by
    intro aid hao hap; have h1 := hap (pipeId, (splitPendingByTy R_reg v_inner ty_in).2, fs_pipe) (.head _)
    rw [hΩ_fin_eq, sp_updateAbsEntries_find_ne h1, hΩ₂, sp_updateAbsEntries_find_ne hao]
    simp [SymState.findAbs?, SymHole.write?_abs_eq hupd₁]
  have hΩ_fin_outer : ∀ A_o', Ω.findAbs? outerId = some A_o' →
      Ω_fin.findAbs? outerId = some { A_o' with entries := A_o'.entries.take idx ++ outerEs ++ A_o'.entries.drop (idx + 1) } := by
    intro A_o' hfa'
    have hfa_eq : Ω₁.findAbs? outerId = some A_o' := by simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hfa'
    rw [hfa_o] at hfa_eq; cases hfa_eq
    rw [hΩ_fin_eq, sp_updateAbsEntries_find_ne hne, hΩ₂, sp_updateAbsEntries_find_self hfa_o]
  have hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p', Ω.findAbs? p.1 = some A_p' →
      Ω_fin.findAbs? p.1 = some { A_p' with entries := A_p'.entries ++ p.2.1 } := by
    intro p hp A_p' hfa'; simp only [pipes, List.mem_singleton] at hp; cases hp
    rw [hpipe_Ω] at hfa'; cases hfa'; rw [hΩ_fin_eq]; exact sp_updateAbsEntries_find_self hpipe
  ihave Hret' : CharonExtRetInv wit.callShrBag.relays wit.extShrRetired
      (dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in)) $$ [Hret_list HwireInv']
  · { unfold CharonExtRetInv; isplitl [Hret_list]
      · iexact Hret_list
      · dsimp only [ts]; iexact HwireInv' }
  imod (sp_splitPending_finish_lupd1 sc hooks extPin₁ extPin₂ wit sw (F_abs' := F_abs') (pipes := pipes) (ts := ts) Ψ
    hwf hwf_fin hloc_fin han_fin hstat_fin henv_vals henv_orig (hΩ_fin_eq ▸ hloans_sub) (hΩ_fin_eq ▸ hmut_sub) hbor hnotInBor hupd₁ hborTy hvalid
    (sp_evalSymVal_canSplit_hasLoans_false heval_a hvalid) hOrig
    (Or.inl ⟨pipeId, R_reg, fs_pipe, hsplitOK, hreg.1, hreg.2, hve, rfl, rfl⟩)
    ⟨hbor_frac, hbor_frac_sym, hsb_frac,
      (fun ℓ_phys => by simp only [pipes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]; exact hsplit_frac_s wit.S.ownsSnapFn wit.L ℓ_phys),
      (fun ℓ_sym => by simp only [pipes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]; exact hsplit_frac_s (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_sym),
      hres_frac_sym⟩
    hnp_out (fun p hp => by simp only [pipes, List.mem_singleton] at hp; rw [hp]; exact hnp_pipe)
    hloan (fun t ht r hr => by simp only [ts, List.mem_singleton] at ht; subst ht; exact hcount_pipe r hr)
    (fun t ht => by simp only [ts, List.mem_singleton] at ht; subst ht; exact ⟨A_pipe, hpipe_Ω, hregs_reg, hparent⟩)
    (by simpa [ts] using hcover_regs) hvo_no_out (by simp [pipes])
    (fun p hp => by simp only [pipes, List.mem_singleton] at hp; cases hp; exact hne) hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
    (by simp [F_abs']) (fun p hp => by simp only [pipes, List.mem_singleton] at hp; cases hp; simp [F_abs', hne.symm])
    (fun bid hbo hbp => by
      have h1 := hbp (pipeId, (splitPendingByTy R_reg v_inner ty_in).2, fs_pipe) (.head _)
      dsimp only [F_abs']; rw [beq_false_of_ne hbo, beq_false_of_ne h1]; rfl) rfl hanonApp_sub
    (fun hex' => hΩ_fin_eq ▸ hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired fs_out fs_pipe
      hwf hF_len hwf.partialWF.allUniqueAbs (fun _ hve' => by rw [hve] at hve'; cases hve'; exact hlen_out) hex')
    ⟨hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩) $$
    Hframe' Hψ Hout_f Hpipes_f Hcompl Hdag_fin HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret'
       Hloc_fin Han_fin Hpoly₁ HanPay₁ Hbdp_fin Hsglob HsideRest with ⟨Hframe'', Hres⟩
  imodintro; iframe Hframe''; iexact Hres

/-- Uniform `LUpd1` ghost-step soundness for `ReorgOneWithEnv.splitPendingMutBorrow`
    with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`. -/
theorem ReorgOneWithEnv_splitPendingMutBorrow_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : SplitPendingB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in)) (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in)) (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true ∧ ty_in.flatMut = true)
    (hvalid : v_inner.canSplitPendingMut = true ∧ (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true) (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) (huniqPipe : Ω₂.UniqueAbsAt pipeId) (hparent : outerId ∈ A_pipe.parents)
    (hcount_pipe : ∀ r ∈ R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∃ A_p, Ω.findAbs? pipeId = some A_p ∧ ∀ r ∈ R_reg, r ∈ A_p.regions)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ R_reg)
    (hvo_no_out : ∀ outerEs, valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      outerEs.flatMap absOutKeysOfEntry = [])
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_inner ty_in a)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet (fs_out fs_pipe : List AbsEntryFrac),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ B₀ ∈ Ω.abs, B₀.entries.length = (F_abs B₀.id).length) →
      (Ω.abs.map RegionAbs.id).Nodup →
      (∀ outerEs, valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs → outerEs.length = fs_out.length) →
      let Ω_fin := Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)
      let ectx' := dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) [{ pipeId := pipeId, R_reg := R_reg }] (some ty_in)
      let F_abs' := fun bid =>
        if bid == outerId then (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1)
        else if bid == pipeId then F_abs pipeId ++ fs_pipe else F_abs bid
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω_fin L S slotRes U edges ectx' F_abs' shrReqs extRet) :
    let Ω_fin := Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match valOf env with
      | none => Aeneas.ITree.ub "missing splitPendingMutBorrow value"
      | some a =>
        let vo := (splitPendingByTy R_reg v_inner ty_in).1
        let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
        let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out) else env_pa
        pure (env₁.postMapBack pipeId (splitPendingPostMap sc.ctx (env.innerOrigin ℓ) R_reg v_inner ty_in))
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω_fin env' extPin₂)) := by
  intro Ω_fin xf
  have hreorg_one :=
    ReorgOneWithEnv.splitPendingMutBorrow valOf hne hloan huniqOuter hbor hnotInBor hborTy hvalid
      hsplitOK hreg hupd₁ huniqBor hupd₂ hpipe huniqPipe hparent hcount_pipe hpipe_regs hcover_regs
      (fun outerEs h => by simpa [sp_symAbsOutKeys_eq] using hvo_no_out outerEs h) hval
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  have huniqOuter₁ : Ω₁.UniqueAbsAt outerId := by simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqOuter
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have hpipe_Ω : Ω.findAbs? pipeId = some A_pipe := by
    have hfa : Ω₂.findAbs? pipeId = some A_pipe := hpipe
    rw [hΩ₂, sp_updateAbsEntries_find_ne hne.symm] at hfa; simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hfa
  obtain ⟨A_p_reg, hfa_reg, hregs_reg⟩ := hpipe_regs
  have hAp_eq : A_p_reg = A_pipe := by rw [hpipe_Ω] at hfa_reg; cases hfa_reg; rfl
  subst A_p_reg
  let ts : List SplitPendingTarget := [{ pipeId := pipeId, R_reg := R_reg }]
  unfold LUpd1 LUpd; iintro Hstate Hwp Hframe Hpool
  icases hooks.unfoldB3aSidecar extPin₁ γt γf fr Ω env_exec $$ Hstate with
    ⟨%wit, %sw, %⟨hwf, hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanPay, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret, HsideRest⟩
  have hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin := hwf.reorgOne hreorg_one.to_reorgOne
  irevert Hdag; unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  ihave Hdag0 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec $$ [HdagL]
  · unfold InterpAbsDag
    isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    · iexact HdagL
  icases InterpAbsDag_F_abs_len_eq $$ Hdag0 with ⟨%hF_len, Hdag0⟩
  irevert Hret; unfold CharonExtRetInv; iintro ⟨Hret_list, HwireInv⟩
  have hdet_raw := hooks.detachMutBorrowHole γt γf fr Ω Ω₁ env_exec wit sw outerId idx h_bor ℓ ty_in v_inner ts
      hloan hbor hnotInBor hborTy.1 hvalid.1 (List.isEmpty_iff.mp hvalid.2.1)
      (sp_noBoxDerefIntoMutHole_of_true hvalid.2.2) (by simp [ts]) (by simp [ts])
      (fun t ht => by simp only [ts, List.mem_singleton] at ht; subst ht; exact hreg)
      (Or.inl (by simpa [ts] using hsplitOK)) hupd₁ hwf hcoh hwire huns hmut_d
      (fun t ht r hr => by simp only [ts, List.mem_singleton] at ht; subst ht; exact hcount_pipe r hr)
      (fun t ht => by simp only [ts, List.mem_singleton] at ht; subst ht; exact ⟨A_pipe, hpipe_Ω, hregs_reg, hparent⟩)
  icases hdet_raw $$ Hloc Han Hpoly HanPay Hbdp Hbag Hlb HwireInv HsideRest with Hdet
  irevert Hdet; unfold LUpd1 LUpd; iintro Hdet
  imod Hdet $$ Hframe Hpool with
    ⟨Hframe', Hpool', %a, %F_bor, %llbcLoc', %llbcAnon', %F_loc', %F_anon', %anonApp?',
      %⟨heval_a, hrel_a, hOrig, hInnerCoh, hdet_frac, hanonApp_sub⟩,
      Hpay, Hfrac, Hpin, Hloc₁, Han₁, Hpoly₁, HanPay₁, #Hbdp₁, Hbag, HwireInv', HsideRest⟩
  obtain ⟨hbor_frac, hbor_frac_sym, hsb_frac, hres_frac_sym⟩ := hdet_frac
  have hval_some : valOf env_exec = some a := (hval env_exec a).mpr heval_a
  let vo := (splitPendingByTy R_reg v_inner ty_in).1
  let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
  let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out) else env_pa
  let env_fin := env₁.postMapBack pipeId (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in)
  have hxf_eq : xf env_exec = pure env_fin := by dsimp only [xf]; rw [hval_some]
  irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  icases (OwnValShrOnly_splitPendingByTy_absF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor
      R_reg v_inner ty_in outerEs hreg.2 hvalid.1 hsplitOK hOrig hve) $$ Hfrac with
    ⟨%fs_out, %fs_pipe, %⟨hnp_out, hnp_pipe, hsplit_frac_s⟩, Hout_f, Hpipe_f, Hcompl⟩
  ihave %hlen_out := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out $$ Hout_f
  ihave %hlen_pipe := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
    (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe $$ Hpipe_f
  imod (sp_splitPending_single_after_detach sc hooks extPin₁ extPin₂ wit sw
      a F_bor llbcLoc' llbcAnon' F_loc' F_anon' anonApp?' outerEs fs_out fs_pipe Ψ
      hne hloan hloan₁ huniqOuter₁ hbor hnotInBor hborTy.1 hvalid.1 hsplitOK hreg hupd₁ hupd₂
      hfa_o hve hΩ₂ hpipe huniqPipe hpipe_Ω hparent hcount_pipe hregs_reg hcover_regs (hvo_no_out outerEs hve)
      hwf hwf_fin hwf_c hcoh_d hmut_d hsr_d hio_d hF_len heval_a hrel_a hOrig hInnerCoh
      ⟨hbor_frac, hbor_frac_sym, hsb_frac, hres_frac_sym⟩ hanonApp_sub hnp_out hnp_pipe hsplit_frac_s
      rfl hExtPin ⟨hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩) $$
      Hframe' Hψ Hpay Hpin Hout_f Hpipe_f Hcompl Hdag0 HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb
      Hret_list HwireInv' Hloc₁ Han₁ Hpoly₁ HanPay₁ Hbdp₁ Hsglob HsideRest with ⟨Hframe'', Hres⟩
  imodintro; iframe Hframe'' Hpool'; iexact Hres

/-- Default-hook specialization of `ReorgOneWithEnv_splitPendingMutBorrow_sound_ext`. -/
theorem ReorgOneWithEnv_splitPendingMutBorrow_sound
    (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : SplitPendingB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in)) (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in)) (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true ∧ ty_in.flatMut = true)
    (hvalid : v_inner.canSplitPendingMut = true ∧ (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true) (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) (huniqPipe : Ω₂.UniqueAbsAt pipeId) (hparent : outerId ∈ A_pipe.parents)
    (hcount_pipe : ∀ r ∈ R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∃ A_p, Ω.findAbs? pipeId = some A_p ∧ ∀ r ∈ R_reg, r ∈ A_p.regions)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ R_reg)
    (hvo_no_out : ∀ outerEs, valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      outerEs.flatMap absOutKeysOfEntry = [])
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_inner ty_in a) :
    let Ω_fin := Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match valOf env with
      | none => Aeneas.ITree.ub "missing splitPendingMutBorrow value"
      | some a =>
        let vo := (splitPendingByTy R_reg v_inner ty_in).1
        let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
        let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out) else env_pa
        pure (env₁.postMapBack pipeId (splitPendingPostMap sc.ctx (env.innerOrigin ℓ) R_reg v_inner ty_in))
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω_fin env')) :=
  ReorgOneWithEnv_splitPendingMutBorrow_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ valOf hne
    hloan huniqOuter hbor hnotInBor hborTy hvalid hsplitOK hreg hupd₁ huniqBor hupd₂ hpipe huniqPipe
    hparent hcount_pipe hpipe_regs hcover_regs hvo_no_out hval (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end SplitPendingMutBorrowSound

/-! ## Section 3: `ReorgOneWithEnv.splitPendingMutBorrowMulti` Soundness & Dispatcher -/

section SplitPendingMutBorrowMultiSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Uniform `LUpd1` ghost-step soundness for `ReorgOneWithEnv.splitPendingMutBorrowMulti`
    with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`. -/
theorem ReorgOneWithEnv_splitPendingMutBorrowMulti_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : SplitPendingB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in))
    (htargets_ne : targets ≠ []) (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (htargets_reg : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) (hnes : ∀ t ∈ targets, outerId ≠ t.pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in)) (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true ∧ ty_in.nestedMutShapeOk = true)
    (hvalid : v_inner.canSplitPendingMut = true ∧ (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (htargetNoOverlap : ∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents)
    (hcount_pipes : ∀ t ∈ targets, ∀ r ∈ t.R_reg,
      Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ ∀ r ∈ t.R_reg, r ∈ A_p.regions)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ targets.flatMap SplitPendingTarget.R_reg)
    (hvo_no_out : ∀ outerEs, valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs →
      outerEs.flatMap absOutKeysOfEntry = [])
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_inner ty_in a)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        (fs_out : List AbsEntryFrac) (fs_t_of : SplitPendingTarget → List AbsEntryFrac),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ B₀ ∈ Ω.abs, B₀.entries.length = (F_abs B₀.id).length) →
      (Ω.abs.map RegionAbs.id).Nodup →
      (∀ outerEs, valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs → outerEs.length = fs_out.length) →
      let Ω_fin := updateAbsListMultiSplit Ω₂ targets v_inner ty_in
      let ectx' := dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) targets (some ty_in)
      let F_abs' := fun bid =>
        if bid == outerId then (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1)
        else match targets.find? (fun t => t.pipeId == bid) with
          | some t => F_abs bid ++ fs_t_of t
          | none => F_abs bid
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω_fin L S slotRes U edges ectx' F_abs' shrReqs extRet) :
    let Ω_fin := updateAbsListMultiSplit Ω₂ targets v_inner ty_in
    let R_all := targets.flatMap SplitPendingTarget.R_reg
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match valOf env with
      | none => Aeneas.ITree.ub "missing splitPendingMutBorrowMulti value"
      | some a =>
        let vo := (splitPendingByTyDag R_all v_inner ty_in).1
        let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
        let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_all v_inner ty_in a).union m_out) else env_pa
        let ℓ_orig := env.innerOrigin ℓ
        pure (targets.foldl (fun envAcc t => envAcc.postMapBack t.pipeId (splitPendingPostMap sc.ctx ℓ_orig t.R_reg v_inner ty_in)) env₁)
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω_fin env' extPin₂)) := by
  intro Ω_fin R_all xf
  have hreorg_one :=
    ReorgOneWithEnv.splitPendingMutBorrowMulti valOf htargets_ne htargets_nd htargets_disj htargets_reg
      hnes hloan huniqOuter hbor hnotInBor hborTy hvalid hsplitOK htargetNoOverlap hupd₁ huniqBor hupd₂
      hpipes hcount_pipes hpipe_regs hcover_regs
      (fun outerEs h => by simpa [sp_symAbsOutKeys_eq] using hvo_no_out outerEs h) hval
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  have huniqOuter₁ : Ω₁.UniqueAbsAt outerId := by simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqOuter
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have hpipe_regs_full : ∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents := by
    intro t ht
    obtain ⟨A_p, hf, hr⟩ := hpipe_regs t ht
    obtain ⟨A_pipe, hpipe_t, _, hpar⟩ := hpipes t ht
    rw [hΩ₂, sp_updateAbsEntries_find_ne (hnes t ht).symm] at hpipe_t
    have hfa₁ : Ω.findAbs? t.pipeId = some A_pipe := by simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hpipe_t
    rw [hf] at hfa₁; cases hfa₁; exact ⟨A_p, hf, hr, hpar⟩
  unfold LUpd1 LUpd; iintro Hstate Hwp Hframe Hpool
  icases hooks.unfoldB3aSidecar extPin₁ γt γf fr Ω env_exec $$ Hstate with
    ⟨%wit, %sw, %⟨hwf, hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanPay, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret, HsideRest⟩
  have hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin := hwf.reorgOne hreorg_one.to_reorgOne
  irevert Hdag; unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  ihave Hdag0 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec $$ [HdagL]
  · unfold InterpAbsDag
    isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    · iexact HdagL
  icases InterpAbsDag_F_abs_len_eq $$ Hdag0 with ⟨%hF_len, Hdag0⟩
  irevert Hret; unfold CharonExtRetInv; iintro ⟨Hret_list, HwireInv⟩
  have hdet_raw := hooks.detachMutBorrowHole γt γf fr Ω Ω₁ env_exec wit sw outerId idx h_bor ℓ ty_in v_inner targets
      hloan hbor hnotInBor hborTy.1 hvalid.1 (List.isEmpty_iff.mp hvalid.2.1)
      (sp_noBoxDerefIntoMutHole_of_true hvalid.2.2) htargets_nd htargets_disj htargets_reg
      (Or.inr hsplitOK) hupd₁ hwf hcoh hwire huns hmut_d hcount_pipes hpipe_regs_full
  icases hdet_raw $$ Hloc Han Hpoly HanPay Hbdp Hbag Hlb HwireInv HsideRest with Hdet
  irevert Hdet; unfold LUpd1 LUpd; iintro Hdet
  imod Hdet $$ Hframe Hpool with
    ⟨Hframe', Hpool', %a, %F_bor, %llbcLoc', %llbcAnon', %F_loc', %F_anon', %anonApp?',
      %⟨heval_a, hrel_a, hOrig, hInnerCoh, hdet_frac, hanonApp_sub⟩,
      Hpay, Hfrac, Hpin, Hloc₁, Han₁, Hpoly₁, HanPay₁, #Hbdp₁, Hbag, HwireInv', HsideRest⟩
  obtain ⟨hbor_frac, hbor_frac_sym, hsb_frac, hres_frac_sym⟩ := hdet_frac
  have hval_some : valOf env_exec = some a := (hval env_exec a).mpr heval_a
  let vo := (splitPendingByTyDag R_all v_inner ty_in).1
  let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
  let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_all v_inner ty_in a).union m_out) else env_pa
  let env_fin := targets.foldl (fun envAcc t =>
    envAcc.postMapBack t.pipeId (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in)) env₁
  have hxf_eq : xf env_exec = pure env_fin := by dsimp only [xf]; rw [hval_some]
  irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  icases (OwnValShrOnly_splitPendingByTyDag_multiF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor
      targets v_inner ty_in outerEs htargets_disj (fun t ht => (htargets_reg t ht).2)
      hvalid.1 hsplitOK hOrig hve) $$ Hfrac with
    ⟨%fs_out, %fss_pipes, %⟨hl_pipes, hnp_out, hnp_pipes, hsplit_frac_m⟩, Hout_f, Hpipes_f_raw, Hcompl⟩
  ihave %hlen_out := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out $$ Hout_f
  let fs_t_of : SplitPendingTarget → List AbsEntryFrac := fun t => ((targets.zip fss_pipes).find? (fun p => p.1 == t)).elim [] Prod.snd
  have hlen_pipes_step :
      ([∗list] p ∈ targets.zip fss_pipes,
        InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ⊢@{IProp GF}
      ⌜∀ t ∈ targets, (splitPendingByTyDag t.R_reg v_inner ty_in).2.length = (fs_t_of t).length⌝ ∗
      ([∗list] p ∈ targets.zip fss_pipes,
        InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) := by
    have haux : ∀ (xs : List SplitPendingTarget) (ys : List (List AbsEntryFrac)),
        xs.length = ys.length →
        ([∗list] p ∈ xs.zip ys, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ⊢@{IProp GF}
        ⌜∀ p ∈ xs.zip ys, (splitPendingByTyDag p.1.R_reg v_inner ty_in).2.length = p.2.length⌝ ∗
        ([∗list] p ∈ xs.zip ys, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) := by
      intro xs; induction xs with
      | nil =>
        intro ys hlen; cases ys
        · iintro H
          isplitr
          · ipureintro; intro _ h; cases h
          · iexact H
        · simp at hlen
      | cons x xs ih =>
        intro ys hlen; cases ys with | nil => simp at hlen | cons y ys =>
        simp only [List.zip_cons_cons]
        iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
        ihave %hl_hd := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          (splitPendingByTyDag x.R_reg v_inner ty_in).2 y $$ Hhd
        icases (ih ys (Nat.succ.inj hlen)) $$ Htl with ⟨%hl_tl, Htl'⟩
        isplitr
        · ipureintro; intro p hp; rcases List.mem_cons.mp hp with rfl | hm; exact hl_hd; exact hl_tl p hm
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd Htl'
    refine (haux targets fss_pipes hl_pipes.symm).trans ?_
    iintro ⟨%hmem, H⟩; isplitr
    · ipureintro; intro t ht
      obtain ⟨fs_p, hfs_m⟩ := sp_zip_mem_exists hl_pipes ht
      dsimp only [fs_t_of]
      rw [sp_zip_mem_find? v_inner ty_in targets fss_pipes htargets_nd t ht fs_p hfs_m]
      exact hmem (t, fs_p) hfs_m
    · iexact H
  icases hlen_pipes_step $$ Hpipes_f_raw with ⟨%hlen_pipe, Hpipes_f_raw⟩
  icases (hooks.relayMulti γt Ω env_exec wit sw ℓ ty_in v_inner targets a outerEs fs_out fs_t_of
      htargets_disj htargets_reg hvalid.1 hsplitOK htargetNoOverlap hve heval_a hrel_a hlen_out hlen_pipe
      (hvo_no_out outerEs hve)) $$ Hpin with
    ⟨%P_outer, %P_target, Hpo, Hpts, %⟨hrelay_out_p, hrelay_p⟩⟩
  have hloans_sub := splitPending_allLoans_sub_multi hwf.partialWF hloan hbor hvalid.1 hsplitOK hupd₁ hupd₂
  have hmut_sub := splitPending_hasLoanMutAt_sub_multi hloan hbor hsplitOK hupd₁ hupd₂
  ihave Hdag₁ := (splitPending_interpAbsDag_of_write_bot hbor hupd₁) $$ Hdag0
  have hwire_perm : ∀ t ∈ targets,
      (((wit.ectx.innerOut t.pipeId).filter (fun p => p.1 == env_exec.innerOrigin ℓ && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
        (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in) := fun t ht => by
    obtain ⟨A_pipe, hpipe_t, _, hpar_t⟩ := hpipes t ht
    rw [hΩ₂, sp_updateAbsEntries_find_ne (hnes t ht).symm] at hpipe_t
    have hpipe_Ω : Ω.findAbs? t.pipeId = some A_pipe := by simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hpipe_t
    obtain ⟨A_p_reg, hfa_reg, hregs_reg⟩ := hpipe_regs t ht
    have hAp_eq : A_p_reg = A_pipe := by rw [hpipe_Ω] at hfa_reg; cases hfa_reg; rfl
    subst hAp_eq
    exact splitPending_charonWire_hwire_perm hwf_c hwire hloan hborTy.1 hpipe_Ω hpar_t hregs_reg (htargets_reg t ht)
      (hcount_pipes t ht)
  have hfind_uniq : ∀ t ∈ targets, targets.find? (fun t' => t'.pipeId == t.pipeId) = some t :=
    fun t ht => sp_targets_find_uniq htargets_nd ht
  let F_abs' : AbsId → List AbsEntryFrac := fun bid =>
    if bid == outerId then (wit.F_abs outerId).take idx ++ fs_out ++ (wit.F_abs outerId).drop (idx + 1)
    else match targets.find? (fun t => t.pipeId == bid) with | some t => wit.F_abs bid ++ fs_t_of t | none => wit.F_abs bid
  have hF_pipe : ∀ t ∈ targets, F_abs' t.pipeId = wit.F_abs t.pipeId ++ fs_t_of t := fun t ht => by
    simp only [F_abs', beq_false_of_ne (hnes t ht).symm, Bool.false_eq_true, ↓reduceIte, hfind_uniq t ht]
  have hF_other : ∀ bid, bid ≠ outerId → (∀ t ∈ targets, bid ≠ t.pipeId) → F_abs' bid = wit.F_abs bid := fun bid hbo hbt => by
    simp only [F_abs', beq_false_of_ne hbo, Bool.false_eq_true, ↓reduceIte,
      List.find?_eq_none.mpr fun t ht hb => hbt t ht (beq_iff_eq.mp hb).symm]
  ihave Hdag_fin := (InterpAbsDag_splitPendingMutBorrowMulti (F_abs' := F_abs') a fs_out fs_t_of
    P_outer P_target hnes htargets_nd hloan₁ huniqOuter₁ hsplitOK hupd₂
    (fun t ht => let ⟨Ap, hf, hu, _⟩ := hpipes t ht; ⟨Ap, hf, hu⟩)
    (splitPending_hne_pre_suf hwf.countingWF hloan hupd₁)
    (fun outerEs' hve' => by rw [hve] at hve'; cases hve'; exact hlen_out)
    (splitPending_hm_outer_disj true R_all hwf.countingWF hbor hsplitOK hupd₁) hrel_a
    (fun outerEs' hve' m_out => by rw [hve] at hve'; cases hve'; exact hrelay_out_p m_out) hlen_pipe (by simp [F_abs']) hF_pipe hF_other hwire_perm
    (fun t ht _ hpipe_t => splitPending_hdisj_out true t.R_reg R_all wit.ectx (env_exec.innerOrigin ℓ) targets
      hwf.countingWF hbor hsplitOK hupd₁ hupd₂ hpipe_t (htargets_reg t ht).2 (hnes t ht))
    (splitPending_projSlotTyCoherent_multi hcoh_d hloan hbor hsplitOK hupd₁ hupd₂)
    (hooks.mutLoanCoherentFin wit hwf hwf_fin hcoh huns hmut_d hInnerCoh
      (sp_mutLoanCoherent_multi_entries hwf.partialWF.allUniqueAbs hnes hloan hsplitOK hupd₁ hupd₂ hpipes)
      hmut_sub) (hsr_d.mono_active hloans_sub)
    (fun ℓ' hℓ' => hio_d ℓ' (hloans_sub ℓ' hℓ')) (fun t ht m_out => hrelay_p t ht m_out)) $$ Hpay Hpo Hpts Hdag₁
  have hloc_fin : Ω_fin.locals = Ω₁.locals := by dsimp only [Ω_fin, updateAbsListMultiSplit]; rw [hΩ₂]; rfl
  have han_fin : Ω_fin.anons = Ω₁.anons := by dsimp only [Ω_fin, updateAbsListMultiSplit]; rw [hΩ₂]; rfl
  have hstat_fin : Ω_fin.staticLoans = Ω.staticLoans := by
    dsimp only [Ω_fin, updateAbsListMultiSplit]
    exact (SymLoanTarget.replaceWithVal?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  have henv_vals : env_fin.vals = env_exec.vals := by
    suffices h : ∀ (xs : List SplitPendingTarget) (e₀ : SymExecEnv sc.ctx), (xs.foldl (fun envAcc t =>
        envAcc.postMapBack t.pipeId (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in)) e₀).vals = e₀.vals from by
      dsimp only [env_fin]; rw [h targets env₁]; dsimp only [env₁, env_pa]; cases vo.hasBorrows <;> rfl
    intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
  have henv_orig : env_fin.innerOrigin = env_exec.innerOrigin := by
    suffices h : ∀ (xs : List SplitPendingTarget) (e₀ : SymExecEnv sc.ctx), (xs.foldl (fun envAcc t =>
        envAcc.postMapBack t.pipeId (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in)) e₀).innerOrigin = e₀.innerOrigin from by
      dsimp only [env_fin]; rw [h targets env₁]; dsimp only [env₁, env_pa]; cases vo.hasBorrows <;> rfl
    intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
  ihave Hloc_fin : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω_fin $$ [Hloc₁]
  · { unfold OwnLocalSlots; rw [hloc_fin]; iexact Hloc₁ }
  ihave Han_fin : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω_fin $$ [Han₁]
  · { unfold OwnAnonSlots; rw [han_fin]; iexact Han₁ }
  ihave Hbdp_fin := (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? llbcLoc' llbcAnon' hloc_fin.symm han_fin.symm) $$ Hbdp₁
  let pipes := (targets.zip fss_pipes).map fun p => (p.1.pipeId, (splitPendingByTyDag p.1.R_reg v_inner ty_in).2, p.2)
  have ⟨hfst_p, hsum_p, hnp_pipes', Hsep_p⟩ := sp_zip_pipes_aux sc.env wit.L wit.Γ wit.Γ_symB wit.S γt v_inner ty_in targets fss_pipes hl_pipes
  ihave Hpipes_f := Hsep_p $$ Hpipes_f_raw
  have hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
    dsimp only [Ω_fin, updateAbsListMultiSplit]; rw [hΩ₂]; simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
    rw [← SymHole.write?_abs_eq hupd₁]
    exact List.ext_getElem (by simp) fun i hi _ => by simp only [List.getElem_map]; split <;> (try split) <;> simp
  have hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid := by
    intro aid hao hap
    have hnone : targets.find? (fun t => t.pipeId == aid) = none := List.find?_eq_none.mpr fun t ht hb => by
      rcases List.mem_map.mp (hfst_p.symm ▸ List.mem_map.mpr ⟨t, ht, beq_iff_eq.mp hb⟩) with ⟨p, hp, hpe⟩; exact hap p hp hpe.symm
    dsimp only [Ω_fin, updateAbsListMultiSplit, SymState.findAbs?]
    rw [sp_findAbs?_map_preserve (fun B => by cases targets.find? _ <;> rfl)]
    rw [← SymState.findAbs?, hΩ₂, sp_updateAbsEntries_find_ne hao, SymState.findAbs?]
    cases hf : Ω₁.findAbs? aid with
    | none =>
      simp only [SymState.findAbs?] at hf ⊢
      rw [hf]; simp only [Option.map_none, SymHole.write?_abs_eq hupd₁] at hf ⊢; exact hf.symm
    | some A =>
      have hAid : A.id = aid := os_findAbs?_id hf
      simp only [SymState.findAbs?] at hf ⊢
      rw [hf]; simp only [Option.map_some, hAid, hnone]
      rw [SymHole.write?_abs_eq hupd₁] at hf; exact hf.symm
  have hΩ_fin_outer : ∀ A_o', Ω.findAbs? outerId = some A_o' →
      Ω_fin.findAbs? outerId = some { A_o' with entries := A_o'.entries.take idx ++ outerEs ++ A_o'.entries.drop (idx + 1) } := by
    intro A_o' hfa'
    have hfa_eq : Ω₁.findAbs? outerId = some A_o' := by simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hfa'
    rw [hfa_o] at hfa_eq; cases hfa_eq
    have hnone : targets.find? (fun t => t.pipeId == outerId) = none := List.find?_eq_none.mpr fun t ht hb => hnes t ht (beq_iff_eq.mp hb).symm
    dsimp only [Ω_fin, updateAbsListMultiSplit, SymState.findAbs?]
    rw [sp_findAbs?_map_preserve (fun B => by cases targets.find? _ <;> rfl)]
    rw [← SymState.findAbs?, hΩ₂, sp_updateAbsEntries_find_self hfa_o]
    simp [os_findAbs?_id hfa_o, hnone]
  have hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p', Ω.findAbs? p.1 = some A_p' →
      Ω_fin.findAbs? p.1 = some { A_p' with entries := A_p'.entries ++ p.2.1 } := by
    intro p hp A_p' hfa'; simp only [pipes, List.mem_map] at hp; rcases hp with ⟨⟨t, fs_p⟩, hmem, rfl⟩
    have ht := (List.of_mem_zip hmem).1
    dsimp only [Ω_fin, updateAbsListMultiSplit, SymState.findAbs?]
    rw [sp_findAbs?_map_preserve (fun B => by cases targets.find? _ <;> rfl)]
    rw [← SymState.findAbs?, hΩ₂, sp_updateAbsEntries_find_ne (hnes t ht).symm]
    have hfa₁ : Ω₁.findAbs? t.pipeId = some A_p' := by simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hfa'
    rw [hfa₁]; simp [os_findAbs?_id hfa₁, hfind_uniq t ht]
  ihave Hret' : CharonExtRetInv wit.callShrBag.relays wit.extShrRetired
      (dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) targets (some ty_in)) $$ [Hret_list HwireInv']
  · { unfold CharonExtRetInv; isplitl [Hret_list]
      · iexact Hret_list
      · iexact HwireInv' }
  imod (hooks.finishSplitPending extPin₁ extPin₂ wit sw hwf hwf_fin hloc_fin han_fin hstat_fin henv_vals henv_orig
      hloans_sub hmut_sub hbor hnotInBor hupd₁ hborTy.1 hvalid.1 (sp_evalSymVal_canSplit_hasLoans_false heval_a hvalid.1) hOrig
      (Or.inr ⟨htargets_ne, htargets_nd, htargets_disj, htargets_reg, hsplitOK, hve, hfst_p, fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨⟨t, _⟩, hm, rfl⟩
        exact ⟨t, (List.of_mem_zip hm).1, rfl, rfl⟩⟩)
      ⟨hbor_frac, hbor_frac_sym, hsb_frac,
        (fun ℓ_phys => by rw [hsum_p wit.S.ownsSnapFn wit.L ℓ_phys]; exact hsplit_frac_m wit.S.ownsSnapFn wit.L ℓ_phys),
        (fun ℓ_sym => by rw [hsum_p (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_sym]; exact hsplit_frac_m (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_sym),
        hres_frac_sym⟩ hnp_out (hnp_pipes' hnp_pipes)
      hloan hcount_pipes hpipe_regs_full hcover_regs (hvo_no_out outerEs hve)
      (by rw [hfst_p]; exact htargets_nd)
      (fun p hp => by simp only [List.mem_map] at hp; rcases hp with ⟨⟨t, _⟩, hmem, rfl⟩; exact hnes t (List.of_mem_zip hmem).1)
      hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe (by simp [F_abs'])
      (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨⟨t, fs_p⟩, hmem, rfl⟩
        have ht := (List.of_mem_zip hmem).1; rw [hF_pipe t ht]; dsimp only [fs_t_of]
        rw [sp_zip_mem_find? v_inner ty_in targets fss_pipes htargets_nd t ht fs_p hmem])
      (fun bid hbo hbp => hF_other bid hbo fun t ht hb => by
        rcases List.mem_map.mp (hfst_p.symm ▸ List.mem_map.mpr ⟨t, ht, hb.symm⟩) with ⟨p, hp, hpe⟩; exact hbp p hp hpe.symm)
      rfl hanonApp_sub
      (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired fs_out fs_t_of
        hwf hF_len hwf.partialWF.allUniqueAbs (fun _ hve' => by rw [hve] at hve'; cases hve'; exact hlen_out))) $$
      Hout_f Hpipes_f Hcompl Hdag_fin HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret' Hloc_fin Han_fin
      Hpoly₁ HanPay₁ Hbdp_fin Hsglob HsideRest
      %⟨hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩ with Hstate'
  imodintro; iframe Hframe' Hpool'; iexists env_fin; iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_splitPendingMutBorrowMulti_sound_ext`. -/
theorem ReorgOneWithEnv_splitPendingMutBorrowMulti_sound
    (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : SplitPendingB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in))
    (htargets_ne : targets ≠ []) (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (htargets_reg : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) (hnes : ∀ t ∈ targets, outerId ≠ t.pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in)) (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true ∧ ty_in.nestedMutShapeOk = true)
    (hvalid : v_inner.canSplitPendingMut = true ∧ (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (htargetNoOverlap : ∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents)
    (hcount_pipes : ∀ t ∈ targets, ∀ r ∈ t.R_reg,
      Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ ∀ r ∈ t.R_reg, r ∈ A_p.regions)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ targets.flatMap SplitPendingTarget.R_reg)
    (hvo_no_out : ∀ outerEs, valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs →
      outerEs.flatMap absOutKeysOfEntry = [])
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_inner ty_in a) :
    let Ω_fin := updateAbsListMultiSplit Ω₂ targets v_inner ty_in
    let R_all := targets.flatMap SplitPendingTarget.R_reg
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match valOf env with
      | none => Aeneas.ITree.ub "missing splitPendingMutBorrowMulti value"
      | some a =>
        let vo := (splitPendingByTyDag R_all v_inner ty_in).1
        let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
        let env₁ := if vo.hasBorrows then env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap sc.ctx R_all v_inner ty_in a).union m_out) else env_pa
        let ℓ_orig := env.innerOrigin ℓ
        pure (targets.foldl (fun envAcc t => envAcc.postMapBack t.pipeId (splitPendingPostMap sc.ctx ℓ_orig t.R_reg v_inner ty_in)) env₁)
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω_fin env')) :=
  ReorgOneWithEnv_splitPendingMutBorrowMulti_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ valOf
    htargets_ne htargets_nd htargets_disj htargets_reg hnes hloan huniqOuter hbor hnotInBor hborTy hvalid
    hsplitOK htargetNoOverlap hupd₁ huniqBor hupd₂ hpipes hcount_pipes hpipe_regs hcover_regs hvo_no_out hval
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

private theorem sp_outer_zip_pres (es outerEs : List AbsProjEntry) (fs fs_out : List AbsEntryFrac)
    (idx : Nat) (ℓ_m : LLBC.Loan) (ty_m : SymTy) (ℓ₀ : LLBC.Loan) (τ₀ : SymTy) (q₀ : AbsEntryFrac)
    (hget : es[idx]? = some (.loanMut ℓ_m ty_m)) (hlen : es.length = fs.length)
    (hlen_out : outerEs.length = fs_out.length)
    (hm : (.borrowShr ℓ₀ τ₀, q₀) ∈ es.zip fs) :
    (.borrowShr ℓ₀ τ₀, q₀) ∈ (es.take idx ++ outerEs ++ es.drop (idx + 1)).zip (fs.take idx ++ fs_out ++ fs.drop (idx + 1)) := by
  have ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
  have hlt_fs : idx < fs.length := hlen ▸ hlt
  have hlen_take : (es.take idx).length = (fs.take idx).length := by
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left (Nat.le_of_lt hlt_fs)]
  have hsplit_es : es = es.take idx ++ [.loanMut ℓ_m ty_m] ++ es.drop (idx + 1) := by
    have h1 := List.take_append_drop idx es
    have h2 : es.drop idx = .loanMut ℓ_m ty_m :: es.drop (idx + 1) := by rw [List.drop_eq_getElem_cons hlt, hget_eq]
    have h3 : [.loanMut ℓ_m ty_m] ++ es.drop (idx + 1) = .loanMut ℓ_m ty_m :: es.drop (idx + 1) := rfl
    rw [h2, ← h3] at h1; exact h1.symm.trans (List.append_assoc _ _ _).symm
  have hsplit_fs : fs = fs.take idx ++ [fs[idx]'hlt_fs] ++ fs.drop (idx + 1) := by
    have h1 := List.take_append_drop idx fs
    have h2 : fs.drop idx = fs[idx]'hlt_fs :: fs.drop (idx + 1) := List.drop_eq_getElem_cons hlt_fs
    have h3 : [fs[idx]'hlt_fs] ++ fs.drop (idx + 1) = fs[idx]'hlt_fs :: fs.drop (idx + 1) := rfl
    rw [h2, ← h3] at h1; exact h1.symm.trans (List.append_assoc _ _ _).symm
  rw [hsplit_es, hsplit_fs, List.append_assoc, List.append_assoc,
      List.zip_append hlen_take, List.singleton_append, List.singleton_append, List.zip_cons_cons, List.mem_append] at hm
  rw [List.append_assoc, List.append_assoc, List.zip_append hlen_take, List.zip_append hlen_out,
      List.mem_append, List.mem_append]
  rcases hm with hpre | hm'
  · exact Or.inl hpre
  · rcases List.mem_cons.mp hm' with hmid | hsuf
    · cases hmid
    · exact Or.inr (Or.inr hsuf)

/-- Combined `M50` dispatcher with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`
    covering both `ReorgOneWithEnv.splitPendingMutBorrow` and `ReorgOneWithEnv.splitPendingMutBorrowMulti`,
    establishing exact `F_abs'` zip preservation for `.borrowShr` entries under
    `B.entries.length = (F_abs B.id).length`. -/
theorem ReorgOneWithEnv_splitPending_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : SplitPendingB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩))
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet ectx' F_abs',
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∃ ℓ ts ty_in?, ectx' = dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) ts ty_in?) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L S slotRes U edges ectx' F_abs' shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  rcases hisSplit with
    ⟨Ω₁, Ω₂, outerId, pipeId, idx, h_bor, ℓ, ty_in, v_inner, R_reg, A_pipe, valOf,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, heq⟩ |
    ⟨Ω₁, Ω₂, outerId, idx, h_bor, ℓ, ty_in, v_inner, targets, valOf,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, heq⟩
  · cases heq
    have hs := ReorgOneWithEnv_splitPendingMutBorrow_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
      (fun outerEs h => by simpa [sp_symAbsOutKeys_eq] using h19 outerEs h) h20 (by
        intro L S sr U ed ec Fa sh er fs_out fs_pipe hwf hF_len hnd hout_len; dsimp only; intro hex
        have h2' : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
          simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq h10] using h2
        obtain ⟨A_o, outerEs, hfa_o, hget_o, _, _, hve, rfl⟩ := splitPending_absHole_read_replace h2' h12
        have hAo_mem : A_o ∈ Ω.abs := by rw [← SymHole.write?_abs_eq h10]; exact sp_findAbs?_mem hfa_o
        have hAo_id : A_o.id = outerId := os_findAbs?_id hfa_o
        have hAp_Ω : Ω.findAbs? pipeId = some A_pipe := by
          have h13' := h13; rw [sp_updateAbsEntries_find_ne h1.symm] at h13'
          simpa [SymState.findAbs?, SymHole.write?_abs_eq h10] using h13'
        have hAp_mem : A_pipe ∈ Ω.abs := sp_findAbs?_mem hAp_Ω
        have hAp_id : A_pipe.id = pipeId := os_findAbs?_id hAp_Ω
        refine hExtPin L S sr U ed ec Fa sh er _ _ hwf (fun B hB B₀ hB₀ hid ℓ₀ τ₀ q₀ hz => ?_)
          ⟨ℓ, [{ pipeId := pipeId, R_reg := R_reg }], some ty_in, rfl⟩ hex
        have hlen : B₀.entries.length = (Fa B₀.id).length := hF_len B₀ hB₀
        simp only [SymState.updateAbsEntries, List.mem_map] at hB
        rcases hB with ⟨C, ⟨D, hD, rfl⟩, rfl⟩
        rw [SymHole.write?_abs_eq h10] at hD
        by_cases hdo : D.id = outerId
        · have hne_dp : D.id ≠ pipeId := hdo ▸ h1
          have hD_eq : D = A_o := sp_mem_abs_eq_of_nodup hnd hD hAo_mem (hdo.trans hAo_id.symm)
          cases hD_eq
          simp only [beq_iff_eq.mpr hAo_id, beq_false_of_ne hne_dp, Bool.false_eq_true, ↓reduceIte] at hid ⊢
          have hB₀_eq : B₀ = A_o := sp_mem_abs_eq_of_nodup hnd hB₀ hAo_mem hid.symm
          cases hB₀_eq; rw [hAo_id] at hz hlen
          exact sp_outer_zip_pres A_o.entries outerEs (Fa outerId) fs_out idx ℓ ty_in ℓ₀ τ₀ q₀
            hget_o hlen (hout_len outerEs hve) hz
        · by_cases hdp : D.id = pipeId
          · have hD_eq : D = A_pipe := sp_mem_abs_eq_of_nodup hnd hD hAp_mem (hdp.trans hAp_id.symm)
            cases hD_eq
            simp only [beq_false_of_ne hdo, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hAp_id] at hid ⊢
            have hB₀_eq : B₀ = A_pipe := sp_mem_abs_eq_of_nodup hnd hB₀ hAp_mem hid.symm
            cases hB₀_eq; rw [hAp_id] at hz hlen
            rw [List.zip_append hlen, List.mem_append]; exact Or.inl hz
          · simp only [beq_false_of_ne hdo, beq_false_of_ne hdp, Bool.false_eq_true, ↓reduceIte] at hid ⊢
            have hB₀_eq : B₀ = D := sp_mem_abs_eq_of_nodup hnd hB₀ hD hid.symm
            cases hB₀_eq; exact hz)
    dsimp only at hs
    cases hmv : valOf env_exec <;> (simp only [hmv] at hs ⊢; exact hs)
  · cases heq
    have hs := ReorgOneWithEnv_splitPendingMutBorrowMulti_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      (fun outerEs h => by simpa [sp_symAbsOutKeys_eq] using h21 outerEs h) h22 (by
        intro L S sr U ed ec Fa sh er fs_out fs_t_of hwf hF_len hnd hout_len; dsimp only; intro hex
        have h7' : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
          simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq h14] using h6
        obtain ⟨A_o, outerEs, hfa_o, hget_o, _, _, hve, rfl⟩ := splitPending_absHole_read_replace h7' h16
        have hAo_mem : A_o ∈ Ω.abs := by rw [← SymHole.write?_abs_eq h14]; exact sp_findAbs?_mem hfa_o
        have hAo_id : A_o.id = outerId := os_findAbs?_id hfa_o
        refine hExtPin L S sr U ed ec Fa sh er _ _ hwf (fun B hB B₀ hB₀ hid ℓ₀ τ₀ q₀ hz => ?_) ⟨ℓ, targets, some ty_in, rfl⟩ hex
        have hlen : B₀.entries.length = (Fa B₀.id).length := hF_len B₀ hB₀
        simp only [updateAbsListMultiSplit, SymState.updateAbsEntries, List.mem_map] at hB
        rcases hB with ⟨C, ⟨D, hD, rfl⟩, rfl⟩
        rw [SymHole.write?_abs_eq h14] at hD
        by_cases hdo : D.id = outerId
        · have hD_eq : D = A_o := sp_mem_abs_eq_of_nodup hnd hD hAo_mem (hdo.trans hAo_id.symm)
          cases hD_eq
          have hnone : targets.find? (fun t => t.pipeId == A_o.id) = none :=
            List.find?_eq_none.mpr fun t ht hb => h5 t ht (hAo_id ▸ (beq_iff_eq.mp hb).symm)
          simp only [beq_iff_eq.mpr hAo_id, ↓reduceIte, hnone] at hid ⊢
          have hB₀_eq : B₀ = A_o := sp_mem_abs_eq_of_nodup hnd hB₀ hAo_mem hid.symm
          cases hB₀_eq; rw [hAo_id] at hz hlen
          exact sp_outer_zip_pres A_o.entries outerEs (Fa outerId) fs_out idx ℓ ty_in ℓ₀ τ₀ q₀
            hget_o hlen (hout_len outerEs hve) hz
        · simp only [beq_false_of_ne hdo, Bool.false_eq_true, ↓reduceIte] at hid ⊢
          cases hf : targets.find? (fun t => t.pipeId == D.id) with
          | none =>
            simp only [hf] at hid ⊢
            have hB₀_eq : B₀ = D := sp_mem_abs_eq_of_nodup hnd hB₀ hD hid.symm
            cases hB₀_eq; simp only [beq_false_of_ne hdo, Bool.false_eq_true, ↓reduceIte]; exact hz
          | some t =>
            simp only [hf] at hid ⊢
            have hB₀_eq : B₀ = D := sp_mem_abs_eq_of_nodup hnd hB₀ hD hid.symm
            cases hB₀_eq
            simp only [beq_false_of_ne hdo, Bool.false_eq_true, ↓reduceIte]
            rw [List.zip_append hlen, List.mem_append]; exact Or.inl hz)
    dsimp only at hs
    cases hmv : valOf env_exec <;> (simp only [hmv] at hs ⊢; exact hs)

/-- Default-hook specialization of `ReorgOneWithEnv_splitPending_sound_ext`. -/
theorem ReorgOneWithEnv_splitPending_sound
    (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : SplitPendingB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_splitPending_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ hstep hisSplit
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end SplitPendingMutBorrowMultiSound

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section SplitPendingCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : SplitPendingB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_splitPending_sound sc hooks γt γf fr env_exec TermPost Ψ hstep hisSplit

end SplitPendingCanaries

end Aeneas.IrisWP
