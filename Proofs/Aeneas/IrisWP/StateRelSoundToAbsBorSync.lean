/-
  Phase-2 Extended `ToAbsBackSync` DAG & Dual-`(owns', L')` Fraction Conservation Companion
  (`Aeneas.IrisWP.StateRelSoundToAbsBorSync`, Milestone `M53` Part 3b/3).

  1. **Section 1 (`ToAbsBackSyncDagExt`)**:
     - `InterpAbsDag_of_toAbsListBackSync_ext` & `InterpAbsDag_of_toAbsBackSync_ext`, extending
       `OwnStateDagStateRel` over `InterpAbsDag_mintFreshLoan` to preserve
       `ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧ (ectx.spWireInv ⊢ ectx'.spWireInv)`.
     - `CharonExtRetInv_of_spWireInv`.
  2. **Section 2 (`ToAbsDualFracAndShrDag`)**:
     - `toAbsComplSyms`, `.symB` disjoint-region `Rat` conservation (`toAbs_disjoint_symB_regions_split`),
       dual-`(owns', L')` `OwnValLoanFrac_toAbsF_dual`, per-`A ∈ As` `F_new` partition
       `splitToAbsEntriesF_to_absMap`, and `InterpAbsShrDagEager` append under `symBFreeCoherent`.
  3. **Section 3 (`ToAbsWholeStateConservation`)**:
     - Whole-state `stateShrFracSum{Phys,Sym}`, `stateResOnlyFracSum`, and `RootShrShadowed`
       preservation across `anonToAbs` (`(Ω.eraseAnon u).pushAbsList As`) and `borToAbs`
       (`Ω₁.pushAbsList As` where `h.write? Ω (.bot ty) = some Ω₁`).
-/
import Proofs.Aeneas.IrisWP.StateRelSoundToAbsBorCore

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

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 1: Extended `InterpAbsDag_of_toAbs{,List}BackSync_ext` (`edgeRes` & `spWireInv`) -/

section ToAbsBackSyncDagExt

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem tabs_toAbsBackSyncHeld_mono_entries {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    {As₁ As₂ : List RegionAbs}
    (hsub : ∀ e ∈ As₁.flatMap RegionAbs.entries, e ∈ As₂.flatMap RegionAbs.entries) :
    ∀ v : SymVal,
      ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ v ⊢@{IProp GF}
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ v := by
  have hlist : ∀ gs : List SymVal,
      (∀ g ∈ gs,
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ g ⊢@{IProp GF}
          ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ g) →
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ gs ⊢@{IProp GF}
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ gs := by
    intro gs hgs; induction gs with
    | nil => exact .rfl
    | cons g gs ih =>
      rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
      exact BI.sep_mono (hgs g (.head _)) (ih fun z hz => hgs z (.tail _ hz))
  intro v; induction v using SymVal.ind with
  | box inner ih => rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact hlist fs ih
  | borrowMut ℓ inner ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]
    cases inner with
    | borrowMut ℓ_in _ =>
      refine BI.sep_mono ?_ ih
      iintro Houter %ty_outer %hmem %a Hrel
      have hm_p : ⊢@{IProp GF} ⌜AbsProjEntry.borrowMut ℓ (.ignored ty_outer) ∈ As₂.flatMap RegionAbs.entries⌝ := by
        ipureintro; exact hsub _ hmem
      ihave Hm := hm_p
      iapply Houter $$ %ty_outer Hm %a Hrel
    | loanMut _ _ => exact .rfl
    | _ =>
      iintro H %ty %a %⟨hmem, hev⟩
      iapply H $$ %ty %a
      ipureintro; exact ⟨hsub _ hmem, hev⟩
  | _ => exact .rfl

private theorem tabs_toAbsListBackSyncHeld_mono_entries {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    {As₁ As₂ : List RegionAbs}
    (hsub : ∀ e ∈ As₁.flatMap RegionAbs.entries, e ∈ As₂.flatMap RegionAbs.entries) :
    ∀ fs : List SymVal,
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ fs ⊢@{IProp GF}
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ fs
  | [] => by rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
  | f :: fs => by
    rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
    exact BI.sep_mono
      (tabs_toAbsBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals hsub f)
      (tabs_toAbsListBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals hsub fs)

private theorem tabs_toAbsBackSyncHeld_list_unfold {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    (As : List RegionAbs) {v : SymVal} {fs : List SymVal}
    (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨ (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs)) :
    ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As v ⊢@{IProp GF}
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As fs := by
  rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rw [ToAbsBackSyncHeld.eq_def]

mutual
  private theorem tabs_toAbsBackSyncWF_parents_1 {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω_sync : SymState} {vals : SymValEnv ctx} {isFresh : AbsId → Prop} :
      ∀ {forbiddenIds v As xf}, ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds v As xf → ∀ A ∈ As, A.parents = []
    | _, _, _, _, .empty _ _ | _, _, _, _, .borrowFake _ _ => fun _ hm => by cases hm
    | _, _, _, _, .box h' => tabs_toAbsBackSyncWF_parents_1 h'
    | _, _, _, _, .container _ hl => tabs_toAbsBackSyncWF_parents_2 hl
    | _, _, _, _, .sharedBorrow .. | _, _, _, _, .sharedLoan .. | _, _, _, _, .mutLoan ..
    | _, _, _, _, .mutBorrowPlain .. | _, _, _, _, .mutBorrowLoan ..
    | _, _, _, _, .mutBorrowNested .. | _, _, _, _, .symB .. => fun A hm => by simp only [List.mem_singleton] at hm; subst hm; rfl

  private theorem tabs_toAbsBackSyncWF_parents_2 {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω_sync : SymState} {vals : SymValEnv ctx} {isFresh : AbsId → Prop} :
      ∀ {forbiddenIds fs As xf}, ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds fs As xf → ∀ A ∈ As, A.parents = []
    | _, _, _, _, .nil _ => fun _ hm => by cases hm
    | _, _, _, _, .cons hd tl => fun A hm => (List.mem_append.mp hm).elim (tabs_toAbsBackSyncWF_parents_1 hd A) (tabs_toAbsBackSyncWF_parents_2 tl A)
end

private theorem tabs_find?_id_of_nodup :
    ∀ {xs : List RegionAbs} {B : RegionAbs}, (xs.map RegionAbs.id).Nodup → B ∈ xs → xs.find? (fun X => X.id == B.id) = some B
  | [], _, _, hb => by cases hb
  | X :: xs, B, hnd, hb => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.find?_cons]
    rcases List.mem_cons.mp hb with rfl | htl
    · simp only [beq_self_eq_true]
    · have hne : X.id ≠ B.id := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp only [beq_false_of_ne hne]; exact tabs_find?_id_of_nodup hnd.2 htl

private theorem tabs_foldl_removeBack_eq {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ (xs : List RegionAbs) (e : SymExecEnv ctx),
      (xs.foldl (fun acc B => acc.removeBack B.id) e).vals = e.vals ∧
      (xs.foldl (fun acc B => acc.removeBack B.id) e).innerOrigin = e.innerOrigin ∧
      (xs.foldl (fun acc B => acc.removeBack B.id) e).usedOrigins = e.usedOrigins ∧
      (∀ id, (∀ B ∈ xs, id ≠ B.id) → (xs.foldl (fun acc B => acc.removeBack B.id) e).backs id = e.backs id) ∧
      (∀ B ∈ xs, (xs.foldl (fun acc B => acc.removeBack B.id) e).backs B.id = fun _ => pure (SlotValMap.empty ctx))
  | [], e => ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | B :: Bs, e => by
    simp only [List.foldl_cons]
    obtain ⟨hv, hio, hus, hne, hmem⟩ := tabs_foldl_removeBack_eq Bs (e.removeBack B.id)
    refine ⟨hv, hio, hus, fun id hid => ?_, fun C hC => ?_⟩
    · rw [hne id (fun C hC => hid C (.tail _ hC))]
      simp [SymExecEnv.removeBack, SymExecEnv.insertBack, hid B (.head _)]
    · rcases List.mem_cons.mp hC with rfl | htl
      · by_cases hid : ∃ B' ∈ Bs, B'.id = C.id
        · obtain ⟨B', hB', heq⟩ := hid
          rw [show (Bs.foldl (fun (acc : SymExecEnv ctx) B => acc.removeBack B.id) (e.removeBack C.id)).backs C.id =
              (Bs.foldl (fun (acc : SymExecEnv ctx) B => acc.removeBack B.id) (e.removeBack C.id)).backs B'.id from
            congrArg _ heq.symm]
          exact hmem B' hB'
        · rw [hne C.id (fun B' hB' heq => hid ⟨B', hB', heq.symm⟩)]
          simp [SymExecEnv.removeBack, SymExecEnv.insertBack]
      · exact hmem C htl

private theorem tabs_replicate_add {α : Type} :
    ∀ (n m : Nat) (x : α), List.replicate n x ++ List.replicate m x = List.replicate (n + m) x
  | 0, _, _ => by simp
  | n + 1, m, x => by simp [List.replicate_succ, Nat.succ_add, tabs_replicate_add n m x]

private theorem tabs_replicate_flatMap_none (xs : List RegionAbs) :
    xs.flatMap (fun A => List.replicate A.entries.length AbsEntryFrac.none) =
      List.replicate (xs.flatMap RegionAbs.entries).length AbsEntryFrac.none := by
  induction xs with | nil => rfl | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, tabs_replicate_add, ih]

omit [LLBCBaseGS GF] in
private theorem tabs_edgesExtraOut_nil_of_fresh {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {aid : AbsId} (hwf : HandoffEdgesWF Ω edges) (hf : Ω.AbsIdFresh aid) :
    edgesExtraOut edges aid = [] := by
  rw [edgesExtraOut, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hc
  obtain ⟨_, ⟨P, hP, hp⟩, _⟩ := hwf e he; exact hf ⟨P, hP, hp.trans (beq_iff_eq.mp hc)⟩

omit [LLBCBaseGS GF] in
private theorem tabs_edgesExtraIn_nil_of_fresh {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {aid : AbsId} (hwf : HandoffEdgesWF Ω edges) (hf : Ω.AbsIdFresh aid) :
    edgesExtraIn edges aid = [] := by
  rw [edgesExtraIn, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hc
  obtain ⟨_, _, C, hC, hcid, _⟩ := hwf e he; exact hf ⟨C, hC, hcid.trans (beq_iff_eq.mp hc)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_bigSepL_mono_mem {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    exact (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Φ)).1.trans
      ((BI.sep_mono (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Ψ)).2)

private theorem tabs_toAbs_emptyEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx : EdgeResCtx ctx GF) (edges : List (HandoffEdge ctx GF))
    (Ω_mid : SymState) (hwf_c : EdgeResCtxWF Ω_mid ectx) (hwf_e : HandoffEdgesWF Ω_mid edges)
    (TermPost : TerminationInfo → IProp GF) {forbiddenIds : List AbsId} (env_exec : SymExecEnv ctx)
    (aid : AbsId) (regions : List RegionVar) (e : AbsProjEntry) (Ψ : SymExecEnv ctx → IProp GF)
    (hfresh : aid ∉ forbiddenIds ∧ Ω_mid.AbsIdFresh aid) (hnoOut : absOutKeysOfEntry e = [])
    (hfr : ∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx))
    (hio : ∀ ℓ ∈ Ω_mid.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) :
    NaPool γt (↑unsyncN) -∗ _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv ctx),
      ⌜env'.vals = env_exec.vals ∧ env'.innerOrigin = env_exec.innerOrigin ∧
        (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
        (∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧ (∀ B ∈ Ω_mid.abs, env'.backs B.id = env_exec.backs B.id) ∧
        (∀ id, id ∉ [{ id := aid, regions, entries := [e] }].map RegionAbs.id → id ∈ forbiddenIds → env'.backs id = env_exec.backs id) ∧
        (∀ aid', Ω_mid.AbsIdFresh aid' → aid' ∉ forbiddenIds → aid' ∉ [{ id := aid, regions, entries := [e] }].map RegionAbs.id →
          env'.backs aid' = fun _ => pure (SlotValMap.empty ctx))⌝ ∗
      NaPool γt (↑unsyncN) ∗ ([∗list] A ∈ [{ id := aid, regions, entries := [e] }],
        OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges A (List.replicate A.entries.length .none)) ∗ Ψ env' := by
  have hclr := hwf_c.fresh_isClearedAt aid hfresh.2; have hexOut := tabs_edgesExtraOut_nil_of_fresh hwf_e hfresh.2
  iintro Hpool Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  imodintro; iexists env_exec
  isplitr; · ipureintro; exact ⟨rfl, rfl, (fun _ h => h), hio, (fun _ _ => rfl), (fun _ _ _ => rfl), fun id ha hf _ => hfr id ha hf⟩
  isplitl [Hpool]; · iexact Hpool
  isplitl []
  · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; dsimp only [List.length_cons, List.length_nil, List.replicate]
    iapply (OwnAbsDagNoEdge_empty (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env_exec edges
      { id := aid, regions, entries := [e] } [.none] rfl (by simp [absOutKeys, hnoOut])
      (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) (fun cid hc => by rw [hclr.1] at hc; cases hc) hexOut (hfr aid hfresh.2 hfresh.1))
  · iexact Hψ

private theorem tabs_loanMutSlotPayload_congr_slotRes {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy} {a : ctx.carrier τ} (h : slotRes₁ k = slotRes₂ k) :
    LoanMutSlotPayload env ctx bridge L γt slotRes₁ U k τ a =
      LoanMutSlotPayload env ctx bridge L γt slotRes₂ U k τ a := by
  cases k <;> dsimp only [LoanMutSlotPayload]
  · split; { rfl }; { rw [h] }
  all_goals rw [h]

private theorem tabs_wireSlotBag_congr_slotRes_map {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m₁ m₂ : SlotValMap ctx}
    (hsr : ∀ p ∈ ks, slotRes₁ p.1 = slotRes₂ p.1) (hm : ∀ p ∈ ks, m₁ p.1 = m₂ p.1) :
    WireSlotBag env ctx bridge L γt slotRes₁ U ks m₁ ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes₂ U ks m₂ := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes₁ p ks m₁).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes₂ p ks m₂).symm
    have hse : SlotResEntry env ctx bridge L γt slotRes₁ U p.1 p.2 m₁ =
        SlotResEntry env ctx bridge L γt slotRes₂ U p.1 p.2 m₂ := by
      unfold SlotResEntry; rw [SlotValMap.getTyped?_congr (hm p (.head _))]
      simp only [tabs_loanMutSlotPayload_congr_slotRes (hsr p (.head _))]
    exact BI.sep_congr (hse ▸ .rfl) (ih (fun q hq => hsr q (.tail _ hq)) (fun q hq => hm q (.tail _ hq)))

private theorem tabs_absInKeys_loan_or_proj :
    ∀ {es : List AbsProjEntry} {p : BackSlotKey × SymTy},
      p ∈ es.flatMap absInKeysOfEntry → (∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r) := by
  intro es p hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
  cases e with
  | loanMut ℓ _ => simp only [absInKeysOfEntry, List.mem_singleton] at hpe; subst hpe; exact Or.inl ⟨ℓ, rfl⟩
  | projLoans σ _ _ =>
    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
  | symProj σ _ _ il =>
    cases il <;> simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    · cases hpe
    · rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
  | _ => simp [absInKeysOfEntry] at hpe

private theorem tabs_absOutKeys_loan_or_proj :
    ∀ {es : List AbsProjEntry} {p : BackSlotKey × SymTy},
      p ∈ es.flatMap absOutKeysOfEntry → (∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r) := by
  intro es p hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
  cases e with
  | borrowMut ℓ _ =>
    simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
    rcases hpe with ⟨_, _, hpeq⟩; rw [← hpeq]; exact Or.inl ⟨ℓ, rfl⟩
  | projBorrows σ _ _ =>
    simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
  | symProj σ _ _ il =>
    cases il <;> simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    · rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    · cases hpe
  | _ => simp [absOutKeysOfEntry] at hpe

private theorem tabs_toAbsBackSyncHeld_congr_slotRes_vals {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) {vals₁ vals₂ : SymValEnv ctx}
    (As : List RegionAbs)
    (hsr_loan : ∀ ℓ, slotRes₁ (.loan ℓ) = slotRes₂ (.loan ℓ))
    (hsr_proj : ∀ σ r, slotRes₁ (.proj σ r) = slotRes₂ (.proj σ r))
    (hvals : vals₁ = vals₂) :
    ∀ v : SymVal,
      ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync vals₁ As v =
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₂ U sglob Ω_sync vals₂ As v := by
  subst hvals
  have hlist : ∀ gs : List SymVal,
      (∀ g ∈ gs, ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync vals₁ As g =
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₂ U sglob Ω_sync vals₁ As g) →
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync vals₁ As gs =
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₂ U sglob Ω_sync vals₁ As gs := by
    intro gs hgs; induction gs with
    | nil => rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
    | cons g gs ih =>
      rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]; dsimp only
      rw [hgs g (.head _), ih fun z hz => hgs z (.tail _ hz)]
  intro v; induction v using SymVal.ind with
  | box inner ih => rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact hlist fs ih
  | borrowMut ℓ inner ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]
    cases inner with
    | loanMut ℓ_in ty => simp only [hsr_loan ℓ_in, hsr_loan ℓ]
    | borrowMut ℓ_in _ =>
      have hpay : ∀ τ a, LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) τ a =
          LoanMutSlotPayload env ctx bridge L γt slotRes₂ U (.loan ℓ) τ a := fun _ _ =>
        tabs_loanMutSlotPayload_congr_slotRes (hsr_loan ℓ)
      dsimp only; simp only [hpay]; rw [ih]
    | _ =>
      have hpay : ∀ τ a, LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) τ a =
          LoanMutSlotPayload env ctx bridge L γt slotRes₂ U (.loan ℓ) τ a := fun _ _ =>
        tabs_loanMutSlotPayload_congr_slotRes (hsr_loan ℓ)
      dsimp only; simp only [hpay]
  | symB σ ty =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; dsimp only
    congr 1; funext a; congr 1; congr 1; funext _ r
    cases ty.giveBackSlotTy? [r] with
    | none => rfl
    | some ty_r =>
      dsimp only
      cases extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
      | none => rfl
      | some _ => simp only [hsr_proj σ r]
  | _ => rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]

private theorem tabs_ownAbsDagNoEdge_mintFreshLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx ectx' : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {Ω_mid : SymState} (hwf_c : EdgeResCtxWF Ω_mid ectx) (hwf_c' : EdgeResCtxWF Ω_mid ectx')
    (hwf_e : HandoffEdgesWF Ω_mid edges)
    (hsr_loan : ∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ))
    (hsr_proj : ∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r))
    {B : RegionAbs} (hfresh : Ω_mid.AbsIdFresh B.id) (hpar : B.parents = [])
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B
        (List.replicate B.entries.length .none) ⊢@{IProp GF}
      OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx'
        (env_exec.mintFreshLoan liveLoans ℓ_fresh) edges B (List.replicate B.entries.length .none) := by
  have hclr := hwf_c.fresh_isClearedAt B.id hfresh
  have hclr' := hwf_c'.fresh_isClearedAt B.id hfresh
  have hexIn := tabs_edgesExtraIn_nil_of_fresh hwf_e hfresh
  have hexOut := tabs_edgesExtraOut_nil_of_fresh hwf_e hfresh
  unfold OwnAbsDagNoEdge
  iintro ⟨%held, Hheld, %hlen, Hwand⟩
  iexists held; isplitl [Hheld]; · iexact Hheld
  isplitr; · ipureintro; exact hlen
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp
  have hin_eq : ∀ (m₁ m₂ : SlotValMap ctx), (∀ p ∈ B.entries.flatMap absInKeysOfEntry, m₁ p.1 = m₂ p.1) →
      InterpAbsInEntries env ctx bridge L γt slotRes' U m₁ B.entries ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m₂ B.entries := fun m₁ m₂ hm =>
    (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes' m₁ B.entries).trans
      ((tabs_wireSlotBag_congr_slotRes_map (fun p hp =>
        (tabs_absInKeys_loan_or_proj hp).elim (fun ⟨ℓ, he⟩ => he ▸ hsr_loan ℓ)
          (fun ⟨σ, r, he⟩ => he ▸ hsr_proj σ r)) hm).trans
      (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m₂ B.entries).symm)
  have hout_eq : ∀ (m₁ m₂ : SlotValMap ctx), (∀ p ∈ B.entries.flatMap absOutKeysOfEntry, m₁ p.1 = m₂ p.1) →
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m₁ B.entries (List.replicate B.entries.length .none) ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes' U m₂ B.entries (List.replicate B.entries.length .none) := fun m₁ m₂ hm =>
    (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m₁ B.entries _ hlen).trans
      ((tabs_wireSlotBag_congr_slotRes_map (fun p hp =>
        (tabs_absOutKeys_loan_or_proj hp).elim (fun ⟨ℓ, he⟩ => he ▸ (hsr_loan ℓ).symm)
          (fun ⟨σ, r, he⟩ => he ▸ (hsr_proj σ r).symm)) hm).trans
      (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes' m₂ B.entries _ hlen).symm)
  by_cases hcol :
      ((env_exec.innerOrigin ℓ_fresh != ℓ_fresh) = false ∧
       env_exec.usedOrigins.contains ℓ_fresh = false ∧
       (liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_fresh)) = false)
  · have hm : env_exec.mintFreshLoan liveLoans ℓ_fresh = { env_exec with usedOrigins := ℓ_fresh :: env_exec.usedOrigins } := by
      dsimp only [SymExecEnv.mintFreshLoan]; rw [hcol.1, hcol.2.1, hcol.2.2]; rfl
    irevert Hwp; rw [hm]; dsimp only; iintro Hwp
    ihave Hin₀ := (hin_eq m_in m_in fun _ _ => rfl).1 $$ Hin
    imod Hwand $$ %m_in %TermPost %Ψ Hh Hpool Hin₀ [Hwin] [Hpar] [HexIn] Hwp with
      ⟨%m_out, %⟨hdom, hnoEdge, hexact⟩, Hpool', Hout, _, _, _, Hψ⟩
    · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hclr, WireSlotBag_nil]; itrivial
    · rw [hpar]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · rw [hexIn]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    imodintro; iexists m_out
    have hdom' : OutputKeyDom B (ectx'.outWiresOf B.id) (ectx'.retiredWires B.id) m_out :=
      OutputKeyDom_mono rfl (fun k hk => by
        rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr, hclr.2.2.2.2.2] at hk
        rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', hclr'.2.2.2.2.2]; exact hk) hdom
    isplitr; · ipureintro; exact ⟨hdom', hnoEdge, hexact⟩
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hout]; · iapply (hout_eq m_out m_out fun _ _ => rfl).1; iexact Hout
    isplitl []; · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', WireSlotBag_nil]; itrivial
    isplitl []; · rw [hclr'.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hψ
  · let o_new := 1 + (ℓ_fresh :: (liveLoans ++ liveLoans.map env_exec.innerOrigin ++ env_exec.usedOrigins)).foldl max 0
    let swM := SlotValMap.swapLoanInnerAndOuterPipeOnly (ctx := ctx) ℓ_fresh o_new
    have hswM_pres : ∀ {m : SlotValMap ctx} {p : BackSlotKey × SymTy},
        ((∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r)) → swM m p.1 = m p.1 := by
      intro m p hp; rcases hp with ⟨ℓ, h⟩ | ⟨σ, r, h⟩ <;> rw [h] <;> rfl
    have hm : (env_exec.mintFreshLoan liveLoans ℓ_fresh).backs B.id m_in =
        (do let m' ← env_exec.backs B.id (swM m_in); Pure.pure (swM m')) := by
      dsimp only [SymExecEnv.mintFreshLoan]
      cases h1 : (env_exec.innerOrigin ℓ_fresh != ℓ_fresh) <;>
        cases h2 : env_exec.usedOrigins.contains ℓ_fresh <;>
        cases h3 : liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_fresh)
      · exact absurd ⟨h1, h2, h3⟩ hcol
      all_goals rfl
    irevert Hwp; rw [hm, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
    ihave Hin₀ := (hin_eq m_in (swM m_in) fun p hp => (hswM_pres (tabs_absInKeys_loan_or_proj hp)).symm).1 $$ Hin
    imod Hwand $$ %(swM m_in) %TermPost %(fun m' => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (Pure.pure (swM m')) Ψ)
        Hh Hpool Hin₀ [] [] [] [Hwp] with
      ⟨%m_out', %⟨hdom, hnoEdge, hexact⟩, Hpool', Hout, _, _, _, Hwp_pure⟩
    · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hclr, WireSlotBag_nil]; itrivial
    · rw [hpar]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · rw [hexIn]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hwp
    irevert Hwp_pure; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_pure; imod Hwp_pure with Hψ
    imodintro; iexists swM m_out'
    have hdom' : OutputKeyDom B (ectx'.outWiresOf B.id) (ectx'.retiredWires B.id) (swM m_out') := by
      rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', hclr'.2.2.2.2.2]
      rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr, hclr.2.2.2.2.2] at hdom
      refine ⟨fun p c k hs => hdom.1 p c k (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs),
        fun k hk hs => ?_⟩
      rcases k with ℓ | ⟨σ, r⟩ | ⟨o, r⟩ | ⟨o, r⟩ | ⟨p, c, i⟩
      · exact hdom.2 (.loan ℓ) hk (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs)
      · exact hdom.2 (.proj σ r) hk (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs)
      · have hk' := hdom.2 (.loanInner (if o == ℓ_fresh then o_new else if o == o_new then ℓ_fresh else o) r)
          (fun _ _ _ h => by cases h) (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly, BackSlotKey.swapLoanInnerAndOuterPipeOnly] using hs)
        simp only [List.append_nil, List.mem_map] at hk'; rcases hk' with ⟨q, hq, hqe⟩
        exfalso; rcases tabs_absOutKeys_loan_or_proj hq with ⟨_, he⟩ | ⟨_, _, he⟩ <;> rw [hqe] at he <;> cases he
      · have hk' := hdom.2 (.outerToPipe (if o == ℓ_fresh then o_new else if o == o_new then ℓ_fresh else o) r)
          (fun _ _ _ h => by cases h) (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly, BackSlotKey.swapLoanInnerAndOuterPipeOnly] using hs)
        simp only [List.append_nil, List.mem_map] at hk'; rcases hk' with ⟨q, hq, hqe⟩
        exfalso; rcases tabs_absOutKeys_loan_or_proj hq with ⟨_, he⟩ | ⟨_, _, he⟩ <;> rw [hqe] at he <;> cases he
      · exact absurd rfl (hk p c i)
    have hnoEdge' : ∀ p c k, (swM m_out' (.edge p c k)).isSome = true → False := fun p c k hs =>
      hnoEdge p c k (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs)
    have hexact' : ∀ p ∈ absOutKeys B, ∀ τ' a', swM m_out' p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy :=
      fun p hp τ' a' hm' => by
        rw [hswM_pres (tabs_absOutKeys_loan_or_proj hp)] at hm'
        exact hexact p hp τ' a' hm'
    isplitr; · ipureintro; exact ⟨hdom', hnoEdge', hexact'⟩
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hout]; · iapply (hout_eq m_out' (swM m_out') fun p hp => (hswM_pres (tabs_absOutKeys_loan_or_proj hp)).symm).1; iexact Hout
    isplitl []; · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', WireSlotBag_nil]; itrivial
    isplitl []; · rw [hclr'.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hψ

private abbrev TabsSlotResState {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (slotRes : SlotResMap ctx GF) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (U : LLBC.Loan → Option Nat) (Ω : SymState) : Prop :=
  SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans) ∧
    Nonempty (CharonSlotResWit env ctx bridge L γt slotRes)

private theorem tabs_interpAbsDag_mintFreshLoan_entries_ext {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hcoh : ProjSlotTyCoherent Ω) (hmut : MutLoanSlotTyCoherent env L U Ω)
    (hsr : TabsSlotResState env ctx bridge slotRes L γt U Ω)
    (hio : ∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hwire_u : ∀ A ∈ Ω.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins)
    (hret_u : ∀ A ∈ Ω.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    ([∗list] B ∈ Ω.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
        ⌜let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
         EdgeResCtxWF Ω ectx' ∧ TabsSlotResState env ctx bridge slotRes' L γt U Ω ∧
         (∀ ℓ ∈ Ω.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
         (∀ A ∈ Ω.abs, ∀ o r τ,
           (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins) ∧
         (∀ A ∈ Ω.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r,
           (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins) ∧
         (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         Nonempty (CharonSlotResWit env ctx bridge L γt slotRes') ∧
         (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
         Function.Injective sw ∧
         (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
         (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
           ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
           ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
           ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
         ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
         (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
        ([∗list] B ∈ Ω.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx'
          (env_exec.mintFreshLoan liveLoans ℓ_fresh) edges B (F_abs B.id)) := by
  obtain ⟨hsr₀, ⟨w⟩⟩ := hsr
  let env_bg : SymExecEnv ctx :=
    { env_exec with backs := fun id => if Ω.abs.any (fun B => B.id == id) then env_exec.backs id else fun _ => pure (SlotValMap.empty ctx) }
  have hbg_abs : ∀ B ∈ Ω.abs, env_bg.backs B.id = env_exec.backs B.id := fun B hB => by
    have ht : (Ω.abs.any fun X => X.id == B.id) = true := List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true _⟩
    dsimp only [env_bg]; simp only [ht, ↓reduceIte]
  have hbg_fr : ∀ aid, Ω.AbsIdFresh aid → env_bg.backs aid = fun _ => pure (SlotValMap.empty ctx) := fun aid ha => by
    have hf : (Ω.abs.any fun B => B.id == aid) = false :=
      List.any_eq_false.mpr fun B hB hc => ha ⟨B, hB, beq_iff_eq.mp hc⟩
    dsimp only [env_bg]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hm_eq : ∀ B ∈ Ω.abs, (env_bg.mintFreshLoan liveLoans ℓ_fresh).backs B.id = (env_exec.mintFreshLoan liveLoans ℓ_fresh).backs B.id := by
    intro B hB
    have hio_bg : env_bg.innerOrigin = env_exec.innerOrigin := rfl
    have huo_bg : env_bg.usedOrigins = env_exec.usedOrigins := rfl
    dsimp only [SymExecEnv.mintFreshLoan]; simp only [hio_bg, huo_bg]
    split; { exact hbg_abs B hB }; { funext m; simp only [hbg_abs B hB] }
  have hm_io : (env_bg.mintFreshLoan liveLoans ℓ_fresh).innerOrigin = (env_exec.mintFreshLoan liveLoans ℓ_fresh).innerOrigin := by
    dsimp only [SymExecEnv.mintFreshLoan, env_bg]; split <;> rfl
  have hm_used : (env_bg.mintFreshLoan liveLoans ℓ_fresh).usedOrigins = (env_exec.mintFreshLoan liveLoans ℓ_fresh).usedOrigins := by
    dsimp only [SymExecEnv.mintFreshLoan, env_bg]; split <;> rfl
  have Hdag_sub :
      ([∗list] B ∈ Ω.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_bg := by
    iintro Hlist
    unfold InterpAbsDag; isplitr; · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr₀, hbg_fr, hio, hwire_u, hret_u⟩
    iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (hbg_abs B hB).symm); iexact Hlist
  iintro Hlist
  ihave Hdag_bg := Hdag_sub $$ Hlist
  icases InterpAbsDag_mintFreshLoan_wit w liveLoans ℓ_fresh $$ Hdag_bg with
    ⟨%slotRes', %ectx', %⟨hsr_l, hsr_p, henv_m, _, ⟨sw, w', hinj_sw, hio_sw, _, hect_eq, _⟩, hedge_eq, hcons_eq, hsp_inv⟩, Hdag'⟩
  irevert Hdag'; unfold InterpAbsDag; iintro ⟨%⟨hwf_c', _, _, _, _, hsr', _, hio', hwire_u', hret_u'⟩, Hlist'⟩
  iexists slotRes', ectx', sw
  isplitr
  · ipureintro; dsimp only; rw [← hm_io, ← hm_used]
    exact ⟨hwf_c', ⟨hsr', ⟨w'⟩⟩, hio', hwire_u', hret_u', hsr_l, hsr_p, ⟨w'⟩, henv_m.2.2.1, hinj_sw, hio_sw, hect_eq, hedge_eq, hcons_eq, hsp_inv⟩
  · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (hm_eq B hB)); iexact Hlist'

private theorem tabs_mintFreshLoan_innerOrigin_used {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx) (liveLoans : List LLBC.Loan)
    (ℓ_fresh : LLBC.Loan) {x : LLBC.Loan} (hx : env.innerOrigin x ∈ env.usedOrigins) :
    (env.mintFreshLoan liveLoans ℓ_fresh).innerOrigin x ∈ (env.mintFreshLoan liveLoans ℓ_fresh).usedOrigins := by
  dsimp only [SymExecEnv.mintFreshLoan]
  split
  · exact .tail _ hx
  · dsimp only
    by_cases hx1 : x = ℓ_fresh
    · subst hx1; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
    · simp only [beq_false_of_ne hx1, Bool.false_eq_true, ↓reduceIte]
      by_cases hx2 : env.innerOrigin x = ℓ_fresh
      · simp only [beq_iff_eq.mpr hx2, ↓reduceIte]; exact .tail _ (.head _)
      · simp only [beq_false_of_ne hx2, Bool.false_eq_true, ↓reduceIte]; exact .tail _ (.tail _ hx)

mutual
  private theorem tabs_toAbsBackSync_step_core_ext {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat)
      (edges : List (HandoffEdge ctx GF)) (F_abs : AbsId → List AbsEntryFrac)
      (opaqueAdts : List TypeDeclId) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync Ω_mid : SymState) (hEnv : HiEnvEraseCoherent env ctx bridge)
      (hwf_e : HandoffEdgesWF Ω_mid edges) (hcoh_mid : ProjSlotTyCoherent Ω_mid)
      (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid) (TermPost : TerminationInfo → IProp GF) :
      ∀ {forbiddenIds : List AbsId} {v : SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (slotRes : SlotResMap ctx GF) (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx)
        (_hsync : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh forbiddenIds v As xf)
        (As_pre : List RegionAbs) (Ψ : SymExecEnv ctx → IProp GF),
        EdgeResCtxWF Ω_mid ectx →
        TabsSlotResState env ctx bridge slotRes L γt U Ω_mid →
        (∀ ℓ ∈ Ω_mid.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins) →
        (As.map RegionAbs.id).Nodup →
        (∀ A ∈ As, A.id ∉ forbiddenIds ∧ Ω_mid.AbsIdFresh A.id) →
        (∀ B ∈ As_pre, B.id ∈ forbiddenIds ∧ Ω_mid.AbsIdFresh B.id ∧ B.parents = []) →
        (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) →
        (∀ B ∈ As_pre, ∀ ℓ ∈ loansInAbs B, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        NaPool γt (↑unsyncN) -∗
        ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) -∗
        ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (List.replicate B.entries.length .none)) -∗
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As v -∗
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
        |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
          ⌜env'.vals = env_exec.vals ∧
            (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
            EdgeResCtxWF Ω_mid ectx' ∧
            TabsSlotResState env ctx bridge slotRes' L γt U Ω_mid ∧
            (∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins) ∧
            Function.Injective sw ∧
            (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
            (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
            Nonempty (CharonSlotResWit env ctx bridge L γt slotRes') ∧
            (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
            (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
            (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → aid ∉ As.map RegionAbs.id →
              env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) ∧
            (∀ x, env_exec.innerOrigin x ∈ env_exec.usedOrigins → env'.innerOrigin x ∈ env'.usedOrigins) ∧
            (∀ B ∈ As_pre ++ As, ∀ ℓ ∈ loansInAbs B, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
            ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
            (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
          NaPool γt (↑unsyncN) ∗
          ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) ∗
          ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (List.replicate B.entries.length .none)) ∗
          ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A (List.replicate A.entries.length .none)) ∗
          Ψ env'
    | _, _, _, _, slotRes, ectx, env_exec, .empty _ _, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, _, _, hfr, hloans_pre, _ => by
      iintro Hpool Hdag Hpre _ Hwp
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      imodintro; iexists env_exec, slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, fun _ _ _ => rfl, fun _ => by simp,
        (fun aid ha hf _ => hfr aid ha hf), (fun _ hx => hx), (fun B hB ℓ hℓ => by
          rcases List.mem_append.mp hB with h1 | h2; exact hloans_pre B h1 ℓ hℓ; cases h2), rfl, rfl, .rfl⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]; · iexact Hdag
      isplitl [Hpre]; · iexact Hpre
      isplitl []; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .borrowFake _ _, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, _, _, hfr, hloans_pre, _ => by
      iintro Hpool Hdag Hpre _ Hwp
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      imodintro; iexists env_exec, slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, fun _ _ _ => rfl, fun _ => by simp,
        (fun aid ha hf _ => hfr aid ha hf), (fun _ hx => hx), (fun B hB ℓ hℓ => by
          rcases List.mem_append.mp hB with h1 | h2; exact hloans_pre B h1 ℓ hℓ; cases h2), rfl, rfl, .rfl⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]; · iexact Hdag
      isplitl [Hpre]; · iexact Hpre
      isplitl []; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .box hinner, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, hnd, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro Hheld
      ihave Hres := tabs_toAbsBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid TermPost slotRes ectx env_exec hinner As_pre Ψ
        hwf_c hsr_mid hio hwire_u hret_u hnd hfresh hpre_wf hfr hloans_pre hloans_As $$ Hpool Hdag Hpre Hheld Hwp
      iexact Hres
    | _, _, _, _, slotRes, ectx, env_exec, .container hfs hlist, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, hnd, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre Hheld Hwp
      ihave Hlist_held := tabs_toAbsBackSyncHeld_list_unfold opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals _ hfs $$ Hheld
      ihave Hres := tabs_toAbsListBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid TermPost slotRes ectx env_exec hlist As_pre Ψ
        hwf_c hsr_mid hio hwire_u hret_u hnd hfresh hpre_wf hfr hloans_pre hloans_As $$ Hpool Hdag Hpre Hlist_held Hwp
      iexact Hres
    | _, _, _, _, slotRes, ectx, env_exec, .sharedBorrow _ aid regions ℓ ty, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre _ Hwp
      imod tabs_toAbs_emptyEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges Ω_mid hwf_c hwf_e TermPost env_exec aid regions (.borrowShr ℓ ty) Ψ (hfresh _ (.head _)) rfl hfr hio $$ Hpool Hwp with
        ⟨%env', %⟨hv, hio_eq, hus, hio', hbacks, hforb, hfr'⟩, Hpool', HAs, Hψ⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨hv, hus, hwf_c, hsr_mid, hio',
        (fun A hA o r τ hm => hus _ (hwire_u A hA o r τ hm)),
        (fun A hA k hk o r hko => hus _ (hret_u A hA k hk o r hko)),
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2,
        (fun x _ _ => hio_eq ▸ rfl), fun _ => by simp, hfr',
        (fun x hx => by rw [hio_eq]; exact hus _ hx),
        (fun B hB ℓ₀ hℓ₀ => by
          rw [hio_eq]; rcases List.mem_append.mp hB with h1 | h2
          · exact hus _ (hloans_pre B h1 ℓ₀ hℓ₀)
          · exact hus _ (hloans_As B h2 ℓ₀ hℓ₀)), rfl, rfl, .rfl⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdag]; · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (hbacks B hB).symm); iexact Hdag
      isplitl [Hpre]; · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env')
        (hforb B.id (by simp; exact fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)) (hpre_wf B hB).1).symm); iexact Hpre
      iframe HAs Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .sharedLoan _ aid regions ℓ snap, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre _ Hwp
      imod tabs_toAbs_emptyEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges Ω_mid hwf_c hwf_e TermPost env_exec aid regions (.loanShr ℓ snap) Ψ (hfresh _ (.head _)) (by simp [absOutKeysOfEntry]) hfr hio $$ Hpool Hwp with
        ⟨%env', %⟨hv, hio_eq, hus, hio', hbacks, hforb, hfr'⟩, Hpool', HAs, Hψ⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨hv, hus, hwf_c, hsr_mid, hio',
        (fun A hA o r τ hm => hus _ (hwire_u A hA o r τ hm)),
        (fun A hA k hk o r hko => hus _ (hret_u A hA k hk o r hko)),
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2,
        (fun x _ _ => hio_eq ▸ rfl), fun _ => by simp, hfr',
        (fun x hx => by rw [hio_eq]; exact hus _ hx),
        (fun B hB ℓ₀ hℓ₀ => by
          rw [hio_eq]; rcases List.mem_append.mp hB with h1 | h2
          · exact hus _ (hloans_pre B h1 ℓ₀ hℓ₀)
          · exact hus _ (hloans_As B h2 ℓ₀ hℓ₀)), rfl, rfl, .rfl⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdag]; · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (hbacks B hB).symm); iexact Hdag
      isplitl [Hpre]; · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env')
        (hforb B.id (by simp; exact fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)) (hpre_wf B hB).1).symm); iexact Hpre
      iframe HAs Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .mutLoan _ aid regions ℓ ty, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre _ Hwp
      imod tabs_toAbs_emptyEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges Ω_mid hwf_c hwf_e TermPost env_exec aid regions (.loanMut ℓ ty) Ψ (hfresh _ (.head _)) rfl hfr hio $$ Hpool Hwp with
        ⟨%env', %⟨hv, hio_eq, hus, hio', hbacks, hforb, hfr'⟩, Hpool', HAs, Hψ⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨hv, hus, hwf_c, hsr_mid, hio',
        (fun A hA o r τ hm => hus _ (hwire_u A hA o r τ hm)),
        (fun A hA k hk o r hko => hus _ (hret_u A hA k hk o r hko)),
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2,
        (fun x _ _ => hio_eq ▸ rfl), fun _ => by simp, hfr',
        (fun x hx => by rw [hio_eq]; exact hus _ hx),
        (fun B hB ℓ₀ hℓ₀ => by
          rw [hio_eq]; rcases List.mem_append.mp hB with h1 | h2
          · exact hus _ (hloans_pre B h1 ℓ₀ hℓ₀)
          · exact hus _ (hloans_As B h2 ℓ₀ hℓ₀)), rfl, rfl, .rfl⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdag]; · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (hbacks B hB).symm); iexact Hdag
      isplitl [Hpre]; · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env')
        (hforb B.id (by simp; exact fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)) (hpre_wf B hB).1).symm); iexact Hpre
      iframe HAs Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .mutBorrowPlain _ aid regions ℓ v ty valOf hplain hval hev, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      obtain ⟨a, heval⟩ := hev
      have hval_eq : valOf env_exec = some a := (hval env_exec a).mpr heval
      have hclr := hwf_c.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := tabs_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      let env' := env_exec.insertBack aid fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
      have hnot_lm_bm : (∀ ℓ' w, v ≠ .loanMut ℓ' w) ∧ (∀ ℓ' w, v ≠ .borrowMut ℓ' w) :=
        ⟨fun ℓ' w he => by subst he; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hplain,
         fun ℓ' w he => by subst he; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hplain⟩
      have h_held_eq : ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] (.borrowMut ℓ v) =
          iprop(∀ (ty' : SymTy) (a' : ctx.carrier ty'),
            ⌜AbsProjEntry.borrowMut ℓ (.ignored ty') ∈ ([{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] : List RegionAbs).flatMap RegionAbs.entries ∧
              EvalSymVal krate opaqueAdts ctx sglob Ω_sync env_exec.vals v ty' a'⌝ -∗
            ⌜SlotCarrierBridgeRel env ctx bridge ty' a'⌝ ∗ LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty' a') := by
        cases v with
        | loanMut _ _ => exact absurd rfl (hnot_lm_bm.1 _ _)
        | borrowMut _ _ => exact absurd rfl (hnot_lm_bm.2 _ _)
        | _ => rfl
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hwp; dsimp only; rw [hval_eq]; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      irevert Hheld; rw [h_held_eq]; iintro Hheld
      ihave Hspec := Hheld $$ %ty %a
      have hev_p : ⊢@{IProp GF}
          ⌜AbsProjEntry.borrowMut ℓ (.ignored ty) ∈ ([{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] : List RegionAbs).flatMap RegionAbs.entries ∧
            EvalSymVal krate opaqueAdts ctx sglob Ω_sync env_exec.vals v ty a⌝ := by
        ipureintro; exact ⟨by simp, heval⟩
      ihave Hev := hev_p
      icases Hspec $$ Hev with ⟨%hrel, Hpay⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
          fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, fun _ _ _ => rfl, fun _ => by simp, ?_, (fun _ hx => hx), ?_, rfl, rfl, .rfl⟩
        · intro id ha hf hm; have hne : id ≠ aid := fun he => hm (he ▸ .head _)
          simp [env', SymExecEnv.insertBack, hne, hfr id ha hf]
        · intro B hB ℓ₀ hℓ₀
          rcases List.mem_append.mp hB with h1 | h2
          · exact hloans_pre B h1 ℓ₀ hℓ₀
          · exact hloans_As B h2 ℓ₀ hℓ₀
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          simp [env', SymExecEnv.insertBack, hne])); iexact Hdag
      isplitl [Hpre]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          simp [env', SymExecEnv.insertBack, hne])); iexact Hpre
      isplitl [Hpay]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        dsimp only [List.length_cons, List.length_nil, List.replicate]
        iapply (OwnAbsDagNoEdge_of_const_loan (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env' edges
          { id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] } [.none] ℓ ty a rfl
          (by simp [absOutKeys, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?])
          (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) hclr.1 hexOut (by simp [env', SymExecEnv.insertBack]))
        · ipureintro; exact hrel
        · iexact Hpay
      · iexact Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .mutBorrowLoan _ aid regions ℓ ℓ_in ty, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      let env₁ :=
        if ty.hasBorrows then
          if Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) then env_exec.aliasInnerLoan ℓ_in ℓ
          else env_exec.mintFreshLoan (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in
        else env_exec
      let env' := env₁.insertBack aid fun m_in =>
        match m_in.getTyped? (.loan ℓ_in) ty with
        | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
        | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"
      let A_mbl : RegionAbs := { id := aid, regions, entries := [.borrowMut ℓ (.ignored ty), .loanMut ℓ_in ty] }
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro ⟨%hL_eq, Hsr_trans⟩
      irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      have hstep : ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) -∗
          ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (List.replicate B.entries.length .none)) -∗
          ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
            ⌜env₁.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env₁.usedOrigins) ∧
              EdgeResCtxWF Ω_mid ectx' ∧ TabsSlotResState env ctx bridge slotRes' L γt U Ω_mid ∧
              (∀ ℓ₀ ∈ Ω_mid.allLoans, env₁.innerOrigin ℓ₀ ∈ env₁.usedOrigins) ∧
              (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env₁.usedOrigins) ∧
              (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₁.usedOrigins) ∧
              Function.Injective sw ∧ (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) ∧
              (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ Nonempty (CharonSlotResWit env ctx bridge L γt slotRes') ∧
              (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ [A_mbl], x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env₁.innerOrigin x) ∧
              (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
                ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
                ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
                ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
              (∀ id, Ω_mid.AbsIdFresh id → id ∉ forbiddenIds → env₁.backs id = fun _ => pure (SlotValMap.empty ctx)) ∧
              (∀ x, env_exec.innerOrigin x ∈ env_exec.usedOrigins → env₁.innerOrigin x ∈ env₁.usedOrigins) ∧
              (∀ B ∈ As_pre ++ [A_mbl], ∀ ℓ₀ ∈ loansInAbs B, env₁.innerOrigin ℓ₀ ∈ env₁.usedOrigins) ∧
              ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
              (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
            ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₁ edges B (F_abs B.id)) ∗
            ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₁ edges B (List.replicate B.entries.length .none)) := by
        iintro Hdag_s Hpre_s
        cases htb : ty.hasBorrows
        · have heq1 : env₁ = env_exec := by simp [env₁, htb]
          rw [heq1]; iexists slotRes, ectx, id
          isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
            fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, fun _ _ _ => rfl, fun _ => by simp, hfr,
            (fun _ hx => hx), (fun B hB ℓ₀ hℓ₀ => by
              rcases List.mem_append.mp hB with h1 | h2
              · exact hloans_pre B h1 ℓ₀ hℓ₀
              · exact hloans_As B h2 ℓ₀ hℓ₀), rfl, rfl, .rfl⟩
          iframe Hdag_s Hpre_s
        · by_cases hany : Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) = true
          · have heq1 : env₁ = env_exec.aliasInnerLoan ℓ_in ℓ := by simp [env₁, htb, hany]
            rw [heq1]; iexists slotRes, ectx, id
            isplitr
            · ipureintro; refine ⟨rfl, (fun _ h => List.mem_cons_of_mem _ h), hwf_c, hsr_mid,
                (fun ℓ₀ hℓ₀ => by
                  dsimp only [SymExecEnv.aliasInnerLoan]
                  by_cases he : ℓ₀ = ℓ_in
                  · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
                  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact .tail _ (hio ℓ₀ hℓ₀)),
                (fun A hA o r τ hm => .tail _ (hwire_u A hA o r τ hm)),
                (fun A hA k hk o r hko => .tail _ (hret_u A hA k hk o r hko)),
                fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, ?_, fun _ => by simp, hfr, ?_, ?_, rfl, rfl, .rfl⟩
              · intro x _ hnl
                have hne : x ≠ ℓ_in := fun he => by subst he; exact hnl A_mbl (.head _) (by simp [A_mbl, loansInAbs, loansInAbsEntry])
                simp [SymExecEnv.aliasInnerLoan, hne]
              · intro x hx
                dsimp only [SymExecEnv.aliasInnerLoan]
                by_cases he : x = ℓ_in
                · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
                · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact .tail _ hx
              · intro B hB ℓ₀ hℓ₀
                dsimp only [SymExecEnv.aliasInnerLoan]
                by_cases he : ℓ₀ = ℓ_in
                · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
                · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
                  refine .tail _ ?_
                  rcases List.mem_append.mp hB with h1 | h2
                  · exact hloans_pre B h1 ℓ₀ hℓ₀
                  · exact hloans_As B h2 ℓ₀ hℓ₀
            isplitl [Hdag_s]
            · iapply (tabs_bigSepL_mono_mem fun _ _ => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env_exec.aliasInnerLoan ℓ_in ℓ) (ectx := ectx) rfl); iexact Hdag_s
            · iapply (tabs_bigSepL_mono_mem fun _ _ => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env_exec.aliasInnerLoan ℓ_in ℓ) rfl); iexact Hpre_s
          · have hany_f : Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) = false := Bool.eq_false_iff.mpr hany
            have heq1 : env₁ = env_exec.mintFreshLoan (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in := by
              simp [env₁, htb, hany_f]
            rw [heq1]
            icases tabs_interpAbsDag_mintFreshLoan_entries_ext hwf_c hwf_e hEnv hcoh_mid hmut_mid hsr_mid hio hwire_u hret_u
                (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in $$ Hdag_s with
              ⟨%slotRes', %ectx', %sw, %⟨hwf_c', hsr', hio', hwu', hru', hsl, hsp, hse, hus', hinj', hsw_io, hect', hedge', hcons', hsp_inv'⟩, Hdag₁⟩
            iexists slotRes', ectx', sw
            isplitr
            · ipureintro; refine ⟨(by dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl), hus', hwf_c', hsr', hio', hwu', hru',
                hinj', hsl, hsp, hse, (fun x hx hnl => hsw_io x hx fun he => by subst he; exact hnl A_mbl (.head _) (by simp [A_mbl, loansInAbs, loansInAbsEntry])),
                hect', (fun id ha hf => ?_), (fun _ hx => tabs_mintFreshLoan_innerOrigin_used env_exec (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in hx), (fun B hB ℓ₀ hℓ₀ => ?_),
                hedge', hcons', hsp_inv'⟩
              · dsimp only [SymExecEnv.mintFreshLoan]
                split
                · exact hfr id ha hf
                · funext m; simp only [hfr id ha hf, pure_bind]; congr 1; funext k; cases k <;> rfl
              · exact tabs_mintFreshLoan_innerOrigin_used env_exec (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in (by
                  rcases List.mem_append.mp hB with h1 | h2
                  · exact hloans_pre B h1 ℓ₀ hℓ₀
                  · exact hloans_As B h2 ℓ₀ hℓ₀)
            isplitl [Hdag₁]; · iexact Hdag₁
            · iapply (tabs_bigSepL_mono_mem fun B hB =>
                tabs_ownAbsDagNoEdge_mintFreshLoan hwf_c hwf_c' hwf_e hsl hsp (hpre_wf B hB).2.1 (hpre_wf B hB).2.2 _ ℓ_in)
              iexact Hpre_s
      icases hstep $$ Hdag Hpre with ⟨%slotRes', %ectx', %sw,
        %⟨hv₁, hus₁, hwf_c', hsr_mid', hio₁, hwu₁, hru₁, hinj_sw, hsl, hsp, hse, hsw_io, hect', hfr₁, hio_m₁, hloans₁, hedge₁, hcons₁, hsp_inv₁⟩, Hdag₁, Hpre₁⟩
      have hclr := hwf_c'.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := tabs_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      imodintro; iexists env', slotRes', ectx', sw
      isplitr
      · ipureintro; refine ⟨by simpa [env', SymExecEnv.insertBack] using hv₁, hus₁, hwf_c', hsr_mid', hio₁, hwu₁, hru₁,
          hinj_sw, hsl, hsp, hse, hsw_io, hect', ?_, hio_m₁, hloans₁, hedge₁, hcons₁, hsp_inv₁⟩
        intro id ha hf hm; have hne : id ≠ aid := fun he => hm (he ▸ .head _)
        simp [env', SymExecEnv.insertBack, hne, hfr₁ id ha hf]
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag₁]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          simp [env', SymExecEnv.insertBack, hne])); iexact Hdag₁
      isplitl [Hpre₁]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          simp [env', SymExecEnv.insertBack, hne])); iexact Hpre₁
      isplitl [Hsr_trans]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        dsimp only [List.length_cons, List.length_nil, List.replicate]
        let held_mbl : IProp GF := iprop(∀ a : ctx.carrier ty, ⌜env.resolve? ty = none⌝ -∗
          slotRes' (.loan ℓ_in) ty a -∗ slotRes' (.loan ℓ) ty a)
        unfold OwnAbsDagNoEdge; iexists held_mbl
        isplitl [Hsr_trans]; · simp only [held_mbl, hsl ℓ_in, hsl ℓ]; iexact Hsr_trans
        isplitr; · ipureintro; rfl
        iintro %m_in %TermPost_mbl %Ψ_mbl Hsr_t Hpool_mbl Hin _ _ _ Hwp_mbl
        ihave HinB := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes' m_in A_mbl.entries).1 $$ Hin
        have hinA : A_mbl.entries.flatMap absInKeysOfEntry = [(.loan ℓ_in, ty)] := by
          simp [A_mbl, absInKeysOfEntry]
        irevert HinB; rw [hinA]; iintro HinB
        icases (WireSlotBag_cons env ctx bridge L γt slotRes' (.loan ℓ_in, ty) [] m_in).1 $$ HinB with ⟨Hent, _⟩
        irevert Hent; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay_in⟩
        let m_out : SlotValMap ctx := (SlotValMap.empty ctx).insert (.loan ℓ) ty a
        irevert Hwp_mbl; simp only [env', SymExecEnv.insertBack, beq_self_eq_true, ↓reduceIte, hg]
        rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_mbl; imod Hwp_mbl with Hψ_mbl
        imodintro; iexists m_out
        have houtA : absOutKeys A_mbl = [(.loan ℓ, ty)] := by
          simp [A_mbl, absOutKeys, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
        have hmem : (.loan ℓ : BackSlotKey) ∈ (absOutKeys A_mbl ++ ectx'.outWiresOf A_mbl.id).map Prod.fst ++ ectx'.retiredWires A_mbl.id :=
          List.mem_append_left _ (by rw [houtA]; simp)
        have hdom : OutputKeyDom A_mbl (ectx'.outWiresOf A_mbl.id) (ectx'.retiredWires A_mbl.id) m_out :=
          OutputKeyDom_insert_nonEdge ty a (fun _ _ _ h => by cases h) hmem (OutputKeyDom_empty A_mbl _ _)
        have hedge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False := fun p c k hs => by
          simp [m_out, SlotValMap.insert, SlotValMap.empty] at hs
        have h_er : ∀ p ∈ absOutKeys A_mbl, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := fun p hp _ _ hm => by
          rw [houtA, List.mem_singleton] at hp; subst hp
          dsimp only [m_out, SlotValMap.insert] at hm
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm; cases hm; rfl
        isplitr; · ipureintro; exact ⟨hdom, hedge, h_er⟩
        isplitl [Hpool_mbl]; · iexact Hpool_mbl
        isplitl [Hsr_t Hpay_in]
        · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes' m_out A_mbl.entries [.none, .none] rfl).mpr
          dsimp only [absOutKeys] at houtA; rw [houtA]
          iapply (WireSlotBag_cons env ctx bridge L γt slotRes' (.loan ℓ, ty) [] m_out).mpr
          isplitl [Hsr_t Hpay_in]
          · unfold SlotResEntry; iexists a; isplitr
            · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ (.loan ℓ) ty a, hrel⟩
            · unfold LoanMutSlotPayload; dsimp only; split <;> rename_i hres
              · irevert Hpay_in; rw [hL_eq]; iintro Hpay_in; iexact Hpay_in
              · rw [hL_eq]; icases Hpay_in with ⟨%hg_len, Hsr_in⟩
                isplitr; · ipureintro; exact hg_len
                · iapply Hsr_t; ipureintro; exact hres; iexact Hsr_in
          · rw [WireSlotBag_nil]; itrivial
        isplitl []; · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr, WireSlotBag_nil]; itrivial
        isplitl []; · rw [hclr.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        iexact Hψ_mbl
      · irevert Hψ; change Ψ env' -∗ Ψ env'; iintro Hψ; iexact Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .mutBorrowNested _ aid regions ℓ ℓ_in ty_outer ρ_o τ_o hty_outer inner As_in _ xf_in
        hnd_in hfr_in hpw_in hmem_in hnot_ell hinner, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      obtain ⟨τ_in, hmem_in', her_in⟩ := hmem_in
      let A_outer : RegionAbs := { id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro ⟨Hpay_outer, Hheld_in⟩
      ihave Hheld_in' := tabs_toAbsBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob
        Ω_sync env_exec.vals (As₁ := As_in) (As₂ := [A_outer])
        (fun e he => by simp only [A_outer, List.flatMap_singleton]; exact List.mem_cons_of_mem _ he)
        (.borrowMut ℓ_in inner) $$ Hheld_in
      irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
      have hfr_rec : ∀ id, Ω_mid.AbsIdFresh id → id ∉ aid :: forbiddenIds →
          env_exec.backs id = fun _ => pure (SlotValMap.empty ctx) :=
        fun id ha hf => hfr id ha fun hm => hf (.tail _ hm)
      have hloans_in : ∀ A ∈ As_in, ∀ ℓ₀ ∈ loansInAbs A, env_exec.innerOrigin ℓ₀ ∈ env_exec.usedOrigins := by
        intro A hA ℓ₀ hℓ₀
        refine hloans_As _ (.head _) ℓ₀ ?_
        rw [mem_loansInAbs_iff] at hℓ₀ ⊢
        simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
        rw [RegionAbs.containsLoan, List.any_eq_true] at hℓ₀
        rcases hℓ₀ with ⟨e, he, hce⟩
        exact Or.inr ⟨e, List.mem_flatMap.mpr ⟨A, hA, he⟩, hce⟩
      imod tabs_toAbsBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid _ slotRes ectx env_exec hinner As_pre _
        hwf_c hsr_mid hio hwire_u hret_u hnd_in
        (fun B hB => ⟨fun hm => by rcases List.mem_cons.mp hm with rfl | hfm; exact (hfr_in B hB).2.1 rfl; exact (hfr_in B hB).1 hfm, (hfr_in B hB).2.2⟩)
        (fun B hB => ⟨.tail _ (hpre_wf B hB).1, (hpre_wf B hB).2⟩)
        hfr_rec hloans_pre hloans_in $$ Hpool Hdag Hpre Hheld_in' Hwp with
        ⟨%env₁, %slotRes₁, %ectx₁, %sw₁,
         %⟨hv1, hus1, hwf_c1, hsr_mid1, hio1, hwu1, hru1, hinj1, hsl1, hsp1, hse1, hsw_io1, hect1, hfr1, hio_m1, hloans1, hedge1, hcons1, hsp_inv1⟩,
         Hpool1, Hdag1, Hpre1, HAs_in, Hwp_cont⟩
      have hclr := hwf_c1.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := tabs_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      let back_outer : LocalBackClosure ctx := fun m_in => do
        let m_out_in ← As_in.foldl (fun accM A => do let m_acc ← accM; let m_a ← env₁.backs A.id (m_acc.union m_in); pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
        match m_out_in.getTyped? (.loan ℓ_in) τ_o with
        | some a =>
          let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
          let a_outer : ctx.carrier ty_outer :=
            ctx.castOfStripPatterns ty_outer (cast (congrArg ctx.carrier hty_outer.symm) a_ref)
          pure (m_out_in.insert (.loan ℓ) ty_outer a_outer)
        | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"
      let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
      let env' := env₂.insertBack aid back_outer
      obtain ⟨hv2, hio2, hus2, hne2, hmem2⟩ := tabs_foldl_removeBack_eq As_in env₁
      irevert Hwp_cont; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_cont; imod Hwp_cont with Hψ
      have hflat_in : ∀ B ∈ As_in, ectx₁.inWiresOf B.id = [] ∧ ectx₁.outWiresOf B.id = [] ∧
          ectx₁.retiredWires B.id = [] ∧ B.parents = [] ∧ ectx₁.consumers B.id = [] ∧
          edgesExtraIn edges B.id = [] ∧ edgesExtraOut edges B.id = [] := fun B hB => by
        have hcb := hwf_c1.fresh_isClearedAt B.id (hfr_in B hB).2.2
        have hparB := tabs_toAbsBackSyncWF_parents_1 hinner B hB
        exact ⟨EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hcb, EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hcb,
          hcb.2.2.2.2.2, hparB, hcb.1, tabs_edgesExtraIn_nil_of_fresh hwf_e (hfr_in B hB).2.2,
          tabs_edgesExtraOut_nil_of_fresh hwf_e (hfr_in B hB).2.2⟩
      have hpay_fn : ∀ (a : ctx.carrier ty_outer), SlotCarrierBridgeRel env ctx bridge ty_outer a →
          (∀ (ty' : SymTy), ⌜AbsProjEntry.borrowMut ℓ (.ignored ty') ∈ [A_outer].flatMap RegionAbs.entries⌝ -∗
            ∀ (a' : ctx.carrier ty'), ⌜SlotCarrierBridgeRel env ctx bridge ty' a'⌝ -∗
              LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty' a') ⊢@{IProp GF}
            LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) ty_outer a := fun a hrel => by
        iintro Hpay_w
        have hm_p : ⊢@{IProp GF} ⌜AbsProjEntry.borrowMut ℓ (.ignored ty_outer) ∈ [A_outer].flatMap RegionAbs.entries⌝ := by
          ipureintro; simp [A_outer]
        ihave Hm := hm_p
        ihave Hpay_out := Hpay_w $$ %ty_outer Hm %a
        rw [tabs_loanMutSlotPayload_congr_slotRes (hsl1 ℓ)]
        iapply Hpay_out; ipureintro; exact hrel
      let fs_outer : List AbsEntryFrac := .none :: As_in.flatMap (fun B => List.replicate B.entries.length AbsEntryFrac.none)
      have hfs_eq : fs_outer = List.replicate A_outer.entries.length .none := by
        dsimp only [fs_outer, A_outer]; rw [tabs_replicate_flatMap_none]; simp [List.replicate_succ]
      let F_in : AbsId → List AbsEntryFrac := fun id => match As_in.find? (fun B => B.id == id) with
        | some B => List.replicate B.entries.length .none | none => []
      imodintro; iexists env', slotRes₁, ectx₁, sw₁
      isplitr
      · ipureintro; refine ⟨by simpa only [env', env₂, SymExecEnv.insertBack, hv2] using hv1,
          fun o ho => by simpa only [env', env₂, SymExecEnv.insertBack, hus2] using hus1 o ho,
          hwf_c1, hsr_mid1,
          fun ℓ₀ hℓ₀ => by simpa only [env', env₂, SymExecEnv.insertBack, hio2, hus2] using hio1 ℓ₀ hℓ₀,
          fun A hA o r τ hm => by simpa only [env', env₂, SymExecEnv.insertBack, hus2] using hwu1 A hA o r τ hm,
          fun A hA k hk o r hko => by simpa only [env', env₂, SymExecEnv.insertBack, hus2] using hru1 A hA k hk o r hko,
          hinj1, hsl1, hsp1, hse1,
          (fun x hx hnl => by
            have hnl_in : ∀ A ∈ As_in, x ∉ loansInAbs A := fun A hA hmx => hnl A_outer (.head _) (by
              rw [mem_loansInAbs_iff] at hmx ⊢
              simp only [A_outer, RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
              rw [RegionAbs.containsLoan, List.any_eq_true] at hmx
              rcases hmx with ⟨e, he, hce⟩
              exact Or.inr ⟨e, List.mem_flatMap.mpr ⟨A, hA, he⟩, hce⟩)
            simpa only [env', env₂, SymExecEnv.insertBack, hio2] using hsw_io1 x hx hnl_in),
          hect1, ?_, (fun x hx => by simpa only [env', env₂, SymExecEnv.insertBack, hio2, hus2] using hio_m1 x hx),
          (fun B hB ℓ₀ hℓ₀ => by
            simpa only [env', env₂, SymExecEnv.insertBack, hio2, hus2] using by
              rcases List.mem_append.mp hB with h1 | h2
              · exact hloans1 B (List.mem_append_left _ h1) ℓ₀ hℓ₀
              · rw [List.mem_singleton.mp h2] at hℓ₀
                exact hio_m1 ℓ₀ (hloans_As _ (.head _) ℓ₀ hℓ₀)),
          hedge1, hcons1, hsp_inv1⟩
        · have hne_aid_fn : ∀ id, id ∉ [A_outer].map RegionAbs.id → id ≠ aid := fun id hm he => hm (by simp [A_outer, he])
          intro id ha hf hm; have hne_aid := hne_aid_fn id hm
          simp only [env', SymExecEnv.insertBack, beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte]
          by_cases h_in : ∃ B ∈ As_in, id = B.id
          · obtain ⟨B, hB, rfl⟩ := h_in; exact hmem2 B hB
          · rw [hne2 id (fun B hB he => h_in ⟨B, hB, he⟩)]
            exact hfr1 id ha (fun hm0 => by rcases List.mem_cons.mp hm0 with rfl | hf0; exact hne_aid rfl; exact hf hf0)
              (fun hm1 => by rw [List.mem_map] at hm1; rcases hm1 with ⟨B, hB, he⟩; exact h_in ⟨B, hB, he.symm⟩)
      isplitl [Hpool1]; · iexact Hpool1
      isplitl [Hdag1]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne_aid : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          have hne_in : ∀ C ∈ As_in, B.id ≠ C.id := fun C hC he => (hfr_in C hC).2.2 ⟨B, hB, he⟩
          simp only [env', SymExecEnv.insertBack, beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte]
          rw [hne2 B.id hne_in])); iexact Hdag1
      isplitl [Hpre1]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne_aid : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          have hne_in : ∀ C ∈ As_in, B.id ≠ C.id := fun C hC he => (hfr_in C hC).1 (he ▸ (hpre_wf B hB).1)
          simp only [env', SymExecEnv.insertBack, beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte]
          rw [hne2 B.id hne_in])); iexact Hpre1
      isplitl [HAs_in Hpay_outer]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        rw [← hfs_eq]
        have hF_in_eq : ∀ B ∈ As_in, List.replicate B.entries.length AbsEntryFrac.none = F_in B.id := fun B hB => by
          dsimp only [F_in]; rw [tabs_find?_id_of_nodup hnd_in hB]
        have hflat_F : As_in.flatMap (fun A => F_in A.id) =
            As_in.flatMap (fun B => List.replicate B.entries.length AbsEntryFrac.none) := by
          have hgen : ∀ xs : List RegionAbs, (∀ B ∈ xs, B ∈ As_in) →
              xs.flatMap (fun A => F_in A.id) = xs.flatMap (fun B => List.replicate B.entries.length AbsEntryFrac.none) := by
            intro xs hxs; induction xs with
            | nil => rfl
            | cons X xs ih =>
              simp only [List.flatMap_cons, ← hF_in_eq X (hxs X (.head _)), ih fun Y hY => hxs Y (.tail _ hY)]
          exact hgen As_in fun _ h => h
        have hAs_in_sub : ([∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx₁ env₁ edges B
              (List.replicate B.entries.length .none)) ⊢@{IProp GF}
            [∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx₁ env₁ edges B (F_in B.id) :=
          tabs_bigSepL_mono_mem fun B hB => by rw [← hF_in_eq B hB]
        ihave HAs_in' := hAs_in_sub $$ HAs_in
        ihave Hno := OwnAbsDagNoEdge_of_toAbsMutBorrowNested (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ ectx₁
          env₁ env' edges F_in aid regions ℓ ℓ_in ty_outer τ_in ρ_o τ_o hty_outer As_in back_outer _
          (fun B hB => by dsimp only [F_in]; rw [tabs_find?_id_of_nodup hnd_in hB]; simp)
          hflat_in hpw_in hmem_in' her_in hnot_ell hpay_fn rfl (by simp [env', SymExecEnv.insertBack])
          (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) hclr.1 hexOut $$ HAs_in' Hpay_outer
        irevert Hno; rw [hflat_F]; iintro Hno; iexact Hno
      · irevert Hψ; change Ψ env' -∗ Ψ env'; iintro Hψ; iexact Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .symB _ aid regions σ ty hdepth hval, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, _ => by
      obtain ⟨a, hval_eq⟩ := hval
      have hclr := hwf_c.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := tabs_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      let env' := env_exec.insertBack aid fun _ => pure (dsr_toAbsSymBMap σ ty a)
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hwp; dsimp only; rw [hval_eq]; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro ⟨%a', %hval', Hregs⟩
      have ha_eq : a' = a := by rw [hval_eq] at hval'; cases hval'; rfl
      rcases ha_eq.symm with rfl
      imodintro; iexists env', slotRes, ectx, id
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
          fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, fun _ _ _ => rfl, fun _ => by simp, ?_, (fun _ hx => hx), ?_, rfl, rfl, .rfl⟩
        · intro id ha hf hm; have hne : id ≠ aid := fun he => hm (he ▸ .head _)
          simp [env', SymExecEnv.insertBack, hne, hfr id ha hf]
        · intro B hB ℓ₀ hℓ₀
          rcases List.mem_append.mp hB with h1 | h2
          · exact hloans_pre B h1 ℓ₀ hℓ₀
          · rw [List.mem_singleton.mp h2] at hℓ₀
            rw [mem_loansInAbs_iff, RegionAbs.containsLoan, List.any_eq_true] at hℓ₀
            rcases hℓ₀ with ⟨e, he, hce⟩
            rw [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩
            simp [AbsProjEntry.containsLoan] at hce
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          simp [env', SymExecEnv.insertBack, hne])); iexact Hdag
      isplitl [Hpre]
      · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          simp [env', SymExecEnv.insertBack, hne])); iexact Hpre
      isplitl [Hregs]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        ihave Hno := OwnAbsDagNoEdge_of_toAbsSymB_extract (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
          env' edges aid regions σ ty a hdepth (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) hclr.1 hexOut
          (by simp [env', SymExecEnv.insertBack]) $$ Hregs
        dsimp only; rw [show List.replicate (ty.projRegions.map fun r => AbsProjEntry.projBorrows σ ty [r]).length AbsEntryFrac.none =
          List.replicate ty.projRegions.length AbsEntryFrac.none by simp]
        iexact Hno
      · irevert Hψ; change Ψ env' -∗ Ψ env'; iintro Hψ; iexact Hψ
  termination_by _ v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sizeOf v
  decreasing_by
    all_goals (try subst_vars)
    all_goals (try (rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩))
    all_goals (try simp_wf)
    all_goals (try omega)

  private theorem tabs_toAbsListBackSync_step_core_ext {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat)
      (edges : List (HandoffEdge ctx GF)) (F_abs : AbsId → List AbsEntryFrac)
      (opaqueAdts : List TypeDeclId) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync Ω_mid : SymState) (hEnv : HiEnvEraseCoherent env ctx bridge)
      (hwf_e : HandoffEdgesWF Ω_mid edges) (hcoh_mid : ProjSlotTyCoherent Ω_mid)
      (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid) (TermPost : TerminationInfo → IProp GF) :
      ∀ {forbiddenIds : List AbsId} {fs : List SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (slotRes : SlotResMap ctx GF) (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx)
        (_hlist : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh forbiddenIds fs As xf)
        (As_pre : List RegionAbs) (Ψ : SymExecEnv ctx → IProp GF),
        EdgeResCtxWF Ω_mid ectx →
        TabsSlotResState env ctx bridge slotRes L γt U Ω_mid →
        (∀ ℓ ∈ Ω_mid.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins) →
        (As.map RegionAbs.id).Nodup →
        (∀ A ∈ As, A.id ∉ forbiddenIds ∧ Ω_mid.AbsIdFresh A.id) →
        (∀ B ∈ As_pre, B.id ∈ forbiddenIds ∧ Ω_mid.AbsIdFresh B.id ∧ B.parents = []) →
        (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) →
        (∀ B ∈ As_pre, ∀ ℓ ∈ loansInAbs B, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        NaPool γt (↑unsyncN) -∗
        ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) -∗
        ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (List.replicate B.entries.length .none)) -∗
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As fs -∗
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
        |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
          ⌜env'.vals = env_exec.vals ∧
            (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
            EdgeResCtxWF Ω_mid ectx' ∧
            TabsSlotResState env ctx bridge slotRes' L γt U Ω_mid ∧
            (∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins) ∧
            Function.Injective sw ∧
            (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
            (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
            Nonempty (CharonSlotResWit env ctx bridge L γt slotRes') ∧
            (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
            (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
            (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → aid ∉ As.map RegionAbs.id →
              env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) ∧
            (∀ x, env_exec.innerOrigin x ∈ env_exec.usedOrigins → env'.innerOrigin x ∈ env'.usedOrigins) ∧
            (∀ B ∈ As_pre ++ As, ∀ ℓ ∈ loansInAbs B, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
            ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
            (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
          NaPool γt (↑unsyncN) ∗
          ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) ∗
          ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (List.replicate B.entries.length .none)) ∗
          ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A (List.replicate A.entries.length .none)) ∗
          Ψ env'
    | _, _, _, _, slotRes, ectx, env_exec, .nil _, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, _, _, hfr, hloans_pre, _ => by
      iintro Hpool Hdag Hpre _ Hwp
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      imodintro; iexists env_exec, slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, hsr_mid.2, fun _ _ _ => rfl, fun _ => by simp,
        (fun aid ha hf _ => hfr aid ha hf), (fun _ hx => hx), (fun B hB ℓ hℓ => by
          rcases List.mem_append.mp hB with h1 | h2; exact hloans_pre B h1 ℓ hℓ; cases h2), rfl, rfl, .rfl⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]; · iexact Hdag
      isplitl [Hpre]; · iexact Hpre
      isplitl []; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .cons (f := f_hd) (fs := fs_tl) (As₁ := As₁) (As₂ := As₂) (xf₂ := xf₂) hd tl, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, hnd, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      rw [List.map_append, List.nodup_append] at hnd; rcases hnd with ⟨hnd1, hnd2, hdisj⟩
      iintro Hpool Hdag Hpre Hfs Hwp
      irevert Hfs; rw [ToAbsListBackSyncHeld.eq_def]; iintro ⟨Hhd, Htl⟩
      ihave Hhd' := tabs_toAbsBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob
        Ω_sync env_exec.vals (As₁ := As₁) (As₂ := As₁ ++ As₂)
        (fun e he => by rw [List.flatMap_append]; exact List.mem_append_left _ he) f_hd $$ Hhd
      ihave Htl' := tabs_toAbsListBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob
        Ω_sync env_exec.vals (As₁ := As₂) (As₂ := As₁ ++ As₂)
        (fun e he => by rw [List.flatMap_append]; exact List.mem_append_right _ he) fs_tl $$ Htl
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
      imod tabs_toAbsBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid _ slotRes ectx env_exec hd As_pre _
        hwf_c hsr_mid hio hwire_u hret_u hnd1 (fun A hA => hfresh A (List.mem_append_left _ hA)) hpre_wf hfr
        hloans_pre (fun A hA => hloans_As A (List.mem_append_left _ hA))
        $$ Hpool Hdag Hpre Hhd' Hwp with
        ⟨%env₁, %slotRes₁, %ectx₁, %sw₁,
         %⟨hv1, hus1, hwf_c1, hsr_mid1, hio1, hwu1, hru1, hinj1, hsl1, hsp1, hse1, hsw_io1, hect1, hfr1, hio_m1, hloans1, hedge1, hcons1, hsp_inv1⟩,
         Hpool1, Hdag1, Hpre1, HAs1, Hwp2⟩
      have htl' : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync env₁.vals Ω_mid.AbsIdFresh (As₁.map RegionAbs.id ++ forbiddenIds) fs_tl As₂ xf₂ := by
        rw [hv1]; exact tl
      have hfresh2 : ∀ A ∈ As₂, A.id ∉ As₁.map RegionAbs.id ++ forbiddenIds ∧ Ω_mid.AbsIdFresh A.id := fun A hA => by
        have hfrA := hfresh A (List.mem_append_right _ hA)
        refine ⟨fun hm => ?_, hfrA.2⟩
        rcases List.mem_append.mp hm with hm1 | hmf
        · exact hdisj A.id hm1 A.id (List.mem_map_of_mem hA) rfl
        · exact hfrA.1 hmf
      have hpre2_wf : ∀ B ∈ As₁ ++ As_pre, B.id ∈ As₁.map RegionAbs.id ++ forbiddenIds ∧ Ω_mid.AbsIdFresh B.id ∧ B.parents = [] := fun B hB => by
        rcases List.mem_append.mp hB with h1 | h2
        · exact ⟨List.mem_append_left _ (List.mem_map_of_mem h1), (hfresh B (List.mem_append_left _ h1)).2,
            tabs_toAbsBackSyncWF_parents_1 hd B h1⟩
        · exact ⟨List.mem_append_right _ (hpre_wf B h2).1, (hpre_wf B h2).2⟩
      have hfr_rec2 : ∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ As₁.map RegionAbs.id ++ forbiddenIds →
          env₁.backs aid = fun _ => pure (SlotValMap.empty ctx) := fun aid ha hm =>
        hfr1 aid ha (fun hf => hm (List.mem_append_right _ hf)) (fun hm1 => hm (List.mem_append_left _ hm1))
      have htl_eq : ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As₂ fs_tl =
          ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync env₁.vals As₂ fs_tl := by
        generalize fs_tl = gs
        induction gs with
        | nil => rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
        | cons g gs ih =>
          rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]; dsimp only
          rw [tabs_toAbsBackSyncHeld_congr_slotRes_vals opaqueAdts env ctx bridge L γt U sglob Ω_sync As₂
            (fun ℓ => (hsl1 ℓ).symm) (fun σ r => (hsp1 σ r).symm) hv1.symm g, ih]
      irevert Htl'; rw [htl_eq]; iintro Htl''
      ihave Hpre_cat := (BigSepL.bigSepL_append (PROP := IProp GF)).mpr $$ [HAs1 Hpre1]; · iframe HAs1 Hpre1
      imod tabs_toAbsListBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid TermPost slotRes₁ ectx₁ env₁ htl' (As₁ ++ As_pre) Ψ
        hwf_c1 hsr_mid1 hio1 hwu1 hru1 hnd2 hfresh2 hpre2_wf hfr_rec2
        (fun B hB ℓ₀ hℓ₀ => hloans1 B (by rcases List.mem_append.mp hB with h1 | h2; exact List.mem_append_right _ h1; exact List.mem_append_left _ h2) ℓ₀ hℓ₀)
        (fun A hA ℓ₀ hℓ₀ => hio_m1 ℓ₀ (hloans_As A (List.mem_append_right _ hA) ℓ₀ hℓ₀))
        $$ Hpool1 Hdag1 Hpre_cat Htl'' Hwp2 with
        ⟨%env₂, %slotRes₂, %ectx₂, %sw₂,
         %⟨hv2, hus2, hwf_c2, hsr_mid2, hio2, hwu2, hru2, hinj2, hsl2, hsp2, hse2, hsw_io2, hect2, hfr2, hio_m2, hloans2, hedge2, hcons2, hsp_inv2⟩,
         Hpool2, Hdag2, Hpre_cat2, HAs2, Hψ⟩
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpre_cat2 with ⟨HAs1', Hpre2⟩
      imodintro; iexists env₂, slotRes₂, ectx₂, sw₂ ∘ sw₁
      isplitr
      · ipureintro; refine ⟨hv2.trans hv1, fun o ho => hus2 o (hus1 o ho), hwf_c2, hsr_mid2, hio2, hwu2, hru2,
          hinj2.comp hinj1, (fun ℓ => (hsl2 ℓ).trans (hsl1 ℓ)), (fun σ r => (hsp2 σ r).trans (hsp1 σ r)),
          hse2, ?_, ?_, ?_, (fun x hx => hio_m2 x (hio_m1 x hx)), ?_,
          hedge2.trans hedge1, hcons2.trans hcons1, hsp_inv1.trans hsp_inv2⟩
        · intro x hx hnl; dsimp only [Function.comp_def]
          rw [hsw_io1 x hx (fun A hA => hnl A (List.mem_append_left _ hA))]
          exact hsw_io2 x hx (fun A hA => hnl A (List.mem_append_right _ hA))
        · intro id; refine ⟨?_, ?_, ?_, ?_⟩
          · rw [(hect2 id).1, (hect1 id).1, List.map_map]; rfl
          · rw [(hect2 id).2.1, (hect1 id).2.1, List.map_map]; rfl
          · rw [(hect2 id).2.2.1, (hect1 id).2.2.1, List.map_map]; rfl
          · rw [(hect2 id).2.2.2, (hect1 id).2.2.2, List.map_map]; rfl
        · intro aid ha hf hm; simp only [List.map_append, List.mem_append, not_or] at hm
          exact hfr2 aid ha (fun hm0 => by rcases List.mem_append.mp hm0 with h1 | h2; exact hm.1 h1; exact hf h2) hm.2
        · intro B hB ℓ₀ hℓ₀
          rcases List.mem_append.mp hB with h1 | h2
          · exact hloans2 B (List.mem_append_left _ (List.mem_append_right _ h1)) ℓ₀ hℓ₀
          · rcases List.mem_append.mp h2 with h2a | h2b
            · exact hloans2 B (List.mem_append_left _ (List.mem_append_left _ h2a)) ℓ₀ hℓ₀
            · exact hloans2 B (List.mem_append_right _ h2b) ℓ₀ hℓ₀
      isplitl [Hpool2]; · iexact Hpool2
      isplitl [Hdag2]; · iexact Hdag2
      isplitl [Hpre2]; · iexact Hpre2
      isplitl [HAs1' HAs2]
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
        isplitl [HAs1']
        · iexact HAs1'
        · iexact HAs2
      · iexact Hψ
  termination_by _ fs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sizeOf fs
  decreasing_by all_goals (simp_wf; all_goals try subst_vars; omega)
end

private theorem tabs_interpAbsDag_pushFreshZeroParentList {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes' : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx' : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω_mid : SymState} {env' : SymExecEnv ctx}
    (As : List RegionAbs)
    (hwf_c' : EdgeResCtxWF Ω_mid ectx') (hwf_e : HandoffEdgesWF Ω_mid edges) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hcoh_mid : ProjSlotTyCoherent Ω_mid) (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid)
    (hnd : (As.map RegionAbs.id).Nodup)
    (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hpar : ∀ A ∈ As, A.parents = [])
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hloans' : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (hio' : ∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hwire_u' : ∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins)
    (hret_u' : ∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins)
    (hfr' : ∀ aid, (Ω_mid.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) :
    ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) -∗
    ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A
      (List.replicate A.entries.length .none)) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' := by
  let env_bg' : SymExecEnv ctx :=
    { env' with backs := fun id => if Ω_mid.abs.any (fun B => B.id == id) then env'.backs id else fun _ => pure (SlotValMap.empty ctx) }
  have Hdag_sub :
      ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs Ω_mid env_bg' := by
    iintro Hlist
    unfold InterpAbsDag; isplitr
    · ipureintro; refine ⟨hwf_c', hwf_e, hEnv, hcoh_mid, hmut_mid,
        ⟨fun k τ₁ τ₂ hact => hsr'.1 k τ₁ τ₂ (fun ℓ hk => (mem_allLoans_iff_containsLoan (Ω_mid.pushAbsList As) ℓ).mpr
            (((mem_allLoans_iff_containsLoan Ω_mid ℓ).mp (hact ℓ hk)).elim Or.inl (·.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun ⟨B, hB, hb⟩ =>
              Or.inr (Or.inr (Or.inr ⟨B, List.mem_append_left _ hB, hb⟩)))))),
         fun ℓ e₁ e₂ len hl => hsr'.2 ℓ e₁ e₂ len (by
            dsimp only at hl ⊢; rw [mem_allLoans_iff_containsLoan] at hl ⊢
            exact hl.elim Or.inl (·.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun ⟨B, hB, hb⟩ =>
              Or.inr (Or.inr (Or.inr ⟨B, by simp [SymState.pushAbsList, hB], hb⟩)))))⟩,
        (fun aid ha => by
          have hf : (Ω_mid.abs.any fun B => B.id == aid) = false :=
            List.any_eq_false.mpr fun B hB hc => ha ⟨B, hB, beq_iff_eq.mp hc⟩
          dsimp only [env_bg']; simp only [hf, Bool.false_eq_true, ↓reduceIte]),
        hio', hwire_u', hret_u'⟩
    · iapply (tabs_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env') (env₂ := env_bg') (by
        have ht : (Ω_mid.abs.any fun X => X.id == B.id) = true := List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true _⟩
        dsimp only [env_bg']; simp only [ht, ↓reduceIte])); iexact Hlist
  iintro Hlist HAs
  ihave Hdag := Hdag_sub $$ Hlist
  have hwf_c'' : EdgeResCtxWF (Ω_mid.pushAbsList As) ectx' := by
    refine ⟨?_, hwf_c'.2.1, fun P hP => ?_, fun P hP k hk => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.pushAbsList, List.map_append]
      exact List.nodup_append.mpr ⟨hwf_c'.1, hnd, fun _ h1 _ h2 heq => by
        rw [List.mem_map] at h1 h2; rcases h1 with ⟨B, hB, rfl⟩; rcases h2 with ⟨A, hA, rfl⟩; exact hfresh A hA ⟨B, hB, heq⟩⟩
    · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with hP | hA
      · obtain ⟨hndP, hiffP⟩ := hwf_c'.2.2.1 P hP
        refine ⟨hndP, fun cid => (hiffP cid).trans ⟨fun ⟨C, hC, hm⟩ => ⟨C, by simp [SymState.pushAbsList, hC], hm⟩, fun ⟨C, hC, hid, hm⟩ => ?_⟩⟩
        rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC | hC'
        · exact ⟨C, hC, hid, hm⟩
        · rw [hpar C hC'] at hm; cases hm
      · have hclr := hwf_c'.fresh_isClearedAt P.id (hfresh P hA)
        refine ⟨hclr.1 ▸ List.nodup_nil, fun cid => ⟨(fun hc => by rw [hclr.1] at hc; cases hc), fun ⟨C, hC, _, hm⟩ => ?_⟩⟩
        rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC | hC'
        · exact absurd hm (hno_child P hA C hC)
        · rw [hpar C hC'] at hm; cases hm
    · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with hP | hA
      · obtain ⟨hk_t, hk_in, hk_out⟩ := hwf_c'.2.2.2.1 P hP k hk
        refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
        · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hBA
          · exact hk_in B hB p hp
          · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt B.id (hfresh B hBA))] at hp; cases hp
        · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hBA
          · exact hk_out B hB p hp
          · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt B.id (hfresh B hBA))] at hp; cases hp
      · rw [(hwf_c'.fresh_isClearedAt P.id (hfresh P hA)).2.2.2.2.2] at hk; cases hk
    · have hnil : As.flatMap (fun A => ectx'.inWiresOf A.id) = [] :=
        List.flatMap_eq_nil_iff.mpr fun A hA => EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt A.id (hfresh A hA))
      simpa only [SymState.pushAbsList, List.flatMap_append, hnil, List.append_nil] using hwf_c'.2.2.2.2.1
    · have hnil : As.flatMap (fun A => ectx'.outWiresOf A.id) = [] :=
        List.flatMap_eq_nil_iff.mpr fun A hA => EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt A.id (hfresh A hA))
      simpa only [SymState.pushAbsList, List.flatMap_append, hnil, List.append_nil] using hwf_c'.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hA₁) with hA₁ | hA₁
      · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB₁) with hB₁ | hB₁
        · exact hwf_c'.2.2.2.2.2.2.1 A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
        · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt B₁.id (hfresh B₁ hB₁))] at hp₂; cases hp₂
      · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt A₁.id (hfresh A₁ hA₁))] at hp₁; cases hp₁
    · intro aid ha; exact hwf_c'.fresh_isClearedAt aid fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩
  have hwf_e' : HandoffEdgesWF (Ω_mid.pushAbsList As) edges := fun e he =>
    let ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hm⟩⟩ := hwf_e e he
    ⟨hs, ⟨P, by simp [SymState.pushAbsList, hP], hp⟩, ⟨C, by simp [SymState.pushAbsList, hC], hc, hm⟩⟩
  have hio_all' : ∀ ℓ ∈ (Ω_mid.pushAbsList As).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ
    rcases hℓ with h_loc | h_an | h_st | ⟨B, hB, hb⟩
    · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inl h_loc))
    · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inl h_an)))
    · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inr (Or.inl h_st))))
    · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
      · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, hb⟩))))
      · exact hloans' B hA ℓ ((mem_loansInAbs_iff ℓ B).mpr hb)
  have hwire_all' : ∀ B ∈ (Ω_mid.pushAbsList As).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env'.usedOrigins := fun B hB o r τ hm => by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
    · exact hwire_u' B hB o r τ hm
    · have hclr := hwf_c'.fresh_isClearedAt B.id (hfresh B hA); simp [hclr.2.1, hclr.2.2.1, hclr.2.2.2.1, hclr.2.2.2.2.1] at hm
  have hret_all' : ∀ B ∈ (Ω_mid.pushAbsList As).abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun B hB k hk o r hko => by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
    · exact hret_u' B hB k hk o r hko
    · rw [(hwf_c'.fresh_isClearedAt B.id (hfresh B hA)).2.2.2.2.2] at hk; cases hk
  have hAs_sub : ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A
        (List.replicate A.entries.length .none)) ⊢@{IProp GF}
      [∗list] A ∈ As, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A (F_abs A.id) :=
    tabs_bigSepL_mono_mem fun A hA => by rw [hF_none A hA]; exact OwnAbsDagNoEdge.to_entry
  ihave HAs' := hAs_sub $$ HAs
  ihave Hdag' := InterpAbsDag_pushAbsList hwf_c'' hwf_e' hcoh' hmut' hsr' hfr' hio_all' hwire_all' hret_all'
    (fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_bg') (env₂ := env') (by
      have ht : (Ω_mid.abs.any fun X => X.id == B.id) = true := List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true _⟩
      dsimp only [env_bg']; simp only [ht, ↓reduceIte])) $$ Hdag HAs'
  iexact Hdag'

/-- Execute `ToAbsListBackSync` (`xf env_exec`) and advance `InterpAbsDag` to `Ω_mid.pushAbsList As`,
    additionally forwarding `ectx'.edgeRes = ectx.edgeRes`, `ectx'.consumers = ectx.consumers`,
    and `ectx.spWireInv ⊢ ectx'.spWireInv` from `InterpAbsDag_mintFreshLoan`. -/
theorem InterpAbsDag_of_toAbsListBackSync_ext {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {opaqueAdts : List TypeDeclId} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_sync Ω_mid : SymState} {env_exec : SymExecEnv ctx} {fs : List SymVal} {As : List RegionAbs}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf_list : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh [] fs As xf)
    (hnd : (As.map RegionAbs.id).Nodup) (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As)) (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hwit : Nonempty (CharonSlotResWit env ctx bridge L γt slotRes))
    (hloans_init : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv ctx → IProp GF) :
    ⊢@{IProp GF}
      (InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_mid env_exec -∗
       NaPool γt (↑unsyncN) -∗ ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As fs -∗
       _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
       |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
         ⌜env'.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
           Function.Injective sw ∧ (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
           (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ Nonempty (CharonSlotResWit env ctx bridge L γt slotRes') ∧
           (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
           (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
         NaPool γt (↑unsyncN) ∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' ∗ Ψ env') := by
  iintro Hdag Hpool Hheld Hwp
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_m, hmut_m, hsr_m, hfr, hio, hwu, hru⟩, Hdag⟩
  unfold InterpAbsDag; icases Hdag with ⟨_, Hlist⟩
  imod tabs_toAbsListBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
    opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_m hmut_m TermPost slotRes ectx env_exec hwf_list [] Ψ
    hwf_c ⟨hsr_m, hwit⟩ hio hwu hru hnd (fun A hA => ⟨(fun hm => by cases hm), hfresh A hA⟩)
    (fun _ h => by cases h) (fun aid ha _ => hfr aid ha) (fun _ h => by cases h) hloans_init
    $$ Hpool Hlist [] Hheld Hwp with
    ⟨%env', %slotRes', %ectx', %sw,
     %⟨hv', hus', hwf_c', hsr_m', hio', hwu', hru', hinj', hsl', hsp', hse', hsw_io', hect', hfr', _, hloans', hedge', hcons', hsp_inv'⟩,
     Hpool', Hlist', _, HAs, Hψ⟩
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hfr_push : ∀ aid, (Ω_mid.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid ha => hfr' aid (fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
      (fun hm => by cases hm) (fun hm => by rw [List.mem_map] at hm; rcases hm with ⟨A, hA, hid⟩; exact ha ⟨A, by simp [SymState.pushAbsList, hA], hid⟩)
  have hsr_fin : SlotResEraseCoherent ctx slotRes' L U (· ∈ (Ω_mid.pushAbsList As).allLoans) := by
    refine ⟨fun k τ₁ τ₂ hact heq her a₁ => ?_, fun ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast => ?_⟩
    · cases k with
      | loan ℓ => rw [hsl' ℓ]; exact hsr'.1 (.loan ℓ) τ₁ τ₂ hact heq her a₁
      | proj _ _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ =>
        exact hsr_m'.1.1 _ τ₁ τ₂ (fun _ h => by cases h) (fun _ h => by cases h) her a₁
    · rw [hsl' ℓ]; exact hsr'.2 ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast
  ihave Hdag' := tabs_interpAbsDag_pushFreshZeroParentList As hwf_c' hwf_e hEnv hcoh_m hmut_m hnd hfresh
    (tabs_toAbsBackSyncWF_parents_2 hwf_list) hno_child hcoh' hmut' hsr_fin
    (fun A hA ℓ hℓ => hloans' A (List.mem_append_right _ hA) ℓ hℓ) hF_none hio' hwu' hru' hfr_push $$ Hlist' HAs
  imodintro; iexists env', slotRes', ectx', sw
  isplitr; · ipureintro; exact ⟨hv', hus', hinj', hsl', hsp', hse', hsw_io', hect', hedge', hcons', hsp_inv'⟩
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hdag']; · irevert Hdag'; unfold InterpAbsDag; iintro Hdag'; iexact Hdag'
  · iexact Hψ

/-- Execute `ToAbsBackSync` (`xf env_exec`) and advance `InterpAbsDag` to `Ω_mid.pushAbsList As`,
    additionally forwarding `ectx'.edgeRes = ectx.edgeRes`, `ectx'.consumers = ectx.consumers`,
    and `ectx.spWireInv ⊢ ectx'.spWireInv` from `InterpAbsDag_mintFreshLoan`. -/
theorem InterpAbsDag_of_toAbsBackSync_ext {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {opaqueAdts : List TypeDeclId} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_sync Ω_mid : SymState} {env_exec : SymExecEnv ctx} {v : SymVal} {As : List RegionAbs}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf_sync : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh [] v As xf)
    (hnd : (As.map RegionAbs.id).Nodup) (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As)) (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hwit : Nonempty (CharonSlotResWit env ctx bridge L γt slotRes))
    (hloans_init : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv ctx → IProp GF) :
    ⊢@{IProp GF}
      (InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_mid env_exec -∗
       NaPool γt (↑unsyncN) -∗ ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As v -∗
       _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
       |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
         ⌜env'.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
           Function.Injective sw ∧ (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
           (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ Nonempty (CharonSlotResWit env ctx bridge L γt slotRes') ∧
           (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
           (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
         NaPool γt (↑unsyncN) ∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' ∗ Ψ env') := by
  iintro Hdag Hpool Hheld Hwp
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_m, hmut_m, hsr_m, hfr, hio, hwu, hru⟩, Hdag⟩
  unfold InterpAbsDag; icases Hdag with ⟨_, Hlist⟩
  imod tabs_toAbsBackSync_step_core_ext env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
    opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_m hmut_m TermPost slotRes ectx env_exec hwf_sync [] Ψ
    hwf_c ⟨hsr_m, hwit⟩ hio hwu hru hnd (fun A hA => ⟨(fun hm => by cases hm), hfresh A hA⟩)
    (fun _ h => by cases h) (fun aid ha _ => hfr aid ha) (fun _ h => by cases h) hloans_init
    $$ Hpool Hlist [] Hheld Hwp with
    ⟨%env', %slotRes', %ectx', %sw,
     %⟨hv', hus', hwf_c', hsr_m', hio', hwu', hru', hinj', hsl', hsp', hse', hsw_io', hect', hfr', _, hloans', hedge', hcons', hsp_inv'⟩,
     Hpool', Hlist', _, HAs, Hψ⟩
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hfr_push : ∀ aid, (Ω_mid.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid ha => hfr' aid (fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
      (fun hm => by cases hm) (fun hm => by rw [List.mem_map] at hm; rcases hm with ⟨A, hA, hid⟩; exact ha ⟨A, by simp [SymState.pushAbsList, hA], hid⟩)
  have hsr_fin : SlotResEraseCoherent ctx slotRes' L U (· ∈ (Ω_mid.pushAbsList As).allLoans) := by
    refine ⟨fun k τ₁ τ₂ hact heq her a₁ => ?_, fun ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast => ?_⟩
    · cases k with
      | loan ℓ => rw [hsl' ℓ]; exact hsr'.1 (.loan ℓ) τ₁ τ₂ hact heq her a₁
      | proj _ _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ =>
        exact hsr_m'.1.1 _ τ₁ τ₂ (fun _ h => by cases h) (fun _ h => by cases h) her a₁
    · rw [hsl' ℓ]; exact hsr'.2 ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast
  ihave Hdag' := tabs_interpAbsDag_pushFreshZeroParentList As hwf_c' hwf_e hEnv hcoh_m hmut_m hnd hfresh
    (tabs_toAbsBackSyncWF_parents_1 hwf_sync) hno_child hcoh' hmut' hsr_fin
    (fun A hA ℓ hℓ => hloans' A (List.mem_append_right _ hA) ℓ hℓ) hF_none hio' hwu' hru' hfr_push $$ Hlist' HAs
  imodintro; iexists env', slotRes', ectx', sw
  isplitr; · ipureintro; exact ⟨hv', hus', hinj', hsl', hsp', hse', hsw_io', hect', hedge', hcons', hsp_inv'⟩
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hdag']; · irevert Hdag'; unfold InterpAbsDag; iintro Hdag'; iexact Hdag'
  · iexact Hψ

/-- Advance Conjunct #20 (`CharonExtRetInv`) across `ToAbsBackSync` via `ectx.spWireInv ⊢ ectx'.spWireInv`. -/
theorem CharonExtRetInv_of_spWireInv {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt))
    (extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc))
    {ectx ectx' : EdgeResCtx ctx GF}
    {opaqueBag : List (OpaqueSymBEntry T ctx GF)}
    (hsp : ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv) :
    CharonExtRetInv relays extRet ectx opaqueBag ⊢@{IProp GF}
      CharonExtRetInv relays extRet ectx' opaqueBag :=
  CharonExtRetInv_congr (fun rel h _ => ⟨rel, h, rfl, rfl, rfl⟩) hsp

end ToAbsBackSyncDagExt


/-! ## Section 2: Dual-`(owns', L')` `ToAbs` Fraction Conservation & `InterpAbsShrDagEager` Push -/

section ToAbsDualFracAndShrDag

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem complSymsShrFracSum_append (krate : Crate) (Γ_symB : SymBValEnv)
    (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (cs₁ cs₂ : List SymId) :
    complSymsShrFracSum krate Γ_symB L' ℓ_p (cs₁ ++ cs₂) =
      complSymsShrFracSum krate Γ_symB L' ℓ_p cs₁ +
        complSymsShrFracSum krate Γ_symB L' ℓ_p cs₂ := by
  simp [complSymsShrFracSum, List.map_append, List.sum_append]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absEntriesResFracSum_append_len (ownsSnap : LLBC.Loan → Bool)
    (L' : LLBC.Loan → LLBC.Loan) (es₁ es₂ : List AbsProjEntry)
    (fs₁ fs₂ : List AbsEntryFrac) (ℓ_p : LLBC.Loan) (hlen : es₁.length = fs₁.length) :
    absEntriesResFracSum ownsSnap L' (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_p =
      absEntriesResFracSum ownsSnap L' es₁ fs₁ ℓ_p +
        absEntriesResFracSum ownsSnap L' es₂ fs₂ ℓ_p := by
  induction es₁ generalizing fs₁ with
  | nil =>
    cases fs₁ with
    | nil => simp [absEntriesResFracSum]
    | cons _ _ => simp at hlen
  | cons e es₁ ih =>
    cases fs₁ with
    | nil => simp at hlen
    | cons f fs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, absEntriesResFracSum_cons, ih fs₁ hlen, Rat.add_assoc]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symBsInToAbsVal_eq_nil_of_hasNoSymB :
    ∀ v : SymVal, v.hasNoSymB = true → symBsInToAbsVal v = [] := by
  intro v hno
  cases hcs : symBsInToAbsVal v with
  | nil => rfl
  | cons σ tl =>
    have hc := symBsInToAbsVal_containsSymB σ v (by rw [hcs]; exact .head _)
    rw [ovs_containsSymB_false_of_hasNoSymB v hno σ] at hc; cases hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hasNoSymB_of_hasNoLoansOrBorrows (v : SymVal) (h : v.hasNoLoansOrBorrows = true) :
    v.hasNoSymB = true := by
  suffices aux : ∀ w : SymVal, w.hasBorrows = false → w.hasNoSymB = true from
    aux v ((SymVal.hasNoLoansOrBorrows_iff v).mp h).2
  intro w; induction w using SymVal.ind with
  | symB _ _ | borrowMut _ _ => intro hb; simp [SymVal.hasBorrows] at hb
  | box inner ih | loanShr _ inner ih =>
    intro hb; simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.hasBorrows] using hb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hb
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hb
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false, true_implies]
    exact fun ⟨f, hf⟩ => ih f hf (Bool.eq_false_iff.mpr (hb ⟨f, hf⟩))
  | _ => intro _; simp [SymVal.hasNoSymB]

mutual
  /-- Structural shape alignment between `v : SymVal` and `τ : SymTy` matching `typedValShrFracSum`. -/
  def ToAbsValShapeAligned (krate : Crate) (v : SymVal) (τ : SymTy) : Prop :=
    match v with
    | .borrowShr _ _ => ∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Shared
    | .box inner => ∃ innerTy, ovsStripPatternsCore τ = .box innerTy ∧ ToAbsValShapeAligned krate inner innerTy
    | .borrowMut _ inner => ∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Mut ∧ ToAbsValShapeAligned krate inner innerTy
    | .tuple fs =>
      match ovsStripPatternsCore τ with
      | .tuple τs => fs.length = τs.length ∧ ToAbsValShapeAlignedList krate fs τs
      | .adt id rs ts cs trs =>
        ∃ fTys, structFieldSymTys? krate id rs ts cs trs = some fTys ∧
          fs.length = fTys.length ∧ ToAbsValShapeAlignedList krate fs fTys
      | _ => False
    | .variant tyId vid disc fs =>
      ∃ rs ts cs trs vTys,
        ovsStripPatternsCore τ = .adt tyId rs ts cs trs ∧
        enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs = some vTys ∧
        fs.length = vTys.length ∧ ToAbsValShapeAlignedList krate fs vTys
    | .array _ es =>
      ∃ elemTy len, ovsStripPatternsCore τ = .array elemTy len ∧
        ToAbsValShapeAlignedList krate es (List.replicate es.length elemTy)
    | .slice _ es =>
      (∃ elemTy, ovsStripPatternsCore τ = .slice elemTy ∧
        ToAbsValShapeAlignedList krate es (List.replicate es.length elemTy)) ∨
      (∃ elemTy len, ovsStripPatternsCore τ = .array elemTy len ∧
        ToAbsValShapeAlignedList krate es (List.replicate es.length elemTy))
    | _ => True
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def ToAbsValShapeAlignedList (krate : Crate) : List SymVal → List SymTy → Prop
    | [], [] => True
    | f :: fs, t :: ts => ToAbsValShapeAligned krate f t ∧ ToAbsValShapeAlignedList krate fs ts
    | _, _ => False
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Structural shape alignment between `snap : SymBInnerSnap`, `v_sym : SymVal`, and `τ : SymTy`
      matching `symBInnerFracSumCore`. -/
  def ToAbsInnerShapeAligned (krate : Crate) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : Prop :=
    match snap with
    | .none => True
    | .shr v_in _ sub _ _ _ =>
      ∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Shared ∧
        v_in.hasLoans = false ∧ v_in.mutBorrowPayloadsPlain = true ∧ v_in.hasResBorrow = false ∧
        ToAbsValShapeAligned krate v_in innerTy ∧ ToAbsInnerShapeAligned krate sub v_in innerTy
    | .fields ss =>
      match v_sym, ovsStripPatternsCore τ with
      | .box inner, .box innerTy =>
        match ss with | [s] => ToAbsInnerShapeAligned krate s inner innerTy | _ => False
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        match ss with | [s] => ToAbsInnerShapeAligned krate s inner innerTy | _ => False
      | .tuple fs, .tuple τs =>
        ss.length = fs.length ∧ fs.length = τs.length ∧ ToAbsInnerShapeAlignedList krate ss fs τs
      | .tuple fs, .adt id rs ts cs trs =>
        ∃ fTys, structFieldSymTys? krate id rs ts cs trs = some fTys ∧
          ss.length = fs.length ∧ fs.length = fTys.length ∧ ToAbsInnerShapeAlignedList krate ss fs fTys
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        tyId = tyId' ∧ ∃ vTys, enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs = some vTys ∧
          ss.length = fs.length ∧ fs.length = vTys.length ∧ ToAbsInnerShapeAlignedList krate ss fs vTys
      | .array _ es, .array elemTy' _ =>
        ss.length = es.length ∧ ToAbsInnerShapeAlignedList krate ss es (List.replicate es.length elemTy')
      | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ =>
        ss.length = es.length ∧ ToAbsInnerShapeAlignedList krate ss es (List.replicate es.length elemTy')
      | _, _ => False
  termination_by (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def ToAbsInnerShapeAlignedList (krate : Crate) : List SymBInnerSnap → List SymVal → List SymTy → Prop
    | [], [], [] => True
    | s :: ss, f :: fs, t :: ts =>
      ToAbsInnerShapeAligned krate s f t ∧ ToAbsInnerShapeAlignedList krate ss fs ts
    | _, _, _ => False
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Plainness & shape alignment for a `.symB σ _` binding in `Γ_symB` promoted by `ToAbs.symB`. -/
def ToAbsSymBEntryOk (krate : Crate) (Γ_symB : SymBValEnv) (σ : SymId) : Prop :=
  ∀ e : SymBValEntry, Γ_symB.get? σ = some e →
    e.valSym.mutBorrowPayloadsPlain = true ∧
    e.valSym.hasResBorrow = false ∧
    ToAbsValShapeAligned krate e.valSym e.origTy ∧
    ToAbsInnerShapeAligned krate e.inner e.valSym e.origTy

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_allRegions_stripPatternsCore : ∀ τ : SymTy, (ovsStripPatternsCore τ).allRegions = τ.allRegions
  | .pattern base _ => by simpa [ovsStripPatternsCore, SymTy.allRegions] using tabs_allRegions_stripPatternsCore base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_valShrFracSum_eq_typed_pure
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (hEr : R.contains .erased = true) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (F : BorShrFracMap),
      v.hasLoans = false → v.mutBorrowPayloadsPlain = true → v.hasResBorrow = false →
      ToAbsValShapeAligned krate v τ → (∀ ρ ∈ τ.allRegions, R.contains ρ = true) →
      valShrFracSum ownsSnap L F ℓ_phys v = typedValShrFracSum krate L R F ℓ_phys v τ := by
  have hlist : ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F₀ : BorShrFracMap),
      (∀ f ∈ fs, ∀ t F', f.hasLoans = false → f.mutBorrowPayloadsPlain = true → f.hasResBorrow = false →
        ToAbsValShapeAligned krate f t → (∀ ρ ∈ t.allRegions, R.contains ρ = true) →
        valShrFracSum ownsSnap L F' ℓ_phys f = typedValShrFracSum krate L R F' ℓ_phys f t) →
      (∀ f ∈ fs, f.hasLoans = false) → (∀ f ∈ fs, f.mutBorrowPayloadsPlain = true) →
      (∀ f ∈ fs, f.hasResBorrow = false) → ToAbsValShapeAlignedList krate fs τs →
      (∀ t ∈ τs, ∀ ρ ∈ t.allRegions, R.contains ρ = true) →
      valShrFracSumList ownsSnap L F₀ ℓ_phys k fs = typedValShrFracSumList krate L R F₀ ℓ_phys k fs τs := by
    intro k fs; induction fs generalizing k with
    | nil =>
      intro τs F₀ _ _ _ _ hs _
      cases τs with
      | nil => rw [valShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
      | cons _ _ => rw [ToAbsValShapeAlignedList.eq_def] at hs; exact False.elim hs
    | cons f fs ih =>
      intro τs F₀ hih hnl hpl hnr hs hcov; cases τs with
      | nil => rw [ToAbsValShapeAlignedList.eq_def] at hs; exact False.elim hs
      | cons t ts =>
        rw [ToAbsValShapeAlignedList.eq_def] at hs
        rw [valShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
        rw [hih f (.head _) t (F₀.atIdx k) (hnl f (.head _)) (hpl f (.head _)) (hnr f (.head _)) hs.1 (hcov t (.head _)),
          ih (k + 1) ts F₀ (fun g hg => hih g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg))
            (fun g hg => hpl g (.tail _ hg)) (fun g hg => hnr g (.tail _ hg)) hs.2 (fun s hs' => hcov s (.tail _ hs'))]
  intro v τ F hnl hpl hnr hsh hcov
  induction v using SymVal.ind generalizing τ F with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | sym _ _ | symB _ _ | ignored _ | borrowFake _ =>
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]
  | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hnl
  | borrowRes _ _ => simp [SymVal.hasResBorrow] at hnr
  | borrowMut _ inner =>
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    exact valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys F.atInner inner
      (SymVal.isPlain_imp_hasNoLoansOrBorrows inner (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl))
  | borrowShr ℓ _ =>
    rw [ToAbsValShapeAligned.eq_def] at hsh; rcases hsh with ⟨ρ, innerTy, hst⟩
    have hst' : ovsStripPatterns τ = .ref ρ innerTy .Shared := (ovsStripPatterns_eq_core τ).trans hst
    have hR : R.contains ρ = true := hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simp [SymTy.allRegions])
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hst']; dsimp only; rw [hR]
  | box inner ih =>
    rw [ToAbsValShapeAligned.eq_def] at hsh; rcases hsh with ⟨innerTy, hst, hsh_i⟩
    have hst' : ovsStripPatterns τ = .box innerTy := (ovsStripPatterns_eq_core τ).trans hst
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hst']; dsimp only
    exact ih innerTy F.atInner (by simpa [SymVal.hasLoans] using hnl)
      (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
      (by simpa [SymVal.hasResBorrow] using hnr) hsh_i
      fun ρ hρ => hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
  | tuple fs ih =>
    have hnl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      exact Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)
    have hpl' : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ fs, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies] at hnr
      exact Bool.eq_false_iff.mpr (hnr ⟨f, hf⟩)
    rw [ToAbsValShapeAligned.eq_def] at hsh
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, ovsStripPatterns_eq_core]
    cases hst : ovsStripPatternsCore τ with
    | tuple τs =>
      simp only [hst] at hsh
      exact hlist 0 fs τs F ih hnl' hpl' hnr' hsh.2 fun t ht ρ hρ =>
        hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst, SymTy.allRegions, List.mem_flatMap]; exact ⟨⟨t, ht⟩, List.mem_attach _ _, hρ⟩)
    | adt id rs ts cs trs =>
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨fTys, hsf, _, hsh_l⟩; rw [hsf]
      exact hlist 0 fs fTys F ih hnl' hpl' hnr' hsh_l fun ft hft ρ hρ =>
        (hadt.1 id rs ts cs trs fTys hsf ft hft ρ hρ).elim (· ▸ hEr)
          fun hm => hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; exact hm)
    | _ => simp only [hst] at hsh
  | variant tyId vid disc fs ih =>
    have hnl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      exact Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)
    have hpl' : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ fs, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies] at hnr
      exact Bool.eq_false_iff.mpr (hnr ⟨f, hf⟩)
    rw [ToAbsValShapeAligned.eq_def] at hsh
    rcases hsh with ⟨rs, ts, cs, trs, vTys, hst, hen, _, hsh_l⟩
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, ovsStripPatterns_eq_core, hst]
    simp only [beq_self_eq_true, ↓reduceIte, hen]
    exact hlist 0 fs vTys F ih hnl' hpl' hnr' hsh_l fun vt hvt ρ hρ =>
      (hadt.2 tyId vid disc rs ts cs trs vTys hen vt hvt ρ hρ).elim (· ▸ hEr)
        fun hm => hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; exact hm)
  | array _ es ih =>
    have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      exact Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)
    have hpl' : ∀ f ∈ es, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ es, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies] at hnr
      exact Bool.eq_false_iff.mpr (hnr ⟨f, hf⟩)
    rw [ToAbsValShapeAligned.eq_def] at hsh; rcases hsh with ⟨elemTy, len, hst, hsh_l⟩
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, ovsStripPatterns_eq_core, hst]
    exact hlist 0 es (List.replicate es.length elemTy) F ih hnl' hpl' hnr' hsh_l fun t ht ρ hρ => by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
      exact hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
  | slice _ es ih =>
    have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      exact Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)
    have hpl' : ∀ f ∈ es, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ es, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies] at hnr
      exact Bool.eq_false_iff.mpr (hnr ⟨f, hf⟩)
    rw [ToAbsValShapeAligned.eq_def] at hsh
    rcases hsh with ⟨elemTy, hst, hsh_l⟩ | ⟨elemTy, len, hst, hsh_l⟩ <;>
    · rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, ovsStripPatterns_eq_core, hst]
      exact hlist 0 es (List.replicate es.length elemTy) F ih hnl' hpl' hnr' hsh_l fun t ht ρ hρ => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
        exact hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_inner_shrFracSum_eq_symBInnerFracSum_pure
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (hEr : R.contains .erased = true) (ℓ_phys : LLBC.Loan) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      ToAbsInnerShapeAligned krate snap v_sym τ →
      (∀ ρ ∈ τ.allRegions, R.contains ρ = true) →
      snap.shrFracSum ownsSnap L ℓ_phys = symBInnerFracSumCore krate L R ℓ_phys snap v_sym τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ f t, ToAbsInnerShapeAligned krate s f t → (∀ ρ ∈ t.allRegions, R.contains ρ = true) →
        s.shrFracSum ownsSnap L ℓ_phys = symBInnerFracSumCore krate L R ℓ_phys s f t) →
      ToAbsInnerShapeAlignedList krate ss fs τs →
      (∀ t ∈ τs, ∀ ρ ∈ t.allRegions, R.contains ρ = true) →
      SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss = symBInnerFracSumListCore krate L R ℓ_phys ss fs τs := by
    intro ss; induction ss with
    | nil =>
      intro fs τs _ hsh _
      cases fs with
      | cons _ _ => rw [ToAbsInnerShapeAlignedList.eq_def] at hsh; exact False.elim hsh
      | nil => cases τs with
        | cons _ _ => rw [ToAbsInnerShapeAlignedList.eq_def] at hsh; exact False.elim hsh
        | nil => rw [SymBInnerSnap.shrFracSumList.eq_def, symBInnerFracSumListCore.eq_def]
    | cons s ss ih =>
      intro fs τs hrec hsh hcov; cases fs with
      | nil => rw [ToAbsInnerShapeAlignedList.eq_def] at hsh; exact False.elim hsh
      | cons f fs => cases τs with
        | nil => rw [ToAbsInnerShapeAlignedList.eq_def] at hsh; exact False.elim hsh
        | cons t ts =>
          rw [ToAbsInnerShapeAlignedList.eq_def] at hsh; dsimp only at hsh
          rw [SymBInnerSnap.shrFracSumList.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
          rw [hrec s (.head _) f t hsh.1 (hcov t (.head _)),
            ih fs ts (fun z hz => hrec z (.tail _ hz)) hsh.2 (fun u hu => hcov u (.tail _ hu))]
  intro snap; induction snap using SymBInnerSnap.ind with
  | none =>
    intro v_sym τ _ _; rw [SymBInnerSnap.shrFracSum.eq_def, symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro v_sym τ hsh hcov
    rw [ToAbsInnerShapeAligned.eq_def] at hsh; dsimp only at hsh
    rcases hsh with ⟨ρ, innerTy, hst, hnl, hpl, hnr, hsh_v, hsh_s⟩
    have hcov_in : ∀ ρ' ∈ innerTy.allRegions, R.contains ρ' = true := fun ρ' hρ' =>
      hcov ρ' (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simp [SymTy.allRegions, hρ'])
    rw [SymBInnerSnap.shrFracSum.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
    rw [ovsStripPatterns_eq_core, hst]; dsimp only
    rw [tabs_valShrFracSum_eq_typed_pure krate hadt ownsSnap L R hEr ℓ_phys v_in innerTy F_in hnl hpl hnr hsh_v hcov_in,
      ih v_in innerTy hsh_s hcov_in]
  | fields ss ih =>
    intro v_sym τ hsh hcov
    rw [ToAbsInnerShapeAligned.eq_def] at hsh; dsimp only at hsh
    rw [SymBInnerSnap.shrFracSum.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
    rw [ovsStripPatterns_eq_core]
    cases v_sym with
    | box inner =>
      cases hst : ovsStripPatternsCore τ with
      | box innerTy =>
        rw [hst] at hsh; dsimp only at hsh ⊢
        cases ss with
        | nil => exact False.elim hsh
        | cons s tl =>
          cases tl with
          | nil =>
            simp only [SymBInnerSnap.shrFracSumList, Rat.add_zero]
            exact ih s (.head _) inner innerTy hsh fun ρ hρ =>
              hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
          | cons _ _ => exact False.elim hsh
      | _ => rw [hst] at hsh; exact False.elim hsh
    | borrowMut ℓ inner =>
      cases hst : ovsStripPatternsCore τ with
      | ref ρ innerTy rk =>
        cases rk with
        | Shared => rw [hst] at hsh; exact False.elim hsh
        | Mut =>
          rw [hst] at hsh; dsimp only at hsh ⊢
          cases ss with
          | nil => exact False.elim hsh
          | cons s tl =>
            cases tl with
            | nil =>
              simp only [SymBInnerSnap.shrFracSumList, Rat.add_zero]
              exact ih s (.head _) inner innerTy hsh fun ρ' hρ' =>
                hcov ρ' (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simp [SymTy.allRegions, hρ'])
            | cons _ _ => exact False.elim hsh
      | _ => rw [hst] at hsh; exact False.elim hsh
    | tuple fs =>
      cases hst : ovsStripPatternsCore τ with
      | tuple τs =>
        rw [hst] at hsh; dsimp only at hsh ⊢
        rcases hsh with ⟨hl1, hl2, hsh_l⟩
        simp only [hl1, hl2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact hlist ss fs τs ih hsh_l fun t ht ρ hρ =>
          hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst, SymTy.allRegions, List.mem_flatMap]; exact ⟨⟨t, ht⟩, List.mem_attach _ _, hρ⟩)
      | adt id rs ts cs trs =>
        rw [hst] at hsh; dsimp only at hsh ⊢
        rcases hsh with ⟨fTys, hsf, hl1, hl2, hsh_l⟩; rw [hsf]
        simp only [hl1, hl2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact hlist ss fs fTys ih hsh_l fun ft hft ρ hρ =>
          (hadt.1 id rs ts cs trs fTys hsf ft hft ρ hρ).elim (· ▸ hEr)
            fun hm => hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; exact hm)
      | _ => rw [hst] at hsh; exact False.elim hsh
    | variant tyId vid disc fs =>
      cases hst : ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs =>
        rw [hst] at hsh; dsimp only at hsh ⊢
        rcases hsh with ⟨rfl, vTys, hen, hl1, hl2, hsh_l⟩
        simp only [beq_self_eq_true, ↓reduceIte, hen, hl1, hl2, Bool.and_self]
        exact hlist ss fs vTys ih hsh_l fun vt hvt ρ hρ =>
          (hadt.2 tyId vid disc rs ts cs trs vTys hen vt hvt ρ hρ).elim (· ▸ hEr)
            fun hm => hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; exact hm)
      | _ => rw [hst] at hsh; exact False.elim hsh
    | array _ es =>
      cases hst : ovsStripPatternsCore τ with
      | array elemTy' _ =>
        rw [hst] at hsh; dsimp only at hsh ⊢
        rcases hsh with ⟨hl, hsh_l⟩
        simp only [hl, beq_self_eq_true, ↓reduceIte]
        exact hlist ss es (List.replicate es.length elemTy') ih hsh_l fun t ht ρ hρ => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
          exact hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
      | _ => rw [hst] at hsh; exact False.elim hsh
    | slice _ es =>
      cases hst : ovsStripPatternsCore τ with
      | slice elemTy' | array elemTy' _ =>
        rw [hst] at hsh; dsimp only at hsh ⊢
        rcases hsh with ⟨hl, hsh_l⟩
        simp only [hl, beq_self_eq_true, ↓reduceIte]
        exact hlist ss es (List.replicate es.length elemTy') ih hsh_l fun t ht ρ hρ => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
          exact hcov ρ (by rw [← tabs_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
      | _ => rw [hst] at hsh; exact False.elim hsh
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      cases hst : ovsStripPatternsCore τ <;> rw [hst] at hsh <;> exact False.elim hsh

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Exact `Rat` split for `ToAbs.symB`: `valSymBShrFracSum ownsSnap Γ_symB L' ℓ_p (.symB σ ty)`
    equals `absProjBorrowsShrFracSum` over `ty.projRegions.map (.projBorrows σ ty [·])` plus
    `complSymsShrFracSum` over `[σ]`, for ANY `(ownsSnap, L')`. -/
theorem toAbs_symB_fracSum_split
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L' : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (σ : SymId) (ty : SymTy) {e : SymBValEntry}
    (hget : Γ_symB.get? σ = some e)
    (hok : ToAbsSymBEntryOk krate Γ_symB σ)
    (hcov_ty : ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ρ ∈ ty.projRegions) :
    absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p
        (ty.projRegions.map fun r => .projBorrows σ ty [r]) +
      complSymsShrFracSum krate Γ_symB L' ℓ_p [σ] =
    valSymBShrFracSum ownsSnap Γ_symB L' ℓ_p (.symB σ ty) := by
  have hok_e := hok e hget
  let Rs : List (List RegionVar) := ty.projRegions.map (· :: [])
  let R_all : List (List RegionVar) := [RegionVar.erased] :: Rs
  have hdisj_Rs : Rs.Pairwise List.Disjoint := by
    dsimp only [Rs]
    rw [List.pairwise_map]
    refine ty.projRegions_nodup.imp ?_
    intro a b hne x hx1 hx2
    rw [List.mem_singleton] at hx1 hx2
    exact hne (hx1 ▸ hx2)
  have hp_all : R_all.Pairwise List.Disjoint := by
    rw [List.pairwise_cons]
    refine ⟨fun R hR x hx1 hx2 => ?_, hdisj_Rs⟩
    rw [List.mem_singleton] at hx1; subst hx1
    rw [List.mem_map] at hR; rcases hR with ⟨r, hr, rfl⟩
    rw [List.mem_singleton] at hx2; subst hx2
    exact SymTy.not_erased_mem_projRegions ty hr
  have hcov_all : ∀ ρ ∈ e.origTy.allRegions, R_all.flatten.contains ρ = true := fun ρ hρ => by
    rw [List.contains_iff_mem, List.mem_flatten]
    rcases hcov_ty ρ hρ with rfl | hm
    · exact ⟨[RegionVar.erased], .head _, .head _⟩
    · exact ⟨[ρ], .tail _ (List.mem_map_of_mem (f := (· :: [])) hm), .head _⟩
  have hEr_all : R_all.flatten.contains .erased = true := by simp [R_all]
  rw [valSymBShrFracSum.eq_def]; dsimp only; rw [hget]; dsimp only
  rw [tabs_valShrFracSum_eq_typed_pure krate hadt ownsSnap L' R_all.flatten hEr_all ℓ_p
      e.valSym e.origTy e.fracMap e.noLoans hok_e.1 hok_e.2.1 hok_e.2.2.1 hcov_all,
    tabs_inner_shrFracSum_eq_symBInnerFracSum_pure krate hadt ownsSnap L' R_all.flatten hEr_all ℓ_p
      e.inner e.valSym e.origTy hok_e.2.2.2 hcov_all]
  change _ = typedValShrFracSum krate L' R_all.flatten e.fracMap ℓ_p e.valSym e.origTy +
      symBInnerFracSum krate L' R_all.flatten ℓ_p e
  rw [typedValShrFracSum_split_pairwise krate L' e.fracMap ℓ_p e.valSym e.origTy R_all hp_all,
    symBInnerFracSum_split_pairwise krate L' ℓ_p e R_all hp_all]
  dsimp only [R_all, Rs]; simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  have hsum_add : ∀ (xs : List RegionVar) (f g : RegionVar → Rat),
      (xs.map fun r => f r + g r).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g; induction xs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  have hproj_eq : absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p
      (ty.projRegions.map fun r => .projBorrows σ ty [r]) =
      (ty.projRegions.map fun r =>
        typedValShrFracSum krate L' [r] e.fracMap ℓ_p e.valSym e.origTy +
          symBInnerFracSum krate L' [r] ℓ_p e).sum := by
    simp [absProjBorrowsShrFracSum, List.map_map, Function.comp_def, hget]
  have hcomp_eq : complSymsShrFracSum krate Γ_symB L' ℓ_p [σ] =
      typedValShrFracSum krate L' [.erased] e.fracMap ℓ_p e.valSym e.origTy +
        symBInnerFracSum krate L' [.erased] ℓ_p e := by
    simp [complSymsShrFracSum, hget]
  rw [hproj_eq, hcomp_eq, hsum_add]
  grind

private def ToAbsSymBSubOk (krate : Crate) (Γ_symB : SymBValEnv) (v : SymVal) : Prop :=
  ∀ σ ty_b, SymValContainsSymBTy σ ty_b v →
    ToAbsSymBEntryOk krate Γ_symB σ ∧
    ∀ e, Γ_symB.get? σ = some e → ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ρ ∈ ty_b.projRegions

private theorem tabs_interpAbsEntriesF_projBorrows_map (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId) (ty : SymTy)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) :
    ∀ rs : List RegionVar,
      ([∗list] r ∈ rs, typedValShrTokBag env.krate L S γt [r] e.fracMap e.valSym e.origTy) ∗
        ([∗list] r ∈ rs, symBInnerTokBag env.krate L S γt [r] e) ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt
          (rs.map fun r => .projBorrows σ ty [r]) (List.replicate rs.length .none)
  | [] => by
    simp only [List.map_nil, List.length_nil, List.replicate_zero]
    iintro _; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  | r :: rs => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hh1, Ht1⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hh2, Ht2⟩
    iapply (InterpAbsEntriesF_cons ..).mpr
    isplitl [Hh1 Hh2]
    · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
      isplitr; · ipureintro; rfl
      iframe Hh1 Hh2
    · iapply (tabs_interpAbsEntriesF_projBorrows_map env L Γ Γ_symB S γt σ ty hget rs)
      iframe Ht1 Ht2

private theorem tabs_toAbsF_dual_container_aux
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v : SymVal) (fs : List SymVal)
    (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
      (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
    (hOrig : SymBOrigTyOk env.krate Γ_symB v τ)
    (hSbOk : ToAbsSymBSubOk env.krate Γ_symB v)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      (∀ f ∈ fs, ToAbsSymBSubOk env.krate Γ_symB f) →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜fs_ab.length = As_flat.length ∧ (∀ f ∈ fs_ab, f ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
              (∀ f ∈ fs, ∀ ℓ, f.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ)) →
              absEntriesShrFracSum owns' L' As_flat fs_ab ℓ_p =
                valShrFracSumList owns' L' F ℓ_p 0 fs ∧
              absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p As_flat +
                absEntriesSymBShrFracSum owns' Γ_symB L' As_flat fs_ab ℓ_p +
                complSymsShrFracSum env.krate Γ_symB L' ℓ_p (fs.attach.flatMap fun ⟨g, _⟩ => symBsInToAbsVal g) =
                valSymBShrFracSumList owns' Γ_symB L' ℓ_p fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      ∃ fs_ab : List AbsEntryFrac,
        ⌜fs_ab.length = As_flat.length ∧ (∀ f ∈ fs_ab, f ≠ .parked) ∧
          ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
            (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ)) →
            absEntriesShrFracSum owns' L' As_flat fs_ab ℓ_p =
              valShrFracSum owns' L' F ℓ_p v ∧
            absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p As_flat +
              absEntriesSymBShrFracSum owns' Γ_symB L' As_flat fs_ab ℓ_p +
              complSymsShrFracSum env.krate Γ_symB L' ℓ_p (symBsInToAbsVal v) =
              valSymBShrFracSum owns' Γ_symB L' ℓ_p v⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
        symValErasedComplBag env.krate L S γt Γ_symB v := by
  have hSbList : ∀ f ∈ fs, ToAbsSymBSubOk env.krate Γ_symB f := fun f hf σ ty_b hsb => by
    rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hSbOk σ ty_b (.tuple hf hsb)
    · exact hSbOk σ ty_b (.variant hf hsb)
    · exact hSbOk σ ty_b (.array hf hsb)
    · exact hSbOk σ ty_b (.slice hf hsb)
  have hLoanList : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ)) →
      ∀ f ∈ fs, ∀ ℓ, f.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ) :=
    fun owns' L' hOwns f hf ℓ hfl => hOwns ℓ (by
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hfl⟩))
  rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨elemTy, rfl⟩ | ⟨elemTy, rfl⟩
  · have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
        SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
        SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | tuple τs =>
      have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs τs := by simpa [SymBOrigTyOk, hs] using hOrig
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist τs vs hOrig' hSbList) $$ Hlist with ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
        iexists fs_ab
        isplitr
        · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
          rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
          exact hsum owns' L' ℓ_p (hLoanList owns' L' ho)
        isplitl [Habs]; · iexact Habs
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
        | some fTys =>
          have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs fTys := by simpa [SymBOrigTyOk, hs, hst] using hOrig
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (hlist fTys vs hOrig' hSbList) $$ Hlist with ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
          iexists fs_ab
          isplitr
          · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
            rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
            exact hsum owns' L' ℓ_p (hLoanList owns' L' ho)
          isplitl [Habs]; · iexact Habs
          rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · have hnot : ∀ t ℓ' σ snap, SymVal.variant tid vid disc fs ≠ .bot t ∧
        SymVal.variant tid vid disc fs ≠ .loanMut ℓ' t ∧ SymVal.variant tid vid disc fs ≠ .ignored t ∧
        SymVal.variant tid vid disc fs ≠ .sym σ t ∧ SymVal.variant tid vid disc fs ≠ .symB σ t ∧
        SymVal.variant tid vid disc fs ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tid vid disc fs) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | adt tyId' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases h1 : tid = tyId'
        · by_cases h2 : disc = d'
          · subst h1 h2
            cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
            | some vTys =>
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs vTys := by simpa [SymBOrigTyOk, hs, hen] using hOrig
              refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc fs rs ts cs trs vs hen).1.trans ?_
              iintro ⟨_, Hlist⟩
              icases (hlist vTys vs hOrig' hSbList) $$ Hlist with ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
              iexists fs_ab
              isplitr
              · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
                rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
                exact hsum owns' L' ℓ_p (hLoanList owns' L' ho)
              isplitl [Habs]; · iexact Habs
              rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · have hnot : ∀ t ℓ' σ snap, SymVal.array elemTy fs ≠ .bot t ∧
        SymVal.array elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.array elemTy fs ≠ .ignored t ∧
        SymVal.array elemTy fs ≠ .sym σ t ∧ SymVal.array elemTy fs ≠ .symB σ t ∧
        SymVal.array elemTy fs ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy fs) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | array elemTy' len =>
      have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
        simpa [SymBOrigTyOk, hs] using hOrig
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist (List.replicate fs.length elemTy') vs hOrig' hSbList) $$ Hlist with ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
        iexists fs_ab
        isplitr
        · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
          rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
          exact hsum owns' L' ℓ_p (hLoanList owns' L' ho)
        isplitl [Habs]; · iexact Habs
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · have hnot : ∀ t ℓ' σ snap, SymVal.slice elemTy fs ≠ .bot t ∧
        SymVal.slice elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.slice elemTy fs ≠ .ignored t ∧
        SymVal.slice elemTy fs ≠ .sym σ t ∧ SymVal.slice elemTy fs ≠ .symB σ t ∧
        SymVal.slice elemTy fs ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy fs) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | slice elemTy' =>
      have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
        simpa [SymBOrigTyOk, hs] using hOrig
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' fs vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist (List.replicate fs.length elemTy') vs hOrig' hSbList) $$ Hlist with ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
        iexists fs_ab
        isplitr
        · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
          rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
          exact hsum owns' L' ℓ_p (hLoanList owns' L' ho)
        isplitl [Habs]; · iexact Habs
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array elemTy' len =>
      have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
        simpa [SymBOrigTyOk, hs] using hOrig
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist (List.replicate fs.length elemTy') vs hOrig' hSbList) $$ Hlist with ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
        iexists fs_ab
        isplitr
        · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
          rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
          exact hsum owns' L' ℓ_p (hLoanList owns' L' ho)
        isplitl [Habs]; · iexact Habs
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem tabs_sizeOf_containerFields {v : SymVal} {fs : List SymVal}
    (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
      (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs)) : sizeOf fs < sizeOf v := by
  rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp +arith

mutual
  private theorem tabs_OwnValLoanFrac_toAbsF_dual_aux
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (hadt : AdtFieldRegionsClosed env.krate)
      (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
      {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
      (τ : SymTy) (v_llbc : LLBCVal)
      (hOrig : SymBOrigTyOk env.krate Γ_symB v τ)
      (hSbOk : ToAbsSymBSubOk env.krate Γ_symB v) :
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜fs_ab.length = (As.flatMap RegionAbs.entries).length ∧ (∀ f ∈ fs_ab, f ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
              (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ)) →
              absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p =
                valShrFracSum owns' L' F ℓ_p v ∧
              absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
                absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p +
                complSymsShrFracSum env.krate Γ_symB L' ℓ_p (symBsInToAbsVal v) =
                valSymBShrFracSum owns' Γ_symB L' ℓ_p v⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_ab ∗
          symValErasedComplBag env.krate L S γt Γ_symB v := by
    cases hto with
    | empty hplain =>
      have hnsb := hasNoSymB_of_hasNoLoansOrBorrows _ hplain
      simp only [List.flatMap_nil]
      iintro H
      iexists []
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => by cases h), fun owns' L' ℓ_p _ => ?_⟩
        rw [symBsInToAbsVal_eq_nil_of_hasNoSymB _ hnsb,
          valShrFracSum_zero_of_noLB owns' L' ℓ_p F _ hplain,
          symValHasNoSymB_valSymBShrFracSum_zero owns' Γ_symB L' ℓ_p _ hnsb]
        simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, complSymsShrFracSum]
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · iapply (symValErasedComplBag_of_hasNoSymB env.krate L S γt Γ_symB _ hnsb).2; itrivial
    | borrowFake _ =>
      simp only [List.flatMap_nil]
      iintro _
      iexists []
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => by cases h), fun owns' L' ℓ_p _ => ?_⟩
        rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
        simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, complSymsShrFracSum]
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | sharedBorrow aid regions ℓ ty _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (ovs_OwnValLoanFrac_to_borrowShr_entryF env L Γ Γ_symB S γt F ℓ ty τ v_llbc).trans ?_
      iintro ⟨%q, %hq, H⟩
      iexists [.shr q]
      isplitr
      · ipureintro; refine ⟨rfl, by simp, fun owns' L' ℓ_p _ => ?_⟩
        rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
        simp [absEntriesShrFracSum_cons, absEntryFracVal, absProjBorrowsShrFracSum,
          absEntriesSymBShrFracSum_cons, absEntrySymBShrFracVal, complSymsShrFracSum, hq]
      isplitl [H]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [H]; · iexact H
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | sharedLoan aid regions ℓ snap _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases hp : S.get? (L ℓ) with
      | none =>
        have ho_false : S.ownsSnapFn (L ℓ) = false := by simp [ShrLoanPin.ownsSnapFn, hp]
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).1.trans ?_
        iintro ⟨%u_s, _, Hs⟩
        iexists [.sub F.atInner]
        isplitr
        · ipureintro; refine ⟨rfl, by simp, fun owns' L' ℓ_p ho => ?_⟩
          have ho' : owns' (L' ℓ) = false :=
            (ho ℓ (by simp [SymVal.containsLoan])).trans ho_false
          rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil,
            absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil,
            valShrFracSum.eq_def (v := .loanShr ℓ snap),
            valSymBShrFracSum.eq_def (v := .loanShr ℓ snap), symBsInToAbsVal.eq_def]
          simp [absEntryFracVal, absEntrySymBShrFracVal, absProjBorrowsShrFracSum, complSymsShrFracSum, ho']
        isplitl [Hs]
        · iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [Hs]; · { unfold InterpAbsEntryF; dsimp only; rw [hp]; iexists τ, u_s; iexact Hs }
          iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
      | some pin =>
        cases hos : pin.ownsSnap with
        | true =>
          have ho_true : S.ownsSnapFn (L ℓ) = true := by simp [ShrLoanPin.ownsSnapFn, hp, hos]
          iintro _
          iexists [.none]
          isplitr
          · ipureintro; refine ⟨rfl, by simp, fun owns' L' ℓ_p ho => ?_⟩
            have ho' : owns' (L' ℓ) = true :=
              (ho ℓ (by simp [SymVal.containsLoan])).trans ho_true
            rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil,
              absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil,
              valShrFracSum.eq_def (v := .loanShr ℓ snap),
              valSymBShrFracSum.eq_def (v := .loanShr ℓ snap), symBsInToAbsVal.eq_def]
            simp [absEntryFracVal, absEntrySymBShrFracVal, absProjBorrowsShrFracSum, complSymsShrFracSum, ho']
          isplitl []
          · iapply (InterpAbsEntriesF_cons ..).mpr
            isplitl []; · { unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only; simp only [hos, ↓reduceIte]; ipureintro; trivial }
            iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
        | false =>
          have ho_false : S.ownsSnapFn (L ℓ) = false := by simp [ShrLoanPin.ownsSnapFn, hp, hos]
          refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).1.trans ?_
          iintro ⟨_, Hs⟩
          iexists [.sub F.atInner]
          isplitr
          · ipureintro; refine ⟨rfl, by simp, fun owns' L' ℓ_p ho => ?_⟩
            have ho' : owns' (L' ℓ) = false :=
              (ho ℓ (by simp [SymVal.containsLoan])).trans ho_false
            rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil,
              absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil,
              valShrFracSum.eq_def (v := .loanShr ℓ snap),
              valSymBShrFracSum.eq_def (v := .loanShr ℓ snap), symBsInToAbsVal.eq_def]
            simp [absEntryFracVal, absEntrySymBShrFracVal, absProjBorrowsShrFracSum, complSymsShrFracSum, ho']
          isplitl [Hs]
          · iapply (InterpAbsEntriesF_cons ..).mpr
            isplitl [Hs]; · { unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only; simp only [hos, Bool.false_eq_true, ↓reduceIte]; iexists τ; iexact Hs }
            iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | mutLoan aid regions ℓ ty _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      iintro _
      iexists [.none]
      isplitr
      · ipureintro; refine ⟨rfl, by simp, fun owns' L' ℓ_p _ => ?_⟩
        rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
        simp [absEntriesShrFracSum_cons, absEntryFracVal, absProjBorrowsShrFracSum,
          absEntriesSymBShrFracSum_cons, absEntrySymBShrFracVal, complSymsShrFracSum]
      isplitl []
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl []
        · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; · itrivial
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | symB aid regions σ ty _ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty τ v_llbc).1.trans ?_
      iintro ⟨%e, %hget, Hval, Hinner⟩
      rw [SymBOrigTyOk] at hOrig
      have horig : e.origTy = τ := hOrig e hget
      obtain ⟨hok_σ, hcov_σ⟩ := hSbOk σ ty .symB
      have hdisj : [RegionVar.erased].Disjoint ty.projRegions := by
        intro r hr1 hr2
        simp only [List.mem_singleton] at hr1; subst hr1
        exact SymTy.not_erased_mem_projRegions ty hr2
      iexists (List.replicate ty.projRegions.length .none)
      isplitr
      · ipureintro; refine ⟨by simp, (fun f hf => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf; simp),
          fun owns' L' ℓ_p _ => ?_⟩
        have hnone_symB : ∀ xs : List RegionVar,
            absEntriesSymBShrFracSum owns' Γ_symB L' (xs.map fun r => AbsProjEntry.projBorrows σ ty [r])
              (List.replicate xs.length .none) ℓ_p = 0 := by
          intro xs; induction xs with
          | nil => rfl
          | cons r xs ih =>
            simp only [List.map_cons, List.length_cons, List.replicate_succ,
              absEntriesSymBShrFracSum_cons, ih, Rat.add_zero]; rfl
        rw [hnone_symB ty.projRegions,
          show List.replicate ty.projRegions.length AbsEntryFrac.none =
            List.replicate (ty.projRegions.map fun r => AbsProjEntry.projBorrows σ ty [r]).length .none by simp,
          absEntriesShrFracSum_replicate_none owns' L' _ ℓ_p,
          valShrFracSum.eq_def (v := .symB σ ty), symBsInToAbsVal.eq_def]
        dsimp only
        exact ⟨rfl, by simpa using toAbs_symB_fracSum_split env.krate hadt owns' Γ_symB L' ℓ_p σ ty hget hok_σ (hcov_σ e hget)⟩
      icases (typedValShrTokBag_split_append env.krate L S γt hdisj e.fracMap e.valSym e.origTy).1 $$
        [Hval] with ⟨Hcomp_v, Hproj_v⟩
      · rw [horig]; iapply ownValLoanFracCore_to_typedValShrTokBag; iexact Hval
      icases (symBInnerTokBag_split_append env.krate L S γt hdisj e).1 $$ [Hinner] with ⟨Hcomp_i, Hproj_i⟩
      · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hinner
      isplitl [Hproj_v Hproj_i]
      · iapply (tabs_interpAbsEntriesF_projBorrows_map env L Γ Γ_symB S γt σ ty hget ty.projRegions)
        isplitl [Hproj_v]
        · iapply (typedValShrTokBag_split_nodup env.krate L S γt e.fracMap e.valSym e.origTy
            ty.projRegions ty.projRegions_nodup).1; iexact Hproj_v
        · iapply (symBInnerTokBag_split_nodup env.krate L S γt e
            ty.projRegions ty.projRegions_nodup).1; iexact Hproj_i
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only
        iframe Hcomp_v Hcomp_i
    | @box v_in As_in hinner =>
      have hnot : ∀ t ℓ' σ snap, SymVal.box v_in ≠ .bot t ∧ SymVal.box v_in ≠ .loanMut ℓ' t ∧
          SymVal.box v_in ≠ .ignored t ∧ SymVal.box v_in ≠ .sym σ t ∧
          SymVal.box v_in ≠ .symB σ t ∧ SymVal.box v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB v_in innerTy := by
          simpa [SymBOrigTyOk, hs] using hOrig
        have hSbOk' : ToAbsSymBSubOk env.krate Γ_symB v_in := fun σ ty_b hsb => hSbOk σ ty_b (.box hsb)
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in innerTy p_heap inner_v).1.trans ?_
          iintro Hin
          icases (tabs_OwnValLoanFrac_toAbsF_dual_aux env L Γ Γ_symB S γt hadt F.atInner hinner innerTy inner_v hOrig' hSbOk') $$ Hin with
            ⟨%fs_ab, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
          iexists fs_ab
          isplitr
          · ipureintro; refine ⟨hl, hnp, fun owns' L' ℓ_p ho => ?_⟩
            rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def, symBsInToAbsVal.eq_def]
            exact hsum owns' L' ℓ_p fun ℓ hℓ => ho ℓ (by simpa [SymVal.containsLoan] using hℓ)
          isplitl [Habs]; · iexact Habs
          have hcb : symValErasedComplBag env.krate L S γt Γ_symB v_in.box =
              symValErasedComplBag env.krate L S γt Γ_symB v_in := by
            conv => lhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          rw [hcb]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @mutBorrow ℓ v_in As_in aid regions ty_in hinner _ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ v_in ≠ .bot t ∧
          SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧ SymVal.borrowMut ℓ v_in ≠ .ignored t ∧
          SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧ SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧
          SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          have hOrig' : SymBOrigTyOk env.krate Γ_symB v_in innerTy := by
            simpa [SymBOrigTyOk, hs] using hOrig
          have hSbOk' : ToAbsSymBSubOk env.krate Γ_symB v_in := fun σ ty_b hsb => hSbOk σ ty_b (.borrowMut hsb)
          iintro H
          icases (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc) $$ H with
            ⟨%v_in_v, Hin⟩
          icases (tabs_OwnValLoanFrac_toAbsF_dual_aux env L Γ Γ_symB S γt hadt F.atInner hinner innerTy v_in_v hOrig' hSbOk') $$ Hin with
            ⟨%fs_in, %⟨hl, hnp, hsum⟩, Habs, Hc⟩
          iexists (.none :: fs_in)
          isplitr
          · ipureintro; refine ⟨by simp [hl], (fun f hf => by rcases List.mem_cons.mp hf with rfl | htl; simp; exact hnp f htl),
              fun owns' L' ℓ_p ho => ?_⟩
            rw [absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons,
              valShrFracSum.eq_def (v := .borrowMut ℓ v_in),
              valSymBShrFracSum.eq_def (v := .borrowMut ℓ v_in),
              symBsInToAbsVal.eq_def]
            have hp_cons : absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p
                (AbsProjEntry.borrowMut ℓ (.ignored ty_in) :: As_in.flatMap RegionAbs.entries) =
              absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p (As_in.flatMap RegionAbs.entries) := by
              simp [absProjBorrowsShrFracSum]
            rw [hp_cons]
            simpa [absEntryFracVal, absEntrySymBShrFracVal] using
              hsum owns' L' ℓ_p fun ℓ₀ hℓ₀ => ho ℓ₀ (by simp [SymVal.containsLoan, hℓ₀])
          isplitl [Habs]
          · iapply (InterpAbsEntriesF_cons ..).mpr
            isplitl []
            · unfold InterpAbsEntryF; ipureintro; rfl
            · iexact Habs
          · have hcb : symValErasedComplBag env.krate L S γt Γ_symB (.borrowMut ℓ v_in) =
                symValErasedComplBag env.krate L S γt Γ_symB v_in := by
              conv => lhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
              simp
            rw [hcb]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @container _ fs _ hfs hinner =>
      exact tabs_toAbsF_dual_container_aux env L Γ Γ_symB S γt F _ fs τ v_llbc
        (List.flatMap RegionAbs.entries _) hfs hOrig hSbOk
        (fun τs vs hO hS => tabs_OwnValLoanFracList_toAbsListF_dual_aux env L Γ Γ_symB S γt hadt F 0 hinner τs vs hO hS)
  termination_by sizeOf v
  decreasing_by
    all_goals
      subst_vars
      try (apply tabs_sizeOf_containerFields; assumption)
      try (simp only [SymVal.box.sizeOf_spec, SymVal.borrowMut.sizeOf_spec]; omega)

  private theorem tabs_OwnValLoanFracList_toAbsListF_dual_aux
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (hadt : AdtFieldRegionsClosed env.krate)
      (F : BorShrFracMap) (k : Nat) {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fs : List SymVal} {As : List RegionAbs} (hto : ToAbsList krate opaqueAdts fs As)
      (τs : List SymTy) (vs : List LLBCVal)
      (hOrig : SymBOrigTyOkList env.krate Γ_symB fs τs)
      (hSbOk : ∀ f ∈ fs, ToAbsSymBSubOk env.krate Γ_symB f) :
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜fs_ab.length = (As.flatMap RegionAbs.entries).length ∧ (∀ f ∈ fs_ab, f ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
              (∀ f ∈ fs, ∀ ℓ, f.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ)) →
              absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p =
                valShrFracSumList owns' L' F ℓ_p k fs ∧
              absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
                absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p +
                complSymsShrFracSum env.krate Γ_symB L' ℓ_p (fs.attach.flatMap fun ⟨g, _⟩ => symBsInToAbsVal g) =
                valSymBShrFracSumList owns' Γ_symB L' ℓ_p fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs := by
    cases hto with
    | nil =>
      simp only [List.flatMap_nil, List.attach_nil]
      iintro _
      iexists []
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => by cases h), fun owns' L' ℓ_p _ => ?_⟩
        rw [valShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
        simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, complSymsShrFracSum]
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; itrivial
    | @cons f fs' As₁ As₂ hd tl _ =>
      cases τs with
      | nil =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') [] vs (by simp)).1.trans ?_
        iintro %hf; cases hf
      | cons t ts =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') (t :: ts) [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v vs' =>
          rw [SymBOrigTyOkList] at hOrig
          simp only [List.flatMap_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (tabs_OwnValLoanFrac_toAbsF_dual_aux env L Γ Γ_symB S γt hadt (F.atIdx k) hd t v
            hOrig.1 (hSbOk f (.head _))) $$ Hhd with ⟨%fs1, %⟨hl1, hnp1, hsum1⟩, Habs1, Hc1⟩
          icases (tabs_OwnValLoanFracList_toAbsListF_dual_aux env L Γ Γ_symB S γt hadt F (k + 1) tl ts vs'
            hOrig.2 (fun g hg => hSbOk g (.tail _ hg))) $$ Htl with ⟨%fs2, %⟨hl2, hnp2, hsum2⟩, Habs2, Hc2⟩
          iexists (fs1 ++ fs2)
          isplitr
          · ipureintro; refine ⟨by simp [hl1, hl2],
              (fun x hx => (List.mem_append.mp hx).elim (hnp1 x) (hnp2 x)),
              fun owns' L' ℓ_p ho => ?_⟩
            have hcs : ((f :: fs').attach.flatMap fun ⟨g, _⟩ => symBsInToAbsVal g) =
                symBsInToAbsVal f ++ (fs'.attach.flatMap fun ⟨g, _⟩ => symBsInToAbsVal g) := by
              simp [List.attach_cons, List.flatMap_cons, List.flatMap_map]
            rw [absEntriesShrFracSum_append owns' L' _ _ _ _ ℓ_p hl1.symm,
              absProjBorrowsShrFracSum_append env.krate Γ_symB L' ℓ_p _ _,
              absEntriesSymBShrFracSum_append owns' Γ_symB L' _ _ _ _ hl1.symm,
              hcs, complSymsShrFracSum_append env.krate Γ_symB L' ℓ_p _ _,
              valShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
            have e1 := hsum1 owns' L' ℓ_p (ho f (.head _))
            have e2 := hsum2 owns' L' ℓ_p (fun g hg => ho g (.tail _ hg))
            grind
          isplitl [Habs1 Habs2]
          · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt _ _ fs1 fs2 hl1.symm).mpr; iframe Habs1 Habs2
          · have hcb : symValErasedComplBagList env.krate L S γt Γ_symB (f :: fs') =
                iprop(symValErasedComplBag env.krate L S γt Γ_symB f ∗
                  symValErasedComplBagList env.krate L S γt Γ_symB fs') := by
              conv => lhs; rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]
            rw [hcb]; iframe Hc1 Hc2
  termination_by sizeOf fs
  decreasing_by all_goals (subst_vars; simp only [List.cons.sizeOf_spec]; omega)
end

/-- Dual-`(owns', L')` fraction-conserving `ToAbs` decomposition (`borToAbs` & `anonToAbs`, `[P1-1]`):
    splits `OwnValLoanFrac` at `v` into `InterpAbsEntriesF` + `ComplSymsTokBag ... (symBsInToAbsVal v)`,
    simultaneously conserving BOTH `(S.ownsSnapFn, L)` (`stateShrFracSumPhys`) and
    `(fun ℓ => S.ownsSnapFn (L ℓ), id)` (`stateShrFracSumSym`), while guaranteeing `∀ f ∈ fs_ab, f ≠ .parked`. -/
theorem OwnValLoanFrac_toAbsF_dual
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (hadt : AdtFieldRegionsClosed env.krate)
    (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
    {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
    (τ : SymTy) (v_llbc : LLBCVal)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v τ)
    (hSbOk : ∀ σ ty_b, SymValContainsSymBTy σ ty_b v →
      ToAbsSymBEntryOk env.krate Γ_symB σ ∧
      ∀ e, Γ_symB.get? σ = some e → ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ρ ∈ ty_b.projRegions) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      ∃ fs_ab : List AbsEntryFrac,
        ⌜fs_ab.length = (As.flatMap RegionAbs.entries).length ∧ (∀ f ∈ fs_ab, f ≠ .parked) ∧
          ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
            (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S.ownsSnapFn (L ℓ)) →
            absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p =
              valShrFracSum owns' L' F ℓ_p v ∧
            absProjBorrowsShrFracSum env.krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
              absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p +
              complSymsShrFracSum env.krate Γ_symB L' ℓ_p (symBsInToAbsVal v) =
              valSymBShrFracSum owns' Γ_symB L' ℓ_p v⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_ab ∗
        ComplSymsTokBag env.krate L Γ_symB S γt (symBsInToAbsVal v) := by
  iintro H
  icases (tabs_OwnValLoanFrac_toAbsF_dual_aux env L Γ Γ_symB S γt hadt F hto τ v_llbc hOrig hSbOk) $$ H with
    ⟨%fs_ab, %hp, Habs, Hc⟩
  iexists fs_ab
  isplitr; · ipureintro; exact hp
  isplitl [Habs]; · iexact Habs
  iapply (symValErasedComplBag_to_complSymsTokBag env.krate L S γt Γ_symB v); iexact Hc

/-- Slice flat `fs_ab` across `As : List RegionAbs`, overriding `F_base` on each `A.id` for `A ∈ As`. -/
def assignToAbsFracs : List RegionAbs → List AbsEntryFrac → (AbsId → List AbsEntryFrac) → (AbsId → List AbsEntryFrac)
  | [], _, F_base => F_base
  | A :: As, fs, F_base =>
    assignToAbsFracs As (fs.drop A.entries.length)
      (fun id => if id == A.id then fs.take A.entries.length else F_base id)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem assignToAbsFracs_ne :
    ∀ (As : List RegionAbs) (fs : List AbsEntryFrac) (F_base : AbsId → List AbsEntryFrac) (id : AbsId),
      (∀ A ∈ As, A.id ≠ id) → assignToAbsFracs As fs F_base id = F_base id
  | [], _, _, _, _ => rfl
  | A :: As, fs, F_base, id, hne => by
    simp only [assignToAbsFracs]
    rw [assignToAbsFracs_ne As _ _ id (fun B hB => hne B (.tail _ hB))]
    simp [beq_false_of_ne (Ne.symm (hne A (.head _)))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem assignToAbsFracs_props (krate : Crate) (Γ_symB : SymBValEnv) :
    ∀ (As : List RegionAbs) (fs : List AbsEntryFrac) (F_base : AbsId → List AbsEntryFrac),
      (As.map RegionAbs.id).Nodup →
      fs.length = (As.flatMap RegionAbs.entries).length →
      (∀ f ∈ fs, f ≠ .parked) →
      let F' := assignToAbsFracs As fs F_base
      (∀ A ∈ As, (F' A.id).length = A.entries.length ∧ ∀ f ∈ F' A.id, f ≠ .parked) ∧
      (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
        (As.map fun A =>
          absEntriesShrFracSum owns' L' A.entries (F' A.id) ℓ_p +
            absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p A.entries +
            absEntriesSymBShrFracSum owns' Γ_symB L' A.entries (F' A.id) ℓ_p).sum =
        absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
          absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs ℓ_p) ∧
      (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
        (As.map fun A => absEntriesResFracSum owns' L' A.entries (F' A.id) ℓ_p).sum =
          absEntriesResFracSum owns' L' (As.flatMap RegionAbs.entries) fs ℓ_p) ∧
      (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
        (As.map fun A =>
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p A.entries +
            absEntriesSymBShrFracSum owns' Γ_symB L' A.entries (F' A.id) ℓ_p).sum =
        absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
          absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs ℓ_p)
  | [], fs, _, _, hlen, _ => by
    simp only [List.flatMap_nil, List.length_nil] at hlen
    cases fs with
    | nil =>
      exact ⟨(fun _ h => by cases h),
        (fun _ _ _ => by simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum]),
        (fun _ _ _ => by simp [absEntriesResFracSum]),
        (fun _ _ _ => by simp [absProjBorrowsShrFracSum, absEntriesSymBShrFracSum])⟩
    | cons _ _ => simp at hlen
  | A :: As, fs, F_base, hnd, hlen, hnp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.length_append] at hlen
    let F₁ : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs.take A.entries.length else F_base id
    have htake_len : (fs.take A.entries.length).length = A.entries.length := by rw [List.length_take]; omega
    have hdrop_len : (fs.drop A.entries.length).length = (As.flatMap RegionAbs.entries).length := by rw [List.length_drop]; omega
    have hsplit_fs : fs.take A.entries.length ++ fs.drop A.entries.length = fs := List.take_append_drop _ _
    have hFA : assignToAbsFracs As (fs.drop A.entries.length) F₁ A.id = fs.take A.entries.length := by
      rw [assignToAbsFracs_ne As _ F₁ A.id (fun B hB heq => hnd.1 (heq ▸ List.mem_map_of_mem hB))]
      simp [F₁]
    obtain ⟨hmem_tl, hsum_tl, hres_tl, hsb_tl⟩ := assignToAbsFracs_props krate Γ_symB As (fs.drop A.entries.length) F₁
      hnd.2 hdrop_len (fun f hf => hnp f (hsplit_fs ▸ List.mem_append_right _ hf))
    refine ⟨fun B hB => ?_, fun owns' L' ℓ_p => ?_, fun owns' L' ℓ_p => ?_, fun owns' L' ℓ_p => ?_⟩
    · rcases List.mem_cons.mp hB with rfl | htl
      · dsimp only [assignToAbsFracs]
        rw [hFA]
        exact ⟨htake_len, fun f hf => hnp f (hsplit_fs ▸ List.mem_append_left _ hf)⟩
      · exact hmem_tl B htl
    · simp only [assignToAbsFracs, List.map_cons, List.sum_cons, List.flatMap_cons]
      change absEntriesShrFracSum owns' L' A.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ A.id) ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p A.entries +
          absEntriesSymBShrFracSum owns' Γ_symB L' A.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ A.id) ℓ_p +
          (As.map fun B => absEntriesShrFracSum owns' L' B.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ B.id) ℓ_p +
            absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p B.entries +
            absEntriesSymBShrFracSum owns' Γ_symB L' B.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ B.id) ℓ_p).sum = _
      rw [hFA, hsum_tl owns' L' ℓ_p]
      conv => rhs; rw [← hsplit_fs]
      rw [absEntriesShrFracSum_append owns' L' A.entries _ _ _ ℓ_p htake_len.symm,
        absProjBorrowsShrFracSum_append krate Γ_symB L' ℓ_p A.entries _,
        absEntriesSymBShrFracSum_append owns' Γ_symB L' A.entries _ _ _ htake_len.symm]
      grind
    · simp only [assignToAbsFracs, List.map_cons, List.sum_cons, List.flatMap_cons]
      change absEntriesResFracSum owns' L' A.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ A.id) ℓ_p +
          (As.map fun B => absEntriesResFracSum owns' L' B.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ B.id) ℓ_p).sum = _
      rw [hFA, hres_tl owns' L' ℓ_p]
      conv => rhs; rw [← hsplit_fs]
      rw [absEntriesResFracSum_append_len owns' L' A.entries _ _ _ ℓ_p htake_len.symm]
    · simp only [assignToAbsFracs, List.map_cons, List.sum_cons, List.flatMap_cons]
      change absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p A.entries +
          absEntriesSymBShrFracSum owns' Γ_symB L' A.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ A.id) ℓ_p +
          (As.map fun B => absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p B.entries +
            absEntriesSymBShrFracSum owns' Γ_symB L' B.entries (assignToAbsFracs As (fs.drop A.entries.length) F₁ B.id) ℓ_p).sum = _
      rw [hFA, hsb_tl owns' L' ℓ_p]
      conv => rhs; rw [← hsplit_fs]
      rw [absProjBorrowsShrFracSum_append krate Γ_symB L' ℓ_p A.entries _,
        absEntriesSymBShrFracSum_append owns' Γ_symB L' A.entries _ _ _ htake_len.symm]
      grind

/-- Partition `InterpAbsEntriesF` over `As.flatMap RegionAbs.entries` into per-`A ∈ As` `InterpAbsEntriesF`
    at `assignToAbsFracs As fs F_base`. -/
theorem InterpAbsEntriesF_to_assignToAbsFracs
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (As : List RegionAbs) (fs : List AbsEntryFrac) (F_base : AbsId → List AbsEntryFrac),
      (As.map RegionAbs.id).Nodup →
      fs.length = (As.flatMap RegionAbs.entries).length →
      InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs ⊢@{IProp GF}
        [∗list] A ∈ As, InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (assignToAbsFracs As fs F_base A.id)
  | [], _, _, _, _ => by
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | A :: As, fs, F_base, hnd, hlen => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.length_append] at hlen
    let F₁ : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs.take A.entries.length else F_base id
    have htake_len : A.entries.length = (fs.take A.entries.length).length := by rw [List.length_take]; omega
    have hdrop_len : (fs.drop A.entries.length).length = (As.flatMap RegionAbs.entries).length := by rw [List.length_drop]; omega
    have hsplit_fs : fs.take A.entries.length ++ fs.drop A.entries.length = fs := List.take_append_drop _ _
    have hFA : assignToAbsFracs As (fs.drop A.entries.length) F₁ A.id = fs.take A.entries.length := by
      rw [assignToAbsFracs_ne As _ F₁ A.id (fun B hB heq => hnd.1 (heq ▸ List.mem_map_of_mem hB))]
      simp [F₁]
    iintro Hflat
    irevert Hflat; simp only [List.flatMap_cons]; conv in fs => rw [← hsplit_fs]
    iintro Hflat
    icases (InterpAbsEntriesF_append env L Γ Γ_symB S γt A.entries (As.flatMap RegionAbs.entries)
      (fs.take A.entries.length) (fs.drop A.entries.length) htake_len).1 $$ Hflat with ⟨HA, Htl⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    dsimp only [assignToAbsFracs]
    isplitl [HA]; · { rw [hFA]; iexact HA }
    iapply (InterpAbsEntriesF_to_assignToAbsFracs env L Γ Γ_symB S γt As (fs.drop A.entries.length) F₁ hnd.2 hdrop_len)
    iexact Htl

/-- Push fresh `As` into `InterpAbsShrDagEager` under `CallShrWandsBag.symBFreeCoherent` and `∀ aid, shrReqs aid = []`. -/
theorem InterpAbsShrDagEager_pushToAbs
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB_free : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hsymBFree : CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag)
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (hshrNil : ∀ aid, shrReqs aid = [])
    (F_abs_free : AbsId → List AbsEntryFrac) (Ω Ω_mid : SymState)
    (As : List RegionAbs) (fs_ab : List AbsEntryFrac)
    (habs_mid : Ω_mid.abs = Ω.abs)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hnd_As : (As.map RegionAbs.id).Nodup)
    (hlen_fs : fs_ab.length = (As.flatMap RegionAbs.entries).length) :
    let F_abs_free' := assignToAbsFracs As fs_ab F_abs_free
    InterpAbsShrDagEager env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω -∗
    InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_ab -∗
    InterpAbsShrDagEager env L Γ Γ_symB_free S γt shrReqs F_abs_free' (Ω_mid.pushAbsList As) := by
  intro F_abs_free'
  have hΓ_eq : ∀ s, Γ_symB.get? s = Γ_symB_free.get? s := fun s =>
    ((hsymBFree.2.2 s).1 (fun _ hs => by rw [hsymBFree.1] at hs; cases hs)).symm
  iintro Hshr Hflat
  unfold InterpAbsShrDagEager
  icases Hshr with ⟨%⟨hnd_old, _, _⟩, Hold⟩
  have hnd_new : (((Ω_mid.pushAbsList As).abs.flatMap fun A => shrReqs A.id).map Prod.fst).Nodup := by
    have hnil : ((Ω_mid.pushAbsList As).abs.flatMap fun A => shrReqs A.id) = [] :=
      List.flatMap_eq_nil_iff.mpr fun A _ => hshrNil A.id
    rw [hnil]; exact .nil
  isplitr
  · ipureintro; refine ⟨hnd_new,
      (fun A _ p hp => by rw [hshrNil A.id] at hp; cases hp),
      (fun bid _ => hshrNil bid)⟩
  simp only [SymState.pushAbsList, habs_mid]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hold]
  · iapply (tabs_bigSepL_mono_mem fun B hB => by
      have hF_B : F_abs_free' B.id = F_abs_free B.id :=
        assignToAbsFracs_ne As fs_ab F_abs_free B.id fun A hA heq => hfresh A hA ⟨B, hB, heq.symm⟩
      rw [hF_B])
    iexact Hold
  · ihave Hpart := InterpAbsEntriesF_to_assignToAbsFracs env L Γ Γ_symB S γt As fs_ab F_abs_free hnd_As hlen_fs $$ Hflat
    iapply (tabs_bigSepL_mono_mem
      (Φ := fun A => InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs_free' A.id))
      (Ψ := fun A => OwnAbsShrEntryEager env L Γ Γ_symB_free S γt (shrReqs A.id) A (F_abs_free' A.id))
      fun A _ => by
        rw [hshrNil A.id]
        exact (InterpAbsEntriesF_congr_ctx env γt (F_abs_free' A.id)
          (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
          (fun _ _ s _ => hΓ_eq s)
          (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ _ _ => rfl)).1.trans
          (OwnAbsShrEntryEager_of_nil_shrReqs env L Γ Γ_symB_free S γt A (F_abs_free' A.id)))
    iexact Hpart

end ToAbsDualFracAndShrDag


/-! ## Section 3: Whole-State Conservation & `RootShrShadowed` Preservation (`anonToAbs` & `borToAbs`) -/

section ToAbsWholeStateConservation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def tabsLocAnonShrSum (owns : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (ℓ_p : LLBC.Loan) (Ω : SymState) : Rat :=
  (Ω.locals.toList.map fun (x, s) => match s with
    | .dead _ => 0
    | .live w => valShrFracSum owns L (F_loc x) ℓ_p w + valSymBShrFracSum owns Γ_symB L ℓ_p w).sum +
  (Ω.anons.toList.map fun (u, w) =>
    valShrFracSum owns L (F_anon u) ℓ_p w + valSymBShrFracSum owns Γ_symB L ℓ_p w).sum

private def tabsLocAnonResSum (owns : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (ℓ_p : LLBC.Loan) (Ω : SymState) : Rat :=
  (Ω.locals.toList.map fun (x, s) => match s with
    | .dead _ => 0
    | .live w => valResFracSum owns L (F_loc x) ℓ_p w).sum +
  (Ω.anons.toList.map fun (u, w) => valResFracSum owns L (F_anon u) ℓ_p w).sum

private theorem tabs_rat_add_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by grind

private theorem tabs_absProjBorrowsShrFracSum_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (es : List AbsProjEntry) :
    0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es := by
  unfold absProjBorrowsShrFracSum
  refine os_rat_sum_nonneg es _ fun en _ => ?_
  cases en <;> try exact Rat.le_refl
  dsimp only; split
  · exact Rat.add_nonneg (typedValShrFracSum_nonneg _ L _ _ _ _ _) (symBInnerFracSum_nonneg _ L _ _ _)
  · exact Rat.le_refl

private theorem tabs_complSymsShrFracSum_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (cs : List SymId) :
    0 ≤ complSymsShrFracSum krate Γ_symB L ℓ_p cs := by
  unfold complSymsShrFracSum
  refine os_rat_sum_nonneg cs _ fun _ _ => ?_
  split
  · exact Rat.add_nonneg (typedValShrFracSum_nonneg _ L _ _ _ _ _) (symBInnerFracSum_nonneg _ L _ _ _)
  · exact Rat.le_refl

private theorem tabs_rat_mem_eq_zero_of_sum_zero {α : Type _} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, 0 ≤ f x) → (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, _, h => by cases h
  | a :: xs, hnn, hsum, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hsum
    obtain ⟨ha_eq, htl_eq⟩ := tabs_rat_add_eq_zero (hnn a (.head _))
      (os_rat_sum_nonneg xs f fun y hy => hnn y (.tail _ hy)) hsum
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ha_eq
    · exact tabs_rat_mem_eq_zero_of_sum_zero f xs (fun y hy => hnn y (.tail _ hy)) htl_eq x htl

/-- Common `(Ω → Ω_mid)` delta interface shared by `anonToAbs` (`Ω_mid = Ω.eraseAnon u`) and
    `borToAbs` (`h.write? Ω (.bot ty) = some Ω_mid`). -/
structure ToAbsMidStep (Γ_symB : SymBValEnv)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_hole : BorShrFracMap) (Ω Ω_mid : SymState) (v : SymVal) : Prop where
  abs_eq : Ω_mid.abs = Ω.abs
  shr_delta : ∀ owns' L' ℓ_p,
    tabsLocAnonShrSum owns' Γ_symB L' F_loc F_anon ℓ_p Ω_mid +
      (valShrFracSum owns' L' F_hole ℓ_p v + valSymBShrFracSum owns' Γ_symB L' ℓ_p v) =
    tabsLocAnonShrSum owns' Γ_symB L' F_loc F_anon ℓ_p Ω
  res_eq : ∀ o L₀ ℓ_p,
    tabsLocAnonResSum o L₀ F_loc F_anon ℓ_p Ω_mid = tabsLocAnonResSum o L₀ F_loc F_anon ℓ_p Ω
  bshr_split : ∀ ℓ, SymStateContainsBorrowShr Ω ℓ →
    symValContainsBorrowShrLeaf ℓ v ∨ SymStateContainsBorrowShr Ω_mid ℓ
  symB_zero_fwd : ∀ owns' L' ℓ_p,
    (∀ x w, Ω.getLocal? x = some (.live w) → valSymBShrFracSum owns' Γ_symB L' ℓ_p w = 0) →
    (∀ u' w, Ω.getAnon? u' = some w → valSymBShrFracSum owns' Γ_symB L' ℓ_p w = 0) →
    (∀ x w, Ω_mid.getLocal? x = some (.live w) → valSymBShrFracSum owns' Γ_symB L' ℓ_p w = 0) ∧
    (∀ u' w, Ω_mid.getAnon? u' = some w → valSymBShrFracSum owns' Γ_symB L' ℓ_p w = 0) ∧
    valSymBShrFracSum owns' Γ_symB L' ℓ_p v = 0

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ToAbsMidStep.of_anonToAbs {krate : Crate} {opaqueAdts : List TypeDeclId}
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {As : List RegionAbs}
    (hu : Ω.getAnon? u = some v) (hto : ToAbs krate opaqueAdts v As) :
    ToAbsMidStep Γ_symB F_loc F_anon (F_anon u) Ω (Ω.eraseAnon u) v where
  abs_eq := rfl
  shr_delta owns' L' ℓ_p := by
    unfold tabsLocAnonShrSum
    let fa : LLBC.Unnamed × SymVal → Rat := fun (u', w) =>
      valShrFracSum owns' L' (F_anon u') ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w
    have hp := os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu).map fa)
    dsimp only [SymState.eraseAnon, List.map_cons, List.sum_cons, fa] at hp ⊢
    grind
  res_eq o L₀ ℓ_p := by
    unfold tabsLocAnonResSum
    let fa : LLBC.Unnamed × SymVal → Rat := fun (u', w) => valResFracSum o L₀ (F_anon u') ℓ_p w
    have hp := os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu).map fa)
    have hv0 : valResFracSum o L₀ (F_anon u) ℓ_p v = 0 :=
      valResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_p (F_anon u) v (toAbs_noBorrowRes hto)
    dsimp only [SymState.eraseAnon, List.map_cons, List.sum_cons, fa] at hp ⊢
    grind
  bshr_split ℓ hb := by
    rcases hb with ⟨x, w, hx, hbw⟩ | ⟨u', w, hu', hbw⟩ | ⟨B, hB, e₀, he₀, hBb⟩
    · exact Or.inr (Or.inl ⟨x, w, hx, hbw⟩)
    · by_cases huu : u' = u
      · subst huu; simp only [hu, Option.some.injEq] at hu'; subst hu'; exact Or.inl hbw
      · exact Or.inr (Or.inr (Or.inl ⟨u', w, by simpa [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase, Ne.symm huu] using hu', hbw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨B, hB, e₀, he₀, hBb⟩))
  symB_zero_fwd owns' L' ℓ_p hloc han :=
    ⟨hloc,
     (fun u' w hu' => by
       dsimp only [SymState.getAnon?, SymState.eraseAnon] at hu'
       rw [Std.ExtTreeMap.getElem?_erase] at hu'
       by_cases huu : u' = u
       · subst huu; simp at hu'
       · exact han u' w (by simpa [SymState.getAnon?, Ne.symm huu] using hu')),
     han u v hu⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ToAbsMidStep.of_borToAbs {krate : Crate} {opaqueAdts : List TypeDeclId}
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal} {ty : SymTy} {As : List RegionAbs}
    (hread : h.read? Ω = some v) (hwrite : h.write? Ω (.bot ty) = some Ω_mid)
    (hnotInShr : h.insideLoanShr = false) (hto : ToAbs krate opaqueAdts v As) :
    let F_hole := match h with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    ToAbsMidStep Γ_symB F_loc F_anon F_hole Ω Ω_mid v := by
  intro F_hole
  have hns_ctx : h.ctx.insideLoanShr = false := by simpa [SymHole.insideLoanShr] using hnotInShr
  have hplug_shr : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
      (C_i : SymValCtx) (F₀ : BorShrFracMap),
      C_i.insideLoanShr = false → F_hole = F₀.atCtx C_i →
      valShrFracSum owns' L' F₀ ℓ_p (C_i.plug (.bot ty)) +
        valSymBShrFracSum owns' Γ_symB L' ℓ_p (C_i.plug (.bot ty)) +
        (valShrFracSum owns' L' F_hole ℓ_p v + valSymBShrFracSum owns' Γ_symB L' ℓ_p v) =
      valShrFracSum owns' L' F₀ ℓ_p (C_i.plug v) +
        valSymBShrFracSum owns' Γ_symB L' ℓ_p (C_i.plug v) := fun owns' L' ℓ_p C_i F₀ hns_i hFh => by
    have h1 := plug_valShrFracSum_add_comm (ownsSnap := owns') (L := L') (ℓ_phys := ℓ_p)
      (w₁ := .bot ty) (w₂ := v) C_i F₀ hns_i
    have h2 := plug_valSymBShrFracSum_add_comm (ownsSnap := owns') (Γ_symB := Γ_symB) (L := L') (ℓ_phys := ℓ_p)
      (w₁ := .bot ty) (w₂ := v) C_i hns_i
    have hz1 : valShrFracSum owns' L' (F₀.atCtx C_i) ℓ_p (.bot ty) = 0 := by rw [valShrFracSum.eq_def]
    have hz2 : valSymBShrFracSum owns' Γ_symB L' ℓ_p (.bot ty) = 0 := by rw [valSymBShrFracSum.eq_def]
    rw [hz1, ← hFh] at h1; rw [hz2] at h2; grind
  have hplug_res : ∀ o L₀ ℓ_p (C_i : SymValCtx) (F₀ : BorShrFracMap),
      valResFracSum o L₀ F₀ ℓ_p (C_i.plug (.bot ty)) = valResFracSum o L₀ F₀ ℓ_p (C_i.plug v) :=
    fun o L₀ ℓ_p C_i F₀ => plug_valResFracSum_eq C_i F₀ fun F' => by
      rw [valResFracSum.eq_def (v := .bot ty),
        valResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_p F' v (toAbs_noBorrowRes hto)]
  have hplug_sb0 : ∀ owns' L' ℓ_p (C_i : SymValCtx), C_i.insideLoanShr = false →
      valSymBShrFracSum owns' Γ_symB L' ℓ_p (C_i.plug v) = 0 →
      valSymBShrFracSum owns' Γ_symB L' ℓ_p (C_i.plug (.bot ty)) = 0 ∧
        valSymBShrFracSum owns' Γ_symB L' ℓ_p v = 0 := fun owns' L' ℓ_p C_i hns_i hz => by
    have h2 := plug_valSymBShrFracSum_add_comm (ownsSnap := owns') (Γ_symB := Γ_symB) (L := L') (ℓ_phys := ℓ_p)
      (w₁ := .bot ty) (w₂ := v) C_i hns_i
    have hz2 : valSymBShrFracSum owns' Γ_symB L' ℓ_p (.bot ty) = 0 := by rw [valSymBShrFracSum.eq_def]
    have hn1 := valSymBShrFracSum_nonneg owns' Γ_symB L' ℓ_p (C_i.plug (.bot ty))
    have hn2 := valSymBShrFracSum_nonneg owns' Γ_symB L' ℓ_p v
    rw [hz, hz2] at h2; exact ⟨by grind, by grind⟩
  refine ⟨SymHole.write?_abs_eq hwrite, fun owns' L' ℓ_p => ?_, fun o L₀ ℓ_p => ?_, fun ℓ hb => ?_,
    fun owns' L' ℓ_p hloc han => ?_⟩
  · unfold tabsLocAnonShrSum
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, hhx, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, hhu, hu₀, hr_eq, hΩm⟩ <;> subst hΩm
    · have hFh : F_hole = (F_loc x₀).atCtx h.ctx := by
        cases h with
        | localHole x C => obtain ⟨rfl, _⟩ := SymHole.localHole.inj hhx; rfl
        | anonHole _ _ => cases hhx
      let fl : LocalId × LocalSlot → Rat := fun (y, s) => match s with
        | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w
      have hs1 := os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x₀) (.live (h.ctx.plug (.bot ty)))).map fl)
      have hs0 := os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.locals hx₀).map fl)
      dsimp only [SymState.setLocal, List.map_cons, List.sum_cons, fl] at hs1 hs0 ⊢
      have hd := hplug_shr owns' L' ℓ_p h.ctx (F_loc x₀) hns_ctx hFh
      rw [hr_eq] at hs0; grind
    · have hFh : F_hole = (F_anon u₀).atCtx h.ctx := by
        cases h with
        | localHole _ _ => cases hhu
        | anonHole u C => obtain ⟨rfl, _⟩ := SymHole.anonHole.inj hhu; rfl
      let fa : LLBC.Unnamed × SymVal → Rat := fun (u', w) =>
        valShrFracSum owns' L' (F_anon u') ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w
      have hs1 : ((Ω.setAnon u₀ (h.ctx.plug (.bot ty))).anons.toList.map fa).sum =
          fa (u₀, h.ctx.plug (.bot ty)) + ((Ω.eraseAnon u₀).anons.toList.map fa).sum := by
        rw [← eraseAnon_setAnon_eq Ω u₀ (h.ctx.plug (.bot ty))]
        dsimp only [SymState.setAnon]
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.eraseAnon u₀).anons (h.ctx.plug (.bot ty)) (SymState.getAnon?_eraseAnon_self Ω u₀)).map fa)]; rfl
      have hs0 := os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu₀).map fa)
      have hloc_an : (Ω.setAnon u₀ (h.ctx.plug (.bot ty))).locals = Ω.locals := rfl
      rw [hloc_an]
      dsimp only [SymState.eraseAnon, List.map_cons, List.sum_cons, fa] at hs1 hs0 ⊢
      have hd := hplug_shr owns' L' ℓ_p h.ctx (F_anon u₀) hns_ctx hFh
      rw [hr_eq] at hs0; grind
  · unfold tabsLocAnonResSum
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩ <;> subst hΩm
    · let fl : LocalId × LocalSlot → Rat := fun (y, s) => match s with | .dead _ => 0 | .live w => valResFracSum o L₀ (F_loc y) ℓ_p w
      have hs1 := os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x₀) (.live (h.ctx.plug (.bot ty)))).map fl)
      have hs0 := os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.locals hx₀).map fl)
      dsimp only [SymState.setLocal, List.map_cons, List.sum_cons, fl] at hs1 hs0 ⊢
      have hd := hplug_res o L₀ ℓ_p h.ctx (F_loc x₀)
      rw [hr_eq] at hs0; grind
    · let fa : LLBC.Unnamed × SymVal → Rat := fun (u', w) => valResFracSum o L₀ (F_anon u') ℓ_p w
      have hs1 : ((Ω.setAnon u₀ (h.ctx.plug (.bot ty))).anons.toList.map fa).sum =
          fa (u₀, h.ctx.plug (.bot ty)) + ((Ω.eraseAnon u₀).anons.toList.map fa).sum := by
        rw [← eraseAnon_setAnon_eq Ω u₀ (h.ctx.plug (.bot ty))]
        dsimp only [SymState.setAnon]
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.eraseAnon u₀).anons (h.ctx.plug (.bot ty)) (SymState.getAnon?_eraseAnon_self Ω u₀)).map fa)]; rfl
      have hs0 := os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu₀).map fa)
      have hloc_eq : (Ω.setAnon u₀ (h.ctx.plug (.bot ty))).locals = Ω.locals := rfl
      rw [hloc_eq]
      dsimp only [SymState.eraseAnon, List.map_cons, List.sum_cons, fa] at hs1 hs0 ⊢
      have hd := hplug_res o L₀ ℓ_p h.ctx (F_anon u₀)
      rw [hr_eq] at hs0; grind
  · rcases hb with ⟨y, w, hy, hbw⟩ | ⟨u', w, hu', hbw⟩ | ⟨B, hB, e₀, he₀, hBb⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨_, _, _, _, _, hΩm⟩ <;> subst hΩm
      · by_cases hyx : y = x₀
        · subst hyx; simp only [hx₀, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact (plug_symValContainsBorrowShrLeaf_split (.bot ty) h.ctx (hr_eq ▸ hbw)).imp_right
            fun h' => Or.inl ⟨y, _, SymState.getLocal?_setLocal_self Ω y _, h'⟩
        · exact Or.inr (Or.inl ⟨y, w, by rwa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)], hbw⟩)
      · exact Or.inr (Or.inl ⟨y, w, hy, hbw⟩)
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩ <;> subst hΩm
      · exact Or.inr (Or.inr (Or.inl ⟨u', w, hu', hbw⟩))
      · by_cases huu : u' = u₀
        · subst huu; simp only [hu₀, Option.some.injEq] at hu'; subst hu'
          exact (plug_symValContainsBorrowShrLeaf_split (.bot ty) h.ctx (hr_eq ▸ hbw)).imp_right
            fun h' => Or.inr (Or.inl ⟨u', _, SymState.getAnon?_setAnon_self Ω u' _, h'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u', w, by rwa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)], hbw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨B, (SymHole.write?_abs_eq hwrite).symm ▸ hB, e₀, he₀, hBb⟩))
  · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩ <;> subst hΩm
    · obtain ⟨hz_pl, hz_v⟩ := hplug_sb0 owns' L' ℓ_p h.ctx hns_ctx (hr_eq ▸ hloc x₀ v_root hx₀)
      refine ⟨fun y w hy => ?_, han, hz_v⟩
      by_cases hyx : y = x₀
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy; exact hz_pl
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hloc y w hy
    · obtain ⟨hz_pl, hz_v⟩ := hplug_sb0 owns' L' ℓ_p h.ctx hns_ctx (hr_eq ▸ han u₀ v_root hu₀)
      refine ⟨hloc, fun u' w hu' => ?_, hz_v⟩
      by_cases huu : u' = u₀
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hz_pl
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact han u' w hu'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Unified whole-state fraction conservation & `RootShrShadowed` preservation across
    `Ω → Ω_mid → Ω_mid.pushAbsList As` for both `anonToAbs` and `borToAbs`. -/
theorem toAbs_wholeState_conservation_of_midStep
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    (S_owns : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (F_hole : BorShrFracMap)
    (complSyms : List SymId) {Ω Ω_mid : SymState} {v : SymVal}
    {As : List RegionAbs} {fs_ab : List AbsEntryFrac}
    (hto : ToAbs krate opaqueAdts v As)
    (hmid : ToAbsMidStep Γ_symB F_loc F_anon F_hole Ω Ω_mid v)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hnd_As : (As.map RegionAbs.id).Nodup)
    (hlen_fs : fs_ab.length = (As.flatMap RegionAbs.entries).length)
    (hnp_fs : ∀ f ∈ fs_ab, f ≠ .parked)
    (hsum_v : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S_owns (L ℓ)) →
      absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p =
        valShrFracSum owns' L' F_hole ℓ_p v ∧
      absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
        absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p +
        complSymsShrFracSum krate Γ_symB L' ℓ_p (symBsInToAbsVal v) =
        valSymBShrFracSum owns' Γ_symB L' ℓ_p v) :
    let Ω' := Ω_mid.pushAbsList As
    let F_abs' := assignToAbsFracs As fs_ab F_abs
    let complSyms' := complSyms ++ symBsInToAbsVal v
    (∀ A ∈ As, (F_abs' A.id).length = A.entries.length ∧ ∀ f ∈ F_abs' A.id, f ≠ .parked) ∧
    (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S_owns (L ℓ)) →
      stateShrFracSumPhys owns' krate Ω' Γ_symB L' F_loc F_anon F_abs' ℓ_p complSyms' =
        stateShrFracSumPhys owns' krate Ω Γ_symB L' F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ o L₀ ℓ_p,
      stateResOnlyFracSum o Ω' L₀ F_loc F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L₀ F_loc F_anon F_abs ℓ_p) ∧
    (∀ ℓ, SymStateContainsBorrowShr Ω ℓ → SymStateContainsBorrowShr Ω' ℓ) ∧
    (∀ ℓ_root ℓ_phys,
      RootShrShadowed krate S_owns Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms →
      RootShrShadowed krate S_owns Ω' Γ_symB L F_loc F_anon F_abs' ℓ_root ℓ_phys complSyms') := by
  intro Ω' F_abs' complSyms'
  obtain ⟨hAs_props, hAs_sum, hAs_res, hAs_sb⟩ :=
    assignToAbsFracs_props krate Γ_symB As fs_ab F_abs hnd_As hlen_fs hnp_fs
  have hF_old : ∀ B ∈ Ω.abs, F_abs' B.id = F_abs B.id := fun B hB =>
    assignToAbsFracs_ne As fs_ab F_abs B.id fun A hA heq => hfresh A hA ⟨B, hB, heq.symm⟩
  have hsum_gen : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = S_owns (L ℓ)) →
      stateShrFracSumPhys owns' krate Ω' Γ_symB L' F_loc F_anon F_abs' ℓ_p complSyms' =
        stateShrFracSumPhys owns' krate Ω Γ_symB L' F_loc F_anon F_abs ℓ_p complSyms := by
    intro owns' L' ℓ_p ho
    unfold stateShrFracSumPhys
    have habs_split :
        (Ω'.abs.map fun B => absEntriesShrFracSum owns' L' B.entries (F_abs' B.id) ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p B.entries +
          absEntriesSymBShrFracSum owns' Γ_symB L' B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B => absEntriesShrFracSum owns' L' B.entries (F_abs B.id) ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p B.entries +
          absEntriesSymBShrFracSum owns' Γ_symB L' B.entries (F_abs B.id) ℓ_p).sum +
        (absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
          absEntriesSymBShrFracSum owns' Γ_symB L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p) := by
      simp only [Ω', SymState.pushAbsList, hmid.abs_eq, List.map_append, List.sum_append]
      dsimp only [F_abs']; rw [hAs_sum owns' L' ℓ_p]
      congr 1; congr 1; apply List.map_congr_left; intro B hB; exact congrArg (fun fs =>
        absEntriesShrFracSum owns' L' B.entries fs ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p B.entries +
          absEntriesSymBShrFracSum owns' Γ_symB L' B.entries fs ℓ_p) (hF_old B hB)
    have hcomp_split := complSymsShrFracSum_append krate Γ_symB L' ℓ_p complSyms (symBsInToAbsVal v)
    obtain ⟨hv1, hv2⟩ := hsum_v owns' L' ℓ_p ho
    have hdelta := hmid.shr_delta owns' L' ℓ_p
    unfold tabsLocAnonShrSum at hdelta
    have hloc_eq : Ω'.locals = Ω_mid.locals := rfl
    have han_eq : Ω'.anons = Ω_mid.anons := rfl
    rw [habs_split, hloc_eq, han_eq]; dsimp only [complSyms']; rw [hcomp_split]; grind
  have hres_eq : ∀ o L₀ ℓ_p,
      stateResOnlyFracSum o Ω' L₀ F_loc F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L₀ F_loc F_anon F_abs ℓ_p := fun o L₀ ℓ_p => by
    unfold stateResOnlyFracSum
    have habs_res : (Ω'.abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs B.id) ℓ_p).sum := by
      simp only [Ω', SymState.pushAbsList, hmid.abs_eq, List.map_append, List.sum_append]
      dsimp only [F_abs']; rw [hAs_res o L₀ ℓ_p]
      have hnoRes_v := toAbs_noBorrowRes hto
      have hz : absEntriesResFracSum o L₀ (As.flatMap RegionAbs.entries) fs_ab ℓ_p = 0 := by
        refine absEntriesResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_p _ _ fun e he => ?_
        obtain ⟨B, hB, hmB⟩ := List.mem_flatMap.mp he
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro ℓ' hm'
        have hcnt := (ToAbs.counts hto).2.2.2.2.1 ℓ'
        have hpos : 0 < (As.flatMap resBorrowsInAbs).count ℓ' :=
          List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, show ℓ' ∈ resBorrowsInAbs B from List.mem_flatMap.mpr ⟨e, hmB, hm'⟩⟩)
        rw [hcnt] at hpos
        have := (mem_resBorrowsInVal_iff ℓ' v).mp (List.count_pos_iff.mp hpos)
        rw [hnoRes_v ℓ'] at this; cases this
      rw [hz, Rat.add_zero]
      congr 1; apply List.map_congr_left; intro B hB; exact congrArg (absEntriesResFracSum o L₀ B.entries · ℓ_p) (hF_old B hB)
    have hlr := hmid.res_eq o L₀ ℓ_p
    unfold tabsLocAnonResSum at hlr
    have hloc_an : (Ω'.locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live w => valResFracSum o L₀ (F_loc x) ℓ_p w).sum +
        (Ω'.anons.toList.map fun (u, w) => valResFracSum o L₀ (F_anon u) ℓ_p w).sum =
        (Ω_mid.locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live w => valResFracSum o L₀ (F_loc x) ℓ_p w).sum +
        (Ω_mid.anons.toList.map fun (u, w) => valResFracSum o L₀ (F_anon u) ℓ_p w).sum := rfl
    rw [habs_res]; grind
  have hbshr_bwd : ∀ ℓ, SymStateContainsBorrowShr Ω ℓ → SymStateContainsBorrowShr Ω' ℓ := fun ℓ hb => by
    rcases hmid.bshr_split ℓ hb with hv | hmid_b
    · obtain ⟨B₀, hB₀, e₀, he₀, hm⟩ := (toAbs_counts_implies hto).1 ℓ hv
      exact Or.inr (Or.inr ⟨B₀, by simp [Ω', SymState.pushAbsList, hB₀], e₀, he₀, hm⟩)
    · rcases hmid_b with ⟨x, w, hx, hbw⟩ | ⟨u', w, hu', hbw⟩ | ⟨B, hB, e₀, he₀, hBb⟩
      · exact Or.inl ⟨x, w, hx, hbw⟩
      · exact Or.inr (Or.inl ⟨u', w, hu', hbw⟩)
      · exact Or.inr (Or.inr ⟨B, by simp [Ω', SymState.pushAbsList, hB], e₀, he₀, hBb⟩)
  refine ⟨hAs_props, hsum_gen, hres_eq, hbshr_bwd, fun ℓ_root ℓ_phys hsh => ?_⟩
  rcases hsh with ⟨⟨hs1, hs2, hs3, hs4⟩, ⟨ha1, ha2⟩⟩
  refine ⟨?_, ⟨fun ℓ_v hne hLv => ?_, fun ℓ_v hne hLv => ?_⟩⟩
  · by_cases hb0 : SymStateContainsBorrowShr Ω ℓ_root
    · have hb' := hbshr_bwd ℓ_root hb0
      exact ⟨fun _ _ _ => Or.inr hb', fun _ _ _ => Or.inr hb', fun _ _ => Or.inr hb', Or.inr hb'⟩
    · have hloc0 : ∀ x w, Ω.getLocal? x = some (.live w) → valSymBShrFracSum S_owns Γ_symB L ℓ_phys w = 0 :=
        fun x w hx => (hs1 x w hx).resolve_right hb0
      have han0 : ∀ u' w, Ω.getAnon? u' = some w → valSymBShrFracSum S_owns Γ_symB L ℓ_phys w = 0 :=
        fun u' w hu' => (hs2 u' w hu').resolve_right hb0
      obtain ⟨hloc_m, han_m, hv_sb0⟩ := hmid.symB_zero_fwd S_owns L ℓ_phys hloc0 han0
      let gA : RegionAbs → Rat := fun A =>
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries +
          absEntriesSymBShrFracSum S_owns Γ_symB L A.entries (F_abs' A.id) ℓ_phys
      have hsb_tot : (As.map gA).sum +
          complSymsShrFracSum krate Γ_symB L ℓ_phys (symBsInToAbsVal v) = 0 := by
        dsimp only [gA, F_abs']
        rw [hAs_sb S_owns L ℓ_phys, (hsum_v S_owns L ℓ_phys (fun _ _ => rfl)).2, hv_sb0]
      have hnn_B : ∀ B : RegionAbs, 0 ≤ gA B := fun B =>
        Rat.add_nonneg (tabs_absProjBorrowsShrFracSum_nonneg krate Γ_symB L ℓ_phys B.entries)
          (absEntriesSymBShrFracSum_nonneg S_owns Γ_symB L ℓ_phys B.entries (F_abs' B.id))
      have hnn_As : 0 ≤ (As.map gA).sum := os_rat_sum_nonneg As gA fun A _ => hnn_B A
      have hnn_cv : 0 ≤ complSymsShrFracSum krate Γ_symB L ℓ_phys (symBsInToAbsVal v) :=
        tabs_complSymsShrFracSum_nonneg krate Γ_symB L ℓ_phys (symBsInToAbsVal v)
      obtain ⟨hAs_sum_zero, hcv_zero⟩ := tabs_rat_add_eq_zero hnn_As hnn_cv hsb_tot
      have hAs_zero := tabs_rat_mem_eq_zero_of_sum_zero gA As (fun A _ => hnn_B A) hAs_sum_zero
      refine ⟨fun x w hx => Or.inl (hloc_m x w hx), fun u' w hu' => Or.inl (han_m u' w hu'),
        fun B hB => ?_, ?_⟩
      · simp only [Ω', SymState.pushAbsList, hmid.abs_eq, List.mem_append] at hB
        rcases hB with hB₀ | hBA
        · rw [hF_old B hB₀]; exact Or.inl ((hs3 B hB₀).resolve_right hb0)
        · exact Or.inl (hAs_zero B hBA)
      · dsimp only [complSyms']
        rw [complSymsShrFracSum_append, (hs4.resolve_right hb0), hcv_zero, Rat.add_zero]; exact Or.inl rfl
  · unfold stateShrFracSumSym
    rw [hsum_gen (fun ℓ => S_owns (L ℓ)) id ℓ_v (fun _ _ => rfl)]
    exact (ha1 ℓ_v hne hLv).imp_right (hbshr_bwd ℓ_root)
  · rw [hres_eq (fun ℓ => S_owns (L ℓ)) id ℓ_v]
    exact ha2 ℓ_v hne hLv

end ToAbsWholeStateConservation

end Aeneas.IrisWP
