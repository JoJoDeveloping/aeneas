/-
  Phase-2 Soundness Core for `ToAbs` Coarsening & Abstraction Promotion
  (`Aeneas.IrisWP.StateRelSoundToAbsCore`, Milestone `M53` split companion).
  Supports canonical 20-conjunct Phase-2 `CharonStateInterpBody` and resolves
  `[P1-G2-1..5]`, `[P2-G2-1]`, `[P1-3]`, `[P1-7]`, and Batch-114/115.
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStateDagStateRel
import Proofs.Aeneas.Sym.StateWF.StateRelWFSteps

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
/-! ## Section 1: Institutional `CharonCtxPolyOk` & Pure `SymHole` / `EvalSymVal` Helpers -/
section InstitutionalAndPureHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
/-- Static, `wit`-free, `Ω`-free institutional well-formedness of `sc : CharonStateCtx`:
    1. Declared local slots `(x, τ, pty)` satisfy `SymTyAppCompat`.
    2. Crate-static signature entries `sc.sglobSig` exist in `sc.sglob.entries`.
    3. Live `.symB` types in `StateWF` states satisfy `symTyFuelDepth ty ≤ 32`. -/
structure CharonCtxPolyOk (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  localCompat :
    ∀ (x : LocalId) (τ : SymTy) (pty : PolyTyId),
      sc.localTy? x = some τ → sc.localPty? x = some pty →
      SymTyAppCompat sc.env τ (TyApp.ofPoly sc.env.hκ.toInstCtx pty)
  sglobSig_in_sglob :
    ∀ (gid : GlobalDeclId) (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx),
      sc.sglobSig gid = some entry →
      ∃ eg ∈ sc.sglob.entries, eg.staticLoan = entry.loanId
  symB_depth_le :
    ∀ (Ω : SymState) (σ : SymId) (ty : SymTy),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymStateContainsEnvSymBTy Ω σ ty →
      symTyFuelDepth ty ≤ 32
/-- Box-deref target preservation across a `SymHole.write?`. -/
def BoxDerefTargetPreserved
    (llbcLoc llbcLoc' : LocalId → LLBCVal) (llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal)
    (Ω Ω' : SymState) : Prop :=
  Ω'.boxDerefPtrsAlive ∧
  ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
    bp ∈ Ω'.allBoxDerefPtrPlaces →
    ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
    holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
    (∀ h_src it, h_src.read? Ω = some (.boxDerefPtr bp it) →
      holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr)) →
    ∃ (inner' : SymVal) (inner_v' : LLBCVal),
      ResolvePlace Ω' bp hb ∧ hb.read? Ω' = some (.box inner') ∧
      holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v') ∧
      (∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr)) ∧
      (∀ u C, hb = .anonHole u C → (Ω'.getAnon? u).isSome)
/-- Updated local `LLBCVal` map replacing `C.toValHole` with `.bot` at `.localHole x C`. -/
def borLlbcLoc (llbcLoc : LocalId → LLBCVal) (h : SymHole) : LocalId → LLBCVal :=
  match h with
  | .localHole x C => fun y => if y = x then (LLBC.setHole (llbcLoc x) C.toValHole .bot).getD (llbcLoc x) else llbcLoc y
  | .anonHole _ _ => llbcLoc
/-- Updated anon `LLBCVal` map replacing `C.toValHole` with `.bot` at `.anonHole u C`. -/
def borLlbcAnon (llbcAnon : LLBC.Unnamed → LLBCVal) (h : SymHole) : LLBC.Unnamed → LLBCVal :=
  match h with
  | .localHole _ _ => llbcAnon
  | .anonHole u C => fun w => if w = u then (LLBC.setHole (llbcAnon u) C.toValHole .bot).getD (llbcAnon u) else llbcAnon w
/-- Recursive list of `.symB σ _` identifiers visited by `symValErasedComplBag`. -/
def symBsInToAbsVal : SymVal → List SymId
  | .symB σ _ => [σ]
  | .box inner | .borrowMut _ inner => symBsInToAbsVal inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; symBsInToAbsVal f
  | _ => []
termination_by v => sizeOf v
/-- Typed `SymValCtx` sub-type extraction matching `OwnValLoanFrac`'s `ovsStripPatterns` traversal. -/
def toAbsCtxSubTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .box C_i, τ => match ovsStripPatterns τ with | .box t => toAbsCtxSubTy? krate C_i t | _ => none
  | .borrowMut _ C_i, τ => match ovsStripPatterns τ with | .ref _ t .Mut => toAbsCtxSubTy? krate C_i t | _ => none
  | .loanShr _ C_i, τ => toAbsCtxSubTy? krate C_i τ
  | .tuple pre C_i _, τ =>
    match ovsStripPatterns τ with
    | .tuple τs => τs[pre.length]?.bind (toAbsCtxSubTy? krate C_i)
    | .adt id rs ts cs trs => (structFieldSymTys? krate id rs ts cs trs).bind fun fTys => fTys[pre.length]?.bind (toAbsCtxSubTy? krate C_i)
    | _ => none
  | .variant tid vid disc pre C_i _, τ =>
    match ovsStripPatterns τ with
    | .adt tid' rs ts cs trs =>
      if tid == tid' then (enumVariantFieldSymTys? krate tid vid disc rs ts cs trs).bind fun vTys => vTys[pre.length]?.bind (toAbsCtxSubTy? krate C_i)
      else none
    | _ => none
  | .array _ _ C_i _, τ => match ovsStripPatterns τ with | .array et' _ | .slice et' => toAbsCtxSubTy? krate C_i et' | _ => none
  | .slice _ _ C_i _, τ => match ovsStripPatterns τ with | .slice et' | .array et' _ => toAbsCtxSubTy? krate C_i et' | _ => none
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem stripPatterns_eq_ovsStripPatterns : ∀ τ : SymTy, τ.stripPatterns = ovsStripPatterns τ
  | .pattern base _ => stripPatterns_eq_ovsStripPatterns base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _ | .ref _ _ _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => rfl
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem fdValCtxSubTy?_imp_toAbsCtxSubTy? {krate : Crate} :
    ∀ {C : SymValCtx} {τ τ_sub : SymTy},
      fdValCtxSubTy? krate C τ = some τ_sub → toAbsCtxSubTy? krate C τ = some τ_sub := by
  intro C; induction C with
  | hole => intro _ _ h; exact h
  | loanShr _ _ ih => intro _ _ h; exact ih h
  | box _ ih =>
    intro τ _ h; simp only [fdValCtxSubTy?, toAbsCtxSubTy?, stripPatterns_eq_ovsStripPatterns] at h ⊢
    cases hs : ovsStripPatterns τ <;> simp only [hs] at h <;> first | cases h | exact ih h
  | borrowMut _ _ ih =>
    intro τ _ h; simp only [fdValCtxSubTy?, toAbsCtxSubTy?, stripPatterns_eq_ovsStripPatterns] at h ⊢
    cases hs : ovsStripPatterns τ <;> simp only [hs] at h <;> try cases h
    rename_i _ _ rk; cases rk <;> first | cases h | exact ih h
  | array _ _ _ _ ih =>
    intro τ _ h; simp only [fdValCtxSubTy?, toAbsCtxSubTy?, stripPatterns_eq_ovsStripPatterns] at h ⊢
    cases hs : ovsStripPatterns τ <;> simp only [hs] at h <;> try cases h
    split at h <;> first | cases h | exact ih h
  | slice _ _ _ _ ih =>
    intro τ _ h; simp only [fdValCtxSubTy?, toAbsCtxSubTy?, stripPatterns_eq_ovsStripPatterns] at h ⊢
    cases hs : ovsStripPatterns τ <;> simp only [hs] at h <;> try cases h
    · split at h <;> first | cases h | exact ih h
    · exact ih h
  | tuple pre _ _ ih =>
    intro τ _ h; simp only [fdValCtxSubTy?, toAbsCtxSubTy?, stripPatterns_eq_ovsStripPatterns] at h ⊢
    cases hs : ovsStripPatterns τ <;> simp only [hs] at h <;> try cases h
    · split at h <;> try cases h
      obtain ⟨τ_i, hget, hsub⟩ := Option.bind_eq_some_iff.mp h; simp [hget, ih hsub]
    · rename_i id rs ts cs trs; unfold structFieldSymTys?
      cases htd : (krate.typeDecls[id]?).join <;> simp only [htd] at h ⊢ <;> try cases h
      rename_i td; cases hkd : td.kind <;> simp only [hkd] at h ⊢ <;> try cases h
      rename_i fields
      have hfl : fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty) = fields.map (fun f => substLLBCConstsSym cs f.ty) := rfl
      rw [hfl] at h
      cases hof : SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 <;>
        simp only [hof] at h ⊢ <;> try cases h
      split at h <;> try cases h
      obtain ⟨τ_i, hget, hsub⟩ := Option.bind_eq_some_iff.mp h; simp [Option.bind, hget, ih hsub]
  | variant tid vid disc pre _ _ ih =>
    intro τ _ h; simp only [fdValCtxSubTy?, toAbsCtxSubTy?, stripPatterns_eq_ovsStripPatterns] at h ⊢
    cases hs : ovsStripPatterns τ <;> simp only [hs] at h <;> try cases h
    rename_i id rs ts cs trs
    cases hid : tid == id <;> simp only [hid, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> try cases h
    obtain rfl : tid = id := beq_iff_eq.mp hid; unfold enumVariantFieldSymTys?
    cases htd : (krate.typeDecls[tid]?).join <;> simp only [htd] at h ⊢ <;> try cases h
    rename_i td; cases hkd : td.kind <;> simp only [hkd] at h ⊢ <;> try cases h
    rename_i variants; cases hvd : variants[vid]? <;> simp only [hvd] at h ⊢ <;> try cases h
    rename_i vd; cases hdc : vd.discriminant.value == disc <;> simp only [hdc, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> try cases h
    have hfl : vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty) = vd.fields.map (fun f => substLLBCConstsSym cs f.ty) := rfl
    rw [hfl] at h
    cases hof : SymTy.ofLLBCTyList? krate 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 <;>
      simp only [hof] at h ⊢ <;> try cases h
    split at h <;> try cases h
    obtain ⟨τ_i, hget, hsub⟩ := Option.bind_eq_some_iff.mp h; simp [Option.bind, hget, ih hsub]
/-- Plain-value soundness bridge for `StateRelStepWithEnv.valToSym` (`[P1-3]`, `[P1-B112-5]`):
    guards `τ_sub` strictly by `ty.eqUpToErasedRegions τ_sub = true` for live plain values
    (`_h.insideLoanShr = false`) and directly transports `OwnValLoanFrac` at any `τ_sub`
    for `.sym` alpha-renaming (`_h.insideLoanShr = true`). -/
structure PlainValBridge (krate : Crate) (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (env_exec : SymExecEnv ctx) (_h : SymHole) (v : SymVal) (_σ : SymId) (ty : SymTy) : Prop where
  eval_exists :
    ∃ a_l1 : ctx.carrier ty,
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v ty a_l1
  to_ownRel :
    ∀ (a_l1 : ctx.carrier ty),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v ty a_l1 →
      ∃ (H_τ : HiTyRel T GF Eff pc) (hres_ty : env.resolve? ty = some H_τ),
        (_h.insideLoanShr = false ∧
          ∀ (F : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal),
            ty.eqUpToErasedRegions τ_sub = true →
            ∃ (_hres_sub : env.resolve? τ_sub = some H_τ),
              (OwnValLoanFrac env L Γ Γ_symB S γt F v τ_sub v_sub ⊢@{IProp GF}
                ∃ a_hi : H_τ.HiTy, ⌜bridge.rel ty H_τ hres_ty a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_sub)) ∨
        (∃ (a_hi : H_τ.HiTy),
          bridge.rel ty H_τ hres_ty a_l1 a_hi ∧
          ∀ (F : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal),
            OwnValLoanFrac env L Γ Γ_symB S γt F v τ_sub v_sub ⊢@{IProp GF}
              OwnValLoanFrac env L (Γ.insert _σ H_τ a_hi) Γ_symB S γt F (.sym _σ ty) τ_sub v_sub)
  anon_mut_borrow_plug :
    ∀ (u : LLBC.Unnamed) (C : SymValCtx) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
      (placePin : BackSlotKey → List MrPlace) (τ_u : SymTy) (v_llbc : LLBCVal) (a_l1 : ctx.carrier ty),
      _h = .anonHole u C → C.insideBorrowMut = true →
      Ω.getAnon? u = some (C.plug v) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v ty a_l1 →
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C.plug v) τ_u v_llbc ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
          (Ω.setAnon u (C.plug (.sym _σ ty))) (env_exec.insertVal _σ ty a_l1) placePin (C.plug (.sym _σ ty)) τ_u v_llbc
/-- Witness for `StateRelStepWithEnv.valToSymB` (`[P1-7]`): carrier evaluation, `ty.eqUpToErasedRegions τ_sub = true`
    `OwnValLoanFrac` transport (with `e_new.origTy := ty`), `valToSymBRelay` transfer, and `slotResExt`. -/
structure ValToSymBBridge (krate : Crate) (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat)
    (Ω Ω' : SymState) (sglobSig : StaticGlobalSig Eff krate fd ctx) (env_exec : SymExecEnv ctx)
    (σ : SymId) (ty : SymTy) (v : SymVal) (As : List RegionAbs) : Type 2 where
  eval_exists :
    ∃ a_l1 : ctx.carrier ty,
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v ty a_l1
  sub_ty_own :
    ∀ (F : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal),
      ty.eqUpToErasedRegions τ_sub = true →
      (OwnValLoanFrac env L Γ Γ_symB S γt F v τ_sub v_sub ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_sub) ∧
      (∀ (e_new : SymBValEntry), e_new.valSym = v → e_new.fracMap = F.half → e_new.inner = .none →
        OwnValLoanFrac env L Γ (Γ_symB.insert σ e_new) S γt F (.symB σ ty) ty v_sub ⊢@{IProp GF}
          OwnValLoanFrac env L Γ (Γ_symB.insert σ e_new) S γt F (.symB σ ty) τ_sub v_sub)
  hMutEraseCoherent : MutLoanSlotTyCoherent env L U Ω'
  hUnsizeReady : ∀ (sr : SlotResMap ctx GF), UnsizeReadyInv ctx sr L U Ω → UnsizeReadyInv ctx sr L U Ω'
  hBorrowMutOriginInj :
    ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ As.flatMap RegionAbs.entries →
    v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
    ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ As.flatMap RegionAbs.entries →
    v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
    ℓ₁ ≠ ℓ₂ → env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ₂
  hEndableFlatMut :
    ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ As.flatMap RegionAbs.entries →
      v₀.absBorrowMutPointeeTy? = some ty₀ →
      ty₀.hasBorrows = false → Nonempty (ctx.carrier ty₀) →
      (∃ H : HiTyRel T GF Eff pc, env.resolve? ty₀ = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore ty₀ = .slice e_sl) → isUnsizedTarget env ty₀ = true)
  slotResExt : SlotResMap ctx GF → SlotResMap ctx GF
  slotResExt_ne : ∀ (sr : SlotResMap ctx GF) (k : BackSlotKey),
    (∀ r, k ≠ .proj σ r) → slotResExt sr k = sr k
  slotResExt_erase :
    ∀ (sr : SlotResMap ctx GF), SlotResEraseCoherent ctx sr L U (· ∈ Ω.allLoans) →
      SlotResEraseCoherent ctx (slotResExt sr) L U (· ∈ Ω'.allLoans)
  slotResWitExt :
    ∀ (sr : SlotResMap ctx GF), CharonSlotResWit env ctx bridge L γt sr →
      CharonSlotResWit env ctx bridge L γt (slotResExt sr)
  relay_dom :
    ∀ (aid : AbsId) (regions : List RegionVar) (m_in : SlotValMap ctx),
      let A_new : RegionAbs :=
        { id := aid, regions
          entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
      OutputKeyDom A_new [] [] (valToSymBRelay opaqueAdts ctx σ ty v m_in)
  relay_trans :
    ∀ (sr : SlotResMap ctx GF) (_aid : AbsId) (_regions : List RegionVar)
      (fs_new : List AbsEntryFrac) (m_in : SlotValMap ctx),
      let entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r])
      entries.length = fs_new.length →
      InterpAbsInEntries env ctx bridge L γt (slotResExt sr) U m_in entries -∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt (slotResExt sr) U
        (valToSymBRelay opaqueAdts ctx σ ty v m_in) entries fs_new
end InstitutionalAndPureHelpers
/-! ### Pure `SymValCtx`, `SymHole.write?`, `Rat` Sum, & 24-Constructor `EvalSymVal` Helpers -/
section PureSymHelpers
variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
theorem list_append_cons_eq_split {pre₁ post₁ pre₂ post₂ : List SymVal} {a b : SymVal}
    (heq : pre₁ ++ a :: post₁ = pre₂ ++ b :: post₂) (hlt : pre₂.length < pre₁.length) :
    ∃ (post₁' : List SymVal), pre₁ = pre₂ ++ b :: post₁' ∧ post₂ = post₁' ++ a :: post₁ ∧
      ∀ a', pre₁ ++ a' :: post₁ = pre₂ ++ b :: (post₁' ++ a' :: post₁) := by
  induction pre₂ generalizing pre₁ with
  | nil =>
    cases pre₁ with
    | nil => simp at hlt
    | cons x xs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact ⟨xs, by simp [heq.1], heq.2.symm, fun a' => by simp [heq.1]⟩
  | cons y ys ih =>
    cases pre₁ with
    | nil => simp at hlt
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hlt
      obtain ⟨post₁', hp, hpo, hfn⟩ := ih heq.2 hlt
      exact ⟨post₁', by simp [heq.1, hp], hpo, fun a' => by simp [heq.1, hfn a']⟩
theorem plug_containsLoanShr_true {ℓ : LLBC.Loan} {sn : SymVal} :
    ∀ (C : SymValCtx), (C.plug (.loanShr ℓ sn)).containsLoanShr ℓ = true
  | .hole => by simp [SymValCtx.plug, SymVal.containsLoanShr]
  | .box C | .borrowMut _ C | .loanShr _ C => by simp [SymValCtx.plug, SymVal.containsLoanShr, plug_containsLoanShr_true C]
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ => by
    simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨C.plug (.loanShr ℓ sn), by simp, plug_containsLoanShr_true C⟩
theorem plug_containsLoanMut_true {ℓ : LLBC.Loan} {ty : SymTy} :
    ∀ (C : SymValCtx), (C.plug (.loanMut ℓ ty)).containsLoanMut ℓ = true
  | .hole => by simp [SymValCtx.plug, SymVal.containsLoanMut]
  | .box C | .borrowMut _ C | .loanShr _ C => by simp [SymValCtx.plug, SymVal.containsLoanMut, plug_containsLoanMut_true C]
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ => by
    simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨C.plug (.loanMut ℓ ty), by simp, plug_containsLoanMut_true C⟩
theorem symValContainsSymTy_containsSym {σ : SymId} {τ' : SymTy} :
    ∀ {v : SymVal}, SymValContainsSymTy σ τ' v → v.containsSym σ = true
  | .sym _ _, .sym => by simp [SymVal.containsSym]
  | .box _, .box h | .borrowMut _ _, .borrowMut h | .loanShr _ _, .loanShr h => by
    simpa [SymVal.containsSym] using symValContainsSymTy_containsSym h
  | .tuple _, .tuple hm h | .variant _ _ _ _, .variant hm h | .array _ _, .array hm h | .slice _ _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, symValContainsSymTy_containsSym h⟩
theorem symValContainsSymBTy_containsSym {σ : SymId} {τ' : SymTy} :
    ∀ {v : SymVal}, SymValContainsSymBTy σ τ' v → v.containsSym σ = true
  | .symB _ _, .symB => by simp [SymVal.containsSym]
  | .box _, .box h | .borrowMut _ _, .borrowMut h | .loanShr _ _, .loanShr h => by
    simpa [SymVal.containsSym] using symValContainsSymBTy_containsSym h
  | .tuple _, .tuple hm h | .variant _ _ _ _, .variant hm h | .array _ _, .array hm h | .slice _ _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, symValContainsSymBTy_containsSym h⟩
theorem containsSym_plug_of_mem_symsInCtx {σ : SymId} (v_m : SymVal)
    {C : SymValCtx} (hm : σ ∈ symsInCtx C) : (C.plug v_m).containsSym σ = true := by
  rw [containsSym_plug]; simp [hm]
theorem containsSymB_plug_of_mem_symBsInCtx {σ : SymId} (v_m : SymVal)
    {C : SymValCtx} (hm : σ ∈ symBsInCtx C) : (C.plug v_m).containsSymB σ = true := by
  rw [← mem_symBsInVal_iff, mem_symBsInVal_plug]; exact Or.inl hm
theorem containsSymB_plug_rev {σ : SymId} {w v_old : SymVal}
    (hno : w.containsSymB σ = false) (C : SymValCtx) :
    (C.plug w).containsSymB σ = true → (C.plug v_old).containsSymB σ = true := by
  intro h; rw [← mem_symBsInVal_iff, mem_symBsInVal_plug] at h ⊢
  rcases h with hc | hw; exact Or.inl hc; rw [mem_symBsInVal_iff, hno] at hw; cases hw
theorem plug_extract?_target_of_not_in {w target : SymVal}
    (hno : ∀ C₀ : SymValCtx, C₀.extract? w = some target → False) :
    ∀ (C₁ C₂ : SymValCtx) (v₁ : SymVal),
      ((∃ ℓ sn, target = .loanShr ℓ sn ∧ C₁.insideLoanShr = false) ∨ ∃ ℓ ty, target = .loanMut ℓ ty) →
      C₂.extract? (C₁.plug w) = some target → ∃ C₀ : SymValCtx, C₀.extract? (C₁.plug v₁) = some target := by
  intro C₁; induction C₁ with
  | hole => intro C₂ _ _ hex; exact False.elim (hno C₂ (by simpa [SymValCtx.plug] using hex))
  | loanShr ℓ' C₁ ih =>
    intro C₂ v₁ hsh hex
    rcases hsh with ⟨_, _, _, hf⟩ | ⟨ℓ₀, ty₀, rfl⟩; · simp [SymValCtx.insideLoanShr] at hf
    cases C₂ with
    | loanShr _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hex
      obtain ⟨C₀, h0⟩ := ih C₂' v₁ (Or.inr ⟨ℓ₀, ty₀, rfl⟩) (SymValCtx.extract?_eq_some_iff.mpr hex.2)
      exact ⟨.loanShr ℓ' C₀, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | box C₁ ih =>
    intro C₂ v₁ hsh hex; cases C₂ with
    | box C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.box.injEq] at hex
      obtain ⟨C₀, h0⟩ := ih C₂' v₁ (by simpa [SymValCtx.insideLoanShr] using hsh) (SymValCtx.extract?_eq_some_iff.mpr hex)
      exact ⟨.box C₀, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
    | _ => rcases hsh with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | borrowMut ℓ' C₁ ih =>
    intro C₂ v₁ hsh hex; cases C₂ with
    | borrowMut _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hex
      obtain ⟨C₀, h0⟩ := ih C₂' v₁ (by simpa [SymValCtx.insideLoanShr] using hsh) (SymValCtx.extract?_eq_some_iff.mpr hex.2)
      exact ⟨.borrowMut ℓ' C₀, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
    | _ => rcases hsh with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | tuple pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hsh hex; cases C₂ with
    | tuple pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hex.symm hlt
        exact ⟨.tuple (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
      · obtain ⟨C₀, h0⟩ := ih C₂' v₁ (by simpa [SymValCtx.insideLoanShr] using hsh)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hex heq).2).1)
        exact ⟨.tuple pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hex hgt
        exact ⟨.tuple pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)]⟩
    | _ => rcases hsh with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | variant tyId vid disc pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hsh hex; cases C₂ with
    | variant _ _ _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.variant.injEq] at hex; rcases hex with ⟨rfl, rfl, rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact ⟨.variant tyId vid disc (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
      · obtain ⟨C₀, h0⟩ := ih C₂' v₁ (by simpa [SymValCtx.insideLoanShr] using hsh)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)
        exact ⟨.variant tyId vid disc pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact ⟨.variant tyId vid disc pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)]⟩
    | _ => rcases hsh with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | array et pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hsh hex; cases C₂ with
    | array _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.array.injEq] at hex; rcases hex with ⟨rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact ⟨.array et (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
      · obtain ⟨C₀, h0⟩ := ih C₂' v₁ (by simpa [SymValCtx.insideLoanShr] using hsh)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)
        exact ⟨.array et pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact ⟨.array et pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)]⟩
    | _ => rcases hsh with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | slice et pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hsh hex; cases C₂ with
    | slice _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.slice.injEq] at hex; rcases hex with ⟨rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact ⟨.slice et (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
      · obtain ⟨C₀, h0⟩ := ih C₂' v₁ (by simpa [SymValCtx.insideLoanShr] using hsh)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)
        exact ⟨.slice et pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0]⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact ⟨.slice et pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)]⟩
    | _ => rcases hsh with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
theorem plug_extract?_loanShr_of_not_in {w : SymVal}
    (hnoShr : ∀ ℓ, w.containsLoanShr ℓ = false) {ℓ : LLBC.Loan} {sn : SymVal}
    (C₁ C₂ : SymValCtx) (v₁ : SymVal) (hns : C₁.insideLoanShr = false) :
    C₂.extract? (C₁.plug w) = some (.loanShr ℓ sn) → ∃ C₀ : SymValCtx, C₀.extract? (C₁.plug v₁) = some (.loanShr ℓ sn) :=
  plug_extract?_target_of_not_in (fun C₀ hex => by
    rw [SymValCtx.extract?_eq_some_iff] at hex; have hc := plug_containsLoanShr_true (ℓ := ℓ) (sn := sn) C₀
    rw [← hex, hnoShr ℓ] at hc; cases hc) C₁ C₂ v₁ (Or.inl ⟨ℓ, sn, rfl, hns⟩)
theorem plug_extract?_loanMut_of_not_in {w : SymVal}
    (hnoMut : ∀ ℓ, w.containsLoanMut ℓ = false) {ℓ : LLBC.Loan} {ty : SymTy}
    (C₁ C₂ : SymValCtx) (v₁ : SymVal) :
    C₂.extract? (C₁.plug w) = some (.loanMut ℓ ty) → ∃ C₀ : SymValCtx, C₀.extract? (C₁.plug v₁) = some (.loanMut ℓ ty) :=
  plug_extract?_target_of_not_in (fun C₀ hex => by
    rw [SymValCtx.extract?_eq_some_iff] at hex; have hc := plug_containsLoanMut_true (ℓ := ℓ) (ty := ty) C₀
    rw [← hex, hnoMut ℓ] at hc; cases hc) C₁ C₂ v₁ (Or.inr ⟨ℓ, ty, rfl⟩)
theorem plug_containsSymB_true {σ : SymId} {τ : SymTy} :
    ∀ C : SymValCtx, (C.plug (.symB σ τ)).containsSymB σ = true
  | .hole => by simp [SymValCtx.plug, SymVal.containsSymB]
  | .box C | .borrowMut _ C | .loanShr _ C => by
    simpa [SymValCtx.plug, SymVal.containsSymB] using plug_containsSymB_true C
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ => by
    simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, List.mem_append_right _ (.head _), plug_containsSymB_true C⟩
theorem plug_extract?_symB_of_not_in {w : SymVal} {σ : SymId} {τ : SymTy}
    (hno : w.containsSymB σ = false) :
    ∀ (C₁ C₂ : SymValCtx) (v₁ : SymVal),
      C₂.extract? (C₁.plug w) = some (.symB σ τ) →
      ∃ C₀ : SymValCtx, C₀.extract? (C₁.plug v₁) = some (.symB σ τ) ∧
        ∀ v_ll, symValCtxLLBC? C₀ v_ll = symValCtxLLBC? C₂ v_ll := by
  intro C₁; induction C₁ with
  | hole =>
    intro C₂ _ hex
    rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at hex
    have hc := plug_containsSymB_true (σ := σ) (τ := τ) C₂
    rw [hex, hno] at hc; cases hc
  | loanShr ℓ' C₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | loanShr _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hex
      obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr hex.2)
      exact ⟨.loanShr ℓ' C₀, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
        fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hll]⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | box C₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | box C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.box.injEq] at hex
      obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr hex)
      exact ⟨.box C₀, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
        fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hll]⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | borrowMut ℓ' C₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | borrowMut _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hex
      obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr hex.2)
      exact ⟨.borrowMut ℓ' C₀, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
        fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hll]⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | tuple pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | tuple pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', hpr₂, hpo, _⟩ := list_append_cons_eq_split hex.symm hlt
        exact ⟨.tuple (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂,
          by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc],
          fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hpr₂]⟩
      · obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hex heq).2).1)
        exact ⟨.tuple pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
          fun v_ll => by cases v_ll with | tuple vs => simp only [symValCtxLLBC?, heq]; cases vs[pre₂.length]? <;> simp [hll] | _ => rfl⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hex hgt
        exact ⟨.tuple pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁),
          by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)], fun _ => rfl⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | variant tyId vid disc pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | variant _ _ _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.variant.injEq] at hex; rcases hex with ⟨rfl, rfl, rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', hpr₂, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact ⟨.variant tyId vid disc (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂,
          by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc],
          fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hpr₂]⟩
      · obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)
        exact ⟨.variant tyId vid disc pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
          fun v_ll => by
            cases v_ll with
            | variant d' vs => simp only [symValCtxLLBC?, heq]; split; { cases vs[pre₂.length]? <;> simp [hll] }; rfl
            | _ => rfl⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact ⟨.variant tyId vid disc pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁),
          by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)], fun _ => rfl⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | array et pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | array _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.array.injEq] at hex; rcases hex with ⟨rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', hpr₂, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact ⟨.array et (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂,
          by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc],
          fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hpr₂]⟩
      · obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)
        exact ⟨.array et pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
          fun v_ll => by cases v_ll with | array vs => simp only [symValCtxLLBC?, heq]; cases vs[pre₂.length]? <;> simp [hll] | _ => rfl⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact ⟨.array et pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁),
          by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)], fun _ => rfl⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | slice et pre₁ C₁ post₁ ih =>
    intro C₂ v₁ hex; cases C₂ with
    | slice _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.slice.injEq] at hex; rcases hex with ⟨rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', hpr₂, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact ⟨.slice et (pre₁ ++ C₁.plug v₁ :: post₂') C₂' post₂,
          by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc],
          fun v_ll => by cases v_ll <;> simp [symValCtxLLBC?, hpr₂]⟩
      · obtain ⟨C₀, h0, hll⟩ := ih C₂' v₁ (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)
        exact ⟨.slice et pre₁ C₀ post₁, by rw [SymValCtx.extract?_eq_some_iff] at h0 ⊢; simp [SymValCtx.plug, h0],
          fun v_ll => by cases v_ll with | slice vs => simp only [symValCtxLLBC?, heq]; cases vs[pre₂.length]? <;> simp [hll] | _ => rfl⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact ⟨.slice et pre₂ C₂' (post₁' ++ C₁.plug v₁ :: post₁),
          by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v₁)], fun _ => rfl⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
theorem write?_hole_sym_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (P : SymVal → Prop) (hplug : ∀ C : SymValCtx, P (C.plug w) → P w ∨ P (C.plug v_old)) :
    ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ P v) ∨ (∃ u v, Ω'.getAnon? u = some v ∧ P v)) →
    P w ∨ (∃ x v, Ω.getLocal? x = some (.live v) ∧ P v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ P v) := by
  intro hc
  rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
  · rcases hc with ⟨y, v, hy, hp⟩ | ⟨u, v, hu, hp⟩
    · by_cases hyx : y = x₀
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        exact (hplug h.ctx hp).imp id fun ho => Or.inl ⟨y, v_root, hx₀, hr_eq ▸ ho⟩
      · exact Or.inr (Or.inl ⟨y, v, by rwa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy, hp⟩)
    · exact Or.inr (Or.inr ⟨u, v, hu, hp⟩)
  · rcases hc with ⟨y, v, hy, hp⟩ | ⟨u', v, hu', hp⟩
    · exact Or.inr (Or.inl ⟨y, v, hy, hp⟩)
    · by_cases huu : u' = u₀
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        exact (hplug h.ctx hp).imp id fun ho => Or.inr ⟨u', v_root, hu₀, hr_eq ▸ ho⟩
      · exact Or.inr (Or.inr ⟨u', v, by rwa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu', hp⟩)
theorem write?_preserve_loans {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω') (hnotInShr : h.insideLoanShr = false)
    (hnoShr : ∀ ℓ, w.containsLoanShr ℓ = false) (hnoMut : ∀ ℓ, w.containsLoanMut ℓ = false) :
    (∀ ℓ sn (h' : SymHole), h'.read? Ω' = some (.loanShr ℓ sn) → ∃ h₀ : SymHole, h₀.read? Ω = some (.loanShr ℓ sn)) ∧
    (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ) ∧
    (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ) ∧
    (∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ) := by
  have hrc := cntWrite?_root_replace hread hwrite
  have hread_shr : ∀ ℓ sn (h' : SymHole), h'.read? Ω' = some (.loanShr ℓ sn) → ∃ h₀ : SymHole, h₀.read? Ω = some (.loanShr ℓ sn) := by
    intro ℓ sn h' hr'
    rcases hrc with ⟨x₀, v_root, hh, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, hh, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
    · have hns_c : h.ctx.insideLoanShr = false := by cases h <;> cases hh <;> simpa [SymHole.insideLoanShr] using hnotInShr
      cases h' with
      | localHole y C₂ =>
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
          obtain ⟨C₀, h0⟩ := plug_extract?_loanShr_of_not_in hnoShr h.ctx C₂ v_old hns_c hr'
          exact ⟨.localHole y C₀, by simp [SymHole.read?, hx₀, hr_eq, h0]⟩
        · exact ⟨.localHole y C₂, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr'⟩
      | anonHole u C₂ => exact ⟨.anonHole u C₂, hr'⟩
    · have hns_c : h.ctx.insideLoanShr = false := by cases h <;> cases hh <;> simpa [SymHole.insideLoanShr] using hnotInShr
      cases h' with
      | localHole y C₂ => exact ⟨.localHole y C₂, hr'⟩
      | anonHole u C₂ =>
        by_cases huu : u = u₀
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
          obtain ⟨C₀, h0⟩ := plug_extract?_loanShr_of_not_in hnoShr h.ctx C₂ v_old hns_c hr'
          exact ⟨.anonHole u C₀, by simp [SymHole.read?, hu₀, hr_eq, h0]⟩
        · exact ⟨.anonHole u C₂, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩
  have hread_mut : ∀ ℓ ty' (h' : SymHole), h'.read? Ω' = some (.loanMut ℓ ty') → ∃ h₀ : SymHole, h₀.read? Ω = some (.loanMut ℓ ty') := by
    intro ℓ ty' h' hr'
    rcases hrc with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
    · cases h' with
      | localHole y C₂ =>
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
          obtain ⟨C₀, h0⟩ := plug_extract?_loanMut_of_not_in hnoMut h.ctx C₂ v_old hr'
          exact ⟨.localHole y C₀, by simp [SymHole.read?, hx₀, hr_eq, h0]⟩
        · exact ⟨.localHole y C₂, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr'⟩
      | anonHole u C₂ => exact ⟨.anonHole u C₂, hr'⟩
    · cases h' with
      | localHole y C₂ => exact ⟨.localHole y C₂, hr'⟩
      | anonHole u C₂ =>
        by_cases huu : u = u₀
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
          obtain ⟨C₀, h0⟩ := plug_extract?_loanMut_of_not_in hnoMut h.ctx C₂ v_old hr'
          exact ⟨.anonHole u C₀, by simp [SymHole.read?, hu₀, hr_eq, h0]⟩
        · exact ⟨.anonHole u C₂, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩
  exact ⟨hread_shr, fun ℓ ⟨h', sn, hr'⟩ => let ⟨h₀, h0⟩ := hread_shr ℓ sn h' hr'; ⟨h₀, sn, h0⟩,
    fun ℓ ⟨h', ty', hr'⟩ => let ⟨h₀, h0⟩ := hread_mut ℓ ty' h' hr'; ⟨h₀, ty', h0⟩,
    fun ℓ => by unfold SymState.getStaticLoan?; rw [SymHole.write?_staticLoans_eq hwrite]⟩
theorem plug_pred_rev {P : SymVal → Prop}
    (hbox : ∀ {w}, P (.box w) → P w) (hbm : ∀ {ℓ w}, P (.borrowMut ℓ w) → P w)
    (hls : ∀ {ℓ w}, P (.loanShr ℓ w) → P w)
    (hlst : ∀ {v : SymVal} {fs : List SymVal},
      (v = .tuple fs ∨ (∃ tid vid d, v = .variant tid vid d fs) ∨ (∃ et, v = .array et fs) ∨ (∃ et, v = .slice et fs)) →
      P v → ∃ f ∈ fs, P f)
    (mBox : ∀ {w}, P w → P (.box w)) (mBm : ∀ {ℓ w}, P w → P (.borrowMut ℓ w))
    (mLs : ∀ {ℓ w}, P w → P (.loanShr ℓ w))
    (mTup : ∀ {fs f}, f ∈ fs → P f → P (.tuple fs))
    (mVar : ∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs))
    (mArr : ∀ {et fs f}, f ∈ fs → P f → P (.array et fs))
    (mSlc : ∀ {et fs f}, f ∈ fs → P f → P (.slice et fs))
    {w v_old : SymVal} : ∀ (C : SymValCtx), P (C.plug w) → P w ∨ P (C.plug v_old)
  | .hole, h => Or.inl h
  | .box C, h => (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C (hbox h)).imp_right mBox
  | .borrowMut _ C, h => (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C (hbm h)).imp_right mBm
  | .loanShr _ C, h => (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C (hls h)).imp_right mLs
  | .tuple pre C post, h => by
    obtain ⟨g, hg, hp⟩ := hlst (.inl rfl) h; rcases List.mem_append.mp hg with h1 | h1
    · exact Or.inr (mTup (List.mem_append_left _ h1) hp)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C hp).imp_right (mTup (List.mem_append_right _ (.head _)))
      · exact Or.inr (mTup (List.mem_append_right _ (.tail _ h2)) hp)
  | .variant _ _ _ pre C post, h => by
    obtain ⟨g, hg, hp⟩ := hlst (.inr (.inl ⟨_, _, _, rfl⟩)) h; rcases List.mem_append.mp hg with h1 | h1
    · exact Or.inr (mVar (List.mem_append_left _ h1) hp)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C hp).imp_right (mVar (List.mem_append_right _ (.head _)))
      · exact Or.inr (mVar (List.mem_append_right _ (.tail _ h2)) hp)
  | .array _ pre C post, h => by
    obtain ⟨g, hg, hp⟩ := hlst (.inr (.inr (.inl ⟨_, rfl⟩))) h; rcases List.mem_append.mp hg with h1 | h1
    · exact Or.inr (mArr (List.mem_append_left _ h1) hp)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C hp).imp_right (mArr (List.mem_append_right _ (.head _)))
      · exact Or.inr (mArr (List.mem_append_right _ (.tail _ h2)) hp)
  | .slice _ pre C post, h => by
    obtain ⟨g, hg, hp⟩ := hlst (.inr (.inr (.inr ⟨_, rfl⟩))) h; rcases List.mem_append.mp hg with h1 | h1
    · exact Or.inr (mSlc (List.mem_append_left _ h1) hp)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact (plug_pred_rev hbox hbm hls hlst mBox mBm mLs mTup mVar mArr mSlc C hp).imp_right (mSlc (List.mem_append_right _ (.head _)))
      · exact Or.inr (mSlc (List.mem_append_right _ (.tail _ h2)) hp)
theorem symValContainsBorrowShrLeaf_contains {ℓ : LLBC.Loan} {u : SymVal}
    (hu : symValContainsBorrowShrLeaf ℓ u) : u.containsBorrowShr ℓ = true := by
  induction hu with
  | borrowShr => simp [SymVal.containsBorrowShr]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShr] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hm, ih⟩
theorem symValContainsBorrowShrLeaf_plug_rev {ℓ : LLBC.Loan} {w : SymVal}
    (hno : w.containsBorrowShr ℓ = false) (C : SymValCtx) (v_old : SymVal)
    (h : symValContainsBorrowShrLeaf ℓ (C.plug w)) : symValContainsBorrowShrLeaf ℓ (C.plug v_old) := by
  refine (plug_pred_rev (P := symValContainsBorrowShrLeaf ℓ)
    (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
    (by rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h <;>
          first | (cases h with | tuple hm hp => exact ⟨_, hm, hp⟩) | (cases h with | variant hm hp => exact ⟨_, hm, hp⟩)
                | (cases h with | array hm hp => exact ⟨_, hm, hp⟩) | (cases h with | slice hm hp => exact ⟨_, hm, hp⟩))
    (fun h => .box h) (fun h => .borrowMut h) (fun h => .loanShr h)
    (fun hm hp => .tuple hm hp) (fun hm hp => .variant hm hp)
    (fun hm hp => .array hm hp) (fun hm hp => .slice hm hp) C h).resolve_left ?_
  exact fun hw => absurd (symValContainsBorrowShrLeaf_contains hw) (by simp [hno])
theorem containsBorrowRes_plug_rev {ℓ : LLBC.Loan} {w : SymVal}
    (hno : w.containsBorrowRes ℓ = false) (C : SymValCtx) (v_old : SymVal)
    (h : (C.plug w).containsBorrowRes ℓ = true) : (C.plug v_old).containsBorrowRes ℓ = true := by
  rw [← mem_resBorrowsInVal_iff, mem_resBorrowsInVal_plug] at h ⊢
  exact h.imp id fun hw => by rw [mem_resBorrowsInVal_iff, hno] at hw; cases hw
theorem write?_shrLeaf_and_res_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hnoBorShr : ∀ ℓ, w.containsBorrowShr ℓ = false) (hnoBorRes : ∀ ℓ, w.containsBorrowRes ℓ = false) :
    (∀ ℓ, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
        (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v)) ∧
    (∀ ℓ, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
        (∃ u v, Ω'.getAnon? u = some v ∧ v.containsBorrowRes ℓ = true)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowRes ℓ = true)) := by
  refine ⟨fun ℓ hc => ?_, fun ℓ hc => ?_⟩
  · rcases write?_hole_sym_rev hread hwrite (symValContainsBorrowShrLeaf ℓ)
      (fun C hC => Or.inr (symValContainsBorrowShrLeaf_plug_rev (hnoBorShr ℓ) C v_old hC)) hc with hw | h0
    · exact absurd (symValContainsBorrowShrLeaf_contains hw) (by simp [hnoBorShr ℓ])
    · exact h0
  · rcases write?_hole_sym_rev hread hwrite (fun u => u.containsBorrowRes ℓ = true)
      (fun C hC => Or.inr (containsBorrowRes_plug_rev (hnoBorRes ℓ) C v_old hC)) hc with hw | h0
    · rw [hnoBorRes ℓ] at hw; cases hw
    · exact h0
theorem symValContainsBorrowShrTy_plug_rev {ℓ : LLBC.Loan} {ty_b : SymTy} {w : SymVal}
    (hno : ¬ symValContainsBorrowShrTy ℓ ty_b w) (C : SymValCtx) (v_old : SymVal)
    (h : symValContainsBorrowShrTy ℓ ty_b (C.plug w)) : symValContainsBorrowShrTy ℓ ty_b (C.plug v_old) :=
  (plug_pred_rev (P := symValContainsBorrowShrTy ℓ ty_b)
    (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
    (by rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h <;>
          first | (cases h with | tuple hm hp => exact ⟨_, hm, hp⟩) | (cases h with | variant hm hp => exact ⟨_, hm, hp⟩)
                | (cases h with | array hm hp => exact ⟨_, hm, hp⟩) | (cases h with | slice hm hp => exact ⟨_, hm, hp⟩))
    (fun h => .box h) (fun h => .borrowMut h) (fun h => .loanShr h)
    (fun hm hp => .tuple hm hp) (fun hm hp => .variant hm hp)
    (fun hm hp => .array hm hp) (fun hm hp => .slice hm hp) C h).resolve_left hno
theorem symValContainsBorrowShrTy_plug_fwd {ℓ : LLBC.Loan} {ty_b : SymTy} (v : SymVal) :
    symValContainsBorrowShrTy ℓ ty_b v → ∀ C : SymValCtx, symValContainsBorrowShrTy ℓ ty_b (C.plug v) := by
  intro hv C; induction C with
  | hole => exact hv | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih | loanShr _ _ ih => exact .loanShr ih
  | tuple _ _ _ ih => exact .tuple (List.mem_append_right _ (.head _)) ih
  | variant _ _ _ _ _ _ ih => exact .variant (List.mem_append_right _ (.head _)) ih
  | array _ _ _ _ ih => exact .array (List.mem_append_right _ (.head _)) ih
  | slice _ _ _ _ ih => exact .slice (List.mem_append_right _ (.head _)) ih
theorem symValContainsBorrowResTy_plug_rev {ℓ : LLBC.Loan} {ty_b : SymTy} {w : SymVal}
    (hno : ¬ symValContainsBorrowResTy ℓ ty_b w) (C : SymValCtx) (v_old : SymVal)
    (h : symValContainsBorrowResTy ℓ ty_b (C.plug w)) : symValContainsBorrowResTy ℓ ty_b (C.plug v_old) :=
  (plug_pred_rev (P := symValContainsBorrowResTy ℓ ty_b)
    (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
    (by rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h <;>
          first | (cases h with | tuple hm hp => exact ⟨_, hm, hp⟩) | (cases h with | variant hm hp => exact ⟨_, hm, hp⟩)
                | (cases h with | array hm hp => exact ⟨_, hm, hp⟩) | (cases h with | slice hm hp => exact ⟨_, hm, hp⟩))
    (fun h => .box h) (fun h => .borrowMut h) (fun h => .loanShr h)
    (fun hm hp => .tuple hm hp) (fun hm hp => .variant hm hp)
    (fun hm hp => .array hm hp) (fun hm hp => .slice hm hp) C h).resolve_left hno
theorem write?_shrTy_and_resTy_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hnoBorShr : ∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b w)
    (hnoBorRes : ∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b w) :
    (∀ ℓ ty_b, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
        (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v)) ∧
    (∀ ℓ ty_b, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
        (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) := by
  refine ⟨fun ℓ ty_b hc => ?_, fun ℓ ty_b hc => ?_⟩
  · rcases write?_hole_sym_rev hread hwrite (symValContainsBorrowShrTy ℓ ty_b)
      (fun C hC => Or.inr (symValContainsBorrowShrTy_plug_rev (hnoBorShr ℓ ty_b) C v_old hC)) hc with hw | h0
    · exact absurd hw (hnoBorShr ℓ ty_b)
    · exact h0
  · rcases write?_hole_sym_rev hread hwrite (symValContainsBorrowResTy ℓ ty_b)
      (fun C hC => Or.inr (symValContainsBorrowResTy_plug_rev (hnoBorRes ℓ ty_b) C v_old hC)) hc with hw | h0
    · exact absurd hw (hnoBorRes ℓ ty_b)
    · exact h0
theorem valLoanMutCompat_plug_fwd {ℓ : LLBC.Loan} {τ₂ : SymTy} {w_v v_v : SymVal}
    (hw : valLoanMutCompat ℓ τ₂ w_v = true) :
    ∀ C : SymValCtx, valLoanMutCompat ℓ τ₂ (C.plug v_v) = true → valLoanMutCompat ℓ τ₂ (C.plug w_v) = true
  | .hole, _ => hw
  | .box C, h | .borrowMut _ C, h | .loanShr _ C, h => by
    simp only [SymValCtx.plug, valLoanMutCompat] at h ⊢; exact valLoanMutCompat_plug_fwd hw C h
  | .tuple pre C post, h | .variant _ _ _ pre C post, h | .array _ pre C post, h | .slice _ pre C post, h => by
    simp only [SymValCtx.plug, valLoanMutCompat] at h ⊢
    suffices hl : ∀ p : List SymVal,
        valListLoanMutCompat ℓ τ₂ (p ++ C.plug v_v :: post) = true →
        valListLoanMutCompat ℓ τ₂ (p ++ C.plug w_v :: post) = true from hl pre h
    intro p; induction p with
    | nil =>
      simp only [List.nil_append, valListLoanMutCompat, Bool.and_eq_true]
      exact fun ⟨hm, ht⟩ => ⟨valLoanMutCompat_plug_fwd hw C hm, ht⟩
    | cons _ _ ih =>
      simp only [List.cons_append, valListLoanMutCompat, Bool.and_eq_true]
      exact fun ⟨hg, ht⟩ => ⟨hg, ih ht⟩
theorem write?_loanMutEraseTyCompat_fwd {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hw : ∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ w = true) (ℓ : LLBC.Loan) (τ₂ : SymTy) :
    loanMutEraseTyCompat Ω ℓ τ₂ = true → loanMutEraseTyCompat Ω' ℓ τ₂ = true := by
  intro hc; simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc ⊢
  rw [SymHole.write?_abs_eq hwrite]
  rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
  · refine ⟨⟨fun ⟨y, s⟩ hm => ?_, hc.1.2⟩, hc.2⟩
    have hy := ((Ω.setLocal x₀ (.live (h.ctx.plug w))).getLocal?_eq_some_iff_mem_toList y s).mpr hm
    by_cases hyx : y = x₀
    · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
      exact valLoanMutCompat_plug_fwd (hw ℓ τ₂) h.ctx
        (hr_eq ▸ hc.1.1 (y, .live v_root) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live v_root)).mp hx₀))
    · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
      exact hc.1.1 (y, s) ((Ω.getLocal?_eq_some_iff_mem_toList y s).mp hy)
  · refine ⟨⟨hc.1.1, fun ⟨u', w'⟩ hm => ?_⟩, hc.2⟩
    have hu := ((Ω.setAnon u₀ (h.ctx.plug w)).getAnon?_eq_some_iff_mem_toList u' w').mpr hm
    by_cases huu : u' = u₀
    · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
      exact valLoanMutCompat_plug_fwd (hw ℓ τ₂) h.ctx
        (hr_eq ▸ hc.1.2 (u', v_root) ((Ω.getAnon?_eq_some_iff_mem_toList u' v_root).mp hu₀))
    · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
      exact hc.1.2 (u', w') ((Ω.getAnon?_eq_some_iff_mem_toList u' w').mp hu)
private theorem count_le_flatMap_of_mem {α : Type _} (f : α → List LLBC.Loan) {x : α} {xs : List α}
    (hm : x ∈ xs) (ℓ : LLBC.Loan) : (f x).count ℓ ≤ (xs.flatMap f).count ℓ := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hm with rfl | htl; · omega
    · have := ih htl; omega
private theorem two_ne_mem_count_flatMap_le {α : Type _} (f : α → List LLBC.Loan) {x y : α} {xs : List α}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) (ℓ : LLBC.Loan) :
    (f x).count ℓ + (f y).count ℓ ≤ (xs.flatMap f).count ℓ := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hx with rfl | hxz
    · rcases List.mem_cons.mp hy with rfl | hyz
      · exact absurd rfl hne
      · have := count_le_flatMap_of_mem f hyz ℓ; omega
    · rcases List.mem_cons.mp hy with rfl | hyz
      · have := count_le_flatMap_of_mem f hxz ℓ; omega
      · have := ih hxz hyz; omega
theorem uniqueLoanDefs_two_holes_false {Ω : SymState} (hu : Ω.UniqueLoanDefs) {ℓ : LLBC.Loan}
    {h₁ h₂ : SymHole} {sn₁ sn₂ : SymVal}
    (hr₁ : h₁.read? Ω = some (.loanShr ℓ sn₁)) (hr₂ : h₂.read? Ω = some (.loanShr ℓ sn₂))
    (hdisj : (∀ x C₁ C₂, h₁ = .localHole x C₁ → h₂ = .localHole x C₂ → False) ∧
      (∀ u C₁ C₂, h₁ = .anonHole u C₁ → h₂ = .anonHole u C₂ → False)) : False := by
  have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hu ℓ
  have hc := SymState.count_allLoanDefs_eq Ω ℓ
  simp only [SymState.AtMostOneLoanDef] at hat
  have hpos : ∀ {w : SymVal} {C : SymValCtx} {sn : SymVal},
      C.extract? w = some (.loanShr ℓ sn) → 0 < (shrLoansInVal w).count ℓ := fun hex => by
    rw [List.count_pos_iff, mem_shrLoansInVal_iff]
    obtain rfl := SymValCtx.extract?_eq_some_iff.mp hex; exact plug_containsLoanShr_true _
  cases h₁ with
  | localHole x₁ C₁ =>
    simp only [SymHole.read?] at hr₁; cases hx₁ : Ω.getLocal? x₁ <;> simp [hx₁] at hr₁
    rename_i sl₁; cases sl₁ <;> simp at hr₁; rename_i v₁
    have hm₁ := (Ω.getLocal?_eq_some_iff_mem_toList x₁ (.live v₁)).mp hx₁
    cases h₂ with
    | localHole x₂ C₂ =>
      have hne : x₁ ≠ x₂ := fun h => hdisj.1 x₁ C₁ C₂ rfl (h ▸ rfl)
      simp only [SymHole.read?] at hr₂; cases hx₂ : Ω.getLocal? x₂ <;> simp [hx₂] at hr₂
      rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
      have hm₂ := (Ω.getLocal?_eq_some_iff_mem_toList x₂ (.live v₂)).mp hx₂
      have htwo := two_ne_mem_count_flatMap_le (fun p : LocalId × LocalSlot => p.2.shrLoans)
        hm₁ hm₂ (fun h => hne (Prod.mk.inj h).1) ℓ
      have hs₁ : (LocalSlot.live v₁).shrLoans = shrLoansInVal v₁ := rfl
      have hs₂ : (LocalSlot.live v₂).shrLoans = shrLoansInVal v₂ := rfl
      dsimp only at htwo; rw [hs₁, hs₂] at htwo
      have _ := hpos hr₁; have _ := hpos hr₂; omega
    | anonHole u₂ C₂ =>
      simp only [SymHole.read?] at hr₂; cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i v₂
      have h1 := count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans) hm₁ ℓ
      have h2 := count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2)
        ((Ω.getAnon?_eq_some_iff_mem_toList u₂ v₂).mp hu₂) ℓ
      have hs₁ : (LocalSlot.live v₁).shrLoans = shrLoansInVal v₁ := rfl
      dsimp only at h1 h2; rw [hs₁] at h1
      have _ := hpos hr₁; have _ := hpos hr₂; omega
  | anonHole u₁ C₁ =>
    simp only [SymHole.read?] at hr₁; cases hu₁ : Ω.getAnon? u₁ <;> simp [hu₁] at hr₁; rename_i v₁
    have hm₁ := (Ω.getAnon?_eq_some_iff_mem_toList u₁ v₁).mp hu₁
    cases h₂ with
    | localHole x₂ C₂ =>
      simp only [SymHole.read?] at hr₂; cases hx₂ : Ω.getLocal? x₂ <;> simp [hx₂] at hr₂
      rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
      have h1 := count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2) hm₁ ℓ
      have h2 := count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans)
        ((Ω.getLocal?_eq_some_iff_mem_toList x₂ (.live v₂)).mp hx₂) ℓ
      have hs₂ : (LocalSlot.live v₂).shrLoans = shrLoansInVal v₂ := rfl
      dsimp only at h1 h2; rw [hs₂] at h2
      have _ := hpos hr₁; have _ := hpos hr₂; omega
    | anonHole u₂ C₂ =>
      have hne : u₁ ≠ u₂ := fun h => hdisj.2 u₁ C₁ C₂ rfl (h ▸ rfl)
      simp only [SymHole.read?] at hr₂; cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i v₂
      have hm₂ := (Ω.getAnon?_eq_some_iff_mem_toList u₂ v₂).mp hu₂
      have htwo := two_ne_mem_count_flatMap_le (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2)
        hm₁ hm₂ (fun h => hne (Prod.mk.inj h).1) ℓ
      dsimp only at htwo
      have _ := hpos hr₁; have _ := hpos hr₂; omega
theorem mem_shrBorrowsInVal_iff (ℓ : LLBC.Loan) (v : SymVal) :
    ℓ ∈ shrBorrowsInVal v ↔ v.containsBorrowShr ℓ = true := by
  induction v using SymVal.ind with
  | borrowShr ℓ' ty =>
    have h1 := mem_shrOrResBorrowsInVal_iff ℓ (.borrowShr ℓ' ty)
    have h2 := mem_resBorrowsInVal_iff ℓ (.borrowShr ℓ' ty)
    simp only [SymVal.containsBorrowRes] at h2
    exact ⟨fun h => by simpa [SymVal.containsBorrowShrRes, SymVal.containsBorrowShr] using h1.mp (Or.inl h),
      fun h => ((h1.mpr (by simpa [SymVal.containsBorrowShrRes, SymVal.containsBorrowShr] using h)).elim
        id (fun hr => absurd (h2.mp hr) (by decide)))⟩
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [shrBorrowsInVal, SymVal.containsBorrowShr, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [shrBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsBorrowShr, List.mem_flatMap, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [shrBorrowsInVal, collectInVal, SymVal.containsBorrowShr]
theorem symVal_containsBorrowShrRes_of_containsBorrowShr {ℓ : LLBC.Loan} {v : SymVal}
    (h : v.containsBorrowShr ℓ = true) : v.containsBorrowShrRes ℓ = true :=
  (mem_shrOrResBorrowsInVal_iff ℓ v).mp (Or.inl ((mem_shrBorrowsInVal_iff ℓ v).mpr h))
theorem symVal_containsBorrowShrRes_of_containsBorrowRes {ℓ : LLBC.Loan} {v : SymVal}
    (h : v.containsBorrowRes ℓ = true) : v.containsBorrowShrRes ℓ = true :=
  (mem_shrOrResBorrowsInVal_iff ℓ v).mp (Or.inr ((mem_resBorrowsInVal_iff ℓ v).mpr h))
theorem symVal_containsLoan_iff_parts (ℓ : LLBC.Loan) (v : SymVal) :
    v.containsLoan ℓ = true ↔
      v.containsLoanMut ℓ = true ∨ v.containsLoanShr ℓ = true ∨
      v.containsBorrowMut ℓ = true ∨ v.containsBorrowShrRes ℓ = true := by
  induction v using SymVal.ind with
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, beq_iff_eq]
  | loanShr _ _ ih | borrowMut _ _ ih =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, Bool.or_eq_true, ih]
    constructor <;> intro h
    · first
      | (rcases h with h1 | (h2 | h3 | h4 | h5)
         · exact Or.inr (Or.inl (Or.inl h1))
         · exact Or.inl h2
         · exact Or.inr (Or.inl (Or.inr h3))
         · exact Or.inr (Or.inr (Or.inl h4))
         · exact Or.inr (Or.inr (Or.inr h5)))
      | (rcases h with h1 | (h2 | h3 | h4 | h5)
         · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
         · exact Or.inl h2
         · exact Or.inr (Or.inl h3)
         · exact Or.inr (Or.inr (Or.inl (Or.inr h4)))
         · exact Or.inr (Or.inr (Or.inr h5)))
    · first
      | (rcases h with h1 | (h2 | h2) | h3 | h4
         · exact Or.inr (Or.inl h1)
         · exact Or.inl h2
         · exact Or.inr (Or.inr (Or.inl h2))
         · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
         · exact Or.inr (Or.inr (Or.inr (Or.inr h4))))
      | (rcases h with h1 | h2 | (h3 | h3) | h4
         · exact Or.inr (Or.inl h1)
         · exact Or.inr (Or.inr (Or.inl h2))
         · exact Or.inl h3
         · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
         · exact Or.inr (Or.inr (Or.inr (Or.inr h4))))
  | box _ ih =>
    simpa [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    constructor
    · rintro ⟨f, hf, hfc⟩
      rcases (ih f hf).mp hfc with h | h | h | h
      · exact Or.inl ⟨f, hf, h⟩
      · exact Or.inr (Or.inl ⟨f, hf, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨f, hf, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨f, hf, h⟩))
    · rintro (⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩)
      · exact ⟨f, hf, (ih f hf).mpr (Or.inl h)⟩
      · exact ⟨f, hf, (ih f hf).mpr (Or.inr (Or.inl h))⟩
      · exact ⟨f, hf, (ih f hf).mpr (Or.inr (Or.inr (Or.inl h)))⟩
      · exact ⟨f, hf, (ih f hf).mpr (Or.inr (Or.inr (Or.inr h)))⟩
  | _ =>
    simp [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes]
theorem toAbs_counts_implies {opaqueAdts : List TypeDeclId} {v : SymVal} {As : List RegionAbs}
    (hto : ToAbs krate opaqueAdts v As) :
    (∀ ℓ, symValContainsBorrowShrLeaf ℓ v → ∃ A ∈ As, ∃ e ∈ A.entries,
      match e with | .borrowShr ℓ' _ => ℓ = ℓ' | .borrowMut _ w | .loanShr _ w => symValContainsBorrowShrLeaf ℓ w | _ => False) ∧
    (∀ ℓ, (∃ A ∈ As, ∃ e ∈ A.entries, e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) ∧
    (∀ ℓ, (∃ A ∈ As, ∃ e ∈ A.entries, e.containsLoan ℓ = true) → v.containsLoan ℓ = true) ∧
    (∀ ℓ ty', v.hasNoLoans = true → ¬ (∃ A ∈ As, ∃ e ∈ A.entries, e = .loanMut ℓ ty' ∨
      (∃ w, e = .borrowMut ℓ w ∧ SymValHasLoanMutAt ℓ ty' w) ∨
      (∃ w, e = .loanShr ℓ w ∧ SymValHasLoanMutAt ℓ ty' w))) := by
  have hc := ToAbs.counts hto
  have hleaf_mem_sb : ∀ {ℓ u}, symValContainsBorrowShrLeaf ℓ u → ℓ ∈ shrBorrowsInVal u :=
    fun hu => (mem_shrBorrowsInVal_iff _ _).mpr (symValContainsBorrowShrLeaf_contains hu)
  have hcontains_to_leaf : ∀ {ℓ} (w : SymVal), w.containsBorrowShr ℓ = true → symValContainsBorrowShrLeaf ℓ w := by
    intro ℓ w hw; induction w using SymVal.ind with
    | borrowShr _ _ => simp [SymVal.containsBorrowShr] at hw; subst hw; exact .borrowShr
    | box _ ih => exact .box (ih (by simpa [SymVal.containsBorrowShr] using hw))
    | borrowMut _ _ ih => exact .borrowMut (ih (by simpa [SymVal.containsBorrowShr] using hw))
    | loanShr _ _ ih => exact .loanShr (ih (by simpa [SymVal.containsBorrowShr] using hw))
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hw
      rcases hw with ⟨f, hf, hfc⟩
      first | exact .tuple hf (ih f hf hfc) | exact .variant hf (ih f hf hfc)
            | exact .array hf (ih f hf hfc) | exact .slice hf (ih f hf hfc)
    | _ => simp [SymVal.containsBorrowShr] at hw
  have hmem_sb_leaf : ∀ {ℓ e}, ℓ ∈ shrBorrowsInAbsEntry e →
      match e with | .borrowShr ℓ' _ => ℓ = ℓ' | .borrowMut _ w | .loanShr _ w => symValContainsBorrowShrLeaf ℓ w | _ => False := fun {ℓ e} he => by
    cases e with
    | borrowShr ℓ' _ => simp only [shrBorrowsInAbsEntry, List.mem_singleton] at he; exact he
    | borrowMut _ w | loanShr _ w =>
      exact hcontains_to_leaf w ((mem_shrBorrowsInVal_iff _ _).mp (by simpa [shrBorrowsInAbsEntry] using he))
    | _ => simp [shrBorrowsInAbsEntry] at he
  have hmut_mem : ∀ {ℓ ty' u}, SymValHasLoanMutAt ℓ ty' u → ℓ ∈ mutLoansInVal u := fun hu => by
    rw [mem_mutLoansInVal_iff]
    induction hu with
    | loanMut => simp [SymVal.containsLoanMut]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsLoanMut] using ih
    | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
      simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hm, ih⟩
  refine ⟨fun ℓ hb => ?_, fun ℓ ⟨A, hA, e, he, hlr⟩ => ?_, fun ℓ ⟨A, hA, e, he, hl⟩ => ?_, fun ℓ ty' hnl ⟨A, hA, e, he, hm⟩ => ?_⟩
  · obtain ⟨A, hA, hmemA⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp (by rw [hc.2.2.2.1, List.count_pos_iff]; exact hleaf_mem_sb hb))
    obtain ⟨e, he, hmeme⟩ := List.mem_flatMap.mp hmemA
    exact ⟨A, hA, e, he, hmem_sb_leaf hmeme⟩
  · rcases hlr with hs | hbr
    · exact Or.inl ((mem_shrLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp
        (by rw [← hc.2.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, (mem_shrLoansInAbsEntry_iff ℓ e).mpr hs⟩⟩)))
    · rcases (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mpr hbr with hs' | hr'
      · exact Or.inr (symVal_containsBorrowShrRes_of_containsBorrowShr ((mem_shrBorrowsInVal_iff ℓ v).mp
          (List.count_pos_iff.mp (by rw [← hc.2.2.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, hs'⟩⟩))))
      · exact Or.inr (symVal_containsBorrowShrRes_of_containsBorrowRes ((mem_resBorrowsInVal_iff ℓ v).mp
          (List.count_pos_iff.mp (by rw [← hc.2.2.2.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, hr'⟩⟩))))
  · have h1 : e.containsLoanMut ℓ = true ∨ e.containsLoanShr ℓ = true ∨ e.containsBorrowMut ℓ = true ∨ e.containsBorrowShrRes ℓ = true := by
      cases e with
      | loanMut _ _ | borrowShr _ _ =>
        simp_all [AbsProjEntry.containsLoan, AbsProjEntry.containsLoanMut, AbsProjEntry.containsLoanShr,
          AbsProjEntry.containsBorrowMut, AbsProjEntry.containsBorrowShrRes]
      | borrowMut ℓ' val =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hl
        rcases hl with rfl | hcl
        · exact Or.inr (Or.inr (Or.inl (by simp [AbsProjEntry.containsBorrowMut])))
        · rcases (symVal_containsLoan_iff_parts ℓ val).mp hcl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl (by simp [AbsProjEntry.containsBorrowMut, h])))
          · exact Or.inr (Or.inr (Or.inr h))
      | loanShr ℓ' snap =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hl
        rcases hl with rfl | hcl
        · exact Or.inr (Or.inl (by simp [AbsProjEntry.containsLoanShr]))
        · rcases (symVal_containsLoan_iff_parts ℓ snap).mp hcl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simp [AbsProjEntry.containsLoanShr, h]))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      | _ => simp [AbsProjEntry.containsLoan] at hl
    rw [symVal_containsLoan_iff_parts]
    rcases h1 with hm | hs | hb | hbr
    · exact Or.inl ((mem_mutLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp
        (by rw [← hc.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, (mem_mutLoansInAbsEntry_iff ℓ e).mpr hm⟩⟩)))
    · exact Or.inr (Or.inl ((mem_shrLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp
        (by rw [← hc.2.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, (mem_shrLoansInAbsEntry_iff ℓ e).mpr hs⟩⟩))))
    · exact Or.inr (Or.inr (Or.inl ((mem_mutBorrowsInVal_iff ℓ v).mp (List.count_pos_iff.mp
        (by rw [← hc.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, (mem_mutBorrowsInAbsEntry_iff ℓ e).mpr hb⟩⟩)))))
    · rcases (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mpr hbr with hs' | hr'
      · exact Or.inr (Or.inr (Or.inr (symVal_containsBorrowShrRes_of_containsBorrowShr ((mem_shrBorrowsInVal_iff ℓ v).mp
          (List.count_pos_iff.mp (by rw [← hc.2.2.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, hs'⟩⟩))))))
      · exact Or.inr (Or.inr (Or.inr (symVal_containsBorrowShrRes_of_containsBorrowRes ((mem_resBorrowsInVal_iff ℓ v).mp
          (List.count_pos_iff.mp (by rw [← hc.2.2.2.2.1, List.count_pos_iff, List.mem_flatMap]; exact ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, hr'⟩⟩))))))
  · have haux_m : ∀ w : SymVal, w.containsLoanMut ℓ = true → w.hasLoans = true := by
      intro w; induction w using SymVal.ind with
      | loanMut _ _ => intro _; simp [SymVal.hasLoans]
      | loanShr _ _ _ => intro _; simp [SymVal.hasLoans]
      | box _ ih | borrowMut _ _ ih =>
        intro hc'; simpa [SymVal.hasLoans] using ih (by simpa [SymVal.containsLoanMut] using hc')
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro hc'; simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc'
        rcases hc' with ⟨f, hf, hfc⟩
        simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, ih f hf hfc⟩
      | _ => intro hc'; simp [SymVal.containsLoanMut] at hc'
    have hno_m : v.containsLoanMut ℓ = false :=
      Bool.eq_false_iff.mpr fun hcm => by simp [SymVal.hasNoLoans, haux_m v hcm] at hnl
    have hmem_m : ℓ ∈ As.flatMap mutLoansInAbs := List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, (mem_mutLoansInAbsEntry_iff ℓ e).mpr (by
      rcases hm with rfl | ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
      · simp [AbsProjEntry.containsLoanMut]
      · simp [AbsProjEntry.containsLoanMut, (mem_mutLoansInVal_iff ℓ w).mp (hmut_mem hw)]
      · simp [AbsProjEntry.containsLoanMut, (mem_mutLoansInVal_iff ℓ w).mp (hmut_mem hw)])⟩⟩
    have hc1 := hc.1 ℓ; have hpos := List.count_pos_iff.mpr hmem_m
    rw [hc1, List.count_pos_iff, mem_mutLoansInVal_iff, hno_m] at hpos; cases hpos
theorem symValHasNoSymB_valSymBShrFracSum_zero (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, v.hasNoSymB = true → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 := by
  intro v; induction v using SymVal.ind with
  | loanShr ℓ snap ih =>
    intro h; rw [valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih (by simpa [SymVal.hasNoSymB] using h)
  | box _ ih | borrowMut _ _ ih =>
    intro h; rw [valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [valSymBShrFracSum.eq_def]; have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
    suffices hl : ∀ xs : List SymVal, (∀ f ∈ xs, f.hasNoSymB = true → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys f = 0) →
        (∀ f ∈ xs, f.hasNoSymB = true) → valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys xs = 0 from hl fs ih hm
    intro xs hxs hpx; induction xs with
    | nil => rw [valSymBShrFracSumList.eq_def]
    | cons x xs' ihl =>
      rw [valSymBShrFracSumList.eq_def]; dsimp only
      rw [hxs x (.head _) (hpx x (.head _)),
          ihl (fun g hg => hxs g (.tail _ hg)) (fun g hg => hpx g (.tail _ hg)), Rat.add_zero]
  | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
  | _ => intro _; rw [valSymBShrFracSum.eq_def]
theorem absEntrySymBShrFracVal_eq_zero_of_hasNoSymB (owns : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (e : AbsProjEntry) (f : AbsEntryFrac)
    (h : ∀ w, (∃ ℓ, e = .borrowMut ℓ w ∨ e = .loanShr ℓ w) → w.hasNoSymB = true) :
    absEntrySymBShrFracVal owns Γ_symB L₀ ℓ_p e f = 0 := by
  cases e with
  | borrowMut ℓ w =>
    have hw := h w ⟨ℓ, Or.inl rfl⟩; cases f <;> try rfl
    cases w <;> first | rfl | exact symValHasNoSymB_valSymBShrFracSum_zero owns Γ_symB L₀ ℓ_p _ hw
  | loanShr ℓ w =>
    have hw := h w ⟨ℓ, Or.inr rfl⟩; cases f <;> try rfl
    dsimp only [absEntrySymBShrFracVal]; split; rfl; exact symValHasNoSymB_valSymBShrFracSum_zero owns Γ_symB L₀ ℓ_p w hw
  | _ => cases f <;> rfl
private theorem hasNoSymB_false_exists_containsSymB :
    ∀ w : SymVal, w.hasNoSymB = false → ∃ σ, w.containsSymB σ = true := by
  intro w; induction w using SymVal.ind with
  | symB σ _ => intro _; exact ⟨σ, by simp [SymVal.containsSymB]⟩
  | box _ ihw | borrowMut _ _ ihw | loanShr _ _ ihw =>
    intro hc'; obtain ⟨σ, hσ⟩ := ihw (by simpa [SymVal.hasNoSymB] using hc')
    exact ⟨σ, by simpa [SymVal.containsSymB] using hσ⟩
  | tuple fs ihw | variant _ _ _ fs ihw | array _ fs ihw | slice _ fs ihw =>
    intro hc'
    simp only [SymVal.hasNoSymB, Bool.not_eq_false', List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc'
    obtain ⟨x, hx, hxc⟩ := hc'; obtain ⟨σ, hσ⟩ := ihw x hx (by simpa using hxc)
    exact ⟨σ, by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨x, hx, hσ⟩⟩
  | _ => intro hc'; simp [SymVal.hasNoSymB] at hc'
theorem symVal_hasNoSymB_absEntries_zero {krate : Crate} {opaqueAdts : List TypeDeclId}
    (owns : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
    {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As) (hnsb : v.hasNoSymB = true) :
    absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_p (As.flatMap RegionAbs.entries) = 0 ∧
    ∀ fs, absEntriesSymBShrFracSum owns Γ_symB L₀ (As.flatMap RegionAbs.entries) fs ℓ_p = 0 := by
  have hno := ovs_toAbs_noSymB_entries hto hnsb
  refine ⟨by
    unfold absProjBorrowsShrFracSum
    suffices hl : ∀ es : List AbsProjEntry, (∀ e ∈ es, ∀ σ, ovsAbsEntryContainsSymB e σ = false) →
        (es.map fun e => match e with
          | .projBorrows σ _ R => match Γ_symB.get? σ with
            | some entry => typedValShrFracSum krate L₀ R entry.fracMap ℓ_p entry.valSym entry.origTy + symBInnerFracSum krate L₀ R ℓ_p entry
            | none => 0
          | _ => 0).sum = 0 from hl _ hno
    intro es hes; induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih fun g hg => hes g (.tail _ hg), Rat.add_zero]
      cases e with | projBorrows σ _ R => have := hes _ (.head _) σ; simp [ovsAbsEntryContainsSymB] at this | _ => rfl,
    fun fs => by
    suffices hl : ∀ (es : List AbsProjEntry) (fs' : List AbsEntryFrac),
        (∀ e ∈ es, ∀ σ, ovsAbsEntryContainsSymB e σ = false) → absEntriesSymBShrFracSum owns Γ_symB L₀ es fs' ℓ_p = 0 from hl _ fs hno
    intro es; induction es with
    | nil => intro fs' _; cases fs' <;> simp [absEntriesSymBShrFracSum]
    | cons e es ih =>
      intro fs' hes; cases fs' with
      | nil => simp [absEntriesSymBShrFracSum]
      | cons f fs' =>
        rw [absEntriesSymBShrFracSum_cons, ih fs' fun g hg => hes g (.tail _ hg), Rat.add_zero]
        refine absEntrySymBShrFracVal_eq_zero_of_hasNoSymB owns Γ_symB L₀ ℓ_p e f fun w ⟨ℓ, heq⟩ => ?_
        cases hc' : w.hasNoSymB with
        | true => rfl
        | false =>
          obtain ⟨σ, hσ⟩ := hasNoSymB_false_exists_containsSymB w hc'
          have := hes _ (.head _) σ; rcases heq with rfl | rfl <;> simp [ovsAbsEntryContainsSymB, hσ] at this⟩
mutual
  theorem SymBInnerCoherent_congr {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv ctx} (P_sym : SymId → Prop)
      (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
        (∀ s, w.containsSym s = true → P_sym s) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals₁ w τ_in a_in →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals₂ w τ_in a_in) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        (∀ s, snap.containsPlainSym s = true → P_sym s) →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ vals₁ snap v_sym τ →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ vals₂ snap v_sym τ
    | .none, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in F_in sub _ _ _, _, τ, hp, hc => by
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases hs : ovsStripPatternsCore τ <;> simp only [hs] at hc ⊢ <;> try trivial
      rename_i _ innerTy rk; cases rk <;> dsimp only at hc ⊢ <;> try trivial
      obtain ⟨⟨a_in, ha⟩, hsub⟩ := hc
      exact ⟨⟨a_in, hev v_in innerTy a_in (fun s hs' => hp s (by rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]; exact Or.inl hs')) ha⟩,
        SymBInnerCoherent_congr P_sym hev sub v_in innerTy (fun s hs' => hp s (by rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]; exact Or.inr hs')) hsub⟩
    | .fields ss, v_sym, τ, hp, hc => by
      have hp_ss : ∀ s ∈ ss, ∀ sym_i, s.containsPlainSym sym_i = true → P_sym sym_i := fun s hs sym_i hcs =>
        hp sym_i (by rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true]; exact ⟨⟨s, hs⟩, List.mem_attach _ _, hcs⟩)
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases v_sym <;> cases hs : ovsStripPatternsCore τ <;> simp only [hs] at hc ⊢ <;> try trivial
      · split at hc
        · rename_i hcond; simp only [hcond, ↓reduceIte]; exact SymBInnerCoherentList_congr P_sym hev ss _ _ hp_ss hc
        · rename_i hcond; simp only [hcond]; trivial
      · cases hst : structFieldSymTys? krate _ _ _ _ _ <;> simp only [hst] at hc ⊢
        split at hc
        · rename_i hcond; simp only [hcond, ↓reduceIte]; exact SymBInnerCoherentList_congr P_sym hev ss _ _ hp_ss hc
        · rename_i hcond; simp only [hcond]; trivial
      · split at hc
        · rename_i hid; simp only [hid, ↓reduceIte]
          cases hev' : enumVariantFieldSymTys? krate _ _ _ _ _ _ _ <;> simp only [hev'] at hc ⊢
          split at hc
          · rename_i hcond; simp only [hcond, ↓reduceIte]; exact SymBInnerCoherentList_congr P_sym hev ss _ _ hp_ss hc
          · rename_i hcond; simp only [hcond]; trivial
        · rename_i hid; simp only [hid]; trivial
      · split at hc
        · rename_i hcond; simp only [hcond, ↓reduceIte]; exact SymBInnerCoherentList_congr P_sym hev ss _ _ hp_ss hc
        · rename_i hcond; simp only [hcond]; trivial
      · split at hc
        · rename_i hcond; simp only [hcond, ↓reduceIte]; exact SymBInnerCoherentList_congr P_sym hev ss _ _ hp_ss hc
        · rename_i hcond; simp only [hcond]; trivial
      · split at hc
        · rename_i hcond; simp only [hcond, ↓reduceIte]; exact SymBInnerCoherentList_congr P_sym hev ss _ _ hp_ss hc
        · rename_i hcond; simp only [hcond]; trivial
      · cases heq_ss : ss with
        | nil => simp [heq_ss] at hc ⊢
        | cons s ts =>
          cases hts : ts with
          | nil =>
            subst hts; have : sizeOf s < sizeOf ss := by rw [heq_ss]; simp; omega
            exact SymBInnerCoherent_congr P_sym hev s _ _ (hp_ss s (heq_ss ▸ .head _)) (by simpa [heq_ss] using hc)
          | cons _ _ => simp [heq_ss, hts] at hc ⊢
      · rename_i _ inner _ innerTy rk; cases rk <;> dsimp only at hc ⊢ <;> try trivial
        cases heq_ss : ss with
        | nil => simp [heq_ss] at hc ⊢
        | cons s ts =>
          cases hts : ts with
          | nil =>
            subst hts; have : sizeOf s < sizeOf ss := by rw [heq_ss]; simp; omega
            exact SymBInnerCoherent_congr P_sym hev s inner innerTy (hp_ss s (heq_ss ▸ .head _)) (by simpa [heq_ss] using hc)
          | cons _ _ => simp [heq_ss, hts] at hc ⊢
  termination_by snap _ _ => (sizeOf snap, 1)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem SymBInnerCoherentList_congr {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv ctx} (P_sym : SymId → Prop)
      (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
        (∀ s, w.containsSym s = true → P_sym s) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals₁ w τ_in a_in →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals₂ w τ_in a_in) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, ∀ sym_i, s.containsPlainSym sym_i = true → P_sym sym_i) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₁ vals₁ ss fs τs →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₂ vals₂ ss fs τs
    | [], [], [], _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hp, hc => by
      rw [SymBInnerCoherentList.eq_def] at hc ⊢
      exact ⟨SymBInnerCoherent_congr P_sym hev s f t (hp s (.head _)) hc.1,
       SymBInnerCoherentList_congr P_sym hev ss fs ts (fun x hx => hp x (.tail _ hx)) hc.2⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss => (sizeOf ss, 0)
  decreasing_by all_goals simp_wf; all_goals omega
end
theorem write?_containsBorrowMut_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hnoBm : ∀ ℓ, w.containsBorrowMut ℓ = false) (ℓ : LLBC.Loan) :
    Ω'.containsBorrowMut ℓ → Ω.containsBorrowMut ℓ := by
  have hplug : ∀ C : SymValCtx, (C.plug w).containsBorrowMut ℓ = true →
      w.containsBorrowMut ℓ = true ∨ (C.plug v_old).containsBorrowMut ℓ = true := fun C hC => by
    rw [← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug] at hC
    rcases hC with hc | hw
    · exact Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inl hc)))
    · exact Or.inl ((mem_mutBorrowsInVal_iff ℓ w).mp hw)
  rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAb⟩)
  · rcases write?_hole_sym_rev hread hwrite (fun z => z.containsBorrowMut ℓ = true) hplug (Or.inl ⟨x, v, hx, hv⟩) with hw | h0
    · rw [hnoBm ℓ] at hw; cases hw
    · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
  · rcases write?_hole_sym_rev hread hwrite (fun z => z.containsBorrowMut ℓ = true) hplug (Or.inr ⟨u, v, hu, hv⟩) with hw | h0
    · rw [hnoBm ℓ] at hw; cases hw
    · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
  · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inr (Or.inr ⟨A, hA, hAb⟩)
theorem write?_symStateContainsEnvSymTy_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hno : ∀ σ τ', SymValContainsSymTy σ τ' w → w = .sym σ τ') (σ : SymId) (τ' : SymTy) :
    SymStateContainsEnvSymTy Ω' σ τ' → w = .sym σ τ' ∨ SymStateContainsEnvSymTy Ω σ τ' := by
  have hplug : ∀ C : SymValCtx, SymValContainsSymTy σ τ' (C.plug w) →
      SymValContainsSymTy σ τ' w ∨ SymValContainsSymTy σ τ' (C.plug v_old) := fun C hC =>
    plug_pred_rev (P := SymValContainsSymTy σ τ')
      (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
      (by rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h <;>
            first | (cases h with | tuple hm hp => exact ⟨_, hm, hp⟩) | (cases h with | variant hm hp => exact ⟨_, hm, hp⟩)
                  | (cases h with | array hm hp => exact ⟨_, hm, hp⟩) | (cases h with | slice hm hp => exact ⟨_, hm, hp⟩))
      (fun h => .box h) (fun h => .borrowMut h) (fun h => .loanShr h)
      (fun hm hp => .tuple hm hp) (fun hm hp => .variant hm hp)
      (fun hm hp => .array hm hp) (fun hm hp => .slice hm hp) C hC
  rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAe⟩)
  · exact (write?_hole_sym_rev hread hwrite (SymValContainsSymTy σ τ') hplug (Or.inl ⟨x, v, hx, hv⟩)).imp
      (hno σ τ') (fun h0 => h0.elim Or.inl (Or.inr ∘ Or.inl))
  · exact (write?_hole_sym_rev hread hwrite (SymValContainsSymTy σ τ') hplug (Or.inr ⟨u, v, hu, hv⟩)).imp
      (hno σ τ') (fun h0 => h0.elim Or.inl (Or.inr ∘ Or.inl))
  · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAe⟩))
theorem write?_symStateContainsEnvSymBTy_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hno : ∀ σ τ', SymValContainsSymBTy σ τ' w → w = .symB σ τ') (σ : SymId) (τ' : SymTy) :
    SymStateContainsEnvSymBTy Ω' σ τ' → w = .symB σ τ' ∨ SymStateContainsEnvSymBTy Ω σ τ' := by
  have hplug : ∀ C : SymValCtx, SymValContainsSymBTy σ τ' (C.plug w) →
      SymValContainsSymBTy σ τ' w ∨ SymValContainsSymBTy σ τ' (C.plug v_old) := fun C hC =>
    plug_pred_rev (P := SymValContainsSymBTy σ τ')
      (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
      (by rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h <;>
            first | (cases h with | tuple hm hp => exact ⟨_, hm, hp⟩) | (cases h with | variant hm hp => exact ⟨_, hm, hp⟩)
                  | (cases h with | array hm hp => exact ⟨_, hm, hp⟩) | (cases h with | slice hm hp => exact ⟨_, hm, hp⟩))
      (fun h => .box h) (fun h => .borrowMut h) (fun h => .loanShr h)
      (fun hm hp => .tuple hm hp) (fun hm hp => .variant hm hp)
      (fun hm hp => .array hm hp) (fun hm hp => .slice hm hp) C hC
  rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAe⟩)
  · exact (write?_hole_sym_rev hread hwrite (SymValContainsSymBTy σ τ') hplug (Or.inl ⟨x, v, hx, hv⟩)).imp
      (hno σ τ') (fun h0 => h0.elim Or.inl (Or.inr ∘ Or.inl))
  · exact (write?_hole_sym_rev hread hwrite (SymValContainsSymBTy σ τ') hplug (Or.inr ⟨u, v, hu, hv⟩)).imp
      (hno σ τ') (fun h0 => h0.elim Or.inl (Or.inr ∘ Or.inl))
  · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAe⟩))
theorem write?_hasLoanMutAt_rev {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hno : ∀ ℓ ty', ¬ SymValHasLoanMutAt ℓ ty' w) (ℓ : LLBC.Loan) (ty : SymTy) :
    hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := by
  have hplug : ∀ C : SymValCtx, SymValHasLoanMutAt ℓ ty (C.plug w) →
      SymValHasLoanMutAt ℓ ty w ∨ SymValHasLoanMutAt ℓ ty (C.plug v_old) := fun C hC =>
    plug_pred_rev (P := SymValHasLoanMutAt ℓ ty)
      (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
      (by rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h <;>
            first | (cases h with | tuple hm hp => exact ⟨_, hm, hp⟩) | (cases h with | variant hm hp => exact ⟨_, hm, hp⟩)
                  | (cases h with | array hm hp => exact ⟨_, hm, hp⟩) | (cases h with | slice hm hp => exact ⟨_, hm, hp⟩))
      (fun h => .box h) (fun h => .borrowMut h) (fun h => .loanShr h)
      (fun hm hp => .tuple hm hp) (fun hm hp => .variant hm hp)
      (fun hm hp => .array hm hp) (fun hm hp => .slice hm hp) C hC
  rintro (⟨y, v, hy, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩)
  · rcases write?_hole_sym_rev hread hwrite (SymValHasLoanMutAt ℓ ty) hplug (Or.inl ⟨y, v, hy, hv⟩) with hw | h0
    · exact False.elim (hno ℓ ty hw)
    · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
  · rcases write?_hole_sym_rev hread hwrite (SymValHasLoanMutAt ℓ ty) hplug (Or.inr ⟨u, v, hu, hv⟩) with hw | h0
    · exact False.elim (hno ℓ ty hw)
    · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
  · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩)
theorem plug_valShrFracSum_eq {ownsSnap : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan}
    {ℓ_phys : LLBC.Loan} {w₁ w₂ : SymVal} :
    ∀ (C : SymValCtx) (F : BorShrFracMap),
      (∀ F', valShrFracSum ownsSnap L F' ℓ_phys w₁ = valShrFracSum ownsSnap L F' ℓ_phys w₂) →
      valShrFracSum ownsSnap L F ℓ_phys (C.plug w₁) = valShrFracSum ownsSnap L F ℓ_phys (C.plug w₂)
  | .hole, F, h => h F
  | .box C, F, h | .borrowMut _ C, F, h => by
    conv => lhs; rw [SymValCtx.plug, valShrFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valShrFracSum.eq_def]
    exact plug_valShrFracSum_eq C F.atInner h
  | .loanShr _ C, F, h => by
    conv => lhs; rw [SymValCtx.plug, valShrFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valShrFracSum.eq_def]
    dsimp only; split
    · rfl
    · exact plug_valShrFracSum_eq C F.atInner h
  | .tuple pre C post, F, h | .variant _ _ _ pre C post, F, h | .array _ pre C post, F, h | .slice _ pre C post, F, h => by
    conv => lhs; rw [SymValCtx.plug, valShrFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valShrFracSum.eq_def]
    dsimp only
    suffices hl : ∀ (k : Nat) (p : List SymVal),
        valShrFracSumList ownsSnap L F ℓ_phys k (p ++ C.plug w₁ :: post) =
          valShrFracSumList ownsSnap L F ℓ_phys k (p ++ C.plug w₂ :: post) from hl 0 pre
    intro k p; induction p generalizing k with
    | nil =>
      simp only [List.nil_append]
      conv => lhs; rw [valShrFracSumList.eq_def]
      conv => rhs; rw [valShrFracSumList.eq_def]
      dsimp only; rw [plug_valShrFracSum_eq C (F.atIdx k) h]
    | cons _ _ ih =>
      simp only [List.cons_append]
      conv => lhs; rw [valShrFracSumList.eq_def]
      conv => rhs; rw [valShrFracSumList.eq_def]
      dsimp only; rw [ih (k + 1)]
theorem plug_valResFracSum_eq {ownsSnap : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan}
    {ℓ_phys : LLBC.Loan} {w₁ w₂ : SymVal} :
    ∀ (C : SymValCtx) (F : BorShrFracMap),
      (∀ F', valResFracSum ownsSnap L F' ℓ_phys w₁ = valResFracSum ownsSnap L F' ℓ_phys w₂) →
      valResFracSum ownsSnap L F ℓ_phys (C.plug w₁) = valResFracSum ownsSnap L F ℓ_phys (C.plug w₂)
  | .hole, F, h => h F
  | .box C, F, h | .borrowMut _ C, F, h => by
    conv => lhs; rw [SymValCtx.plug, valResFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valResFracSum.eq_def]
    exact plug_valResFracSum_eq C F.atInner h
  | .loanShr _ C, F, h => by
    conv => lhs; rw [SymValCtx.plug, valResFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valResFracSum.eq_def]
    dsimp only; split
    · rfl
    · exact plug_valResFracSum_eq C F.atInner h
  | .tuple pre C post, F, h | .variant _ _ _ pre C post, F, h | .array _ pre C post, F, h | .slice _ pre C post, F, h => by
    conv => lhs; rw [SymValCtx.plug, valResFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valResFracSum.eq_def]
    dsimp only
    suffices hl : ∀ (k : Nat) (p : List SymVal),
        valResFracSumList ownsSnap L F ℓ_phys k (p ++ C.plug w₁ :: post) =
          valResFracSumList ownsSnap L F ℓ_phys k (p ++ C.plug w₂ :: post) from hl 0 pre
    intro k p; induction p generalizing k with
    | nil =>
      simp only [List.nil_append]
      conv => lhs; rw [valResFracSumList.eq_def]
      conv => rhs; rw [valResFracSumList.eq_def]
      dsimp only; rw [plug_valResFracSum_eq C (F.atIdx k) h]
    | cons _ _ ih =>
      simp only [List.cons_append]
      conv => lhs; rw [valResFracSumList.eq_def]
      conv => rhs; rw [valResFracSumList.eq_def]
      dsimp only; rw [ih (k + 1)]
theorem plug_valSymBShrFracSum_eq {ownsSnap : LLBC.Loan → Bool} {Γ_symB : SymBValEnv}
    {L : LLBC.Loan → LLBC.Loan} {ℓ_phys : LLBC.Loan} {w₁ w₂ : SymVal} :
    ∀ (C : SymValCtx),
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w₁ = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w₂ →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug w₁) = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug w₂)
  | .hole, h => h
  | .box C, h | .borrowMut _ C, h => by
    conv => lhs; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    exact plug_valSymBShrFracSum_eq C h
  | .loanShr _ C, h => by
    conv => lhs; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    dsimp only; split
    · rfl
    · exact plug_valSymBShrFracSum_eq C h
  | .tuple pre C post, h | .variant _ _ _ pre C post, h | .array _ pre C post, h | .slice _ pre C post, h => by
    conv => lhs; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    conv => rhs; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    dsimp only
    suffices hl : ∀ p : List SymVal,
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (p ++ C.plug w₁ :: post) =
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (p ++ C.plug w₂ :: post) from hl pre
    intro p; induction p with
    | nil =>
      simp only [List.nil_append]
      conv => lhs; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; rw [valSymBShrFracSumList.eq_def]
      dsimp only; rw [plug_valSymBShrFracSum_eq C h]
    | cons _ _ ih =>
      simp only [List.cons_append]
      conv => lhs; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; rw [valSymBShrFracSumList.eq_def]
      dsimp only; rw [ih]
theorem plug_valShrFracSum_add_comm {ownsSnap : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan}
    {ℓ_phys : LLBC.Loan} {w₁ w₂ : SymVal} :
    ∀ (C : SymValCtx) (F : BorShrFracMap), C.insideLoanShr = false →
      valShrFracSum ownsSnap L F ℓ_phys (C.plug w₁) + valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys w₂ =
        valShrFracSum ownsSnap L F ℓ_phys (C.plug w₂) + valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys w₁
  | .hole, F, _ => by simp [SymValCtx.plug, BorShrFracMap.atCtx_hole, Rat.add_comm]
  | .box C, F, hns | .borrowMut _ C, F, hns => by
    conv => lhs; arg 1; rw [SymValCtx.plug, valShrFracSum.eq_def]
    conv => rhs; arg 1; rw [SymValCtx.plug, valShrFracSum.eq_def]
    simp only [BorShrFracMap.atCtx_box, BorShrFracMap.atCtx_borrowMut]
    exact plug_valShrFracSum_add_comm C F.atInner (by simpa [SymValCtx.insideLoanShr] using hns)
  | .loanShr _ _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .tuple pre C post, F, hns | .variant _ _ _ pre C post, F, hns | .array _ pre C post, F, hns | .slice _ pre C post, F, hns => by
    have hns1 : C.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    conv => lhs; arg 1; rw [SymValCtx.plug, valShrFracSum.eq_def]
    conv => rhs; arg 1; rw [SymValCtx.plug, valShrFracSum.eq_def]
    dsimp only; simp only [BorShrFracMap.atCtx_tuple, BorShrFracMap.atCtx_variant, BorShrFracMap.atCtx_array, BorShrFracMap.atCtx_slice]
    suffices hl : ∀ (k : Nat) (p : List SymVal),
        valShrFracSumList ownsSnap L F ℓ_phys k (p ++ C.plug w₁ :: post) + valShrFracSum ownsSnap L ((F.atIdx (k + p.length)).atCtx C) ℓ_phys w₂ =
          valShrFracSumList ownsSnap L F ℓ_phys k (p ++ C.plug w₂ :: post) + valShrFracSum ownsSnap L ((F.atIdx (k + p.length)).atCtx C) ℓ_phys w₁ by
      simpa using hl 0 pre
    intro k p; induction p generalizing k with
    | nil =>
      simp only [List.nil_append, List.length_nil, Nat.add_zero]
      conv => lhs; arg 1; rw [valShrFracSumList.eq_def]
      conv => rhs; arg 1; rw [valShrFracSumList.eq_def]
      dsimp only; have ih := @plug_valShrFracSum_add_comm ownsSnap L ℓ_phys w₁ w₂ C (F.atIdx k) hns1; grind
    | cons _ p ih =>
      simp only [List.cons_append, List.length_cons]
      conv => lhs; arg 1; rw [valShrFracSumList.eq_def]
      conv => rhs; arg 1; rw [valShrFracSumList.eq_def]
      dsimp only; have hkp : k + (p.length + 1) = (k + 1) + p.length := by omega
      rw [hkp]; have hg := ih (k + 1); grind
theorem plug_valSymBShrFracSum_add_comm {ownsSnap : LLBC.Loan → Bool} {Γ_symB : SymBValEnv}
    {L : LLBC.Loan → LLBC.Loan} {ℓ_phys : LLBC.Loan} {w₁ w₂ : SymVal} :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug w₁) + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w₂ =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug w₂) + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w₁
  | .hole, _ => by simp [SymValCtx.plug, Rat.add_comm]
  | .box C, hns | .borrowMut _ C, hns => by
    conv => lhs; arg 1; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    conv => rhs; arg 1; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    exact plug_valSymBShrFracSum_add_comm C (by simpa [SymValCtx.insideLoanShr] using hns)
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .tuple pre C post, hns | .variant _ _ _ pre C post, hns | .array _ pre C post, hns | .slice _ pre C post, hns => by
    have hns1 : C.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    conv => lhs; arg 1; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    conv => rhs; arg 1; rw [SymValCtx.plug, valSymBShrFracSum.eq_def]
    dsimp only
    suffices hl : ∀ p : List SymVal,
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (p ++ C.plug w₁ :: post) + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w₂ =
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (p ++ C.plug w₂ :: post) + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w₁ from hl pre
    intro p; induction p with
    | nil =>
      simp only [List.nil_append]
      conv => lhs; arg 1; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; arg 1; rw [valSymBShrFracSumList.eq_def]
      dsimp only; have ih := @plug_valSymBShrFracSum_add_comm ownsSnap Γ_symB L ℓ_phys w₁ w₂ C hns1; grind
    | cons _ _ ih =>
      simp only [List.cons_append]
      conv => lhs; arg 1; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; arg 1; rw [valSymBShrFracSumList.eq_def]
      dsimp only; grind
theorem valSymBShrFracSum_zero_of_isPlain (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (v : SymVal) (hp : v.isPlain = true) :
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 :=
  symValHasNoSymB_valSymBShrFracSum_zero ownsSnap Γ_symB L ℓ_phys v (by
    have haux : ∀ w : SymVal, w.hasBorrows = false → w.hasNoSymB = true := by
      intro w; induction w using SymVal.ind with
      | symB _ _ => intro h; simp [SymVal.hasBorrows] at h
      | box _ ih | loanShr _ _ ih => intro h; simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.hasBorrows] using h)
      | borrowMut _ _ => intro h; simp [SymVal.hasBorrows] at h
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro h; simp only [SymVal.hasBorrows, List.any_eq_false] at h
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]; intro ⟨f, hf⟩ hm
        simp [ih f hf (Bool.eq_false_iff.mpr (h ⟨f, hf⟩ hm))]
      | _ => intro _; simp [SymVal.hasNoSymB]
    exact haux v ((SymVal.hasNoLoansOrBorrows_iff v).mp (SymVal.isPlain_imp_hasNoLoansOrBorrows v hp)).2)
theorem valResFracSum_zero_of_isPlain (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal), v.isPlain = true → valResFracSum ownsSnap L F ℓ_phys v = 0 := by
  intro F v; induction v using SymVal.ind generalizing F with
  | box _ ih => intro hp; rw [valResFracSum.eq_def]; exact ih F.atInner (by simpa [SymVal.isPlain] using hp)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hp; rw [valResFracSum.eq_def]; dsimp only
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, Subtype.forall] at hp
    suffices hl : ∀ (k : Nat) (xs : List SymVal),
        (∀ f ∈ xs, ∀ F', f.isPlain = true → valResFracSum ownsSnap L F' ℓ_phys f = 0) →
        (∀ f ∈ xs, f.isPlain = true) → valResFracSumList ownsSnap L F ℓ_phys k xs = 0 from hl 0 fs ih (fun f hf => hp f hf trivial)
    intro k xs hxs hpx; induction xs generalizing k with
    | nil => rw [valResFracSumList.eq_def]
    | cons x xs' ihl =>
      rw [valResFracSumList.eq_def]; dsimp only
      rw [hxs x (.head _) (F.atIdx k) (hpx x (.head _)),
          ihl (k + 1) (fun g hg => hxs g (.tail _ hg)) (fun g hg => hpx g (.tail _ hg)), Rat.add_zero]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _; rw [valResFracSum.eq_def]
  | _ => intro hp; simp [SymVal.isPlain] at hp
/-- 24-constructor `EvalSymVal` congruence including `.borrowShrDynStatic` (`[P1-G2-5]`). -/
theorem EvalSymVal_congr {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (P_sym : SymId → Prop)
    (hΓ : ∀ s, P_sym s → ∀ τ a, Γ₁ s τ = some a → Γ₂ s τ = some a)
    (hΓ_stat : ∀ ℓ ty_s a, Ω₁.getStaticLoan? ℓ = some ty_s → Γ₁.stat ℓ ty_s = some a → Γ₂.stat ℓ ty_s = some a)
    (hstat_Ω : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
    (hsn_sym : ∀ ℓ sn t_loan, findLoanShr? Ω₁ ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω₁ = some (.loanShr ℓ sn) → ∀ s, sn.containsSym s = true → P_sym s)
    (hΩ : ∀ ℓ sn t_loan, findLoanShr? Ω₁ ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω₁ = some (.loanShr ℓ sn) →
      ∃ t_loan', findLoanShr? Ω₂ ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧ t_loan'.read? Ω₂ = some (.loanShr ℓ sn))
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a)
    (hvs : ∀ s, v.containsSym s = true → P_sym s) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  have hm_list : ∀ {fs : List SymVal} {f s},
      f ∈ fs → f.containsSym s = true → (fs.attach.any fun ⟨x, _⟩ => x.containsSym s) = true :=
    fun hf hs => by rw [List.any_eq_true]; exact ⟨⟨_, hf⟩, List.mem_attach _ _, hs⟩
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω₁ Γ₁
    (fun v τ a _ => (∀ s, v.containsSym s = true → P_sym s) → EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a)
    (fun es el as' _ => (∀ f ∈ es, ∀ s, f.containsSym s = true → P_sym s) → EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ es el as')
    (fun vs τs tup _ => (∀ f ∈ vs, ∀ s, f.containsSym s = true → P_sym s) → EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τs tup)
    (fun b _ => .bool b) (fun _ _ _ hu _ => .uint _ _ _ hu) (fun _ _ _ hi _ => .sint _ _ _ hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq hv => .sym (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq hv => .symB (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq hv => .symSliceAsArray (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq hv => .symBSliceAsArray (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun _ ih hv => .box (ih fun s hs => hv s (by simpa [SymVal.containsSym] using hs)))
    (fun _ ih hv => .borrowMut (ih fun s hs => hv s (by simpa [SymVal.containsSym] using hs)))
    (fun hf ht hr _ ih _ => let ⟨_, hf', ht', hr'⟩ := hΩ _ _ _ hf ht hr; .borrowShrLocal hf' ht' hr' (ih (hsn_sym _ _ _ hf ht hr)))
    (fun hf ht hr _ ih _ => let ⟨_, hf', ht', hr'⟩ := hΩ _ _ _ hf ht hr; .borrowRes hf' ht' hr' (ih (hsn_sym _ _ _ hf ht hr)))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq _ => .borrowShrDynStatic (hstat_Ω _ _ hnot hs) hnot (hΓ_stat _ _ _ hs hget) hty heq)
    (fun _ ih hv => .loanShr (ih fun s hs => hv s (by simpa [SymVal.containsSym] using hs)))
    (fun hty hlen _ ih hv => .array hty hlen (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun hty _ ih hv => .slice hty (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun hty _ ih hv => .arrayAsSlice hty (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun hty hlen _ ih hv => .sliceAsArray hty hlen (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun _ heq ha ih hv => .tuple (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)) heq ha)
    (fun _ heq ih hv => .pattern (ih hv) heq)
    (fun hfl _ hpk ih hv => .structAdt hfl (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)) hpk)
    (fun hfl _ hpk ih hv => .enumAdt hfl (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hl => .cons (ih1 (hl _ (.head _))) (ih2 fun f hf => hl f (.tail _ hf)))
    (fun _ => .nil)
    (fun _ ih hl => .single (ih (hl _ (.head _))))
    (fun _ _ ih1 ih2 hl => .cons (ih1 (hl _ (.head _))) (ih2 fun f hf => hl f (.tail _ hf))) v τ a heval hvs
/-- 24-constructor `EvalSymVal` congruence parameterized by post-state snapshot evaluation (`[P1-G2-5]`). -/
theorem EvalSymVal_congr_of_shrSnap {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hΓ : ∀ s τ a, Γ₁ s τ = some a → Γ₂ s τ = some a)
    (hΓ_stat : ∀ ℓ ty_s a, Ω₁.getStaticLoan? ℓ = some ty_s → Γ₁.stat ℓ ty_s = some a → Γ₂.stat ℓ ty_s = some a)
    (hstat_Ω : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
    (hsn : ∀ ℓ τ_s sn (a_s : ctx.carrier τ_s),
      (∃ t_loan, findLoanShr? Ω₁ ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧ t_loan.read? Ω₁ = some (.loanShr ℓ sn)) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ sn τ_s a_s →
      (∃ t_loan', findLoanShr? Ω₂ ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧ t_loan'.read? Ω₂ = some (.loanShr ℓ sn)) ∧
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ sn τ_s a_s)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω₁ Γ₁
    (fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a)
    (fun es el as' _ => EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ es el as')
    (fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τs tup)
    (fun b => .bool b) (fun _ _ _ hu => .uint _ _ _ hu) (fun _ _ _ hi => .sint _ _ _ hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym (hΓ _ _ _ hg) hty heq) (fun hg hty heq => .symB (hΓ _ _ _ hg) hty heq)
    (fun hg hty heq => .symSliceAsArray (hΓ _ _ _ hg) hty heq) (fun hg hty heq => .symBSliceAsArray (hΓ _ _ _ hg) hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr hev _ => let ⟨⟨_, hf', ht', hr'⟩, hev'⟩ := hsn _ _ _ _ ⟨_, hf, ht, hr⟩ hev; .borrowShrLocal hf' ht' hr' hev')
    (fun hf ht hr hev _ => let ⟨⟨_, hf', ht', hr'⟩, hev'⟩ := hsn _ _ _ _ ⟨_, hf, ht, hr⟩ hev; .borrowRes hf' ht' hr' hev')
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq => .borrowShrDynStatic (hstat_Ω _ _ hnot hs) hnot (hΓ_stat _ _ _ hs hget) hty heq)
    (fun _ ih => .loanShr ih)
    (fun hty hlen _ ih => .array hty hlen ih) (fun hty _ ih => .slice hty ih)
    (fun hty _ ih => .arrayAsSlice hty ih) (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) v τ a heval
mutual
  private theorem toAbs_borrowShrTy_mem_aux {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ℓ : LLBC.Loan} {ty_b : SymTy} :
    ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
      (∃ A ∈ As, .borrowShr ℓ ty_b ∈ A.entries ∨
        (∃ ℓ' w, .loanShr ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w) ∨
        (∃ ℓ' w, .borrowMut ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w)) →
      symValContainsBorrowShrTy ℓ ty_b v
  | _, _, .empty _, ⟨_, h, _⟩ | _, _, .borrowFake _, ⟨_, h, _⟩ => by cases h
  | _, _, .container hfs hinner, hm => by
    obtain ⟨f, hf, hbf⟩ := toAbsList_borrowShrTy_mem_aux hinner hm
    rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .tuple hf hbf
    · exact .variant hf hbf
    · exact .array hf hbf
    · exact .slice hf hbf
  | _, _, .box hinner, hm => .box (toAbs_borrowShrTy_mem_aux hinner hm)
  | _, _, .sharedBorrow _ _ _ _ _, ⟨A, hA, hm⟩ => by
    simp only [List.mem_singleton] at hA; subst hA
    rcases hm with hm | ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩
    · simp only [List.mem_singleton] at hm; injection hm with h1 h2; subst h1 h2; exact .borrowShr
    · simp only [List.mem_singleton] at h0; cases h0
    · simp only [List.mem_singleton] at h0; cases h0
  | _, _, .sharedLoan _ _ _ _ _ _, ⟨A, hA, hm⟩ => by
    simp only [List.mem_singleton] at hA; subst hA
    rcases hm with hm | ⟨_, _, h0, hw⟩ | ⟨_, _, h0, _⟩
    · simp only [List.mem_singleton] at hm; cases hm
    · simp only [List.mem_singleton] at h0; injection h0 with _ hwe; exact .loanShr (hwe ▸ hw)
    · simp only [List.mem_singleton] at h0; cases h0
  | _, _, .mutLoan _ _ _ _ _, ⟨A, hA, hm⟩ => by
    simp only [List.mem_singleton] at hA; subst hA
    rcases hm with hm | ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩
    · simp only [List.mem_singleton] at hm; cases hm
    · simp only [List.mem_singleton] at h0; cases h0
    · simp only [List.mem_singleton] at h0; cases h0
  | _, _, .mutBorrow _ _ _ hinner _ _ _, ⟨A, hA, hm⟩ => by
    simp only [List.mem_singleton] at hA; subst hA
    rcases hm with hm | ⟨ℓ₀, w₀, hm, hw⟩ | ⟨ℓ₀, w₀, hm, hw⟩ <;> simp only [List.mem_cons] at hm
    · rcases hm with h | hm; · cases h
      · obtain ⟨B, hB, hb⟩ := List.mem_flatMap.mp hm; exact .borrowMut (toAbs_borrowShrTy_mem_aux hinner ⟨B, hB, Or.inl hb⟩)
    · rcases hm with h | hm; · cases h
      · obtain ⟨B, hB, hb⟩ := List.mem_flatMap.mp hm; exact .borrowMut (toAbs_borrowShrTy_mem_aux hinner ⟨B, hB, Or.inr (Or.inl ⟨ℓ₀, w₀, hb, hw⟩)⟩)
    · rcases hm with h | hm
      · injection h with _ hwe; subst hwe; cases hw
      · obtain ⟨B, hB, hb⟩ := List.mem_flatMap.mp hm; exact .borrowMut (toAbs_borrowShrTy_mem_aux hinner ⟨B, hB, Or.inr (Or.inr ⟨ℓ₀, w₀, hb, hw⟩)⟩)
  | _, _, .symB _ _ _ _ _ _ _, ⟨A, hA, hm⟩ => by
    simp only [List.mem_singleton] at hA; subst hA
    rcases hm with hm | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ <;> rw [List.mem_map] at hm <;>
      rcases hm with ⟨_, _, h0⟩ <;> cases h0

  private theorem toAbsList_borrowShrTy_mem_aux {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ℓ : LLBC.Loan} {ty_b : SymTy} :
    ∀ {vs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts vs As →
      (∃ A ∈ As, .borrowShr ℓ ty_b ∈ A.entries ∨
        (∃ ℓ' w, .loanShr ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w) ∨
        (∃ ℓ' w, .borrowMut ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w)) →
      ∃ f ∈ vs, symValContainsBorrowShrTy ℓ ty_b f
  | _, _, .nil, ⟨_, h, _⟩ => by cases h
  | _, _, .cons hd tl _, ⟨A, hA, hm⟩ => by
    rcases List.mem_append.mp hA with h1 | h2
    · exact ⟨_, .head _, toAbs_borrowShrTy_mem_aux hd ⟨A, h1, hm⟩⟩
    · obtain ⟨f, hf, hbf⟩ := toAbsList_borrowShrTy_mem_aux tl ⟨A, h2, hm⟩; exact ⟨f, .tail _ hf, hbf⟩
end
/-- Any typed `.borrowShr ℓ ty_b` entry produced by `ToAbs` originates in `v`. -/
theorem toAbs_borrowShrTy_mem_imp {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ℓ : LLBC.Loan} {ty_b : SymTy} :
    (∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
      (∃ A ∈ As, .borrowShr ℓ ty_b ∈ A.entries ∨
        (∃ ℓ' w, .loanShr ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w) ∨
        (∃ ℓ' w, .borrowMut ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w)) →
      symValContainsBorrowShrTy ℓ ty_b v) ∧
    (∀ {vs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts vs As →
      (∃ A ∈ As, .borrowShr ℓ ty_b ∈ A.entries ∨
        (∃ ℓ' w, .loanShr ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w) ∨
        (∃ ℓ' w, .borrowMut ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b w)) →
      ∃ f ∈ vs, symValContainsBorrowShrTy ℓ ty_b f) :=
  ⟨fun h => toAbs_borrowShrTy_mem_aux h, fun h => toAbsList_borrowShrTy_mem_aux h⟩
theorem findLoanShrInVal?_complete (ℓ : LLBC.Loan) :
    ∀ v : SymVal, v.containsLoanShr ℓ = true → (findLoanShrInVal? ℓ v).isSome = true := by
  intro v; induction v using SymVal.ind with
  | loanShr ℓ' _ ih =>
    intro h; rw [findLoanShrInVal?]; simp only [SymVal.containsLoanShr, Bool.or_eq_true] at h
    rcases h with hEq | hs; simp [beq_iff_eq.mp hEq]
    cases ℓ' == ℓ; simpa [Option.isSome_map] using ih hs; simp
  | borrowMut _ _ ih | box _ ih =>
    intro h; rw [findLoanShrInVal?]; simpa [Option.isSome_map] using ih (by simpa [SymVal.containsLoanShr] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hfc⟩
    suffices hl : ∀ xs : List SymVal, (∀ g ∈ xs, g.containsLoanShr ℓ = true → (findLoanShrInVal? ℓ g).isSome = true) →
        f ∈ xs → (findLoanShrInList? ℓ xs).isSome = true by
      rw [findLoanShrInVal?]; simpa [Option.isSome_map] using hl fs ih hf
    intro xs hxs hfx; induction xs with
    | nil => cases hfx
    | cons x xs' ihl =>
      rw [findLoanShrInList?]; cases hx : findLoanShrInVal? ℓ x with
      | some _ => simp
      | none =>
        rcases List.mem_cons.mp hfx with rfl | hf'
        · have hs := hxs f (.head _) hfc; rw [hx] at hs; cases hs
        · simp only [Option.isSome_map]; exact ihl (fun g hg => hxs g (.tail _ hg)) hf'
  | _ => intro h; simp [SymVal.containsLoanShr] at h
private theorem list_extract_shr_split (ℓ : LLBC.Loan)
    {p₁ p₂ q₁ q₂ : List SymVal} {a b : SymVal}
    (heq : p₁ ++ a :: q₁ = p₂ ++ b :: q₂) (hc : ((p₁ ++ a :: q₁).flatMap shrLoansInVal).count ℓ ≤ 1)
    (ha : a.containsLoanShr ℓ = true) (hb : b.containsLoanShr ℓ = true) : p₁.length = p₂.length := by
  have pa : 0 < (shrLoansInVal a).count ℓ := by rw [List.count_pos_iff, mem_shrLoansInVal_iff]; exact ha
  have pb : 0 < (shrLoansInVal b).count ℓ := by rw [List.count_pos_iff, mem_shrLoansInVal_iff]; exact hb
  rcases Nat.lt_trichotomy p₁.length p₂.length with hlt | heq' | hgt
  · obtain ⟨_, _, _, hfn⟩ := list_append_cons_eq_split heq.symm hlt; rw [heq, hfn b] at hc
    simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hc; omega
  · exact heq'
  · obtain ⟨_, _, _, hfn⟩ := list_append_cons_eq_split heq hgt; rw [hfn a] at hc
    simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hc; omega
theorem findLoanShr?_unique_of_uniqueLoanDefs {Ω : SymState}
    (hu : Ω.UniqueLoanDefs) {ℓ : LLBC.Loan} {h₁ h₂ : SymHole} {sn₁ sn₂ : SymVal}
    (hr₁ : h₁.read? Ω = some (.loanShr ℓ sn₁)) (hr₂ : h₂.read? Ω = some (.loanShr ℓ sn₂)) :
    sn₁ = sn₂ := by
  have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hu ℓ
  have hpos_of : ∀ {v : SymVal} {C : SymValCtx} {sn : SymVal},
      C.extract? v = some (.loanShr ℓ sn) → 0 < (shrLoansInVal v).count ℓ := fun hex => by
    rw [List.count_pos_iff, mem_shrLoansInVal_iff]; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hex; exact plug_containsLoanShr_true _
  have hc_val : ∀ (C₁ C₂ : SymValCtx) (sn₁ sn₂ w : SymVal), (shrLoansInVal w).count ℓ ≤ 1 →
      C₁.extract? w = some (.loanShr ℓ sn₁) → C₂.extract? w = some (.loanShr ℓ sn₂) → sn₁ = sn₂ := by
    intro C₁; induction C₁ with
    | hole =>
      intro C₂ sn₁ sn₂ w hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at h1; subst h1
      cases C₂ with
      | hole => rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at h2; cases h2; rfl
      | loanShr _ C₂' =>
        rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h2; rcases h2 with ⟨rfl, hex⟩
        have hpos : 0 < (shrLoansInVal sn₁).count ℓ := hpos_of (SymValCtx.extract?_eq_some_iff.mpr hex)
        have hls : shrLoansInVal (.loanShr ℓ sn₁) = ℓ :: shrLoansInVal sn₁ := by simp [shrLoansInVal]
        rw [hls, List.count_cons_self] at hcnt; omega
      | _ => simp [SymValCtx.extract?] at h2
    | loanShr ℓ' C₁' ih =>
      intro C₂ sn₁ sn₂ w hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
      have hls : shrLoansInVal ((SymValCtx.loanShr ℓ' C₁').plug (.loanShr ℓ sn₁)) =
          ℓ' :: shrLoansInVal (C₁'.plug (.loanShr ℓ sn₁)) := by simp [SymValCtx.plug, shrLoansInVal]
      have hcnt' : (shrLoansInVal (C₁'.plug (.loanShr ℓ sn₁))).count ℓ ≤ 1 := by
        rw [hls, List.count_cons] at hcnt; split at hcnt <;> omega
      cases C₂ with
      | hole =>
        rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at h2; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h2
        rcases h2 with ⟨rfl, _⟩
        have hpos := hpos_of (SymValCtx.extract?_plug C₁' (.loanShr ℓ' sn₁))
        rw [hls, List.count_cons_self] at hcnt; omega
      | loanShr _ C₂' =>
        rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h2
        exact ih C₂' sn₁ sn₂ (C₁'.plug (.loanShr ℓ sn₁)) hcnt' (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr h2.2)
      | _ => simp [SymValCtx.extract?, SymValCtx.plug] at h2
    | box C₁' ih =>
      intro C₂ sn₁ sn₂ w hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
      cases C₂ with
      | box C₂' =>
        rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.box.injEq] at h2
        exact ih C₂' sn₁ sn₂ (C₁'.plug (.loanShr ℓ sn₁)) (by simpa [SymValCtx.plug, shrLoansInVal, collectInVal] using hcnt)
          (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr h2)
      | _ => simp [SymValCtx.extract?, SymValCtx.plug] at h2
    | borrowMut _ C₁' ih =>
      intro C₂ sn₁ sn₂ w hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
      cases C₂ with
      | borrowMut _ C₂' =>
        rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at h2
        exact ih C₂' sn₁ sn₂ (C₁'.plug (.loanShr ℓ sn₁)) (by simpa [SymValCtx.plug, shrLoansInVal, collectInVal] using hcnt)
          (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr h2.2)
      | _ => simp [SymValCtx.extract?, SymValCtx.plug] at h2
    | tuple pre₁ C₁' post₁ ih | variant _ _ _ pre₁ C₁' post₁ ih
    | array _ pre₁ C₁' post₁ ih | slice _ pre₁ C₁' post₁ ih =>
      intro C₂ sn₁ sn₂ w hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
      have hcntL : ((pre₁ ++ C₁'.plug (.loanShr ℓ sn₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 := by
        simpa only [SymValCtx.plug, shrLoansInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice] using hcnt
      have stepL : ∀ (pre₂ : List SymVal) (C₂' : SymValCtx) (post₂ : List SymVal),
          pre₁ ++ C₁'.plug (.loanShr ℓ sn₁) :: post₁ = pre₂ ++ C₂'.plug (.loanShr ℓ sn₂) :: post₂ → sn₁ = sn₂ :=
        fun pre₂ C₂' post₂ h2' => by
          have hlen := list_extract_shr_split ℓ h2' hcntL (plug_containsLoanShr_true C₁') (plug_containsLoanShr_true C₂')
          exact ih C₂' sn₁ sn₂ (C₁'.plug (.loanShr ℓ sn₁)) (by simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hcntL; omega)
            (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj h2' hlen).2).1)
      cases C₂ <;> rw [SymValCtx.extract?_eq_some_iff] at h2 <;> simp only [SymValCtx.plug] at h2 <;> try cases h2
      all_goals
        first
        | exact stepL _ _ _ (SymVal.tuple.inj h2)
        | exact stepL _ _ _ (SymVal.variant.inj h2).2.2.2
        | exact stepL _ _ _ (SymVal.array.inj h2).2
        | exact stepL _ _ _ (SymVal.slice.inj h2).2
  by_cases hsame : (∃ x C₁ C₂, h₁ = .localHole x C₁ ∧ h₂ = .localHole x C₂) ∨
      (∃ u C₁ C₂, h₁ = .anonHole u C₁ ∧ h₂ = .anonHole u C₂)
  · have hc := SymState.count_allLoanDefs_eq Ω ℓ; simp only [SymState.AtMostOneLoanDef] at hat
    rcases hsame with ⟨x, C₁, C₂, rfl, rfl⟩ | ⟨u, C₁, C₂, rfl, rfl⟩
    · simp only [SymHole.read?] at hr₁ hr₂; cases hx : Ω.getLocal? x <;> simp [hx] at hr₁ hr₂
      rename_i sl; cases sl <;> simp at hr₁ hr₂; rename_i v₁
      have h1 := count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans)
        ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v₁)).mp hx) ℓ
      have hs₁ : (LocalSlot.live v₁).shrLoans = shrLoansInVal v₁ := rfl
      dsimp only at h1; rw [hs₁] at h1; exact hc_val C₁ C₂ sn₁ sn₂ v₁ (by omega) hr₁ hr₂
    · simp only [SymHole.read?] at hr₁ hr₂; cases hu' : Ω.getAnon? u <;> simp [hu'] at hr₁ hr₂; rename_i v₁
      have h1 := count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2)
        ((Ω.getAnon?_eq_some_iff_mem_toList u v₁).mp hu') ℓ
      dsimp only at h1; exact hc_val C₁ C₂ sn₁ sn₂ v₁ (by omega) hr₁ hr₂
  · exact False.elim (uniqueLoanDefs_two_holes_false hu hr₁ hr₂
      ⟨fun x C₁ C₂ e1 e2 => hsame (Or.inl ⟨x, C₁, C₂, e1, e2⟩),
       fun u C₁ C₂ e1 e2 => hsame (Or.inr ⟨u, C₁, C₂, e1, e2⟩)⟩)
private theorem list_findSome?_eq_some {α β : Type _} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => simp only [fx, Option.some.injEq] at h; subst h; exact ⟨x, .head _, fx⟩
    | none => simp only [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
theorem findLoanShr?_of_symHole_read?_pres {Ω : SymState} (hu : Ω.UniqueLoanDefs)
    {ℓ : LLBC.Loan} {sn : SymVal} {h₁ : SymHole} (hh₁ : h₁.read? Ω = some (.loanShr ℓ sn)) :
    ∃ t_loan', findLoanShr? Ω ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧ t_loan'.read? Ω = some (.loanShr ℓ sn) := by
  have hfl : ∃ h₂ : SymHole, findLoanShr? Ω ℓ = some (.symHole h₂) := by
    unfold findLoanShr?
    split
    · rename_i t hloc
      obtain ⟨⟨x, _⟩, _, hf⟩ := list_findSome?_eq_some hloc
      cases hx : Ω.getLocal? x <;> simp [hx] at hf; rename_i sl; cases sl <;> simp at hf; rcases hf with ⟨C, _, rfl⟩; exact ⟨.localHole x C, rfl⟩
    · split
      · rename_i t han
        obtain ⟨⟨u, _⟩, _, hf⟩ := list_findSome?_eq_some han; cases hu' : Ω.getAnon? u <;> simp [hu'] at hf; rcases hf with ⟨C, _, rfl⟩; exact ⟨.anonHole u C, rfl⟩
      · rename_i _ hloc _ han
        exfalso; cases h₁ with
        | localHole x' C' =>
          simp only [SymHole.read?] at hh₁; cases hx : Ω.getLocal? x' <;> simp [hx] at hh₁; rename_i sl'; cases sl' <;> simp at hh₁; rename_i v'
          have hc : v'.containsLoanShr ℓ = true := by obtain rfl := SymValCtx.extract?_eq_some_iff.mp hh₁; exact plug_containsLoanShr_true C'
          obtain ⟨C₂, hC₂⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_complete ℓ v' hc)
          have hne := List.findSome?_eq_none_iff.mp hloc (x', LocalSlot.live v') ((Ω.getLocal?_eq_some_iff_mem_toList x' (.live v')).mp hx); simp [hx, hC₂] at hne
        | anonHole u' C' =>
          simp only [SymHole.read?] at hh₁; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hh₁; rename_i v'
          have hc : v'.containsLoanShr ℓ = true := by obtain rfl := SymValCtx.extract?_eq_some_iff.mp hh₁; exact plug_containsLoanShr_true C'
          obtain ⟨C₂, hC₂⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_complete ℓ v' hc)
          have hne := List.findSome?_eq_none_iff.mp han (u', v') ((Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hu'); simp [hu', hC₂] at hne
  obtain ⟨h₂, hfind'⟩ := hfl
  rcases findLoanShr?_sound hfind' with ⟨_, sn', hh₂⟩ | ⟨_, _, hc⟩
  · have hsn_eq := findLoanShr?_unique_of_uniqueLoanDefs hu hh₁ hh₂; subst hsn_eq; exact ⟨.symHole h₂, hfind', rfl, hh₂⟩
  · simp at hc
theorem write?_findLoanShr?_pres {Ω Ω' : SymState} {h : SymHole} {v w : SymVal}
    (hu : Ω'.UniqueLoanDefs) (hread : h.read? Ω = some v) (hwrite : h.write? Ω w = some Ω')
    (hnotInShr : h.insideLoanShr = false) (hnoShr_v : ∀ ℓ, v.containsLoanShr ℓ = false) :
    ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ sn) := by
  intro ℓ sn t_loan hf ht hrd; cases t_loan with
  | global _ _ | staticLoan _ _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | absHole aid idx C =>
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
    have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
    have hrd' : (SymReadTarget.absHole aid idx C).read? Ω' = some (.loanShr ℓ sn) := by
      simpa [SymReadTarget.read?, SymState.findAbs?, habs] using hrd
    have hcnt_abs : 1 ≤ (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
      simp only [SymReadTarget.read?] at hrd'
      cases hfa : Ω'.findAbs? aid <;> simp [hfa] at hrd'; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hrd'; rename_i e
      cases hv : e.val? <;> simp [hv] at hrd'; rename_i w'
      have hA_mem : A ∈ Ω'.abs := List.mem_of_find?_eq_some hfa
      have he_mem : e ∈ A.entries := List.mem_of_getElem? he
      have hc_w : w'.containsLoanShr ℓ = true := by
        obtain rfl := SymValCtx.extract?_eq_some_iff.mp hrd'; exact plug_containsLoanShr_true C
      have hc_e : e.containsLoanShr ℓ = true := by
        cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try cases hv
        all_goals simpa [SymVal.containsLoanShr, AbsProjEntry.containsLoanShr] using hc_w
      have hpos : 0 < (shrLoansInAbs A).count ℓ :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he_mem, (mem_shrLoansInAbsEntry_iff ℓ e).mpr hc_e⟩)
      have hle := count_le_flatMap_of_mem shrLoansInAbs hA_mem ℓ; omega
    have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω').mp hu ℓ
    have hc_all := SymState.count_allLoanDefs_eq Ω' ℓ; simp only [SymState.AtMostOneLoanDef] at hat
    have hloc_0 : (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ = 0 := by omega
    have han_0 : (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ = 0 := by omega
    have hfl_eq : findLoanShr? Ω' ℓ = some (.absHole aid idx C) := by
      unfold findLoanShr? at hf ⊢
      split at hf
      · rename_i t h0; exfalso
        obtain ⟨⟨x, _⟩, _, hfx⟩ := list_findSome?_eq_some h0
        injection hf with hf'; subst hf'
        cases hx : Ω.getLocal? x <;> simp [hx] at hfx; rename_i sl; cases sl <;> simp at hfx
      · split at hf
        · rename_i t h0; exfalso
          obtain ⟨⟨u, _⟩, _, hfu⟩ := list_findSome?_eq_some h0
          injection hf with hf'; subst hf'
          cases hu0 : Ω.getAnon? u <;> simp [hu0] at hfu
        · split
          · rename_i t h0'; exfalso
            obtain ⟨⟨x, sl⟩, hmem, hfx⟩ := list_findSome?_eq_some h0'
            have hx := (Ω'.getLocal?_eq_some_iff_mem_toList x sl).mpr hmem
            cases sl with
            | dead _ => simp [hx] at hfx
            | live v' =>
              simp only [hx, Option.map_eq_some_iff] at hfx; rcases hfx with ⟨C', hfv, _⟩
              obtain ⟨sn', hsn'⟩ := findLoanShrInVal?_sound ℓ v' C' hfv
              have hcv : v'.containsLoanShr ℓ = true := (SymValCtx.extract?_eq_some_iff.mp hsn') ▸ plug_containsLoanShr_true C'
              have hpos : 0 < (shrLoansInVal v').count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v').mpr hcv)
              have hle := count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans) hmem ℓ
              have hsl : (LocalSlot.live v').shrLoans = shrLoansInVal v' := rfl
              dsimp only at hle; rw [hsl] at hle; omega
          · split
            · rename_i t h0'; exfalso
              obtain ⟨⟨u, v'⟩, hmem, hfu⟩ := list_findSome?_eq_some h0'
              have hu' := (Ω'.getAnon?_eq_some_iff_mem_toList u v').mpr hmem
              simp only [hu', Option.map_eq_some_iff] at hfu; rcases hfu with ⟨C', hfv, _⟩
              obtain ⟨sn', hsn'⟩ := findLoanShrInVal?_sound ℓ v' C' hfv
              have hcv : v'.containsLoanShr ℓ = true := (SymValCtx.extract?_eq_some_iff.mp hsn') ▸ plug_containsLoanShr_true C'
              have hpos : 0 < (shrLoansInVal v').count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v').mpr hcv)
              have hle := count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2) hmem ℓ
              dsimp only at hle; omega
            · simpa [SymState.findAbs?, SymState.getStaticLoan?, habs, hstat] using hf
    exact ⟨.absHole aid idx C, hfl_eq, rfl, hrd'⟩
  | symHole h₀ =>
    have hns_c : h.ctx.insideLoanShr = false := by simpa [SymHole.insideLoanShr] using hnotInShr
    have h₀_fwd : ∃ h₁ : SymHole, h₁.read? Ω' = some (.loanShr ℓ sn) := by
      rcases cntWrite?_root_replace hread hwrite with ⟨x₁, v_root, _, hx₁, hr_eq, hΩ'⟩ | ⟨u₁, v_root, _, hu₁, hr_eq, hΩ'⟩ <;> subst hΩ'
      · cases h₀ with
        | localHole y₂ C₂ =>
          by_cases hyx : y₂ = x₁
          · subst hyx; simp only [SymReadTarget.read?, SymHole.read?, hx₁] at hrd
            obtain ⟨C', hC'⟩ := plug_extract?_loanShr_of_not_in hnoShr_v h.ctx C₂ w hns_c (hr_eq ▸ hrd)
            exact ⟨.localHole y₂ C', by simp [SymHole.read?, SymState.getLocal?_setLocal_self, hC']⟩
          · exact ⟨.localHole y₂ C₂, by simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hrd⟩
        | anonHole u₂ C₂ => exact ⟨.anonHole u₂ C₂, hrd⟩
      · cases h₀ with
        | localHole y₂ C₂ => exact ⟨.localHole y₂ C₂, hrd⟩
        | anonHole u₂ C₂ =>
          by_cases huu : u₂ = u₁
          · subst huu; simp only [SymReadTarget.read?, SymHole.read?, hu₁] at hrd
            obtain ⟨C', hC'⟩ := plug_extract?_loanShr_of_not_in hnoShr_v h.ctx C₂ w hns_c (hr_eq ▸ hrd)
            exact ⟨.anonHole u₂ C', by simp [SymHole.read?, SymState.getAnon?_setAnon_self, hC']⟩
          · exact ⟨.anonHole u₂ C₂, by simpa [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hrd⟩
    obtain ⟨h₁, hh₁⟩ := h₀_fwd; exact findLoanShr?_of_symHole_read?_pres hu hh₁
end PureSymHelpers
section InstitutionalIrisHelpers
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
/-- Lift `StaticShrLoanReserve` across any state update preserving `getStaticLoan?`. -/
def transportStaticReserve {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω Ω' : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω)
    (hstat : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ) :
    StaticShrLoanReserve T GF Eff pc sglob S L γt Ω' where
  entries := res.entries; nodupLoans := res.nodupLoans; staticL := res.staticL
  inView x hx := (hstat x.1.1).trans (res.inView x hx)
  covers ℓ symTy h := res.covers ℓ symTy ((hstat ℓ).symm.trans h)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem holeRead_eraseAnon_pushAbsList_rev {Ω : SymState} {u : LLBC.Unnamed}
    {As : List RegionAbs} {h₀ : SymHole} {w : SymVal}
    (hrd : h₀.read? ((Ω.eraseAnon u).pushAbsList As) = some w) : h₀.read? Ω = some w := by
  cases h₀ with
  | localHole y C => exact hrd
  | anonHole u' C =>
    have han : ((Ω.eraseAnon u).pushAbsList As).getAnon? u' = (Ω.eraseAnon u).getAnon? u' := rfl
    simp only [SymHole.read?, han] at hrd
    cases hu0 : (Ω.eraseAnon u).getAnon? u' with
    | none => simp [hu0] at hrd
    | some v =>
      have hne : u ≠ u' := fun h => by subst h; simp [SymState.getAnon?_eraseAnon_self] at hu0
      rw [hu0] at hrd; rw [SymState.getAnon?_eraseAnon_ne Ω hne] at hu0; simpa [SymHole.read?, hu0] using hrd
theorem boxDerefPtrCoherence_eraseAnon (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω : SymState} (u : LLBC.Unnamed) (As : List RegionAbs)
    (halive' : ((Ω.eraseAnon u).pushAbsList As).boxDerefPtrsAlive) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon ((Ω.eraseAnon u).pushAbsList As) := by
  let Ω' := (Ω.eraseAnon u).pushAbsList As
  have hrd_loc : ∀ {h₀ : SymHole}, h₀.isLocal = true → h₀.read? Ω' = h₀.read? Ω := by
    intro h₀ hl; cases h₀ with | localHole _ _ => rfl | anonHole _ _ => simp [SymHole.isLocal] at hl
  have aux_fwd : ∀ p h₀, ResolvePlace Ω p h₀ → ResolvePlace Ω' p h₀ := fun p h₀ hr => by
    induction hr with
    | loc hl => exact .loc hl
    | fieldTuple hp hrd hlen ih => exact .fieldTuple ih (by rwa [hrd_loc hp.isLocal]) hlen
    | fieldVariant hp hrd hlen ih => exact .fieldVariant ih (by rwa [hrd_loc hp.isLocal]) hlen
    | indexArray hp hrd hidx ih => exact .indexArray ih (by rwa [hrd_loc hp.isLocal]) hidx
    | indexSlice hp hrd hidx ih => exact .indexSlice ih (by rwa [hrd_loc hp.isLocal]) hidx
    | derefMut hp hrd ih => exact .derefMut ih (by rwa [hrd_loc hp.isLocal])
    | derefBox hp hrd ih => exact .derefBox ih (by rwa [hrd_loc hp.isLocal])
    | derefBoxPtr hp hrd_s hbox hrd_b ih_s ih_b =>
      exact .derefBoxPtr ih_s (by rwa [hrd_loc hp.isLocal]) ih_b (by rwa [hrd_loc hbox.isLocal])
  refine BoxDerefPtrCoherence_of_preserve env localPty? halive' ?_ ?_
  · intro bp hmem; simp only [SymState.allBoxDerefPtrPlaces] at hmem ⊢
    rcases List.mem_append.mp hmem with hloc | han; exact List.mem_append_left _ hloc
    rw [List.mem_flatMap] at han; rcases han with ⟨⟨u', v'⟩, hu', hbp⟩
    have hu'' := ((Ω.eraseAnon u).getAnon?_eq_some_iff_mem_toList u' v').mpr hu'
    by_cases hEq : u = u'; · subst hEq; simp [SymState.getAnon?_eraseAnon_self] at hu''
    · rw [SymState.getAnon?_eraseAnon_ne Ω hEq] at hu''
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u', v'), (Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hu'', hbp⟩)
  · intro bp hb inner p_heap inner_v _ hres hread hll hraw
    exact ⟨inner, inner_v, aux_fwd bp hb hres, by rwa [hrd_loc hres.isLocal], hll,
      fun h_src it hs => hraw h_src it (holeRead_eraseAnon_pushAbsList_rev hs),
      fun _ _ _ => ⟨rfl, rfl⟩, fun u' C heq => by subst heq; have hl := hres.isLocal; simp [SymHole.isLocal] at hl⟩
theorem symValErasedComplBag_to_complSymsTokBag (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) :
    ∀ v : SymVal, symValErasedComplBag krate L S γt Γ_symB v ⊢@{IProp GF} ComplSymsTokBag krate L Γ_symB S γt (symBsInToAbsVal v) := by
  intro v; induction v using SymVal.ind with
  | symB σ _ =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, symBsInToAbsVal.eq_def]; dsimp only
    cases hget : Γ_symB.get? σ with
    | none => iintro %hf; cases hf
    | some e =>
      iintro H; iapply (ComplSymsTokBag_cons krate L Γ_symB S γt σ []).mpr
      isplitl [H]; · unfold ComplSymTokEntry; rw [hget]; iexact H
      · iapply (ComplSymsTokBag_nil krate L Γ_symB S γt).mpr; itrivial
  | box _ ih | borrowMut _ _ ih =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, symBsInToAbsVal.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, symBsInToAbsVal.eq_def]; dsimp only
    suffices hl : ∀ xs : List SymVal,
        (∀ f ∈ xs, symValErasedComplBag krate L S γt Γ_symB f ⊢@{IProp GF} ComplSymsTokBag krate L Γ_symB S γt (symBsInToAbsVal f)) →
        symValErasedComplBagList krate L S γt Γ_symB xs ⊢@{IProp GF} ComplSymsTokBag krate L Γ_symB S γt (xs.attach.flatMap fun ⟨f, _⟩ => symBsInToAbsVal f) from hl fs ih
    intro xs hxs; induction xs with
    | nil =>
      rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; simp only [List.attach_nil, List.flatMap_nil]
      exact (ComplSymsTokBag_nil krate L Γ_symB S γt).mpr
    | cons f rest ihr =>
      rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; dsimp only
      change (symValErasedComplBag krate L S γt Γ_symB f ∗ symValErasedComplBagList krate L S γt Γ_symB rest) ⊢@{IProp GF} _
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      refine (BI.sep_mono (hxs f (.head _)) (ihr fun g hg => hxs g (.tail _ hg))).trans ?_
      change _ ⊢@{IProp GF} ComplSymsTokBag krate L Γ_symB S γt (symBsInToAbsVal f ++ (rest.attach.flatMap fun ⟨g, _⟩ => symBsInToAbsVal g))
      exact (ComplSymsTokBag_append krate L Γ_symB S γt _ _).mpr
  | _ =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, symBsInToAbsVal.eq_def]; dsimp only
    exact (ComplSymsTokBag_nil krate L Γ_symB S γt).mpr
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symBsInToAbsVal_containsSymB (σ : SymId) :
    ∀ v : SymVal, σ ∈ symBsInToAbsVal v → v.containsSymB σ = true := by
  intro v; induction v using SymVal.ind with
  | symB _ _ => intro h; rw [symBsInToAbsVal.eq_def] at h; simp only [List.mem_singleton] at h; subst h; simp [SymVal.containsSymB]
  | box _ ih | borrowMut _ _ ih => intro h; rw [symBsInToAbsVal.eq_def] at h; simpa [SymVal.containsSymB] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [symBsInToAbsVal.eq_def] at h; rw [List.mem_flatMap] at h; rcases h with ⟨⟨f, hf⟩, _, hm⟩
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, ih f hf hm⟩
  | _ => intro h; rw [symBsInToAbsVal.eq_def] at h; cases h
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem valShrFracSum_atCtx_le_plug {owns : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan}
    {ℓ_p : LLBC.Loan} {v : SymVal} :
    ∀ (C : SymValCtx) (F : BorShrFracMap), C.insideLoanShr = false →
      valShrFracSum owns L (F.atCtx C) ℓ_p v ≤ valShrFracSum owns L F ℓ_p (C.plug v)
  | .hole, _, _ => by simp [SymValCtx.plug, BorShrFracMap.atCtx_hole]
  | .box C, F, hns | .borrowMut _ C, F, hns => by
    rw [SymValCtx.plug]
    conv => rhs; rw [valShrFracSum.eq_def]
    simp only [BorShrFracMap.atCtx_box, BorShrFracMap.atCtx_borrowMut]
    exact valShrFracSum_atCtx_le_plug C F.atInner (by simpa [SymValCtx.insideLoanShr] using hns)
  | .loanShr _ _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .tuple pre C post, F, hns | .variant _ _ _ pre C post, F, hns | .array _ pre C post, F, hns | .slice _ pre C post, F, hns => by
    have hns1 : C.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    rw [SymValCtx.plug]
    conv => rhs; rw [valShrFracSum.eq_def]
    dsimp only; simp only [BorShrFracMap.atCtx_tuple, BorShrFracMap.atCtx_variant, BorShrFracMap.atCtx_array, BorShrFracMap.atCtx_slice]
    suffices hl : ∀ (k : Nat) (p : List SymVal),
        valShrFracSum owns L ((F.atIdx (k + p.length)).atCtx C) ℓ_p v ≤ valShrFracSumList owns L F ℓ_p k (p ++ C.plug v :: post) by
      simpa only [Nat.zero_add] using hl 0 pre
    intro k p; induction p generalizing k with
    | nil =>
      simp only [List.nil_append, List.length_nil, Nat.add_zero]; rw [valShrFracSumList.eq_def]
      have h1 := @valShrFracSum_atCtx_le_plug owns L ℓ_p v C (F.atIdx k) hns1; have h2 := valShrFracSumList_nonneg owns L ℓ_p F (k + 1) post
      exact Rat.le_trans h1 (by grind)
    | cons f p ih =>
      simp only [List.cons_append, List.length_cons]; rw [valShrFracSumList.eq_def]
      have hkp : k + (p.length + 1) = (k + 1) + p.length := by omega
      have h1 := valShrFracSum_nonneg owns L ℓ_p (F.atIdx k) f; have h2 := hkp ▸ ih (k + 1)
      exact Rat.le_trans h2 (by grind)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem valShrFracSum_pos_exists_leaf {owns : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan} {ℓ_phys : LLBC.Loan} :
    ∀ (F : BorShrFracMap) (v : SymVal), v.hasNoLoans = true → v.hasResBorrow = false →
      0 < valShrFracSum owns L F ℓ_phys v →
      ∃ ℓ_v, L ℓ_v = ℓ_phys ∧ symValContainsBorrowShrLeaf ℓ_v v ∧ 0 < valShrFracSum (fun ℓ => owns (L ℓ)) id F ℓ_v v := by
  intro F v; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ' _ =>
    intro _ _ hp; rw [valShrFracSum.eq_def] at hp; dsimp only at hp; split at hp
    · rename_i hbeq
      cases hq : F.get? [] ℓ' with
      | none => simp [hq] at hp
      | some q => exact ⟨ℓ', beq_iff_eq.mp hbeq, .borrowShr, by rw [valShrFracSum.eq_def]; simp [hq, q.2]⟩
    · simp at hp
  | borrowRes _ _ => intro _ hnr; simp [SymVal.hasResBorrow] at hnr
  | loanShr _ _ _ => intro hnl; simp [SymVal.hasNoLoans, SymVal.hasLoans] at hnl
  | box inner ih =>
    intro hnl hnr hp; rw [valShrFracSum.eq_def] at hp
    obtain ⟨ℓ_v, hL, hb, hpos⟩ := ih F.atInner (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl) (by simpa [SymVal.hasResBorrow] using hnr) hp
    exact ⟨ℓ_v, hL, .box hb, by rw [valShrFracSum.eq_def]; exact hpos⟩
  | borrowMut _ inner ih =>
    intro hnl hnr hp; rw [valShrFracSum.eq_def] at hp
    obtain ⟨ℓ_v, hL, hb, hpos⟩ := ih F.atInner (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl) (by simpa [SymVal.hasResBorrow] using hnr) hp
    exact ⟨ℓ_v, hL, .borrowMut hb, by rw [valShrFracSum.eq_def]; exact hpos⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hnl hnr hp; rw [valShrFracSum.eq_def] at hp
    have hnl' : ∀ f ∈ fs, f.hasNoLoans = true := fun f hf =>
      by simpa [SymVal.hasNoLoans] using ovs_hasLoans_false_list_mem (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl) f hf
    have hnr' : ∀ f ∈ fs, f.hasResBorrow = false := fun f hf => Bool.eq_false_iff.mpr fun hc => by
      simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, Subtype.forall] at hnr
      exact absurd (hc ▸ hnr f hf trivial) (by decide)
    suffices hl : ∀ (k : Nat) (xs : List SymVal),
        (∀ f ∈ xs, ∀ F', f.hasNoLoans = true → f.hasResBorrow = false → 0 < valShrFracSum owns L F' ℓ_phys f →
          ∃ ℓ_v, L ℓ_v = ℓ_phys ∧ symValContainsBorrowShrLeaf ℓ_v f ∧ 0 < valShrFracSum (fun ℓ => owns (L ℓ)) id F' ℓ_v f) →
        (∀ f ∈ xs, f.hasNoLoans = true) → (∀ f ∈ xs, f.hasResBorrow = false) → 0 < valShrFracSumList owns L F ℓ_phys k xs →
        ∃ ℓ_v, L ℓ_v = ℓ_phys ∧ (∃ f ∈ xs, symValContainsBorrowShrLeaf ℓ_v f) ∧ 0 < valShrFracSumList (fun ℓ => owns (L ℓ)) id F ℓ_v k xs by
      obtain ⟨ℓ_v, hL, ⟨f, hf, hb⟩, hpos⟩ := hl 0 fs ih hnl' hnr' hp
      refine ⟨ℓ_v, hL, ?_, by rw [valShrFracSum.eq_def]; exact hpos⟩
      first | exact .tuple hf hb | exact .variant hf hb | exact .array hf hb | exact .slice hf hb
    intro k xs hxs h1 h2 hpL; induction xs generalizing k with
    | nil => rw [valShrFracSumList.eq_def] at hpL; dsimp only at hpL; exact absurd hpL (by decide)
    | cons x xs' ihl =>
      rw [valShrFracSumList.eq_def] at hpL; dsimp only at hpL
      have hn1 := valShrFracSum_nonneg owns L ℓ_phys (F.atIdx k) x
      by_cases hpx : 0 < valShrFracSum owns L (F.atIdx k) ℓ_phys x
      · obtain ⟨ℓ_v, hL, hb, hpos⟩ := hxs x (.head _) (F.atIdx k) (h1 x (.head _)) (h2 x (.head _)) hpx
        refine ⟨ℓ_v, hL, ⟨x, .head _, hb⟩, ?_⟩
        rw [valShrFracSumList.eq_def]; dsimp only
        have hn2 := valShrFracSumList_nonneg (fun ℓ => owns (L ℓ)) id ℓ_v F (k + 1) xs'; grind
      · have hpx0 : valShrFracSum owns L (F.atIdx k) ℓ_phys x = 0 := by grind
        rw [hpx0, Rat.zero_add] at hpL
        obtain ⟨ℓ_v, hL, ⟨f, hf, hb⟩, hpos⟩ :=
          ihl (k + 1) (fun g hg => hxs g (.tail _ hg)) (fun g hg => h1 g (.tail _ hg)) (fun g hg => h2 g (.tail _ hg)) hpL
        refine ⟨ℓ_v, hL, ⟨f, .tail _ hf, hb⟩, ?_⟩
        rw [valShrFracSumList.eq_def]; dsimp only
        have hn0 := valShrFracSum_nonneg (fun ℓ => owns (L ℓ)) id ℓ_v (F.atIdx k) x; grind
  | _ => intro _ _ hp; rw [valShrFracSum.eq_def] at hp; dsimp only at hp; exact absurd hp (by decide)
end InstitutionalIrisHelpers
/-! ## Section 2: `ToAbsBackSyncStructuralOk` → `ToAbsBackSyncWF` & 7-Field `CharonWireCoherent` (`[P1-G2-1, 4]`) -/
section ToAbsBackSyncWFAndWireCoherence

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
omit [LLBCBaseGS GF] in
/-- Phase-2 `EdgeResCtxWF` transport across `Ω'.abs = Ω.abs`. -/
theorem EdgeResCtxWF_of_abs_eq {ctx : PolyTyCtx Eff krate fd} {Ω Ω' : SymState} {ectx : EdgeResCtx ctx GF}
    (habs : Ω'.abs = Ω.abs) (hwf : EdgeResCtxWF Ω ectx) : EdgeResCtxWF Ω' ectx :=
  ⟨by simpa [habs] using hwf.1, hwf.2.1, fun P hP => by simpa [habs] using hwf.2.2.1 P (habs ▸ hP),
   fun P hP k hk =>
     let ⟨ht, h1, h2⟩ := hwf.2.2.2.1 P (habs ▸ hP) k hk
     ⟨ht, fun B hB => h1 B (habs ▸ hB), fun B hB => h2 B (habs ▸ hB)⟩,
   by simpa [habs] using hwf.2.2.2.2.1, by simpa [habs] using hwf.2.2.2.2.2.1,
   fun P hP B hB => hwf.2.2.2.2.2.2.1 P (habs ▸ hP) B (habs ▸ hB),
   fun aid ha => hwf.2.2.2.2.2.2.2 aid fun ⟨B, hB, hid⟩ => ha ⟨B, habs ▸ hB, hid⟩⟩
omit [LLBCBaseGS GF] in
/-- Phase-2 7-field `CharonWireCoherent` transport across `Ω'.abs = Ω.abs`. -/
theorem CharonWireCoherent_of_abs_eq {ctx : PolyTyCtx Eff krate fd} {Ω Ω' : SymState}
    {io : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (habs : Ω'.abs = Ω.abs) (hw : CharonWireCoherent Ω io ectx) : CharonWireCoherent Ω' io ectx :=
  hw.perm (by rw [habs])
omit [LLBCBaseGS GF] in
/-- Shared `EdgeResCtxWF` transport across `Ω.pushAbs A` when `A` is fresh & parentless. -/
theorem EdgeResCtxWF_pushAbs_fresh {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {ectx : EdgeResCtx ctx GF}
    (hc : EdgeResCtxWF Ω ectx) {A : RegionAbs} (hfr : Ω.AbsIdFresh A.id) (hpa : A.parents = [])
    (hca : ∀ C ∈ Ω.abs, A.id ∉ C.parents) : EdgeResCtxWF (Ω.pushAbs A) ectx := by
  have hclr := hc.fresh_isClearedAt A.id hfr
  have hin := EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hclr
  have hout := EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr
  refine ⟨?_, hc.2.1, fun P hP => ?_, fun P hP k hk => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.pushAbs, List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨hc.1, by simp, fun _ h1 _ h2 heq => by
      simp only [List.mem_map] at h1; simp only [List.mem_singleton] at h2
      rcases h1 with ⟨B, hB, rfl⟩; subst h2; exact hfr ⟨B, hB, heq⟩⟩
  · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP; rcases hP with hP | rfl
    · obtain ⟨hndp, hiff⟩ := hc.2.2.1 P hP
      refine ⟨hndp, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hid, hm⟩ => ⟨C, by simp [SymState.pushAbs, hC], hid, hm⟩, ?_⟩⟩
      rintro ⟨C, hC, hid, hm⟩; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl; exact ⟨C, hC, hid, hm⟩; rw [hpa] at hm; cases hm
    · refine ⟨hclr.1 ▸ List.nodup_nil, fun cid => ⟨(fun h => by rw [hclr.1] at h; cases h), ?_⟩⟩
      rintro ⟨C, hC, _, hm⟩; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl; exact absurd hm (hca C hC); rw [hpa] at hm; cases hm
  · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP; rcases hP with hP | rfl
    · obtain ⟨ht, hkin, hkout⟩ := hc.2.2.2.1 P hP k hk
      refine ⟨ht, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl; exact hkin B hB p hp; rw [hin] at hp; cases hp
      · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl; exact hkout B hB p hp; rw [hout] at hp; cases hp
    · rw [hclr.2.2.2.2.2] at hk; cases hk
  · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin]; exact hc.2.2.2.2.1
  · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hout]; exact hc.2.2.2.2.2.1
  · intro P hP B hB p₁ hp₁ p₂ hp₂ heq
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP hB
    rcases hP with hP | rfl <;> rcases hB with hB | rfl
    · exact hc.2.2.2.2.2.2.1 P hP B hB p₁ hp₁ p₂ hp₂ heq
    · rw [hout] at hp₂; cases hp₂
    · rw [hin] at hp₁; cases hp₁
    · rw [hin] at hp₁; cases hp₁
  · intro aid hfr'; exact hc.2.2.2.2.2.2.2 aid fun ⟨B, hB, hid⟩ => hfr' ⟨B, by simp [SymState.pushAbs, hB], hid⟩

/- Pure, `wit`-free structural well-formedness for `ToAbsBackSync` (`[P1-G2-1]`). -/
mutual
  inductive ToAbsBackSyncStructuralOk (opaqueAdts : List TypeDeclId)
      (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync : SymState) (isFresh : AbsId → Prop) :
      List AbsId → (v : SymVal) → (As : List RegionAbs) →
      (xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
    | empty (forbiddenIds : List AbsId) {v : SymVal} (hplain : v.hasNoLoansOrBorrows = true) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds v [] (fun env => pure env)
    | borrowFake (forbiddenIds : List AbsId) (ty : SymTy) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.borrowFake ty) [] (fun env => pure env)
    | box {forbiddenIds : List AbsId} {v : SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (h : ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds v As xf) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.box v) As xf
    | container {forbiddenIds : List AbsId} {v : SymVal} {fs : List SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
          (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
        (hlist : ToAbsListBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds fs As xf) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds v As xf
    | sharedBorrow (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.borrowShr ℓ ty)
          [{ id := aid, regions, entries := [.borrowShr ℓ ty] }] (fun env => pure env)
    | sharedLoan (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.loanShr ℓ snap)
          [{ id := aid, regions, entries := [.loanShr ℓ snap] }] (fun env => pure env)
    | mutLoan (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.loanMut ℓ ty)
          [{ id := aid, regions, entries := [.loanMut ℓ ty] }] (fun env => pure env)
    | mutBorrowPlain (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan)
        (v : SymVal) (ty : SymTy) (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
        (hplain : v.hasNoLoansOrBorrows = true)
        (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_sync env.vals v ty a)
        (hmatch : valMatchesErasedTy krate opaqueAdts v ty = true) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.borrowMut ℓ v)
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }]
          (fun env => match valOf env with
            | some a => pure (env.insertBack aid (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)))
            | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrow value")
    | mutBorrowLoan (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ ℓ_in : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.borrowMut ℓ (.loanMut ℓ_in ty))
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty), .loanMut ℓ_in ty] }]
          (fun env =>
            let env₁ :=
              if ty.hasBorrows then
                if Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) then env.aliasInnerLoan ℓ_in ℓ
                else env.mintFreshLoan (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in
              else env
            pure (env₁.insertBack aid fun m_in =>
              match m_in.getTyped? (.loan ℓ_in) ty with
              | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
              | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"))
    | mutBorrowNested (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ ℓ_in : LLBC.Loan)
        (ty_outer : SymTy) (ρ_o : RegionVar) (τ_o : SymTy)
        (hty_outer : ty_outer.stripPatterns = .ref ρ_o τ_o .Mut) (inner : SymVal) (As_in : List RegionAbs)
        (hrelay : As_in.any (fun A => A.entries.any (fun e => match e with | .borrowMut ℓ' _ => ℓ' == ℓ_in | _ => false)) = true)
        (xf_in : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx))
        (hnd_in : (As_in.map RegionAbs.id).Nodup)
        (hfr_in : ∀ B ∈ As_in, B.id ∉ forbiddenIds ∧ B.id ≠ aid ∧ isFresh B.id)
        (hpw_in : As_in.Pairwise (fun A B =>
          (∀ p ∈ absInKeys B, p.1 ∉ (absOutKeys A).map Prod.fst) ∧
          (∀ q ∈ absOutKeys B, q.1 ∉ (absOutKeys A).map Prod.fst)))
        (hmem_in : ∃ τ_in, (.loan ℓ_in, τ_in) ∈ As_in.flatMap absOutKeys ∧ τ_in.eraseSlotTy = τ_o.eraseSlotTy)
        (hnot_ell : ∀ q ∈ As_in.flatMap absOutKeys, q.1 ≠ .loan ℓ)
        (hinner : ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh (aid :: forbiddenIds) (.borrowMut ℓ_in inner) As_in xf_in) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.borrowMut ℓ (.borrowMut ℓ_in inner))
          [{ id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }]
          (fun env => do
            let env₁ ← xf_in env
            let f_in : LocalBackClosure ctx := fun m_in =>
              As_in.foldl (fun accM A => do
                let m_acc ← accM
                let m_a ← env₁.backs A.id (m_acc.union m_in)
                pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
            let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
            pure (env₂.insertBack aid fun m_in => do
              let m_out_in ← f_in m_in
              match m_out_in.getTyped? (.loan ℓ_in) τ_o with
              | some a =>
                let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
                let a_outer : ctx.carrier ty_outer :=
                  ctx.castOfStripPatterns ty_outer (cast (congrArg ctx.carrier hty_outer.symm) a_ref)
                pure (m_out_in.insert (.loan ℓ) ty_outer a_outer)
              | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"))
    | symB (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy) :
        ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (.symB σ ty)
          [{ id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }]
          (fun env => match env.vals σ ty with
            | none => _root_.Aeneas.ITree.ub "missing ToAbs symB value"
            | some a =>
              pure (env.insertBack aid fun _ =>
                pure (ty.projRegions.foldl (fun acc r =>
                  match ty.giveBackSlotTy? [r] with
                  | some ty_r =>
                    match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
                    | some a_r => acc.insert (.proj σ r) ty_r a_r
                    | none => acc
                  | none => acc) (SlotValMap.empty ctx))))

  inductive ToAbsListBackSyncStructuralOk (opaqueAdts : List TypeDeclId)
      (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync : SymState) (isFresh : AbsId → Prop) :
      List AbsId → (fs : List SymVal) → (As : List RegionAbs) →
      (xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
    | nil (forbiddenIds : List AbsId) :
        ToAbsListBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds [] [] (fun env => pure env)
    | cons {forbiddenIds : List AbsId} {f : SymVal} {fs : List SymVal} {As₁ As₂ : List RegionAbs}
        {xf₁ xf₂ : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (hd : ToAbsBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds f As₁ xf₁)
        (tl : ToAbsListBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh (As₁.map RegionAbs.id ++ forbiddenIds) fs As₂ xf₂) :
        ToAbsListBackSyncStructuralOk opaqueAdts ctx sglob Ω_sync isFresh forbiddenIds (f :: fs) (As₁ ++ As₂) (fun env => xf₁ env >>= xf₂)
end
/-- Derive `ToAbsBackSyncWF` from `ToAbsBackSyncStructuralOk`, `StateWF`, `SymEnvCoherence`, and `CharonCtxPolyOk`. -/
theorem toAbsBackSync_to_wf {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare} {isFresh : AbsId → Prop}
    (hctx : CharonCtxPolyOk sc) (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (heval_sub : ∀ (v_p : SymVal) (ty_p : SymTy), (∃ h_sub : SymHole, h_sub.read? Ω = some v_p) →
      v_p.hasNoLoansOrBorrows = true → valMatchesErasedTy krate sc.opaqueAdts v_p ty_p = true →
      ∃ a_p : sc.ctx.carrier ty_p, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_p ty_p a_p)
    {forbiddenIds : List AbsId} {v : SymVal} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hin_Ω : ∃ h_v : SymHole, h_v.read? Ω = some v)
    (hok : ToAbsBackSyncStructuralOk sc.opaqueAdts sc.ctx sc.sglobSig Ω isFresh forbiddenIds v As xf) :
    ToAbsBackSyncWF sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals isFresh forbiddenIds v As xf := by
  have hsymB_in : ∀ {h_cur : SymHole} {σ : SymId} {ty : SymTy},
      h_cur.read? Ω = some (.symB σ ty) → SymStateContainsEnvSymBTy Ω σ ty := by
    intro h_cur σ ty hr
    have hplug_sb : ∀ (C : SymValCtx), SymValContainsSymBTy σ ty (C.plug (.symB σ ty)) := by
      intro C; induction C with
      | hole => exact .symB
      | box _ ih => exact .box ih
      | borrowMut _ _ ih => exact .borrowMut ih
      | loanShr _ _ ih => exact .loanShr ih
      | tuple pre C post ih => exact .tuple (List.mem_append_right _ (.head _)) ih
      | variant _ _ _ pre C post ih => exact .variant (List.mem_append_right _ (.head _)) ih
      | array _ pre C post ih => exact .array (List.mem_append_right _ (.head _)) ih
      | slice _ pre C post ih => exact .slice (List.mem_append_right _ (.head _)) ih
    cases h_cur with
    | localHole x C =>
      simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
      rename_i sl; cases sl <;> simp at hr; rename_i v_r
      rw [SymValCtx.extract?_eq_some_iff] at hr
      exact Or.inl ⟨x, v_r, hx, hr ▸ hplug_sb C⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v_r
      rw [SymValCtx.extract?_eq_some_iff] at hr
      exact Or.inr (Or.inl ⟨u, v_r, hu, hr ▸ hplug_sb C⟩)
  have hcomp_read : ∀ {h_cur : SymHole} {w : SymVal} (C_sub : SymValCtx) {sub : SymVal},
      h_cur.read? Ω = some w → C_sub.extract? w = some sub → (h_cur.comp C_sub).read? Ω = some sub := by
    intro h_cur w C_sub sub hr hex
    cases h_cur with
    | localHole x C =>
      simp only [SymHole.comp, SymHole.read?] at hr ⊢
      cases hx : Ω.getLocal? x <;> simp [hx] at hr ⊢; rename_i sl; cases sl <;> simp at hr ⊢
      rw [SymValCtx.extract?_comp, hr, Option.bind_some]; exact hex
    | anonHole u C =>
      simp only [SymHole.comp, SymHole.read?] at hr ⊢
      cases hu : Ω.getAnon? u <;> simp [hu] at hr ⊢
      rw [SymValCtx.extract?_comp, hr, Option.bind_some]; exact hex
  refine @ToAbsBackSyncStructuralOk.rec Eff krate fd sc.opaqueAdts sc.ctx sc.sglobSig Ω isFresh
    (fun forb w As' xf' _ => (∃ h_w : SymHole, h_w.read? Ω = some w) →
      ToAbsBackSyncWF sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals isFresh forb w As' xf')
    (fun forb fs As' xf' _ => (∀ f ∈ fs, ∃ h_f : SymHole, h_f.read? Ω = some f) →
      ToAbsListBackSyncWF sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals isFresh forb fs As' xf')
    (fun forb {_} hpl _ => .empty forb hpl)
    (fun forb ty _ => .borrowFake forb ty)
    (fun _ ih ⟨hw, hrw⟩ => .box (ih ⟨hw.comp (.box .hole), hcomp_read (.box .hole) hrw (by simp [SymValCtx.extract?])⟩))
    (fun hfs _ ihl ⟨hw, hrw⟩ => .container hfs (ihl fun f hf => by
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨et, rfl⟩ | ⟨et, rfl⟩
      · exact ⟨hw.comp (.tuple pre .hole post), hcomp_read (.tuple pre .hole post) hrw
          (SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hsplit]))⟩
      · exact ⟨hw.comp (.variant tid vid disc pre .hole post), hcomp_read (.variant tid vid disc pre .hole post) hrw
          (SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hsplit]))⟩
      · exact ⟨hw.comp (.array et pre .hole post), hcomp_read (.array et pre .hole post) hrw
          (SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hsplit]))⟩
      · exact ⟨hw.comp (.slice et pre .hole post), hcomp_read (.slice et pre .hole post) hrw
          (SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hsplit]))⟩))
    (fun forb aid regs ℓ ty _ => .sharedBorrow forb aid regs ℓ ty)
    (fun forb aid regs ℓ sn _ => .sharedLoan forb aid regs ℓ sn)
    (fun forb aid regs ℓ ty _ => .mutLoan forb aid regs ℓ ty)
    (fun forb aid regs ℓ vp ty valOf hpl hval hmatch ⟨hw, hrw⟩ =>
      .mutBorrowPlain forb aid regs ℓ vp ty valOf hpl hval
        (heval_sub vp ty ⟨hw.comp (.borrowMut ℓ .hole), hcomp_read (.borrowMut ℓ .hole) hrw (by simp [SymValCtx.extract?])⟩ hpl hmatch))
    (fun forb aid regs ℓ ℓ_in ty _ => .mutBorrowLoan forb aid regs ℓ ℓ_in ty)
    (fun forb aid regs ℓ ℓ_in ty_outer ρ_o τ_o hty_o inner As_in hrel xf_in hnd_i hfr_i hpw_i hmem_i hnot_e _ ih ⟨hw, hrw⟩ =>
      .mutBorrowNested forb aid regs ℓ ℓ_in ty_outer ρ_o τ_o hty_o inner As_in hrel xf_in hnd_i hfr_i hpw_i hmem_i hnot_e
        (ih ⟨hw.comp (.borrowMut ℓ .hole), hcomp_read (.borrowMut ℓ .hole) hrw (by simp [SymValCtx.extract?])⟩))
    (fun forb aid regs σ ty ⟨hw, hrw⟩ => by
      have hsb := hsymB_in hrw
      have hdep := hctx.symB_depth_le Ω σ ty hwf hsb
      have hval : ∃ a, env_exec.vals σ ty = some a := by
        rcases hcoh.symBCoherent σ ty hsb with ⟨_, a, _, _, _, hv, _⟩ | ⟨el, _, _, a_sl, _, _, rfl, _, _, hv, _⟩
        · exact ⟨a, hv⟩
        · exact ⟨a_sl, hv⟩
      exact .symB forb aid regs σ ty hdep hval)
    (fun forb _ => .nil forb)
    (fun _ _ ih_hd ih_tl hmem => .cons (ih_hd (hmem _ (.head _))) (ih_tl fun g hg => hmem g (.tail _ hg)))
    forbiddenIds v As xf hok hin_Ω
omit [LLBCBaseGS GF] in
/-- 7-field Phase-2 `CharonWireCoherent` preservation across `Ω₁.pushAbsList As` and `(env', ectx', sw)`. -/
theorem charonWireCoherent_pushAbsList_of_sw
    {ctx : PolyTyCtx Eff krate fd} {Ω₁ : SymState} {As : List RegionAbs}
    {io₀ io' : LLBC.Loan → LLBC.Loan} {ectx ectx' : EdgeResCtx ctx GF} {sw : LLBC.Loan → LLBC.Loan}
    (hw : CharonWireCoherent Ω₁ io₀ ectx) (hwf_c' : EdgeResCtxWF Ω₁ ectx')
    (hfresh : ∀ A ∈ As, Ω₁.AbsIdFresh A.id) (hpar : ∀ A ∈ As, A.parents = [])
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω₁.abs, A.id ∉ C.parents) (hinj_sw : Function.Injective sw)
    (hect' : ∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ)))
    (hsw_bm : ∀ B ∈ Ω₁.abs, ∀ x v₀, .borrowMut x v₀ ∈ B.entries → sw (io₀ x) = io' x)
    (hsw_lm_wired : ∀ A_o ∈ Ω₁.abs, ∀ P₀ ∈ Ω₁.abs, A_o.id ∈ P₀.parents →
      ∀ x ty_in, .loanMut x ty_in ∈ A_o.entries → sw (io₀ x) = io' x)
    (hloanMut_compat' : ∀ A₁ ∈ (Ω₁.pushAbsList As).abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
      ∀ A₂ ∈ (Ω₁.pushAbsList As).abs, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
      io' ℓ₁ = io' ℓ₂ → ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
        mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true)
    (hborrowMut_inj_As : ∀ A ∈ As, A.canEnd = true →
      ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ A.entries → v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
      ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ A.entries → v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
      ℓ₁ ≠ ℓ₂ → io' ℓ₁ ≠ io' ℓ₂) :
    CharonWireCoherent (Ω₁.pushAbsList As) io' ectx' where
  outerPipeIn_backed C hC x hx := by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC₀ | hCA
    · rw [(hect' C.id).2.2.1, List.mem_map] at hx
      rcases hx with ⟨⟨o₀, r₀, τ₀⟩, hx₀, rfl⟩
      obtain ⟨P, hP₀, hp_id, hp_out⟩ := hw.outerPipeIn_backed C hC₀ (o₀, r₀, τ₀) hx₀
      refine ⟨P, by simp [SymState.pushAbsList, hP₀], hp_id, ?_⟩
      rw [(hect' P.id).2.2.2]; exact List.mem_map_of_mem hp_out
    · have hclr := hwf_c'.fresh_isClearedAt C.id (hfresh C hCA)
      rw [hclr.2.2.2.1] at hx; cases hx
  innerIn_backed C hC o r τ hm := by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC₀ | hCA
    · rw [(hect' C.id).1, List.mem_map] at hm
      rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      obtain ⟨hcr, hne, hdisj⟩ := hw.innerIn_backed C hC₀ o₀ r₀ τ₀ hm₀
      refine ⟨hcr, hne, ?_⟩
      rcases hdisj with ⟨P, hP₀, hp_id, ℓ₀, v₀, ty₀, hbm, hpt, htb, hio₀, hgb⟩ | ⟨M, hM₀, hm_id, hce⟩
      · refine Or.inl ⟨P, by simp [SymState.pushAbsList, hP₀], hp_id, ℓ₀, v₀, ty₀, hbm, hpt, htb, ?_, hgb⟩
        rw [← hsw_bm P hP₀ ℓ₀ v₀ hbm, hio₀]
      · exact Or.inr ⟨M, by simp [SymState.pushAbsList, hM₀], hm_id, hce⟩
    · have hclr := hwf_c'.fresh_isClearedAt C.id (hfresh C hCA)
      rw [hclr.2.1] at hm; cases hm
  innerOut_backed P hP o r τ hm := by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with hP₀ | hPA
    · rw [(hect' P.id).2.1, List.mem_map] at hm
      rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      obtain ⟨hpr, hne, hdisj⟩ := hw.innerOut_backed P hP₀ o₀ r₀ τ₀ hm₀
      refine ⟨hpr, hne, ?_⟩
      rcases hdisj with ⟨Al, hAl₀, ha_id, ℓ, ty_in, hlm, htb, hio₀, hgb⟩ | ⟨M, hM₀, hm_id, hce⟩
      · refine Or.inl ⟨Al, by simp [SymState.pushAbsList, hAl₀], ha_id, ℓ, ty_in, hlm, htb, ?_, hgb⟩
        rw [← hsw_lm_wired Al hAl₀ P hP₀ ha_id ℓ ty_in hlm, hio₀]
      · exact Or.inr ⟨M, by simp [SymState.pushAbsList, hM₀], hm_id, hce⟩
    · have hclr := hwf_c'.fresh_isClearedAt P.id (hfresh P hPA)
      rw [hclr.2.2.1] at hm; cases hm
  loanMut_origin_ty_compat := hloanMut_compat'
  borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne := by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hA) with hA₀ | hAA
    · rw [← hsw_bm A hA₀ ℓ₁ v₁ he₁, ← hsw_bm A hA₀ ℓ₂ v₂ he₂]
      intro heq
      exact hw.borrowMut_origin_inj A hA₀ hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne (hinj_sw heq)
    · exact hborrowMut_inj_As A hAA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne
  innerOut_unsplit_complete_exact A_o hAo ℓ ty_in hmem htb r τ hne hcr hgb := by
    rintro ⟨P₀, hP₀, hp₀, hr₀⟩
    have hP₀_old : P₀ ∈ Ω₁.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP₀) with h | hPA
      · exact h
      · rw [hpar P₀ hPA] at hp₀; cases hp₀
    have hAo_old : A_o ∈ Ω₁.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hAo) with h | hAA
      · exact h
      · exact absurd hp₀ (hno_child A_o hAA P₀ hP₀_old)
    obtain ⟨P_t, hPt₀, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw.innerOut_unsplit_complete_exact A_o hAo_old ℓ ty_in hmem htb r τ hne hcr hgb ⟨P₀, hP₀_old, hp₀, hr₀⟩
    have hio_eq : io' ℓ = sw (io₀ ℓ) := (hsw_lm_wired A_o hAo_old P₀ hP₀_old hp₀ ℓ ty_in hmem).symm
    refine ⟨P_t, by simp [SymState.pushAbsList, hPt₀], hp_t, hr_t, ?_, fun τ₀ hm' => ?_⟩
    · rw [(hect' P_t.id).2.1, hio_eq]; exact List.mem_map_of_mem hin_t
    · rw [(hect' P_t.id).2.1, hio_eq, List.mem_map] at hm'
      rcases hm' with ⟨⟨o', r', τ'⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨ho', hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact hex_t τ' ((hinj_sw ho') ▸ hm₀)
  innerIn_unreleased_complete_exact P hP hcP ℓ v₀ ty₀ hmem hpt htb r τ hne hcr hgb := by
    rintro ⟨C₀, hC₀, hp₀, hr₀⟩
    have hC₀_old : C₀ ∈ Ω₁.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC₀) with h | hCA
      · exact h
      · rw [hpar C₀ hCA] at hp₀; cases hp₀
    have hP_old : P ∈ Ω₁.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with h | hPA
      · exact h
      · exact absurd hp₀ (hno_child P hPA C₀ hC₀_old)
    obtain ⟨C_t, hCt₀, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw.innerIn_unreleased_complete_exact P hP_old hcP ℓ v₀ ty₀ hmem hpt htb r τ hne hcr hgb ⟨C₀, hC₀_old, hp₀, hr₀⟩
    have hio_eq : io' ℓ = sw (io₀ ℓ) := (hsw_bm P hP_old ℓ v₀ hmem).symm
    refine ⟨C_t, by simp [SymState.pushAbsList, hCt₀], hp_t, hr_t, ?_, fun τ₀ hm' => ?_⟩
    · rw [(hect' C_t.id).1, hio_eq]; exact List.mem_map_of_mem hin_t
    · rw [(hect' C_t.id).1, hio_eq, List.mem_map] at hm'
      rcases hm' with ⟨⟨o', r', τ'⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨ho', hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact hex_t τ' ((hinj_sw ho') ▸ hm₀)
/-! ### Phase-2 20-Conjunct `CharonStateInterpBody` Assembler for `pushAbsList` -/
theorem opaqueSymBBagCoherent_of_write_disj
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {bag : List (OpaqueSymBEntry T sc.ctx GF)}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hdisj_old : ∀ e ∈ bag, v_old.containsSymB e.σ = false)
    (hdisj_new : ∀ e ∈ bag, w.containsSymB e.σ = false)
    (hcoh : OpaqueSymBBagCoherent sc Ω llbcLoc llbcAnon bag) :
    OpaqueSymBBagCoherent sc Ω' llbcLoc llbcAnon bag := by
  refine ⟨hcoh.1, fun e he => ?_⟩
  obtain ⟨hid, ⟨h₀, hr₀⟩, hu⟩ := hcoh.2 e he
  have htr_fwd : ∀ (h₁ : SymHole) (τ' : SymTy), h₁.read? Ω = some (.symB e.σ τ') →
      ∃ h₂ : SymHole, h₂.read? Ω' = some (.symB e.σ τ') := fun h₁ τ' hr₁ => by
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
    · cases h₁ with
      | anonHole u C => exact ⟨.anonHole u C, hr₁⟩
      | localHole y C =>
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, hx₀, hr_eq] at hr₁
          obtain ⟨C', h0, _⟩ := plug_extract?_symB_of_not_in (hdisj_old e he) h.ctx C w hr₁
          exact ⟨.localHole y C', by simpa [SymHole.read?, SymState.getLocal?_setLocal_self] using h0⟩
        · exact ⟨.localHole y C, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr₁⟩
    · cases h₁ with
      | localHole y C => exact ⟨.localHole y C, hr₁⟩
      | anonHole u C =>
        by_cases huu : u = u₀
        · subst huu; simp only [SymHole.read?, hu₀, hr_eq] at hr₁
          obtain ⟨C', h0, _⟩ := plug_extract?_symB_of_not_in (hdisj_old e he) h.ctx C w hr₁
          exact ⟨.anonHole u C', by simpa [SymHole.read?, SymState.getAnon?_setAnon_self] using h0⟩
        · exact ⟨.anonHole u C, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr₁⟩
  have htr_bwd : ∀ (h₂ : SymHole) (τ' : SymTy), h₂.read? Ω' = some (.symB e.σ τ') →
      ∃ h₁ : SymHole, h₁.read? Ω = some (.symB e.σ τ') ∧
        holeLLBCVal? llbcLoc llbcAnon h₂ = holeLLBCVal? llbcLoc llbcAnon h₁ := fun h₂ τ' hr₂ => by
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
    · cases h₂ with
      | anonHole u C => exact ⟨.anonHole u C, hr₂, rfl⟩
      | localHole y C =>
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₂
          obtain ⟨C', h0, hll⟩ := plug_extract?_symB_of_not_in (hdisj_new e he) h.ctx C v_old hr₂
          exact ⟨.localHole y C', by simpa [SymHole.read?, hx₀, hr_eq] using h0, (hll (llbcLoc y)).symm⟩
        · exact ⟨.localHole y C, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr₂, rfl⟩
    · cases h₂ with
      | localHole y C => exact ⟨.localHole y C, hr₂, rfl⟩
      | anonHole u C =>
        by_cases huu : u = u₀
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₂
          obtain ⟨C', h0, hll⟩ := plug_extract?_symB_of_not_in (hdisj_new e he) h.ctx C v_old hr₂
          exact ⟨.anonHole u C', by simpa [SymHole.read?, hu₀, hr_eq] using h0, (hll (llbcAnon u)).symm⟩
        · exact ⟨.anonHole u C, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr₂, rfl⟩
  refine ⟨hid, htr_fwd h₀ _ hr₀, fun h₂ τ' hr₂ => ?_⟩
  obtain ⟨h₁, hr₁, hll_eq⟩ := htr_bwd h₂ τ' hr₂
  obtain ⟨hτ, hll₁⟩ := hu h₁ τ' hr₁
  exact ⟨hτ, hll_eq.trans hll₁⟩

/-- Phase-2 20-conjunct `CharonStateInterpBody` assembler for `Ω₁.pushAbsList As`. -/
theorem CharonStateInterpBody_pushAbsList_p2
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω_wit Ω₁ : SymState) (env₁ env' : SymExecEnv sc.ctx) (As : List RegionAbs) (wit : CharonStateWit sc γt Ω_wit env₁)
    (F_abs' F_abs_free' : AbsId → List AbsEntryFrac) (shrReqs' : AbsId → List (LLBC.Loan × Qp)) (hshrNil : ∀ aid, shrReqs' aid = [])
    (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' Γ_symB_free' : SymBValEnv) (vals_symB' : SymValEnv sc.ctx) (complSyms' : List SymId)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (anonTy?' : LLBC.Unnamed → Option SymTy) (anonApp?' : LLBC.Unnamed → Option TyApp)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF) (placePin' : BackSlotKey → List MrPlace)
    (localShrSide' : LocalShrSidecar T GF Eff pc sc.env γt) (absShrSide' : AbsShrSidecar T GF Eff pc sc.env γt)
    (callShrBag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt)
    (hbag_pin : ∀ w ∈ callShrBag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true)
    (hbag_park : ∀ w ∈ callShrBag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true)
    (hbag_subpin : ∀ s ∈ callShrBag'.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (wit.S.get? (wit.L ℓ)).isSome = true))
    (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L Γ' Γ_symB' wit.S γt (Ω₁.pushAbsList As) F_loc' F_anon' F_abs' complSyms')
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L Γ_symB' wit.S γt (Ω₁.pushAbsList As) F_loc' F_anon' F_abs' shrReqs' complSyms' callShrBag'.cancelledFracSym)
    (statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω₁.pushAbsList As).crateStaticView sc.sglobSig))
    (dynStatRes' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wit.S wit.L γt env'.vals (Ω₁.pushAbsList As))
    (extPin : CharonExtPinHook T GF sc)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω₁.pushAbsList As))
    (hEnvCoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω₁.pushAbsList As) Γ' Γ_symB' wit.S wit.L env' vals_symB' wit.extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext (Ω₁.pushAbsList As) sc.sglob wit.L)
    (hExtra' : CharonWireCoherent (Ω₁.pushAbsList As) env'.innerOrigin ectx' ∧
      AllShrRefLoansPinned (Ω₁.pushAbsList As) Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) complSyms' ∧
      UnsizeReadyInv sc.ctx slotRes' wit.L wit.U (Ω₁.pushAbsList As) ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω₁.pushAbsList As) Γ' Γ_symB' vals_symB' env' ∧
      (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
      localShrSide'.Covers ledger' (some callShrBag'.addrPins) ∧
      absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some callShrBag'.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB_free' callShrBag' ∧
      CallShrWandsBag.fAbsFreeCoherent (Ω₁.pushAbsList As) F_abs' F_abs_free' callShrBag' ∧
      extPin (Ω₁.pushAbsList As) wit.L wit.S slotRes' wit.U wit.edges ectx' F_abs' shrReqs' wit.extShrRetired)
    (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes'))
    (hp6' : slotResWit'.isSome = true ∧
      (∀ e ∈ ledger'.entries, SymTyAppCompat sc.env e.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e.polyTy)) ∧
      AbsShrSidecarStateAligned (Ω₁.pushAbsList As) wit.L Γ' Γ_symB' wit.S absShrSide' ∧
      CharonEndableFlatMutResolvable sc (Ω₁.pushAbsList As) ∧
      OpaqueSymBBagCoherent sc (Ω₁.pushAbsList As) llbcLoc' llbcAnon' wit.opaqueSymBBag) :
    let Ω' := Ω₁.pushAbsList As
    iprop(sc.sglob.inv ∗
      OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' ∗
      OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt anonTy?' F_anon' llbcAnon' Ω' ∗
      OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω' ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig anonTy?' placePin' Ω' env' anonApp?' llbcAnon' ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' ∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt slotRes' wit.U ectx' wit.edges F_abs' Ω' env' ∗
      InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB_free' wit.S γt shrReqs' F_abs_free' Ω' ∗
      callShrBag'.inv ∗
      ledger'.inv ∗ absLedger'.inv ∗ statRes'.inv ∗ dynStatRes'.inv ∗
      ComplSymsTokBag sc.env.krate wit.L Γ_symB' wit.S γt complSyms' ∗
      LoanPlaceBounds T wit.loanTy? ∗
      CharonExtRetInv callShrBag'.relays wit.extShrRetired ectx' wit.opaqueSymBBag) ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env',
        CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  intro Ω'
  iintro ⟨#Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  let wit' : CharonStateWit sc γt Ω' env' :=
    { L := wit.L, Γ := Γ', Γ_symB := Γ_symB', vals_symB := vals_symB', S := wit.S
      anonTy? := anonTy?', anonApp? := anonApp?', F_loc := F_loc', F_anon := F_anon', F_abs := F_abs'
      complSyms := complSyms', llbcLoc := llbcLoc', llbcAnon := llbcAnon'
      slotRes := slotRes', U := wit.U, ectx := ectx', edges := wit.edges
      shrReqs := shrReqs', shrReqsNil := hshrNil, loanTy? := wit.loanTy?
      ledger := ledger', absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := localShrSide', absShrSide := absShrSide'
      placePin := placePin', slotResWit := slotResWit'
      Γ_symB_free := Γ_symB_free', F_abs_free := F_abs_free', callShrBag := callShrBag'
      callShrBagRetPinned := hbag_pin, callShrBagParkedPinned := hbag_park, callShrSubpinsPinned := hbag_subpin
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub
      opaqueSymBBag := wit.opaqueSymBBag }
  have hp6_wit : CharonPass6Coh sc γt Ω' env' wit' := ⟨hp6'.1, hp6'.2.1, hp6'.2.2.1, hp6'.2.2.2.1, hp6'.2.2.2.2⟩
  iexists wit'; unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hEnvCoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hExtra'.1, hExtra'.2.1, hExtra'.2.2.1, hExtra'.2.2.2.1, hExtra'.2.2.2.2.1,
    hExtra'.2.2.2.2.2.1, hExtra'.2.2.2.2.2.2.1, hExtra'.2.2.2.2.2.2.2.1, hExtra'.2.2.2.2.2.2.2.2.1,
    hp6_wit, hExtra'.2.2.2.2.2.2.2.2.2⟩
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
/-- `OwnAbsDagEntry` depends on `fs` only through `A.entries.length = fs.length`. -/
theorem OwnAbsDagEntry_congr_fs_len
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat) (ectx : EdgeResCtx ctx GF)
    (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF)) (A : RegionAbs)
    {fs₁ fs₂ : List AbsEntryFrac} (h1 : A.entries.length = fs₁.length) (h2 : A.entries.length = fs₂.length) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs₁ ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs₂ := by
  have hout : ∀ m : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m A.entries fs₁ ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m A.entries fs₂ := fun m => by
    unfold InterpAbsOutEntries
    iintro ⟨_, Hlist⟩; isplitr; · ipureintro; exact h2
    have h : ∀ (es : List AbsProjEntry) (xs ys : List AbsEntryFrac),
        es.length = xs.length → es.length = ys.length →
        ([∗list] p ∈ es.zip xs, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m p.1 p.2) ⊢@{IProp GF}
        ([∗list] p ∈ es.zip ys, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m p.1 p.2) := by
      intro es; induction es with
      | nil => intro xs ys hx hy; cases xs <;> cases ys <;> simp at hx hy ⊢
      | cons e es ih =>
        intro xs ys hx hy
        cases xs with | nil => simp at hx | cons x xs' =>
        cases ys with | nil => simp at hy | cons y ys' =>
        simp only [List.zip_cons_cons]
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
          (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        exact BI.sep_mono .rfl (ih xs' ys' (Nat.succ.inj hx) (Nat.succ.inj hy))
    iapply (h A.entries fs₁ fs₂ h1 h2); iexact Hlist
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hheld, %_, Hwand⟩
  iexists held; isplitl [Hheld]; · iexact Hheld
  isplitr; · ipureintro; exact h2
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hw Hp Hex Hwp
  ihave Hstep := Hwand $$ %m_in %TermPost %Ψ Hh Hpool Hin Hw Hp Hex Hwp
  imod Hstep with
    ⟨%m_out, %hdom, Hpool', Hout1, Hw', Hc', Hex', Hψ⟩
  imodintro; iexists m_out
  isplitr; · ipureintro; exact hdom
  ihave Hout2 := hout m_out $$ Hout1
  iframe Hpool' Hout2 Hw' Hc' Hex' Hψ
end ToAbsBackSyncWFAndWireCoherence
/-! ## Section 3: Linear `ToAbsBackSyncHeld` Extraction — Mode-A & Mode-B Partition (`[P1-G2-3]`) -/
section LinearToAbsBackSyncHeld

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
/-- Empty-payload `ToAbsBackSyncHeld` introduction for plain values (`v.hasNoLoansOrBorrows = true`),
    shared borrows (`.borrowShr`), shared loans (`.loanShr`), mutable loans (`.loanMut`), and `.borrowFake`. -/
theorem ToAbsBackSyncHeld_of_noMutBor_noSymB
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    (As : List RegionAbs) :
    ∀ v : SymVal, (∀ ℓ, v.containsBorrowMut ℓ = false) → v.hasNoSymB = true →
      ⊢@{IProp GF} ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As v := by
  intro v; induction v using SymVal.ind with
  | borrowMut ℓ inner _ =>
    intro hno _; exfalso; have h := hno ℓ; simp [SymVal.containsBorrowMut] at h
  | symB _ _ =>
    intro _ hsb; simp [SymVal.hasNoSymB] at hsb
  | box inner ih =>
    intro hno hsb; rw [ToAbsBackSyncHeld.eq_def]
    exact ih (fun ℓ => by simpa [SymVal.containsBorrowMut] using hno ℓ) (by simpa [SymVal.hasNoSymB] using hsb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hno hsb; rw [ToAbsBackSyncHeld.eq_def]
    have hsb_m := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hsb)
    simp only [SymVal.containsBorrowMut, List.any_eq_false] at hno
    have hno_m : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowMut ℓ = false := fun f hf ℓ =>
      Bool.eq_false_iff.mpr fun hc => hno ℓ ⟨f, hf⟩ (List.mem_attach _ _) hc
    suffices hl : ∀ xs : List SymVal,
        (∀ f ∈ xs, (∀ ℓ, f.containsBorrowMut ℓ = false) → f.hasNoSymB = true →
          ⊢@{IProp GF} ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As f) →
        (∀ f ∈ xs, ∀ ℓ, f.containsBorrowMut ℓ = false) → (∀ f ∈ xs, f.hasNoSymB = true) →
        ⊢@{IProp GF} ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As xs from
      hl fs ih hno_m hsb_m
    intro xs hxs h1 h2; induction xs with
    | nil => rw [ToAbsListBackSyncHeld.eq_def]; exact .rfl
    | cons x xs' ihl =>
      rw [ToAbsListBackSyncHeld.eq_def]; isplitl []
      · iapply hxs x (.head _) (h1 x (.head _)) (h2 x (.head _))
      · iapply ihl (fun g hg => hxs g (.tail _ hg)) (fun g hg => h1 g (.tail _ hg)) (fun g hg => h2 g (.tail _ hg))
  | _ => intro _ _; rw [ToAbsBackSyncHeld.eq_def]; exact .rfl
/-- Mode-A 3-branch recombination (`isUnsizedTarget` / `some H` / `none`): pairs `AnonValMutPayloads`
    at `.borrowMut ℓ w` (`(.ref ρ τ_in .Mut)`) with `OwnValLoanFrac` from `OwnAnonSlots` to yield
    `LoanMutSlotPayload (.loan ℓ) τ_in a_in`. -/
theorem AnonValMutPayloads_borrowMut_recombine_loanMutSlotPayload
    {opaqueAdts : List TypeDeclId} (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (env_exec : SymExecEnv ctx) {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (placePin : BackSlotKey → List MrPlace) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (w : SymVal) (ρ : RegionVar) (τ_in : SymTy) (v_llbc : LLBCVal)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (_hsbLeaf : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (hsym_sub : ∀ s τ₀, symValContainsSymTy s τ₀ w → SymStateContainsEnvSymTy Ω s τ₀)
    (hsymB_sub : ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → SymStateContainsEnvSymBTy Ω σ₀ τ_b ∧ Ω.containsSymB σ₀)
    (hsymB_orig : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → Γ_symB.get? σ₀ = some e₀ → e₀.origTy = τ_b)
    (hvals_live : ∀ s τ₀, symValContainsSymTy s τ₀ w → vals_symB s τ₀ = env_exec.vals s τ₀)
    (huns_res : isUnsizedTarget env τ_in = true → ∃ H, env.resolve? τ_in = some H)
    (hU_match : ∀ a_in : ctx.carrier τ_in,
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      (isUnsizedTarget env τ_in = false → ∀ H, env.resolve? τ_in = some H →
        match ovsStripPatternsCore τ_in with | .slice _ => U (L ℓ) = none | _ => True) ∧
      (isUnsizedTarget env τ_in = true →
        (match ovsStripPatternsCore τ_in with | .slice _ => U (L ℓ) = none | _ => True) ∧
        (∀ N : Nat, (match id w with | .slice _ es => es.length = N | _ => True) →
          (∃ e_sl, ovsStripPatternsCore τ_in = .slice e_sl) ∧ U (L ℓ) = some N)))
    (hto_ownRel : ∀ (v_in : LLBCVal) (a_in : ctx.carrier τ_in) (H : HiTyRel T GF Eff pc)
      (hres : env.resolve? τ_in = some H),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      SlotCarrierBridgeRel env ctx bridge τ_in a_in →
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner w τ_in v_in ⊢@{IProp GF}
        ∃ a_hi : H.HiTy, ⌜bridge.rel τ_in H hres a_in a_hi⌝ ∗ H.ownRel γt a_hi v_in)
    (hno_res : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → Γ_symB.get? σ₀ = some e₀ →
      ∀ ℓ', e₀.valSym.containsBorrowRes ℓ' = false)
    (hshr_det : ∀ ℓ' snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
      findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ' snap) →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB snap τ₁ a₁ →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB snap τ₂ a₂ →
      τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
    (hdisj_stat : ∀ ℓ' t snap, findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true →
      t.read? Ω = some (.loanShr ℓ' snap) →
      (Ω.withGhostStaticLoans extShrLoans).getStaticLoan? ℓ' = none ∧
      ∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ')
    (hno_slice_symB : ∀ σ₀ el, symValContainsSymBTy σ₀ (.slice el) w → False) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
      ∃ a_in : ctx.carrier τ_in,
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in ∧
          SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a_in := by
  iintro Hpay Hfrac
  cases huns : isUnsizedTarget env τ_in
  · cases hres : env.resolve? τ_in with
    | some H =>
      rw [AnonValMutPayloads.eq_def]; dsimp only
      simp only [huns, Bool.false_eq_true, ↓reduceIte, hres]
      icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ w ρ τ_in v_llbc huns).1 $$ Hfrac with
        ⟨%v_in, %hv, Hfrac_in⟩
      subst hv
      icases Hpay with ⟨%a_in, %p_loc, %⟨hev_in, hbr_in⟩, #Haddr, Hpl, _⟩
      icases hto_ownRel v_in a_in H hres hev_in hbr_in $$ Hfrac_in with ⟨%a_hi, %hrel, Hown⟩
      iexists a_in; isplitr; · ipureintro; exact ⟨hev_in, hbr_in⟩
      iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ τ_in a_in hres a_hi hrel
        ((hU_match a_in hev_in).1 huns H hres))
      iapply (hiLoanMutTok_of_ownHiPlace H γt (L ℓ) p_loc a_hi v_in) $$ Haddr
      unfold HiTyRel.ownHiPlace; iframe Hown Hpl
    | none =>
      icases (AnonValMutPayloads_borrowMut_none_to_loanMutSlotPayload env ctx bridge sglob sglobSig
        L γt slotRes U Ω Γ Γ_symB S env_exec placePin F ℓ w ρ τ_in v_llbc huns hres coh hsym_sub hsymB_sub
        hno_res hshr_det hdisj_stat hno_slice_symB) $$ Hpay Hfrac with ⟨%a_in, %⟨hev_in, hbr_in⟩, HloanPay, _, _⟩
      iexists a_in; isplitr; · ipureintro; exact ⟨hev_in, hbr_in⟩
      iexact HloanPay
  · rw [AnonValMutPayloads.eq_def]; dsimp only
    simp only [huns, ↓reduceIte]
    obtain ⟨H, hres⟩ := huns_res huns
    have hsem : env.resolveSem? τ_in = some H.semInterp := by simp [HiTypeEnv.resolveSem?, hres]
    have huns_I : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
      simpa [isUnsizedTarget, hsem] using huns
    icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ w ρ τ_in v_llbc hsem huns_I).1 $$ Hfrac with
      ⟨%ℓ_w, %p', %v_in, _, #Haddr_w, Hdisj, Hpl, Hfrac_in⟩
    icases Hpay with ⟨%a_in, %⟨hev_in, hbr_in⟩, _⟩
    icases hto_ownRel v_in a_in H hres hev_in hbr_in $$ Hfrac_in with ⟨%a_hi, %hrel, Hown⟩
    iexists a_in; isplitr; · ipureintro; exact ⟨hev_in, hbr_in⟩
    icases Hdisj with (%heq_w | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Haddr_t, #Hpm, %⟨hm_t, hw_t, ha_t, hlen_t, harr_t⟩⟩)
    · subst heq_w
      iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ τ_in a_in hres a_hi hrel
        ((hU_match a_in hev_in).2 huns).1)
      iapply (hiLoanMutTok_of_ownHiPlace H γt (L ℓ) p' a_hi v_in) $$ Haddr_w
      unfold HiTyRel.ownHiPlace; iframe Hown Hpl
    · obtain ⟨hsl, hU_N⟩ := ((hU_match a_in hev_in).2 huns).2 N (by cases w <;> simp_all)
      iapply (LoanMutSlotPayload_of_unsized env ctx bridge L γt slotRes U ℓ ℓ_w τ_in a_in hres a_hi
        p_thin p' N arrMiniTy id off hrel hsl hU_N hm_t hw_t ha_t harr_t)
      isplitr; · iexact Haddr_t
      isplitr; · iexact Haddr_w
      isplitr; · iexact Hpm
      iapply (hiLoanMutTok_of_ownHiPlace H γt ℓ_w p' a_hi v_in) $$ Haddr_w
      unfold HiTyRel.ownHiPlace; iframe Hown Hpl
/-- Mode-A linear extraction (`anonApp? u = none`): extracts `ToAbsBackSyncHeld` for a plain-pointee
    `.borrowMut ℓ w` (`w.hasNoLoansOrBorrows = true`, `EvalSymVal` deterministic on plain `w`) from
    3-branch `AnonValMutPayloads` paired with `OwnValLoanFrac` — zero `mutBorrowToks` from `emp`! -/
theorem AnonValMutPayloads_borrowMut_plain_to_held
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (env_exec : SymExecEnv ctx) {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (placePin : BackSlotKey → List MrPlace) (F : BorShrFracMap) (As : List RegionAbs)
    (ℓ : LLBC.Loan) (w : SymVal) (ρ : RegionVar) (τ_in : SymTy) (v_llbc : LLBCVal)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hsbLeaf : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (hsym_sub : ∀ s τ₀, symValContainsSymTy s τ₀ w → SymStateContainsEnvSymTy Ω s τ₀)
    (hsymB_sub : ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → SymStateContainsEnvSymBTy Ω σ₀ τ_b ∧ Ω.containsSymB σ₀)
    (hsymB_orig : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → Γ_symB.get? σ₀ = some e₀ → e₀.origTy = τ_b)
    (hvals_live : ∀ s τ₀, symValContainsSymTy s τ₀ w → vals_symB s τ₀ = env_exec.vals s τ₀)
    (huns_res : isUnsizedTarget env τ_in = true → ∃ H, env.resolve? τ_in = some H)
    (hU_match : ∀ a_in : ctx.carrier τ_in,
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      (isUnsizedTarget env τ_in = false → ∀ H, env.resolve? τ_in = some H →
        match ovsStripPatternsCore τ_in with | .slice _ => U (L ℓ) = none | _ => True) ∧
      (isUnsizedTarget env τ_in = true →
        (match ovsStripPatternsCore τ_in with | .slice _ => U (L ℓ) = none | _ => True) ∧
        (∀ N : Nat, (match id w with | .slice _ es => es.length = N | _ => True) →
          (∃ e_sl, ovsStripPatternsCore τ_in = .slice e_sl) ∧ U (L ℓ) = some N)))
    (hto_ownRel : ∀ (v_in : LLBCVal) (a_in : ctx.carrier τ_in) (H : HiTyRel T GF Eff pc)
      (hres : env.resolve? τ_in = some H),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      SlotCarrierBridgeRel env ctx bridge τ_in a_in →
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner w τ_in v_in ⊢@{IProp GF}
        ∃ a_hi : H.HiTy, ⌜bridge.rel τ_in H hres a_in a_hi⌝ ∗ H.ownRel γt a_hi v_in)
    (hw_not_lm : ∀ ℓ' ty', w ≠ .loanMut ℓ' ty')
    (hw_not_bm : ∀ ℓ' w', w ≠ .borrowMut ℓ' w')
    (hw_noSymB : w.hasNoSymB = true)
    (hshr_det : ∀ ℓ' snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
      findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ' snap) →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB snap τ₁ a₁ →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB snap τ₂ a₂ →
      τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
    (hdisj_stat : ∀ ℓ' t snap, findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true →
      t.read? Ω = some (.loanShr ℓ' snap) →
      (Ω.withGhostStaticLoans extShrLoans).getStaticLoan? ℓ' = none ∧
      ∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ')
    (hdet : ∀ (a₁ : ctx.carrier τ_in) (ty : SymTy) (a₂ : ctx.carrier ty),
      AbsProjEntry.borrowMut ℓ (.ignored ty) ∈ As.flatMap RegionAbs.entries →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a₁ →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w ty a₂ →
      SlotCarrierBridgeRel env ctx bridge τ_in a₁ →
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a₁ ⊢@{IProp GF}
        ⌜SlotCarrierBridgeRel env ctx bridge ty a₂⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a₂) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
      ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglobSig Ω env_exec.vals As (.borrowMut ℓ w) := by
  have hno_sb : ∀ σ₀ τ_b, ¬ symValContainsSymBTy σ₀ τ_b w := fun σ₀ _ hb => by
    have hc := os_containsSymB_of_symValContains hb
    have hns : ∀ u : SymVal, u.hasNoSymB = true → u.containsSymB σ₀ = false := fun u => by
      induction u using SymVal.ind with
      | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        intro h; simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro h; have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
        rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hm f hf)]
      | _ => intro _; simp [SymVal.containsSymB]
    rw [hns w hw_noSymB] at hc; cases hc
  iintro Hpay Hfrac
  icases AnonValMutPayloads_borrowMut_recombine_loanMutSlotPayload env ctx bridge sglob sglobSig L γt slotRes U Ω
      Γ Γ_symB S env_exec placePin F ℓ w ρ τ_in v_llbc coh hsbLeaf hsym_sub hsymB_sub hsymB_orig
      hvals_live huns_res hU_match hto_ownRel
      (fun σ₀ τ_b _ hb => False.elim (hno_sb σ₀ τ_b hb))
      hshr_det hdisj_stat
      (fun σ₀ el hb => hno_sb σ₀ (.slice el) hb) $$ Hpay Hfrac with ⟨%a_in, %⟨hev_in, hbr_in⟩, HloanPay⟩
  rw [ToAbsBackSyncHeld.eq_def]
  cases w with
  | loanMut ℓ' ty' => exact False.elim (hw_not_lm ℓ' ty' rfl)
  | borrowMut ℓ' w' => exact False.elim (hw_not_bm ℓ' w' rfl)
  | _ =>
    dsimp only
    iintro %ty %a %⟨hmem_As, hev_ty⟩
    iapply (hdet a_in ty a hmem_As hev_in hev_ty hbr_in); iexact HloanPay
/-- Mode-B / Local-Place linear deinitialization to `.bot`:
    Using `SymTyAppCompat.ownPlace_bot_iff` (`ValShare.lean:3635` `evalTyAppPreds_ownPlace_bot`),
    ANY sized `t' : TyApp` (`.base`, `.assoc`, `.poly`, `.polyNoTrees`) converts `live_place_pts_uninit`
    directly into `(evalTyAppPreds κ t').ownPlace γt p .bot` without any `LocalHoleDeinitOk.nested` vacuity (`[P1-G2-2]`)! -/
theorem symTyAppCompat_uninit_to_ownPlace_bot
    {env : HiTypeEnv T GF Eff pc} {τ : SymTy} {t' : TyApp}
    (hcomp : SymTyAppCompat env τ t') (hsized : isUnsizedTarget env τ = false)
    (γt : LLBCThreadId) (p : MrPlace) :
    ∃ (rty : ResolvedTy) (sz : Size) (al : Align),
      TyApp.resolve? T pc env.hκ.toInstCtx t' false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      (live_place_pts_uninit T pc.env p (.own 1) rty.ty ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p .bot) :=
  let ⟨rty, sz, al, hres, hlay, hiff⟩ := hcomp.ownPlace_bot_iff hsized γt p
  ⟨rty, sz, al, hres, hlay, hiff.mpr⟩
/-- Updating `e.origTy` on a `.symB` entry preserves `OwnValLoanFrac` (which reads only `fracMap` and `valSym`). -/
theorem OwnValLoanFrac_congr_symB_origTy
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (σ : SymId) (ty₀ ty₁ τ_sub : SymTy) (v_sub : LLBCVal)
    (e₁ e₂ : SymBValEntry) (heq_val : e₁.valSym = e₂.valSym) (heq_F : e₁.fracMap = e₂.fracMap)
    (hin₁ : e₁.inner = .none) (hin₂ : e₂.inner = .none) (hno : e₁.valSym.hasNoSymB = true) :
    OwnValLoanFrac env L Γ (Γ_symB.insert σ e₁) S γt F (.symB σ ty₀) τ_sub v_sub ⊢@{IProp GF}
      OwnValLoanFrac env L Γ (Γ_symB.insert σ e₂) S γt F (.symB σ ty₁) τ_sub v_sub := by
  have hcb : ∀ s, e₁.valSym.containsSymB s = false := fun s =>
    Bool.eq_false_iff.mpr fun hc => by
      have aux : ∀ w : SymVal, w.containsSymB s = true → w.hasNoSymB = false := by
        intro w; induction w using SymVal.ind with
        | symB _ _ => intro _; simp [SymVal.hasNoSymB]
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          intro h; simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.containsSymB] using h)
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
          rcases h with ⟨f, hf, hcf⟩
          simp only [SymVal.hasNoSymB, Bool.not_eq_false', List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, hf, by simp [ih f hf hcf]⟩
        | _ => intro h; simp [SymVal.containsSymB] at h
      rw [aux e₁.valSym hc] at hno; cases hno
  refine (OwnValLoanFrac_symB_of_get?_none_iff env L Γ (Γ_symB.insert σ e₁) S γt F σ ty₀ τ_sub v_sub
    (SymBValEnv.get?_insert_self _ σ e₁) hin₁).1.trans ?_
  refine .trans ?_ (OwnValLoanFrac_symB_of_get?_none_iff env L Γ (Γ_symB.insert σ e₂) S γt F σ ty₁ τ_sub v_sub
    (SymBValEnv.get?_insert_self _ σ e₂) hin₂).2
  rw [← heq_val, ← heq_F]
  exact (ownValLoanFracCore_congr_ctx env γt false (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s hs => by rw [hcb s] at hs; cases hs)
    (fun s _ hs _ => by rw [hcb s] at hs; cases hs) (fun _ _ => rfl) (fun _ _ => rfl)).1
end LinearToAbsBackSyncHeld
/-! ## Section 4: `SymHole → Ω.abs` Shared-Loan Ledger, Sidecar, & `InterpAbsShrDagEager` Migration (`[P1-G2-5]`) -/
section SharedLoanToAbsMigration

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
/-- Build an eager `OwnAbsShrEntryEager` for `[.loanShr ℓ snap]` with `shrReqs = [(ℓ, 1)]`. -/
theorem OwnAbsShrEntryEager_singleton_loanShr
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal) (f_shr : AbsEntryFrac) :
    let A : RegionAbs := { id := aid, regions, entries := [.loanShr ℓ snap] }
    InterpAbsEntryF env L Γ Γ_symB S γt (.loanShr ℓ snap) f_shr ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt [(ℓ, 1)] A [f_shr] := by
  intro A
  unfold OwnAbsShrEntryEager
  simp only [A, List.zip_cons_cons, List.zip_nil_right, List.filter_cons, AbsProjEntry.isLoanShr,
    ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.filter_nil]
  iintro Hentry
  isplitr; · ipureintro; rfl
  isplitl [Hentry]
  · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hentry]; · iexact Hentry
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · iintro Hpool _
    imodintro; isplitl [Hpool]; · iexact Hpool
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
/-- Partition a `LocalShrLoanLedger` along a predicate `isMoved : LLBC.Loan → Bool` classifying
    which `SymHole`-hosted `.loanShr` roots moved into `As` (`isMoved e.ℓ_root = true`) vs stayed
    in `SymHole`s of `Ω'` (`isMoved e.ℓ_root = false`). -/
theorem localShrLedger_partition_moved
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (isMoved : LLBC.Loan → Bool) :
    l.inv ⊢@{IProp GF}
      ([∗list] e ∈ l.entries.filter (fun e => !isMoved e.ℓ_root), e.retTok) ∗
      ([∗list] e ∈ l.entries.filter (fun e => isMoved e.ℓ_root), e.retTok) := by
  have hp : l.entries.Perm
      (l.entries.filter (fun e => !isMoved e.ℓ_root) ++ l.entries.filter (fun e => isMoved e.ℓ_root)) := by
    generalize l.entries = xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases hm : isMoved x.ℓ_root with
      | false =>
        simp only [List.filter_cons, hm, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
        exact ih.cons x
      | true =>
        simp only [List.filter_cons, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (ih.cons x).trans List.perm_middle.symm
  unfold LocalShrLoanLedger.inv
  iintro H
  icases (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1 $$ H with Hp
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mp
  iexact Hp

/- Any `SymVal` free of `.borrowRes` converts cleanly to `some entries` under `valToAbsEntries?`. -/
mutual
  theorem valToAbsEntries?_isSome_of_noBorrowRes :
      ∀ (v : SymVal), (∀ ℓ, v.containsBorrowRes ℓ = false) → ∃ es, valToAbsEntries? v = some es
    | .borrowRes ℓ _, hno => by have h := hno ℓ; simp [SymVal.containsBorrowRes] at h
    | .box inner, hno => by
      simp only [valToAbsEntries?]; exact valToAbsEntries?_isSome_of_noBorrowRes inner (fun ℓ => by simpa [SymVal.containsBorrowRes] using hno ℓ)
    | .tuple fs, hno | .variant _ _ _ fs, hno | .array _ fs, hno | .slice _ fs, hno => by
      simp only [valToAbsEntries?]; simp only [SymVal.containsBorrowRes, List.any_eq_false] at hno
      exact valListToAbsEntries?_isSome_of_noBorrowRes fs (fun f hf ℓ => Bool.eq_false_iff.mpr fun hc => hno ℓ ⟨f, hf⟩ (List.mem_attach _ _) hc)
    | .symB _ _, _ => by simp only [valToAbsEntries?]; split <;> exact ⟨_, rfl⟩
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .sym _ _, _ | .ignored _, _ | .borrowFake _, _
    | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _ | .borrowShr _ _, _ => by
      simp only [valToAbsEntries?]; exact ⟨_, rfl⟩

  theorem valListToAbsEntries?_isSome_of_noBorrowRes :
      ∀ (fs : List SymVal), (∀ f ∈ fs, ∀ ℓ, f.containsBorrowRes ℓ = false) → ∃ es, valListToAbsEntries? fs = some es
    | [], _ => by simp only [valListToAbsEntries?]; exact ⟨[], rfl⟩
    | f :: fs, hno => by
      obtain ⟨e₁, he₁⟩ := valToAbsEntries?_isSome_of_noBorrowRes f (hno f (.head _))
      obtain ⟨e₂, he₂⟩ := valListToAbsEntries?_isSome_of_noBorrowRes fs (fun g hg => hno g (.tail _ hg))
      exact ⟨e₁ ++ e₂, by simp [valListToAbsEntries?, he₁, he₂]⟩
end
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ovs_noBorrowRes_of_hasResBorrow_false :
    ∀ w : SymVal, w.hasResBorrow = false → ∀ ℓ, w.containsBorrowRes ℓ = false := by
  intro w; induction w using SymVal.ind with
  | borrowRes _ _ => intro h; simp [SymVal.hasResBorrow] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h ℓ; simpa [SymVal.containsBorrowRes] using ih (by simpa [SymVal.hasResBorrow] using h) ℓ
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h ℓ; simp only [SymVal.hasResBorrow, List.any_eq_false] at h
    simp only [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨f, hf⟩ hm
    exact Bool.eq_false_iff.mp (ih f hf (Bool.eq_false_iff.mpr (h ⟨f, hf⟩ hm)) ℓ)
  | _ => intro _ _; simp [SymVal.containsBorrowRes]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ovs_noBorrowRes_of_noLB :
    ∀ w : SymVal, w.hasNoLoansOrBorrows = true → ∀ ℓ, w.containsBorrowRes ℓ = false := by
  intro w; induction w using SymVal.ind with
  | borrowRes _ _ => intro h0; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at h0
  | box _ ih =>
    intro h0 ℓ; have ⟨hnl, hnb⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h0
    simpa [SymVal.containsBorrowRes] using ih ((SymVal.hasNoLoansOrBorrows_iff _).mpr
      ⟨by simpa [SymVal.hasLoans] using hnl, by simpa [SymVal.hasBorrows] using hnb⟩) ℓ
  | borrowMut _ _ _ => intro h0; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at h0
  | loanShr _ _ _ => intro h0; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at h0
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h0 ℓ; have ⟨hnl, hnb⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h0
    simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false] at hnl hnb
    simp only [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨f, hf⟩ _
    exact Bool.eq_false_iff.mp (ih f hf ((SymVal.hasNoLoansOrBorrows_iff f).mpr
      ⟨Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩ (List.mem_attach _ _)),
       Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩ (List.mem_attach _ _))⟩) ℓ)
  | _ => intro _ _; simp [SymVal.containsBorrowRes]
mutual
  /- `ToAbs` has zero `.borrowRes` constructors, so any value promoted by `ToAbs` is `.borrowRes`-free. -/
  theorem toAbs_noBorrowRes {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
        ∀ ℓ, v.containsBorrowRes ℓ = false
    | _, _, .empty hno, ℓ => ovs_noBorrowRes_of_noLB _ hno ℓ
    | _, _, .borrowFake _, _ => by simp [SymVal.containsBorrowRes]
    | _, _, .container hfs hinner, ℓ => by
      have hm := toAbsList_noBorrowRes hinner
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (simp only [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨f, hf⟩ _; exact Bool.eq_false_iff.mp (hm f hf ℓ))
    | _, _, .box hinner, ℓ => by simpa [SymVal.containsBorrowRes] using toAbs_noBorrowRes hinner ℓ
    | _, _, .sharedLoan _ _ _ snap _ hnoRes, ℓ => by
      simpa [SymVal.containsBorrowRes] using ovs_noBorrowRes_of_hasResBorrow_false snap hnoRes ℓ
    | _, _, .sharedBorrow _ _ _ _ _, _ | _, _, .mutLoan _ _ _ _ _, _ | _, _, .symB _ _ _ _ _ _ _, _ => by
      simp [SymVal.containsBorrowRes]
    | _, _, .mutBorrow _ _ _ hinner _ _ _, ℓ => by simpa [SymVal.containsBorrowRes] using toAbs_noBorrowRes hinner ℓ

  theorem toAbsList_noBorrowRes {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts fs As →
        ∀ f ∈ fs, ∀ ℓ, f.containsBorrowRes ℓ = false
    | _, _, .nil, _, hmem, _ => by cases hmem
    | _, _, .cons hd tl _, f, hf, ℓ =>
      (List.mem_cons.mp hf).elim (fun h => h ▸ toAbs_noBorrowRes hd ℓ) (fun h => toAbsList_noBorrowRes tl f h ℓ)
end
/-- Convert a moved `(e : LocalShrLoanLedgerEntry, s : LocalShrSidecarEntry)` pair directly into
    an `AbsShrSidecarEntry` via `AbsShrSidecarEntry.mkOfLocalAddr` (`addrPin? := some (e.ℓ_phys, e.place)`). -/
noncomputable def localShr_to_absShrSidecarEntry
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (aid : AbsId)
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (valEntries : List AbsProjEntry)
    (_h1 : s.ℓ_phys = e.ℓ_phys) (_h2 : s.place = e.place) (h6 : s.pin = e.pin)
    (hval : valToAbsEntries? e.snap = some valEntries) :
    AbsShrSidecarEntry T GF Eff pc env γt :=
  AbsShrSidecarEntry.mkOfLocalAddr aid e.ℓ_root e.ℓ_phys e.place e.snap e.τ_snap valEntries e.pin e.F_snap
    L Γ Γ_symB S hval (h6 ▸ s.hdf_compound) (by
      iintro #Haddr Htok Hpool
      imod (e.unshareWand ⊤ (↑unsyncN)) $$ %(CoPset.subseteq_top) Htok Haddr Hpool with
        ⟨%v', %hshr, _, Hsn, Hpool'⟩
      imodintro; iexists v'
      isplitr; · { ipureintro; exact hshr }
      isplitl [Hsn]
      · cases hos : e.pin.ownsSnap with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        | true =>
          simp only [↓reduceIte]; iapply (e.ownSnapToFrac v'); iexact Hsn
      · iexact Hpool')
/-- Erase all moved `.loanShr` roots (`isMoved s.ℓ_root = true`) from `LocalShrSidecar`,
    preserving `Covers` (both `none` and `some pins`) for the filtered `keptEntries` ledger! -/
def LocalShrSidecar.filterKept {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : LocalShrSidecar T GF Eff pc env γt) (isMoved : LLBC.Loan → Bool) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.filter (fun s => !isMoved s.ℓ_root)
  nodupRoot := side.nodupRoot.sublist (List.filter_sublist.map _)
theorem LocalShrSidecar.Covers_filterKept
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc' F_anon' F_abs' complSyms'}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hcov : side.Covers ledger addrPins?) (isMoved : LLBC.Loan → Bool)
    (hkept : ∀ e' ∈ ledger'.entries, isMoved e'.ℓ_root = false ∧
      ∃ e ∈ ledger.entries,
        e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
        e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
        e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    (side.filterKept isMoved).Covers ledger' addrPins? := by
  have hbase : (side.filterKept isMoved).Covers ledger' := by
    intro e' he'
    obtain ⟨hnm, e, he, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hkept e' he'
    obtain ⟨s, hs, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hcov.lookup he
    refine ⟨s, List.mem_filter.mpr ⟨hs, by simp [b1, a1, hnm]⟩,
      b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
      b7.trans a7, fun v => (b8 v).trans (a8 v)⟩
  cases addrPins? with
  | none => exact hbase
  | some pins =>
    exact ⟨hbase, fun s hs => hcov.mem_addrPins (List.mem_filter.mp hs).1⟩
/-- Convert a flat `InterpAbsEntriesF` resource directly into an eager `OwnAbsShrEntryEager`. -/
theorem OwnAbsShrEntryEager_of_toAbs_entriesF
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) (reqs : List (LLBC.Loan × Qp)) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs A fs := by
  have hp : (A.entries.zip fs).Perm
      ((A.entries.zip fs).filter (fun p => p.1.isLoanShr) ++
       (A.entries.zip fs).filter (fun p => !p.1.isLoanShr)) := by
    generalize A.entries.zip fs = xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases h : x.1.isLoanShr with
      | true =>
        simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
        exact ih.cons x
      | false =>
        simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (ih.cons x).trans List.perm_middle.symm
  unfold InterpAbsEntriesF OwnAbsShrEntryEager
  iintro ⟨%hlen, Hlist⟩
  isplitr; · ipureintro; exact hlen
  icases (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1 $$ Hlist with Hperm
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hperm with ⟨Hl, Hnl⟩
  isplitl [Hl]; · iexact Hl
  cases reqs with
  | nil => iexact Hnl
  | cons _ _ =>
    iintro Hpool _; imodintro; iframe Hpool Hnl
theorem OwnAbsShrEntryEager_of_nil_shrReqs
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs :=
  OwnAbsShrEntryEager_of_toAbs_entriesF env L Γ Γ_symB S γt A fs []
/-- Lift `InterpAbsDag` with `F_abs_dag` directly to `F_abs'` when entry lengths match. -/
theorem InterpAbsDag_congr_toAbs_F_abs
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (ectx : EdgeResCtx ctx GF) (edges : List (HandoffEdge ctx GF))
    (F_abs_dag F_abs' : AbsId → List AbsEntryFrac) (Ω_mid : SymState) (As : List RegionAbs) (env' : SymExecEnv ctx)
    (hF_len_dag : ∀ B ∈ (Ω_mid.pushAbsList As).abs, B.entries.length = (F_abs_dag B.id).length)
    (hF_len' : ∀ B ∈ (Ω_mid.pushAbsList As).abs, B.entries.length = (F_abs' B.id).length) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs_dag (Ω_mid.pushAbsList As) env' ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs' (Ω_mid.pushAbsList As) env' := by
  unfold InterpAbsDag
  iintro ⟨%hpure, Hlist⟩
  isplitr; · ipureintro; exact hpure
  iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_} {B} hm =>
    OwnAbsDagEntry_congr_fs_len env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges B
      (hF_len_dag B (List.mem_of_getElem? hm)) (hF_len' B (List.mem_of_getElem? hm)))
  iexact Hlist
/-- 4-field Phase-2 `CallShrWandsBag.fAbsFreeCoherent` preservation across any transition keeping `Ω'.abs = Ω.abs`. -/
theorem CallShrWandsBag_fAbsFreeCoherent_of_abs_eq
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (habs : Ω'.abs = Ω.abs)
    (hloans_sub : ∀ ℓ, Ω'.containsLoan ℓ → Ω.containsLoan ℓ) :
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs F_abs_free bag := by
  have hwl : ∀ ws, CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf Ω' ws bag.relays := fun ws h => by
    induction ws with
    | nil => trivial
    | cons w ws ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      refine ⟨h1, h2, h3, h4, fun p hp hc => ?_, h6, h7, fun p h1' h2' => ?_, ih h9⟩
      · obtain ⟨hdisj, hret⟩ := h5 p hp hc
        exact ⟨hdisj.imp (fun ⟨A, hA, hid, sn, hm⟩ => ⟨A, habs.symm ▸ hA, hid, sn, hm⟩) id, hret⟩
      · rcases h8 p h1' h2' with ⟨A, hA, hid, sn, hm⟩ | hr
        · exact Or.inl ⟨A, habs.symm ▸ hA, hid, sn, hm⟩
        · exact Or.inr hr
  refine ⟨fun w hw p hp hnc => ?_,
    ⟨hf.2.1.1, fun r hr => let ⟨hnc, hsum⟩ := hf.2.1.2 r hr; ⟨fun hc' => hnc (hloans_sub r.ℓ_root hc'), hsum⟩⟩,
    fun B hB => hf.2.2.1 B (habs ▸ hB), hwl bag.wands hf.2.2.2⟩
  · obtain ⟨A₀, hA₀, hid, ty, hget⟩ := hf.1 w hw p hp hnc
    exact ⟨A₀, habs.symm ▸ hA₀, hid, ty, hget⟩
/-- 4-field Phase-2 `CallShrWandsBag.fAbsFreeCoherent` preservation across `Ω₁.pushAbsList As`. -/
theorem CallShrWandsBag_fAbsFreeCoherent_pushAbsList_p2
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω₁ : SymState} {As : List RegionAbs} {F_abs F_abs_free F_abs' F_abs_free' : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt} (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (habs_m : Ω₁.abs = Ω.abs) (hloans_sub : ∀ ℓ, (Ω₁.pushAbsList As).containsLoan ℓ → Ω.containsLoan ℓ)
    (hfresh_Ω : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hold : ∀ B ∈ Ω.abs, F_abs' B.id = F_abs B.id ∧ F_abs_free' B.id = F_abs_free B.id)
    (hnew : ∀ A ∈ As, (∀ f ∈ F_abs' A.id, f ≠ .parked) ∧
      F_abs_free' A.id = F_abs' A.id ∧ (F_abs' A.id).length = A.entries.length) :
    CallShrWandsBag.fAbsFreeCoherent (Ω₁.pushAbsList As) F_abs' F_abs_free' bag := by
  have hwl : ∀ ws, CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf (Ω₁.pushAbsList As) ws bag.relays := fun ws h => by
    induction ws with
    | nil => trivial
    | cons w ws ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      refine ⟨h1, h2, h3, h4, fun p hp hc => ?_, h6, h7, fun p h1' h2' => ?_, ih h9⟩
      · obtain ⟨hdisj, hret⟩ := h5 p hp hc
        exact ⟨hdisj.imp (fun ⟨A, hA, hid, sn, hm⟩ => ⟨A, by simp [SymState.pushAbsList, habs_m, hA], hid, sn, hm⟩) id, hret⟩
      · rcases h8 p h1' h2' with ⟨A, hA, hid, sn, hm⟩ | hr
        · exact Or.inl ⟨A, by simp [SymState.pushAbsList, habs_m, hA], hid, sn, hm⟩
        · exact Or.inr hr
  refine ⟨fun w hw p hp hnc => ?_,
    ⟨hf.2.1.1, fun r hr =>
      let ⟨hnc, hsum⟩ := hf.2.1.2 r hr
      ⟨fun hc' => hnc (hloans_sub r.ℓ_root hc'), hsum⟩⟩,
    fun B hB => ?_, hwl bag.wands hf.2.2.2⟩
  · obtain ⟨A₀, hA₀, hid, ty, hget⟩ := hf.1 w hw p hp hnc
    exact ⟨A₀, by simp [SymState.pushAbsList, habs_m, hA₀], hid, ty, hget⟩
  · rcases List.mem_append.mp (by simpa [SymState.pushAbsList, habs_m] using hB) with hB₀ | hA
    · obtain ⟨he1, he2⟩ := hold B hB₀
      rw [he1, he2]; exact hf.2.2.1 B hB₀
    · obtain ⟨hnp, heq_f, hlen⟩ := hnew B hA
      have hno_park : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid ≠ B.id :=
        fun w hw p hp hnc haid => by
          obtain ⟨A₀, hA₀, hid, _⟩ := hf.1 w hw p hp hnc
          exact hfresh_Ω B hA ⟨A₀, hA₀, hid.trans haid⟩
      have hpark0 : ∀ idx, bag.parkedActiveFracAt B.id idx = 0 := fun idx => by
        unfold CallShrWandsBag.parkedActiveFracAt
        suffices hl : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
            (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid ≠ B.id) →
            (ws.flatMap fun w => w.parkedIn.map fun p =>
              if !p.isCancelled && p.aid == B.id && p.idx == idx then p.q_in.val else 0).sum = 0 from hl bag.wands hno_park
        intro ws hws; induction ws with
        | nil => rfl
        | cons w ws ih =>
          rw [List.flatMap_cons, List.sum_append, ih (fun w' hw' => hws w' (.tail _ hw')), Rat.add_zero]
          refine os_rat_sum_eq_zero _ _ fun p hp => ?_
          cases hc : p.isCancelled
          · simp [beq_false_of_ne (hws w (.head _) p hp hc)]
          · simp
      refine ⟨hnp, hlen, (congrArg List.length heq_f).trans hlen, fun idx e _ => ?_⟩
      cases e with
      | borrowShr ℓ_in _ =>
        exact ⟨fun w hw p hp hnc haid _ => False.elim (hno_park w hw p hp hnc haid),
          Or.inl ⟨hpark0 idx, by rw [heq_f]⟩⟩
      | _ => rw [heq_f]
/-- Migrate `SymHole`-hosted `.loanShr` roots inside `v` (`ToAbs krate sc.opaqueAdts v As`)
    from `(wit.ledger, wit.localShrSide)` into `(absLedger', absShrSide')` (`[P1-G2-5]`),
    preserving `wit.shrReqs` (`= []` globally via `wit.shrReqsNil`), `InterpAbsShrDagEager` pure
    obligations, `Covers`, and `cancelledFracSym` sums! -/
theorem localAndAbsShrLedger_migrate_toAbs_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω Ω_mid : SymState} {env_exec : SymExecEnv sc.ctx} {v : SymVal} {As : List RegionAbs}
    (wit : CharonStateWit sc γt Ω env_exec)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (F_abs' : AbsId → List AbsEntryFrac) (complSyms' : List SymId)
    {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide : wit.localShrSide.Covers wit.ledger addrPins?)
    (habsSide : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) addrPins?)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (_hfr_As : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id) (habs_m : Ω_mid.abs = Ω.abs)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω_mid.pushAbsList As))
    (hhosted_loc_rev : ∀ ℓ, SymHoleHostedLoanShr (Ω_mid.pushAbsList As) ℓ →
      SymHoleHostedLoanShr Ω ℓ ∧ v.containsLoanShr ℓ = false)
    (hhosted_loc_kept : ∀ e ∈ wit.ledger.entries, v.containsLoanShr e.ℓ_root = false →
      ∃ h : SymHole, h.read? (Ω_mid.pushAbsList As) = some (.loanShr e.ℓ_root e.snap))
    (hshr_in_v : ∀ ℓ, v.containsLoanShr ℓ = true → SymHoleHostedLoanShr Ω ℓ)
    (hnoRes_snap : ∀ e ∈ wit.ledger.entries, v.containsLoanShr e.ℓ_root = true →
      ∀ ℓ', e.snap.containsBorrowRes ℓ' = false)
    (hsum_phys : ∀ ℓ_phys,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate (Ω_mid.pushAbsList As) wit.Γ_symB wit.L F_loc' F_anon' F_abs' ℓ_phys complSyms' =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms)
    (hsum_sym : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate (Ω_mid.pushAbsList As) wit.Γ_symB F_loc' F_anon' F_abs' ℓ_r complSyms' =
        stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms)
    (hsh_pres : ∀ ℓ_root ℓ_phys,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω_mid.pushAbsList As) wit.Γ_symB wit.L F_loc' F_anon' F_abs' ℓ_root ℓ_phys complSyms') :
    let Ω' := Ω_mid.pushAbsList As
    ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' complSyms')
      (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' wit.shrReqs complSyms' wit.callShrBag.cancelledFracSym)
      (localShrSide' : LocalShrSidecar T GF Eff pc sc.env γt)
      (absShrSide' : AbsShrSidecar T GF Eff pc sc.env γt),
      (wit.ledger.inv ∗ wit.absLedger.inv ⊢@{IProp GF} ledger'.inv ∗ absLedger'.inv) ∧
      (((Ω'.abs.flatMap fun B => wit.shrReqs B.id).map Prod.fst).Nodup) ∧
      (∀ B ∈ Ω'.abs, ∀ p ∈ wit.shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries) ∧
      (∀ bid, Ω'.AbsIdFresh bid → wit.shrReqs bid = []) ∧
      (∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true ∧ e'.snap ∈ wit.ledger.entries.map (·.snap) ∧
        ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy) ∧
      localShrSide'.Covers ledger' addrPins? ∧
      absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) addrPins? ∧
      (∀ s ∈ absShrSide'.entries,
        (s ∈ wit.absShrSide.entries ∧ ∀ A ∈ As, ∀ sn, .loanShr s.ℓ_root sn ∉ A.entries) ∨
        (∃ e ∈ wit.ledger.entries, v.containsLoanShr e.ℓ_root = true ∧
          s.ℓ_root = e.ℓ_root ∧ s.snap = e.snap ∧ s.pin = e.pin ∧
          s.L₀ = wit.L ∧ s.Γ₀ = wit.Γ ∧ s.Γ_symB₀ = wit.Γ_symB ∧ s.S₀ = wit.S)) := by
  intro Ω'
  have hΩ'_abs : Ω'.abs = Ω.abs ++ As := by simp [Ω', SymState.pushAbsList, habs_m]
  have hnd_filt : ∀ {α : Type _} (f : α → LLBC.Loan) (p : α → Bool) (xs : List α),
      (xs.map f).Nodup → ((xs.filter p).map f).Nodup := fun f p xs hnd => by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.filter_cons]; split
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => hnd.1 (let ⟨y, hy, he⟩ := List.mem_map.mp hm; he ▸ List.mem_map_of_mem (List.mem_filter.mp hy).1), ih hnd.2⟩
      · exact ih hnd.2
  let isMoved : LLBC.Loan → Bool := fun ℓ => v.containsLoanShr ℓ
  let keptList := wit.ledger.entries.filter (fun e => !isMoved e.ℓ_root)
  let movedRaw := wit.ledger.entries.filter (fun e => isMoved e.ℓ_root)
  let hasLoanInAs : LLBC.Loan → RegionAbs → Bool := fun ℓ A =>
    A.entries.any fun en => match en with | .loanShr ℓ' _ => ℓ' == ℓ | _ => false
  let movedAbsList := movedRaw.filter (fun e => As.any (hasLoanInAs e.ℓ_root))
  let qTotOf : ∀ e ∈ movedAbsList, Qp := fun e he =>
    let hm_e : e ∈ wit.ledger.entries := (List.mem_filter.mp (List.mem_filter.mp he).1).1
    let q_r := e.q_ret.get (hqret e hm_e)
    let s_sym := stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' F_abs' e.ℓ_root complSyms'
    let c_sym := wit.callShrBag.cancelledFracSym e.ℓ_root
    ⟨q_r.val + s_sym + c_sym, by
      have h1 : 0 ≤ s_sym := by
        have habs_p : ∀ B : RegionAbs, 0 ≤ absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id e.ℓ_root B.entries := fun B => by
          unfold absProjBorrowsShrFracSum
          refine os_rat_sum_nonneg _ _ fun en _ => ?_
          cases en with
          | projBorrows _ _ _ =>
            dsimp only; split
            · exact Rat.add_nonneg (typedValShrFracSum_nonneg _ id _ _ _ _ _) (symBInnerFracSum_nonneg _ id _ _ _)
            · exact Rat.le_refl
          | _ => exact Rat.le_refl
        have hcomp_p : 0 ≤ complSymsShrFracSum sc.env.krate wit.Γ_symB id e.ℓ_root complSyms' := by
          unfold complSymsShrFracSum
          refine os_rat_sum_nonneg _ _ fun _ _ => ?_
          split
          · exact Rat.add_nonneg (typedValShrFracSum_nonneg _ id _ _ _ _ _) (symBInnerFracSum_nonneg _ id _ _ _)
          · exact Rat.le_refl
        unfold s_sym stateShrFracSumSym stateShrFracSumPhys
        refine Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg ?_ ?_) ?_) hcomp_p
        · refine os_rat_sum_nonneg _ _ fun ⟨_, s⟩ _ => ?_
          cases s with
          | dead _ => exact Rat.le_refl
          | live w => exact Rat.add_nonneg (valShrFracSum_nonneg _ id _ _ w) (valSymBShrFracSum_nonneg _ _ id _ w)
        · exact os_rat_sum_nonneg _ _ fun ⟨_, w⟩ _ =>
            Rat.add_nonneg (valShrFracSum_nonneg _ id _ _ w) (valSymBShrFracSum_nonneg _ _ id _ w)
        · exact os_rat_sum_nonneg _ _ fun B _ =>
            Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg _ id _ _ _) (habs_p B))
              (absEntriesSymBShrFracSum_nonneg _ _ id _ _ _)
      have h2 := wit.callShrBag.cancelledFracSym_nonneg e.ℓ_root
      have h0 : 0 < q_r.val := q_r.2; grind⟩
  have hatt_val : ∀ {α : Type _} (ys : List α), ys.attach.map Subtype.val = ys := fun ys => by
    induction ys with | nil => rfl | cons y ys ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]
  have hatt_proj : ∀ {α β γ : Type _} (ys : List α) (g : {x // x ∈ ys} → β) (p : β → γ) (f : α → γ),
      (∀ x, p (g x) = f x.1) → (ys.attach.map g).map p = ys.map f := fun ys g p f hfg => by
    have hsub : ∀ us : List {x // x ∈ ys}, (us.map g).map p = (us.map Subtype.val).map f := fun us => by
      induction us with | nil => rfl | cons u us ih => simp [hfg u, ih]
    rw [hsub, hatt_val]
  have hatt_sep : ∀ {α β : Type _} (ys : List α) (g : {x // x ∈ ys} → β) (Φ : α → IProp GF) (Ψ : β → IProp GF),
      (∀ x, Φ x.1 ⊢@{IProp GF} Ψ (g x)) → ([∗list] x ∈ ys, Φ x) ⊢@{IProp GF} ([∗list] y ∈ ys.attach.map g, Ψ y) :=
    fun ys g Φ Ψ hfg => by
      conv => lhs; rw [← hatt_val ys]
      rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map]
      exact BigSepL.bigSepL_mono (PROP := IProp GF) fun {_} {u} _ => hfg u
  have hopt_qp : ∀ (o : Option Qp) (ho : o.isSome = true), optQpVal o = (o.get ho).val :=
    fun | none, h => by simp at h | some _, _ => rfl
  let aidOf : ∀ e ∈ movedAbsList, AbsId := fun e he =>
    ((As.find? (hasLoanInAs e.ℓ_root)).get
      (by obtain ⟨A, hA, hm⟩ := List.any_eq_true.mp (List.mem_filter.mp he).2; exact List.find?_isSome.mpr ⟨A, hA, hm⟩)).id
  have hnd_mov : (movedAbsList.map LocalShrLoanLedgerEntry.ℓ_root).Nodup :=
    hnd_filt LocalShrLoanLedgerEntry.ℓ_root _ _ (hnd_filt LocalShrLoanLedgerEntry.ℓ_root _ _ wit.ledger.nodupRoot)
  let keptEntries : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' complSyms') :=
    keptList.attach.map fun ⟨e, he⟩ =>
      have hm_e := (List.mem_filter.mp he).1
      have hnv : v.containsLoanShr e.ℓ_root = false := by simpa [isMoved] using (List.mem_filter.mp he).2
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys,
        pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap, ownSnapRel := e.ownSnapRel,
        hosted := hhosted_loc_kept e hm_e hnv, hL := e.hL, hS := e.hS,
        hsum := by rw [hsum_phys e.ℓ_phys]; exact e.hsum,
        hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand,
        ownSnapToFrac := e.ownSnapToFrac }
  have hkept_map : keptEntries.map LocalShrLoanLedgerEntry.ℓ_root = keptList.map LocalShrLoanLedgerEntry.ℓ_root :=
    hatt_proj keptList _ _ _ fun _ => rfl
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    { entries := keptEntries
      nodupRoot := hkept_map ▸ hnd_filt LocalShrLoanLedgerEntry.ℓ_root _ _ wit.ledger.nodupRoot
      covers := fun ℓ_r hcov => by
        obtain ⟨hcov0, hnv⟩ := hhosted_loc_rev ℓ_r hcov
        obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r hcov0
        exact ⟨_, List.mem_map.mpr ⟨⟨e, List.mem_filter.mpr ⟨he, by simp [isMoved, hnv]⟩⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  let movedEntries : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' wit.shrReqs complSyms' wit.callShrBag.cancelledFracSym) :=
    movedAbsList.attach.map fun ⟨e, he⟩ =>
      have hm_e : e ∈ wit.ledger.entries := (List.mem_filter.mp (List.mem_filter.mp he).1).1
      have hA_some : (As.find? (hasLoanInAs e.ℓ_root)).isSome = true := by
        obtain ⟨A, hA, hm⟩ := List.any_eq_true.mp (List.mem_filter.mp he).2; exact List.find?_isSome.mpr ⟨A, hA, hm⟩
      let A_wit := (As.find? (hasLoanInAs e.ℓ_root)).get hA_some
      have hfind_eq : As.find? (hasLoanInAs e.ℓ_root) = some A_wit := (Option.some_get hA_some).symm
      have hA_in : A_wit ∈ As := List.mem_of_find?_eq_some hfind_eq
      have hA_ent : ∃ snap, .loanShr e.ℓ_root snap ∈ A_wit.entries := by
        have hpr : hasLoanInAs e.ℓ_root A_wit = true := List.find?_some hfind_eq
        obtain ⟨en, hen, hme⟩ := List.any_eq_true.mp hpr
        cases en with | loanShr ℓ' sn => simp only [beq_iff_eq] at hme; exact ⟨sn, hme ▸ hen⟩ | _ => simp at hme
      { aid := aidOf e he, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := e.q_ret, q_tot := qTotOf e he
        hosted := ⟨A_wit, hΩ'_abs ▸ List.mem_append_right _ hA_in, rfl, hA_ent⟩
        hL := e.hL, hS := e.hS
        hq_tot := fun _ _ _ _ _ hq => by simp [shrReqsLookup] at hq
        hscaledQtot := fun hsc => by
          obtain ⟨s, _, _, _, _, _, _, _, hpin_eq, _⟩ := hlocSide.lookup hm_e
          rw [← hpin_eq, s.hnotScaled] at hsc; cases hsc
        hsum := by dsimp only [qTotOf]; rw [hopt_qp e.q_ret (hqret e hm_e)] }
  let absLedger_old_tr : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' wit.shrReqs complSyms' wit.callShrBag.cancelledFracSym) :=
    wit.absLedger.entries.attach.map fun ⟨e, _⟩ =>
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := e.q_ret, q_tot := e.q_tot
        hosted := let ⟨B, hB, hid, sn, hm⟩ := e.hosted; ⟨B, hΩ'_abs ▸ List.mem_append_left _ hB, hid, sn, hm⟩
        hL := e.hL, hS := e.hS
        hq_tot := fun _ _ _ _ _ hq => by simp [shrReqsLookup] at hq
        hscaledQtot := e.hscaledQtot
        hsum := by rw [hsum_sym e.ℓ_root]; exact e.hsum }
  have hmoved_map : movedEntries.map AbsShrLoanLedgerEntry.ℓ_root = movedAbsList.map LocalShrLoanLedgerEntry.ℓ_root :=
    hatt_proj movedAbsList _ _ _ fun _ => rfl
  have hold_map : absLedger_old_tr.map AbsShrLoanLedgerEntry.ℓ_root = wit.absLedger.entries.map AbsShrLoanLedgerEntry.ℓ_root :=
    hatt_proj wit.absLedger.entries _ _ _ fun _ => rfl
  have hdisj_abs_mov : ∀ ℓ ∈ movedAbsList.map LocalShrLoanLedgerEntry.ℓ_root, ℓ ∉ wit.absLedger.entries.map AbsShrLoanLedgerEntry.ℓ_root := fun ℓ h1 h2 => by
    rw [List.mem_map] at h1 h2; rcases h1 with ⟨e1, he1, rfl⟩; rcases h2 with ⟨e2, he2, heq⟩
    obtain ⟨B, hB, _, sn, hmB⟩ := e2.hosted
    obtain ⟨A, hA, hma⟩ := List.any_eq_true.mp (List.mem_filter.mp he1).2
    obtain ⟨en, hen, hme⟩ := List.any_eq_true.mp hma
    cases en with
    | loanShr ℓ' _ =>
      simp only [beq_iff_eq] at hme
      have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω').mp hwf'.partialWF.uniqueLoanDefs e1.ℓ_root
      have hc_abs := SymState.count_allLoanDefs_eq Ω' e1.ℓ_root
      have hpB : 0 < (shrLoansInAbs B).count e1.ℓ_root :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, heq ▸ hmB, (mem_shrLoansInAbsEntry_iff e1.ℓ_root _).mpr (by simp [AbsProjEntry.containsLoanShr])⟩)
      have hpA : 0 < (shrLoansInAbs A).count e1.ℓ_root :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, hen, (mem_shrLoansInAbsEntry_iff e1.ℓ_root _).mpr (by simp [AbsProjEntry.containsLoanShr, hme])⟩)
      have : 2 ≤ (Ω'.abs.flatMap shrLoansInAbs).count e1.ℓ_root := by
        rw [hΩ'_abs, List.flatMap_append, List.count_append]
        have := count_le_flatMap_of_mem shrLoansInAbs hB e1.ℓ_root
        have := count_le_flatMap_of_mem shrLoansInAbs hA e1.ℓ_root; omega
      simp only [SymState.AtMostOneLoanDef] at hat; omega
    | _ => simp at hme
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' wit.shrReqs complSyms' wit.callShrBag.cancelledFracSym :=
    { entries := movedEntries ++ absLedger_old_tr
      nodupRoot := by
        rw [List.map_append]
        exact List.nodup_append.mpr ⟨hmoved_map ▸ hnd_mov, hold_map ▸ wit.absLedger.nodupRoot,
          fun a h1 _ h2 heq => by subst heq; exact hdisj_abs_mov a (hmoved_map ▸ h1) (hold_map ▸ h2)⟩
      covers := fun ℓ_r ⟨B, hB, sn, hm⟩ => by
        rw [hΩ'_abs] at hB; rcases List.mem_append.mp hB with hB | hA
        · obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r ⟨B, hB, sn, hm⟩
          exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩), rfl⟩
        · have hcv : v.containsLoanShr ℓ_r = true := (mem_shrLoansInVal_iff ℓ_r v).mp (List.count_pos_iff.mp (by
            rw [← (ToAbs.counts htoAbs).2.2.1 ℓ_r]
            exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hA, List.mem_flatMap.mpr ⟨_, hm, (mem_shrLoansInAbsEntry_iff ℓ_r _).mpr (by simp [AbsProjEntry.containsLoanShr])⟩⟩)))
          obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r (hshr_in_v ℓ_r hcv)
          exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨⟨e, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he, hcv⟩,
            List.any_eq_true.mpr ⟨B, hA, List.any_eq_true.mpr ⟨.loanShr e.ℓ_root sn, hm, by simp⟩⟩⟩⟩, List.mem_attach _ _, rfl⟩), rfl⟩ }
  let localShrSide' := wit.localShrSide.filterKept isMoved
  have hlocSide' : localShrSide'.Covers ledger' addrPins? :=
    LocalShrSidecar.Covers_filterKept hlocSide isMoved fun e' he' => by
      simp only [ledger', keptEntries, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
      rcases he' with ⟨e, he, rfl⟩
      obtain ⟨he_in, hnm⟩ := List.mem_filter.mp he
      exact ⟨by simpa using hnm, e, he_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  let movedSideEntries : List (AbsShrSidecarEntry T GF Eff pc sc.env γt) :=
    movedAbsList.attach.map fun ⟨e, he⟩ =>
      have hm_e : e ∈ wit.ledger.entries := (List.mem_filter.mp (List.mem_filter.mp he).1).1
      have hcv : v.containsLoanShr e.ℓ_root = true := (List.mem_filter.mp (List.mem_filter.mp he).1).2
      have hex_s : (wit.localShrSide.entries.find? (fun s => s.ℓ_root == e.ℓ_root)).isSome = true := by
        obtain ⟨s, hs, h1, _⟩ := hlocSide.lookup hm_e; exact List.find?_isSome.mpr ⟨s, hs, beq_iff_eq.mpr h1⟩
      let s_loc := (wit.localShrSide.entries.find? (fun s => s.ℓ_root == e.ℓ_root)).get hex_s
      have hfind_s : wit.localShrSide.entries.find? (fun s => s.ℓ_root == e.ℓ_root) = some s_loc := (Option.some_get hex_s).symm
      have hs_cov : s_loc.ℓ_phys = e.ℓ_phys ∧ s_loc.place = e.place ∧ s_loc.pin = e.pin := by
        obtain ⟨s₀, hs₀, b1, b2, b3, _, _, _, b7, _⟩ := hlocSide.lookup hm_e
        have heq_s : s_loc = s₀ := by
          have hs1 := List.mem_of_find?_eq_some hfind_s
          have hbeq_s : (s_loc.ℓ_root == e.ℓ_root) = true :=
            List.find?_some (p := fun s => LocalShrSidecarEntry.ℓ_root s == e.ℓ_root) hfind_s
          have hb : s_loc.ℓ_root = s₀.ℓ_root := (beq_iff_eq.mp hbeq_s).trans b1.symm
          have hnd_inj : ∀ (xs : List (LocalShrSidecarEntry T GF Eff pc sc.env γt)) {x y},
              (xs.map (·.ℓ_root)).Nodup → x ∈ xs → y ∈ xs → x.ℓ_root = y.ℓ_root → x = y := by
            intro xs; induction xs with
            | nil => intro _ _ _ h; cases h
            | cons z zs ih =>
              intro x y hnd hx hy hxy; rw [List.map_cons, List.nodup_cons] at hnd
              rcases List.mem_cons.mp hx with rfl | h1 <;> rcases List.mem_cons.mp hy with rfl | h2
              · rfl
              · exact False.elim (hnd.1 (hxy ▸ List.mem_map_of_mem h2))
              · exact False.elim (hnd.1 (hxy.symm ▸ List.mem_map_of_mem h1))
              · exact ih hnd.2 h1 h2 hxy
          exact hnd_inj wit.localShrSide.entries wit.localShrSide.nodupRoot hs1 hs₀ hb
        subst heq_s; exact ⟨b2, b3, b7⟩
      have hex_ve : (valToAbsEntries? e.snap).isSome = true := by
        obtain ⟨ve, hve⟩ := valToAbsEntries?_isSome_of_noBorrowRes e.snap (hnoRes_snap e hm_e hcv)
        simp [hve]
      localShr_to_absShrSidecarEntry (aidOf e he) e s_loc ((valToAbsEntries? e.snap).get hex_ve)
        hs_cov.1 hs_cov.2.1 hs_cov.2.2 (Option.some_get hex_ve).symm
  have hmside_map : movedSideEntries.map AbsShrSidecarEntry.ℓ_root = movedAbsList.map LocalShrLoanLedgerEntry.ℓ_root :=
    hatt_proj movedAbsList _ _ _ fun _ => rfl
  let keptOldSide := wit.absShrSide.entries.filter fun (s : AbsShrSidecarEntry T GF Eff pc sc.env γt) =>
    !movedSideEntries.any (fun sm => sm.ℓ_root == s.ℓ_root)
  let absShrSide' : AbsShrSidecar T GF Eff pc sc.env γt :=
    { entries := movedSideEntries ++ keptOldSide
      nodupRoot := by
        rw [List.map_append]
        refine List.nodup_append.mpr ⟨hmside_map ▸ hnd_mov, hnd_filt AbsShrSidecarEntry.ℓ_root _ _ wit.absShrSide.nodupRoot, fun a h1 _ h2 heq => ?_⟩
        subst heq
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
        obtain ⟨_, hnf⟩ := List.mem_filter.mp hs
        obtain ⟨sm, hsm, hEq⟩ := List.mem_map.mp h1
        have hany : (movedSideEntries.any fun sm => sm.ℓ_root == s.ℓ_root) = true :=
          List.any_eq_true.mpr ⟨sm, hsm, beq_iff_eq.mpr hEq⟩
        simp [hany] at hnf }
  have habsSide_base : absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) := by
    intro p hp; simp only [absLedger', List.map_append, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨em, hem, rfl⟩ | ⟨eo, heo, rfl⟩
    · simp only [movedEntries, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hem
      rcases hem with ⟨e, he, rfl⟩
      refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩), ?_⟩
      simp [localShr_to_absShrSidecarEntry, AbsShrSidecarEntry.mkOfLocalAddr]
    · simp only [absLedger_old_tr, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at heo
      rcases heo with ⟨e, he, rfl⟩
      obtain ⟨s, hs, a1, a2, a3, a4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      refine ⟨s, List.mem_append_right _ (List.mem_filter.mpr ⟨hs, ?_⟩), a1, a2, a3, a4⟩
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro sm hsm hbeq
      have hm1 : s.ℓ_root ∈ movedAbsList.map LocalShrLoanLedgerEntry.ℓ_root := by
        rw [← hmside_map]; exact (beq_iff_eq.mp hbeq) ▸ List.mem_map_of_mem hsm
      dsimp only at a2
      exact hdisj_abs_mov e.ℓ_root (a2 ▸ hm1) (List.mem_map_of_mem he)
  have habsSide' : absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) addrPins? := by
    cases hpin_opt : addrPins? with
    | none => exact habsSide_base
    | some pins =>
      subst hpin_opt
      refine ⟨habsSide_base, fun s hs q hq => ?_⟩
      rcases List.mem_append.mp hs with hm | hk
      · simp only [movedSideEntries, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hm
        rcases hm with ⟨e, he, rfl⟩
        simp only [localShr_to_absShrSidecarEntry, AbsShrSidecarEntry.mkOfLocalAddr, Option.some.injEq] at hq
        subst hq
        have hm_e : e ∈ wit.ledger.entries := (List.mem_filter.mp (List.mem_filter.mp he).1).1
        obtain ⟨s_loc, hs_loc, _, b2, b3, _⟩ := hlocSide.lookup hm_e
        rw [← b2, ← b3]
        exact hlocSide.mem_addrPins hs_loc
      · exact habsSide.mem_addrPins (List.mem_filter.mp hk).1 hq
  have hled_trans : wit.ledger.inv ∗ wit.absLedger.inv ⊢@{IProp GF} ledger'.inv ∗ absLedger'.inv := by
    have hfilt_drop : ∀ (p : _ → Bool) (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms)),
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ xs.filter p, e.retTok) := fun p xs => by
      induction xs with
      | nil => exact .rfl
      | cons x xs ih =>
        simp only [List.filter_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hx, Hxs⟩
        ihave Hxs' := ih $$ Hxs
        split; · (iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; iframe Hx Hxs')
        · iexact Hxs'
    have hkept_tr : ([∗list] e ∈ keptList, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ keptEntries, e.retTok) :=
      hatt_sep keptList _ LocalShrLoanLedgerEntry.retTok LocalShrLoanLedgerEntry.retTok fun ⟨_, _⟩ => .rfl
    have hmov_tr : ([∗list] e ∈ movedAbsList, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ movedEntries, e.retTok) :=
      hatt_sep movedAbsList _ LocalShrLoanLedgerEntry.retTok AbsShrLoanLedgerEntry.retTok fun ⟨_, _⟩ => .rfl
    have hold_tr : ([∗list] e ∈ wit.absLedger.entries, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ absLedger_old_tr, e.retTok) :=
      hatt_sep wit.absLedger.entries _ AbsShrLoanLedgerEntry.retTok AbsShrLoanLedgerEntry.retTok fun ⟨_, _⟩ => .rfl
    iintro ⟨Hled, Habs⟩
    icases localShrLedger_partition_moved wit.ledger isMoved $$ Hled with ⟨Hkept, Hmov0⟩
    ihave Hmov1 := hfilt_drop (fun e => As.any (hasLoanInAs e.ℓ_root)) movedRaw $$ Hmov0
    isplitl [Hkept]
    · unfold LocalShrLoanLedger.inv; dsimp only [ledger']; iapply hkept_tr; iexact Hkept
    · unfold AbsShrLoanLedger.inv; dsimp only [absLedger']
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
      isplitl [Hmov1]; · { iapply hmov_tr; iexact Hmov1 }; · { iapply hold_tr; iexact Habs }
  have hnd_reqs : (((Ω'.abs.flatMap fun B => wit.shrReqs B.id).map Prod.fst).Nodup) := by
    have hfm : (Ω'.abs.flatMap fun B => wit.shrReqs B.id) = [] := by
      induction Ω'.abs with | nil => rfl | cons B Bs ih => rw [List.flatMap_cons, wit.shrReqsNil B.id, List.nil_append]; exact ih
    rw [hfm]; exact .nil
  have hmem_reqs : ∀ B ∈ Ω'.abs, ∀ p ∈ wit.shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries :=
    fun B _ p hp => by rw [wit.shrReqsNil B.id] at hp; cases hp
  refine ⟨ledger', absLedger', localShrSide', absShrSide',
    hled_trans, hnd_reqs, hmem_reqs, fun bid _ => wit.shrReqsNil bid, fun e' he' => ?_, hlocSide', habsSide', fun s hs => ?_⟩
  · simp only [ledger', keptEntries, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩
    have hm_e := (List.mem_filter.mp he).1
    exact ⟨hqret e hm_e, List.mem_map_of_mem hm_e, e, hm_e, rfl, rfl⟩
  · rcases List.mem_append.mp hs with hm | hk
    · simp only [movedSideEntries, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hm
      rcases hm with ⟨e, he, rfl⟩
      have hm_e : e ∈ wit.ledger.entries := (List.mem_filter.mp (List.mem_filter.mp he).1).1
      have hcv : v.containsLoanShr e.ℓ_root = true := (List.mem_filter.mp (List.mem_filter.mp he).1).2
      exact Or.inr ⟨e, hm_e, hcv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨hs_old, hnot_mov⟩ := List.mem_filter.mp hk
      refine Or.inl ⟨hs_old, fun A hA sn hmA => ?_⟩
      have hcv : v.containsLoanShr s.ℓ_root = true := (mem_shrLoansInVal_iff s.ℓ_root v).mp (List.count_pos_iff.mp (by
        rw [← (ToAbs.counts htoAbs).2.2.1 s.ℓ_root]
        exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨_, hmA, (mem_shrLoansInAbsEntry_iff s.ℓ_root _).mpr (by simp [AbsProjEntry.containsLoanShr])⟩⟩)))
      obtain ⟨e, he, hroot⟩ := wit.ledger.covers s.ℓ_root (hshr_in_v s.ℓ_root hcv)
      have he_mov : e ∈ movedAbsList := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he, hroot ▸ hcv⟩,
        List.any_eq_true.mpr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr s.ℓ_root sn, hmA, by simp [hroot]⟩⟩⟩
      have hs_root_in : s.ℓ_root ∈ movedSideEntries.map AbsShrSidecarEntry.ℓ_root := by
        rw [hmside_map]; exact hroot ▸ List.mem_map_of_mem he_mov
      obtain ⟨sm, hsm, hsm_eq⟩ := List.mem_map.mp hs_root_in
      have hany : (movedSideEntries.any fun sm => sm.ℓ_root == s.ℓ_root) = true :=
        List.any_eq_true.mpr ⟨sm, hsm, beq_iff_eq.mpr hsm_eq⟩
      simp [hany] at hnot_mov
end SharedLoanToAbsMigration
/-! ## Section 5: Silent Kernel Sanity Canaries -/
section CoreSanityCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example := @EvalSymVal_congr
private example := @EvalSymVal_congr_of_shrSnap
private example := @toAbsBackSync_to_wf
private example := @charonWireCoherent_pushAbsList_of_sw
private noncomputable example := @CharonStateInterpBody_pushAbsList_p2
private example := @OwnAbsDagEntry_congr_fs_len
private example := @symTyAppCompat_uninit_to_ownPlace_bot
private example := @OwnAbsShrEntryEager_singleton_loanShr
private example := @OwnAbsShrEntryEager_of_toAbs_entriesF
private example := @localShrLedger_partition_moved
private noncomputable example := @localShr_to_absShrSidecarEntry
private example := @InterpAbsDag_congr_toAbs_F_abs
end CoreSanityCanaries
end Aeneas.IrisWP
