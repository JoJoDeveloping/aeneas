/-
  Concrete `AnonMutPayloads`, `OwnValShrOnly`, & `M50`/`M51`/`M52` Relay Bridges
  (`Aeneas.IrisWP.OwnStateSlotRes`).

  Imports `OwnStateSlotResCore` (Sections 1–2) & `OwnValReorgAux`, keeping every module
  cleanly `≤ 2,600` LoC with `0` banned tokens.
-/
import Proofs.Aeneas.IrisWP.OwnStateSlotResCore
import Proofs.Aeneas.IrisWP.OwnValReorgAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree







/-! ## Section 3: `OwnValShrOnly`, `AnonMutPayloads`, & Transport Lemmas -/

section AnonMutPayloadsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

mutual
  /-- Cursor-threading inner `(L ℓ_in ↦addr p_in)` address-pinning stepper over `v : SymVal`
      at `τ : SymTy`, advancing per-region leaf indices across `.pattern`, `.box`, `.borrowMut`
      (including depth-`≥ 2`), `.tuple`, transparent `.adt`s, `.array`, and `.slice`. -/
  noncomputable def NestedInnerAddrPinsStep (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
      (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF × (RegionVar → Nat) :=
    match τ with
    | .pattern τ_in _ => NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ_in
    | .box τ_in => match v with | .box w => NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx w τ_in | _ => (iprop(emp), nextIdx)
    | .ref r τ_in .Mut =>
      match v with
      | .borrowMut ℓ_in w_in =>
        let P_here : IProp GF :=
          match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
          | some p_in => iprop((L ℓ_in) ↦addr p_in)
          | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in)
        let next₁ : RegionVar → Nat := fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ
        if τ_in.hasBorrows then
          let (P_sub, next₂) := NestedInnerAddrPinsStep krate L io placePin ℓ_outer next₁ w_in τ_in
          (iprop(P_here ∗ P_sub), next₂)
        else (P_here, next₁)
      | _ => (iprop(emp), nextIdx)
    | .tuple τs => match v with | .tuple vs => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx vs τs | _ => (iprop(emp), nextIdx)
    | .adt id rs ts cs trs =>
      match v with
      | .tuple vs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx vs fTys
        | none => (iprop(emp), nextIdx)
      | .variant tyId vid disc vs =>
        if tyId == id then
          match enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | some vTys => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx vs vTys
          | none => (iprop(emp), nextIdx)
        else (iprop(emp), nextIdx)
      | _ => (iprop(emp), nextIdx)
    | .array elemTy _ | .slice elemTy =>
      match v with
      | .array _ es | .slice _ es => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx es (es.map fun _ => elemTy)
      | _ => (iprop(emp), nextIdx)
    | _ => (iprop(emp), nextIdx)
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def NestedInnerAddrPinsList (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      (RegionVar → Nat) → List SymVal → List SymTy → IProp GF × (RegionVar → Nat)
    | nextIdx, v :: vs, τ :: τs =>
      let (P_hd, next₁) := NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ
      let (P_tl, next₂) := NestedInnerAddrPinsList krate L io placePin ℓ_outer next₁ vs τs
      (iprop(P_hd ∗ P_tl), next₂)
    | nextIdx, _, _ => (iprop(emp), nextIdx)
  termination_by _ vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- Persistent inner `(L ℓ_in ↦addr p_in)` address-pinning tokens for nested `.borrowMut` leaves. -/
noncomputable def NestedInnerAddrPins (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
    (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF :=
  (NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ).1

/-! ### 3a. `OwnValShrOnly`, `ossSwapLoan`, & `substSymB` Key-Swapping Bridges -/

mutual
  noncomputable def ownValShrOnlyCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (allowSymB : Bool) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) : IProp GF :=
    match v_sym with
    | .borrowShr ℓ _ =>
      match ovsStripPatternsCore τ with
      | .ref _ _ .Shared => match S.get? (L ℓ), F.get? [] ℓ with | some e, some q => e.tokOf γt q (L ℓ) | _, _ => iprop(emp)
      | _ => iprop(emp)
    | .borrowRes ℓ _ =>
      match ovsStripPatternsCore τ with
      | .ref _ _ .Mut => match S.get? (L ℓ), F.get? [] ℓ with | some e, some q => e.tokOf γt q (L ℓ) | _, _ => iprop(emp)
      | _ => iprop(emp)
    | .symB σ _ =>
      if _hallow : allowSymB then
        match Γ_symB.get? σ with
        | some e => iprop(ownValShrOnlyCore env L Γ_symB S γt false e.fracMap e.valSym τ ∗ ownSymBInnerShrOnlyCore env L Γ_symB S γt e.inner e.valSym e.origTy)
        | none => iprop(emp)
      else iprop(emp)
    | .loanShr ℓ snap =>
      match S.get? (L ℓ) with
      | some e => if e.ownsSnap then iprop(emp) else ownValShrOnlyCore env L Γ_symB S γt allowSymB F.atInner snap τ
      | none => ownValShrOnlyCore env L Γ_symB S γt allowSymB F.atInner snap τ
    | .box inner => match ovsStripPatternsCore τ with | .box innerTy => ownValShrOnlyCore env L Γ_symB S γt allowSymB F.atInner inner innerTy | _ => iprop(emp)
    | .borrowMut _ inner => match ovsStripPatternsCore τ with | .ref _ innerTy .Mut => ownValShrOnlyCore env L Γ_symB S γt allowSymB F.atInner inner innerTy | _ => iprop(emp)
    | .tuple fs =>
      match ovsStripPatternsCore τ with
      | .tuple τs => ownValShrOnlyListCore env L Γ_symB S γt allowSymB F 0 fs τs
      | .adt id rs ts cs trs => match structFieldSymTys? env.krate id rs ts cs trs with | some fTys => ownValShrOnlyListCore env L Γ_symB S γt allowSymB F 0 fs fTys | none => iprop(emp)
      | _ => iprop(emp)
    | .variant tyId vid disc fs =>
      match ovsStripPatternsCore τ with
      | .adt tyId' rs ts cs trs => if tyId == tyId' then match enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | some vTys => ownValShrOnlyListCore env L Γ_symB S γt allowSymB F 0 fs vTys | none => iprop(emp) else iprop(emp)
      | _ => iprop(emp)
    | .array _ es => match ovsStripPatternsCore τ with | .array elemTy' _ => ownValShrOnlyListCore env L Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') | _ => iprop(emp)
    | .slice _ es => match ovsStripPatternsCore τ with | .slice elemTy' | .array elemTy' _ => ownValShrOnlyListCore env L Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') | _ => iprop(emp)
    | _ => iprop(emp)
  termination_by (if allowSymB then 2 else 0, sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; simp [_hallow]; done) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  noncomputable def ownValShrOnlyListCore (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) :
      List SymVal → List SymTy → IProp GF
    | f :: fs, t :: ts => iprop(ownValShrOnlyCore env L Γ_symB S γt allowSymB (F.atIdx k) f t ∗ ownValShrOnlyListCore env L Γ_symB S γt allowSymB F (k + 1) fs ts)
    | _, _ => iprop(emp)
  termination_by fs _ => (if allowSymB then 2 else 0, sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  noncomputable def ownSymBInnerShrOnlyCore (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : IProp GF :=
    match snap with
    | .none => iprop(emp)
    | .shr v_in F_in sub _ _ _ => match ovsStripPatternsCore τ with | .ref _ innerTy .Shared => iprop(ownValShrOnlyCore env L Γ_symB S γt false F_in v_in innerTy ∗ ownSymBInnerShrOnlyCore env L Γ_symB S γt sub v_in innerTy) | _ => iprop(emp)
    | .fields ss =>
      match v_sym, ovsStripPatternsCore τ with
      | .box inner, .box innerTy | .borrowMut _ inner, .ref _ innerTy .Mut => match ss with | [s] => ownSymBInnerShrOnlyCore env L Γ_symB S γt s inner innerTy | _ => iprop(emp)
      | .tuple fs, .tuple τs => if ss.length == fs.length && fs.length == τs.length then ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs τs else iprop(emp)
      | .tuple fs, .adt id rs ts cs trs => match structFieldSymTys? env.krate id rs ts cs trs with | some fTys => if ss.length == fs.length && fs.length == fTys.length then ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs fTys else iprop(emp) | none => iprop(emp)
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs => if tyId == tyId' then match enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | some vTys => if ss.length == fs.length && fs.length == vTys.length then ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs vTys else iprop(emp) | none => iprop(emp) else iprop(emp)
      | .array _ es, .array elemTy' _ | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ => if ss.length == es.length then ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss es (List.replicate es.length elemTy') else iprop(emp)
      | _, _ => iprop(emp)
  termination_by (1, sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  noncomputable def ownSymBInnerShrOnlyListCore (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) : List SymBInnerSnap → List SymVal → List SymTy → IProp GF
    | s :: ss, f :: fs, t :: ts => iprop(ownSymBInnerShrOnlyCore env L Γ_symB S γt s f t ∗ ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs ts)
    | _, _, _ => iprop(emp)
  termination_by ss => (1, sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

/-- Collects ONLY the fractional `pin.tokOf` tokens of `.borrowShr`/`.borrowRes` leaves inside
    `v_sym` (including `.symB` entries and `e.inner`, returning `emp` on `.sym`). -/
@[irreducible] noncomputable def OwnValShrOnly (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) : IProp GF :=
  ownValShrOnlyCore env L Γ_symB S γt true F v_sym τ

private def ossSwapLoan (ℓ₁ ℓ₂ ℓ : LLBC.Loan) : LLBC.Loan :=
  if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossSwapLoan_invol (ℓ₁ ℓ₂ x : LLBC.Loan) :
    ossSwapLoan ℓ₁ ℓ₂ (ossSwapLoan ℓ₁ ℓ₂ x) = x := by
  unfold ossSwapLoan; by_cases h1 : x = ℓ₁ <;> by_cases h2 : x = ℓ₂ <;> simp_all

private def ossFracMapSwapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => F.get? p (ossSwapLoan ℓ₁ ℓ₂ ℓ)⟩

private def ossSymValSwapLoan (ℓ₁ ℓ₂ : LLBC.Loan) : SymVal → SymVal
  | .loanMut ℓ ty => .loanMut (ossSwapLoan ℓ₁ ℓ₂ ℓ) ty
  | .borrowMut ℓ inner => .borrowMut (ossSwapLoan ℓ₁ ℓ₂ ℓ) (ossSymValSwapLoan ℓ₁ ℓ₂ inner)
  | .loanShr ℓ snap => .loanShr (ossSwapLoan ℓ₁ ℓ₂ ℓ) (ossSymValSwapLoan ℓ₁ ℓ₂ snap)
  | .borrowShr ℓ ty => .borrowShr (ossSwapLoan ℓ₁ ℓ₂ ℓ) ty
  | .borrowRes ℓ ty => .borrowRes (ossSwapLoan ℓ₁ ℓ₂ ℓ) ty
  | .box inner => .box (ossSymValSwapLoan ℓ₁ ℓ₂ inner)
  | .tuple fs => .tuple (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; ossSymValSwapLoan ℓ₁ ℓ₂ f)
  | .variant tid vid disc fs => .variant tid vid disc (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; ossSymValSwapLoan ℓ₁ ℓ₂ f)
  | .array ty es => .array ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; ossSymValSwapLoan ℓ₁ ℓ₂ e)
  | .slice ty es => .slice ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; ossSymValSwapLoan ℓ₁ ℓ₂ e)
  | other => other
termination_by v => sizeOf v

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_map_attach_swapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (fs : List SymVal) :
    (fs.attach.map fun x => ossSymValSwapLoan ℓ₁ ℓ₂ x.val) = fs.map (ossSymValSwapLoan ℓ₁ ℓ₂) :=
  oss_map_attach_eq fs (ossSymValSwapLoan ℓ₁ ℓ₂)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossSymValSwapLoan_eq_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.containsLoan ℓ_new = false → ossSymValSwapLoan ℓ_new ℓ_old v = v.substLoan ℓ_new ℓ_old := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    intro hfr; simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
    rw [ossSymValSwapLoan.eq_def, SymVal.substLoan.eq_def]; simp [ossSwapLoan, hfr.symm]
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    intro hfr; simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [ossSymValSwapLoan.eq_def, SymVal.substLoan.eq_def]; simp [ossSwapLoan, hfr.1.symm, ih hfr.2]
  | box _ ih =>
    intro hfr; rw [ossSymValSwapLoan.eq_def, SymVal.substLoan.eq_def]; simp [ih (by simpa [SymVal.containsLoan] using hfr)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hfr; rw [SymVal.containsLoan, List.any_eq_false] at hfr
    rw [ossSymValSwapLoan.eq_def, SymVal.substLoan.eq_def]; simp only [oss_map_attach_swapLoan, osib_map_attach_substLoan]
    congr 1; exact List.map_congr_left fun f hf => ih f hf (Bool.eq_false_iff.mpr fun hc => hfr ⟨f, hf⟩ (List.mem_attach _ _) hc)
  | _ => intro _; rw [ossSymValSwapLoan.eq_def, SymVal.substLoan.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossSymValSwapLoan_props (ℓ₁ ℓ₂ : LLBC.Loan) :
    ∀ v : SymVal, (v.hasNoSymB = true → (ossSymValSwapLoan ℓ₁ ℓ₂ v).hasNoSymB = true) ∧
      (v.hasLoans = false → (ossSymValSwapLoan ℓ₁ ℓ₂ v).hasLoans = false) ∧
      (v.canMove = true → (ossSymValSwapLoan ℓ₁ ℓ₂ v).canMove = true) := by
  intro v; induction v using SymVal.ind with
  | symB _ _ => exact ⟨fun h => by simp [SymVal.hasNoSymB] at h, fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.hasLoans], fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.canMove]⟩
  | loanMut _ _ => exact ⟨fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.hasNoSymB], fun h => by simp [SymVal.hasLoans] at h, fun h => by simp [SymVal.canMove] at h⟩
  | bot _ | ignored _ => exact ⟨fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.hasNoSymB], fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.hasLoans], fun h => by simp [SymVal.canMove] at h⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ =>
    exact ⟨fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.hasNoSymB], fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.hasLoans], fun _ => by rw [ossSymValSwapLoan.eq_def]; simp [SymVal.canMove]⟩
  | box _ ih | borrowMut _ _ ih =>
    exact ⟨fun h => by rw [ossSymValSwapLoan.eq_def]; simpa [SymVal.hasNoSymB] using ih.1 (by simpa [SymVal.hasNoSymB] using h),
      fun h => by rw [ossSymValSwapLoan.eq_def]; simpa [SymVal.hasLoans] using ih.2.1 (by simpa [SymVal.hasLoans] using h),
      fun h => by rw [ossSymValSwapLoan.eq_def]; simpa [SymVal.canMove] using ih.2.2 (by simpa [SymVal.canMove] using h)⟩
  | loanShr _ _ ih =>
    exact ⟨fun h => by rw [ossSymValSwapLoan.eq_def]; simpa [SymVal.hasNoSymB] using ih.1 (by simpa [SymVal.hasNoSymB] using h),
      fun h => by simp [SymVal.hasLoans] at h, fun h => by simp [SymVal.canMove] at h⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
      rw [ossSymValSwapLoan.eq_def]
      simp only [oss_map_attach_swapLoan, SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
      rintro ⟨_, hm⟩ _; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      have hb : f.hasNoSymB = true := by cases hfb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hfb] at this
      simp [(ih f hf).1 hb]
    · rw [SymVal.hasLoans, List.any_eq_false] at h
      rw [ossSymValSwapLoan.eq_def]
      simp only [oss_map_attach_swapLoan, SymVal.hasLoans, List.any_eq_false]
      rintro ⟨_, hm⟩ _; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      have hl : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => by have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [ht] at this
      simp [(ih f hf).2.1 hl]
    · rw [SymVal.canMove, List.all_eq_true] at h
      rw [ossSymValSwapLoan.eq_def]
      simp only [oss_map_attach_swapLoan, SymVal.canMove, List.all_eq_true]
      rintro ⟨_, hm⟩ _; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      exact (ih f hf).2.2 (by simpa using h ⟨f, hf⟩ (List.mem_attach _ _))

private def ossSymBInnerSnapSwapLoan (ℓ₁ ℓ₂ : LLBC.Loan) : SymBInnerSnap → SymBInnerSnap
  | .none => .none
  | .shr v_in F_in sub hns hnl hcm =>
    .shr (ossSymValSwapLoan ℓ₁ ℓ₂ v_in) (ossFracMapSwapLoan ℓ₁ ℓ₂ F_in) (ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂ sub)
      ((ossSymValSwapLoan_props ℓ₁ ℓ₂ v_in).1 hns) ((ossSymValSwapLoan_props ℓ₁ ℓ₂ v_in).2.1 hnl) ((ossSymValSwapLoan_props ℓ₁ ℓ₂ v_in).2.2 hcm)
  | .fields ss => .fields (ss.attach.map fun ⟨s, hs⟩ => have : sizeOf s < sizeOf ss := list_mem_sizeOf_lt hs; ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂ s)
termination_by s => sizeOf s

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_map_attach_innerSwapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (ss : List SymBInnerSnap) :
    (ss.attach.map fun x => ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂ x.val) = ss.map (ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg _ ih

private def ossSymBValEntrySwapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (e : SymBValEntry) : SymBValEntry where
  valSym := ossSymValSwapLoan ℓ₁ ℓ₂ e.valSym
  origTy := e.origTy
  fracMap := ossFracMapSwapLoan ℓ₁ ℓ₂ e.fracMap
  noSymB := (ossSymValSwapLoan_props ℓ₁ ℓ₂ e.valSym).1 e.noSymB
  noLoans := (ossSymValSwapLoan_props ℓ₁ ℓ₂ e.valSym).2.1 e.noLoans
  canMove := (ossSymValSwapLoan_props ℓ₁ ℓ₂ e.valSym).2.2 e.canMove
  inner := ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂ e.inner

private def ossSymBEnvSwapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (Γ_symB : SymBValEnv) : SymBValEnv :=
  ⟨Γ_symB.map.map fun _ e => ossSymBValEntrySwapLoan ℓ₁ ℓ₂ e⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossSymBEnvSwapLoan_get? (ℓ₁ ℓ₂ : LLBC.Loan) (Γ_symB : SymBValEnv) (σ : SymId) :
    (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB).get? σ = (Γ_symB.get? σ).map (ossSymBValEntrySwapLoan ℓ₁ ℓ₂) := by
  dsimp only [ossSymBEnvSwapLoan, SymBValEnv.get?]; rw [Std.ExtTreeMap.getElem?_map]

private theorem oss_ownValLoanFracCore_atom_irrel (env : HiTypeEnv T GF Eff pc)
    (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (allowSymB : Bool) (F₁ F₂ : BorShrFracMap) (v_sym : SymVal)
    (ha : match v_sym with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
      | .bot _ | .ignored _ | .sym _ _ | .borrowFake _ => True | _ => False) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      ownValLoanFracCore env L₂ Γ Γ_symB₂ S γt allowSymB F₂ v_sym τ v_llbc =
        ownValLoanFracCore env L₁ Γ Γ_symB₁ S γt allowSymB F₁ v_sym τ v_llbc := by
  intro τ v_llbc; induction τ with
  | pattern base _ ih =>
    cases v_sym <;> try contradiction
    all_goals
      (conv => lhs; rw [ownValLoanFracCore.eq_def]; dsimp only)
      try ((conv => rhs; rw [ownValLoanFracCore.eq_def]; dsimp only); try exact ih)
  | scalar s =>
    cases s <;> cases v_sym <;> try contradiction
    all_goals
      (conv => lhs; rw [ownValLoanFracCore.eq_def]; dsimp only)
      try ((conv => rhs; rw [ownValLoanFracCore.eq_def]; dsimp only); try rfl)
  | _ =>
    cases v_sym <;> try contradiction
    all_goals
      (conv => lhs; rw [ownValLoanFracCore.eq_def]; dsimp only)
      try ((conv => rhs; rw [ownValLoanFracCore.eq_def]; dsimp only); try rfl)

private theorem oss_ownValLoanFracCore_pattern (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (allowSymB : Bool) (F : BorShrFracMap) (v : SymVal) (base : SymTy) (pat : TypePattern) (v_llbc : LLBCVal)
    (hnot : match v with
      | .bot _ | .loanMut _ _ | .ignored _ | .sym _ _ | .symB _ _ | .loanShr _ _ => False
      | _ => True) :
    ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v (.pattern base pat) v_llbc =
      ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v base v_llbc := by
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  cases v <;> try contradiction
  all_goals rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_swapLoan_slice_match_iff (ℓ₁ ℓ₂ : LLBC.Loan) (v : SymVal) (N : Nat) :
    (match ossSymValSwapLoan ℓ₁ ℓ₂ v with
      | .slice _ es => es.length = N | _ => True) ↔
      (match v with
      | .slice _ es => es.length = N | _ => True) := by
  cases v <;> (rw [ossSymValSwapLoan.eq_def]; try simp only [oss_map_attach_swapLoan, List.length_map])

mutual
  private theorem oss_ownValLoanFracCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (Γ : SymValTypedEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (allowSymB : Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
        (F₁ F₂ : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) →
        (allowSymB = true → Γ_symB₁ = ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) →
        (∀ p x, F₁.get? p x = F₂.get? p (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownValLoanFracCore env L₂ Γ Γ_symB₂ S γt allowSymB F₂ (ossSymValSwapLoan ℓ₁ ℓ₂ v_sym) τ v_llbc ⊣⊢@{IProp GF}
          ownValLoanFracCore env L₁ Γ Γ_symB₁ S γt allowSymB F₁ v_sym τ v_llbc
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .bool _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .int _ _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .char _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .fnDef _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .boxDerefPtr _ _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .bot _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .ignored _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .sym _ _, τ, v_llbc, _, _, _
    | _, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .borrowFake _, τ, v_llbc, _, _, _ => by
      rw [ossSymValSwapLoan.eq_def, oss_ownValLoanFracCore_atom_irrel env L₁ L₂ Γ Γ_symB₁ Γ_symB₂ S γt _ F₁ F₂ _ trivial]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .symB σ _, τ, v_llbc, hL, hΓB, _ => by
      cases hallow : allowSymB
      · rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      · rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
        simp only [↓reduceDIte, hΓB hallow, ossSymBEnvSwapLoan_get?]
        cases Γ_symB₂.get? σ with
        | none => exact .rfl
        | some e =>
          dsimp only [Option.map_some, ossSymBValEntrySwapLoan]
          have hL' : ∀ x, L₂ x = L₁ (ossSwapLoan ℓ₁ ℓ₂ x) := fun x => by rw [hL (ossSwapLoan ℓ₁ ℓ₂ x), ossSwapLoan_invol]
          have hF' : ∀ p x, e.fracMap.get? p x = (ossFracMapSwapLoan ℓ₁ ℓ₂ e.fracMap).get? p (ossSwapLoan ℓ₁ ℓ₂ x) :=
            fun p x => by simp [ossFracMapSwapLoan, ossSwapLoan_invol]
          exact BI.sep_congr
            (oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ false L₂ L₁ Γ_symB₂ (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂)
              e.fracMap (ossFracMapSwapLoan ℓ₁ ℓ₂ e.fracMap) e.valSym τ v_llbc hL' (fun h => by cases h) hF').symm
            (oss_ownSymBInnerCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₂ L₁ Γ_symB₂ (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) e.inner e.valSym e.origTy hL').symm
    | _, L₁, L₂, _, _, _, _, .loanMut ℓ _, _, _, hL, _, _ => by
      rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [← hL ℓ]
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .loanShr ℓ snap, τ, v_llbc, hL, hΓB, hF => by
      rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only; rw [← hL ℓ]
      have ih := fun u => oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂
        F₁.atInner F₂.atInner snap τ u hL hΓB (fun p x => hF (0 :: p) x)
      cases S.get? (L₁ ℓ) with
      | none =>
        dsimp only
        isplit <;> iintro ⟨%u, %hv, H⟩ <;> iexists u <;> (isplitr; · { ipureintro; exact hv })
        · iapply (ih u).mp; iexact H
        · iapply (ih u).mpr; iexact H
      | some e =>
        dsimp only
        cases e.ownsSnap with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.sep_congr .rfl (ih e.valLlbc)
        | true => simp only [↓reduceIte]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .borrowShr ℓ tb, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.borrowShr ℓ tb) base v_llbc hL hΓB hF
      | ref _ _ kd => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; cases kd with | Mut => exact .rfl | Shared => dsimp only; rw [← hL ℓ, ← hF [] ℓ]; exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .borrowRes ℓ tb, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.borrowRes ℓ tb) base v_llbc hL hΓB hF
      | ref _ _ kd => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; cases kd with | Shared => exact .rfl | Mut => dsimp only; rw [← hL ℓ, ← hF [] ℓ]; exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .box inner, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.box inner) base v_llbc hL hΓB hF
      | box innerTy =>
        rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
        cases v_llbc with
        | box _ iv => dsimp only; exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁.atInner F₂.atInner inner innerTy iv hL hΓB (fun p x => hF (0 :: p) x)
        | _ => exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .borrowMut ℓ inner, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.borrowMut ℓ inner) base v_llbc hL hΓB hF
      | ref _ innerTy kd =>
        rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
        cases kd with
        | Shared => dsimp only; exact .rfl
        | Mut =>
          dsimp only
          have ih := fun v_in => oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁.atInner F₂.atInner inner innerTy v_in hL hΓB (fun p x => hF (0 :: p) x)
          split
          · cases env.resolveSem? innerTy with
            | none => exact .rfl
            | some I =>
              dsimp only; rw [← hL ℓ]
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;> iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]; { icases Hdisj with ⟨%heq | ⟨%p_t, %N, %amt, %id, %off, #Ht, #Hpm, %⟨hm, hw, ha, hl, hty⟩⟩⟩; { ileft; ipureintro; exact heq }; { iright; iexists p_t, N, amt, id, off; isplitr; { iexact Ht }; isplitr; { iexact Hpm }; ipureintro; exact ⟨hm, hw, ha, (oss_swapLoan_slice_match_iff ℓ₁ ℓ₂ inner N).mp hl, hty⟩ } }; isplitl [Hpl]; { iexact Hpl }; iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]; { icases Hdisj with ⟨%heq | ⟨%p_t, %N, %amt, %id, %off, #Ht, #Hpm, %⟨hm, hw, ha, hl, hty⟩⟩⟩; { ileft; ipureintro; exact heq }; { iright; iexists p_t, N, amt, id, off; isplitr; { iexact Ht }; isplitr; { iexact Hpm }; ipureintro; exact ⟨hm, hw, ha, (oss_swapLoan_slice_match_iff ℓ₁ ℓ₂ inner N).mpr hl, hty⟩ } }; isplitl [Hpl]; { iexact Hpl }; iapply (ih v_in).mpr; iexact Hrec
          · cases v_llbc with
            | borrowMut _ v_in => dsimp only; rw [← hL ℓ]; exact BI.sep_congr .rfl (ih v_in)
            | borrowRes _ =>
              dsimp only
              cases allowSymB
              · simp only [Bool.not_false, ↓reduceDIte]
                cases env.resolveSem? innerTy with
                | none => exact .rfl
                | some I =>
                  rw [← hL ℓ]
                  exact BI.exists_congr fun p' => BI.exists_congr fun v_in =>
                    BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl (ih v_in)))
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; exact .rfl
            | _ => exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .tuple fs, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.tuple fs) base v_llbc hL hΓB hF
      | tuple τs => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [oss_map_attach_swapLoan, List.length_map]; cases v_llbc with | tuple vs => (dsimp only; split; { exact oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 fs τs vs hL hΓB hF }; { exact .rfl }) | _ => exact .rfl
      | adt id rs ts cs trs => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [oss_map_attach_swapLoan, List.length_map]; cases v_llbc with | tuple vs => (dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => exact .rfl | some fTys => dsimp only; split; { exact oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 fs fTys vs hL hΓB hF }; { exact .rfl }) | _ => exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .variant tyId vid disc fs, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.variant tyId vid disc fs) base v_llbc hL hΓB hF
      | adt tyId' rs ts cs trs => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [oss_map_attach_swapLoan, List.length_map]; cases v_llbc with | variant d' vs => (dsimp only; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => exact .rfl | some vTys => dsimp only; split; { exact oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 fs vTys vs hL hΓB hF }; { exact .rfl } }; { exact .rfl }) | _ => exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .array elemTy es, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.array elemTy es) base v_llbc hL hΓB hF
      | array elemTy' _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [oss_map_attach_swapLoan, List.length_map]; cases v_llbc with | array vs => (dsimp only; split; { exact oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 es (List.replicate es.length elemTy') vs hL hΓB hF }; { exact .rfl }) | _ => exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .slice elemTy es, τ, v_llbc, hL, hΓB, hF => by
      cases τ with
      | pattern base pat =>
        rw [oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ (by rw [ossSymValSwapLoan.eq_def]; trivial),
            oss_ownValLoanFracCore_pattern _ _ _ _ _ _ _ _ _ base pat _ trivial]
        exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (.slice elemTy es) base v_llbc hL hΓB hF
      | slice elemTy' => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [oss_map_attach_swapLoan, List.length_map]; cases v_llbc with | slice vs => (dsimp only; split; { exact oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 es (List.replicate es.length elemTy') vs hL hΓB hF }; { exact .rfl }) | _ => exact .rfl
      | array elemTy' _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [oss_map_attach_swapLoan, List.length_map]; cases v_llbc with | array vs => (dsimp only; split; { exact oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 es (List.replicate es.length elemTy') vs hL hΓB hF }; { exact .rfl }) | _ => exact .rfl
      | _ => rw [ossSymValSwapLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by allowSymB _ _ _ _ _ _ v_sym τ _ => (if allowSymB then 2 else 0, sizeOf v_sym, sizeOf τ, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; simp [hallow]; done) | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownValLoanFracListCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (Γ : SymValTypedEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (allowSymB : Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
        (F₁ F₂ : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) → (allowSymB = true → Γ_symB₁ = ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) →
        (∀ p x, F₁.get? p x = F₂.get? p (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownValLoanFracListCore env L₂ Γ Γ_symB₂ S γt allowSymB F₂ k (fs.map (ossSymValSwapLoan ℓ₁ ℓ₂)) τs vs ⊣⊢@{IProp GF}
          ownValLoanFracListCore env L₁ Γ Γ_symB₁ S γt allowSymB F₁ k fs τs vs
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, k, f :: fs, t :: ts, v :: vs, hL, hΓB, hF => by
      rw [List.map_cons, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      exact BI.sep_congr (oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ (F₁.atIdx k) (F₂.atIdx k) f t v hL hΓB (fun p x => hF (k :: p) x))
        (oss_ownValLoanFracListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (k + 1) fs ts vs hL hΓB hF)
    | _, _, _, _, _, _, _, _, [], [], [], _, _, _ => by rw [List.map_nil, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | _, _, _, _, _, _, _, _, [], _ :: _, _, _, _, _ | _, _, _, _, _, _, _, _, [], [], _ :: _, _, _, _
    | _, _, _, _, _, _, _, _, _ :: _, [], _, _, _, _ | _, _, _, _, _, _, _, _, _ :: _, _ :: _, [], _, _, _ => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
  termination_by allowSymB _ _ _ _ _ _ _ fs τs _ => (if allowSymB then 2 else 0, sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownSymBInnerCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (Γ : SymValTypedEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownSymBInnerCore env L₂ Γ Γ_symB₂ S γt (ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂ snap) (ossSymValSwapLoan ℓ₁ ℓ₂ v_sym) τ ⊣⊢@{IProp GF}
          ownSymBInnerCore env L₁ Γ Γ_symB₁ S γt snap v_sym τ
    | _, _, _, _, .none, _, _, _ => by rw [ossSymBInnerSnapSwapLoan.eq_def, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; exact .rfl
    | L₁, L₂, Γ_symB₁, Γ_symB₂, .shr v_in F_in sub _ _ _, _, τ, hL => by
      rw [ossSymBInnerSnapSwapLoan.eq_def, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ innerTy kd => cases kd with
        | Mut => exact .rfl
        | Shared =>
          have hv := fun u => oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ false L₁ L₂ Γ_symB₁ Γ_symB₂ F_in (ossFracMapSwapLoan ℓ₁ ℓ₂ F_in) v_in innerTy u hL (fun h => by cases h) (fun p x => by simp [ossFracMapSwapLoan, ossSwapLoan_invol])
          have hs := oss_ownSymBInnerCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ sub v_in innerTy hL
          isplit <;> iintro ⟨%u, Hv, Hs⟩ <;> iexists u <;> isplitl [Hv]
          · iapply (hv u).mp; iexact Hv
          · iapply hs.mp; iexact Hs
          · iapply (hv u).mpr; iexact Hv
          · iapply hs.mpr; iexact Hs
      | _ => exact .rfl
    | L₁, L₂, Γ_symB₁, Γ_symB₂, .fields ss, v_sym, τ, hL => by
      rw [ossSymBInnerSnapSwapLoan.eq_def, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; simp only [oss_map_attach_innerSwapLoan]
      cases v_sym with
      | box inner => rw [ossSymValSwapLoan.eq_def]; cases ovsStripPatternsCore τ with | box innerTy => (cases h1 : ss with | nil => exact .rfl | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); dsimp only [List.map]; exact oss_ownSymBInnerCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ s inner innerTy hL | cons _ _ => exact .rfl) | _ => exact .rfl
      | borrowMut _ inner => rw [ossSymValSwapLoan.eq_def]; cases ovsStripPatternsCore τ with | ref _ innerTy kd => (cases kd with | Shared => exact .rfl | Mut => cases h1 : ss with | nil => exact .rfl | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); dsimp only [List.map]; exact oss_ownSymBInnerCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ s inner innerTy hL | cons _ _ => exact .rfl) | _ => exact .rfl
      | tuple fs => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with
        | tuple τs => dsimp only; simp only [List.length_map]; split; { exact oss_ownSymBInnerListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs τs hL }; { exact .rfl }
        | adt id rs ts cs trs => dsimp only; simp only [List.length_map]; cases structFieldSymTys? env.krate id rs ts cs trs with | none => exact .rfl | some fTys => dsimp only; split; { exact oss_ownSymBInnerListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs fTys hL }; { exact .rfl }
        | _ => exact .rfl
      | variant tyId vid disc fs => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs => dsimp only; simp only [List.length_map]; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => exact .rfl | some vTys => dsimp only; split; { exact oss_ownSymBInnerListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs vTys hL }; { exact .rfl } }; { exact .rfl }
        | _ => exact .rfl
      | array _ es => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with | array elemTy' _ => (dsimp only; simp only [List.length_map]; split; { exact oss_ownSymBInnerListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss es (List.replicate es.length elemTy') hL }; { exact .rfl }) | _ => exact .rfl
      | slice _ es => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with | array elemTy' _ | slice elemTy' => (dsimp only; simp only [List.length_map]; split; { exact oss_ownSymBInnerListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss es (List.replicate es.length elemTy') hL }; { exact .rfl }) | _ => exact .rfl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => rw [ossSymValSwapLoan.eq_def]; cases ovsStripPatternsCore τ <;> exact .rfl
  termination_by _ _ _ _ snap _ τ => (1, sizeOf snap, sizeOf τ, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownSymBInnerListCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (Γ : SymValTypedEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv) (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownSymBInnerListCore env L₂ Γ Γ_symB₂ S γt (ss.map (ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂)) (fs.map (ossSymValSwapLoan ℓ₁ ℓ₂)) τs ⊣⊢@{IProp GF}
          ownSymBInnerListCore env L₁ Γ Γ_symB₁ S γt ss fs τs
    | L₁, L₂, Γ_symB₁, Γ_symB₂, s :: ss, f :: fs, t :: ts, hL => by
      rw [List.map_cons, List.map_cons, ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]
      exact BI.sep_congr (oss_ownSymBInnerCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ s f t hL)
        (oss_ownSymBInnerListCore_swapLoan env Γ S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs ts hL)
    | _, _, _, _, [], [], [], _ => by rw [List.map_nil, ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl
    | _, _, _, _, [], _ :: _, _, _ | _, _, _, _, [], [], _ :: _, _
    | _, _, _, _, _ :: _, [], _, _ | _, _, _, _, _ :: _, _ :: _, [], _ => by
      rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl
  termination_by _ _ _ _ ss _ _ => (1, sizeOf ss, 0, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

private theorem oss_OwnValLoanFrac_swapLoan (env : HiTypeEnv T GF Eff pc)
    (Γ : SymValTypedEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ₁ ℓ₂ : LLBC.Loan) {L₁ L₂ : LLBC.Loan → LLBC.Loan} (hL : ∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x))
    (Γ_symB : SymBValEnv) (F₁ F₂ : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hF : ∀ p x, F₁.get? p x = F₂.get? p (ossSwapLoan ℓ₁ ℓ₂ x)) :
    OwnValLoanFrac env L₂ Γ Γ_symB S γt F₂ (ossSymValSwapLoan ℓ₁ ℓ₂ v_sym) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L₁ Γ (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB) S γt F₁ v_sym τ v_llbc := by
  unfold OwnValLoanFrac
  exact oss_ownValLoanFracCore_swapLoan env Γ S γt ℓ₁ ℓ₂ true L₁ L₂ _ Γ_symB F₁ F₂ v_sym τ v_llbc hL (fun _ => rfl) hF

mutual
  private theorem oss_ownValShrOnlyCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (allowSymB : Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
        (F₁ F₂ : BorShrFracMap) (v_sym : SymVal) (τ : SymTy),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) →
        (allowSymB = true → Γ_symB₁ = ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) →
        (∀ p x, F₁.get? p x = F₂.get? p (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownValShrOnlyCore env L₂ Γ_symB₂ S γt allowSymB F₂ (ossSymValSwapLoan ℓ₁ ℓ₂ v_sym) τ =
          ownValShrOnlyCore env L₁ Γ_symB₁ S γt allowSymB F₁ v_sym τ
    | _, _, _, _, _, _, _, .borrowShr ℓ _, τ, hL, _, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | ref _ _ kd => (cases kd with | Mut => rfl | Shared => dsimp only; rw [← hL ℓ, ← hF [] ℓ]) | _ => rfl
    | _, _, _, _, _, _, _, .borrowRes ℓ _, τ, hL, _, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | ref _ _ kd => (cases kd with | Shared => rfl | Mut => dsimp only; rw [← hL ℓ, ← hF [] ℓ]) | _ => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, _, _, .symB σ _, τ, hL, hΓB, _ => by
      cases hallow : allowSymB
      · (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); rfl
      · rw [hΓB hallow]
        (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def])
        simp only [↓reduceDIte, ossSymBEnvSwapLoan_get?]
        cases Γ_symB₂.get? σ with
        | none => rfl
        | some e =>
          dsimp only [Option.map_some, ossSymBValEntrySwapLoan]
          have hL' : ∀ x, L₂ x = L₁ (ossSwapLoan ℓ₁ ℓ₂ x) := fun x => by rw [hL (ossSwapLoan ℓ₁ ℓ₂ x), ossSwapLoan_invol]
          have hF' : ∀ p x, e.fracMap.get? p x = (ossFracMapSwapLoan ℓ₁ ℓ₂ e.fracMap).get? p (ossSwapLoan ℓ₁ ℓ₂ x) := fun p x => by simp [ossFracMapSwapLoan, ossSwapLoan_invol]
          rw [(oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ false L₂ L₁ Γ_symB₂ (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) e.fracMap (ossFracMapSwapLoan ℓ₁ ℓ₂ e.fracMap) e.valSym τ hL' (fun h => by cases h) hF').symm,
            (oss_ownSymBInnerShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ L₂ L₁ Γ_symB₂ (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) e.inner e.valSym e.origTy hL').symm]
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .loanShr ℓ snap, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only; rw [← hL ℓ]
      cases S.get? (L₁ ℓ) with
      | none => exact oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁.atInner F₂.atInner snap τ hL hΓB (fun p x => hF (0 :: p) x)
      | some e =>
        dsimp only; cases e.ownsSnap with
        | false => exact oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁.atInner F₂.atInner snap τ hL hΓB (fun p x => hF (0 :: p) x)
        | true => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .box inner, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | box innerTy => exact oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁.atInner F₂.atInner inner innerTy hL hΓB (fun p x => hF (0 :: p) x) | _ => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .borrowMut _ inner, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | ref _ innerTy kd => (cases kd with | Shared => rfl | Mut => exact oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁.atInner F₂.atInner inner innerTy hL hΓB (fun p x => hF (0 :: p) x)) | _ => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .tuple fs, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_swapLoan]
      cases ovsStripPatternsCore τ with
      | tuple τs => exact oss_ownValShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 fs τs hL hΓB hF
      | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => rfl | some fTys => exact oss_ownValShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 fs fTys hL hΓB hF
      | _ => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .variant tyId vid disc fs, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_swapLoan]
      cases ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => rfl | some vTys => exact oss_ownValShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 fs vTys hL hΓB hF }; { rfl }
      | _ => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .array _ es, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_swapLoan]
      cases ovsStripPatternsCore τ with | array elemTy' _ => (dsimp only; simp only [List.length_map]; exact oss_ownValShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 es (List.replicate es.length elemTy') hL hΓB hF) | _ => rfl
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, .slice _ es, τ, hL, hΓB, hF => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_swapLoan]
      cases ovsStripPatternsCore τ with | slice elemTy' | array elemTy' _ => (dsimp only; simp only [List.length_map]; exact oss_ownValShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ 0 es (List.replicate es.length elemTy') hL hΓB hF) | _ => rfl
    | _, _, _, _, _, _, _, .bool _, _, _, _, _ | _, _, _, _, _, _, _, .int _ _, _, _, _, _
    | _, _, _, _, _, _, _, .char _, _, _, _, _ | _, _, _, _, _, _, _, .fnDef _, _, _, _, _
    | _, _, _, _, _, _, _, .boxDerefPtr _ _, _, _, _, _ | _, _, _, _, _, _, _, .bot _, _, _, _, _
    | _, _, _, _, _, _, _, .loanMut _ _, _, _, _, _ | _, _, _, _, _, _, _, .borrowFake _, _, _, _, _
    | _, _, _, _, _, _, _, .sym _ _, _, _, _, _ | _, _, _, _, _, _, _, .ignored _, _, _, _, _ => by
      (conv => lhs; rw [ossSymValSwapLoan.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def])
  termination_by allowSymB _ _ _ _ _ _ v_sym _ => (if allowSymB then 2 else 0, sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; simp [hallow]; done) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownValShrOnlyListCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (allowSymB : Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
        (F₁ F₂ : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) → (allowSymB = true → Γ_symB₁ = ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB₂) →
        (∀ p x, F₁.get? p x = F₂.get? p (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownValShrOnlyListCore env L₂ Γ_symB₂ S γt allowSymB F₂ k (fs.map (ossSymValSwapLoan ℓ₁ ℓ₂)) τs =
          ownValShrOnlyListCore env L₁ Γ_symB₁ S γt allowSymB F₁ k fs τs
    | allowSymB, L₁, L₂, Γ_symB₁, Γ_symB₂, F₁, F₂, k, f :: fs, t :: ts, hL, hΓB, hF => by
      (conv => lhs; rw [List.map_cons, ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def]); dsimp only
      rw [oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ (F₁.atIdx k) (F₂.atIdx k) f t hL hΓB (fun p x => hF (k :: p) x),
          oss_ownValShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ allowSymB L₁ L₂ Γ_symB₁ Γ_symB₂ F₁ F₂ (k + 1) fs ts hL hΓB hF]
    | _, _, _, _, _, _, _, _, [], _, _, _, _ => by
      (conv => lhs; rw [List.map_nil, ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def])
    | _, _, _, _, _, _, _, _, _ :: _, [], _, _, _ => by
      (conv => lhs; rw [List.map_cons, ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def])
  termination_by allowSymB _ _ _ _ _ _ _ fs _ => (if allowSymB then 2 else 0, sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownSymBInnerShrOnlyCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownSymBInnerShrOnlyCore env L₂ Γ_symB₂ S γt (ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂ snap) (ossSymValSwapLoan ℓ₁ ℓ₂ v_sym) τ =
          ownSymBInnerShrOnlyCore env L₁ Γ_symB₁ S γt snap v_sym τ
    | _, _, _, _, .none, _, _, _ => by
      (conv => lhs; rw [ossSymBInnerSnapSwapLoan.eq_def, ownSymBInnerShrOnlyCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyCore.eq_def])
    | L₁, L₂, Γ_symB₁, Γ_symB₂, .shr v_in F_in sub _ _ _, _, τ, hL => by
      (conv => lhs; rw [ossSymBInnerSnapSwapLoan.eq_def, ownSymBInnerShrOnlyCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ innerTy kd => cases kd with | Mut => rfl | Shared =>
        dsimp only
        rw [oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ false L₁ L₂ Γ_symB₁ Γ_symB₂ F_in (ossFracMapSwapLoan ℓ₁ ℓ₂ F_in)
            v_in innerTy hL (fun h => by cases h) (fun p x => by simp [ossFracMapSwapLoan, ossSwapLoan_invol]),
          oss_ownSymBInnerShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ sub v_in innerTy hL]
      | _ => rfl
    | L₁, L₂, Γ_symB₁, Γ_symB₂, .fields ss, v_sym, τ, hL => by
      (conv => lhs; rw [ossSymBInnerSnapSwapLoan.eq_def, ownSymBInnerShrOnlyCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyCore.eq_def]); simp only [oss_map_attach_innerSwapLoan]
      cases v_sym with
      | box inner => rw [ossSymValSwapLoan.eq_def]; cases ovsStripPatternsCore τ with | box innerTy => (cases h1 : ss with | nil => rfl | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); dsimp only [List.map]; exact oss_ownSymBInnerShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ s inner innerTy hL | cons _ _ => rfl) | _ => rfl
      | borrowMut _ inner => rw [ossSymValSwapLoan.eq_def]; cases ovsStripPatternsCore τ with | ref _ innerTy kd => (cases kd with | Shared => rfl | Mut => cases h1 : ss with | nil => rfl | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); dsimp only [List.map]; exact oss_ownSymBInnerShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ s inner innerTy hL | cons _ _ => rfl) | _ => rfl
      | tuple fs => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with
        | tuple τs => dsimp only; simp only [List.length_map]; split; { exact oss_ownSymBInnerShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs τs hL }; { rfl }
        | adt id rs ts cs trs => dsimp only; simp only [List.length_map]; cases structFieldSymTys? env.krate id rs ts cs trs with | none => rfl | some fTys => dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs fTys hL }; { rfl }
        | _ => rfl
      | variant tyId vid disc fs => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs => dsimp only; simp only [List.length_map]; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => rfl | some vTys => dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs vTys hL }; { rfl } }; { rfl }
        | _ => rfl
      | array _ es => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with | array elemTy' _ => (dsimp only; simp only [List.length_map]; split; { exact oss_ownSymBInnerShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss es (List.replicate es.length elemTy') hL }; { rfl }) | _ => rfl
      | slice _ es => rw [ossSymValSwapLoan.eq_def]; simp only [oss_map_attach_swapLoan]; cases ovsStripPatternsCore τ with | array elemTy' _ | slice elemTy' => (dsimp only; simp only [List.length_map]; split; { exact oss_ownSymBInnerShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss es (List.replicate es.length elemTy') hL }; { rfl }) | _ => rfl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
        rw [ossSymValSwapLoan.eq_def]
  termination_by _ _ _ _ snap _ _ => (1, sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownSymBInnerShrOnlyListCore_swapLoan (env : HiTypeEnv T GF Eff pc)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan) :
      ∀ (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ_symB₁ Γ_symB₂ : SymBValEnv) (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x)) →
        ownSymBInnerShrOnlyListCore env L₂ Γ_symB₂ S γt (ss.map (ossSymBInnerSnapSwapLoan ℓ₁ ℓ₂)) (fs.map (ossSymValSwapLoan ℓ₁ ℓ₂)) τs =
          ownSymBInnerShrOnlyListCore env L₁ Γ_symB₁ S γt ss fs τs
    | L₁, L₂, Γ_symB₁, Γ_symB₂, s :: ss, f :: fs, t :: ts, hL => by
      (conv => lhs; rw [List.map_cons, List.map_cons, ownSymBInnerShrOnlyListCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyListCore.eq_def]); dsimp only
      rw [oss_ownSymBInnerShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ s f t hL,
          oss_ownSymBInnerShrOnlyListCore_swapLoan env S γt ℓ₁ ℓ₂ L₁ L₂ Γ_symB₁ Γ_symB₂ ss fs ts hL]
    | _, _, _, _, [], _, _, _ => by
      (conv => lhs; rw [List.map_nil, ownSymBInnerShrOnlyListCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyListCore.eq_def])
    | _, _, _, _, _ :: _, [], _, _ => by
      (conv => lhs; rw [List.map_cons, List.map_nil, ownSymBInnerShrOnlyListCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyListCore.eq_def])
    | _, _, _, _, _ :: _, _ :: _, [], _ => by
      (conv => lhs; rw [List.map_cons, List.map_cons, ownSymBInnerShrOnlyListCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyListCore.eq_def])
  termination_by _ _ _ _ ss _ _ => (1, sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

private theorem oss_OwnValShrOnly_swapLoan (env : HiTypeEnv T GF Eff pc)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ₁ ℓ₂ : LLBC.Loan)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (hL : ∀ x, L₁ x = L₂ (ossSwapLoan ℓ₁ ℓ₂ x))
    (Γ_symB : SymBValEnv) (F₁ F₂ : BorShrFracMap) (v_sym : SymVal) (τ : SymTy)
    (hF : ∀ p x, F₁.get? p x = F₂.get? p (ossSwapLoan ℓ₁ ℓ₂ x)) :
    OwnValShrOnly env L₂ Γ_symB S γt F₂ (ossSymValSwapLoan ℓ₁ ℓ₂ v_sym) τ =
      OwnValShrOnly env L₁ (ossSymBEnvSwapLoan ℓ₁ ℓ₂ Γ_symB) S γt F₁ v_sym τ := by
  unfold OwnValShrOnly
  exact oss_ownValShrOnlyCore_swapLoan env S γt ℓ₁ ℓ₂ true L₁ L₂ _ Γ_symB F₁ F₂ v_sym τ hL (fun _ => rfl) hF

private def ossSymBEnvSwapKey (σ₁ σ₂ : SymId) (Γ_symB : SymBValEnv) : SymBValEnv :=
  let Γ₁ := match Γ_symB.get? σ₂ with | some e => Γ_symB.insert σ₁ e | none => Γ_symB.erase σ₁
  match Γ_symB.get? σ₁ with | some e => Γ₁.insert σ₂ e | none => Γ₁.erase σ₂

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossSymBEnvSwapKey_spec (σ_new σ_old : SymId) (Γ_symB : SymBValEnv) :
    ∀ s, s ≠ σ_new → Γ_symB.get? (if s == σ_old then σ_new else s) = (ossSymBEnvSwapKey σ_new σ_old Γ_symB).get? s := by
  intro s hne; dsimp only [ossSymBEnvSwapKey]
  have get_er_self : ∀ (Γ : SymBValEnv) k, (Γ.erase k).get? k = none := fun Γ k => by
    simp [SymBValEnv.get?, SymBValEnv.erase, Std.ReflCmp.compare_self]
  have get_er_ne : ∀ (Γ : SymBValEnv) {k k'}, k' ≠ k → (Γ.erase k).get? k' = Γ.get? k' := by
    intro Γ k k' hk
    simp only [SymBValEnv.get?, SymBValEnv.erase, Std.ExtTreeMap.getElem?_erase]
    split
    · rename_i hcmp; exact absurd (Std.LawfulEqCmp.eq_of_compare hcmp) (Ne.symm hk)
    · rfl
  by_cases hs : s = σ_old
  · subst hs; simp only [beq_self_eq_true, ↓reduceIte]
    cases Γ_symB.get? σ_new with
    | none => dsimp only; exact (get_er_self _ _).symm
    | some _ => dsimp only; exact (SymBValEnv.get?_insert_self _ _ _).symm
  · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
    have h₁ : ∀ Γ₁ : SymBValEnv, (match Γ_symB.get? σ_new with | some e => Γ₁.insert σ_old e | none => Γ₁.erase σ_old).get? s = Γ₁.get? s := fun Γ₁ => by
      cases Γ_symB.get? σ_new with
      | none => dsimp only; exact get_er_ne Γ₁ hs
      | some _ => dsimp only; exact SymBValEnv.get?_insert_ne Γ₁ hs _
    rw [h₁]; cases Γ_symB.get? σ_old with
    | none => dsimp only; exact (get_er_ne Γ_symB hne).symm
    | some _ => dsimp only; exact (SymBValEnv.get?_insert_ne Γ_symB hne _).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_containsSymB_list_false {σ : SymId} {xs : List SymVal}
    (h : (xs.attach.any fun f => f.val.containsSymB σ) = false) :
    ∀ f ∈ xs, f.containsSymB σ = false := by
  rw [List.any_eq_false] at h; intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach xs ⟨f, hf⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_substSymB_slice_match_iff (σ_new σ_old : SymId) (v : SymVal) (N : Nat) :
    (match v.substSymB σ_new σ_old with | .slice _ es => es.length = N | _ => True) ↔
      (match v with | .slice _ es => es.length = N | _ => True) := by
  cases v <;> simp [SymVal.substSymB]

private theorem oss_stripPatterns_eq_of_eqv (env : HiTypeEnv T GF Eff pc)
    (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F₁ F₂ : BorShrFracMap) (v₁ v₂ : SymVal) (v_llbc : LLBCVal)
    (hnot₁ : ∀ t ℓ σ snap, v₁ ≠ .bot t ∧ v₁ ≠ .loanMut ℓ t ∧ v₁ ≠ .ignored t ∧ v₁ ≠ .sym σ t ∧ v₁ ≠ .symB σ t ∧ v₁ ≠ .loanShr ℓ snap)
    (hnot₂ : ∀ t ℓ σ snap, v₂ ≠ .bot t ∧ v₂ ≠ .loanMut ℓ t ∧ v₂ ≠ .ignored t ∧ v₂ ≠ .sym σ t ∧ v₂ ≠ .symB σ t ∧ v₂ ≠ .loanShr ℓ snap) :
    ∀ τ : SymTy,
      (OwnValLoanFrac env L₂ Γ Γ_symB₂ S γt F₂ v₂ (ovsStripPatterns τ) v_llbc ⊣⊢@{IProp GF}
        OwnValLoanFrac env L₁ Γ Γ_symB₁ S γt F₁ v₁ (ovsStripPatterns τ) v_llbc) →
      OwnValLoanFrac env L₂ Γ Γ_symB₂ S γt F₂ v₂ τ v_llbc ⊣⊢@{IProp GF}
        OwnValLoanFrac env L₁ Γ Γ_symB₁ S γt F₁ v₁ τ v_llbc
  | .pattern base pat, h => by
    have ih := oss_stripPatterns_eq_of_eqv env L₁ L₂ Γ Γ_symB₁ Γ_symB₂ S γt F₁ F₂ v₁ v₂ v_llbc hnot₁ hnot₂ base (by simpa [ovsStripPatterns] using h)
    refine (OwnValLoanFrac_pattern_iff env L₂ Γ Γ_symB₂ S γt F₂ v₂ base pat v_llbc hnot₂).trans
      (ih.trans (OwnValLoanFrac_pattern_iff env L₁ Γ Γ_symB₁ S γt F₁ v₁ base pat v_llbc hnot₁).symm)
  | .scalar _, h | .tuple _, h | .adt _ _ _ _ _, h | .array _ _, h | .slice _, h | .box _, h
  | .ref _ _ _, h | .rawPtr _ _, h | .fnPtr _ _, h | .fnDef _ _, h | .typeVar _, h | .traitType _ _, h | .never, h => h

private theorem oss_OwnValLoanFrac_substSymB_key (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ_new σ_old : SymId)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
    ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal), v_sym.containsSymB σ_new = false →
      OwnValLoanFrac env L Γ Γ_symB' S γt F (v_sym.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  have hno_cb : ∀ v : SymVal, v.hasNoSymB = true → ∀ σ, v.containsSymB σ = false := by
    intro v h σ; induction v using SymVal.ind with
    | symB _ _ => simp [SymVal.hasNoSymB] at h
    | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h; simp only [SymVal.containsSymB, List.any_eq_false]
      intro ⟨f, hf⟩ _; have hb : f.hasNoSymB = true := by cases hf' : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hf'] at this
      rw [ih f hf hb]; decide
    | _ => simp [SymVal.containsSymB]
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
      (∀ f ∈ fs, ∀ F' τ' v', f.containsSymB σ_new = false → OwnValLoanFrac env L Γ Γ_symB' S γt F' (f.substSymB σ_new σ_old) τ' v' ⊣⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F' f τ' v') →
      (∀ f ∈ fs, f.containsSymB σ_new = false) → OwnValLoanFracList env L Γ Γ_symB' S γt F k (fs.map (SymVal.substSymB σ_new σ_old)) τs vs ⊣⊢@{IProp GF} OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs := by
    intro F k fs; induction fs generalizing k with
    | nil => intro τs vs _ _; cases τs <;> cases vs <;> first | exact (OwnValLoanFracList_nil_iff ..).trans (OwnValLoanFracList_nil_iff ..).symm | exact (OwnValLoanFracList_mismatch_len_false (hne := by simp) ..).trans (OwnValLoanFracList_mismatch_len_false (hne := by simp) ..).symm
    | cons g gs ihg => intro τs vs hih hgs; cases τs with
      | nil => exact (OwnValLoanFracList_mismatch_len_false (hne := by simp) ..).trans (OwnValLoanFracList_mismatch_len_false (hne := by simp) ..).symm
      | cons t ts => cases vs with
        | nil => exact (OwnValLoanFracList_mismatch_len_false (hne := by simp) ..).trans (OwnValLoanFracList_mismatch_len_false (hne := by simp) ..).symm
        | cons v vs => simp only [List.map_cons]; exact (OwnValLoanFracList_cons_iff ..).trans ((BI.sep_congr (hih g (.head _) (F.atIdx k) t v (hgs g (.head _))) (ihg (k + 1) ts vs (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz)))).trans (OwnValLoanFracList_cons_iff ..).symm)
  intro F v_sym τ v_llbc hfr
  induction v_sym using SymVal.ind generalizing F τ v_llbc with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp only [SymVal.substSymB]
    exact OwnValLoanFrac_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ hs => by simp [SymVal.containsSymB] at hs)
      (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  | symB σ τ_b =>
    simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr; rw [SymVal.substSymB.eq_def]
    refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB' S γt F (if σ == σ_old then σ_new else σ) τ_b τ v_llbc).trans (.trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm)
    rw [hΓ' σ hfr.symm]; isplit <;> iintro ⟨%e, %hg, Hval, Hin⟩ <;> iexists e <;> (isplitr; · { ipureintro; exact hg })
    · isplitl [Hval]
      · iapply (ownValLoanFracCore_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt false
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs => by rw [hno_cb e.valSym e.noSymB σ'] at hs; cases hs)
          (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).mp; iexact Hval
      · iapply (OwnSymBInner_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt e.inner e.valSym e.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mp; iexact Hin
    · isplitl [Hval]
      · iapply (ownValLoanFracCore_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt false
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs => by rw [hno_cb e.valSym e.noSymB σ'] at hs; cases hs)
          (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).mpr; iexact Hval
      · iapply (OwnSymBInner_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt e.inner e.valSym e.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mpr; iexact Hin
  | loanShr ℓ snap ih =>
    have ih' := fun u_s => ih F.atInner τ u_s (by simpa [SymVal.containsSymB] using hfr); rw [SymVal.substSymB.eq_def]
    cases hp : S.get? (L ℓ) with
    | none =>
      refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB' S γt F ℓ _ τ v_llbc hp).trans (.trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm)
      isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
      · iapply (ih' u_s).mp; iexact H
      · iapply (ih' u_s).mpr; iexact H
    | some e => cases hos : e.ownsSnap with
      | true => exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB' S γt F ℓ _ τ v_llbc hp hos).trans (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
      | false => exact (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB' S γt F ℓ _ τ v_llbc hp hos).trans ((BI.sep_congr .rfl (ih' e.valLlbc)).trans (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm)
  | box inner ih =>
    rw [SymVal.substSymB.eq_def]; dsimp only
    refine oss_stripPatterns_eq_of_eqv env L L Γ Γ_symB Γ_symB' S γt F F (.box inner) (.box (inner.substSymB σ_new σ_old)) v_llbc (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) τ ?_
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | box innerTy => cases v_llbc with | box p_h iv => exact (OwnValLoanFrac_box_iff env L Γ Γ_symB' S γt F _ innerTy p_h iv).trans ((ih F.atInner innerTy iv (by simpa [SymVal.containsSymB] using hfr)).trans (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).symm) | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | borrowMut ℓ inner ih =>
    rw [SymVal.substSymB.eq_def]; dsimp only
    refine oss_stripPatterns_eq_of_eqv env L L Γ Γ_symB Γ_symB' S γt F F (.borrowMut ℓ inner) (.borrowMut ℓ (inner.substSymB σ_new σ_old)) v_llbc (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) τ ?_
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | ref ρ innerTy kd =>
      have ih' := fun v_in => ih F.atInner innerTy v_in (by simpa [SymVal.containsSymB] using hfr)
      cases kd with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | Mut => cases huns : isUnsizedTarget env innerTy with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB' S γt F ℓ _ ρ innerTy v_llbc huns).trans (.trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm)
          isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; · { ipureintro; exact hv })
          · iapply (ih' v_in).mp; iexact H
          · iapply (ih' v_in).mpr; iexact H
        | true => cases hsem : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); simp only [huns, ↓reduceIte, hsem]; exact .rfl
          | some I =>
            have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB' S γt F ℓ _ ρ innerTy v_llbc hsem hunsized).trans (.trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm)
            isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;> iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
            · isplitl [Hdisj]; { icases Hdisj with ⟨%heq | ⟨%p_t, %N, %amt, %id, %off, #Ht, #Hpm, %⟨hm, hw, ha, hl, hty⟩⟩⟩; { ileft; ipureintro; exact heq }; { iright; iexists p_t, N, amt, id, off; isplitr; { iexact Ht }; isplitr; { iexact Hpm }; ipureintro; exact ⟨hm, hw, ha, (oss_substSymB_slice_match_iff σ_new σ_old inner N).mp hl, hty⟩ } }; isplitl [Hpl]; { iexact Hpl }; iapply (ih' v_in).mp; iexact Hrec
            · isplitl [Hdisj]; { icases Hdisj with ⟨%heq | ⟨%p_t, %N, %amt, %id, %off, #Ht, #Hpm, %⟨hm, hw, ha, hl, hty⟩⟩⟩; { ileft; ipureintro; exact heq }; { iright; iexists p_t, N, amt, id, off; isplitr; { iexact Ht }; isplitr; { iexact Hpm }; ipureintro; exact ⟨hm, hw, ha, (oss_substSymB_slice_match_iff σ_new σ_old inner N).mpr hl, hty⟩ } }; isplitl [Hpl]; { iexact Hpl }; iapply (ih' v_in).mpr; iexact Hrec
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | tuple fs ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    refine oss_stripPatterns_eq_of_eqv env L L Γ Γ_symB Γ_symB' S γt F F (.tuple fs) ((SymVal.tuple fs).substSymB σ_new σ_old) v_llbc (fun _ _ _ _ => by simp) (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) τ ?_
    rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_eq]; cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | tuple τs => cases v_llbc with | tuple vs => refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB' S γt F _ τs vs).trans (.trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm); simp only [List.length_map]; exact BI.sep_congr .rfl (hlist F 0 fs τs vs ih hm) | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | adt id rs ts cs trs => cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); simp only [hst]; exact .rfl
        | some fTys =>
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB' S γt F _ id rs ts cs trs vs hst).trans (.trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm)
          simp only [List.length_map]; exact BI.sep_congr .rfl (hlist F 0 fs fTys vs ih hm)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | variant tyId vid disc fs ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    refine oss_stripPatterns_eq_of_eqv env L L Γ Γ_symB Γ_symB' S γt F F (.variant tyId vid disc fs) ((SymVal.variant tyId vid disc fs).substSymB σ_new σ_old) v_llbc (fun _ _ _ _ => by simp) (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) τ ?_
    rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_eq]; cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | adt tyId' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases h1 : tyId = tyId'
        · by_cases h2 : disc = d'
          · subst h1 h2
            cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none =>
              unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def])
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
            | some vTys =>
              refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB' S γt F tyId vid disc _ rs ts cs trs vs hen).trans
                (.trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm)
              simp only [List.length_map]; exact BI.sep_congr .rfl (hlist F 0 fs vTys vs ih hm)
          · unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def])
            simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        · unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def])
          simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | array elemTy es ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    refine oss_stripPatterns_eq_of_eqv env L L Γ Γ_symB Γ_symB' S γt F F (.array elemTy es) ((SymVal.array elemTy es).substSymB σ_new σ_old) v_llbc (fun _ _ _ _ => by simp) (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) τ ?_
    rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_eq]; cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | array elemTy' len => cases v_llbc with | array vs => refine (OwnValLoanFrac_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' _ len vs).trans (.trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm); simp only [List.length_map]; exact BI.sep_congr .rfl (hlist F 0 es (List.replicate es.length elemTy') vs ih hm) | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | slice elemTy es ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    refine oss_stripPatterns_eq_of_eqv env L L Γ Γ_symB Γ_symB' S γt F F (.slice elemTy es) ((SymVal.slice elemTy es).substSymB σ_new σ_old) v_llbc (fun _ _ _ _ => by simp) (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) τ ?_
    rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_eq]; cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | slice elemTy' => cases v_llbc with | slice vs => refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB' S γt F elemTy elemTy' _ vs).trans (.trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm); simp only [List.length_map]; exact BI.sep_congr .rfl (hlist F 0 es (List.replicate es.length elemTy') vs ih hm) | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | array elemTy' len => cases v_llbc with | array vs => refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' _ len vs).trans (.trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm); simp only [List.length_map]; exact BI.sep_congr .rfl (hlist F 0 es (List.replicate es.length elemTy') vs ih hm) | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl

mutual
  private theorem oss_ownValShrOnlyCore_false_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
        ownValShrOnlyCore env L Γ_symB₁ S γt false F v τ = ownValShrOnlyCore env L Γ_symB₂ S γt false F v τ
    | F, .loanShr ℓ snap, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases S.get? (L ℓ) with
      | none => exact oss_ownValShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F.atInner snap τ
      | some e => dsimp only; cases e.ownsSnap with | false => exact oss_ownValShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F.atInner snap τ | true => rfl
    | F, .box inner, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | box i => exact oss_ownValShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F.atInner inner i | _ => rfl
    | F, .borrowMut _ inner, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | ref _ i kd => (cases kd with | Shared => rfl | Mut => exact oss_ownValShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F.atInner inner i) | _ => rfl
    | F, .tuple fs, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with
      | tuple τs => exact oss_ownValShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F 0 fs τs
      | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => rfl | some fTys => exact oss_ownValShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F 0 fs fTys
      | _ => rfl
    | F, .variant tyId vid disc fs, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => rfl | some vTys => exact oss_ownValShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F 0 fs vTys }; { rfl }
      | _ => rfl
    | F, .array _ es, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | array e _ => exact oss_ownValShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F 0 es _ | _ => rfl
    | F, .slice _ es, τ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with | slice e | array e _ => exact oss_ownValShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F 0 es _ | _ => rfl
    | _, .symB _ _, _ | _, .bool _, _ | _, .int _ _, _ | _, .char _, _ | _, .fnDef _, _ | _, .boxDerefPtr _ _, _ | _, .bot _, _
    | _, .loanMut _ _, _ | _, .borrowShr _ _, _ | _, .borrowRes _ _, _ | _, .borrowFake _, _ | _, .sym _ _, _ | _, .ignored _, _ => by
      (conv => lhs; rw [ownValShrOnlyCore.eq_def]; dsimp only)
      try ((conv => rhs; rw [ownValShrOnlyCore.eq_def]; dsimp only); try rfl)
  termination_by _ v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem oss_ownValShrOnlyListCore_false_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
        ownValShrOnlyListCore env L Γ_symB₁ S γt false F k fs τs = ownValShrOnlyListCore env L Γ_symB₂ S γt false F k fs τs
    | F, k, f :: fs, t :: ts => by
      (conv => lhs; rw [ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def]); dsimp only
      rw [oss_ownValShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt (F.atIdx k) f t,
          oss_ownValShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F (k + 1) fs ts]
    | _, _, [], _ | _, _, _ :: _, [] => by
      (conv => lhs; rw [ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def])
  termination_by _ _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem oss_ownSymBInnerShrOnlyCore_false_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (snap : SymBInnerSnap) (v : SymVal) (τ : SymTy),
        ownSymBInnerShrOnlyCore env L Γ_symB₁ S γt snap v τ = ownSymBInnerShrOnlyCore env L Γ_symB₂ S γt snap v τ
    | .none, _, _ => by
      (conv => lhs; rw [ownSymBInnerShrOnlyCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyCore.eq_def])
    | .shr v_in F_in sub _ _ _, _, τ => by
      (conv => lhs; rw [ownSymBInnerShrOnlyCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyCore.eq_def]); dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ i kd => cases kd with | Mut => rfl | Shared =>
        dsimp only
        rw [oss_ownValShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt F_in v_in i,
            oss_ownSymBInnerShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt sub v_in i]
      | _ => rfl
    | .fields ss, v, τ => by
      (conv => lhs; rw [ownSymBInnerShrOnlyCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyCore.eq_def]); dsimp only
      cases v with
      | box inner => cases ovsStripPatternsCore τ with | box innerTy => (cases h1 : ss with | nil => rfl | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); exact oss_ownSymBInnerShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt s inner innerTy | cons _ _ => rfl) | _ => rfl
      | borrowMut _ inner => cases ovsStripPatternsCore τ with | ref _ innerTy k => (cases k with | Shared => rfl | Mut => cases h1 : ss with | nil => rfl | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); exact oss_ownSymBInnerShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt s inner innerTy | cons _ _ => rfl) | _ => rfl
      | tuple fs => cases ovsStripPatternsCore τ with
        | tuple τs => dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt ss fs τs }; { rfl }
        | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => rfl | some fTys => dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt ss fs fTys }; { rfl }
        | _ => rfl
      | variant tyId vid disc fs => cases ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => rfl | some vTys => dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt ss fs vTys }; { rfl } }; { rfl }
        | _ => rfl
      | array _ es => cases ovsStripPatternsCore τ with | array elemTy' _ => (dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt ss es (List.replicate es.length elemTy') }; { rfl }) | _ => rfl
      | slice _ es => cases ovsStripPatternsCore τ with | slice elemTy' | array elemTy' _ => (dsimp only; split; { exact oss_ownSymBInnerShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt ss es (List.replicate es.length elemTy') }; { rfl }) | _ => rfl
      | _ => cases ovsStripPatternsCore τ <;> rfl
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem oss_ownSymBInnerShrOnlyListCore_false_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        ownSymBInnerShrOnlyListCore env L Γ_symB₁ S γt ss fs τs = ownSymBInnerShrOnlyListCore env L Γ_symB₂ S γt ss fs τs
    | s :: ss, f :: fs, t :: ts => by
      (conv => lhs; rw [ownSymBInnerShrOnlyListCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyListCore.eq_def]); dsimp only
      rw [oss_ownSymBInnerShrOnlyCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt s f t,
          oss_ownSymBInnerShrOnlyListCore_false_irrel env L Γ_symB₁ Γ_symB₂ S γt ss fs ts]
    | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      (conv => lhs; rw [ownSymBInnerShrOnlyListCore.eq_def]); (conv => rhs; rw [ownSymBInnerShrOnlyListCore.eq_def])
  termination_by ss _ _ => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem oss_OwnValShrOnly_substSymB_key (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (σ_new σ_old : SymId) (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
    ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy), v_sym.containsSymB σ_new = false →
      OwnValShrOnly env L Γ_symB' S γt F (v_sym.substSymB σ_new σ_old) τ = OwnValShrOnly env L Γ_symB S γt F v_sym τ := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (gs : List SymVal) (τs : List SymTy),
      (∀ g ∈ gs, ∀ F' τ', g.containsSymB σ_new = false → ownValShrOnlyCore env L Γ_symB' S γt true F' (g.substSymB σ_new σ_old) τ' = ownValShrOnlyCore env L Γ_symB S γt true F' g τ') →
      (∀ g ∈ gs, g.containsSymB σ_new = false) → ownValShrOnlyListCore env L Γ_symB' S γt true F k (gs.map (SymVal.substSymB σ_new σ_old)) τs = ownValShrOnlyListCore env L Γ_symB S γt true F k gs τs := by
    intro F k gs; induction gs generalizing k with
    | nil => intro τs _ _; (conv => lhs; rw [List.map_nil, ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def])
    | cons g gs ihg =>
      intro τs hih hgs; cases τs with
      | nil => (conv => lhs; rw [List.map_cons, ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def])
      | cons t ts =>
        (conv => lhs; rw [List.map_cons, ownValShrOnlyListCore.eq_def]); (conv => rhs; rw [ownValShrOnlyListCore.eq_def]); dsimp only
        rw [hih g (.head _) (F.atIdx k) t (hgs g (.head _)), ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
  intro F v_sym τ hfr; unfold OwnValShrOnly
  induction v_sym using SymVal.ind generalizing F τ with
  | symB σ _ =>
    simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def])
    simp only [↓reduceDIte, hΓ' σ hfr.symm]; cases Γ_symB.get? σ with
    | none => rfl
    | some e => dsimp only; rw [oss_ownValShrOnlyCore_false_irrel env L Γ_symB' Γ_symB S γt e.fracMap e.valSym τ, oss_ownSymBInnerShrOnlyCore_false_irrel env L Γ_symB' Γ_symB S γt e.inner e.valSym e.origTy]
  | loanShr ℓ snap ih =>
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
    cases S.get? (L ℓ) with
    | none => exact ih F.atInner τ (by simpa [SymVal.containsSymB] using hfr)
    | some e => dsimp only; cases e.ownsSnap with | false => exact ih F.atInner τ (by simpa [SymVal.containsSymB] using hfr) | true => rfl
  | box _ ih =>
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
    cases ovsStripPatternsCore τ with | box innerTy => exact ih F.atInner innerTy (by simpa [SymVal.containsSymB] using hfr) | _ => rfl
  | borrowMut _ _ ih =>
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
    cases ovsStripPatternsCore τ with | ref _ innerTy kd => (cases kd with | Shared => rfl | Mut => exact ih F.atInner innerTy (by simpa [SymVal.containsSymB] using hfr)) | _ => rfl
  | tuple fs ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_eq]
    cases ovsStripPatternsCore τ with
    | tuple τs => exact hlist F 0 fs τs ih hm
    | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => rfl | some fTys => exact hlist F 0 fs fTys ih hm
    | _ => rfl
  | variant tyId vid disc fs ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_eq]
    cases ovsStripPatternsCore τ with
    | adt tyId' rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => rfl | some vTys => exact hlist F 0 fs vTys ih hm }; { rfl }
    | _ => rfl
  | array _ es ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_eq]
    cases ovsStripPatternsCore τ with | array elemTy' _ => (dsimp only; simp only [List.length_map]; exact hlist F 0 es (List.replicate es.length elemTy') ih hm) | _ => rfl
  | slice _ es ih =>
    have hm := oss_containsSymB_list_false (by rw [SymVal.containsSymB] at hfr; exact hfr)
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); simp only [oss_map_attach_eq]
    cases ovsStripPatternsCore τ with | slice elemTy' | array elemTy' _ => (dsimp only; simp only [List.length_map]; exact hlist F 0 es (List.replicate es.length elemTy') ih hm) | _ => rfl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    (conv => lhs; rw [SymVal.substSymB.eq_def, ownValShrOnlyCore.eq_def]; dsimp only)
    try ((conv => rhs; rw [ownValShrOnlyCore.eq_def]; dsimp only); try rfl)

/-! ### 3b. Mode-A 3-Branch `AnonValMutPayloads` & Transport Lemmas -/

/-- Local, `Ω`-independent symbolic binding coherence matching `OwnStateCore.SymEnvCoherence.symCoherent`
    / `symBPlainSymCoherent` (`OwnStateCore_p2_stage.lean:820–834`). -/
def OssSymBindingCoherent {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (Γ : SymValTypedEnv T GF Eff pc) (vals : SymValEnv ctx) (σ : SymId) (τ' : SymTy) : Prop :=
  (∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ' = some H)
    (a_hi : H.HiTy) (a_l1 : ctx.carrier τ'),
    Γ.Binds σ H a_hi ∧ vals σ τ' = some a_l1 ∧ bridge.rel τ' H hres a_l1 a_hi) ∨
  (∃ (elemTy' : SymTy) (len : Nat)
    (H : HiTyRel T GF Eff pc) (hres : env.resolve? (.array elemTy' len) = some H)
    (a_hi : H.HiTy) (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len)),
    τ' = .slice elemTy' ∧
    Γ.Binds σ H a_hi ∧
    vals σ (.slice elemTy') = some a_sl ∧
    vals σ (.array elemTy' len) = some a_arr ∧
    (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
    cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
    bridge.rel (.array elemTy' len) H hres a_arr a_hi)

mutual
  /-- Detached mutable-borrow payloads for all outer `.borrowMut ℓ w` leaves inside `v : SymVal`
      at `τ : SymTy` (Mode-A 3-branch: unsized → `EvalSymVal` + `SlotCarrierBridgeRel` + pins;
      sized `env.resolve? = some H` → Layer-3 `(L ℓ ↦addr p_loc) ∗ H.semInterp.ownPlace`;
      opaque `none` → deferred wand with local `OssSymBindingCoherent` converting `OwnValLoanFrac`
      into `∃ a_in, ⌜EvalSymVal ...⌝ ∗ LoanMutSlotPayload ∗ OwnValShrOnly`). -/
  noncomputable def AnonValMutPayloads {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
      (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal := .unit) : IProp GF :=
    match τ with
    | .pattern τ_in _ => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ_in v_llbc
    | .box τ_in =>
      match v with
      | .box w => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w τ_in (match v_llbc with | .box _ v' => v' | _ => .unit)
      | _ => iprop(emp)
    | .ref _ τ_in .Mut =>
      match v with
      | .borrowMut ℓ w =>
        if isUnsizedTarget env τ_in then
          iprop(∃ a_in : ctx.carrier τ_in,
            ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
            NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in)
        else
          let v_l := match v_llbc with | .borrowMut _ vi => vi | _ => .unit
          match env.resolve? τ_in with
          | some H =>
            iprop(∃ (a_in : ctx.carrier τ_in) (p_loc : MrPlace),
              ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
              ((L ℓ) ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_l ∗
              NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in)
          | none =>
            iprop(∃ a_in : ctx.carrier τ_in,
              ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in ∧
                SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
              (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
                    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
                    (vals_symB' : SymValEnv ctx) (F_w : BorShrFracMap),
                  ⌜(∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
                   (∀ s τ₀, symValContainsSymTy s τ₀ w →
                     OssSymBindingCoherent env ctx bridge Γ' env_exec.vals s τ₀) ∧
                   (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → Γ_symB'.get? σ₀ = some e₀ →
                     e₀.origTy = τ_b ∧
                     (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
                       OssSymBindingCoherent env ctx bridge Γ' vals_symB' s τ₀) ∧
                     ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
                       env_exec.vals σ₀ τ_b = some a_b ∧
                       EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
                   vals_symB'.StatTypeUniq⌝ -∗
                  OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_w w τ_in v_l -∗
                  LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
                  OwnValShrOnly env L' Γ_symB' S' γt F_w w τ_in) ∗
              NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in)
      | _ => iprop(emp)
    | .tuple τs =>
      match v with
      | .tuple vs => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs (match v_llbc with | .tuple ls => ls | _ => [])
      | _ => iprop(emp)
    | .adt id rs ts cs trs =>
      match v with
      | .tuple vs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs fTys (match v_llbc with | .tuple ls => ls | _ => [])
        | none => iprop(emp)
      | .variant tyId vid disc vs =>
        if tyId == id then
          match enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | some vTys => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs vTys (match v_llbc with | .variant _ ls => ls | _ => [])
          | none => iprop(emp)
        else iprop(emp)
      | _ => iprop(emp)
    | .array elemTy _ | .slice elemTy =>
      match v with
      | .array _ es | .slice _ es =>
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin es (es.map fun _ => elemTy)
          (match v_llbc with | .array ls | .slice ls => ls | _ => [])
      | _ => iprop(emp)
    | _ => iprop(emp)
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def AnonValMutPayloadsList {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
      List SymVal → List SymTy → (vs_l : List LLBCVal := []) → IProp GF
    | v :: vs, τ :: τs, vs_l =>
      iprop(AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ (vs_l.headD .unit) ∗
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l.tail)
    | _, _, _ => iprop(emp)
  termination_by vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- Single-slot `AnonMutPayloads` entry partitioned cleanly against `OwnAnonPolyVals`. -/
noncomputable def AnonMutSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (u : LLBC.Unnamed) (v_sym : SymVal) (v_llbc : LLBCVal := .unit) : IProp GF :=
  match anonTy? u, anonApp? u with
  | some τ_a, none => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_sym τ_a v_llbc
  | _, _ => iprop(emp)

@[simp] theorem AnonMutSlot_eq_emp_of_anonApp_some {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {anonApp? : LLBC.Unnamed → Option TyApp} {u : LLBC.Unnamed} {t_u : TyApp}
    (ht : anonApp? u = some t_u) (v_sym : SymVal) (v_llbc : LLBCVal := .unit) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym v_llbc = iprop(emp) := by
  unfold AnonMutSlot; cases anonTy? u <;> simp [ht]

theorem AnonMutSlot_eq_of_anonApp_none {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {anonTy? : LLBC.Unnamed → Option SymTy} (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {anonApp? : LLBC.Unnamed → Option TyApp} {u : LLBC.Unnamed} {τ_a : SymTy}
    (hτ : anonTy? u = some τ_a) (ht : anonApp? u = none) (v_sym : SymVal) (v_llbc : LLBCVal := .unit) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym v_llbc =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_sym τ_a v_llbc := by
  simp [AnonMutSlot, hτ, ht]

/-- Whole-state detached mutable-borrow payload bag over `Ω.anons`, partitioned against `OwnAnonPolyVals`. -/
noncomputable def AnonMutPayloads {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) : IProp GF :=
  iprop([∗list] p ∈ Ω.anons.toList, AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? p.1 p.2 (llbcAnon p.1))

theorem AnonMutPayloads_empty {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin SymState.empty env_exec anonApp? llbcAnon ⊣⊢@{IProp GF} iprop(emp) := by
  unfold AnonMutPayloads; simp only [SymState.empty, cntExtTreeMap_empty_toList]; exact BigSepL.bigSepL_nil

theorem AnonMutPayloads_congr_ctx {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy} {anonApp₁? anonApp₂? : LLBC.Unnamed → Option TyApp}
    (placePin : BackSlotKey → List MrPlace) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (hτ : ∀ u v, Ω.getAnon? u = some v → anonTy₁? u = anonTy₂? u)
    (ht : ∀ u v, Ω.getAnon? u = some v → anonApp₁? u = anonApp₂? u)
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal}
    (hll : ∀ u v, Ω.getAnon? u = some v → llbcAnon₁ u = llbcAnon₂ u := by intros; rfl) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy₁? placePin Ω env_exec anonApp₁? llbcAnon₁ ⊣⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy₂? placePin Ω env_exec anonApp₂? llbcAnon₂ := by
  unfold AnonMutPayloads
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem) <;>
    simp only [AnonMutSlot, hτ u v hu, ht u v hu, hll u v hu] <;> exact .rfl

private theorem oss_LoanMutSlotPayload_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ℓ : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hsr : slotRes₁ (.loan ℓ) τ a_l1 ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a_l1) :
    LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) τ a_l1 ⊢@{IProp GF}
      LoanMutSlotPayload env ctx bridge L γt slotRes₂ U (.loan ℓ) τ a_l1 := by
  unfold LoanMutSlotPayload; dsimp only; split; { exact .rfl }; { exact BI.sep_mono .rfl hsr }

private theorem oss_LoanMutSlotPayload_rename_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) {ℓ₁ ℓ₂ : LLBC.Loan} (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hL : L₂ ℓ₂ = L₁ ℓ₁) (hsr : slotRes₂ (.loan ℓ₂) τ a_l1 = slotRes₁ (.loan ℓ₁) τ a_l1) :
    LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U (.loan ℓ₂) τ a_l1 =
      LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U (.loan ℓ₁) τ a_l1 := by
  unfold LoanMutSlotPayload; dsimp only; split <;> simp only [hL, hsr]

private def ossValShapeTag : SymVal → Nat
  | .box _ => 1 | .borrowMut _ _ => 2 | .tuple _ => 3 | .variant _ _ _ _ => 4 | .array _ _ => 5 | .slice _ _ => 6 | _ => 0

private structure OssSymValMapSpec (f : SymVal → SymVal) (fLoan : LLBC.Loan → LLBC.Loan) : Prop where
  tag_eq : ∀ v, ossValShapeTag (f v) = ossValShapeTag v
  box_eq : ∀ w, f (.box w) = .box (f w)
  bm_eq  : ∀ ℓ w, f (.borrowMut ℓ w) = .borrowMut (fLoan ℓ) (f w)
  tup_eq : ∀ vs, f (.tuple vs) = .tuple (vs.map f)
  var_eq : ∀ a b c vs, f (.variant a b c vs) = .variant a b c (vs.map f)
  arr_eq : ∀ et es, ∃ et', f (.array et es) = .array et' (es.map f)
  sl_eq  : ∀ et es, ∃ et', f (.slice et es) = .slice et' (es.map f)

private structure OssSymValSubClosed (inv : SymVal → Prop) : Prop where
  box_sub : ∀ w, inv (.box w) → inv w
  tup_sub : ∀ vs, inv (.tuple vs) → ∀ v ∈ vs, inv v
  var_sub : ∀ a b c vs, inv (.variant a b c vs) → ∀ v ∈ vs, inv v
  arr_sub : ∀ et es, inv (.array et es) → ∀ e ∈ es, inv e
  sl_sub  : ∀ et es, inv (.slice et es) → ∀ e ∈ es, inv e

private def ossStripTopPat : SymTy → SymTy
  | .pattern base _ => ossStripTopPat base | τ => τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossStripTopPat_not_pattern : ∀ (τ b : SymTy) (p : TypePattern), ossStripTopPat τ ≠ .pattern b p
  | .pattern base _, b, p => ossStripTopPat_not_pattern base b p
  | .scalar _, _, _ | .tuple _, _, _ | .adt _ _ _ _ _, _, _ | .array _ _, _, _ | .slice _, _, _ | .box _, _, _
  | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnPtr _ _, _, _ | .fnDef _ _, _, _ | .typeVar _, _, _ | .traitType _ _, _, _ | .never, _, _ => fun h => by cases h

private theorem oss_AnonValMutPayloads_stripTopPat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) (v : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v (ossStripTopPat τ) v_llbc =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc
  | .pattern base _ => by rw [ossStripTopPat, oss_AnonValMutPayloads_stripTopPat env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v v_llbc base]; conv => rhs; rw [AnonValMutPayloads.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl

private theorem oss_AnonValMutPayloads_eq_emp_of_tag_zero {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {v : SymVal} (ht : ossValShapeTag v = 0) (τ : SymTy) (v_llbc : LLBCVal) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc = iprop(emp) := by
  rw [← oss_AnonValMutPayloads_stripTopPat env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v v_llbc τ]
  generalize hτ : ossStripTopPat τ = τ'; cases τ' with
  | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
  | box _ | tuple _ | adt _ _ _ _ _ | array _ _ | slice _ => rw [AnonValMutPayloads.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | ref _ _ kd => cases kd with | Shared => rw [AnonValMutPayloads.eq_def] | Mut => rw [AnonValMutPayloads.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | _ => rw [AnonValMutPayloads.eq_def]

private theorem oss_AnonValMutPayloadsList_step {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {f : SymVal → SymVal} {inv : SymVal → Prop} :
    ∀ (vs : List SymVal),
      (∀ w ∈ vs, ∀ τ' v_l, inv w →
        AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ w τ' v_l ⊢@{IProp GF}
          AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (f w) τ' v_l) →
      ∀ (τs : List SymTy) (vs_l : List LLBCVal), (∀ w ∈ vs, inv w) →
        AnonValMutPayloadsList env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ vs τs vs_l ⊢@{IProp GF}
          AnonValMutPayloadsList env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (vs.map f) τs vs_l
  | [], _, _, _, _ => by rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
  | _ :: _, _, [], _, _ => by rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
  | v :: vs', ih, τ :: τs', vs_l, hvs => by
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    exact BI.sep_mono (ih v (.head _) τ (vs_l.headD .unit) (hvs v (.head _)))
      (oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs' (fun w hw => ih w (.tail _ hw)) τs' vs_l.tail (fun w hw => hvs w (.tail _ hw)))

private theorem oss_AnonValMutPayloads_map {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {f : SymVal → SymVal} {fLoan : LLBC.Loan → LLBC.Loan} (hf : OssSymValMapSpec f fLoan)
    {inv : SymVal → Prop} (hinv : OssSymValSubClosed inv)
    (hbm_un : ∀ ℓ w τ_in, inv (.borrowMut ℓ w) → isUnsizedTarget env τ_in = true →
      (∃ a_in : ctx.carrier τ_in, ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in) ⊢@{IProp GF}
      (∃ a_in : ctx.carrier τ_in, ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals (f w) τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ (fLoan ℓ) (fun _ => 0) (f w) τ_in))
    (hbm_some : ∀ ℓ w τ_in v_l H, inv (.borrowMut ℓ w) → isUnsizedTarget env τ_in = false → env.resolve? τ_in = some H →
      (∃ (a_in : ctx.carrier τ_in) (p_loc : MrPlace),
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        ((L₁ ℓ) ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_l ∗
        NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in) ⊢@{IProp GF}
      (∃ (a_in : ctx.carrier τ_in) (p_loc : MrPlace),
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals (f w) τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        ((L₂ (fLoan ℓ)) ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_l ∗
        NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ (fLoan ℓ) (fun _ => 0) (f w) τ_in))
    (hbm_none : ∀ ℓ w τ_in v_l, inv (.borrowMut ℓ w) → isUnsizedTarget env τ_in = false → env.resolve? τ_in = none →
      (∃ a_in : ctx.carrier τ_in,
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
            (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
            (vals_symB' : SymValEnv ctx) (F_w : BorShrFracMap),
            ⌜(∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L₁ ℓ₀) ∧
             (∀ s τ₀, symValContainsSymTy s τ₀ w →
               OssSymBindingCoherent env ctx bridge Γ' env_exec₁.vals s τ₀) ∧
             (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → Γ_symB'.get? σ₀ = some e₀ →
               e₀.origTy = τ_b ∧
               (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
                 OssSymBindingCoherent env ctx bridge Γ' vals_symB' s τ₀) ∧
               ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
                 env_exec₁.vals σ₀ τ_b = some a_b ∧
                 EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
             vals_symB'.StatTypeUniq⌝ -∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_w w τ_in v_l -∗
            LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U (.loan ℓ) τ_in a_in ∗ OwnValShrOnly env L' Γ_symB' S' γt F_w w τ_in) ∗
        NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in) ⊢@{IProp GF}
      (∃ a_in : ctx.carrier τ_in,
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals (f w) τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
            (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
            (vals_symB' : SymValEnv ctx) (F_w : BorShrFracMap),
            ⌜(∀ ℓ₀, (f w).containsLoan ℓ₀ = true → L' ℓ₀ = L₂ ℓ₀) ∧
             (∀ s τ₀, symValContainsSymTy s τ₀ (f w) →
               OssSymBindingCoherent env ctx bridge Γ' env_exec₂.vals s τ₀) ∧
             (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (f w) → Γ_symB'.get? σ₀ = some e₀ →
               e₀.origTy = τ_b ∧
               (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
                 OssSymBindingCoherent env ctx bridge Γ' vals_symB' s τ₀) ∧
               ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
                 env_exec₂.vals σ₀ τ_b = some a_b ∧
                 EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
             vals_symB'.StatTypeUniq⌝ -∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_w (f w) τ_in v_l -∗
            LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U (.loan (fLoan ℓ)) τ_in a_in ∗ OwnValShrOnly env L' Γ_symB' S' γt F_w (f w) τ_in) ∗
        NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ (fLoan ℓ) (fun _ => 0) (f w) τ_in))
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (hv : inv v) :
    AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (f v) τ v_llbc := by
  induction v using SymVal.ind generalizing τ v_llbc with
  | box w ih =>
    rw [hf.box_eq, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.box w) v_llbc τ, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.box (f w)) v_llbc τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | box τ_in => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ih τ_in _ (hinv.box_sub w hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | borrowMut ℓ w _ =>
    rw [hf.bm_eq, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.borrowMut ℓ w) v_llbc τ, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.borrowMut (fLoan ℓ) (f w)) v_llbc τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | ref _ τ_in kd => cases kd with
      | Shared => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | Mut =>
        rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
        cases hu : isUnsizedTarget env τ_in
        · simp only [Bool.false_eq_true, ↓reduceIte]; cases hr : env.resolve? τ_in with
          | none => exact hbm_none ℓ w τ_in _ hv hu hr | some _ => exact hbm_some ℓ w τ_in _ _ hv hu hr
        · simp only [↓reduceIte]; exact hbm_un ℓ w τ_in hv hu
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | tuple vs ih =>
    rw [hf.tup_eq, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.tuple vs) v_llbc τ, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.tuple (vs.map f)) v_llbc τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | tuple τs => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs ih τs _ (hinv.tup_sub vs hv)
    | adt id rs ts cs trs => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; cases structFieldSymTys? krate id rs ts cs trs with | none => exact .rfl | some fTys => exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs ih fTys _ (hinv.tup_sub vs hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | variant tyId vid disc vs ih =>
    rw [hf.var_eq, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.variant tyId vid disc vs) v_llbc τ, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.variant tyId vid disc (vs.map f)) v_llbc τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]; cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with | none => exact .rfl | some vTys => exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs ih vTys _ (hinv.var_sub tyId vid disc vs hv)
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | array et es ih =>
    obtain ⟨et', heq⟩ := hf.arr_eq et es
    rw [heq, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.array et es) v_llbc τ, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.array et' (es.map f)) v_llbc τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; simp only [List.map_map, Function.comp_def]; exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig es ih (es.map fun _ => elemTy) _ (hinv.arr_sub et es hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | slice et es ih =>
    obtain ⟨et', heq⟩ := hf.sl_eq et es
    rw [heq, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.slice et es) v_llbc τ, ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.slice et' (es.map f)) v_llbc τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; simp only [List.map_map, Function.comp_def]; exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig es ih (es.map fun _ => elemTy) _ (hinv.sl_sub et es hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [oss_AnonValMutPayloads_eq_emp_of_tag_zero env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ rfl τ v_llbc,
        oss_AnonValMutPayloads_eq_emp_of_tag_zero env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (hf.tag_eq _) τ v_llbc]

private theorem oss_mapSpec_id : OssSymValMapSpec id id :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun xs => congrArg SymVal.tuple (List.map_id xs).symm,
   fun a b c xs => congrArg (SymVal.variant a b c) (List.map_id xs).symm,
   fun et es => ⟨et, congrArg (SymVal.array et) (List.map_id es).symm⟩,
   fun et es => ⟨et, congrArg (SymVal.slice et) (List.map_id es).symm⟩⟩

private theorem oss_true_subClosed : OssSymValSubClosed (fun _ : SymVal => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- Any leaf value (`ossValShapeTag v = 0`, including `.sym`, `.symB`, `.bot`, scalars, etc.)
    has `AnonValMutPayloads ... = emp` without unfolding. -/
theorem AnonValMutPayloads_emp_of_leaf {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {v : SymVal}
    (hleaf : match v with
      | .box _ | .borrowMut _ _ | .tuple _ | .variant _ _ _ _ | .array _ _ | .slice _ _ => False
      | _ => True)
    (τ : SymTy) (v_llbc : LLBCVal := .unit) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc = iprop(emp) :=
  oss_AnonValMutPayloads_eq_emp_of_tag_zero env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
    (by cases v <;> first | contradiction | rfl) τ v_llbc

/-- Containment-guarded zero-unfold transport of `AnonValMutPayloads` across
    `(L₁, Ω₁, env_exec₁, slotRes₁, placePin₁) → (L₂, Ω₂, env_exec₂, slotRes₂, placePin₂)`. -/
theorem AnonValMutPayloads_congr_eval_guarded {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {v : SymVal} (τ : SymTy) (v_llbc : LLBCVal := .unit)
    (hL : ∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hsr : ∀ ℓ τ a, v.containsLoan ℓ = true → slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev₁₂ : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → v.containsSym s = true) →
      (∀ ℓ, w.containsLoan ℓ = true → v.containsLoan ℓ = true) →
      (∀ ℓ, w.containsBorrowShrRes ℓ = true → v.containsBorrowShrRes ℓ = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, v.containsSym s = true → env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b, symValContainsSymBTy σ₀ τ_b v →
      env_exec₂.vals σ₀ τ_b = some a_b → env_exec₁.vals σ₀ τ_b = some a_b)
    (hpin : ∀ ℓ w τ_in,
      v.containsBorrowMut ℓ = true →
      (∀ ℓ₀, (SymVal.borrowMut ℓ w).containsLoan ℓ₀ = true → L₁ ℓ₀ = L₂ ℓ₀) →
      NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in) :
    AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ v τ v_llbc := by
  let inv : SymVal → Prop := fun w =>
    (∀ ℓ, w.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
    (∀ s τ₀, w.containsSym s = true → env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀) ∧
    (∀ σ₀ τ_b a_b, symValContainsSymBTy σ₀ τ_b w → env_exec₂.vals σ₀ τ_b = some a_b → env_exec₁.vals σ₀ τ_b = some a_b) ∧
    (∀ s, w.containsSym s = true → v.containsSym s = true) ∧
    (∀ ℓ, w.containsLoan ℓ = true → v.containsLoan ℓ = true) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = true → v.containsBorrowShrRes ℓ = true) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = true → v.containsBorrowMut ℓ = true)
  have hclosed : OssSymValSubClosed inv :=
    ⟨fun _ h => ⟨fun ℓ hc => h.1 ℓ (by simpa [SymVal.containsLoan] using hc),
        fun s τ₀ hs => h.2.1 s τ₀ (by simpa [SymVal.containsSym] using hs),
        fun σ₀ τ_b a_b hb => h.2.2.1 σ₀ τ_b a_b (.box hb),
        fun s hs => h.2.2.2.1 s (by simpa [SymVal.containsSym] using hs),
        fun ℓ hc => h.2.2.2.2.1 ℓ (by simpa [SymVal.containsLoan] using hc),
        fun ℓ hb => h.2.2.2.2.2.1 ℓ (by simpa [SymVal.containsBorrowShrRes] using hb),
        fun ℓ hm => h.2.2.2.2.2.2 ℓ (by simpa [SymVal.containsBorrowMut] using hm)⟩,
     fun _ h f hf => ⟨fun ℓ hc => h.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun s τ₀ hs => h.2.1 s τ₀ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun σ₀ τ_b a_b hb => h.2.2.1 σ₀ τ_b a_b (.tuple hf hb),
        fun s hs => h.2.2.2.1 s (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun ℓ hc => h.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun ℓ hb => h.2.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hb⟩),
        fun ℓ hm => h.2.2.2.2.2.2 ℓ (by
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hm⟩)⟩,
     fun _ _ _ _ h f hf => ⟨fun ℓ hc => h.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun s τ₀ hs => h.2.1 s τ₀ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun σ₀ τ_b a_b hb => h.2.2.1 σ₀ τ_b a_b (.variant hf hb),
        fun s hs => h.2.2.2.1 s (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun ℓ hc => h.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun ℓ hb => h.2.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hb⟩),
        fun ℓ hm => h.2.2.2.2.2.2 ℓ (by
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hm⟩)⟩,
     fun _ _ h f hf => ⟨fun ℓ hc => h.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun s τ₀ hs => h.2.1 s τ₀ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun σ₀ τ_b a_b hb => h.2.2.1 σ₀ τ_b a_b (.array hf hb),
        fun s hs => h.2.2.2.1 s (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun ℓ hc => h.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun ℓ hb => h.2.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hb⟩),
        fun ℓ hm => h.2.2.2.2.2.2 ℓ (by
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hm⟩)⟩,
     fun _ _ h f hf => ⟨fun ℓ hc => h.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun s τ₀ hs => h.2.1 s τ₀ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun σ₀ τ_b a_b hb => h.2.2.1 σ₀ τ_b a_b (.slice hf hb),
        fun s hs => h.2.2.2.1 s (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩),
        fun ℓ hc => h.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩),
        fun ℓ hb => h.2.2.2.2.2.1 ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hb⟩),
        fun ℓ hm => h.2.2.2.2.2.2 ℓ (by
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hm⟩)⟩⟩
  have hsym_of_ty : ∀ {s : SymId} {τ₀ : SymTy} {w : SymVal},
      symValContainsSymTy s τ₀ w → w.containsSym s = true := by
    intro s τ₀ w h; induction h <;> simp_all [SymVal.containsSym]
    all_goals exact ⟨_, ‹_›, ‹_›⟩
  refine oss_AnonValMutPayloads_map env ctx bridge γt U opaqueAdts sglobSig oss_mapSpec_id hclosed ?_ ?_ ?_ v τ v_llbc
    ⟨hL, hvals_sym_bwd, hvals_symB_bwd, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  · intro ℓ w τ_in hw _; dsimp only [id]
    iintro ⟨%a_in, %⟨he, hb⟩, Hpins⟩; iexists a_in
    isplitr; · { ipureintro; exact ⟨hev₁₂ w τ_in a_in (fun s hs => hw.2.2.2.1 s (by simpa [SymVal.containsSym] using hs)) (fun ℓ₀ hc => hw.2.2.2.2.1 ℓ₀ (by simp [SymVal.containsLoan, hc])) (fun ℓ₀ hr => hw.2.2.2.2.2.1 ℓ₀ (by simpa [SymVal.containsBorrowShrRes] using hr)) he, hb⟩ }
    iapply (hpin ℓ w τ_in (hw.2.2.2.2.2.2 ℓ (by simp [SymVal.containsBorrowMut])) hw.1); iexact Hpins
  · intro ℓ w τ_in _ _ hw _ _; dsimp only [id]
    iintro ⟨%a_in, %p_loc, %⟨he, hb⟩, #Haddr, Hpl, Hpins⟩; iexists a_in, p_loc
    isplitr; · { ipureintro; exact ⟨hev₁₂ w τ_in a_in (fun s hs => hw.2.2.2.1 s (by simpa [SymVal.containsSym] using hs)) (fun ℓ₀ hc => hw.2.2.2.2.1 ℓ₀ (by simp [SymVal.containsLoan, hc])) (fun ℓ₀ hr => hw.2.2.2.2.2.1 ℓ₀ (by simpa [SymVal.containsBorrowShrRes] using hr)) he, hb⟩ }
    rw [hw.1 ℓ (by simp [SymVal.containsLoan])]
    isplitr; · iexact Haddr
    isplitl [Hpl]; · iexact Hpl
    iapply (hpin ℓ w τ_in (hw.2.2.2.2.2.2 ℓ (by simp [SymVal.containsBorrowMut])) hw.1); iexact Hpins
  · intro ℓ w τ_in _ hw _ _; dsimp only [id]
    iintro ⟨%a_in, %⟨he, hb⟩, Hw, Hpins⟩; iexists a_in
    isplitr; · { ipureintro; exact ⟨hev₁₂ w τ_in a_in (fun s hs => hw.2.2.2.1 s (by simpa [SymVal.containsSym] using hs)) (fun ℓ₀ hc => hw.2.2.2.2.1 ℓ₀ (by simp [SymVal.containsLoan, hc])) (fun ℓ₀ hr => hw.2.2.2.2.2.1 ℓ₀ (by simpa [SymVal.containsBorrowShrRes] using hr)) he, hb⟩ }
    isplitr [Hpins]
    · iintro %L' %Γ' %ΓB' %S' %valsB' %Fw %⟨hL', hsym', hsymB', huniqB'⟩ Hfr
      have hL₁ : ∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L₁ ℓ₀ := fun ℓ₀ hc =>
        (hL' ℓ₀ hc).trans (hw.1 ℓ₀ (by simp [SymVal.containsLoan, hc])).symm
      have hsym₁ : ∀ s τ₀, symValContainsSymTy s τ₀ w →
          OssSymBindingCoherent env ctx bridge Γ' env_exec₁.vals s τ₀ := fun s τ₀ hs => by
        have hce := hw.2.1 s τ₀ (by simp only [SymVal.containsSym]; exact hsym_of_ty hs)
        have hco := hsym' s τ₀ hs
        rcases hco with ⟨H, hres, a_hi, a_l1, hbi, hv, hrel⟩ |
            ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hbi, hsl, harr, hl, hcs, hrel⟩
        · exact Or.inl ⟨H, hres, a_hi, a_l1, hbi, hce.symm.trans hv, hrel⟩
        · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hbi,
            (hw.2.1 s (.slice el) (by simp only [SymVal.containsSym]; exact hsym_of_ty hs)).symm.trans hsl,
            (hw.2.1 s (.array el len) (by simp only [SymVal.containsSym]; exact hsym_of_ty hs)).symm.trans harr,
            hl, hcs, hrel⟩
      have hsymB₁ : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → ΓB'.get? σ₀ = some e₀ →
          e₀.origTy = τ_b ∧
          (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
            OssSymBindingCoherent env ctx bridge Γ' valsB' s τ₀) ∧
          ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
            env_exec₁.vals σ₀ τ_b = some a_b ∧
            EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB' e₀.valSym τ_b a_b := by
        intro σ₀ τ_b e₀ hb hg
        obtain ⟨horig, hplain, a_b, extShr, hev₂, heval⟩ := hsymB' σ₀ τ_b e₀ hb hg
        exact ⟨horig, hplain, a_b, extShr, hw.2.2.1 σ₀ τ_b a_b (.borrowMut hb) hev₂, heval⟩
      icases Hw $$ %L' %Γ' %ΓB' %S' %valsB' %Fw %⟨hL₁, hsym₁, hsymB₁, huniqB'⟩ Hfr with ⟨Hpay, Hshr⟩
      isplitl [Hpay]
      · rw [oss_LoanMutSlotPayload_rename_eq env ctx bridge γt U τ_in a_in (hw.1 ℓ (by simp [SymVal.containsLoan])).symm rfl]
        iapply (oss_LoanMutSlotPayload_congr_slotRes env ctx bridge L₁ γt slotRes₁ slotRes₂ U ℓ τ_in a_in
          (hsr ℓ τ_in a_in (hw.2.2.2.2.1 ℓ (by simp [SymVal.containsLoan])))); iexact Hpay
      · iexact Hshr
    · iapply (hpin ℓ w τ_in (hw.2.2.2.2.2.2 ℓ (by simp [SymVal.containsBorrowMut])) hw.1); iexact Hpins

/-- General zero-unfold transport of `AnonValMutPayloads` across `(L₁, Ω₁, env_exec₁, slotRes₁, placePin₁) →
    (L₂, Ω₂, env_exec₂, slotRes₂, placePin₂)`. -/
theorem AnonValMutPayloads_congr_eval {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {v : SymVal} (τ : SymTy) (v_llbc : LLBCVal := .unit)
    (hL : ∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev₁₂ : ∀ w τ_in (a_in : ctx.carrier τ_in),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, v.containsSym s = true → env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b, symValContainsSymBTy σ₀ τ_b v →
      env_exec₂.vals σ₀ τ_b = some a_b → env_exec₁.vals σ₀ τ_b = some a_b)
    (hpin : ∀ ℓ w τ_in,
      (∀ ℓ₀, (SymVal.borrowMut ℓ w).containsLoan ℓ₀ = true → L₁ ℓ₀ = L₂ ℓ₀) →
      NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in) :
    AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ v τ v_llbc :=
  AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig τ v_llbc hL
    (fun ℓ τ a _ => hsr ℓ τ a)
    (fun w τ_in a_in _ _ _ => hev₁₂ w τ_in a_in) hvals_sym_bwd hvals_symB_bwd
    (fun ℓ w τ_in _ => hpin ℓ w τ_in)

/-- Containment-guarded whole-bag transport of `AnonMutPayloads` across
    `(L₁, Ω₁, env_exec₁, slotRes₁, placePin₁) → (L₂, Ω₂, env_exec₂, slotRes₂, placePin₂)`. -/
theorem AnonMutPayloads_congr_eval_guarded {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy)
    {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    (hL : ∀ ℓ ∈ Ω₁.allLoans, L₁ ℓ = L₂ ℓ)
    (hsr_loan : ∀ ℓ ∈ Ω₁.allLoans, ∀ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev₁₂ : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → s ∈ Ω₁.allSyms) →
      (∀ ℓ, w.containsLoan ℓ = true → ℓ ∈ Ω₁.allLoans) →
      (∀ ℓ, w.containsBorrowShrRes ℓ = true → Ω₁.containsBorrowShrRes ℓ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s ∈ Ω₁.allSyms, ∀ τ₀, env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ ∈ Ω₁.allSymBs, ∀ τ_b a_b,
      env_exec₂.vals σ₀ τ_b = some a_b → env_exec₁.vals σ₀ τ_b = some a_b)
    (hpin : ∀ ℓ w τ_in,
      ℓ ∈ Ω₁.allLoans →
      (∃ u v, Ω₁.getAnon? u = some v ∧ v.containsBorrowMut ℓ = true) →
      (∀ ℓ₀, (SymVal.borrowMut ℓ w).containsLoan ℓ₀ = true → L₁ ℓ₀ = L₂ ℓ₀) →
      NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in)
    (han_eq : Ω₂.anons = Ω₁.anons := by rfl)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin₁ Ω₁ env_exec₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin₂ Ω₂ env_exec₂ anonApp? llbcAnon := by
  have hsymB_mem : ∀ {σ₀ τ_b v}, symValContainsSymBTy σ₀ τ_b v → σ₀ ∈ symBsInVal v := by
    intro σ₀ τ_b v h; induction h with
    | symB => rw [symBsInVal, collectInVal.eq_def]; exact List.mem_singleton_self _
    | box _ ih | borrowMut _ ih | loanShr _ ih =>
      simpa only [symBsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, List.nil_append] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [symBsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice, List.mem_flatMap]
      exact ⟨_, hf, ih⟩
  unfold AnonMutPayloads; rw [han_eq]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
  have hu := (Ω₁.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon u)
    (fun ℓ hl => hL ℓ ((mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩))))
    (fun ℓ τ a hℓ => hsr_loan ℓ ((mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hℓ⟩))) τ a)
    (fun w τ_in a_in hs hl hbr => hev₁₂ w τ_in a_in
      (fun s h => (mem_allSyms_iff_containsSym Ω₁ s).mpr (Or.inr (Or.inl ⟨u, v, hu, hs s h⟩)))
      (fun ℓ h => (mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl ℓ h⟩)))
      (fun ℓ h => Or.inr (Or.inl ⟨u, v, hu, hbr ℓ h⟩)))
    (fun s τ₀ hs => hvals_sym_bwd s ((mem_allSyms_iff_containsSym Ω₁ s).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) τ₀)
    (fun σ₀ τ_b a_b hb => hvals_symB_bwd σ₀ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(u, v), List.mem_of_getElem? hmem, hsymB_mem hb⟩))) τ_b a_b)
    (fun ℓ w τ_in hbm hL_sub => hpin ℓ w τ_in
      ((mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowMut hbm⟩)))
      ⟨u, v, hu, hbm⟩ hL_sub)

/-- Whole-bag transport of `AnonMutPayloads` across `(L₁, Ω₁, env_exec₁, slotRes₁, placePin₁) →
    (L₂, Ω₂, env_exec₂, slotRes₂, placePin₂)`. -/
theorem AnonMutPayloads_congr_eval {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy)
    {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    (hL : ∀ ℓ ∈ Ω₁.allLoans, L₁ ℓ = L₂ ℓ)
    (hsr_loan : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev₁₂ : ∀ w τ_in (a_in : ctx.carrier τ_in),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s ∈ Ω₁.allSyms, ∀ τ₀, env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ ∈ Ω₁.allSymBs, ∀ τ_b a_b,
      env_exec₂.vals σ₀ τ_b = some a_b → env_exec₁.vals σ₀ τ_b = some a_b)
    (hpin : ∀ ℓ w τ_in,
      (∀ ℓ₀, (SymVal.borrowMut ℓ w).containsLoan ℓ₀ = true → L₁ ℓ₀ = L₂ ℓ₀) →
      NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in)
    (han_eq : Ω₂.anons = Ω₁.anons := by rfl)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin₁ Ω₁ env_exec₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin₂ Ω₂ env_exec₂ anonApp? llbcAnon :=
  AnonMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig anonTy? hL
    (fun ℓ _ τ a => hsr_loan ℓ τ a)
    (fun w τ_in a_in _ _ _ => hev₁₂ w τ_in a_in) hvals_sym_bwd hvals_symB_bwd
    (fun ℓ w τ_in _ _ => hpin ℓ w τ_in) han_eq anonApp? llbcAnon

theorem AnonValMutPayloads_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (hsr_loan : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal := .unit) :
    AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc :=
  AnonValMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig τ v_llbc
    (fun _ _ => rfl) hsr_loan (fun _ _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)

theorem AnonMutPayloads_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (hsr_loan : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon := by
  unfold AnonMutPayloads; apply BigSepL.bigSepL_mono; intro _ p _; unfold AnonMutSlot
  cases anonTy? p.1 <;> cases anonApp? p.1 <;> try exact .rfl
  exact AnonValMutPayloads_congr_slotRes env ctx bridge L γt slotRes₁ slotRes₂ U opaqueAdts sglobSig Ω env_exec placePin hsr_loan p.2 _ (llbcAnon p.1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPins_stripTopPat (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (nextIdx : RegionVar → Nat) (v : SymVal) :
    ∀ τ : SymTy, NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v (ossStripTopPat τ) =
      NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v τ
  | .pattern base _ => by rw [ossStripTopPat, oss_NestedInnerAddrPins_stripTopPat krate L io placePin ℓ nextIdx v base]; conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPins_eq_emp_of_tag_zero (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (nextIdx : RegionVar → Nat) {v : SymVal} (ht : ossValShapeTag v = 0) (τ : SymTy) :
    NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v τ = (iprop(emp), nextIdx) := by
  rw [← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L io placePin ℓ nextIdx v τ]
  generalize hτ : ossStripTopPat τ = τ'; cases τ' with
  | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
  | box _ | tuple _ | adt _ _ _ _ _ | array _ _ | slice _ => rw [NestedInnerAddrPinsStep.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | ref _ _ kd => cases kd with | Shared => rw [NestedInnerAddrPinsStep.eq_def] | Mut => rw [NestedInnerAddrPinsStep.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | _ => rw [NestedInnerAddrPinsStep.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPinsList_step (krate : Crate)
    {L₁ L₂ io₁ io₂ : LLBC.Loan → LLBC.Loan} {placePin₁ placePin₂ : BackSlotKey → List MrPlace} {ℓ₁ ℓ₂ : LLBC.Loan} {f : SymVal → SymVal} {inv : SymVal → Prop} :
    ∀ (vs : List SymVal),
      (∀ w ∈ vs, ∀ nextIdx τ', inv w → NestedInnerAddrPinsStep (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (f w) τ' = NestedInnerAddrPinsStep (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx w τ') →
      ∀ (nextIdx : RegionVar → Nat) (τs : List SymTy), (∀ w ∈ vs, inv w) →
        NestedInnerAddrPinsList (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (vs.map f) τs = NestedInnerAddrPinsList (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx vs τs
  | [], _, _, _, _ => by (conv => lhs; rw [List.map_nil, NestedInnerAddrPinsList.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsList.eq_def])
  | _ :: _, _, _, [], _ => by (conv => lhs; rw [List.map_cons, NestedInnerAddrPinsList.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsList.eq_def])
  | v :: vs', ih, nextIdx, τ :: τs', hvs => by
    (conv => lhs; rw [List.map_cons, NestedInnerAddrPinsList.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsList.eq_def]); dsimp only
    rw [ih v (.head _) nextIdx τ (hvs v (.head _)), oss_NestedInnerAddrPinsList_step krate vs' (fun w hw => ih w (.tail _ hw)) _ τs' (fun w hw => hvs w (.tail _ hw))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPins_map (krate : Crate)
    {L₁ L₂ io₁ io₂ : LLBC.Loan → LLBC.Loan} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {ℓ₁ ℓ₂ : LLBC.Loan} {f : SymVal → SymVal} {fLoan : LLBC.Loan → LLBC.Loan} (hf : OssSymValMapSpec f fLoan)
    {inv : SymVal → Prop} (hinv : OssSymValSubClosed inv) (hbm_sub : ∀ ℓ w, inv (.borrowMut ℓ w) → inv w)
    (hpin : ∀ r, placePin₂ (.loanInner (io₂ ℓ₂) r) = placePin₁ (.loanInner (io₁ ℓ₁) r))
    (hL_bm : ∀ ℓ w, inv (.borrowMut ℓ w) → L₂ (fLoan ℓ) = L₁ ℓ) (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) (hv : inv v) :
    NestedInnerAddrPinsStep (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (f v) τ = NestedInnerAddrPinsStep (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx v τ := by
  induction v using SymVal.ind generalizing nextIdx τ with
  | box w ih =>
    rw [hf.box_eq, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.box (f w)) τ, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.box w) τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | box τ_in => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); exact ih nextIdx τ_in (hinv.box_sub w hv)
    | ref _ _ kd => cases kd <;> ((conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]))
    | _ => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
  | borrowMut ℓ_in w_in ih =>
    rw [hf.bm_eq, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.borrowMut (fLoan ℓ_in) (f w_in)) τ, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.borrowMut ℓ_in w_in) τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | ref r τ_in kd => cases kd with
      | Shared => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
      | Mut =>
        (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); dsimp only
        rw [hpin r, hL_bm ℓ_in w_in hv]; cases τ_in.hasBorrows with | false => rfl | true => rw [ih _ τ_in (hbm_sub ℓ_in w_in hv)]
    | _ => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
  | tuple vs ih =>
    rw [hf.tup_eq, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.tuple (vs.map f)) τ, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.tuple vs) τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | tuple τs => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); exact oss_NestedInnerAddrPinsList_step (GF := GF) krate vs ih nextIdx τs (hinv.tup_sub vs hv)
    | adt id rs ts cs trs => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); dsimp only; cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys => exact oss_NestedInnerAddrPinsList_step (GF := GF) krate vs ih nextIdx fTys (hinv.tup_sub vs hv)
    | ref _ _ kd => cases kd <;> ((conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]))
    | _ => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
  | variant tyId vid disc vs ih =>
    rw [hf.var_eq, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.variant tyId vid disc (vs.map f)) τ, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.variant tyId vid disc vs) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | adt id rs ts cs trs =>
      (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]
        cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => rfl
        | some vTys => exact oss_NestedInnerAddrPinsList_step (GF := GF) krate vs ih nextIdx vTys (hinv.var_sub tyId vid disc vs hv)
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    | ref _ _ kd => cases kd <;> ((conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]))
    | _ => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
  | array et es ih =>
    obtain ⟨et', heq⟩ := hf.arr_eq et es
    rw [heq, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.array et' (es.map f)) τ, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.array et es) τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); dsimp only; simp only [List.map_map, Function.comp_def]; exact oss_NestedInnerAddrPinsList_step (GF := GF) krate es ih nextIdx (es.map fun _ => elemTy) (hinv.arr_sub et es hv)
    | ref _ _ kd => cases kd <;> ((conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]))
    | _ => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
  | slice et es ih =>
    obtain ⟨et', heq⟩ := hf.sl_eq et es
    rw [heq, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.slice et' (es.map f)) τ, ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.slice et es) τ]
    generalize hτ : ossStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]); dsimp only; simp only [List.map_map, Function.comp_def]; exact oss_NestedInnerAddrPinsList_step (GF := GF) krate es ih nextIdx (es.map fun _ => elemTy) (hinv.sl_sub et es hv)
    | ref _ _ kd => cases kd <;> ((conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]))
    | _ => (conv => lhs; rw [NestedInnerAddrPinsStep.eq_def]); (conv => rhs; rw [NestedInnerAddrPinsStep.eq_def])
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [oss_NestedInnerAddrPins_eq_emp_of_tag_zero (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (hf.tag_eq _) τ, oss_NestedInnerAddrPins_eq_emp_of_tag_zero (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx rfl τ]

theorem AnonValMutPayloads_congr_placePin {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal := .unit)
    (hpin : ∀ o r, placePin₂ (.loanInner o r) = placePin₁ (.loanInner o r)) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin₁ v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin₂ v τ v_llbc :=
  AnonValMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig τ v_llbc
    (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ h => h) fun ℓ w τ_in _ => by
      have heq := congrArg Prod.fst (oss_NestedInnerAddrPins_map (GF := GF) (L₁ := L) (L₂ := L)
        (io₁ := env_exec.innerOrigin) (io₂ := env_exec.innerOrigin) (placePin₁ := placePin₁) (placePin₂ := placePin₂)
        (ℓ₁ := ℓ) (ℓ₂ := ℓ) krate oss_mapSpec_id oss_true_subClosed
        (fun _ _ _ => trivial) (fun r => hpin (env_exec.innerOrigin ℓ) r) (fun _ _ _ => rfl) (fun _ => 0) w τ_in trivial)
      dsimp only [id] at heq
      unfold NestedInnerAddrPins; rw [heq]

theorem AnonValMutPayloads_congr_L {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal := .unit) (hL : ∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) :
    AnonValMutPayloads env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc :=
  AnonValMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig τ v_llbc
    hL (fun _ _ _ => .rfl) (fun _ _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ h => h) fun ℓ w τ_in hw => by
      let inv : SymVal → Prop := fun w' => ∀ ℓ₀, w'.containsLoan ℓ₀ = true → L₁ ℓ₀ = L₂ ℓ₀
      have hclosed : OssSymValSubClosed inv :=
        ⟨fun _ h ℓ₀ hc => h ℓ₀ (by simpa [SymVal.containsLoan] using hc),
         fun _ h f hf ℓ₀ hc => h ℓ₀ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
         fun _ _ _ _ h f hf ℓ₀ hc => h ℓ₀ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
         fun _ _ h f hf ℓ₀ hc => h ℓ₀ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
         fun _ _ h f hf ℓ₀ hc => h ℓ₀ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)⟩
      have heq := congrArg Prod.fst (oss_NestedInnerAddrPins_map (GF := GF) (L₁ := L₁) (L₂ := L₂)
        (io₁ := env_exec.innerOrigin) (io₂ := env_exec.innerOrigin) (placePin₁ := placePin) (placePin₂ := placePin)
        (ℓ₁ := ℓ) (ℓ₂ := ℓ) krate oss_mapSpec_id hclosed
        (fun _ _ h ℓ' hl => h ℓ' (by simp [SymVal.containsLoan, hl])) (fun _ => rfl)
        (fun ℓ_in _ h => (h ℓ_in (by simp [SymVal.containsLoan])).symm) (fun _ => 0) w τ_in
        fun ℓ' hl => hw ℓ' (by simp [SymVal.containsLoan, hl]))
      dsimp only [id] at heq
      unfold NestedInnerAddrPins; rw [heq]

theorem AnonMutPayloads_congr_L {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊣⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon := by
  have dir : ∀ (La Lb : LLBC.Loan → LLBC.Loan), (∀ ℓ ∈ Ω.allLoans, La ℓ = Lb ℓ) →
      AnonMutPayloads env ctx bridge La γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge Lb γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon := fun La Lb h => by
    unfold AnonMutPayloads; apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
    unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
    exact AnonValMutPayloads_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v _ (llbcAnon u)
      fun ℓ hl => h ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩)))
  exact ⟨dir L₁ L₂ hL, dir L₂ L₁ fun ℓ h => (hL ℓ h).symm⟩

/-- Forward insertion of a fresh anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = none`) into `AnonMutPayloads`. -/
theorem AnonMutPayloads_insert_fresh_entails {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} (v_sym : SymVal)
    (hnone : Ω.getAnon? u = none) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym (llbcAnon u) ∗
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.setAnon u v_sym) env_exec anonApp? llbcAnon := by
  have hslot : ∀ u' v',
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u' v' (llbcAnon u') ⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.setAnon u v_sym) env_exec anonApp? u' v' (llbcAnon u') := fun u' v' => by
    unfold AnonMutSlot; cases anonTy? u' <;> cases anonApp? u' <;> try exact .rfl
    exact AnonValMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon u')
      (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => (oss_evalSymVal_setAnon_iff hnone hno_shr).mpr h)
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
  unfold AnonMutPayloads
  refine .trans ?_ (BigSepL.bigSepL_perm (oss_extTreeMap_insert_none_perm Ω.anons v_sym hnone)).mpr
  refine .trans ?_ BigSepL.bigSepL_cons.mpr
  refine BI.sep_mono (hslot u v_sym) ?_
  apply BigSepL.bigSepL_mono; intro _ p _; exact hslot p.1 p.2

/-- Insert a fresh anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = none`, without `.loanShr` defs) into `AnonMutPayloads`. -/
theorem AnonMutPayloads_insert_fresh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} (v_sym : SymVal)
    (hnone : Ω.getAnon? u = none) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.setAnon u v_sym) env_exec anonApp? llbcAnon ⊣⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym (llbcAnon u) ∗
        AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon := by
  have hslot_eq : ∀ u' v',
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.setAnon u v_sym) env_exec anonApp? u' v' (llbcAnon u') ⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u' v' (llbcAnon u') := fun u' v' => by
    unfold AnonMutSlot; cases anonTy? u' <;> cases anonApp? u' <;> try exact .rfl
    exact AnonValMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon u')
      (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => (oss_evalSymVal_setAnon_iff hnone hno_shr).mp h)
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
  refine ⟨?_, AnonMutPayloads_insert_fresh_entails env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec v_sym hnone hno_shr anonApp? llbcAnon⟩
  unfold AnonMutPayloads
  refine (BigSepL.bigSepL_perm (oss_extTreeMap_insert_none_perm Ω.anons v_sym hnone)).mp.trans (BigSepL.bigSepL_cons.mp.trans ?_)
  refine BI.sep_mono (hslot_eq u v_sym) ?_; apply BigSepL.bigSepL_mono; intro _ p _; exact hslot_eq p.1 p.2

/-- Extract an existing anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = some v_sym`, without `.loanShr` defs) out of `AnonMutPayloads`. -/
theorem AnonMutPayloads_extract {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} {v_sym : SymVal}
    (hsome : Ω.getAnon? u = some v_sym) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊣⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec anonApp? u v_sym (llbcAnon u) ∗
        AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec anonApp? llbcAnon := by
  have hset : (Ω.eraseAnon u).setAnon u v_sym = Ω := by
    refine SymState.ext rfl ?_ rfl rfl; dsimp only [SymState.setAnon, SymState.eraseAnon]
    apply Std.ExtTreeMap.ext_getElem?; intro u'; rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
    by_cases heq : u = u'; · subst heq; simpa [Std.ReflCmp.compare_self, SymState.getAnon?] using hsome.symm
    · have hc : ¬ (compare u u' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h); simp [hc]
  have hnone_er : (Ω.eraseAnon u).getAnon? u = none := by simp [SymState.getAnon?, SymState.eraseAnon]
  conv => lhs; rw [← hset]
  exact AnonMutPayloads_insert_fresh env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec v_sym hnone_er hno_shr anonApp? llbcAnon

/-- Erase an anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = some v_sym`, without `.loanShr` defs) from `AnonMutPayloads`. -/
theorem AnonMutPayloads_erase {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} {v_sym : SymVal}
    (hsome : Ω.getAnon? u = some v_sym) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec anonApp? llbcAnon := by
  iintro H; icases (AnonMutPayloads_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec hsome hno_shr anonApp? llbcAnon).1 $$ H with ⟨_, H'⟩; iexact H'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_mapSpec_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    OssSymValMapSpec (SymVal.substLoan ℓ_new ℓ_old) (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) where
  tag_eq v := by rw [SymVal.substLoan.eq_def]; cases v <;> rfl
  box_eq _ := by rw [SymVal.substLoan.eq_def]
  bm_eq _ _ := by rw [SymVal.substLoan.eq_def]
  tup_eq _ := by rw [SymVal.substLoan.eq_def]; simp
  var_eq _ _ _ _ := by rw [SymVal.substLoan.eq_def]; simp
  arr_eq et _ := ⟨et, by rw [SymVal.substLoan.eq_def]; simp⟩
  sl_eq et _ := ⟨et, by rw [SymVal.substLoan.eq_def]; simp⟩

private def ossExtShrSwap (ℓ₁ ℓ₂ : LLBC.Loan)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) : Std.ExtTreeMap LLBC.Loan SymTy compare :=
  if ℓ₁ == ℓ₂ then ext else
  let ext₁ := match ext[ℓ₂]? with | some t => ext.insert ℓ₁ t | none => ext.erase ℓ₁
  match ext[ℓ₁]? with | some t => ext₁.insert ℓ₂ t | none => ext₁.erase ℓ₂

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossExtShrSwap_get? (ℓ₁ ℓ₂ ℓ : LLBC.Loan)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    (ossExtShrSwap ℓ₁ ℓ₂ ext)[ℓ]? = ext[ossSwapLoan ℓ₁ ℓ₂ ℓ]? := by
  dsimp only [ossExtShrSwap, ossSwapLoan]
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12; simp only [beq_self_eq_true, ↓reduceIte]; by_cases h : ℓ = ℓ₁ <;> simp [h]
  · simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : ℓ = ℓ₁
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      have hc : (match ext[ℓ]? with | some t => (match ext[ℓ₂]? with | some t => ext.insert ℓ t | none => ext.erase ℓ).insert ℓ₂ t | none => (match ext[ℓ₂]? with | some t => ext.insert ℓ t | none => ext.erase ℓ).erase ℓ₂)[ℓ]? =
          (match ext[ℓ₂]? with | some t => ext.insert ℓ t | none => ext.erase ℓ)[ℓ]? := by
        cases ext[ℓ]? with
        | some _ => rw [Std.ExtTreeMap.getElem?_insert]; simp [mt Std.LawfulEqCmp.eq_of_compare (Ne.symm h12)]
        | none => rw [Std.ExtTreeMap.getElem?_erase]; simp [mt Std.LawfulEqCmp.eq_of_compare (Ne.symm h12)]
      rw [hc]; cases ext[ℓ₂]? with
      | some _ => simp [Std.ReflCmp.compare_self]
      | none => simp [Std.ReflCmp.compare_self]
    · by_cases h2 : ℓ = ℓ₂
      · subst h2; simp only [beq_false_of_ne h1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        cases ext[ℓ₁]? with
        | some _ => simp [Std.ReflCmp.compare_self]
        | none => simp [Std.ReflCmp.compare_self]
      · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        have hn1 : ¬ (compare ℓ₁ ℓ = .eq) := fun h => h1 (Std.LawfulEqCmp.eq_of_compare h).symm
        have hn2 : ¬ (compare ℓ₂ ℓ = .eq) := fun h => h2 (Std.LawfulEqCmp.eq_of_compare h).symm
        cases ext[ℓ₁]? <;> cases ext[ℓ₂]? <;>
          simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, hn1, hn2]

private def ossValEnvSwapStat {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (Γ : SymValEnv ctx) : SymValEnv ctx :=
  { Γ with stat := fun ℓ τ => Γ.stat (ossSwapLoan ℓ₁ ℓ₂ ℓ) τ }

private theorem oss_EvalSymVal_empty_substLoan_rev {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx} (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hstat : StaticGlobalSigValid Ω sglob)
    (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans extShr) Γ v τ a →
      EvalSymVal krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans (ossExtShrSwap ℓ_new ℓ_old extShr))
        (ossValEnvSwapStat ℓ_new ℓ_old Γ) (ossSymValSwapLoan ℓ_new ℓ_old v) τ a := by
  have hstat_ne : ∀ gid entry, sglob gid = some entry →
      entry.loanId ≠ ℓ_new ∧ entry.loanId ≠ ℓ_old := fun gid entry hsg => by
    have hΩ := (hstat gid entry hsg).1
    exact ⟨fun h => hfresh (h ▸ Or.inr (Or.inr (Or.inl (by simp [hΩ])))),
      fun h => by rw [h, hno_old_stat] at hΩ; cases hΩ⟩
  have hhole_empty : ∀ (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ t},
      findLoanShr? (SymState.empty.withGhostStaticLoans ext) ℓ = some t → t.isHoleTarget = true → False := by
    intro ext ℓ t hf ht
    have hf0 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff SymState.empty ext ℓ ht).mp hf
    simp [findLoanShr?, SymState.empty, SymState.getStaticLoan?, cntExtTreeMap_empty_toList] at hf0
  have hgetStat_empty : ∀ (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (ℓ : LLBC.Loan),
      (SymState.empty.withGhostStaticLoans ext).getStaticLoan? ℓ = ext[ℓ]? := fun ext ℓ => by
    by_cases hx : ext[ℓ]? = none
    · simp only [hx]
      exact SymState.withGhostStaticLoans_getStaticLoan?_none SymState.empty ext rfl hx
    · obtain ⟨ty, hty⟩ := Option.ne_none_iff_exists'.mp hx
      rw [hty]
      exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem SymState.empty ext rfl hty
  intro v τ a h
  refine EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans (ossExtShrSwap ℓ_new ℓ_old extShr)) (ossValEnvSwapStat ℓ_new ℓ_old Γ) (ossSymValSwapLoan ℓ_new ℓ_old v) τ a)
    (motive_2 := fun es elemTy as' _ => EvalSymValList krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans (ossExtShrSwap ℓ_new ℓ_old extShr)) (ossValEnvSwapStat ℓ_new ℓ_old Γ) (es.map (ossSymValSwapLoan ℓ_new ℓ_old)) elemTy as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans (ossExtShrSwap ℓ_new ℓ_old extShr)) (ossValEnvSwapStat ℓ_new ℓ_old Γ) (vs.map (ossSymValSwapLoan ℓ_new ℓ_old)) τs tup)
    (fun b => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .bool b)
    (fun uty n u hu => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .uint uty n u hu)
    (fun ity n i hi => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .sint ity n i hi)
    (fun c => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .char c)
    (fun hfp heq => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .fnDef hfp heq)
    (fun heqTy heq => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .boxDerefPtr heqTy heq)
    (fun hget heqTy heq => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .sym (Γ := ossValEnvSwapStat ℓ_new ℓ_old Γ) hget heqTy heq)
    (fun hget heqTy heq => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .symB (Γ := ossValEnvSwapStat ℓ_new ℓ_old Γ) hget heqTy heq)
    (fun hget heqTy heq => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .symSliceAsArray (Γ := ossValEnvSwapStat ℓ_new ℓ_old Γ) hget heqTy heq)
    (fun hget heqTy heq => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .symBSliceAsArray (Γ := ossValEnvSwapStat ℓ_new ℓ_old Γ) hget heqTy heq)
    (fun _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .box ih)
    (fun _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .borrowMut ih)
    (fun hf ht _ _ _ => False.elim (hhole_empty extShr hf ht))
    (fun hf ht _ _ _ => False.elim (hhole_empty extShr hf ht))
    (fun hs hl heqTy heq => by
      have ⟨hn, ho⟩ := hstat_ne _ _ hs; subst hl
      rw [ossSymValSwapLoan.eq_def]; dsimp only; simp only [ossSwapLoan, beq_false_of_ne hn, beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
      exact .borrowShrStatic hs rfl heqTy heq)
    (fun {ℓ} {_ρ} {_ty_b _τ _ty_s} {_a'} hst hnot hget heqTy heq => by
      rw [ossSymValSwapLoan.eq_def]; dsimp only
      rw [hgetStat_empty] at hst
      have hst' : (SymState.empty.withGhostStaticLoans (ossExtShrSwap ℓ_new ℓ_old extShr)).getStaticLoan? (ossSwapLoan ℓ_new ℓ_old ℓ) = some _ty_s := by
        rw [hgetStat_empty, ossExtShrSwap_get?, ossSwapLoan_invol]; exact hst
      have hget' : (ossValEnvSwapStat ℓ_new ℓ_old Γ).stat (ossSwapLoan ℓ_new ℓ_old ℓ) _ty_s = some _a' := by
        dsimp only [ossValEnvSwapStat]; rw [ossSwapLoan_invol]; exact hget
      refine .borrowShrDynStatic hst' (fun gid entry hsg heq' => ?_) hget' heqTy heq
      have ⟨hn, ho⟩ := hstat_ne gid entry hsg
      have heq_in : entry.loanId = ℓ := by
        dsimp only [ossSwapLoan] at heq'
        split at heq'
        · exact absurd heq' ho
        · split at heq'
          · exact absurd heq' hn
          · exact heq'
      exact hnot gid entry hsg heq_in)
    (fun _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .loanShr ih)
    (fun heqTy hlen _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .array heqTy (by simp [hlen]) ih)
    (fun heqTy _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .slice heqTy ih)
    (fun heqTy _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .arrayAsSlice heqTy ih)
    (fun heqTy hlen _ ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .sliceAsArray heqTy (by simp [hlen]) ih)
    (fun _ heq ha ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .tuple ih heq ha)
    (fun _ heq ih => .pattern ih heq)
    (fun hfields _ hpack ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .structAdt hfields ih hpack)
    (fun hfields _ hpack ih => by rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .enumAdt hfields ih hpack)
    (fun elemTy => by simp only [List.map_nil]; exact .nil elemTy)
    (fun _ _ ih1 ih2 => by simp only [List.map_cons]; exact .cons ih1 ih2)
    (by simp only [List.map_nil]; exact .nil)
    (fun _ ih => by simp only [List.map_cons, List.map_nil]; exact .single ih)
    (fun _ _ ih1 ih2 => by simp only [List.map_cons]; exact .cons ih1 ih2) h

/-- Transport `AnonMutPayloads` across `Ω.substLoan ℓ_new ℓ_old` and `InterpAbsDag_renameLoanKey_wit`. -/
theorem AnonMutPayloads_substLoan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes slotRes' : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) {placePin placePin' : BackSlotKey → List MrPlace}
    {Ω : SymState} {env_exec env_exec' : SymExecEnv ctx} (ℓ_new ℓ_old : LLBC.Loan) (sw_tot : LLBC.Loan → LLBC.Loan)
    (_huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new) (hstat : StaticGlobalSigValid Ω sglobSig) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_loan : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (if ℓ == ℓ_old then ℓ_new else ℓ)) = slotRes (.loan ℓ))
    (hvals : env_exec'.vals = env_exec.vals) (hio_tot : ∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env_exec'.innerOrigin (if x == ℓ_old then ℓ_new else x))
    (hpin : ∀ o r, placePin' (.loanInner (sw_tot o) r) = placePin (.loanInner o r))
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L' γt slotRes' U opaqueAdts sglobSig anonTy? placePin' (Ω.substLoan ℓ_new ℓ_old) env_exec' anonApp? llbcAnon := by
  have hsub_closed : OssSymValSubClosed (fun w : SymVal => ∀ ℓ, w.containsLoan ℓ = true → Ω.containsLoan ℓ) :=
    ⟨fun _ h ℓ hc => h ℓ (by simpa [SymVal.containsLoan] using hc),
     fun _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
     fun _ _ _ _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
     fun _ _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
     fun _ _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)⟩
  have hno_closed : OssSymValSubClosed (fun w : SymVal => w.containsLoan ℓ_new = false) :=
    ⟨fun _ h => by simpa [SymVal.containsLoan] using h, fun _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h),
     fun _ _ _ _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h),
     fun _ _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h),
     fun _ _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h)⟩
  have hsym_swap : ∀ (s : SymId) (τ₀ : SymTy) (w : SymVal),
      symValContainsSymTy s τ₀ w ↔ symValContainsSymTy s τ₀ (ossSymValSwapLoan ℓ_new ℓ_old w) := fun s τ₀ w => by
    constructor <;> intro hs
    · induction hs with
      | sym => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .sym
      | box _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .box ih
      | borrowMut _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .borrowMut ih
      | loanShr _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .loanShr ih
      | tuple hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .tuple (List.mem_map_of_mem hm) ih
      | variant hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .variant (List.mem_map_of_mem hm) ih
      | array hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .array (List.mem_map_of_mem hm) ih
      | slice hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .slice (List.mem_map_of_mem hm) ih
    · induction w using SymVal.ind with
      | sym _ _ => rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; cases hs; exact .sym
      | box _ ih => rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; cases hs with | box h' => exact .box (ih h')
      | borrowMut _ _ ih => rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; cases hs with | borrowMut h' => exact .borrowMut (ih h')
      | loanShr _ _ ih => rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; cases hs with | loanShr h' => exact .loanShr (ih h')
      | tuple _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; rw [oss_map_attach_swapLoan] at hs; cases hs with | tuple hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .tuple hg (ih g hg h')
      | variant _ _ _ _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; rw [oss_map_attach_swapLoan] at hs; cases hs with | variant hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .variant hg (ih g hg h')
      | array _ _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; rw [oss_map_attach_swapLoan] at hs; cases hs with | array hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .array hg (ih g hg h')
      | slice _ _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; rw [oss_map_attach_swapLoan] at hs; cases hs with | slice hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .slice hg (ih g hg h')
      | _ => rw [ossSymValSwapLoan.eq_def] at hs; dsimp only at hs; cases hs
  have hsymB_swap : ∀ (σ₀ : SymId) (τ_b : SymTy) (w : SymVal),
      symValContainsSymBTy σ₀ τ_b w ↔ symValContainsSymBTy σ₀ τ_b (ossSymValSwapLoan ℓ_new ℓ_old w) := fun σ₀ τ_b w => by
    constructor <;> intro hb
    · induction hb with
      | symB => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .symB
      | box _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .box ih
      | borrowMut _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .borrowMut ih
      | loanShr _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; exact .loanShr ih
      | tuple hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .tuple (List.mem_map_of_mem hm) ih
      | variant hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .variant (List.mem_map_of_mem hm) ih
      | array hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .array (List.mem_map_of_mem hm) ih
      | slice hm _ ih => rw [ossSymValSwapLoan.eq_def]; dsimp only; rw [oss_map_attach_swapLoan]; exact .slice (List.mem_map_of_mem hm) ih
    · induction w using SymVal.ind with
      | symB _ _ => rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; cases hb; exact .symB
      | box _ ih => rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; cases hb with | box h' => exact .box (ih h')
      | borrowMut _ _ ih => rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; cases hb with | borrowMut h' => exact .borrowMut (ih h')
      | loanShr _ _ ih => rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; cases hb with | loanShr h' => exact .loanShr (ih h')
      | tuple _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; rw [oss_map_attach_swapLoan] at hb; cases hb with | tuple hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .tuple hg (ih g hg h')
      | variant _ _ _ _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; rw [oss_map_attach_swapLoan] at hb; cases hb with | variant hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .variant hg (ih g hg h')
      | array _ _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; rw [oss_map_attach_swapLoan] at hb; cases hb with | array hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .array hg (ih g hg h')
      | slice _ _ ih =>
        rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; rw [oss_map_attach_swapLoan] at hb; cases hb with | slice hm h' =>
          rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .slice hg (ih g hg h')
      | _ => rw [ossSymValSwapLoan.eq_def] at hb; dsimp only at hb; cases hb
  have hinner_swap : ∀ (s : SymId) (τ₀ : SymTy) (sn : SymBInnerSnap),
      SymBInnerContainsSymTy s τ₀ (ossSymBInnerSnapSwapLoan ℓ_new ℓ_old sn) → SymBInnerContainsSymTy s τ₀ sn := by
    intro s τ₀ sn h; induction sn using SymBInnerSnap.ind with
    | none => rw [ossSymBInnerSnapSwapLoan.eq_def] at h; dsimp only at h; rw [SymBInnerContainsSymTy.eq_def] at h; exact False.elim h
    | shr v_in _ _ _ _ _ ih =>
      rw [ossSymBInnerSnapSwapLoan.eq_def] at h; dsimp only at h
      rw [SymBInnerContainsSymTy.eq_def] at h ⊢; dsimp only at h ⊢
      rcases h with hv | hs
      · exact Or.inl ((hsym_swap s τ₀ v_in).mpr hv)
      · exact Or.inr (ih hs)
    | fields ss ih =>
      rw [ossSymBInnerSnapSwapLoan.eq_def] at h; dsimp only at h; rw [oss_map_attach_innerSwapLoan, SymBInnerContainsSymTy.eq_def] at h
      rcases h with ⟨_, hm, hmem⟩; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      rw [SymBInnerContainsSymTy.eq_def]; exact ⟨f, hf, ih f hf hmem⟩
  have hcl_ren : ∀ (w₀ : SymVal) (ℓ₀ : LLBC.Loan), w₀.containsLoan ℓ₀ = true →
      (w₀.substLoan ℓ_new ℓ_old).containsLoan (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = true := by
    intro w₀ ℓ₀ hc; induction w₀ using SymVal.ind with
    | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
      simp only [SymVal.containsLoan, beq_iff_eq] at hc; subst hc; simp [SymVal.substLoan, SymVal.containsLoan]
    | borrowMut ℓ' _ ih | loanShr ℓ' _ ih =>
      simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true] at hc ⊢
      rcases hc with hc | h'
      · left; simp only [beq_iff_eq] at hc; subst hc; simp
      · right; exact ih h'
    | box _ ih => simp only [SymVal.containsLoan] at hc; simpa [SymVal.substLoan, SymVal.containsLoan] using ih hc
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
      rcases hc with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan, List.any_eq_true,
        List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, ih f hf hcf⟩
    | _ => simp [SymVal.containsLoan] at hc
  unfold AnonMutPayloads
  change ([∗list] p ∈ Ω.anons.toList, _) ⊢ ([∗list] p ∈ (Ω.anons.map fun _ val => val.substLoan ℓ_new ℓ_old).toList, _)
  rw [oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substLoan ℓ_new ℓ_old), BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
  have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  have hbm_prep : ∀ ℓ w (τ_in : SymTy), (∀ ℓ₀, (SymVal.borrowMut ℓ w).containsLoan ℓ₀ = true → Ω.containsLoan ℓ₀) →
      ℓ ≠ ℓ_new ∧ w.containsLoan ℓ_new = false ∧
      NestedInnerAddrPins (GF := GF) krate L' env_exec'.innerOrigin placePin' (if ℓ == ℓ_old then ℓ_new else ℓ) (fun _ => 0) (w.substLoan ℓ_new ℓ_old) τ_in =
        NestedInnerAddrPins (GF := GF) krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in ∧
      (∀ {a_in : ctx.carrier τ_in}, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
        EvalSymVal krate opaqueAdts ctx sglobSig (Ω.substLoan ℓ_new ℓ_old) env_exec'.vals (w.substLoan ℓ_new ℓ_old) τ_in a_in) ∧
      (∀ a_in, LoanMutSlotPayload env ctx bridge L' γt slotRes' U (.loan (if ℓ == ℓ_old then ℓ_new else ℓ)) τ_in a_in =
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a_in) := by
    intro ℓ w τ_in hsub
    have hv_fr : (SymVal.borrowMut ℓ w).containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc => hfresh (hsub ℓ_new hc)
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv_fr
    have hne : ℓ ≠ ℓ_new := hv_fr.1.symm
    have hℓ_all : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (hsub ℓ (by simp [SymVal.containsLoan]))
    refine ⟨hne, hv_fr.2, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst (oss_NestedInnerAddrPins_map (GF := GF) krate (oss_mapSpec_substLoan ℓ_new ℓ_old) hno_closed
        (fun _ _ h => by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at h; exact h.2)
        (fun r => by rw [← hio_tot ℓ hℓ_all, hpin]) (fun ℓ_in _ h => by simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h; exact osib_substLoan_loan_eq hL_new hL_ne h.1.symm)
        (fun _ => 0) w τ_in hv_fr.2)
    · intro a_in hev; rw [hvals]
      have hno_ls : w.containsLoanShr ℓ_new = false := Bool.eq_false_iff.mpr fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hv_fr.2] at hc; cases hc
      have hno_br : w.containsBorrowShrRes ℓ_new = false := Bool.eq_false_iff.mpr fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hv_fr.2] at hc; cases hc
      exact EvalSymVal_substLoan ℓ_new ℓ_old _huniq hfresh hstat hno_old_stat hev ⟨hno_ls, hno_br⟩
    · intro a_in
      exact oss_LoanMutSlotPayload_rename_eq env ctx bridge γt U τ_in a_in (osib_substLoan_loan_eq hL_new hL_ne hne) (congrFun (congrFun (hsr_loan ℓ hne) τ_in) a_in)
  refine oss_AnonValMutPayloads_map env ctx bridge γt U opaqueAdts sglobSig (oss_mapSpec_substLoan ℓ_new ℓ_old) hsub_closed
    ?_ ?_ ?_ v _ (llbcAnon u) fun ℓ hc => Or.inr (Or.inl ⟨u, v, hu, hc⟩)
  · intro ℓ w τ_in hsub _
    obtain ⟨_, _, hpins_eq, hev_tr, _⟩ := hbm_prep ℓ w τ_in hsub
    iintro ⟨%a_in, %⟨hev, hbr⟩, Hpins⟩; iexists a_in; isplitr; · { ipureintro; exact ⟨hev_tr hev, hbr⟩ }; rw [hpins_eq]; iexact Hpins
  · intro ℓ w τ_in _ _ hsub _ _
    obtain ⟨hne, _, hpins_eq, hev_tr, _⟩ := hbm_prep ℓ w τ_in hsub
    iintro ⟨%a_in, %p_loc, %⟨hev, hbr⟩, #Haddr, Hpl, Hpins⟩; iexists a_in, p_loc
    isplitr; · { ipureintro; exact ⟨hev_tr hev, hbr⟩ }
    rw [osib_substLoan_loan_eq hL_new hL_ne hne, hpins_eq]; iframe Haddr Hpl Hpins
  · intro ℓ w τ_in _ hsub _ _
    obtain ⟨_, hw_fr, hpins_eq, hev_tr, hpay_eq⟩ := hbm_prep ℓ w τ_in hsub
    iintro ⟨%a_in, %⟨hev, hbr⟩, Hw, Hpins⟩; iexists a_in
    isplitr; · { ipureintro; exact ⟨hev_tr hev, hbr⟩ }
    isplitr [Hpins]
    · iintro %L₂ %Γ' %ΓB₂ %S' %valsB₂ %F₂ %⟨hL₂, hsym₂, hsymB₂, huniq₂⟩ Hfr₂
      let L₁ : LLBC.Loan → LLBC.Loan := fun x => L₂ (ossSwapLoan ℓ_new ℓ_old x)
      let F₁ : BorShrFracMap := ossFracMapSwapLoan ℓ_new ℓ_old F₂
      let valsB₁ : SymValEnv ctx := ossValEnvSwapStat ℓ_new ℓ_old valsB₂
      have huniq₁ : valsB₁.StatTypeUniq := fun ℓ₀ τ₁ τ₂ h1 h2 =>
        huniq₂ (ossSwapLoan ℓ_new ℓ_old ℓ₀) τ₁ τ₂ h1 h2
      rw [← ossSymValSwapLoan_eq_substLoan ℓ_new ℓ_old w hw_fr]
      have hL₁ : ∀ ℓ₀, w.containsLoan ℓ₀ = true → L₁ ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; rw [hw_fr] at hc; cases hc
        have hsw : ossSwapLoan ℓ_new ℓ_old ℓ₀ = if ℓ₀ == ℓ_old then ℓ_new else ℓ₀ := by
          simp [ossSwapLoan, beq_false_of_ne hne₀]
        dsimp only [L₁]; rw [hsw, hL₂ _ (hcl_ren w ℓ₀ hc), osib_substLoan_loan_eq hL_new hL_ne hne₀]
      have hsym₁ : ∀ s τ₀, symValContainsSymTy s τ₀ w →
          OssSymBindingCoherent env ctx bridge Γ' env_exec.vals s τ₀ := fun s τ₀ hs => by
        have hs' : symValContainsSymTy s τ₀ (w.substLoan ℓ_new ℓ_old) := by
          rw [← ossSymValSwapLoan_eq_substLoan ℓ_new ℓ_old w hw_fr]; exact (hsym_swap s τ₀ w).mp hs
        have hco := hsym₂ s τ₀ hs'
        rw [hvals] at hco; exact hco
      have hsymB₁ : ∀ σ₀ τ_b e₁, symValContainsSymBTy σ₀ τ_b w → (ossSymBEnvSwapLoan ℓ_new ℓ_old ΓB₂).get? σ₀ = some e₁ →
          e₁.origTy = τ_b ∧
          (∀ s τ₀, symValContainsSymTy s τ₀ e₁.valSym →
            OssSymBindingCoherent env ctx bridge Γ' valsB₁ s τ₀) ∧
          ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
            env_exec.vals σ₀ τ_b = some a_b ∧
            EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB₁ e₁.valSym τ_b a_b := by
        intro σ₀ τ_b e₁ hb hg
        rw [ossSymBEnvSwapLoan_get?, Option.map_eq_some_iff] at hg
        rcases hg with ⟨e₀, hg₀, rfl⟩
        have hb' : symValContainsSymBTy σ₀ τ_b (w.substLoan ℓ_new ℓ_old) := by
          rw [← ossSymValSwapLoan_eq_substLoan ℓ_new ℓ_old w hw_fr]; exact (hsymB_swap σ₀ τ_b w).mp hb
        obtain ⟨horig, hplain, a_b, extShr₂, hev₂, heval₂⟩ := hsymB₂ σ₀ τ_b e₀ hb' hg₀
        refine ⟨horig, fun s τ₀ hs => hplain s τ₀ ((hsym_swap s τ₀ e₀.valSym).mpr hs),
          a_b, ossExtShrSwap ℓ_new ℓ_old extShr₂, by rw [← hvals]; exact hev₂,
          oss_EvalSymVal_empty_substLoan_rev ℓ_new ℓ_old hfresh hstat hno_old_stat extShr₂ heval₂⟩
      ihave Hfr₁ := (oss_OwnValLoanFrac_swapLoan env Γ' S' γt ℓ_new ℓ_old (fun _ => rfl) ΓB₂ F₁ F₂ w τ_in _ (fun _ _ => rfl)).mp $$ Hfr₂
      icases Hw $$ %L₁ %Γ' %(ossSymBEnvSwapLoan ℓ_new ℓ_old ΓB₂) %S' %valsB₁ %F₁ %⟨hL₁, hsym₁, hsymB₁, huniq₁⟩ Hfr₁ with ⟨Hpay, Hshr⟩
      isplitl [Hpay]; · { rw [hpay_eq a_in]; iexact Hpay }
      rw [oss_OwnValShrOnly_swapLoan env S' γt ℓ_new ℓ_old (fun _ => rfl) ΓB₂ F₁ F₂ w τ_in (fun _ _ => rfl)]; iexact Hshr
    · rw [hpins_eq]; iexact Hpins

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_mapSpec_substSymB (σ_new σ_old : SymId) :
    OssSymValMapSpec (SymVal.substSymB σ_new σ_old) id where
  tag_eq v := by rw [SymVal.substSymB.eq_def]; cases v with | symB _ _ => dsimp only; split <;> rfl | _ => rfl
  box_eq _ := by rw [SymVal.substSymB.eq_def]
  bm_eq _ _ := by rw [SymVal.substSymB.eq_def]; rfl
  tup_eq _ := by rw [SymVal.substSymB.eq_def]; simp
  var_eq _ _ _ _ := by rw [SymVal.substSymB.eq_def]; simp
  arr_eq et _ := ⟨et, by rw [SymVal.substSymB.eq_def]; simp⟩
  sl_eq et _ := ⟨et, by rw [SymVal.substSymB.eq_def]; simp⟩

/-- Transport `AnonMutPayloads` across `Ω.substSymB σ_new σ_old` and `InterpAbsDag_renameSymBKey_wit`
    (`hvals_new` guarded cleanly by `SymStateContainsEnvSymBTy Ω σ_old τ'` + `hvals_arr`). -/
theorem AnonMutPayloads_substSymB {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) {slotRes slotRes' : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) {placePin placePin' : BackSlotKey → List MrPlace}
    {Ω : SymState} {env_exec env_exec' : SymExecEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
    (hsr_loan : ∀ ℓ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    (hvals_new : ∀ τ', SymStateContainsEnvSymBTy Ω σ_old τ' → env_exec'.vals σ_new τ' = env_exec.vals σ_old τ')
    (hvals_arr : ∀ el len a', SymStateContainsEnvSymBTy Ω σ_old (.slice el) →
      env_exec.vals σ_old (.array el len) = some a' → env_exec'.vals σ_new (.array el len) = some a')
    (hvals_ne : ∀ σ, σ ≠ σ_new → env_exec'.vals σ = env_exec.vals σ)
    (hio : env_exec'.innerOrigin = env_exec.innerOrigin) (hpin : ∀ o r, placePin' (.loanInner o r) = placePin (.loanInner o r))
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit)
    (hstat_vals : env_exec'.vals.stat = env_exec.vals.stat := by rfl) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes' U opaqueAdts sglobSig anonTy? placePin' (Ω.substSymB σ_new σ_old) env_exec' anonApp? llbcAnon := by
  have hsym_closed : OssSymValSubClosed (fun w : SymVal => w.containsSym σ_new = false ∧ ∀ τ₀, symValContainsSymBTy σ_old τ₀ w → SymStateContainsEnvSymBTy Ω σ_old τ₀) :=
    ⟨fun _ h => ⟨by simpa [SymVal.containsSym] using h.1, fun τ₀ hb => h.2 τ₀ (.box hb)⟩,
     fun _ h f hf => ⟨oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h.1) f hf, fun τ₀ hb => h.2 τ₀ (.tuple hf hb)⟩,
     fun _ _ _ _ h f hf => ⟨oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h.1) f hf, fun τ₀ hb => h.2 τ₀ (.variant hf hb)⟩,
     fun _ _ h f hf => ⟨oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h.1) f hf, fun τ₀ hb => h.2 τ₀ (.array hf hb)⟩,
     fun _ _ h f hf => ⟨oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h.1) f hf, fun τ₀ hb => h.2 τ₀ (.slice hf hb)⟩⟩
  have hsym_sb : ∀ (s : SymId) (τ₀ : SymTy) (w : SymVal),
      symValContainsSymTy s τ₀ w → symValContainsSymTy s τ₀ (w.substSymB σ_new σ_old) := by
    intro s τ₀ w hs; induction hs with
    | sym => rw [SymVal.substSymB.eq_def]; dsimp only; exact .sym
    | box _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; exact .box ih
    | borrowMut _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; exact .borrowMut ih
    | loanShr _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; exact .loanShr ih
    | tuple hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .tuple (List.mem_map_of_mem hm) ih
    | variant hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .variant (List.mem_map_of_mem hm) ih
    | array hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .array (List.mem_map_of_mem hm) ih
    | slice hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .slice (List.mem_map_of_mem hm) ih
  have hsymB_sb : ∀ (σ₀ : SymId) (τ_b : SymTy) (w : SymVal),
      symValContainsSymBTy σ₀ τ_b w → symValContainsSymBTy (if σ₀ == σ_old then σ_new else σ₀) τ_b (w.substSymB σ_new σ_old) := by
    intro σ₀ τ_b w hb; induction hb with
    | symB => rw [SymVal.substSymB.eq_def]; dsimp only; exact .symB
    | box _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; exact .box ih
    | borrowMut _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; exact .borrowMut ih
    | loanShr _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; exact .loanShr ih
    | tuple hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .tuple (List.mem_map_of_mem hm) ih
    | variant hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .variant (List.mem_map_of_mem hm) ih
    | array hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .array (List.mem_map_of_mem hm) ih
    | slice hm _ ih => rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]; exact .slice (List.mem_map_of_mem hm) ih
  have hsym_of_ty : ∀ {s : SymId} {τ₀ : SymTy} {w : SymVal},
      symValContainsSymTy s τ₀ w → w.containsSym s = true := by
    intro s τ₀ w h; induction h <;> simp_all [SymVal.containsSym]
    all_goals exact ⟨_, ‹_›, ‹_›⟩
  have hsymB_of_ty : ∀ {σ₀ : SymId} {τ_b : SymTy} {w : SymVal},
      symValContainsSymBTy σ₀ τ_b w → w.containsSymB σ₀ = true := by
    intro σ₀ τ_b w h; induction h <;> simp_all [SymVal.containsSymB]
    all_goals exact ⟨_, ‹_›, ‹_›⟩
  have hcl_sb : ∀ (w₀ : SymVal) (ℓ₀ : LLBC.Loan), w₀.containsLoan ℓ₀ = true →
      (w₀.substSymB σ_new σ_old).containsLoan ℓ₀ = true := by
    intro w₀ ℓ₀ hc; induction w₀ using SymVal.ind with
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
      rw [SymVal.substSymB.eq_def]; simpa [SymVal.containsLoan] using hc
    | borrowMut _ _ ih | loanShr _ _ ih =>
      rw [SymVal.substSymB.eq_def]; dsimp only
      simp only [SymVal.containsLoan, Bool.or_eq_true] at hc ⊢; exact hc.imp id ih
    | box _ ih =>
      rw [SymVal.substSymB.eq_def]; dsimp only
      simp only [SymVal.containsLoan] at hc; simpa [SymVal.containsLoan] using ih hc
    | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
      rcases hc with ⟨f, hf, hcf⟩
      rw [SymVal.substSymB.eq_def]; dsimp only; rw [oss_map_attach_substSymB]
      simp only [SymVal.containsLoan, List.any_eq_true,
        List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, ih f hf hcf⟩
    | _ => simp [SymVal.containsLoan] at hc
  unfold AnonMutPayloads
  change ([∗list] p ∈ Ω.anons.toList, _) ⊢ ([∗list] p ∈ (Ω.anons.map fun _ val => val.substSymB σ_new σ_old).toList, _)
  rw [oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substSymB σ_new σ_old), BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
  have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  have hv_fr : v.containsSym σ_new = false := Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  have hpins_of : ∀ ℓ w (τ_in : SymTy),
      NestedInnerAddrPins (GF := GF) krate L env_exec'.innerOrigin placePin' ℓ (fun _ => 0) (w.substSymB σ_new σ_old) τ_in =
        NestedInnerAddrPins (GF := GF) krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in := fun ℓ w τ_in =>
    congrArg Prod.fst (oss_NestedInnerAddrPins_map (GF := GF) (L₁ := L) (L₂ := L)
      (io₁ := env_exec.innerOrigin) (io₂ := env_exec'.innerOrigin) (placePin₁ := placePin) (placePin₂ := placePin')
      (ℓ₁ := ℓ) (ℓ₂ := ℓ) krate (oss_mapSpec_substSymB σ_new σ_old) oss_true_subClosed
      (fun _ _ _ => trivial) (fun r => by rw [congrFun hio ℓ, hpin]) (fun _ _ _ => rfl) (fun _ => 0) w τ_in trivial)
  refine oss_AnonValMutPayloads_map env ctx bridge γt U opaqueAdts sglobSig (oss_mapSpec_substSymB σ_new σ_old) hsym_closed
    ?_ ?_ ?_ v _ (llbcAnon u) ⟨hv_fr, fun τ₀ hb => Or.inr (Or.inl ⟨u, v, hu, hb⟩)⟩
  · intro ℓ w τ_in hfr _; dsimp only [id]
    have hw_fr : w.containsSym σ_new = false := by simpa [SymVal.containsSym] using hfr.1
    have hw_cov : ∀ τ₀, symValContainsSymBTy σ_old τ₀ w → SymStateContainsEnvSymBTy Ω σ_old τ₀ := fun τ₀ hb => hfr.2 τ₀ (.borrowMut hb)
    iintro ⟨%a_in, %⟨hev, hbr⟩, Hpins⟩; iexists a_in; isplitr
    · ipureintro; exact ⟨oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hev hw_fr (fun _ hs => hw_cov _ hs), hbr⟩
    rw [hpins_of ℓ w τ_in]; iexact Hpins
  · intro ℓ w τ_in _ _ hfr _ _; dsimp only [id]
    have hw_fr : w.containsSym σ_new = false := by simpa [SymVal.containsSym] using hfr.1
    have hw_cov : ∀ τ₀, symValContainsSymBTy σ_old τ₀ w → SymStateContainsEnvSymBTy Ω σ_old τ₀ := fun τ₀ hb => hfr.2 τ₀ (.borrowMut hb)
    iintro ⟨%a_in, %p_loc, %⟨hev, hbr⟩, #Haddr, Hpl, Hpins⟩; iexists a_in, p_loc
    isplitr; · { ipureintro; exact ⟨oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hev hw_fr (fun _ hs => hw_cov _ hs), hbr⟩ }
    rw [hpins_of ℓ w τ_in]; iframe Haddr Hpl Hpins
  · intro ℓ w τ_in _ hfr _ _; dsimp only [id]
    have hw_fr : w.containsSym σ_new = false := by simpa [SymVal.containsSym] using hfr.1
    have hw_cov : ∀ τ₀, symValContainsSymBTy σ_old τ₀ w → SymStateContainsEnvSymBTy Ω σ_old τ₀ := fun τ₀ hb => hfr.2 τ₀ (.borrowMut hb)
    have hpins_eq := hpins_of ℓ w τ_in
    iintro ⟨%a_in, %⟨hev, hbr⟩, Hw, Hpins⟩; iexists a_in
    isplitr; · { ipureintro; exact ⟨oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hev hw_fr (fun _ hs => hw_cov _ hs), hbr⟩ }
    isplitr [Hpins]
    · iintro %L' %Γ' %ΓB₂ %S' %valsB' %Fw %⟨hL₂, hsym₂, hsymB₂, huniqB'⟩ Hfr₂
      have hw_cb := oss_containsSymB_false_of_containsSym w hw_fr
      let ΓB₁ := ossSymBEnvSwapKey σ_new σ_old ΓB₂
      have hL₁ : ∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => hL₂ ℓ₀ (hcl_sb w ℓ₀ hc)
      have hsym₁ : ∀ s τ₀, symValContainsSymTy s τ₀ w →
          OssSymBindingCoherent env ctx bridge Γ' env_exec.vals s τ₀ := fun s τ₀ hs => by
        have hne_s : s ≠ σ_new := fun h => by subst h; have := hsym_of_ty hs; rw [hw_fr] at this; cases this
        have hco := hsym₂ s τ₀ (hsym_sb s τ₀ w hs)
        rcases hco with ⟨H, hres, a_hi, a_l1, hbi, hv, hrel⟩ |
            ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hbi, hsl, harr, hl, hcs, hrel⟩
        · exact Or.inl ⟨H, hres, a_hi, a_l1, hbi, (congrFun (hvals_ne s hne_s) τ₀).symm.trans hv, hrel⟩
        · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hbi,
            (congrFun (hvals_ne s hne_s) (.slice el)).symm.trans hsl,
            (congrFun (hvals_ne s hne_s) (.array el len)).symm.trans harr,
            hl, hcs, hrel⟩
      have hsymB₁ : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → ΓB₁.get? σ₀ = some e₀ →
          e₀.origTy = τ_b ∧
          (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
            OssSymBindingCoherent env ctx bridge Γ' valsB' s τ₀) ∧
          ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
            env_exec.vals σ₀ τ_b = some a_b ∧
            EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB' e₀.valSym τ_b a_b := by
        intro σ₀ τ_b e₀ hb hg₁
        have hne₀ : σ₀ ≠ σ_new := fun h => by subst h; have := hsymB_of_ty hb; rw [hw_cb] at this; cases this
        have hg₂ : ΓB₂.get? (if σ₀ == σ_old then σ_new else σ₀) = some e₀ :=
          (ossSymBEnvSwapKey_spec σ_new σ_old ΓB₂ σ₀ hne₀).trans hg₁
        obtain ⟨horig, hplain, a_b, extShr, hev₂, heval₂⟩ := hsymB₂ _ τ_b e₀ (hsymB_sb σ₀ τ_b w hb) hg₂
        have hev₁ : env_exec.vals σ₀ τ_b = some a_b := by
          by_cases ho : σ₀ = σ_old
          · subst ho; simp only [beq_self_eq_true, ↓reduceIte] at hev₂; rw [← hvals_new τ_b (hw_cov τ_b hb)]; exact hev₂
          · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte] at hev₂; rw [← congrFun (hvals_ne σ₀ hne₀) τ_b]; exact hev₂
        exact ⟨horig, hplain, a_b, extShr, hev₁, heval₂⟩
      ihave Hfr₁ := (oss_OwnValLoanFrac_substSymB_key env L' Γ' ΓB₁ ΓB₂ S' γt σ_new σ_old
        (ossSymBEnvSwapKey_spec σ_new σ_old ΓB₂) Fw w τ_in _ hw_cb).mp $$ Hfr₂
      icases Hw $$ %L' %Γ' %ΓB₁ %S' %valsB' %Fw %⟨hL₁, hsym₁, hsymB₁, huniqB'⟩ Hfr₁ with ⟨Hpay, Hshr⟩
      isplitl [Hpay]; · { iapply (oss_LoanMutSlotPayload_congr_slotRes env ctx bridge L γt slotRes slotRes' U ℓ τ_in a_in (hsr_loan ℓ τ_in a_in)); iexact Hpay }
      rw [oss_OwnValShrOnly_substSymB_key env L' ΓB₁ ΓB₂ S' γt σ_new σ_old (ossSymBEnvSwapKey_spec σ_new σ_old ΓB₂) Fw w τ_in hw_cb]; iexact Hshr
    · rw [hpins_eq]; iexact Hpins

private theorem oss_ownValShrOnlyCore_pattern (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (allowSymB : Bool) (F : BorShrFracMap) (v : SymVal) (base : SymTy) (pat : TypePattern),
      ownValShrOnlyCore env L Γ_symB S γt allowSymB F v (.pattern base pat) =
        ownValShrOnlyCore env L Γ_symB S γt allowSymB F v base
  | allowSymB, _, .symB σ _, base, pat => by
    (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
    cases hallow : allowSymB
    · rfl
    · simp only [↓reduceDIte]
      cases Γ_symB.get? σ with
      | none => rfl
      | some e =>
        dsimp only
        rw [oss_ownValShrOnlyCore_pattern env L Γ_symB S γt false e.fracMap e.valSym base pat]
  | allowSymB, F, .loanShr ℓ snap, base, pat => by
    (conv => lhs; rw [ownValShrOnlyCore.eq_def]); (conv => rhs; rw [ownValShrOnlyCore.eq_def]); dsimp only
    cases S.get? (L ℓ) with
    | none => exact oss_ownValShrOnlyCore_pattern env L Γ_symB S γt allowSymB F.atInner snap base pat
    | some e =>
      dsimp only; cases e.ownsSnap
      · exact oss_ownValShrOnlyCore_pattern env L Γ_symB S γt allowSymB F.atInner snap base pat
      · rfl
  | _, _, .borrowShr _ _, _, _ | _, _, .borrowRes _ _, _, _ | _, _, .box _, _, _
  | _, _, .borrowMut _ _, _, _ | _, _, .tuple _, _, _ | _, _, .variant _ _ _ _, _, _
  | _, _, .array _ _, _, _ | _, _, .slice _ _, _, _ | _, _, .bool _, _, _
  | _, _, .int _ _, _, _ | _, _, .char _, _, _ | _, _, .fnDef _, _, _
  | _, _, .boxDerefPtr _ _, _, _ | _, _, .bot _, _, _ | _, _, .loanMut _ _, _, _
  | _, _, .borrowFake _, _, _ | _, _, .sym _ _, _, _ | _, _, .ignored _, _, _ => by
    (conv => lhs; rw [ownValShrOnlyCore.eq_def]; dsimp only)
    (try (conv => rhs; rw [ownValShrOnlyCore.eq_def]; dsimp only))
    try simp only [ovsStripPatternsCore]
termination_by allowSymB _ v _ _ => (if allowSymB then 2 else 0, sizeOf v)
decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; simp; done) | (apply Prod.Lex.right; omega)

mutual
  private theorem oss_ownValLoanFracCore_to_ownValShrOnlyCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v_sym τ v_llbc ⊢@{IProp GF}
          ownValShrOnlyCore env L Γ_symB S γt allowSymB F v_sym τ
    | _, _, .bool _, _, _ | _, _, .int _ _, _, _ | _, _, .char _, _, _
    | _, _, .fnDef _, _, _ | _, _, .boxDerefPtr _ _, _, _ | _, _, .bot _, _, _
    | _, _, .loanMut _ _, _, _ | _, _, .ignored _, _, _ | _, _, .sym _ _, _, _
    | _, _, .borrowFake _, _, _ => by
      rw [ownValShrOnlyCore.eq_def]; iintro _; itrivial
    | allowSymB, F, .symB σ _, τ, v_llbc => by
      cases hallow : allowSymB
      · rw [ownValLoanFracCore.eq_def]; simp only [Bool.false_eq_true, ↓reduceDIte]; iintro %hf; exact False.elim hf
      · rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte]
        cases Γ_symB.get? σ with
        | none => iintro %hf; exact False.elim hf
        | some e =>
          iintro ⟨H1, H2⟩
          isplitl [H1]
          · iapply oss_ownValLoanFracCore_to_ownValShrOnlyCore; iexact H1
          · iapply oss_ownSymBInnerCore_to_ownSymBInnerShrOnlyCore; iexact H2
    | allowSymB, F, .loanShr ℓ snap, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none =>
        iintro ⟨%u, _, H⟩; iapply oss_ownValLoanFracCore_to_ownValShrOnlyCore; iexact H
      | some e =>
        dsimp only
        cases e.ownsSnap
        · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨_, H⟩
          iapply oss_ownValLoanFracCore_to_ownValShrOnlyCore; iexact H
        · simp only [↓reduceIte]; iintro _; itrivial
    | allowSymB, F, .borrowShr ℓ tb, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih =>
        rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | ref _ innerTy kd =>
        cases kd with
        | Mut => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | Shared =>
          rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
          cases S.get? (L ℓ) with
          | none => iintro %hf; exact False.elim hf
          | some e =>
            dsimp only
            by_cases huns : isUnsizedTarget env innerTy
            · simp only [huns, ↓reduceIte]; iintro ⟨%ℓ_w, %q, %⟨_, hF⟩, _, Htok⟩; rw [hF]; iexact Htok
            · simp only [huns, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%q, %⟨_, hF⟩, Htok⟩; rw [hF]; iexact Htok
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .borrowRes ℓ tb, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih =>
        rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | ref _ innerTy kd =>
        cases kd with
        | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | Mut =>
          rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
          cases S.get? (L ℓ) with
          | none => iintro %hf; exact False.elim hf
          | some e =>
            dsimp only
            by_cases huns : isUnsizedTarget env innerTy
            · simp only [huns, ↓reduceIte]; iintro ⟨%ℓ_w, %q, %⟨_, hF⟩, _, Htok⟩; rw [hF]; iexact Htok
            · simp only [huns, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%q, %⟨_, hF⟩, Htok⟩; rw [hF]; iexact Htok
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .box inner, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih => rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | box innerTy =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | box _ iv => exact oss_ownValLoanFracCore_to_ownValShrOnlyCore env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy iv
        | _ => iintro %hf; exact False.elim hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .borrowMut ℓ inner, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih => rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | ref _ innerTy kd =>
        cases kd with
        | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | Mut =>
          have ih_mut := fun v_in => oss_ownValLoanFracCore_to_ownValShrOnlyCore env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy v_in
          rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
          split
          · cases env.resolveSem? innerTy with
            | none => iintro %hf; exact False.elim hf
            | some _ =>
              dsimp only
              iintro ⟨%_, %_, %v_in, _, _, _, _, Hrec⟩
              iapply (ih_mut v_in); iexact Hrec
          · cases v_llbc with
            | borrowMut _ v_in =>
              dsimp only
              iintro ⟨_, Hrec⟩; iapply (ih_mut v_in); iexact Hrec
            | borrowRes _ =>
              dsimp only
              cases allowSymB
              · simp only [Bool.not_false, ↓reduceDIte]
                cases env.resolveSem? innerTy with
                | none => iintro %hf; exact False.elim hf
                | some _ =>
                  iintro ⟨%_, %v_in, _, _, _, Hrec⟩
                  iapply (ih_mut v_in); iexact Hrec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
                iintro %hf; exact False.elim hf
            | _ => iintro %hf; exact False.elim hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .tuple fs, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih => rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | tuple τs =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | tuple vs =>
          dsimp only; split
          · exact oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F 0 fs τs vs
          · iintro %hf; exact False.elim hf
        | _ => iintro %hf; exact False.elim hf
      | adt id rs ts cs trs =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => iintro %hf; exact False.elim hf
          | some fTys =>
            dsimp only; split
            · exact oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F 0 fs fTys vs
            · iintro %hf; exact False.elim hf
        | _ => iintro %hf; exact False.elim hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .variant tyId vid disc fs, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih => rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | adt tyId' rs ts cs trs =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | variant d' vs =>
          dsimp only
          by_cases h1 : (tyId == tyId') = true
          · by_cases h2 : (disc == d') = true
            · simp only [h1, h2, Bool.and_self, ↓reduceIte]
              cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => iintro %hf; exact False.elim hf
              | some vTys =>
                dsimp only; split
                · exact oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F 0 fs vTys vs
                · iintro %hf; exact False.elim hf
            · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              iintro %hf; exact False.elim hf
          · simp only [Bool.eq_false_iff.mpr h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            iintro %hf; exact False.elim hf
        | _ => iintro %hf; exact False.elim hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .array elemTy es, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih => rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | array elemTy' len =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') vs
          · iintro %hf; exact False.elim hf
        | _ => iintro %hf; exact False.elim hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | allowSymB, F, .slice elemTy es, τ, v_llbc => by
      induction τ generalizing v_llbc with
      | pattern base pat ih => rw [ownValLoanFracCore.eq_def, oss_ownValShrOnlyCore_pattern]; exact ih v_llbc
      | slice elemTy' =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | slice vs =>
          dsimp only; split
          · exact oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') vs
          · iintro %hf; exact False.elim hf
        | _ => iintro %hf; exact False.elim hf
      | array elemTy' len =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') vs
          · iintro %hf; exact False.elim hf
        | _ => iintro %hf; exact False.elim hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  termination_by allowSymB _ v_sym τ _ => (if allowSymB then 2 else 0, sizeOf v_sym, sizeOf τ, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; simp; done) | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownValLoanFracListCore_to_ownValShrOnlyListCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F k fs τs vs ⊢@{IProp GF}
          ownValShrOnlyListCore env L Γ_symB S γt allowSymB F k fs τs
    | _, _, _, [], [], [] => by
      rw [ownValLoanFracListCore.eq_def, ownValShrOnlyListCore.eq_def]
    | allowSymB, F, k, f :: fs, t :: ts, v :: vs => by
      rw [ownValLoanFracListCore.eq_def, ownValShrOnlyListCore.eq_def]
      exact BI.sep_mono
        (oss_ownValLoanFracCore_to_ownValShrOnlyCore env L Γ Γ_symB S γt allowSymB (F.atIdx k) f t v)
        (oss_ownValLoanFracListCore_to_ownValShrOnlyListCore env L Γ Γ_symB S γt allowSymB F (k + 1) fs ts vs)
    | _, _, _, [], _ :: _, _ | _, _, _, [], [], _ :: _
    | _, _, _, _ :: _, [], _ | _, _, _, _ :: _, _ :: _, [] => by
      rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
  termination_by allowSymB _ _ fs τs _ => (if allowSymB then 2 else 0, sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownSymBInnerCore_to_ownSymBInnerShrOnlyCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        ownSymBInnerCore env L Γ Γ_symB S γt snap v_sym τ ⊢@{IProp GF}
          ownSymBInnerShrOnlyCore env L Γ_symB S γt snap v_sym τ
    | .none, _, _ => by rw [ownSymBInnerCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [ownSymBInnerCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ innerTy kd => cases kd with
        | Mut => exact .rfl
        | Shared =>
          iintro ⟨%u_in, H1, H2⟩
          isplitl [H1]
          · iapply oss_ownValLoanFracCore_to_ownValShrOnlyCore; iexact H1
          · iapply oss_ownSymBInnerCore_to_ownSymBInnerShrOnlyCore; iexact H2
      | _ => exact .rfl
    | .fields ss, v_sym, τ => by
      rw [ownSymBInnerCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]; dsimp only
      cases v_sym with
      | box inner => cases ovsStripPatternsCore τ with | box innerTy => (dsimp only; cases h1 : ss with | nil => (iintro %hf; exact False.elim hf) | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); exact oss_ownSymBInnerCore_to_ownSymBInnerShrOnlyCore env L Γ Γ_symB S γt s inner innerTy | cons _ _ => (iintro %hf; exact False.elim hf)) | _ => exact .rfl
      | borrowMut _ inner => cases ovsStripPatternsCore τ with | ref _ innerTy kd => (cases kd with | Shared => exact .rfl | Mut => dsimp only; cases h1 : ss with | nil => (iintro %hf; exact False.elim hf) | cons s ss' => cases h2 : ss' with | nil => have _hsz : sizeOf s < sizeOf ss := (by subst h2 h1; simp_wf; omega); exact oss_ownSymBInnerCore_to_ownSymBInnerShrOnlyCore env L Γ Γ_symB S γt s inner innerTy | cons _ _ => (iintro %hf; exact False.elim hf)) | _ => exact .rfl
      | tuple fs => cases ovsStripPatternsCore τ with
        | tuple τs => dsimp only; split; { exact oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore env L Γ Γ_symB S γt ss fs τs }; { iintro %hf; exact False.elim hf }
        | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => exact .rfl | some fTys => dsimp only; split; { exact oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore env L Γ Γ_symB S γt ss fs fTys }; { iintro %hf; exact False.elim hf }
        | _ => exact .rfl
      | variant tyId vid disc fs => cases ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => exact .rfl | some vTys => dsimp only; split; { exact oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore env L Γ Γ_symB S γt ss fs vTys }; { iintro %hf; exact False.elim hf } }; { exact .rfl }
        | _ => exact .rfl
      | array _ es => cases ovsStripPatternsCore τ with | array elemTy' _ => (dsimp only; split; { exact oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy') }; { iintro %hf; exact False.elim hf }) | _ => exact .rfl
      | slice _ es => cases ovsStripPatternsCore τ with | slice elemTy' | array elemTy' _ => (dsimp only; split; { exact oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy') }; { iintro %hf; exact False.elim hf }) | _ => exact .rfl
      | _ => try (cases ovsStripPatternsCore τ <;> exact .rfl)
  termination_by snap _ τ => (1, sizeOf snap, sizeOf τ, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        ownSymBInnerListCore env L Γ Γ_symB S γt ss fs τs ⊢@{IProp GF}
          ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs τs
    | s :: ss, f :: fs, t :: ts => by
      rw [ownSymBInnerListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]
      exact BI.sep_mono
        (oss_ownSymBInnerCore_to_ownSymBInnerShrOnlyCore env L Γ Γ_symB S γt s f t)
        (oss_ownSymBInnerListCore_to_ownSymBInnerShrOnlyListCore env L Γ Γ_symB S γt ss fs ts)
    | [], [], [] => by
      rw [ownSymBInnerListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]
    | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      rw [ownSymBInnerListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
  termination_by ss _ _ => (1, sizeOf ss, 0, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

/-- Extract shared-borrow tokens `OwnValShrOnly` from `OwnValLoanFrac` (valid for any `v_sym, τ, v_llbc`). -/
theorem OwnValLoanFrac_to_OwnValShrOnly (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      OwnValShrOnly env L Γ_symB S γt F v_sym τ := by
  unfold OwnValLoanFrac OwnValShrOnly
  exact oss_ownValLoanFracCore_to_ownValShrOnlyCore env L Γ Γ_symB S γt true F v_sym τ v_llbc

private theorem oss_OwnValShrOnly_eq_emp_of_isPlain (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy), v.isPlain = true →
      iprop(emp) ⊢@{IProp GF} OwnValShrOnly env L Γ_symB S γt F v τ := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' τ', iprop(emp) ⊢@{IProp GF} ownValShrOnlyCore env L Γ_symB S γt true F' f τ') →
      iprop(emp) ⊢@{IProp GF} ownValShrOnlyListCore env L Γ_symB S γt true F k fs τs := by
    intro F k fs; induction fs generalizing k with
    | nil => intro τs _; rw [ownValShrOnlyListCore.eq_def]
    | cons f fs ih =>
      intro τs h; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def]
      | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def]; dsimp only
        exact BI.emp_sep.mpr.trans (BI.sep_mono
          (h f (.head _) (F.atIdx k) t)
          (ih (k + 1) ts (fun z hz => h z (.tail _ hz))))
  intro F v τ hp; unfold OwnValShrOnly
  induction v using SymVal.ind generalizing F τ with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => rw [ownValShrOnlyCore.eq_def]
  | box _ ih =>
    rw [ownValShrOnlyCore.eq_def]; dsimp only; cases ovsStripPatternsCore τ with
    | box i => exact ih F.atInner i (by simpa [SymVal.isPlain] using hp)
    | _ => exact .rfl
  | tuple fs ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only; cases ovsStripPatternsCore τ with
    | tuple τs => exact hlist F 0 fs τs fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | adt id rs ts cs trs =>
      dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
      | none => exact .rfl | some fTys => exact hlist F 0 fs fTys fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | _ => exact .rfl
  | variant tyId vid disc fs ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only; cases ovsStripPatternsCore τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => exact .rfl | some vTys => exact hlist F 0 fs vTys fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
      · exact .rfl
    | _ => exact .rfl
  | array _ es ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only; cases ovsStripPatternsCore τ with
    | array elemTy' _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | _ => exact .rfl
  | slice _ es ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only; cases ovsStripPatternsCore τ with
    | slice elemTy' | array elemTy' _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | _ => exact .rfl
  | symB _ _ | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp [SymVal.isPlain] at hp

private theorem oss_EvalSymVal_plain_irrel {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx} :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      v.isPlain = true → EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ v τ a →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ v τ a := by
  have hp_list : ∀ {fs : List SymVal}, (fs.attach.all fun f => f.val.isPlain) = true → ∀ f ∈ fs, f.isPlain = true := by
    intro fs h f hf; rw [List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)
  intro v τ a hpl h
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => v.isPlain = true → EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ v τ a)
    (motive_2 := fun es elemTy as' _ => (∀ e ∈ es, e.isPlain = true) → EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ es elemTy as')
    (motive_3 := fun vs τs tup _ => (∀ v ∈ vs, v.isPlain = true) → EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ vs τs tup)
    (fun b _ => .bool b)
    (fun uty n u hu _ => .uint uty n u hu)
    (fun ity n i hi _ => .sint ity n i hi)
    (fun c _ => .char c)
    (fun hfp heq _ => .fnDef hfp heq)
    (fun heqTy heq _ => .boxDerefPtr heqTy heq)
    (fun hget heqTy heq _ => .sym hget heqTy heq)
    (fun _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun hget heqTy heq _ => .symSliceAsArray hget heqTy heq)
    (fun _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ ih hp => .box (ih (by simpa [SymVal.isPlain] using hp)))
    (fun _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun heqTy hlen _ ih hp => .array heqTy hlen (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun heqTy _ ih hp => .slice heqTy (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun heqTy _ ih hp => .arrayAsSlice heqTy (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun heqTy hlen _ ih hp => .sliceAsArray heqTy hlen (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun _ heq ha ih hp => .tuple (ih (hp_list (by simpa [SymVal.isPlain] using hp))) heq ha)
    (fun _ heq ih hp => .pattern (ih hp) heq)
    (fun hfields _ hpack ih hp => .structAdt hfields (ih (hp_list (by simpa [SymVal.isPlain] using hp))) hpack)
    (fun hfields _ hpack ih hp => .enumAdt hfields (ih (hp_list (by simpa [SymVal.isPlain] using hp))) hpack)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hp => .cons (ih1 (hp _ (.head _))) (ih2 fun g hg => hp g (.tail _ hg)))
    (fun _ => .nil)
    (fun _ ih hp => .single (ih (hp _ (.head _))))
    (fun _ _ ih1 ih2 hp => .cons (ih1 (hp _ (.head _))) (ih2 fun g hg => hp g (.tail _ hg))) h hpl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_isPlain_no_symB_borrows {v : SymVal} (hpl : v.isPlain = true) :
    (∀ σ, v.containsSymB σ = false) ∧
    (∀ σ₀ τ_b, ¬ symValContainsSymBTy σ₀ τ_b v) ∧
    (∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v) ∧
    (∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b v) ∧
    (∀ ℓ, v.containsLoan ℓ = false) := by
  have hcb : ∀ w : SymVal, w.isPlain = true → ∀ σ, w.containsSymB σ = false := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp σ; simpa [SymVal.containsSymB] using ih (by simpa [SymVal.isPlain] using hp) σ
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp σ; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩) σ]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _ _; simp [SymVal.containsSymB]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have hcl : ∀ w : SymVal, w.isPlain = true → ∀ ℓ, w.containsLoan ℓ = false := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp ℓ; simpa [SymVal.containsLoan] using ih (by simpa [SymVal.isPlain] using hp) ℓ
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp ℓ; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.containsLoan, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩) ℓ]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _ _; simp [SymVal.containsLoan]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have htyB : ∀ {w : SymVal} {σ₀ τ_b}, symValContainsSymBTy σ₀ τ_b w → w.containsSymB σ₀ = true := by
    intro w σ₀ τ_b hw; induction hw <;> simp_all [SymVal.containsSymB]
    all_goals exact ⟨_, ‹_›, ‹_›⟩
  have hshr : ∀ {w : SymVal} {ℓ ty_b}, symValContainsBorrowShrTy ℓ ty_b w → w.isPlain = false := by
    intro w ℓ ty_b hw; induction hw with
    | borrowShr => rw [SymVal.isPlain.eq_def]
    | box _ ih => rw [SymVal.isPlain.eq_def]; exact ih
    | borrowMut _ _ | loanShr _ _ => rw [SymVal.isPlain.eq_def]
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      rw [SymVal.isPlain.eq_def]; dsimp only
      simp only [List.all_eq_false, Bool.not_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩
  have hres : ∀ {w : SymVal} {ℓ ty_b}, symValContainsBorrowResTy ℓ ty_b w → w.isPlain = false := by
    intro w ℓ ty_b hw; induction hw with
    | borrowRes => rw [SymVal.isPlain.eq_def]
    | box _ ih => rw [SymVal.isPlain.eq_def]; exact ih
    | borrowMut _ _ | loanShr _ _ => rw [SymVal.isPlain.eq_def]
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      rw [SymVal.isPlain.eq_def]; dsimp only
      simp only [List.all_eq_false, Bool.not_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩
  exact ⟨hcb v hpl,
    fun σ₀ τ_b hb => (by have h1 := hcb v hpl σ₀; rw [htyB hb] at h1; cases h1),
    fun _ _ hb => (by rw [hshr hb] at hpl; cases hpl),
    fun _ _ hb => (by rw [hres hb] at hpl; cases hpl),
    hcl v hpl⟩

private theorem oss_OwnValLoanFrac_evalSymVal_plain_to_hiOwnRel {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) (vals_symB : SymValEnv ctx)
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare) (γt : LLBCThreadId)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
      (a₁ : ctx.carrier τ₁) (b : H.HiTy),
      bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    (hTupResolves : ∀ elems H, elems ≠ [] → env.resolve? (.tuple elems) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs)
    (hStructResolves : ∀ id rs ts cs trs fieldTys H,
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
        ∃ (_iso : HiTyRelIso H (tupleHiTyRelWithSem fs tupSem br)),
          FieldHiListResolved env fieldTys fs)
    (hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
      enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
        ∃ (_iso : HiTyRelIso H (enumHiTyRelWithSem vars hne enumSem br)),
          FieldHiListResolved env fieldTys (vars[vidFin]).fields)
    {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1)
    (hpl : v.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v = [])
    (hSyms : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀)
    (F : BorShrFracMap) (v_llbc : LLBCVal) {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? τ = some H) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc := by
  let Ω_w : SymState :=
    { SymState.empty with
      anons := (Std.ExtTreeMap.empty : Std.ExtTreeMap LLBC.Unnamed SymVal compare).insert 0 v
      staticLoans := Ω.staticLoans }
  obtain ⟨hno_symB_cb, hno_symB, hno_shr, hno_res, hno_loan⟩ := oss_isPlain_no_symB_borrows hpl
  have han_only : ∀ u v', Ω_w.getAnon? u = some v' → v' = v := fun u v' hu => by
    dsimp only [Ω_w, SymState.getAnon?, SymState.empty] at hu
    rw [Std.ExtTreeMap.getElem?_insert] at hu
    split at hu
    · simp only [Option.some.injEq] at hu; exact hu.symm
    · simp at hu
  have coh_w : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω_w Γ SymBValEnv.empty S L env_exec :=
    { staticSigValid := coh.staticSigValid
      staticLoansWf := coh.staticLoansWf
      symCoherent := fun σ τ' hs => by
        rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact coh.symCoherent σ τ' (hSyms σ τ' hv)
        · simp [Ω_w, SymState.empty] at hA
      symBCoherent := fun σ τ' hb => by
        exfalso
        rcases hb with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_symB σ τ' hv
        · simp [Ω_w, SymState.empty] at hA
      symBPlainSymCoherent := fun _ _ _ _ _ hg _ => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg
      symBInnerCoherent := fun _ _ _ hg => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg
      pinCoherent := fun ℓ snap _ _ _ _ ⟨h, hr⟩ _ => by
        exfalso; cases h with
        | localHole x _ => simp [SymHole.read?, Ω_w, SymState.getLocal?, SymState.empty] at hr
        | anonHole u C =>
          simp only [SymHole.read?] at hr
          cases hu : Ω_w.getAnon? u with
          | none => rw [hu] at hr; cases hr
          | some v' =>
            rw [hu] at hr; obtain rfl := han_only u v' hu
            have hc := containsLoan_plug C (.loanShr ℓ snap) ℓ
            rw [← SymValCtx.extract?_eq_some_iff.mp hr, hno_loan ℓ] at hc
            simp [SymVal.containsLoan] at hc
      sglobCoherent := coh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b _ hs => by
        exfalso
        rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_shr ℓ ty_b hv
        · simp [Ω_w, SymState.empty] at hA
      resLoanSnapEval := fun ℓ ty_b _ hr => by
        exfalso
        rcases hr with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_res ℓ ty_b hv }
  have heval_w : EvalSymVal krate opaqueAdts ctx sglobSig Ω_w env_exec.vals v τ a_l1 :=
    oss_EvalSymVal_plain_irrel hpl heval
  have hSyms_w : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω_w σ₀ τ₀ := fun σ₀ τ₀ hs =>
    Or.inr (Or.inl ⟨0, v, by simp [Ω_w, SymState.getAnon?], hs⟩)
  refine (OwnValLoanFrac_congr_ctx (Γ_symB₁ := Γ_symB) (Γ_symB₂ := SymBValEnv.empty) env γt
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ hs => by rw [hno_symB_cb σ] at hs; cases hs)
    (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)).mp.trans ?_
  exact OwnValLoanFrac_evalSymVal_to_hiOwnRel opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω_w Γ
    SymBValEnv.empty S L env_exec γt coh_w hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves
    hEnumResolves heval_w hpl hnbd hSyms_w F v_llbc hres

/-- Discharge a Branch-2 `.borrowMut ℓ w` (`isUnsizedTarget env τ_in = false`, `env.resolve? τ_in = some H`,
    plain `w.isPlain = true`) entry of `AnonValMutPayloads` paired with `OwnValLoanFrac` into
    `LoanMutSlotPayload` + `OwnValShrOnly` (`emp`) + `NestedInnerAddrPins`. -/
theorem AnonValMutPayloads_borrowMut_some_to_loanMutSlotPayload {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (Ω : SymState)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (env_exec : SymExecEnv ctx)
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (placePin : BackSlotKey → List MrPlace) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (w : SymVal) (ρ : RegionVar) (τ_in : SymTy) (v_llbc : LLBCVal)
    {H : HiTyRel T GF Eff pc}
    (hsized : isUnsizedTarget env τ_in = false) (hres : env.resolve? τ_in = some H)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H' : HiTyRel T GF Eff pc)
      (h₁ : env.resolve? τ₁ = some H') (h₂ : env.resolve? τ₂ = some H')
      (a₁ : ctx.carrier τ₁) (b : H'.HiTy),
      bridge.rel τ₁ H' h₁ a₁ b → bridge.rel τ₂ H' h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    (hTupResolves : ∀ elems H', elems ≠ [] → env.resolve? (.tuple elems) = some H' →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H' = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs)
    (hStructResolves : ∀ id rs ts cs trs fieldTys H',
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H' →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
        ∃ (_iso : HiTyRelIso H' (tupleHiTyRelWithSem fs tupSem br)),
          FieldHiListResolved env fieldTys fs)
    (hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H',
      enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H' →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
        ∃ (_iso : HiTyRelIso H' (enumHiTyRelWithSem vars hne enumSem br)),
          FieldHiListResolved env fieldTys (vars[vidFin]).fields)
    (hpl : w.isPlain = true) (hnbd : boxDerefPtrPlacesInVal w = [])
    (hsym_sub : ∀ s τ₀, symValContainsSymTy s τ₀ w → SymStateContainsEnvSymTy Ω s τ₀)
    (hU : match ovsStripPatternsCore τ_in with | .slice _ => U (L ℓ) = none | _ => True) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
      (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
    ∃ a_in : ctx.carrier τ_in,
      ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in ∧
        SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
      OwnValShrOnly env L Γ_symB S γt F.atInner w τ_in ∗
      NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in := by
  iintro Hanon Hfrac
  icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ w ρ τ_in v_llbc hsized).mp $$ Hfrac with
    ⟨%v_in, %hv_eq, Hfrac_in⟩
  subst hv_eq
  rw [AnonValMutPayloads.eq_def]; dsimp only
  simp only [hsized, Bool.false_eq_true, ↓reduceIte, hres]
  icases Hanon with ⟨%a_in, %p_loc, %⟨hev, hbr⟩, #Haddr, Hpl, Hpins⟩
  icases (oss_OwnValLoanFrac_evalSymVal_plain_to_hiOwnRel env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
      env_exec vals_symB extShrLoans γt coh hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves
      hEnumResolves hev hpl hnbd hsym_sub F.atInner v_in hres) $$ Hfrac_in with
    ⟨%a_hi, %hrel_hi, Hown⟩
  iexists a_in
  isplitr; · ipureintro; exact ⟨hev, hbr⟩
  isplitl [Hpl Hown]
  · iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ τ_in a_in hres a_hi hrel_hi hU)
    iapply (hiLoanMutTok_of_ownHiPlace H γt (L ℓ) p_loc a_hi v_in) $$ Haddr [Hpl Hown]
    unfold HiTyRel.ownHiPlace; iframe Hown Hpl
  · isplitr [Hpins]
    · iapply (oss_OwnValShrOnly_eq_emp_of_isPlain env L Γ_symB S γt F.atInner w τ_in hpl); itrivial
    · iexact Hpins

/-- Discharge a Branch-3 `.borrowMut ℓ w` (`isUnsizedTarget env τ_in = false`, `env.resolve? τ_in = none`)
    entry of `AnonValMutPayloads` paired with `OwnValLoanFrac` into `LoanMutSlotPayload` + `OwnValShrOnly`
    + `NestedInnerAddrPins` under `SymEnvCoherence` (no `AdtCodecBridgeCoh` required). -/
theorem AnonValMutPayloads_borrowMut_none_to_loanMutSlotPayload {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (Ω : SymState)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (env_exec : SymExecEnv ctx)
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (placePin : BackSlotKey → List MrPlace) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (w : SymVal) (ρ : RegionVar) (τ_in : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env τ_in = false) (hnone : env.resolve? τ_in = none)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hsym_sub : ∀ s τ₀, symValContainsSymTy s τ₀ w → SymStateContainsEnvSymTy Ω s τ₀)
    (hsymB_sub : ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → SymStateContainsEnvSymBTy Ω σ₀ τ_b ∧ Ω.containsSymB σ₀)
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
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
      OwnValShrOnly env L Γ_symB S γt F.atInner w τ_in ∗
      NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in := by
  iintro Hanon Hfrac
  icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ w ρ τ_in v_llbc hsized).mp $$ Hfrac with
    ⟨%v_in, %hv_eq, Hfrac_in⟩
  subst hv_eq
  rw [AnonValMutPayloads.eq_def]; dsimp only
  simp only [hsized, Bool.false_eq_true, ↓reduceIte, hnone]
  icases Hanon with ⟨%a_in, %⟨hev, hbr⟩, Hw, Hpins⟩
  iexists a_in
  isplitr; · ipureintro; exact ⟨hev, hbr⟩
  let vals_symB' := ossEmptyGhostVals opaqueAdts ctx sglobSig Ω extShrLoans vals_symB
  have hpre : (∀ ℓ₀, w.containsLoan ℓ₀ = true → L ℓ₀ = L ℓ₀) ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ w → OssSymBindingCoherent env ctx bridge Γ env_exec.vals s τ₀) ∧
      (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → Γ_symB.get? σ₀ = some e₀ →
        e₀.origTy = τ_b ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent env ctx bridge Γ vals_symB' s τ₀) ∧
        ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env_exec.vals σ₀ τ_b = some a_b ∧
          EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
      vals_symB'.StatTypeUniq := by
    refine ⟨fun _ _ => rfl, fun s τ₀ hs => coh.symCoherent s τ₀ (hsym_sub s τ₀ hs),
      fun σ₀ τ_b e₀ hb hg => ?_,
      ossEmptyGhostVals_statTypeUniq opaqueAdts ctx sglobSig Ω extShrLoans vals_symB⟩
    rcases coh.symBCoherent σ₀ τ_b (hsymB_sub σ₀ τ_b hb).1 with
      ⟨e', a_l1, heq, hg', horig, hev_b, heval⟩ |
      ⟨el, _, _, _, _, _, rfl, _, _, _, _, _, _, _⟩
    · rw [hg] at hg'; cases hg'
      rcases horig with rfl
      simp only [cast_eq] at heval
      obtain ⟨extShr, heval'⟩ := oss_evalSymVal_to_empty_ghost_vals extShrLoans heval e₀.noLoans
        (hno_res σ₀ e₀.origTy e₀ hb hg) hshr_det hdisj_stat
      exact ⟨rfl, fun s τ₀ hs => coh.symBPlainSymCoherent σ₀ e₀ s τ₀ (hsymB_sub σ₀ _ hb).2 hg (Or.inl hs),
        a_l1, extShr, hev_b, heval'⟩
    · exact False.elim (hno_slice_symB σ₀ el hb)
  icases Hw $$ %L %Γ %Γ_symB %S %vals_symB' %F.atInner %hpre Hfrac_in with ⟨Hpay, Hshr⟩
  iframe Hpay Hshr Hpins

end AnonMutPayloadsSection

/-! ## Section 4: `M50` / `M51` Relay Bridges & Silent Kernel Sanity Canaries -/

section RelayBridgesAndCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Trivial `hrelay_outer` discharge whenever `vo` emits zero `.projBorrows`/`.borrowMut` keys. -/
theorem hrelay_outer_of_outKeys_nil {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (outerEs : List AbsProjEntry) (m_out : SlotValMap ctx)
    (hnil : outerEs.flatMap absOutKeysOfEntry = []) :
    iprop(emp) ⊢@{IProp GF} |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry) m_out := by
  rw [hnil, WireSlotBag_nil]; iintro _; imodintro; itrivial

/-- Leaf relay step for `.borrowMut ℓ_in (.ignored ty')` in `M50`'s `hrelay`. -/
theorem m50_relay_leaf_borrowMut {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) (ticket : MrPlace → IProp GF)
    (ℓ_in : LLBC.Loan) (p_in : MrPlace) (ty' τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    {H_U : HiTyRel T GF Eff pc} (hnb : ty'.hasBorrows = false) (hres : env.resolve? ty' = some H_U)
    (he : τ_slot.eraseSlotTy = ty'.eraseSlotTy)
    (hU : match ovsStripPatternsCore ty' with | .slice _ => U (L ℓ_in) = none | _ => True)
    (m_post : SlotValMap ctx) (hm_get : m_post.getTyped? (.loan ℓ_in) ty' = some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot))
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty' (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)) (ℓ_outer : LLBC.Loan := 0) :
    ((L ℓ_in) ↦addr p_in) -∗ OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket (some p_in) ticket ty' τ_slot a_slot ℓ_outer -∗
      SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ_in) ty' m_post := by
  iintro #Haddr Hleaf; ihave Hpay := OwnWireLeafRes_to_LoanMutSlotPayload_borrowFree env ctx bridge opaqueSpec L γt slotRes U shrPool subTicket ticket ℓ_in p_in ty' τ_slot a_slot hnb hres he hU ℓ_outer $$ Haddr Hleaf
  unfold SlotResEntry; iexists (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot); isplitr; · { ipureintro; exact ⟨hm_get, hrel_a⟩ }; iexact Hpay

/-! ### Silent Kernel Sanity Canaries (`private example`) -/

private example (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := oss_eraseSlotTy_idem t
private example (krate : Crate) (r : RegionVar) (elem : SymTy) : wireLeafCount krate r 1 (.array (.ref r elem .Mut) 4) = 4 := by
  unfold wireLeafCount; dsimp only; unfold wireLeafCount; simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_one]
private example (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      OwnValShrOnly env L Γ_symB S γt F v_sym τ :=
  OwnValLoanFrac_to_OwnValShrOnly env L Γ Γ_symB S γt F v_sym τ v_llbc
private example {krate : Crate} {fd : FunDecl} (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx) (anonTy? : LLBC.Unnamed → Option SymTy)
    (placePin : BackSlotKey → List MrPlace) (env_exec : SymExecEnv ctx) (u : LLBC.Unnamed) (t_u : TyApp) (v_sym : SymVal) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin SymState.empty env_exec (fun _ => some t_u) u v_sym = iprop(emp) :=
  AnonMutSlot_eq_emp_of_anonApp_some env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin SymState.empty env_exec rfl v_sym

end RelayBridgesAndCanaries

end Aeneas.IrisWP
