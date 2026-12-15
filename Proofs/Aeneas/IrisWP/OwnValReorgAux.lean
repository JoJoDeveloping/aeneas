/-
  Wave-3B Reorganization Helper Companion (`Aeneas.IrisWP.OwnValReorgAux`, `M47c` Pre-Pass).

  Imports `OwnValReorgAuxCore` (re-exporting Sections 1–3a) and supplies:
  - **Section 3b (`EvalSymVal` -> `HiTyRel`)**: `OwnValLoanFrac_evalSymVal_to_hiOwnRel` and
      Phase-2 `OwnValLoanFrac_evalSymVal_symB_to_hiOwnRel` (covering `symB`, `symBSliceAsArray`,
      and `pattern` with zero `e.origTy = τ` or `hnoSliceCoerce` premises).
  - **Section 4**: Silent surface sanity canaries (`0` banned tokens, `0` `sorry`).
-/
import Proofs.Aeneas.IrisWP.OwnValReorgAuxCore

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

section UnsizedEndAndEvalSymVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem ovr_cast_uScalar_val {b₁ b₂ : Nat} {uty : MiniRust.LLBC.UIntTy}
    (h : b₁ = b₂) (u : _root_.Aeneas.Std.UScalar b₁ uty) :
    (cast (congrArg (fun b => _root_.Aeneas.Std.UScalar b uty) h) u).val = u.val := by
  subst h; rfl

private theorem ovr_cast_iScalar_val {b₁ b₂ : Nat} {ity : MiniRust.LLBC.IntTy}
    (h : b₁ = b₂) (i : _root_.Aeneas.Std.IScalar b₁ ity) :
    (cast (congrArg (fun b => _root_.Aeneas.Std.IScalar b ity) h) i).val = i.val := by
  subst h; rfl

private theorem ovr_resolve_array_ty {env : HiTypeEnv T GF Eff pc} {el : SymTy} {n : Nat}
    {H : HiTyRel T GF Eff pc} (hr : env.resolve? (.array el n) = some H) :
    ∃ el_r, H.semInterp.resolvedTy.ty = .Array el_r (Int.ofNat n) := by
  dsimp only [HiTypeEnv.resolve?] at hr
  rw [resolveSymHiTyRel?_array] at hr
  split at hr
  · cases hr
  · split at hr
    · split at hr
      · simp only [Option.some.injEq] at hr; subst hr; exact ⟨_, rfl⟩
      · cases hr
    · cases hr

private theorem ovr_resolve_slice_ty {env : HiTypeEnv T GF Eff pc} {el : SymTy}
    {H : HiTyRel T GF Eff pc} (hr : env.resolve? (.slice el) = some H) :
    ∃ el_r, H.semInterp.resolvedTy.ty = .Slice el_r := by
  dsimp only [HiTypeEnv.resolve?] at hr
  rw [resolveSymHiTyRel?_slice] at hr
  cases h0 : resolveSymHiTyRel? env el with
  | none => simp [h0] at hr
  | some H_el =>
    simp only [h0] at hr
    split at hr
    · simp only [Option.some.injEq] at hr; subst hr; exact ⟨H_el.semInterp.resolvedTy.ty, rfl⟩
    · cases hr

private abbrev OvrSymBindingCoh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (Γ : SymValTypedEnv T GF Eff pc) (vals : SymValEnv ctx)
    (σ : SymId) (τ' : SymTy) : Prop :=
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

private theorem ovr_evalSymVal_sym_aux {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc)
    (vals : SymValEnv ctx) (γt : LLBCThreadId)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
      (a₁ : ctx.carrier τ₁) (b : H.HiTy),
      bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v τ a_l1) :
    ∀ (σ : SymId) (τ_b : SymTy), v = .sym σ τ_b →
      OvrSymBindingCoh env ctx bridge Γ vals σ τ_b →
      ∀ (b : SymValBinding T GF Eff pc) (v_llbc : LLBCVal)
        (H_τ : HiTyRel T GF Eff pc) (hres_τ : env.resolve? τ = some H_τ),
        Γ.get? σ = some b →
        b.H.semInterp.resolvedTy.ty = H_τ.semInterp.resolvedTy.ty →
        b.H.ownRel γt b.val v_llbc ⊢@{IProp GF}
          ∃ a_hi : H_τ.HiTy, ⌜bridge.rel τ H_τ hres_τ a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc := by
  refine
    @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω vals
      (fun v τ a_l1 _ =>
        ∀ (σ : SymId) (τ_b : SymTy), v = .sym σ τ_b →
          OvrSymBindingCoh env ctx bridge Γ vals σ τ_b →
          ∀ (b : SymValBinding T GF Eff pc) (v_llbc : LLBCVal)
            (H_τ : HiTyRel T GF Eff pc) (hres_τ : env.resolve? τ = some H_τ),
            Γ.get? σ = some b →
            b.H.semInterp.resolvedTy.ty = H_τ.semInterp.resolvedTy.ty →
            b.H.ownRel γt b.val v_llbc ⊢@{IProp GF}
              ∃ a_hi : H_τ.HiTy, ⌜bridge.rel τ H_τ hres_τ a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      v τ a_l1 heval
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `sym`
    intro σ₀ τ' τ₀ a' hget heqTy heq_car σ τ_b hv
    obtain ⟨rfl, rfl⟩ := SymVal.sym.inj hv
    intro hc b v_llbc H_τ hres_τ hgb hty_eq
    rcases hc with
      ⟨H', hres', a_hi', a_l1', hb', hget', hrel'⟩ |
      ⟨elemTy', len, H_arr, hres_arr, _, _, _, hτ', hb_arr, _, _, _, _, _⟩
    · obtain ⟨b', hgb', rfl, rfl⟩ := hb'
      rw [hgb] at hgb'; cases hgb'
      rw [hget] at hget'; cases hget'
      have hHeq : b.H = H_τ := by
        have h1 := hEraseRes heqTy
        dsimp only [HiTypeEnv.resolve?] at hres' hres_τ
        change resolveSymHiTyRel? env τ' = resolveSymHiTyRel? env τ₀ at h1
        rw [hres', hres_τ] at h1; exact Option.some.inj h1
      subst hHeq
      iintro Hown
      iexists b.val
      isplitr
      · ipureintro; exact hEraseCoh heqTy heq_car b.H hres' hres_τ a' b.val hrel'
      · iexact Hown
    · subst hτ'
      obtain ⟨b', hgb', hH', rfl⟩ := hb_arr
      rw [hgb] at hgb'; cases hgb'
      obtain ⟨_, ha⟩ := ovr_resolve_array_ty hres_arr
      rw [← hH'] at ha
      have hty_sl : ∃ el_r, H_τ.semInterp.resolvedTy.ty = .Slice el_r := by
        have hslice_eq : (SymTy.slice elemTy').eraseAllRegions = τ₀.eraseAllRegions :=
          (eqUpToErasedRegions_iff _ _).mp heqTy
        cases hτ_eq : τ₀ <;> rw [hτ_eq] at hslice_eq <;>
          simp only [SymTy.eraseAllRegions, SymTy.substRegion] at hslice_eq <;> try cases hslice_eq
        rw [hτ_eq] at hres_τ
        exact ovr_resolve_slice_ty hres_τ
      obtain ⟨_, hs⟩ := hty_sl
      rw [hty_eq, hs] at ha; cases ha
  · intros; contradiction
  · -- `symSliceAsArray`
    intro σ₀ elemTy' elemTy len a' hget heqTy heq_car σ τ_b hv
    obtain ⟨rfl, rfl⟩ := SymVal.sym.inj hv
    intro hc b v_llbc H_τ hres_τ hgb hty_eq
    rcases hc with
      ⟨H_sl, hres_sl, _, _, hb_sl, _, _⟩ |
      ⟨elemTy₁, len₁, H₁, hres₁, _, _, a_arr, hτ_eq, hb₁, _, hget_arr, _, _, hrel₁⟩
    · obtain ⟨b', hgb', hH', rfl⟩ := hb_sl
      rw [hgb] at hgb'; cases hgb'
      obtain ⟨_, hs⟩ := ovr_resolve_slice_ty hres_sl
      rw [← hH'] at hs
      obtain ⟨_, ha⟩ := ovr_resolve_array_ty hres_τ
      rw [hty_eq, ha] at hs; cases hs
    · cases hτ_eq
      obtain ⟨b', hgb', hH', rfl⟩ := hb₁
      rw [hgb] at hgb'; cases hgb'
      have hlen_eq : len₁ = len := by
        obtain ⟨_, h1⟩ := ovr_resolve_array_ty hres₁
        rw [← hH'] at h1
        obtain ⟨_, h2⟩ := ovr_resolve_array_ty hres_τ
        rw [hty_eq, h2] at h1
        exact Int.ofNat.inj (MiniRust.Ty.Array.inj h1).2.symm
      subst hlen_eq
      have ha_eq : a' = a_arr := by rw [hget] at hget_arr; exact Option.some.inj hget_arr
      subst a_arr
      obtain rfl := hH'.symm
      have heqArr : (SymTy.array elemTy' len₁).eqUpToErasedRegions (.array elemTy len₁) = true := by
        simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq]
        congr 1; exact (eqUpToErasedRegions_iff _ _).mp heqTy
      have hHeq : b.H = H_τ := by
        have h1 := hEraseRes heqArr
        dsimp only [HiTypeEnv.resolve?] at hres₁ hres_τ
        change resolveSymHiTyRel? env (.array elemTy' len₁) = resolveSymHiTyRel? env (.array elemTy len₁) at h1
        rw [hres₁, hres_τ] at h1; exact Option.some.inj h1
      subst hHeq
      iintro Hown
      iexists b.val
      isplitr
      · ipureintro; exact hEraseCoh heqArr heq_car b.H hres₁ hres_τ a' b.val hrel₁
      · iexact Hown
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `pattern`
    intro v₀ base pat a₀ hbase heq_pat ih σ τ_b hv hc b v_llbc H_τ hres_τ hgb hty_eq
    have hres0 := hres_τ
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_pattern] at hres0
    cases hb : resolveSymHiTyRel? env base with
    | none => rw [hb] at hres0; cases hres0
    | some H_base =>
      have hpty := hPatternTy base pat H_base H_τ hb hres_τ
      refine (ih σ τ_b hv hc b v_llbc H_base hb hgb (hty_eq.trans hpty)).trans ?_
      iintro ⟨%b_base, %hrel_base, Hown_base⟩
      have hcast_eq : cast heq_pat a₀ = cast (ctx.carrier_pattern base pat).symm a₀ := rfl
      rw [hcast_eq]
      iapply (adtCoh.pattern_pack_rel γt base pat H_base H_τ hb hres_τ a₀ b_base v_llbc hrel_base)
      iexact Hown_base
  · intros; contradiction
  · intros; contradiction
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

private theorem ovr_ownValLoanFrac_evalSymVal_rec {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (vals : SymValEnv ctx) (γt : LLBCThreadId)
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
          FieldHiListResolved env fieldTys (vars[vidFin]).fields) :
    ∀ {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v τ a_l1 →
      v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
    (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → OvrSymBindingCoh env ctx bridge Γ vals σ₀ τ₀) →
    ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) (H : HiTyRel T GF Eff pc)
      (hres : env.resolve? τ = some H),
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc := by
  intro v τ a_l1 heval
  refine
    @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω vals
      (fun v τ a_l1 _ =>
        v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
        (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → OvrSymBindingCoh env ctx bridge Γ vals σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) (H : HiTyRel T GF Eff pc)
          (hres : env.resolve? τ = some H),
          OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
            ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc)
      (fun es elemTy elems' _ =>
        (∀ e ∈ es, e.isPlain = true ∧ boxDerefPtrPlacesInVal e = []) →
        (∀ e ∈ es, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ e → OvrSymBindingCoh env ctx bridge Γ vals σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (k : Nat) (vs : List LLBCVal) (H_el : HiTyRel T GF Eff pc)
          (hres_el : env.resolve? elemTy = some H_el),
          OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length elemTy) vs ⊢@{IProp GF}
            ∃ xs_hi : List H_el.HiTy,
              ⌜elems'.length = es.length ∧ List.Forall₂ (bridge.rel elemTy H_el hres_el) elems' xs_hi⌝ ∗
              ([∗list] a_i; v_i ∈ xs_hi; vs, H_el.ownRel γt a_i v_i))
      (fun vs τs tup _ =>
        (∀ v ∈ vs, v.isPlain = true ∧ boxDerefPtrPlacesInVal v = []) →
        (∀ v ∈ vs, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → OvrSymBindingCoh env ctx bridge Γ vals σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (k : Nat) (v_llbc_s : List LLBCVal)
          (fs : FieldHiList T GF Eff pc) (hres_fs : FieldHiListResolved env τs fs),
          OwnValLoanFracList env L Γ Γ_symB S γt F k vs τs v_llbc_s ⊢@{IProp GF}
            ∃ b_hi : fs.HiTy,
              ⌜FieldHiListCarrierRel env ctx bridge.rel τs fs hres_fs tup b_hi⌝ ∗
              fs.ownRelList γt b_hi v_llbc_s)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      v τ a_l1 heval
  · -- `bool`
    intro b _ _ _ F v_llbc H hres
    have hHeq : H = boolHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_bool] at hres; cases hres; rfl
    subst hHeq
    refine (OwnValLoanFrac_bool_iff env L Γ Γ_symB S γt F b v_llbc).1.trans ?_
    iintro %hv; subst hv; iexists b
    isplitr
    · ipureintro; exact (bridge.rel_bool hres (cast ctx.carrier_bool.symm b) b).mpr (by simp)
    · rw [boolHiTyRel_ownRel]; ipureintro; rfl
  · -- `uint`
    intro uty n u hu _ _ _ F v_llbc H hres
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_uint] at hres0
    unfold resolveUScalarHiTyRel? at hres0; dsimp only at hres0
    split at hres0 <;> try cases hres0
    rename_i hsz
    split at hres0 <;> try cases hres0
    rename_i al hal
    let u_hi : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty :=
      cast (congrArg (fun b => _root_.Aeneas.Std.UScalar b uty) bridge.hptr64.symm) u
    have hval_eq : u_hi.val = n :=
      (ovr_cast_uScalar_val bridge.hptr64.symm u).trans (_root_.Aeneas.Std.UScalar.ofInt?_val hu)
    refine (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F (.Unsigned uty) (.Unsigned uty) n v_llbc).1.trans ?_
    iintro ⟨_, %hv⟩; subst hv
    iexists u_hi
    isplitr
    · ipureintro
      exact (bridge.rel_uint uty al hsz hal hres (cast (ctx.carrier_uint uty).symm u) u_hi).mpr
        (by simp; exact (_root_.Aeneas.Std.UScalar.ofInt?_val hu).trans hval_eq.symm)
    · rw [uScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int hval_eq.symm
  · -- `sint`
    intro ity n i hi _ _ _ F v_llbc H hres
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_int] at hres0
    unfold resolveIScalarHiTyRel? at hres0; dsimp only at hres0
    split at hres0 <;> try cases hres0
    rename_i hsz
    split at hres0 <;> try cases hres0
    rename_i al hal
    let i_hi : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity :=
      cast (congrArg (fun b => _root_.Aeneas.Std.IScalar b ity) bridge.hptr64.symm) i
    have hval_eq : i_hi.val = n :=
      (ovr_cast_iScalar_val bridge.hptr64.symm i).trans (_root_.Aeneas.Std.IScalar.ofInt?_val hi)
    refine (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F (.Signed ity) (.Signed ity) n v_llbc).1.trans ?_
    iintro ⟨_, %hv⟩; subst hv
    iexists i_hi
    isplitr
    · ipureintro
      exact (bridge.rel_sint ity al hsz hal hres (cast (ctx.carrier_int ity).symm i) i_hi).mpr
        (by simp; exact (_root_.Aeneas.Std.IScalar.ofInt?_val hi).trans hval_eq.symm)
    · rw [iScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int hval_eq.symm
  · -- `char`
    intro c _ _ _ F v_llbc H hres
    have hHeq : H = charHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_char] at hres; cases hres; rfl
    subst hHeq
    refine (OwnValLoanFrac_char_iff env L Γ Γ_symB S γt F c v_llbc).1.trans ?_
    iintro %hv; subst hv; iexists c
    isplitr
    · ipureintro; exact (bridge.rel_char hres (cast ctx.carrier_char.symm c) c).mpr (by simp)
    · rw [charHiTyRel_ownRel]; ipureintro; rfl
  · -- `fnDef`
    intro fp fp' rs hfp heq _ _ _ F v_llbc H hres
    have hHeq : H = fnDefHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_fnDef] at hres; cases hres; rfl
    subst hHeq
    refine (OwnValLoanFrac_fnDef_iff env L Γ Γ_symB S γt F fp fp' rs v_llbc).1.trans ?_
    iintro %hv; subst hv; iexists ()
    isplitr
    · ipureintro; exact (bridge.rel_fnDef fp' rs hres (cast heq.symm ()) ()).mpr trivial
    · rw [fnDefHiTyRel_ownRel]; ipureintro; rfl
  · -- `boxDerefPtr`
    intro bp _ _ _ _ _ _ hnbd; simp [boxDerefPtrPlacesInVal] at hnbd
  · -- `sym`
    intro σ τ' τ a' hget heqTy heq_car _ _ hSyms F v_llbc H hres
    refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ τ' τ v_llbc hres).1.trans ?_
    iintro ⟨%a_hi, %hb, Hown⟩
    obtain ⟨b, hgb, rfl, rfl⟩ := hb
    iapply (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglobSig Ω Γ
      vals γt hEraseRes hEraseCoh hPatternTy (.sym hget heqTy heq_car) σ τ' rfl
      (hSyms σ τ' .sym) b v_llbc b.H hres hgb rfl)
    iexact Hown
  · -- `symB`
    intro _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `symSliceAsArray`
    intro σ elemTy' elemTy len a' hget heqTy heq_car _ _ hSyms F v_llbc H hres
    refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ (.slice elemTy')
      (.array elemTy len) v_llbc hres).1.trans ?_
    iintro ⟨%a_hi, %hb, Hown⟩
    obtain ⟨b, hgb, rfl, rfl⟩ := hb
    iapply (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglobSig Ω Γ
      vals γt hEraseRes hEraseCoh hPatternTy (.symSliceAsArray hget heqTy heq_car) σ
      (.slice elemTy') rfl (hSyms σ (.slice elemTy') .sym) b v_llbc b.H hres hgb rfl)
    iexact Hown
  · -- `symBSliceAsArray`
    intro _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `box`
    intro inner innerTy a hinner ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain] at hpl
    simp only [boxDerefPtrPlacesInVal] at hnbd
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_box] at hres0
    cases h_in : resolveSymHiTyRel? env innerTy with
    | none => rw [h_in] at hres0; cases hres0
    | some H_in =>
      rw [h_in] at hres0; dsimp only at hres0
      split at hres0 <;> cases hres0
      rename_i hsz
      cases v_llbc with
      | box p_heap inner_v =>
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
        refine (ih hpl hnbd (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.box h)) F.atInner inner_v H_in h_in).trans ?_
        iintro ⟨%a_hi, %hrel_in, Hown_in⟩
        iexists a_hi
        isplitr
        · ipureintro
          have hca : cast (ctx.carrier_box innerTy) (cast (ctx.carrier_box innerTy).symm a) = a := by simp
          exact (bridge.rel_box innerTy H_in hsz h_in hres (cast (ctx.carrier_box innerTy).symm a) a_hi).mpr
            (by rw [hca]; exact hrel_in)
        · dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]; iexact Hown_in
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `borrowMut`
    intro _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowShrLocal`
    intro _ _ _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowRes`
    intro _ _ _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowShrStatic`
    intro _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowShrDynStatic`
    intro _ _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `loanShr`
    intro _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `array`
    intro elemTy elemTy' es len elems' heqTy hlen helems ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.array elemTy es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_array] at hres0
    cases h_el : resolveSymHiTyRel? env elemTy' with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> try cases hres0
      rename_i elemSz elemAl helay
      split at hres0 <;> cases hres0
      rename_i hwf_arr
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        icases (ih (fun e he => ⟨hpl ⟨e, he⟩, hnbd_mem e he⟩)
            (fun e he σ₀ τ₀ hs => hSyms σ₀ τ₀ (.array he hs)) F 0 vs H_el h_el) $$ Hlist with
          ⟨%xs_hi, %⟨hl1, hfa⟩, Hbig⟩
        have hlen_xs : xs_hi.length = len := by have hl2 := hfa.length_eq; omega
        iexists ⟨xs_hi, hlen_xs⟩
        isplitr
        · ipureintro
          exact (bridge.rel_array elemTy' len H_el elemSz elemAl helay hwf_arr h_el hres
            (cast (ctx.carrier_array elemTy' len).symm elems') ⟨xs_hi, hlen_xs⟩).mpr (by simpa using hfa)
        · unfold arrayHiTyRel arrayHiTyRelWithSem; dsimp only
          iapply (ovr_bigSepL2_to_arrayOwnRelList xs_hi vs); iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `slice`
    intro elemTy elemTy' es elems' heqTy helems ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.slice elemTy es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_slice] at hres0
    cases h_el : resolveSymHiTyRel? env elemTy' with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> cases hres0
      rename_i hsz
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (ih (fun e he => ⟨hpl ⟨e, he⟩, hnbd_mem e he⟩)
            (fun e he σ₀ τ₀ hs => hSyms σ₀ τ₀ (.slice he hs)) F 0 vs H_el h_el) $$ Hlist with
          ⟨%xs_hi, %⟨_, hfa⟩, Hbig⟩
        iexists xs_hi
        isplitr
        · ipureintro
          exact (bridge.rel_slice elemTy' H_el hsz h_el hres
            (cast (ctx.carrier_slice elemTy').symm elems') xs_hi).mpr (by simpa using hfa)
        · dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]; iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `arrayAsSlice`
    intro _ _ _ _ _ _ _ _ _ _ F v_llbc _ _
    cases v_llbc <;> (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf)
  · -- `sliceAsArray`
    intro elemTy elemTy' es len elems' heqTy hlen helems ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.slice elemTy es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_array] at hres0
    cases h_el : resolveSymHiTyRel? env elemTy' with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> try cases hres0
      rename_i elemSz elemAl helay
      split at hres0 <;> cases hres0
      rename_i hwf_arr
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        icases (ih (fun e he => ⟨hpl ⟨e, he⟩, hnbd_mem e he⟩)
            (fun e he σ₀ τ₀ hs => hSyms σ₀ τ₀ (.slice he hs)) F 0 vs H_el h_el) $$ Hlist with
          ⟨%xs_hi, %⟨hl1, hfa⟩, Hbig⟩
        have hlen_xs : xs_hi.length = len := by have hl2 := hfa.length_eq; omega
        iexists ⟨xs_hi, hlen_xs⟩
        isplitr
        · ipureintro
          exact (bridge.rel_array elemTy' len H_el elemSz elemAl helay hwf_arr h_el hres
            (cast (ctx.carrier_array elemTy' len).symm elems') ⟨xs_hi, hlen_xs⟩).mpr (by simpa using hfa)
        · unfold arrayHiTyRel arrayHiTyRelWithSem; dsimp only
          iapply (ovr_bigSepL2_to_arrayOwnRelList xs_hi vs); iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `tuple`
    intro vs τs tup a_tup htup heq ha ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ v ∈ vs, boxDerefPtrPlacesInVal v = [] := fun v hv => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.tuple vs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨v, hv⟩ (List.mem_attach _ _)
    cases τs with
    | nil =>
      have hHeq : H = unitHiTyRel pc := by
        dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_unit] at hres; cases hres; rfl
      subst hHeq
      cases vs with
      | cons _ _ => cases htup
      | nil =>
        refine (OwnValLoanFrac_unit_ownRel env L Γ Γ_symB S γt F v_llbc).trans ?_
        iintro Hown
        iexists ()
        isplitr
        · ipureintro; exact (bridge.rel_unit hres a_tup ()).mpr trivial
        · iexact Hown
    | cons t₀ ts₀ =>
      obtain ⟨fs, tupSem, br, rfl, hres_fs⟩ := hTupResolves (t₀ :: ts₀) H (by simp) hres
      cases v_llbc with
      | tuple v_llbc_s =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F vs (t₀ :: ts₀) v_llbc_s).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (ih (fun v hv => ⟨hpl ⟨v, hv⟩, hnbd_mem v hv⟩)
            (fun v hv σ₀ τ₀ hs => hSyms σ₀ τ₀ (.tuple hv hs)) F 0 v_llbc_s fs hres_fs) $$ Hlist with
          ⟨%b_hi, %hrel_fs, Hown_fs⟩
        iexists b_hi
        isplitr
        · ipureintro
          apply adtCoh.tuple_pack_rel (t₀ :: ts₀) fs tupSem br hres_fs hres a_tup b_hi
          rw [ha]; simpa using hrel_fs
        · dsimp only [tupleHiTyRelWithSem]; iexact Hown_fs
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `pattern`
    intro v base pat a hbase heq_pat ih hpl hnbd hSyms F v_llbc H hres
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_pattern] at hres0
    cases hb : resolveSymHiTyRel? env base with
    | none => rw [hb] at hres0; cases hres0
    | some H_base =>
      by_cases hsym : ∃ σ τ_b, v = .sym σ τ_b
      · rcases hsym with ⟨σ, τ_b, rfl⟩
        refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ τ_b
          (.pattern base pat) v_llbc hres).1.trans ?_
        iintro ⟨%a_hi, %hbinds, Hown⟩
        obtain ⟨b, hgb, rfl, rfl⟩ := hbinds
        iapply (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglobSig Ω Γ
          vals γt hEraseRes hEraseCoh hPatternTy (.pattern hbase heq_pat) σ τ_b rfl
          (hSyms σ τ_b .sym) b v_llbc b.H hres hgb rfl)
        iexact Hown
      · have hnot : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧
            v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap := by
          intro t ℓ σ snap
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hv <;> subst hv
          · simp [SymVal.isPlain] at hpl
          · simp [SymVal.isPlain] at hpl
          · simp [SymVal.isPlain] at hpl
          · exact hsym ⟨σ, t, rfl⟩
          · simp [SymVal.isPlain] at hpl
          · simp [SymVal.isPlain] at hpl
        refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v base pat v_llbc hnot).1.trans ?_
        refine (ih hpl hnbd hSyms F v_llbc H_base hb).trans ?_
        iintro ⟨%b_base, %hrel_base, Hown_base⟩
        have hcast_eq : cast heq_pat a = cast (ctx.carrier_pattern base pat).symm a := rfl
        rw [hcast_eq]
        iapply (adtCoh.pattern_pack_rel γt base pat H_base H hb hres a b_base v_llbc hrel_base)
        iexact Hown_base
  · -- `structAdt`
    intro id rs ts cs trs vs fieldTys tup a_adt hfields htup hpack ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ v ∈ vs, boxDerefPtrPlacesInVal v = [] := fun v hv => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.tuple vs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨v, hv⟩ (List.mem_attach _ _)
    obtain ⟨fs, tupSem, br, hstruct, iso, hres_fs⟩ := hStructResolves id rs ts cs trs fieldTys H hfields hres
    cases v_llbc with
    | tuple v_llbc_s =>
      refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F vs id rs ts cs trs v_llbc_s hstruct).1.trans ?_
      iintro ⟨_, Hlist⟩
      icases (ih (fun v hv => ⟨hpl ⟨v, hv⟩, hnbd_mem v hv⟩)
          (fun v hv σ₀ τ₀ hs => hSyms σ₀ τ₀ (.tuple hv hs)) F 0 v_llbc_s fs hres_fs) $$ Hlist with
        ⟨%b_hi, %hrel_fs, Hown_fs⟩
      iexists (iso.invFun b_hi)
      isplitr
      · ipureintro
        exact adtCoh.struct_pack_rel id rs ts cs trs fieldTys H fs tupSem br iso hfields hstruct
          hres_fs hres tup a_adt hpack b_hi hrel_fs
      · iapply (iso.ownRel_inv_iff γt b_hi (.tuple v_llbc_s)).mpr
        dsimp only [tupleHiTyRelWithSem]; iexact Hown_fs
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `enumAdt`
    intro id rs ts cs trs vid disc vs vd fieldTys tup a_adt hfields htup hpack ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ v ∈ vs, boxDerefPtrPlacesInVal v = [] := fun v hv => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.variant id vid disc vs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨v, hv⟩ (List.mem_attach _ _)
    obtain ⟨vars, hne_vars, enumSem, br, vidFin, hdisc, henum, iso, hres_fs⟩ :=
      hEnumResolves id vid disc rs ts cs trs vd fieldTys H hfields hres
    cases v_llbc with
    | variant d' v_llbc_s =>
      by_cases hd : disc = d'
      · subst hd
        refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F id vid disc vs rs ts cs trs v_llbc_s henum).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (ih (fun v hv => ⟨hpl ⟨v, hv⟩, hnbd_mem v hv⟩)
            (fun v hv σ₀ τ₀ hs => hSyms σ₀ τ₀ (.variant hv hs)) F 0 v_llbc_s (vars[vidFin]).fields hres_fs) $$ Hlist with
          ⟨%b_hi, %hrel_fs, Hown_fs⟩
        iexists (iso.invFun ⟨vidFin, b_hi⟩)
        isplitr
        · ipureintro
          exact adtCoh.variant_pack_rel id vid disc rs ts cs trs fieldTys H vars hne_vars enumSem br iso vidFin hdisc
            henum hres_fs hres tup a_adt hpack b_hi hrel_fs
        · iapply (iso.ownRel_inv_iff γt ⟨vidFin, b_hi⟩ (.variant disc v_llbc_s)).mpr
          dsimp only [enumHiTyRelWithSem, enumOwnRel]
          rw [show (vars[vidFin].disc == disc) = true from beq_iff_eq.mpr hdisc]
          simp only [↓reduceIte]; iexact Hown_fs
      · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne hd]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `EvalSymValList.nil`
    intro elemTy _ _ F k vs H_el hres_el
    cases vs with
    | nil =>
      refine (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans ?_
      iintro _; iexists []; isplitr; · ipureintro; exact ⟨rfl, .nil⟩
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ =>
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (_ :: _) (by simp)).1.trans ?_
      iintro %hf; cases hf
  · -- `EvalSymValList.cons`
    intro v vs elemTy a_hd as_tl hhd htl ih_hd ih_tl hpl hSyms F k v_llbc_s H_el hres_el
    cases v_llbc_s with
    | nil =>
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (v :: vs) _ [] (by simp)).1.trans ?_
      iintro %hf; cases hf
    | cons v₀ vs₀ =>
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v vs elemTy
        (List.replicate vs.length elemTy) v₀ vs₀).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases (ih_hd (hpl v (.head _)).1 (hpl v (.head _)).2
        (fun σ₀ τ₀ h => hSyms v (.head _) σ₀ τ₀ h) (F.atIdx k) v₀ H_el hres_el) $$ Hhd with
        ⟨%a_hi_hd, %hrel_hd, Hown_hd⟩
      icases (ih_tl (fun g hg => hpl g (.tail _ hg))
        (fun g hg => hSyms g (.tail _ hg)) F (k + 1) vs₀ H_el hres_el) $$ Htl with
        ⟨%xs_tl, %⟨hlen_tl, hfa_tl⟩, Hbig_tl⟩
      iexists (a_hi_hd :: xs_tl)
      isplitr; · ipureintro; exact ⟨by simp [hlen_tl], .cons hrel_hd hfa_tl⟩
      rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hown_hd Hbig_tl
  · -- `EvalSymValTuple.nil`
    intro _ _ F k v_llbc_s fs hres_fs
    cases fs with
    | cons _ _ => cases hres_fs
    | nil =>
      cases v_llbc_s with
      | nil =>
        refine (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans ?_
        iintro _; iexists (); isplitr; · ipureintro; trivial
        dsimp only [FieldHiList.ownRelList]; itrivial
      | cons _ _ =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (_ :: _) (by simp)).1.trans ?_
        iintro %hf; cases hf
  · -- `EvalSymValTuple.single`
    intro v τ a hsingle ih hpl hSyms F k v_llbc_s fs hres_fs
    cases fs with
    | nil => cases hres_fs
    | cons H rest =>
      cases rest with
      | cons _ _ => cases hres_fs.2
      | nil =>
        cases v_llbc_s with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [v] [τ] [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v₀ vs₀ =>
          cases vs₀ with
          | cons _ _ =>
            refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [v] [τ] (v₀ :: _ :: _) (by simp)).1.trans ?_
            iintro %hf; cases hf
          | nil =>
            refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v [] τ [] v₀ []).1.trans ?_
            iintro ⟨Hhd, _⟩
            icases (ih (hpl v (.head _)).1 (hpl v (.head _)).2
              (fun σ₀ τ₀ h => hSyms v (.head _) σ₀ τ₀ h) (F.atIdx k) v₀ H hres_fs.1) $$ Hhd with
              ⟨%a_hi, %hrel_hd, Hown_hd⟩
            iexists (a_hi, ())
            isplitr; · ipureintro; exact hrel_hd
            dsimp only [FieldHiList.ownRelList]; isplitl [Hown_hd]; · iexact Hown_hd
            itrivial
  · -- `EvalSymValTuple.cons`
    intro v₁ v₂ vs τ₁ τ₂ τs a₁ tl hhd htl ih_hd ih_tl hpl hSyms F k v_llbc_s fs hres_fs
    cases fs with
    | nil => cases hres_fs
    | cons H₁ rest =>
      cases rest with
      | nil => cases hres_fs.2
      | cons H₂ rest₂ =>
        cases v_llbc_s with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (v₁ :: v₂ :: vs) (τ₁ :: τ₂ :: τs) [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v₀ vs₀ =>
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v₁ (v₂ :: vs) τ₁ (τ₂ :: τs) v₀ vs₀).1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (ih_hd (hpl v₁ (.head _)).1 (hpl v₁ (.head _)).2
            (fun σ₀ τ₀ h => hSyms v₁ (.head _) σ₀ τ₀ h) (F.atIdx k) v₀ H₁ hres_fs.1) $$ Hhd with
            ⟨%a₁_hi, %hrel_hd, Hown_hd⟩
          icases (ih_tl (fun g hg => hpl g (.tail _ hg))
            (fun g hg => hSyms g (.tail _ hg)) F (k + 1) vs₀ (.cons H₂ rest₂) hres_fs.2) $$ Htl with
            ⟨%a_rest_hi, %hrel_tl, Hown_tl⟩
          iexists (a₁_hi, a_rest_hi)
          isplitr; · ipureintro; exact ⟨hrel_hd, hrel_tl⟩
          dsimp only [FieldHiList.ownRelList]; iframe Hown_hd Hown_tl

/-- Bridge a plain `EvalSymVal` derivation (`v.isPlain = true`, no `.boxDerefPtr`) and
    `OwnValLoanFrac ... F v τ v_llbc` under `SymEnvCoherence` to `(a_hi : H.HiTy)` satisfying
    `bridge.rel τ H hres a_l1 a_hi` and `H.ownRel γt a_hi v_llbc` (`endMutLoanAbs` in `M48`). -/
theorem OwnValLoanFrac_evalSymVal_to_hiOwnRel {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) {vals_symB : SymValEnv ctx} (γt : LLBCThreadId)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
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
      ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc :=
  ovr_ownValLoanFrac_evalSymVal_rec opaqueAdts env ctx bridge adtCoh sglobSig Ω Γ Γ_symB S L
    env_exec.vals γt hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves hEnumResolves
    heval hpl hnbd (fun σ₀ τ₀ h => coh.symCoherent σ₀ τ₀ (hSyms σ₀ τ₀ h)) F v_llbc H hres

private theorem ovr_map_attach_substRegion {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (f x :: ·) ih

private theorem ovr_map_attach_snd_substRegion {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with | nil => rfl | cons p xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg ((p.1, f p.2) :: ·) ih

mutual
  private theorem ovr_eraseTraitRegions_idem (tr : SymTraitRef) :
      (tr.substRegion (fun _ => .erased)).substRegion (fun _ => .erased) = tr.substRegion (fun _ => .erased) := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.substRegion, ovr_eraseTraitRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
          (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; ovr_eraseAllRegions_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; ovr_eraseTraitRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substRegion, ovr_map_attach_snd_substRegion, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (ovr_eraseAllRegions_idem t)
  termination_by sizeOf tr

  private theorem ovr_eraseAllRegions_idem (t : SymTy) :
      t.eraseAllRegions.eraseAllRegions = t.eraseAllRegions := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseAllRegions, SymTy.substRegion]
    | tuple elems =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]
      congr 1; exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; ovr_eraseAllRegions_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      have ih := ovr_eraseAllRegions_idem e; simp only [SymTy.eraseAllRegions] at ih
      simp [SymTy.eraseAllRegions, SymTy.substRegion, ih]
    | fnPtr inputs output =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; ovr_eraseAllRegions_idem e)) (ovr_eraseAllRegions_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; ovr_eraseAllRegions_idem e
      · exact List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; ovr_eraseTraitRegions_idem r
    | traitType tr _ => simp [SymTy.eraseAllRegions, SymTy.substRegion, ovr_eraseTraitRegions_idem tr]
  termination_by sizeOf t
end

mutual
  private theorem ovr_eraseTraitRegions_substGenerics (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef) (tr : SymTraitRef) :
      (tr.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions) (trs.map (SymTraitRef.substRegion fun _ => .erased))).substRegion (fun _ => .erased) =
        (tr.substGenerics rs ts trs).substRegion (fun _ => .erased) := by
    cases tr with
    | clause cid =>
      simp only [SymTraitRef.substGenerics, List.getElem?_map]
      cases trs[cid]? <;> simp [SymTraitRef.substRegion, ovr_eraseTraitRegions_idem]
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.substRegion]
    | parentClause b _ | itemClause b _ _ =>
      simp [SymTraitRef.substGenerics, SymTraitRef.substRegion, ovr_eraseTraitRegions_substGenerics rs ts trs b]
    | traitImpl id rs' ts' cs' trs' =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs' ts' cs' trs' t ht; ovr_eraseAllRegions_substGenerics rs ts trs t
      · exact List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr; ovr_eraseTraitRegions_substGenerics rs ts trs r
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.substRegion, ovr_map_attach_snd_substRegion, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun ⟨a, t⟩ ht =>
        have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
        Prod.ext rfl (ovr_eraseAllRegions_substGenerics rs ts trs t)
  termination_by sizeOf tr

  private theorem ovr_eraseAllRegions_substGenerics (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef) (t : SymTy) :
      (t.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions) (trs.map (SymTraitRef.substRegion fun _ => .erased))).eraseAllRegions =
        (t.substGenerics rs ts trs).eraseAllRegions := by
    cases t with
    | scalar _ | fnDef _ _ | never => simp [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion]
    | typeVar vid =>
      simp only [SymTy.substGenerics, List.getElem?_map]
      cases ts[vid]? with
      | none => simp [SymTy.eraseAllRegions, SymTy.substRegion]
      | some val =>
        have ih := ovr_eraseAllRegions_idem val; simp only [SymTy.eraseAllRegions] at ih
        simp [SymTy.eraseAllRegions, ih]
    | tuple elems =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]
      congr 1; exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; ovr_eraseAllRegions_substGenerics rs ts trs e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      have ih := ovr_eraseAllRegions_substGenerics rs ts trs e
      simp only [SymTy.eraseAllRegions] at ih ⊢
      simp [SymTy.substGenerics, SymTy.substRegion, ih]
    | fnPtr inputs output =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; ovr_eraseAllRegions_substGenerics rs ts trs e)) (ovr_eraseAllRegions_substGenerics rs ts trs output)
    | adt id rs' ts' cs' trs' =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs' ts' cs' trs' e he; ovr_eraseAllRegions_substGenerics rs ts trs e
      · exact List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr; ovr_eraseTraitRegions_substGenerics rs ts trs r
    | traitType tr _ => simp [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, ovr_eraseTraitRegions_substGenerics rs ts trs tr]
  termination_by sizeOf t
end

private theorem ovr_eqUpToErasedRegions_structFieldSymTys? (krate : Crate)
    {id : TypeDeclId} {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef}
    (hrs : rs₁.map (fun _ => RegionVar.erased) = rs₂.map (fun _ => RegionVar.erased))
    (hts : ts₁.map SymTy.eraseAllRegions = ts₂.map SymTy.eraseAllRegions)
    (htrs : trs₁.map (SymTraitRef.substRegion fun _ => .erased) = trs₂.map (SymTraitRef.substRegion fun _ => .erased)) :
    (structFieldSymTys? krate id rs₁ ts₁ cs trs₁).isSome = (structFieldSymTys? krate id rs₂ ts₂ cs trs₂).isSome ∧
    ∀ fTys₁ fTys₂, structFieldSymTys? krate id rs₁ ts₁ cs trs₁ = some fTys₁ →
      structFieldSymTys? krate id rs₂ ts₂ cs trs₂ = some fTys₂ →
      List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true) fTys₁ fTys₂ := by
  unfold structFieldSymTys?
  cases (krate.typeDecls[id]?).join with
  | none => simp
  | some td =>
    dsimp only
    cases td.isUnsafeCell || td.isUnsafePinned with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases td.kind with
    | Struct fields =>
      dsimp only
      cases SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
      | none => simp
      | some rawTys =>
        dsimp only
        refine ⟨rfl, fun fTys₁ fTys₂ h1 h2 => ?_⟩
        simp only [Option.some.injEq] at h1 h2; subst h1 h2
        induction rawTys with | nil => exact .nil | cons r rs ih =>
          refine .cons ?_ ih
          rw [eqUpToErasedRegions_iff, EqUpToRegions]
          rw [← ovr_eraseAllRegions_substGenerics rs₁ ts₁ trs₁ r,
              ← ovr_eraseAllRegions_substGenerics rs₂ ts₂ trs₂ r, hrs, hts, htrs]
    | _ => simp

private theorem ovr_eqUpToErasedRegions_enumVariantFieldSymTys? (krate : Crate)
    {id : TypeDeclId} {vid : VariantId} {disc : Int}
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef}
    (hrs : rs₁.map (fun _ => RegionVar.erased) = rs₂.map (fun _ => RegionVar.erased))
    (hts : ts₁.map SymTy.eraseAllRegions = ts₂.map SymTy.eraseAllRegions)
    (htrs : trs₁.map (SymTraitRef.substRegion fun _ => .erased) = trs₂.map (SymTraitRef.substRegion fun _ => .erased)) :
    (enumVariantFieldSymTys? krate id vid disc rs₁ ts₁ cs trs₁).isSome =
      (enumVariantFieldSymTys? krate id vid disc rs₂ ts₂ cs trs₂).isSome ∧
    ∀ fTys₁ fTys₂, enumVariantFieldSymTys? krate id vid disc rs₁ ts₁ cs trs₁ = some fTys₁ →
      enumVariantFieldSymTys? krate id vid disc rs₂ ts₂ cs trs₂ = some fTys₂ →
      List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true) fTys₁ fTys₂ := by
  unfold enumVariantFieldSymTys?
  cases (krate.typeDecls[id]?).join with
  | none => simp
  | some td =>
    dsimp only
    cases td.isUnsafeCell || td.isUnsafePinned with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases td.kind with
    | Enum variants =>
      dsimp only
      cases variants[vid]? with
      | none => simp
      | some vd =>
        dsimp only
        split
        · cases SymTy.ofLLBCTyList? krate 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
          | none => simp
          | some rawTys =>
            dsimp only
            refine ⟨rfl, fun fTys₁ fTys₂ h1 h2 => ?_⟩
            simp only [Option.some.injEq] at h1 h2; subst h1 h2
            induction rawTys with | nil => exact .nil | cons r rs ih =>
              refine .cons ?_ ih
              rw [eqUpToErasedRegions_iff, EqUpToRegions]
              rw [← ovr_eraseAllRegions_substGenerics rs₁ ts₁ trs₁ r,
                  ← ovr_eraseAllRegions_substGenerics rs₂ ts₂ trs₂ r, hrs, hts, htrs]
        · simp
    | _ => simp

private theorem ovr_eqUpToErasedRegions_forall₂_list :
    ∀ {τs₁ τs₂ : List SymTy}, τs₁.map SymTy.eraseAllRegions = τs₂.map SymTy.eraseAllRegions →
      List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true) τs₁ τs₂
  | [], [], _ => .nil
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | t₁ :: ts₁, t₂ :: ts₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (eqUpToErasedRegions_iff t₁ t₂ |>.mpr h.1) (ovr_eqUpToErasedRegions_forall₂_list h.2)

private theorem ovr_eqUpToErasedRegions_pattern_left {base₁ : SymTy} {pat : TypePattern} {τ₂ : SymTy}
    (heq : (SymTy.pattern base₁ pat).eqUpToErasedRegions τ₂ = true) :
    ∃ base₂, τ₂ = .pattern base₂ pat ∧ base₁.eqUpToErasedRegions base₂ = true := by
  rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
  cases τ₂ with
  | pattern b₂ p₂ =>
    simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.pattern.injEq] at heq
    exact ⟨b₂, congrArg (SymTy.pattern b₂) heq.2.symm, eqUpToErasedRegions_iff _ _ |>.mpr heq.1⟩
  | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq

private theorem ovr_eqUpToErasedRegions_pattern_right {τ₁ base₂ : SymTy} {pat : TypePattern}
    (heq : τ₁.eqUpToErasedRegions (.pattern base₂ pat) = true) :
    ∃ base₁, τ₁ = .pattern base₁ pat ∧ base₁.eqUpToErasedRegions base₂ = true := by
  rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
  cases τ₁ with
  | pattern b₁ p₁ =>
    simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.pattern.injEq] at heq
    exact ⟨b₁, congrArg (SymTy.pattern b₁) heq.2, eqUpToErasedRegions_iff _ _ |>.mpr heq.1⟩
  | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq

@[elab_as_elim, induction_eliminator]
private theorem ovr_symTy_pat_elim {motive : SymTy → Prop}
    (scalar : ∀ s, motive (.scalar s))
    (tuple : ∀ ts, motive (.tuple ts))
    (array : ∀ t n, motive (.array t n))
    (slice : ∀ t, motive (.slice t))
    (adt : ∀ id rs ts cs trs, motive (.adt id rs ts cs trs))
    (box : ∀ t, motive (.box t))
    (ref : ∀ ρ t k, motive (.ref ρ t k))
    (rawPtr : ∀ t k, motive (.rawPtr t k))
    (fnDef : ∀ fp rs, motive (.fnDef fp rs))
    (fnPtr : ∀ ins out, motive (.fnPtr ins out))
    (typeVar : ∀ v, motive (.typeVar v))
    (traitType : ∀ tr name, motive (.traitType tr name))
    (never : motive .never)
    (pattern : ∀ b pat, motive b → motive (.pattern b pat)) :
    ∀ τ, motive τ
  | .scalar s => scalar s
  | .tuple ts => tuple ts
  | .array t n => array t n
  | .slice t => slice t
  | .adt id rs ts cs trs => adt id rs ts cs trs
  | .box t => box t
  | .ref ρ t k => ref ρ t k
  | .rawPtr t k => rawPtr t k
  | .fnDef fp rs => fnDef fp rs
  | .fnPtr ins out => fnPtr ins out
  | .typeVar v => typeVar v
  | .traitType tr name => traitType tr name
  | .never => never
  | .pattern b pat =>
    pattern b pat (ovr_symTy_pat_elim scalar tuple array slice adt box ref rawPtr fnDef fnPtr typeVar traitType never pattern b)
termination_by τ => sizeOf τ

private theorem ovr_ownValLoanFrac_scalarFn_eqUpToErasedRegions (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal)
    (hv : (∃ b, v = .bool b) ∨ (∃ it n, v = .int it n) ∨ (∃ c, v = .char c) ∨ (∃ fp, v = .fnDef fp)) :
    ∀ (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal),
      τ₁.eqUpToErasedRegions τ₂ = true →
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ₁ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ₂ v_llbc := by
  intro τ₁; induction τ₁ with
  | pattern b₁ pat ih_p =>
    intro τ₂ v_llbc heq
    obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
    have hnot : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧
        v ≠ .ignored t ∧ v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap := by
      rcases hv with ⟨b, rfl⟩ | ⟨it, n, rfl⟩ | ⟨c, rfl⟩ | ⟨fp, rfl⟩ <;>
        exact fun _ _ _ _ => ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
          fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v b₁ pat v_llbc hnot).1.trans ?_
    refine .trans ?_ (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v b₂ pat v_llbc hnot).2
    exact ih_p b₂ v_llbc hbeq
  | scalar s₁ =>
    intro τ₂ v_llbc heq
    cases τ₂ with
    | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
    | scalar s₂ =>
      rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.scalar.injEq] at heq
      subst heq; exact .rfl
    | _ =>
      rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
      simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
  | fnDef fp₁ rs₁ =>
    intro τ₂ v_llbc heq
    cases τ₂ with
    | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
    | fnDef fp₂ rs₂ =>
      rcases hv with ⟨b, rfl⟩ | ⟨it, n, rfl⟩ | ⟨c, rfl⟩ | ⟨fp, rfl⟩ <;>
        (unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl)
    | _ =>
      rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
      simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
  | _ =>
    intro τ₂ v_llbc heq
    cases τ₂ with
    | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
    | scalar _ | fnDef _ _ =>
      rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
      simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | _ =>
      rcases hv with ⟨b, rfl⟩ | ⟨it, n, rfl⟩ | ⟨c, rfl⟩ | ⟨fp, rfl⟩ <;>
        (unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl)

private theorem ovr_ownValLoanFrac_plain_eqUpToErasedRegions (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂) :
    ∀ (v : SymVal), v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
      ∀ (F : BorShrFracMap) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal),
        τ₁.eqUpToErasedRegions τ₂ = true →
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ₁ v_llbc ⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v τ₂ v_llbc := by
  intro v; induction v using SymVal.ind with
  | sym σ tb =>
    intro _ _ F τ₁ τ₂ v_llbc heq
    unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def])
    dsimp only; rw [hEraseRes heq]; try exact .rfl
  | box inner ih =>
    intro hpl hnbd F τ₁ τ₂ v_llbc heq
    simp only [SymVal.isPlain] at hpl; simp only [boxDerefPtrPlacesInVal] at hnbd
    induction τ₁ generalizing τ₂ with
    | pattern b₁ pat ih_p =>
      obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
      have hnot : ∀ t ℓ σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧
          SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ snap := fun _ _ _ _ =>
        ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.box inner) b₁ pat v_llbc hnot).1.trans ?_
      refine .trans ?_ (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.box inner) b₂ pat v_llbc hnot).2
      exact ih_p b₂ hbeq
    | box i₁ =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | box i₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.box.injEq] at heq
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner i₁ p_heap inner_v).1.trans ?_
          refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner i₂ p_heap inner_v).2
          exact ih hpl hnbd F.atInner i₁ i₂ inner_v (eqUpToErasedRegions_iff _ _ |>.mpr heq)
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | _ =>
      unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); iintro %hf; cases hf
  | bool b =>
    intro _ _ F τ₁ τ₂ v_llbc heq
    exact ovr_ownValLoanFrac_scalarFn_eqUpToErasedRegions env L Γ Γ_symB S γt F (.bool b)
      (Or.inl ⟨b, rfl⟩) τ₁ τ₂ v_llbc heq
  | int it n =>
    intro _ _ F τ₁ τ₂ v_llbc heq
    exact ovr_ownValLoanFrac_scalarFn_eqUpToErasedRegions env L Γ Γ_symB S γt F (.int it n)
      (Or.inr (Or.inl ⟨it, n, rfl⟩)) τ₁ τ₂ v_llbc heq
  | char c =>
    intro _ _ F τ₁ τ₂ v_llbc heq
    exact ovr_ownValLoanFrac_scalarFn_eqUpToErasedRegions env L Γ Γ_symB S γt F (.char c)
      (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))) τ₁ τ₂ v_llbc heq
  | fnDef fp =>
    intro _ _ F τ₁ τ₂ v_llbc heq
    exact ovr_ownValLoanFrac_scalarFn_eqUpToErasedRegions env L Γ Γ_symB S γt F (.fnDef fp)
      (Or.inr (Or.inr (Or.inr ⟨fp, rfl⟩))) τ₁ τ₂ v_llbc heq
  | boxDerefPtr _ _ => intro _ hnbd; simp [boxDerefPtrPlacesInVal] at hnbd
  | tuple fs ih =>
    intro hpl hnbd F τ₁ τ₂ v_llbc heq
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ f ∈ fs, boxDerefPtrPlacesInVal f = [] := fun f hf => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.tuple fs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0; exact h0 ⟨f, hf⟩ (List.mem_attach _ _)
    have hrec : ∀ g ∈ fs, ∀ (F' : BorShrFracMap) (t₁ t₂ : SymTy) (v' : LLBCVal),
        t₁.eqUpToErasedRegions t₂ = true →
        OwnValLoanFrac env L Γ Γ_symB S γt F' g t₁ v' ⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F' g t₂ v' :=
      fun g hg => ih g hg (hpl ⟨g, hg⟩) (hnbd_mem g hg)
    have hlist : ∀ (k : Nat) (ts₁ ts₂ : List SymTy) (vs : List LLBCVal),
        List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true) ts₁ ts₂ →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs ts₁ vs ⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs ts₂ vs := by
      clear ih hpl hnbd hnbd_mem heq τ₁ τ₂ v_llbc; intro k ts₁ ts₂ vs hfa
      induction fs generalizing k ts₁ ts₂ vs with
      | nil =>
        cases hfa with
        | nil => exact .rfl
        | cons _ _ =>
          unfold OwnValLoanFracList
          conv => lhs; rw [ownValLoanFracListCore.eq_def]
          conv => rhs; rw [ownValLoanFracListCore.eq_def]
          try exact .rfl
      | cons f gs ihg =>
        cases hfa with
        | nil => simp
        | cons hhd htl =>
          cases vs with
          | nil =>
            refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).1.trans ?_
            iintro %hf; cases hf
          | cons v₀ vs₀ =>
            refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f gs _ _ v₀ vs₀).1.trans ?_
            refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f gs _ _ v₀ vs₀).2
            exact BI.sep_mono (hrec f (.head _) (F.atIdx k) _ _ v₀ hhd)
              (ihg (fun g hg => hrec g (.tail _ hg)) (k + 1) _ _ vs₀ htl)
    induction τ₁ generalizing τ₂ with
    | pattern b₁ pat ih_p =>
      obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
      have hnot : ∀ t ℓ σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ t ∧
          SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
          SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ snap := fun _ _ _ _ =>
        ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.tuple fs) b₁ pat v_llbc hnot).1.trans ?_
      refine .trans ?_ (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.tuple fs) b₂ pat v_llbc hnot).2
      exact ih_p b₂ hbeq
    | tuple ts₁ =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | tuple ts₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.tuple.injEq] at heq
        have hfa := ovr_eqUpToErasedRegions_forall₂_list heq
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs ts₁ vs).1.trans ?_
          iintro ⟨%hlen, Hl⟩
          iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs ts₂ vs).2
          isplitr; · ipureintro; exact ⟨hlen.1.trans hfa.length_eq, hlen.2⟩
          iapply hlist 0 ts₁ ts₂ vs hfa; iexact Hl
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | adt id rs₁ ts₁ cs trs₁ =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.adt.injEq] at heq
        rcases heq with ⟨rfl, hrs, hts, rfl, htrs⟩
        cases v_llbc with
        | tuple vs =>
          have hst := ovr_eqUpToErasedRegions_structFieldSymTys? env.krate (id := id) (cs := cs) hrs hts htrs
          cases h1 : structFieldSymTys? env.krate id rs₁ ts₁ cs trs₁ <;>
            cases h2 : structFieldSymTys? env.krate id rs₂ ts₂ cs trs₂
          · unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); simp [h1, h2]
          · have hs := hst.1; rw [h1, h2] at hs; cases hs
          · have hs := hst.1; rw [h1, h2] at hs; cases hs
          · have hfa := hst.2 _ _ h1 h2
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs₁ ts₁ cs trs₁ vs h1).1.trans ?_
            iintro ⟨%hlen, Hl⟩
            iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs₂ ts₂ cs trs₂ vs h2).2
            isplitr; · ipureintro; exact ⟨hlen.1.trans hfa.length_eq, hlen.2⟩
            iapply hlist 0 _ _ vs hfa; iexact Hl
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | _ =>
      unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); iintro %hf; cases hf
  | variant tyId vid disc fs ih =>
    intro hpl hnbd F τ₁ τ₂ v_llbc heq
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ f ∈ fs, boxDerefPtrPlacesInVal f = [] := fun f hf => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.variant tyId vid disc fs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0; exact h0 ⟨f, hf⟩ (List.mem_attach _ _)
    have hrec : ∀ g ∈ fs, ∀ (F' : BorShrFracMap) (t₁ t₂ : SymTy) (v' : LLBCVal),
        t₁.eqUpToErasedRegions t₂ = true →
        OwnValLoanFrac env L Γ Γ_symB S γt F' g t₁ v' ⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F' g t₂ v' :=
      fun g hg => ih g hg (hpl ⟨g, hg⟩) (hnbd_mem g hg)
    have hlist : ∀ (k : Nat) (ts₁ ts₂ : List SymTy) (vs : List LLBCVal),
        List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true) ts₁ ts₂ →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs ts₁ vs ⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs ts₂ vs := by
      clear ih hpl hnbd hnbd_mem heq τ₁ τ₂ v_llbc; intro k ts₁ ts₂ vs hfa
      induction fs generalizing k ts₁ ts₂ vs with
      | nil =>
        cases hfa with
        | nil => exact .rfl
        | cons _ _ =>
          unfold OwnValLoanFracList
          conv => lhs; rw [ownValLoanFracListCore.eq_def]
          conv => rhs; rw [ownValLoanFracListCore.eq_def]
          try exact .rfl
      | cons f gs ihg =>
        cases hfa with
        | nil => simp
        | cons hhd htl =>
          cases vs with
          | nil =>
            refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).1.trans ?_
            iintro %hf; cases hf
          | cons v₀ vs₀ =>
            refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f gs _ _ v₀ vs₀).1.trans ?_
            refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f gs _ _ v₀ vs₀).2
            exact BI.sep_mono (hrec f (.head _) (F.atIdx k) _ _ v₀ hhd)
              (ihg (fun g hg => hrec g (.tail _ hg)) (k + 1) _ _ vs₀ htl)
    induction τ₁ generalizing τ₂ with
    | pattern b₁ pat ih_p =>
      obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
      have hnot : ∀ t ℓ σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧ SymVal.variant tyId vid disc fs ≠ .loanMut ℓ t ∧
          SymVal.variant tyId vid disc fs ≠ .ignored t ∧ SymVal.variant tyId vid disc fs ≠ .sym σ t ∧
          SymVal.variant tyId vid disc fs ≠ .symB σ t ∧ SymVal.variant tyId vid disc fs ≠ .loanShr ℓ snap := fun _ _ _ _ =>
        ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.variant tyId vid disc fs) b₁ pat v_llbc hnot).1.trans ?_
      refine .trans ?_ (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.variant tyId vid disc fs) b₂ pat v_llbc hnot).2
      exact ih_p b₂ hbeq
    | adt id₂ rs₁ ts₁ cs trs₁ =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | adt id₂' rs₂ ts₂ cs₂ trs₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.adt.injEq] at heq
        rcases heq with ⟨rfl, hrs, hts, rfl, htrs⟩
        cases v_llbc with
        | variant d' vs =>
          by_cases hcond : tyId = id₂ ∧ disc = d'
          · rcases hcond with ⟨rfl, rfl⟩
            have hen := ovr_eqUpToErasedRegions_enumVariantFieldSymTys? env.krate (id := tyId) (vid := vid) (disc := disc) (cs := cs) hrs hts htrs
            cases h1 : enumVariantFieldSymTys? env.krate tyId vid disc rs₁ ts₁ cs trs₁ <;>
              cases h2 : enumVariantFieldSymTys? env.krate tyId vid disc rs₂ ts₂ cs trs₂
            · unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); simp [h1, h2]
            · have hs := hen.1; rw [h1, h2] at hs; cases hs
            · have hs := hen.1; rw [h1, h2] at hs; cases hs
            · have hfa := hen.2 _ _ h1 h2
              refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs₁ ts₁ cs trs₁ vs h1).1.trans ?_
              iintro ⟨%hlen, Hl⟩
              iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs₂ ts₂ cs trs₂ vs h2).2
              isplitr; · ipureintro; exact ⟨hlen.1.trans hfa.length_eq, hlen.2⟩
              iapply hlist 0 _ _ vs hfa; iexact Hl
          · unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); simp [hcond]
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | _ =>
      unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); iintro %hf; cases hf
  | array et es ih =>
    intro hpl hnbd F τ₁ τ₂ v_llbc heq
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.array et es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0; exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hrec : ∀ g ∈ es, ∀ (F' : BorShrFracMap) (t₁ t₂ : SymTy) (v' : LLBCVal),
        t₁.eqUpToErasedRegions t₂ = true →
        OwnValLoanFrac env L Γ Γ_symB S γt F' g t₁ v' ⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F' g t₂ v' :=
      fun g hg => ih g hg (hpl ⟨g, hg⟩) (hnbd_mem g hg)
    have hlist : ∀ (k : Nat) (el₁ el₂ : SymTy) (vs : List LLBCVal), el₁.eqUpToErasedRegions el₂ = true →
        OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length el₁) vs ⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length el₂) vs := by
      clear ih hpl hnbd hnbd_mem heq τ₁ τ₂ v_llbc; intro k el₁ el₂ vs hce
      induction es generalizing k vs with
      | nil => cases vs <;> exact .rfl
      | cons e es' ihg =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v₀ vs₀ =>
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k e es' el₁ (List.replicate es'.length el₁) v₀ vs₀).1.trans ?_
          refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k e es' el₂ (List.replicate es'.length el₂) v₀ vs₀).2
          exact BI.sep_mono (hrec e (.head _) (F.atIdx k) el₁ el₂ v₀ hce)
            (ihg (fun g hg => hrec g (.tail _ hg)) (k + 1) vs₀)
    induction τ₁ generalizing τ₂ with
    | pattern b₁ pat ih_p =>
      obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
      have hnot : ∀ t ℓ σ snap, SymVal.array et es ≠ .bot t ∧ SymVal.array et es ≠ .loanMut ℓ t ∧
          SymVal.array et es ≠ .ignored t ∧ SymVal.array et es ≠ .sym σ t ∧
          SymVal.array et es ≠ .symB σ t ∧ SymVal.array et es ≠ .loanShr ℓ snap := fun _ _ _ _ =>
        ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.array et es) b₁ pat v_llbc hnot).1.trans ?_
      refine .trans ?_ (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.array et es) b₂ pat v_llbc hnot).2
      exact ih_p b₂ hbeq
    | array el₁ len =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | array el₂ len₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.array.injEq] at heq
        rcases heq with ⟨hel, rfl⟩
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et el₁ es len vs).1.trans ?_
          iintro ⟨%hl, Hl⟩
          iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et el₂ es len vs).2
          isplitr; · ipureintro; exact hl
          iapply hlist 0 el₁ el₂ vs (eqUpToErasedRegions_iff _ _ |>.mpr hel); iexact Hl
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | _ =>
      unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); iintro %hf; cases hf
  | slice et es ih =>
    intro hpl hnbd F τ₁ τ₂ v_llbc heq
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.slice et es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0; exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hrec : ∀ g ∈ es, ∀ (F' : BorShrFracMap) (t₁ t₂ : SymTy) (v' : LLBCVal),
        t₁.eqUpToErasedRegions t₂ = true →
        OwnValLoanFrac env L Γ Γ_symB S γt F' g t₁ v' ⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F' g t₂ v' :=
      fun g hg => ih g hg (hpl ⟨g, hg⟩) (hnbd_mem g hg)
    have hlist : ∀ (k : Nat) (el₁ el₂ : SymTy) (vs : List LLBCVal), el₁.eqUpToErasedRegions el₂ = true →
        OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length el₁) vs ⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length el₂) vs := by
      clear ih hpl hnbd hnbd_mem heq τ₁ τ₂ v_llbc; intro k el₁ el₂ vs hce
      induction es generalizing k vs with
      | nil => cases vs <;> exact .rfl
      | cons e es' ihg =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v₀ vs₀ =>
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k e es' el₁ (List.replicate es'.length el₁) v₀ vs₀).1.trans ?_
          refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k e es' el₂ (List.replicate es'.length el₂) v₀ vs₀).2
          exact BI.sep_mono (hrec e (.head _) (F.atIdx k) el₁ el₂ v₀ hce)
            (ihg (fun g hg => hrec g (.tail _ hg)) (k + 1) vs₀)
    induction τ₁ generalizing τ₂ with
    | pattern b₁ pat ih_p =>
      obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
      have hnot : ∀ t ℓ σ snap, SymVal.slice et es ≠ .bot t ∧ SymVal.slice et es ≠ .loanMut ℓ t ∧
          SymVal.slice et es ≠ .ignored t ∧ SymVal.slice et es ≠ .sym σ t ∧
          SymVal.slice et es ≠ .symB σ t ∧ SymVal.slice et es ≠ .loanShr ℓ snap := fun _ _ _ _ =>
        ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.slice et es) b₁ pat v_llbc hnot).1.trans ?_
      refine .trans ?_ (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.slice et es) b₂ pat v_llbc hnot).2
      exact ih_p b₂ hbeq
    | slice el₁ =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | slice el₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.slice.injEq] at heq
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et el₁ es vs).1.trans ?_
          iintro ⟨%hl, Hl⟩
          iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et el₂ es vs).2
          isplitr; · ipureintro; exact hl
          iapply hlist 0 el₁ el₂ vs (eqUpToErasedRegions_iff _ _ |>.mpr heq); iexact Hl
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | array el₁ len =>
      cases τ₂ with
      | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
      | array el₂ len₂ =>
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
        simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.array.injEq] at heq
        rcases heq with ⟨hel, rfl⟩
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et el₁ es len vs).1.trans ?_
          iintro ⟨%hl, Hl⟩
          iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et el₂ es len vs).2
          isplitr; · ipureintro; exact hl
          iapply hlist 0 el₁ el₂ vs (eqUpToErasedRegions_iff _ _ |>.mpr hel); iexact Hl
        | _ => unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
      | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
    | _ =>
      unfold OwnValLoanFrac; (conv => lhs; rw [ownValLoanFracCore.eq_def]); iintro %hf; cases hf
  | _ => intro hpl; simp [SymVal.isPlain] at hpl

private theorem ovr_ovsStripPatternsCore_eqUpToErasedRegions' (t₁ t₂ : SymTy)
    (heq : t₁.eqUpToErasedRegions t₂ = true) :
    (ovsStripPatternsCore t₁).eqUpToErasedRegions (ovsStripPatternsCore t₂) = true := by
  induction t₁ generalizing t₂ with
  | pattern b₁ pat ih =>
    obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
    simpa [ovsStripPatternsCore] using ih b₂ hbeq
  | _ =>
    cases t₂ with
    | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
    | _ => simpa [ovsStripPatternsCore] using heq

private theorem ovr_isUnsizedTarget_eqUpToErasedRegions (env : HiTypeEnv T GF Eff pc)
    (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂)
    {τ₁ τ₂ : SymTy} (heq : τ₁.eqUpToErasedRegions τ₂ = true) :
    isUnsizedTarget env τ₁ = isUnsizedTarget env τ₂ := by
  unfold isUnsizedTarget
  rw [hEraseSem heq]
  cases env.resolveSem? τ₂ with
  | some _ => rfl
  | none =>
    have hs := ovr_ovsStripPatternsCore_eqUpToErasedRegions' τ₁ τ₂ heq
    rw [eqUpToErasedRegions_iff, EqUpToRegions] at hs
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> try rfl
    all_goals (rw [h1, h2, SymTy.eraseAllRegions, SymTy.eraseAllRegions,
      SymTy.substRegion.eq_def, SymTy.substRegion.eq_def] at hs; cases hs)

private theorem ovr_dagEqUpToErasedRegions_congr_right {a b c : SymTy}
    (hbc : b.eqUpToErasedRegions c = true) :
    a.dagEqUpToErasedRegions b = a.dagEqUpToErasedRegions c := by
  simp only [SymTy.dagEqUpToErasedRegions, SymTy.dagEraseAllRegions]
  rw [eqUpToErasedRegions_iff, EqUpToRegions] at hbc
  simpa [SymTy.eraseAllRegions] using congrArg (fun x => a.substRegion (fun _ => .erased) == x) hbc

private theorem ovr_eqUpToErasedRegions_list_mem {v₀ : SymVal} {fs : List SymVal} (hv₀ : v₀ ∈ fs) :
    sizeOf v₀ < sizeOf fs :=
  list_mem_sizeOf_lt hv₀

mutual
  theorem ownValLoanFracCore_eqUpToErasedRegions (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
      (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂) :
      ∀ (allowSymB : Bool) (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal),
        τ₁.eqUpToErasedRegions τ₂ = true →
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v τ₁ v_llbc ⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v τ₂ v_llbc
    | _, _, .bot _, _, _, _, _ | _, _, .loanMut _ _, _, _, _, _ | _, _, .ignored _, _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _, _, .sym _ _, _, _, _, heq => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only; rw [hEraseRes heq]
    | false, _, .symB _ _, _, _, _, _ => by
      (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
    | true, F, .symB σ _, τ₁, τ₂, v_llbc, heq => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases Γ_symB.get? σ with
      | none => exact .rfl
      | some e =>
        exact BI.sep_mono
          (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem
            false e.fracMap e.valSym τ₁ τ₂ v_llbc heq) .rfl
    | allowSymB, F, .loanShr ℓ snap, τ₁, τ₂, v_llbc, heq => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none =>
        iintro ⟨%u_s, H1, H2⟩; iexists u_s; isplitl [H1]; (· iexact H1)
        iapply (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem
          allowSymB F.atInner snap τ₁ τ₂ u_s heq) $$ H2
      | some e =>
        dsimp only; cases e.ownsSnap
        · exact BI.sep_mono .rfl (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem
            allowSymB F.atInner snap τ₁ τ₂ e.valLlbc heq)
        · exact .rfl
    | allowSymB, F, .bool b, τ₁, τ₂, v_llbc, heq => by
      have h := ovr_ownValLoanFrac_plain_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes (.bool b) (by simp [SymVal.isPlain]) (by simp [boxDerefPtrPlacesInVal]) F τ₁ τ₂ v_llbc heq
      unfold OwnValLoanFrac at h
      cases allowSymB
      · rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.bool b) τ₁ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut]),
            ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.bool b) τ₂ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])]
        exact h
      · exact h
    | allowSymB, F, .int it n, τ₁, τ₂, v_llbc, heq => by
      have h := ovr_ownValLoanFrac_plain_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes (.int it n) (by simp [SymVal.isPlain]) (by simp [boxDerefPtrPlacesInVal]) F τ₁ τ₂ v_llbc heq
      unfold OwnValLoanFrac at h
      cases allowSymB
      · rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.int it n) τ₁ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut]),
            ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.int it n) τ₂ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])]
        exact h
      · exact h
    | allowSymB, F, .char c, τ₁, τ₂, v_llbc, heq => by
      have h := ovr_ownValLoanFrac_plain_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes (.char c) (by simp [SymVal.isPlain]) (by simp [boxDerefPtrPlacesInVal]) F τ₁ τ₂ v_llbc heq
      unfold OwnValLoanFrac at h
      cases allowSymB
      · rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.char c) τ₁ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut]),
            ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.char c) τ₂ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])]
        exact h
      · exact h
    | allowSymB, F, .fnDef fp, τ₁, τ₂, v_llbc, heq => by
      have h := ovr_ownValLoanFrac_plain_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes (.fnDef fp) (by simp [SymVal.isPlain]) (by simp [boxDerefPtrPlacesInVal]) F τ₁ τ₂ v_llbc heq
      unfold OwnValLoanFrac at h
      cases allowSymB
      · rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.fnDef fp) τ₁ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut]),
            ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.fnDef fp) τ₂ v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])]
        exact h
      · exact h
    | allowSymB, F, .boxDerefPtr bp innerTy, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | rawPtr inner₁' _ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | rawPtr inner₂' _ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.rawPtr.injEq] at heq
          have hce : inner₁'.eqUpToErasedRegions inner₂' = true := (eqUpToErasedRegions_iff _ _).mpr heq.1
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          rw [ovr_dagEqUpToErasedRegions_congr_right hce]
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowShr ℓ tb, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | ref _ innerTy₁ k₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | ref _ innerTy₂ _ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.ref.injEq] at heq
          rcases heq with ⟨_, hin_eq, rfl⟩
          cases k₁ with
          | Mut => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
          | Shared =>
            have hus := ovr_isUnsizedTarget_eqUpToErasedRegions env hEraseSem ((eqUpToErasedRegions_iff _ _).mpr hin_eq)
            rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only; rw [hus]
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowRes ℓ tb, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | ref _ innerTy₁ k₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | ref _ innerTy₂ _ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.ref.injEq] at heq
          rcases heq with ⟨_, hin_eq, rfl⟩
          cases k₁ with
          | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
          | Mut =>
            have hus := ovr_isUnsizedTarget_eqUpToErasedRegions env hEraseSem ((eqUpToErasedRegions_iff _ _).mpr hin_eq)
            rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only; rw [hus]
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowFake tb, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | ref _ _ _ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | ref _ _ _ => (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); try exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .box inner, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | box i₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | box i₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.box.injEq] at heq
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | box _ inner_v =>
            exact ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F.atInner inner i₁ i₂ inner_v (eqUpToErasedRegions_iff _ _ |>.mpr heq)
          | _ => exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowMut ℓ inner, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | ref _ innerTy₁ k₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | ref _ innerTy₂ _ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.ref.injEq] at heq
          rcases heq with ⟨_, hin_eq, rfl⟩
          cases k₁ with
          | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
          | Mut =>
            have hce : innerTy₁.eqUpToErasedRegions innerTy₂ = true := (eqUpToErasedRegions_iff _ _).mpr hin_eq
            have hus := ovr_isUnsizedTarget_eqUpToErasedRegions env hEraseSem hce
            have hsem_eq := hEraseSem hce
            rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
            rw [hus, hsem_eq]; split
            · cases env.resolveSem? innerTy₂ with
              | none => exact .rfl
              | some I =>
                iintro ⟨%ℓ_w, %p', %v_in, H1, H2, H3, H4, Hrec⟩
                iexists ℓ_w, p', v_in; iframe H1 H2 H3 H4
                iapply (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F.atInner inner innerTy₁ innerTy₂ v_in hce) $$ Hrec
            · cases v_llbc with
              | borrowMut _ v_in =>
                exact BI.sep_mono .rfl (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F.atInner inner innerTy₁ innerTy₂ v_in hce)
              | borrowRes _ =>
                cases allowSymB
                · simp only [Bool.not_false, ↓reduceDIte]
                  cases env.resolveSem? innerTy₂ with
                  | none => exact .rfl
                  | some I =>
                    iintro ⟨%p', %v_in, H1, H2, H3, Hrec⟩
                    iexists p', v_in; iframe H1 H2 H3
                    iapply (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem false F.atInner inner innerTy₁ innerTy₂ v_in hce) $$ Hrec
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; exact .rfl
              | _ => exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .tuple fs, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | tuple ts₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | tuple ts₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.tuple.injEq] at heq
          have hfa := ovr_eqUpToErasedRegions_forall₂_list heq
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | tuple vs =>
            dsimp only; rw [hfa.length_eq]
            cases (fs.length == ts₂.length && vs.length == fs.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
            · simp only [↓reduceIte]; exact ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F 0 fs ts₁ ts₂ vs hfa
          | _ => dsimp only; exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | adt id rs₁ ts₁ cs trs₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.adt.injEq] at heq
          rcases heq with ⟨rfl, hrs, hts, rfl, htrs⟩
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | tuple vs =>
            dsimp only
            have hst := ovr_eqUpToErasedRegions_structFieldSymTys? env.krate (id := id) (cs := cs) hrs hts htrs
            cases h1 : structFieldSymTys? env.krate id rs₁ ts₁ cs trs₁ <;>
              cases h2 : structFieldSymTys? env.krate id rs₂ ts₂ cs trs₂
            · exact .rfl
            · have hs := hst.1; rw [h1, h2] at hs; cases hs
            · have hs := hst.1; rw [h1, h2] at hs; cases hs
            · rename_i fTys₁ fTys₂
              have hfa := hst.2 _ _ h1 h2
              dsimp only; rw [hfa.length_eq]
              cases (fs.length == fTys₂.length && vs.length == fs.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
              · simp only [↓reduceIte]; exact ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F 0 fs _ _ vs hfa
          | _ => dsimp only; exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .variant tyId vid disc fs, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | adt id₂ rs₁ ts₁ cs trs₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | adt id₂' rs₂ ts₂ cs₂ trs₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.adt.injEq] at heq
          rcases heq with ⟨rfl, hrs, hts, rfl, htrs⟩
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | variant d' vs =>
            dsimp only
            by_cases hcond : (tyId == id₂ && disc == d') = true
            · simp only [hcond, ↓reduceIte]
              have htid : tyId = id₂ := by simpa [Bool.and_eq_true, beq_iff_eq] using And.left (Bool.and_eq_true _ _ |>.mp hcond)
              subst htid
              have hen := ovr_eqUpToErasedRegions_enumVariantFieldSymTys? env.krate (id := tyId) (vid := vid) (disc := disc) (cs := cs) hrs hts htrs
              cases h1 : enumVariantFieldSymTys? env.krate tyId vid disc rs₁ ts₁ cs trs₁ <;>
                cases h2 : enumVariantFieldSymTys? env.krate tyId vid disc rs₂ ts₂ cs trs₂
              · exact .rfl
              · have hs := hen.1; rw [h1, h2] at hs; cases hs
              · have hs := hen.1; rw [h1, h2] at hs; cases hs
              · rename_i vTys₁ vTys₂
                have hfa := hen.2 _ _ h1 h2
                dsimp only; rw [hfa.length_eq]
                cases (fs.length == vTys₂.length && vs.length == fs.length)
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
                · simp only [↓reduceIte]; exact ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F 0 fs _ _ vs hfa
            · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          | _ => dsimp only; exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .array et es, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | array el₁ len =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | array el₂ len₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.array.injEq] at heq
          rcases heq with ⟨hel, rfl⟩
          have hfa : List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true)
              (List.replicate es.length el₁) (List.replicate es.length el₂) := by
            have hce := (eqUpToErasedRegions_iff _ _).mpr hel
            have hrep : ∀ n, List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true)
                (List.replicate n el₁) (List.replicate n el₂) := fun n => by
              induction n with | zero => exact .nil | succ _ ih => exact .cons hce ih
            exact hrep es.length
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | array vs =>
            dsimp only
            cases (es.length == len && vs.length == es.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
            · simp only [↓reduceIte]; exact ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F 0 es _ _ vs hfa
          | _ => dsimp only; exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .slice et es, τ₁, τ₂, v_llbc, heq => by
      induction τ₁ generalizing τ₂ v_llbc with
      | pattern b₁ _ ih =>
        obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact ih b₂ v_llbc hbeq
      | slice el₁ =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | slice el₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.slice.injEq] at heq
          have hfa : List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true)
              (List.replicate es.length el₁) (List.replicate es.length el₂) := by
            have hce := (eqUpToErasedRegions_iff _ _).mpr heq
            have hrep : ∀ n, List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true)
                (List.replicate n el₁) (List.replicate n el₂) := fun n => by
              induction n with | zero => exact .nil | succ _ ih => exact .cons hce ih
            exact hrep es.length
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | slice vs =>
            dsimp only
            cases (vs.length == es.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
            · simp only [↓reduceIte]; exact ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F 0 es _ _ vs hfa
          | _ => dsimp only; exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | array el₁ len =>
        cases τ₂ with
        | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
        | array el₂ len₂ =>
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq
          simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.array.injEq] at heq
          rcases heq with ⟨hel, rfl⟩
          have hfa : List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true)
              (List.replicate es.length el₁) (List.replicate es.length el₂) := by
            have hce := (eqUpToErasedRegions_iff _ _).mpr hel
            have hrep : ∀ n, List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true)
                (List.replicate n el₁) (List.replicate n el₂) := fun n => by
              induction n with | zero => exact .nil | succ _ ih => exact .cons hce ih
            exact hrep es.length
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases v_llbc with
          | array vs =>
            dsimp only
            cases (es.length == len && vs.length == es.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
            · simp only [↓reduceIte]; exact ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F 0 es _ _ vs hfa
          | _ => dsimp only; exact .rfl
        | _ => rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq; simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  termination_by allowSymB _ v _ _ _ => (if allowSymB then 1 else 0, sizeOf v, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; decide)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  theorem ownValLoanFracListCore_eqUpToErasedRegions (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
      (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂) :
      ∀ (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (ts₁ ts₂ : List SymTy) (vs : List LLBCVal),
        List.Forall₂ (fun t₁ t₂ => t₁.eqUpToErasedRegions t₂ = true) ts₁ ts₂ →
        ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F k fs ts₁ vs ⊢@{IProp GF}
          ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F k fs ts₂ vs
    | _, _, _, [], [], [], _, _ => .rfl
    | _, _, _, [], _ :: _, _ :: _, _, _ => by
      (conv => lhs; rw [ownValLoanFracListCore.eq_def]); (conv => rhs; rw [ownValLoanFracListCore.eq_def]); try exact .rfl
    | _, _, _, _ :: _, [], [], _, _ => .rfl
    | _, _, _, [], [], _ :: _, _, hfa | _, _, _, _ :: _, [], _ :: _, _, hfa => by cases hfa
    | _, _, _, [], _ :: _, [], _, hfa | _, _, _, _ :: _, _ :: _, [], _, hfa => by cases hfa
    | _, _, _, _ :: _, _ :: _, _ :: _, [], _ => by
      (conv => lhs; rw [ownValLoanFracListCore.eq_def]); (conv => rhs; rw [ownValLoanFracListCore.eq_def]); try exact .rfl
    | allowSymB, F, k, f :: fs, t₁ :: ts₁, t₂ :: ts₂, v :: vs, .cons hhd htl => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      exact BI.sep_mono
        (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB (F.atIdx k) f t₁ t₂ v hhd)
        (ownValLoanFracListCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem allowSymB F (k + 1) fs ts₁ ts₂ vs htl)
  termination_by allowSymB _ _ fs _ _ _ => (if allowSymB then 1 else 0, sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

/-- General region-erasure transport for `OwnValLoanFrac` over all `v : SymVal`
    (including `.symB`, `.borrowMut`, `.borrowShr`, `.borrowRes`, `.loanShr`, `[P1-XM-3]`). -/
theorem OwnValLoanFrac_eqUpToErasedRegions (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂)
    (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal)
    (heq : τ₁.eqUpToErasedRegions τ₂ = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ₁ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ₂ v_llbc := by
  unfold OwnValLoanFrac
  exact ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem true F v τ₁ τ₂ v_llbc heq

/-- Symmetric bi-entailment `OwnValLoanFrac_eqUpToErasedRegions_iff` (`[P1-XM-3]`). -/
theorem OwnValLoanFrac_eqUpToErasedRegions_iff (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂)
    (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal)
    (heq : τ₁.eqUpToErasedRegions τ₂ = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ₁ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ₂ v_llbc :=
  ⟨OwnValLoanFrac_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem F v τ₁ τ₂ v_llbc heq,
   OwnValLoanFrac_eqUpToErasedRegions env L Γ Γ_symB S γt hEraseRes hEraseSem F v τ₂ τ₁ v_llbc
     ((eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq).symm)⟩

private abbrev ovrSymBType? : SymVal → Option SymTy
  | .symB _ ty_s => some ty_s
  | _ => none

private abbrev ovrLoanShrSnap? : SymVal → Option SymVal
  | .loanShr _ snap => some snap
  | _ => none

/-- Restore leaf types at `.symB σ ty_s` inside `τ : SymTy` (`[P1-XM-3]`). -/
def restoreValRegions (krate : Crate) (v : SymVal) (τ : SymTy) : SymTy :=
  match τ with
  | .pattern base pat =>
    match ovrSymBType? v with
    | some ty_s =>
      if ty_s.eqUpToErasedRegions (.pattern base pat) then ty_s
      else .pattern (restoreValRegions krate v base) pat
    | none => .pattern (restoreValRegions krate v base) pat
  | _ =>
    match v, τ with
    | .symB _ ty_s, _ => ty_s
    | .box inner, .box innerTy => .box (restoreValRegions krate inner innerTy)
    | .borrowMut _ inner, .ref ρ innerTy .Mut =>
      .ref ρ (restoreValRegions krate inner innerTy) .Mut
    | .loanShr _ snap, _ => restoreValRegions krate snap τ
    | .tuple fs, .tuple τs =>
      if fs.length == τs.length then
        .tuple ((fs.attach.zip τs).map fun ⟨⟨f, hf⟩, t⟩ =>
          have := list_mem_sizeOf_lt hf
          restoreValRegions krate f t)
      else τ
    | .array _ (e₀ :: _), .array et' len =>
      .array (restoreValRegions krate e₀ et') len
    | .slice _ (e₀ :: _), .slice et' =>
      .slice (restoreValRegions krate e₀ et')
    | .slice _ (e₀ :: _), .array et' len =>
      .array (restoreValRegions krate e₀ et') len
    | _, _ => τ
termination_by (sizeOf v, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)

private theorem ovr_eqUpToErasedRegions_refl (τ : SymTy) : τ.eqUpToErasedRegions τ = true := by
  rw [eqUpToErasedRegions_iff, EqUpToRegions]

private theorem ovr_eqUpToErasedRegions_of_eqErasedRegionsB {t₁ t₂ : SymTy}
    (h : eqErasedRegionsB t₁ t₂ = true) : t₁.eqUpToErasedRegions t₂ = true := by
  simpa [eqErasedRegionsB, SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions] using h

private theorem ovr_restoreValRegions_zip_map (krate : Crate) (fs : List SymVal) (τs : List SymTy) :
    ((fs.attach.zip τs).map fun (p : {x : SymVal // x ∈ fs} × SymTy) => restoreValRegions krate p.1.1 p.2) =
      (fs.zip τs).map fun p => restoreValRegions krate p.1 p.2 := by
  induction fs generalizing τs with
  | nil => simp
  | cons f fs ih =>
    cases τs with
    | nil => simp
    | cons t ts =>
      simp only [List.attach_cons, List.zip_cons_cons, List.map_cons]
      congr 1; simp only [List.zip_map_left, List.map_map, Function.comp_def]; exact ih ts

private theorem ovr_restoreValRegions_leaf_eq (krate : Crate) (v : SymVal)
    (h : match v with | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => True | _ => False) :
    ∀ τ : SymTy, restoreValRegions krate v τ = τ
  | .pattern b p => by
    rw [restoreValRegions.eq_def]
    cases v with
    | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
      exact congrArg (SymTy.pattern · p) (ovr_restoreValRegions_leaf_eq krate _ trivial b)
    | _ => simp at h
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => by
    rw [restoreValRegions.eq_def]
    cases v with
    | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
    | _ => simp at h

theorem restoreValRegions_eqUpToErasedRegions {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ {fuel : Nat} {v : SymVal} {τ : SymTy},
      valMatchesErasedTy krate opaqueAdts v τ fuel = true →
      (restoreValRegions krate v τ).eqUpToErasedRegions τ = true
  | 0, _, _, hm => by simp [valMatchesErasedTy] at hm
  | fuel' + 1, v, .pattern base pat, hm => by
    rw [valMatchesErasedTy.eq_def] at hm; dsimp only at hm
    rw [restoreValRegions.eq_def]; dsimp only
    cases v with
    | symB σ ty_s =>
      dsimp only
      cases hd : ty_s.eqUpToErasedRegions (.pattern base pat) with
      | true => exact hd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hf : eqErasedRegionsB ty_s (.pattern base pat) = false := by
          rw [eqErasedRegionsB]; simpa [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions] using hd
        simp only [hf, Bool.false_or] at hm
        have ih := restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih ⊢
        simpa [SymTy.eraseAllRegions, SymTy.substRegion] using ih
    | bot t => rw [ovr_restoreValRegions_leaf_eq krate (.bot t) trivial base]; exact ovr_eqUpToErasedRegions_refl _
    | loanMut ℓ t => rw [ovr_restoreValRegions_leaf_eq krate (.loanMut ℓ t) trivial base]; exact ovr_eqUpToErasedRegions_refl _
    | sym σ t => rw [ovr_restoreValRegions_leaf_eq krate (.sym σ t) trivial base]; exact ovr_eqUpToErasedRegions_refl _
    | ignored t => rw [ovr_restoreValRegions_leaf_eq krate (.ignored t) trivial base]; exact ovr_eqUpToErasedRegions_refl _
    | _ =>
      simp only [Bool.false_or] at hm
      have ih := restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
      rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih ⊢
      simpa [SymTy.eraseAllRegions, SymTy.substRegion] using ih
  | fuel' + 1, v, .box innerTy, hm => by
    cases v with
    | symB _ ty_s =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact ovr_eqUpToErasedRegions_of_eqErasedRegionsB hm
    | box inner =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      have ih := restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
      rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih ⊢
      simpa [SymTy.eraseAllRegions, SymTy.substRegion] using ih
    | loanShr _ snap =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
    | _ => (try cases ‹List SymVal›) <;> (rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _)
  | fuel' + 1, v, .ref ρ innerTy rk, hm => by
    cases v with
    | symB _ ty_s =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact ovr_eqUpToErasedRegions_of_eqErasedRegionsB hm
    | borrowMut _ inner =>
      cases rk with
      | Shared => rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _
      | Mut =>
        rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
        have ih := restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih ⊢
        simpa [SymTy.eraseAllRegions, SymTy.substRegion] using ih
    | loanShr _ snap =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
    | _ => (try cases ‹List SymVal›) <;> (rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _)
  | fuel' + 1, v, .tuple τs, hm => by
    cases v with
    | symB _ ty_s =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact ovr_eqUpToErasedRegions_of_eqErasedRegionsB hm
    | tuple fs =>
      rw [valMatchesErasedTy.eq_def] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [restoreValRegions.eq_def]; simp only [hm.1, beq_self_eq_true, ↓reduceIte, ovr_restoreValRegions_zip_map]
      rw [eqUpToErasedRegions_iff, EqUpToRegions]
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, ovr_map_attach_substRegion, SymTy.tuple.injEq, List.map_map, Function.comp_def]
      have hlen0 : fs.length = τs.length := hm.1
      have hm_all : ∀ p ∈ fs.zip τs, valMatchesErasedTy krate opaqueAdts p.1 p.2 fuel' = true :=
        fun p hp => List.all_eq_true.mp hm.2 p hp
      clear hm
      induction fs generalizing τs with
      | nil => cases τs with | nil => rfl | cons _ _ => simp at hlen0
      | cons f fs ih_f =>
        cases τs with
        | nil => simp at hlen0
        | cons t ts =>
          have hlen : fs.length = ts.length := Nat.succ.inj hlen0
          simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
          have ih1 := restoreValRegions_eqUpToErasedRegions (fuel := fuel') (hm_all (f, t) (.head _))
          rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih1
          exact ⟨ih1, ih_f ts hlen (fun p hp => hm_all p (.tail _ hp))⟩
    | loanShr _ snap =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
    | _ => (try cases ‹List SymVal›) <;> (rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _)
  | fuel' + 1, v, .array et' len, hm => by
    cases v with
    | symB _ ty_s =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact ovr_eqUpToErasedRegions_of_eqErasedRegionsB hm
    | array _ es =>
      cases es with
      | nil => rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _
      | cons e₀ es' =>
        rw [valMatchesErasedTy.eq_def] at hm; simp only [Bool.and_eq_true, List.all_eq_true] at hm
        rw [restoreValRegions.eq_def]; dsimp only
        have ih := restoreValRegions_eqUpToErasedRegions (fuel := fuel') (hm.2 e₀ (.head _))
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih ⊢
        simpa [SymTy.eraseAllRegions, SymTy.substRegion] using ih
    | slice _ _ => rw [valMatchesErasedTy.eq_def] at hm; simp at hm
    | loanShr _ snap =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
    | _ => (try cases ‹List SymVal›) <;> (rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _)
  | fuel' + 1, v, .slice et', hm => by
    cases v with
    | symB _ ty_s =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact ovr_eqUpToErasedRegions_of_eqErasedRegionsB hm
    | slice _ es =>
      cases es with
      | nil => rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _
      | cons e₀ es' =>
        rw [valMatchesErasedTy.eq_def] at hm; simp only [Bool.and_eq_true, List.all_eq_true] at hm
        rw [restoreValRegions.eq_def]; dsimp only
        have ih := restoreValRegions_eqUpToErasedRegions (fuel := fuel') (hm.2 e₀ (.head _))
        rw [eqUpToErasedRegions_iff, EqUpToRegions] at ih ⊢
        simpa [SymTy.eraseAllRegions, SymTy.substRegion] using ih
    | loanShr _ snap =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
    | _ => (try cases ‹List SymVal›) <;> (rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _)
  | fuel' + 1, v, .scalar _, hm | fuel' + 1, v, .adt _ _ _ _ _, hm | fuel' + 1, v, .rawPtr _ _, hm
  | fuel' + 1, v, .fnDef _ _, hm | fuel' + 1, v, .fnPtr _ _, hm | fuel' + 1, v, .typeVar _, hm
  | fuel' + 1, v, .traitType _ _, hm | fuel' + 1, v, .never, hm => by
    cases v with
    | symB _ ty_s =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact ovr_eqUpToErasedRegions_of_eqErasedRegionsB hm
    | loanShr _ snap =>
      rw [valMatchesErasedTy.eq_def] at hm; rw [restoreValRegions.eq_def]
      exact restoreValRegions_eqUpToErasedRegions (fuel := fuel') hm
    | _ => (try cases ‹List SymVal›) <;> (rw [restoreValRegions.eq_def]; dsimp only; exact ovr_eqUpToErasedRegions_refl _)
termination_by fuel v _ => (fuel, sizeOf v)

/-- Strip outer `.loanShr` wrappers to inspect the underlying value constructor. -/
def unwrapLoanShr : SymVal → SymVal
  | .loanShr _ snap => unwrapLoanShr snap
  | v => v

/-- Compatibility side-condition on `.adt`/`.array`/`.slice`/`.pattern` nodes for `symBOrigTyOk_restoreValRegions`
    (satisfied automatically when `v.hasNoSymB = true` or `.symB` lives under top-level/`.box`/`.borrowMut`/`.loanShr`/`.tuple`). -/
def RestoreValRegionsAdtArrCompat (krate : Crate) (v : SymVal) (τ : SymTy) : Prop :=
  match τ with
  | .pattern base pat =>
    match ovrSymBType? v, ovrLoanShrSnap? v with
    | some ty_s, _ => ty_s.eqUpToErasedRegions (.pattern base pat) = true
    | none, some snap =>
      (∀ σ ty_s, unwrapLoanShr snap ≠ .symB σ ty_s) ∧
        RestoreValRegionsAdtArrCompat krate v base
    | none, none => RestoreValRegionsAdtArrCompat krate v base
  | _ =>
    match v, τ with
    | .box inner, .box innerTy => RestoreValRegionsAdtArrCompat krate inner innerTy
    | .borrowMut _ inner, .ref _ innerTy .Mut => RestoreValRegionsAdtArrCompat krate inner innerTy
    | .loanShr _ snap, _ => RestoreValRegionsAdtArrCompat krate snap τ
    | .tuple fs, .tuple τs =>
      fs.length = τs.length ∧
      ∀ p ∈ fs.attach.zip τs,
        have := list_mem_sizeOf_lt p.1.2
        RestoreValRegionsAdtArrCompat krate p.1.1 p.2
    | .tuple fs, .adt id rs ts cs trs =>
      match structFieldSymTys? krate id rs ts cs trs with
      | some fTys =>
        ∀ p ∈ fs.attach.zip fTys,
          have := list_mem_sizeOf_lt p.1.2
          p.1.1.hasNoSymB = true ∨ (RestoreValRegionsAdtArrCompat krate p.1.1 p.2 ∧ restoreValRegions krate p.1.1 p.2 = p.2)
      | none => True
    | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
      if tyId == tyId' then
        match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | some vTys =>
          ∀ p ∈ fs.attach.zip vTys,
            have := list_mem_sizeOf_lt p.1.2
            p.1.1.hasNoSymB = true ∨ (RestoreValRegionsAdtArrCompat krate p.1.1 p.2 ∧ restoreValRegions krate p.1.1 p.2 = p.2)
        | none => True
      else True
    | .array et (e₀ :: es'), .array et' _ =>
      have : sizeOf e₀ < 1 + sizeOf et + (1 + sizeOf e₀ + sizeOf es') := by omega
      RestoreValRegionsAdtArrCompat krate e₀ et' ∧
      ∀ e : {x : SymVal // x ∈ es'},
        have : sizeOf e.1 < 1 + sizeOf et + (1 + sizeOf e₀ + sizeOf es') := by
          have := list_mem_sizeOf_lt e.2; omega
        e.1.hasNoSymB = true ∨ (RestoreValRegionsAdtArrCompat krate e.1 et' ∧ restoreValRegions krate e.1 et' = restoreValRegions krate e₀ et')
    | .slice et (e₀ :: es'), .slice et' | .slice et (e₀ :: es'), .array et' _ =>
      have : sizeOf e₀ < 1 + sizeOf et + (1 + sizeOf e₀ + sizeOf es') := by omega
      RestoreValRegionsAdtArrCompat krate e₀ et' ∧
      ∀ e : {x : SymVal // x ∈ es'},
        have : sizeOf e.1 < 1 + sizeOf et + (1 + sizeOf e₀ + sizeOf es') := by
          have := list_mem_sizeOf_lt e.2; omega
        e.1.hasNoSymB = true ∨ (RestoreValRegionsAdtArrCompat krate e.1 et' ∧ restoreValRegions krate e.1 et' = restoreValRegions krate e₀ et')
    | _, _ => True
termination_by (sizeOf v, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; (try simp only [SymVal.array.sizeOf_spec, SymVal.slice.sizeOf_spec, List.cons.sizeOf_spec]); omega)

private theorem ovr_mem_attach_zip {α β : Type} :
    ∀ (xs : List α) (ys : List β) (x : α) (y : β), (x, y) ∈ xs.zip ys →
      ∃ hx : x ∈ xs, (⟨x, hx⟩, y) ∈ xs.attach.zip ys
  | [], _, _, _, hp => by simp at hp
  | _, [], _, _, hp => by simp at hp
  | _ :: xs, _ :: ys, x, y, hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with ⟨rfl, rfl⟩ | htl
    · refine ⟨List.Mem.head _, ?_⟩; simp
    · obtain ⟨hx, hmem⟩ := ovr_mem_attach_zip xs ys x y htl
      refine ⟨List.Mem.tail _ hx, ?_⟩
      simp only [List.attach_cons, List.zip_cons_cons, List.mem_cons]
      refine Or.inr ?_; rw [List.zip_map_left]; exact List.mem_map_of_mem hmem

private theorem ovr_symBOrigTyOk_pattern_iff (krate : Crate) (Γ_symB : SymBValEnv) :
    ∀ (v : SymVal) (base : SymTy) (pat : TypePattern),
      (∀ σ ty_s, unwrapLoanShr v ≠ .symB σ ty_s) →
      (SymBOrigTyOk krate Γ_symB v (.pattern base pat) ↔ SymBOrigTyOk krate Γ_symB v base)
  | .symB σ ty_s, _, _, h => False.elim (h σ ty_s rfl)
  | .loanShr _ snap, base, pat, h => by
    conv => lhs; rw [SymBOrigTyOk.eq_def]
    conv => rhs; rw [SymBOrigTyOk.eq_def]
    exact ovr_symBOrigTyOk_pattern_iff krate Γ_symB snap base pat h
  | .box _, _, _, _ | .borrowMut _ _, _, _, _ | .tuple _, _, _, _ | .variant _ _ _ _, _, _, _
  | .array _ _, _, _, _ | .slice _ _, _, _, _ | .bot _, _, _, _ | .loanMut _ _, _, _, _
  | .ignored _, _, _, _ | .sym _ _, _, _, _ | .bool _, _, _, _ | .int _ _, _, _, _
  | .char _, _, _, _ | .fnDef _, _, _, _ | .boxDerefPtr _ _, _, _, _ | .borrowShr _ _, _, _, _
  | .borrowRes _ _, _, _, _ | .borrowFake _, _, _, _ => by
    conv => lhs; rw [SymBOrigTyOk.eq_def]
    conv => rhs; rw [SymBOrigTyOk.eq_def]
    try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
    try exact Iff.rfl

theorem symBOrigTyOk_restoreValRegions (krate : Crate) (Γ_symB : SymBValEnv) :
    ∀ (v : SymVal) (τ : SymTy),
      RestoreValRegionsAdtArrCompat krate v τ →
      (∀ σ ty_s, symValContainsSymBTy σ ty_s v → ∀ e, Γ_symB.get? σ = some e → e.origTy = ty_s) →
      SymBOrigTyOk krate Γ_symB v (restoreValRegions krate v τ)
  | .symB σ ty_s, τ, hcompat, hB => by
    have heq : restoreValRegions krate (.symB σ ty_s) τ = ty_s := by
      cases τ with
      | pattern base pat =>
        rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
        rw [restoreValRegions.eq_def]; try dsimp only
        simp only [hcompat, ↓reduceIte]
      | _ => rw [restoreValRegions.eq_def]
    rw [heq, SymBOrigTyOk.eq_def]; try dsimp only
    exact hB σ ty_s .symB
  | .loanShr ℓ snap, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.loanShr ℓ snap) (.pattern base pat) =
          .pattern (restoreValRegions krate (.loanShr ℓ snap) base) pat := by
        rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.loanShr ℓ snap) _ pat hcompat.1]
      exact ih hcompat.2
    | _ =>
      rw [RestoreValRegionsAdtArrCompat.eq_def] at hcompat; try dsimp only at hcompat
      rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only
      exact symBOrigTyOk_restoreValRegions krate Γ_symB snap _ hcompat (fun σ ty_s hs => hB σ ty_s (.loanShr hs))
  | .box inner, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.box inner) (.pattern base pat) =
          .pattern (restoreValRegions krate (.box inner) base) pat := by rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.box inner) _ pat (fun _ _ h => by cases h)]
      exact ih hcompat
    | box innerTy =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.box inner) (.box innerTy) =
          .box (restoreValRegions krate inner innerTy) := by rw [restoreValRegions.eq_def]
      rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
      exact symBOrigTyOk_restoreValRegions krate Γ_symB inner innerTy hcompat (fun σ ty_s hs => hB σ ty_s (.box hs))
    | _ =>
      rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial
  | .borrowMut ℓ inner, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.borrowMut ℓ inner) (.pattern base pat) =
          .pattern (restoreValRegions krate (.borrowMut ℓ inner) base) pat := by rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.borrowMut ℓ inner) _ pat (fun _ _ h => by cases h)]
      exact ih hcompat
    | ref ρ innerTy rk =>
      cases rk with
      | Shared =>
        have hres : restoreValRegions krate (.borrowMut ℓ inner) (.ref ρ innerTy .Shared) = .ref ρ innerTy .Shared := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial
      | Mut =>
        rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
        have hres : restoreValRegions krate (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) =
            .ref ρ (restoreValRegions krate inner innerTy) .Mut := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
        exact symBOrigTyOk_restoreValRegions krate Γ_symB inner innerTy hcompat (fun σ ty_s hs => hB σ ty_s (.borrowMut hs))
    | _ =>
      rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial
  | .tuple fs, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.tuple fs) (.pattern base pat) =
          .pattern (restoreValRegions krate (.tuple fs) base) pat := by rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.tuple fs) _ pat (fun _ _ h => by cases h)]
      exact ih hcompat
    | tuple τs =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      rcases hcompat with ⟨hlen, hcm⟩
      have hres : restoreValRegions krate (.tuple fs) (.tuple τs) =
          .tuple ((fs.zip τs).map fun p => restoreValRegions krate p.1 p.2) := by
        rw [restoreValRegions.eq_def]; simp only [hlen, beq_self_eq_true, ↓reduceIte, ovr_restoreValRegions_zip_map]
      rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
      have hrec : ∀ p ∈ fs.zip τs, SymBOrigTyOk krate Γ_symB p.1 (restoreValRegions krate p.1 p.2) := fun ⟨f, t⟩ hp => by
        obtain ⟨hf, hp'⟩ := ovr_mem_attach_zip fs τs f t hp
        have _hsz : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        exact symBOrigTyOk_restoreValRegions krate Γ_symB f t (hcm (⟨f, hf⟩, t) hp') (fun σ ty_s hs => hB σ ty_s (.tuple hf hs))
      clear hres hlen hcm hB
      induction fs generalizing τs with
      | nil => cases τs <;> simp [SymBOrigTyOkList]
      | cons f gs ih_l =>
        cases τs with
        | nil => simp [SymBOrigTyOkList]
        | cons t ts =>
          simp only [List.zip_cons_cons, List.map_cons, SymBOrigTyOkList]
          exact ⟨hrec (f, t) (.head _), ih_l ts (fun p hp => hrec p (.tail _ hp))⟩
    | adt id rs ts cs trs =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.tuple fs) (.adt id rs ts cs trs) = .adt id rs ts cs trs := by rw [restoreValRegions.eq_def]
      rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
      cases hf : structFieldSymTys? krate id rs ts cs trs with
      | none => try trivial
      | some fTys =>
        rw [hf] at hcompat; try dsimp only at hcompat ⊢
        have hrec : ∀ p ∈ fs.zip fTys, SymBOrigTyOk krate Γ_symB p.1 p.2 := fun ⟨f, t⟩ hp => by
          obtain ⟨hf_mem, hp'⟩ := ovr_mem_attach_zip fs fTys f t hp
          have _hsz : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf_mem
          rcases hcompat (⟨f, hf_mem⟩, t) hp' with hno | ⟨hc, he⟩
          · exact symBOrigTyOk_of_hasNoSymB krate Γ_symB f t hno
          · exact he ▸ symBOrigTyOk_restoreValRegions krate Γ_symB f t hc (fun σ ty_s hs => hB σ ty_s (.tuple hf_mem hs))
        clear hres hf hcompat hB
        induction fs generalizing fTys with
        | nil => cases fTys <;> simp [SymBOrigTyOkList]
        | cons f gs ih_l =>
          cases fTys with
          | nil => simp [SymBOrigTyOkList]
          | cons t ts =>
            rw [SymBOrigTyOkList]
            exact ⟨hrec (f, t) (.head _), ih_l ts (fun p hp => hrec p (.tail _ hp))⟩
    | _ =>
      rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial
  | .variant tyId vid disc fs, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.variant tyId vid disc fs) (.pattern base pat) =
          .pattern (restoreValRegions krate (.variant tyId vid disc fs) base) pat := by rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.variant tyId vid disc fs) _ pat (fun _ _ h => by cases h)]
      exact ih hcompat
    | adt tyId' rs ts cs trs =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.variant tyId vid disc fs) (.adt tyId' rs ts cs trs) = .adt tyId' rs ts cs trs := by rw [restoreValRegions.eq_def]
      rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
      by_cases hty : (tyId == tyId') = true
      · simp only [hty, ↓reduceIte] at hcompat ⊢
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => try trivial
        | some vTys =>
          rw [hen] at hcompat; try dsimp only at hcompat ⊢
          have hrec : ∀ p ∈ fs.zip vTys, SymBOrigTyOk krate Γ_symB p.1 p.2 := fun ⟨f, t⟩ hp => by
            obtain ⟨hf_mem, hp'⟩ := ovr_mem_attach_zip fs vTys f t hp
            have _hsz : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf_mem
            rcases hcompat (⟨f, hf_mem⟩, t) hp' with hno | ⟨hc, he⟩
            · exact symBOrigTyOk_of_hasNoSymB krate Γ_symB f t hno
            · exact he ▸ symBOrigTyOk_restoreValRegions krate Γ_symB f t hc (fun σ ty_s hs => hB σ ty_s (.variant hf_mem hs))
          clear hres hen hcompat hB
          induction fs generalizing vTys with
          | nil => cases vTys <;> simp [SymBOrigTyOkList]
          | cons f gs ih_l =>
            cases vTys with
            | nil => simp [SymBOrigTyOkList]
            | cons t ts =>
              rw [SymBOrigTyOkList]
              exact ⟨hrec (f, t) (.head _), ih_l ts (fun p hp => hrec p (.tail _ hp))⟩
      · have hf : (tyId == tyId') = false := Bool.eq_false_iff.mpr hty
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; try trivial
    | _ =>
      rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial
  | .array et es, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.array et es) (.pattern base pat) =
          .pattern (restoreValRegions krate (.array et es) base) pat := by rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.array et es) _ pat (fun _ _ h => by cases h)]
      exact ih hcompat
    | array et' len =>
      cases hes : es with
      | nil =>
        have hres : restoreValRegions krate (.array et []) (.array et' len) = .array et' len := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; simp [SymBOrigTyOkList]
      | cons e₀ es' =>
        have _hsz0 : sizeOf e₀ < sizeOf es := by subst hes; simp_wf; omega
        rw [hes, RestoreValRegionsAdtArrCompat.eq_def] at hcompat; try dsimp only at hcompat
        have hres : restoreValRegions krate (.array et (e₀ :: es')) (.array et' len) =
            .array (restoreValRegions krate e₀ et') len := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
        rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList]
        refine ⟨symBOrigTyOk_restoreValRegions krate Γ_symB e₀ et' hcompat.1
          (fun σ ty_s hs => hB σ ty_s (hes ▸ .array (.head _) hs)), ?_⟩
        have hrec : ∀ e ∈ es', SymBOrigTyOk krate Γ_symB e (restoreValRegions krate e₀ et') := fun e he => by
          have _hsz : sizeOf e < sizeOf es := by have := list_mem_sizeOf_lt he; subst hes; simp_wf; omega
          rcases hcompat.2 ⟨e, he⟩ with hno | ⟨hc, heq⟩
          · exact symBOrigTyOk_of_hasNoSymB krate Γ_symB e _ hno
          · exact heq ▸ symBOrigTyOk_restoreValRegions krate Γ_symB e et' hc
              (fun σ ty_s hs => hB σ ty_s (hes ▸ .array (.tail _ he) hs))
        clear hres hcompat hB hes _hsz0
        induction es' with
        | nil => simp [SymBOrigTyOkList]
        | cons e es'' ih_l =>
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList]
          exact ⟨hrec e (.head _), ih_l (fun g hg => hrec g (.tail _ hg))⟩
    | _ =>
      cases es <;> (rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial)
  | .slice et es, τ, hcompat, hB => by
    induction τ with
    | pattern base pat ih =>
      rw [RestoreValRegionsAdtArrCompat] at hcompat; try dsimp only at hcompat
      have hres : restoreValRegions krate (.slice et es) (.pattern base pat) =
          .pattern (restoreValRegions krate (.slice et es) base) pat := by rw [restoreValRegions.eq_def]
      rw [hres, ovr_symBOrigTyOk_pattern_iff krate Γ_symB (.slice et es) _ pat (fun _ _ h => by cases h)]
      exact ih hcompat
    | slice et' =>
      cases hes : es with
      | nil =>
        have hres : restoreValRegions krate (.slice et []) (.slice et') = .slice et' := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; simp [SymBOrigTyOkList]
      | cons e₀ es' =>
        have _hsz0 : sizeOf e₀ < sizeOf es := by subst hes; simp_wf; omega
        rw [hes, RestoreValRegionsAdtArrCompat.eq_def] at hcompat; try dsimp only at hcompat
        have hres : restoreValRegions krate (.slice et (e₀ :: es')) (.slice et') =
            .slice (restoreValRegions krate e₀ et') := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
        rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList]
        refine ⟨symBOrigTyOk_restoreValRegions krate Γ_symB e₀ et' hcompat.1
          (fun σ ty_s hs => hB σ ty_s (hes ▸ .slice (.head _) hs)), ?_⟩
        have hrec : ∀ e ∈ es', SymBOrigTyOk krate Γ_symB e (restoreValRegions krate e₀ et') := fun e he => by
          have _hsz : sizeOf e < sizeOf es := by have := list_mem_sizeOf_lt he; subst hes; simp_wf; omega
          rcases hcompat.2 ⟨e, he⟩ with hno | ⟨hc, heq⟩
          · exact symBOrigTyOk_of_hasNoSymB krate Γ_symB e _ hno
          · exact heq ▸ symBOrigTyOk_restoreValRegions krate Γ_symB e et' hc
              (fun σ ty_s hs => hB σ ty_s (hes ▸ .slice (.tail _ he) hs))
        clear hres hcompat hB hes _hsz0
        induction es' with
        | nil => simp [SymBOrigTyOkList]
        | cons e es'' ih_l =>
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList]
          exact ⟨hrec e (.head _), ih_l (fun g hg => hrec g (.tail _ hg))⟩
    | array et' len =>
      cases hes : es with
      | nil =>
        have hres : restoreValRegions krate (.slice et []) (.array et' len) = .array et' len := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; simp [SymBOrigTyOkList]
      | cons e₀ es' =>
        have _hsz0 : sizeOf e₀ < sizeOf es := by subst hes; simp_wf; omega
        rw [hes, RestoreValRegionsAdtArrCompat.eq_def] at hcompat; try dsimp only at hcompat
        have hres : restoreValRegions krate (.slice et (e₀ :: es')) (.array et' len) =
            .array (restoreValRegions krate e₀ et') len := by rw [restoreValRegions.eq_def]
        rw [hres, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]
        rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList]
        refine ⟨symBOrigTyOk_restoreValRegions krate Γ_symB e₀ et' hcompat.1
          (fun σ ty_s hs => hB σ ty_s (hes ▸ .slice (.head _) hs)), ?_⟩
        have hrec : ∀ e ∈ es', SymBOrigTyOk krate Γ_symB e (restoreValRegions krate e₀ et') := fun e he => by
          have _hsz : sizeOf e < sizeOf es := by have := list_mem_sizeOf_lt he; subst hes; simp_wf; omega
          rcases hcompat.2 ⟨e, he⟩ with hno | ⟨hc, heq⟩
          · exact symBOrigTyOk_of_hasNoSymB krate Γ_symB e _ hno
          · exact heq ▸ symBOrigTyOk_restoreValRegions krate Γ_symB e et' hc
              (fun σ ty_s hs => hB σ ty_s (hes ▸ .slice (.tail _ he) hs))
        clear hres hcompat hB hes _hsz0
        induction es' with
        | nil => simp [SymBOrigTyOkList]
        | cons e es'' ih_l =>
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList]
          exact ⟨hrec e (.head _), ih_l (fun g hg => hrec g (.tail _ hg))⟩
    | _ =>
      cases es <;> (rw [restoreValRegions.eq_def, SymBOrigTyOk.eq_def]; try dsimp only [ovsStripPatterns, ovsStripPatternsCore]; try trivial)
  | .bot _, τ, _, _ | .loanMut _ _, τ, _, _ | .ignored _, τ, _, _ | .sym _ _, τ, _, _
  | .bool _, τ, _, _ | .int _ _, τ, _, _ | .char _, τ, _, _ | .fnDef _, τ, _, _
  | .boxDerefPtr _ _, τ, _, _ | .borrowShr _ _, τ, _, _ | .borrowRes _ _, τ, _, _ | .borrowFake _, τ, _, _ => by
    rw [SymBOrigTyOk.eq_def]; try dsimp only; try trivial
termination_by v τ => (sizeOf v, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; (try simp only [SymVal.tuple.sizeOf_spec, SymVal.variant.sizeOf_spec,
        SymVal.array.sizeOf_spec, SymVal.slice.sizeOf_spec, List.cons.sizeOf_spec]); omega)

private theorem ovr_eqUpToErasedRegions_trans {t₁ t₂ t₃ : SymTy}
    (h12 : t₁.eqUpToErasedRegions t₂ = true) (h23 : t₂.eqUpToErasedRegions t₃ = true) :
    t₁.eqUpToErasedRegions t₃ = true :=
  (eqUpToErasedRegions_iff _ _).mpr (((eqUpToErasedRegions_iff _ _).mp h12).trans ((eqUpToErasedRegions_iff _ _).mp h23))

private theorem ovr_ovsStripPatternsCore_eqUpToErasedRegions (t₁ t₂ : SymTy)
    (heq : t₁.eqUpToErasedRegions t₂ = true) :
    (ovsStripPatternsCore t₁).eqUpToErasedRegions (ovsStripPatternsCore t₂) = true := by
  induction t₁ generalizing t₂ with
  | pattern b₁ pat ih =>
    obtain ⟨b₂, rfl, hbeq⟩ := ovr_eqUpToErasedRegions_pattern_left heq
    simpa [ovsStripPatternsCore] using ih b₂ hbeq
  | _ =>
    cases t₂ with
    | pattern _ _ => obtain ⟨_, h, _⟩ := ovr_eqUpToErasedRegions_pattern_right heq; cases h
    | _ => simpa [ovsStripPatternsCore] using heq

private theorem ovr_eqUpToErasedRegions_symm {t₁ t₂ : SymTy}
    (h : t₁.eqUpToErasedRegions t₂ = true) : t₂.eqUpToErasedRegions t₁ = true :=
  (eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp h).symm

private theorem ovr_not_slice_eqUpToErasedRegions_array {el₁ el₂ : SymTy} {len : Nat}
    (h : (SymTy.slice el₁).eqUpToErasedRegions (.array el₂ len) = true) : False := by
  rw [eqUpToErasedRegions_iff, EqUpToRegions] at h; simp [SymTy.eraseAllRegions, SymTy.substRegion] at h

private theorem ovr_isPlain_noSymB_noBorrowMut :
    ∀ {v : SymVal}, v.isPlain = true → v.hasNoSymB = true ∧ ∀ ℓ, v.containsBorrowMut ℓ = false := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ =>
    intro _; exact ⟨by simp [SymVal.hasNoSymB], fun _ => by simp [SymVal.containsBorrowMut]⟩
  | bot _ | ignored _ | loanMut _ _ | loanShr _ _ _ | borrowMut _ _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ =>
    intro h; simp [SymVal.isPlain] at h
  | box inner ih =>
    intro h; have ⟨h1, h2⟩ := ih (by simpa [SymVal.isPlain] using h)
    exact ⟨by simpa [SymVal.hasNoSymB] using h1, fun ℓ => by simpa [SymVal.containsBorrowMut] using h2 ℓ⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at h
    refine ⟨?_, fun ℓ => ?_⟩
    · simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false, true_implies]
      intro ⟨f, hf⟩; exact (ih f hf (h ⟨f, hf⟩)).1
    · simp only [SymVal.containsBorrowMut, List.any_eq_false, List.mem_attach, Bool.not_eq_true, true_implies]
      intro ⟨f, hf⟩; exact (ih f hf (h ⟨f, hf⟩)).2 ℓ

private theorem ovr_array_eqUpToErasedRegions_len {el₁ el₂ : SymTy} {len₁ len₂ : Nat}
    (h : (SymTy.array el₁ len₁).eqUpToErasedRegions (.array el₂ len₂) = true) : len₁ = len₂ := by
  rw [eqUpToErasedRegions_iff, EqUpToRegions] at h
  simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.array.injEq] at h; exact h.2

private theorem ovr_cast_trans_symm {A B C : Type} (h₁ : A = B) (h₂ : B = C) (x : B) :
    cast (h₁.trans h₂) (cast h₁.symm x) = cast h₂ x :=
  eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

private theorem ovr_evalSymVal_symB_symLeaf_aux {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) {vals_symB : SymValEnv ctx} (γt : LLBCThreadId)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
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
    {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1) :
    ∀ (σ σ₁ : SymId) (τ_b τ₁ : SymTy), v = .symB σ τ_b →
      SymStateContainsEnvSymBTy Ω σ τ_b → Ω.containsSymB σ →
      ∀ (e : SymBValEntry), Γ_symB.get? σ = some e → e.valSym = .sym σ₁ τ₁ →
      (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore τ) = true →
      ∀ (b : SymValBinding T GF Eff pc) (v_llbc : LLBCVal)
        (H_τ : HiTyRel T GF Eff pc) (hres_τ : env.resolve? τ = some H_τ),
        Γ.get? σ₁ = some b →
        b.H.semInterp.resolvedTy.ty = H_τ.semInterp.resolvedTy.ty →
        b.H.ownRel γt b.val v_llbc ⊢@{IProp GF}
          ∃ a_hi : H_τ.HiTy, ⌜bridge.rel τ H_τ hres_τ a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc := by
  refine
    @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω env_exec.vals
      (fun v τ a_l1 _ =>
        ∀ (σ σ₁ : SymId) (τ_b τ₁ : SymTy), v = .symB σ τ_b →
          SymStateContainsEnvSymBTy Ω σ τ_b → Ω.containsSymB σ →
          ∀ (e : SymBValEntry), Γ_symB.get? σ = some e → e.valSym = .sym σ₁ τ₁ →
          (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore τ) = true →
          ∀ (b : SymValBinding T GF Eff pc) (v_llbc : LLBCVal)
            (H_τ : HiTyRel T GF Eff pc) (hres_τ : env.resolve? τ = some H_τ),
            Γ.get? σ₁ = some b →
            b.H.semInterp.resolvedTy.ty = H_τ.semInterp.resolvedTy.ty →
            b.H.ownRel γt b.val v_llbc ⊢@{IProp GF}
              ∃ a_hi : H_τ.HiTy, ⌜bridge.rel τ H_τ hres_τ a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      v τ a_l1 heval
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `symB`
    intro σ τ' τ₀ a' hget heqTy heq_car σ' σ₁ τ_b τ₁ hv hc hΩ_sb e hget_e hev_sym hst_eq b v_llbc H_τ hres_τ hgb hty_eq
    obtain ⟨rfl, rfl⟩ := SymVal.symB.inj hv
    rcases coh.symBCoherent σ τ' hc with
      ⟨e₀, a_b, heq_e, hget_e₀, heq_orig, henv_b, hev_e⟩ |
      ⟨elemTy', len, e₀, _, _, _, rfl, heq_orig, hget_e₀, _, _, _, _, _⟩
    · rw [hget_e] at hget_e₀; cases hget_e₀
      rw [henv_b] at hget; injection hget with ha'; subst a_b
      have heq_eτ : e.origTy.eqUpToErasedRegions τ₀ = true := heq_orig ▸ heqTy
      have hres_orig : env.resolve? e.origTy = some H_τ := (hEraseRes heq_eτ).trans hres_τ
      have hev_sym_cast : EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB (.sym σ₁ τ₁) e.origTy (cast heq_e.symm a') := by
        rw [← hev_sym]; exact hev_e
      have hsb_coh : OvrSymBindingCoh env ctx bridge Γ vals_symB σ₁ τ₁ :=
        coh.symBPlainSymCoherent σ e σ₁ τ₁ hΩ_sb hget_e (Or.inl (by rw [hev_sym]; exact .sym))
      refine (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglobSig (Ω.withGhostStaticLoans extShrLoans) Γ vals_symB γt
        hEraseRes hEraseCoh hPatternTy hev_sym_cast σ₁ τ₁ rfl hsb_coh b v_llbc H_τ hres_orig hgb hty_eq).trans ?_
      iintro ⟨%a_hi, %hrel_o, Hown⟩
      iexists a_hi; isplitr
      · ipureintro; rw [← ovr_cast_trans_symm heq_e heq_car a']
        exact hEraseCoh heq_eτ (heq_e.trans heq_car) H_τ hres_orig hres_τ (cast heq_e.symm a') a_hi hrel_o
      · iexact Hown
    · rw [hget_e] at hget_e₀; cases hget_e₀
      have hs1 := ovr_ovsStripPatternsCore_eqUpToErasedRegions _ _ heq_orig
      have hs2 := ovr_ovsStripPatternsCore_eqUpToErasedRegions _ _ heqTy
      have hs3 := ovr_eqUpToErasedRegions_trans (ovr_eqUpToErasedRegions_symm hs1) (ovr_eqUpToErasedRegions_trans hst_eq (ovr_eqUpToErasedRegions_symm hs2))
      exact False.elim (ovr_not_slice_eqUpToErasedRegions_array (ovr_eqUpToErasedRegions_symm hs3))
  · intros; contradiction
  · -- `symBSliceAsArray`
    intro σ elemTy' elemTy len a' hget heqTy heq_car σ' σ₁ τ_b τ₁ hv hc hΩ_sb e hget_e hev_sym hst_eq b v_llbc H_τ hres_τ hgb hty_eq
    obtain ⟨rfl, rfl⟩ := SymVal.symB.inj hv
    rcases coh.symBCoherent σ (.slice elemTy') hc with
      ⟨e₀, _, _, hget_e₀, heq_orig, _, _⟩ |
      ⟨elemTy₀, len₀, e₀, _, a_arr, heq_e, hs_eq, heq_orig, hget_e₀, _, harr, _, _, hev_e⟩
    · rw [hget_e] at hget_e₀; cases hget_e₀
      rw [heq_orig] at hst_eq
      exact False.elim (ovr_not_slice_eqUpToErasedRegions_array hst_eq)
    · rw [hget_e] at hget_e₀; cases hget_e₀
      cases hs_eq
      have hlen_eq : len₀ = len := by
        have hs1 := ovr_ovsStripPatternsCore_eqUpToErasedRegions _ _ heq_orig
        have hs3 := ovr_eqUpToErasedRegions_trans (ovr_eqUpToErasedRegions_symm hs1) hst_eq
        exact ovr_array_eqUpToErasedRegions_len hs3
      subst hlen_eq
      rw [harr] at hget; injection hget with ha'; subst ha'
      have heq_arr : (SymTy.array elemTy' len₀).eqUpToErasedRegions (.array elemTy len₀) = true := by
        simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq]
        congr 1; exact (eqUpToErasedRegions_iff _ _).mp heqTy
      have heq_eτ : e.origTy.eqUpToErasedRegions (.array elemTy len₀) = true :=
        ovr_eqUpToErasedRegions_trans heq_orig heq_arr
      have hres_orig : env.resolve? e.origTy = some H_τ := (hEraseRes heq_eτ).trans hres_τ
      have hev_sym_cast : EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB (.sym σ₁ τ₁) e.origTy (cast heq_e.symm a_arr) := by
        rw [← hev_sym]; exact hev_e
      have hsb_coh : OvrSymBindingCoh env ctx bridge Γ vals_symB σ₁ τ₁ :=
        coh.symBPlainSymCoherent σ e σ₁ τ₁ hΩ_sb hget_e (Or.inl (by rw [hev_sym]; exact .sym))
      refine (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglobSig (Ω.withGhostStaticLoans extShrLoans) Γ vals_symB γt
        hEraseRes hEraseCoh hPatternTy hev_sym_cast σ₁ τ₁ rfl hsb_coh b v_llbc H_τ hres_orig hgb hty_eq).trans ?_
      iintro ⟨%a_hi, %hrel_o, Hown⟩
      iexists a_hi; isplitr
      · ipureintro; rw [← ovr_cast_trans_symm heq_e heq_car a_arr]
        exact hEraseCoh heq_eτ (heq_e.trans heq_car) H_τ hres_orig hres_τ (cast heq_e.symm a_arr) a_hi hrel_o
      · iexact Hown
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `pattern`
    intro v₀ base pat a₀ hbase heq_pat ih σ σ₁ τ_b τ₁ hv hc hΩ_sb e hget_e hev_sym hst_eq b v_llbc H_τ hres_τ hgb hty_eq
    have hres0 := hres_τ
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_pattern] at hres0
    cases hb : resolveSymHiTyRel? env base with
    | none => rw [hb] at hres0; cases hres0
    | some H_base =>
      have hpty := hPatternTy base pat H_base H_τ hb hres_τ
      have hst_base : (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore base) = true := by
        simpa [ovsStripPatternsCore] using hst_eq
      refine (ih σ σ₁ τ_b τ₁ hv hc hΩ_sb e hget_e hev_sym hst_base b v_llbc H_base hb hgb (hty_eq.trans hpty)).trans ?_
      iintro ⟨%b_base, %hrel_base, Hown_base⟩
      have hcast_eq : cast heq_pat a₀ = cast (ctx.carrier_pattern base pat).symm a₀ := rfl
      rw [hcast_eq]
      iapply (adtCoh.pattern_pack_rel γt base pat H_base H_τ hb hres_τ a₀ b_base v_llbc hrel_base)
      iexact Hown_base
  · intros; contradiction
  · intros; contradiction
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

private theorem ovr_evalSymVal_symB_aux {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) {vals_symB : SymValEnv ctx} (γt : LLBCThreadId)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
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
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1) :
    ∀ (σ : SymId) (τ_b : SymTy), v = .symB σ τ_b →
      SymStateContainsEnvSymBTy Ω σ τ_b →
      Ω.containsSymB σ →
      (∀ e : SymBValEntry, Γ_symB.get? σ = some e →
        e.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e.valSym = [] ∧
        (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore τ) = true) →
      ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) (H : HiTyRel T GF Eff pc)
        (hres : env.resolve? τ = some H),
        OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊢@{IProp GF}
          ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc := by
  refine
    @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω env_exec.vals
      (fun v τ a_l1 _ =>
        ∀ (σ : SymId) (τ_b : SymTy), v = .symB σ τ_b →
          SymStateContainsEnvSymBTy Ω σ τ_b →
          Ω.containsSymB σ →
          (∀ e : SymBValEntry, Γ_symB.get? σ = some e →
            e.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e.valSym = [] ∧
            (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore τ) = true) →
          ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) (H : HiTyRel T GF Eff pc)
            (hres : env.resolve? τ = some H),
            OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊢@{IProp GF}
              ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      v τ a_l1 heval
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `symB`
    intro σ τ' τ₀ a' hget heqTy heq_car σ' τ_b hv hc hΩ_sb hpl F v_llbc H hres
    obtain ⟨rfl, rfl⟩ := SymVal.symB.inj hv
    rcases coh.symBCoherent σ τ' hc with
      ⟨e, a_b, heq_e, hget_e, heq_orig, henv_b, hev_e⟩ |
      ⟨elemTy', len, e, _, _, _, rfl, heq_orig, hget_e, _, _, _, _, _⟩
    · rw [henv_b] at hget; injection hget with ha'; subst a_b
      obtain ⟨h_isPl, h_nbd, _⟩ := hpl e hget_e
      have heq_eτ : e.origTy.eqUpToErasedRegions τ₀ = true :=
        heq_orig ▸ heqTy
      have hres_orig : env.resolve? e.origTy = some H := (hEraseRes heq_eτ).trans hres
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ' τ₀ v_llbc).1.trans ?_
      iintro ⟨%e', %hget', Hinner_core, _Hsb⟩
      rw [hget_e] at hget'; cases hget'
      ihave Hinner := (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap e.valSym τ₀ v_llbc
        (ovr_isPlain_noSymB_noBorrowMut h_isPl).1 (ovr_isPlain_noSymB_noBorrowMut h_isPl).2).1 $$ Hinner_core
      ihave Horig := ovr_ownValLoanFrac_plain_eqUpToErasedRegions env L Γ Γ_symB S γt
        hEraseRes e.valSym h_isPl h_nbd e.fracMap τ₀ e.origTy v_llbc
        (ovr_eqUpToErasedRegions_symm heq_eτ) $$ Hinner
      icases (ovr_ownValLoanFrac_evalSymVal_rec opaqueAdts env ctx bridge adtCoh sglobSig (Ω.withGhostStaticLoans extShrLoans) Γ Γ_symB S L
        vals_symB γt hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves hEnumResolves
        hev_e h_isPl h_nbd (fun σ₁ τ₁ hs => coh.symBPlainSymCoherent σ e σ₁ τ₁ hΩ_sb hget_e (Or.inl hs))
        e.fracMap v_llbc H hres_orig) $$ Horig with ⟨%a_hi, %hrel_o, Hown⟩
      iexists a_hi; isplitr
      · ipureintro; rw [← ovr_cast_trans_symm heq_e heq_car a']
        exact hEraseCoh heq_eτ (heq_e.trans heq_car) H hres_orig hres (cast heq_e.symm a') a_hi hrel_o
      · iexact Hown
    · have hs1 := ovr_ovsStripPatternsCore_eqUpToErasedRegions _ _ heq_orig
      have hs2 := ovr_ovsStripPatternsCore_eqUpToErasedRegions _ _ heqTy
      have hs3 := ovr_eqUpToErasedRegions_trans (ovr_eqUpToErasedRegions_symm hs1)
        (ovr_eqUpToErasedRegions_trans (hpl e hget_e).2.2 (ovr_eqUpToErasedRegions_symm hs2))
      exact False.elim (ovr_not_slice_eqUpToErasedRegions_array (ovr_eqUpToErasedRegions_symm hs3))
  · intros; contradiction
  · -- `symBSliceAsArray`
    intro σ elemTy' elemTy len a' hget heqTy heq_car σ' τ_b hv hc hΩ_sb hpl F v_llbc H hres
    obtain ⟨rfl, rfl⟩ := SymVal.symB.inj hv
    rcases coh.symBCoherent σ (.slice elemTy') hc with
      ⟨e, _, _, hget_e, heq_orig, _, _⟩ |
      ⟨elemTy₀, len₀, e, _, a_arr, heq_e, hs_eq, heq_orig, hget_e, _, harr, _, _, hev_e⟩
    · have hs3 := heq_orig ▸ (hpl e hget_e).2.2
      exact False.elim (ovr_not_slice_eqUpToErasedRegions_array hs3)
    · cases hs_eq
      have hlen_eq : len₀ = len := by
        have hs1 := ovr_ovsStripPatternsCore_eqUpToErasedRegions _ _ heq_orig
        have hs3 := ovr_eqUpToErasedRegions_trans (ovr_eqUpToErasedRegions_symm hs1) (hpl e hget_e).2.2
        exact ovr_array_eqUpToErasedRegions_len hs3
      subst hlen_eq
      rw [harr] at hget; injection hget with ha'; subst ha'
      obtain ⟨h_isPl, h_nbd, _⟩ := hpl e hget_e
      have heq_arr : (SymTy.array elemTy' len₀).eqUpToErasedRegions (.array elemTy len₀) = true := by
        simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq]
        congr 1; exact (eqUpToErasedRegions_iff _ _).mp heqTy
      have heq_eτ : e.origTy.eqUpToErasedRegions (.array elemTy len₀) = true :=
        ovr_eqUpToErasedRegions_trans heq_orig heq_arr
      have hres_orig : env.resolve? e.origTy = some H := (hEraseRes heq_eτ).trans hres
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ (.slice elemTy') (.array elemTy len₀) v_llbc).1.trans ?_
      iintro ⟨%e', %hget', Hinner_core, _Hsb⟩
      rw [hget_e] at hget'; cases hget'
      ihave Hinner := (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap e.valSym (.array elemTy len₀) v_llbc
        (ovr_isPlain_noSymB_noBorrowMut h_isPl).1 (ovr_isPlain_noSymB_noBorrowMut h_isPl).2).1 $$ Hinner_core
      ihave Horig := ovr_ownValLoanFrac_plain_eqUpToErasedRegions env L Γ Γ_symB S γt
        hEraseRes e.valSym h_isPl h_nbd e.fracMap (.array elemTy len₀) e.origTy v_llbc
        (ovr_eqUpToErasedRegions_symm heq_eτ) $$ Hinner
      icases (ovr_ownValLoanFrac_evalSymVal_rec opaqueAdts env ctx bridge adtCoh sglobSig (Ω.withGhostStaticLoans extShrLoans) Γ Γ_symB S L
        vals_symB γt hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves hEnumResolves
        hev_e h_isPl h_nbd (fun σ₁ τ₁ hs => coh.symBPlainSymCoherent σ e σ₁ τ₁ hΩ_sb hget_e (Or.inl hs))
        e.fracMap v_llbc H hres_orig) $$ Horig with ⟨%a_hi, %hrel_o, Hown⟩
      iexists a_hi; isplitr
      · ipureintro; rw [← ovr_cast_trans_symm heq_e heq_car a_arr]
        exact hEraseCoh heq_eτ (heq_e.trans heq_car) H hres_orig hres (cast heq_e.symm a_arr) a_hi hrel_o
      · iexact Hown
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `pattern`
    intro v₀ base pat a₀ hbase heq_pat ih σ τ_b hv hc hΩ_sb hpl F v_llbc H hres
    refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b (.pattern base pat) v_llbc).1.trans ?_
    iintro ⟨%e', %hget', Hinner_core, Hsb⟩
    obtain ⟨h_isPl, h_nbd, hst_eq⟩ := hpl e' hget'
    ihave Hinner := (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e'.fracMap e'.valSym (.pattern base pat) v_llbc
      (ovr_isPlain_noSymB_noBorrowMut h_isPl).1 (ovr_isPlain_noSymB_noBorrowMut h_isPl).2).1 $$ Hinner_core
    by_cases hsym : ∃ σ₁ τ₁, e'.valSym = .sym σ₁ τ₁
    · rcases hsym with ⟨σ₁, τ₁, he_sym⟩
      irevert Hinner; rw [he_sym]; iintro Hinner
      icases (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt e'.fracMap σ₁ τ₁ (.pattern base pat) v_llbc hres).1 $$ Hinner with
        ⟨%a_hi, %hb_p, Hown⟩
      obtain ⟨b, hgb, rfl, rfl⟩ := hb_p
      iapply (ovr_evalSymVal_symB_symLeaf_aux opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
        env_exec γt coh hEraseRes hEraseCoh hPatternTy (.pattern hbase heq_pat) σ σ₁ τ_b τ₁
        hv hc hΩ_sb e' hget' he_sym hst_eq b v_llbc b.H hres hgb rfl)
      iexact Hown
    · have hnot : ∀ t ℓ σ₀ snap, e'.valSym ≠ .bot t ∧ e'.valSym ≠ .loanMut ℓ t ∧ e'.valSym ≠ .ignored t ∧
          e'.valSym ≠ .sym σ₀ t ∧ e'.valSym ≠ .symB σ₀ t ∧ e'.valSym ≠ .loanShr ℓ snap := by
        intro t ℓ σ₀ snap
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at h_isPl
        · simp [SymVal.isPlain] at h_isPl
        · simp [SymVal.isPlain] at h_isPl
        · simp [SymVal.isPlain] at h_isPl
        · exact hsym ⟨σ₀, t, h⟩
        · simp [SymVal.isPlain] at h_isPl
        · simp [SymVal.isPlain] at h_isPl
      have hres0 := hres
      dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_pattern] at hres0
      cases hb : resolveSymHiTyRel? env base with
      | none => rw [hb] at hres0; cases hres0
      | some H_base =>
        ihave Hbase_v := (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt e'.fracMap e'.valSym base pat v_llbc hnot).1 $$ Hinner
        ihave Hbase_v_core := OwnValLoanFrac_to_core_false env L Γ Γ_symB S γt e'.fracMap e'.valSym base v_llbc
          (ovr_isPlain_noSymB_noBorrowMut h_isPl).1 $$ Hbase_v
        ihave Hbase_sb := (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ τ_b base v_llbc hget').2 $$ [Hbase_v_core Hsb]
        · iframe Hbase_v_core Hsb
        have hpl_base : ∀ e : SymBValEntry, Γ_symB.get? σ = some e →
            e.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e.valSym = [] ∧
            (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore base) = true := fun e hg => by
          have hh := hpl e hg; exact ⟨hh.1, hh.2.1, by simpa [ovsStripPatternsCore] using hh.2.2⟩
        icases (ih σ τ_b hv hc hΩ_sb hpl_base F v_llbc H_base hb) $$ Hbase_sb with ⟨%b_base, %hrel_base, Hown_base⟩
        have hcast_eq : cast heq_pat a₀ = cast (ctx.carrier_pattern base pat).symm a₀ := rfl
        rw [hcast_eq]
        iapply (adtCoh.pattern_pack_rel γt base pat H_base H hb hres a₀ b_base v_llbc hrel_base)
        iexact Hown_base
  · intros; contradiction
  · intros; contradiction
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

/-- Bridge `.symB σ τ_b` under `SymEnvCoherence ... env_exec vals_symB` (using `coh.symBCoherent`,
    `coh.symBPlainSymCoherent` on `vals_symB`, and region-erasure invariance) to `(a_hi : H.HiTy)`
    satisfying `bridge.rel τ H hres a_l1 a_hi` and `H.ownRel γt a_hi v_llbc` (covering `symB`,
    `symBSliceAsArray` after unsized `endMutLoan`, and `pattern` with zero `e.origTy = τ` or
    `hnoSliceCoerce` premises). -/
theorem OwnValLoanFrac_evalSymVal_symB_to_hiOwnRel {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) {vals_symB : SymValEnv ctx} (γt : LLBCThreadId)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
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
    {σ : SymId} {τ_b τ : SymTy} {a_l1 : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.symB σ τ_b) τ a_l1)
    (hc : SymStateContainsEnvSymBTy Ω σ τ_b)
    (hpl : ∀ e : SymBValEntry, Γ_symB.get? σ = some e →
      e.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e.valSym = [] ∧
      (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore τ) = true)
    (F : BorShrFracMap) (v_llbc : LLBCVal) {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? τ = some H) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊢@{IProp GF}
      ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc := by
  have hΩ_sb : Ω.containsSymB σ := by
    have toSB : ∀ {v : SymVal}, symValContainsSymBTy σ τ_b v → v.containsSymB σ = true := by
      intro v hv; induction hv with
      | symB => simp [SymVal.containsSymB]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
      | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
        simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, hm, ih⟩
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, snap, hsn, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, toSB hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, toSB hv⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
        ⟨.borrowMut ℓ v, hbm, by simpa [AbsProjEntry.containsSymB] using toSB hv⟩⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
        ⟨.loanShr ℓ snap, hsn, by simpa [AbsProjEntry.containsSymB] using toSB hv⟩⟩)
  exact ovr_evalSymVal_symB_aux opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
    env_exec γt coh hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves hEnumResolves
    heval σ τ_b rfl hc hΩ_sb hpl F v_llbc H hres

end UnsizedEndAndEvalSymVal

/-! ## Section 4: Silent Surface Sanity Canaries -/

section SurfaceCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
      (polyTy : PolyTyId) (p p' : MrPlace) (t' : TyApp),
      C.insideBorrowMut = false → C.insideLoanShr = false → C.noSlice = true →
      OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ polyTy v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (_repl : LLBCVal → LLBCVal),
          (LLBC.HasHolePlace env.hκ.toInstCtx (TyApp.ofPoly env.hκ.toInstCtx polyTy) p v_llbc C.toValHole t' p' v_sub -∗
            OwnTyAppPlace env L Γ Γ_symB S γt (F.atCtx C) p' v_hole τ_sub t' v_sub) := by
  intro env L Γ Γ_symB S γt C τ F v_hole v_llbc polyTy p p' t' hnb hns hnsl
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValCtxShape_of_OwnValLoanFrac_noSlice env L Γ Γ_symB S γt C τ F v_hole v_llbc hnb hns hnsl) $$ Hfrac with
    ⟨Hfrac', %τ_sub, %v_sub, %repl, %hshape⟩
  iexists τ_sub, v_sub, repl
  iintro Hhole
  ihave Hfoc := (OwnValPlace_focus_ctx env hshape Γ Γ_symB γt F v_hole polyTy p t' p') $$ Hhole
  icases Hfoc $$ [Hfrac' Hpl] with ⟨Hsub, _⟩
  · unfold OwnValPlace; iframe Hfrac' Hpl
  · iexact Hsub

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
      (σ : SymId) (elemTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
      {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
      (br : TupleSemBridge pc fs tupSem),
      env.resolve? (.tuple elemTys) = some (tupleHiTyRelWithSem fs tupSem br) →
      FieldHiListResolved env elemTys fs →
      σs.Nodup → σs.length = elemTys.length →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.tuple elemTys)) (.tuple elemTys) v_llbc ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (a_hi : fs.HiTy),
          ⌜Γ.Binds σ (tupleHiTyRelWithSem fs tupSem br) a_hi ∧
            (∀ s, s ∉ σs → Γ'.get? s = Γ.get? s) ∧
            BindSymFieldHiList env Γ' σs elemTys fs a_hi⌝ ∗
          OwnValLoanFrac env L Γ' Γ_symB S γt F'
            (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) (.tuple elemTys) v_llbc :=
  fun env L Γ Γ_symB S γt F F' σ elemTys σs v_llbc _ _ br hres hres_fs hnd hlen =>
    OwnValLoanFrac_expandSymTuple env L Γ Γ_symB S γt F F' σ elemTys σs v_llbc br hres hres_fs hnd hlen

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (krate : Crate) (fd : FunDecl) (opaqueAdts : List TypeDeclId)
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (_adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
      (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (env_exec : SymExecEnv ctx) (vals_symB : SymValEnv ctx) (γt : LLBCThreadId)
      {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare},
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans →
      (∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂) →
      (∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
        (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
        (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
        (a₁ : ctx.carrier τ₁) (b : H.HiTy),
        bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b) →
      (∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
        env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
        H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty) →
      (∀ elems H, elems ≠ [] → env.resolve? (.tuple elems) = some H →
        ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
          (br : TupleSemBridge pc fs tupSem),
          H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs) →
      (∀ id rs ts cs trs fieldTys H,
        structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
        env.resolve? (.adt id rs ts cs trs) = some H →
        ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
          (br : TupleSemBridge pc fs tupSem),
          structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
          ∃ (_iso : HiTyRelIso H (tupleHiTyRelWithSem fs tupSem br)),
            FieldHiListResolved env fieldTys fs) →
      (∀ id vid disc rs ts cs trs vd fieldTys H,
        enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
        env.resolve? (.adt id rs ts cs trs) = some H →
        ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
          (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
          (vars[vidFin]).disc = disc ∧
          enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
          ∃ (_iso : HiTyRelIso H (enumHiTyRelWithSem vars hne enumSem br)),
            FieldHiListResolved env fieldTys (vars[vidFin]).fields) →
      ∀ {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1 →
        v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
        (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) {H : HiTyRel T GF Eff pc}
          (hres : env.resolve? τ = some H),
          OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
            ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc :=
  fun _ _ _ env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L env_exec _ γt {_}
      coh hEraseRes hEraseCoh hPatternTy hTup hStruct hEnum _ _ _ heval hpl hnbd hSyms F v_llbc _ hres =>
    OwnValLoanFrac_evalSymVal_to_hiOwnRel _ env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
      env_exec γt coh hEraseRes hEraseCoh hPatternTy hTup hStruct hEnum heval hpl hnbd hSyms F v_llbc hres

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (krate : Crate) (fd : FunDecl) (opaqueAdts : List TypeDeclId)
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (_adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
      (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (env_exec : SymExecEnv ctx) (vals_symB : SymValEnv ctx) (γt : LLBCThreadId)
      {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare},
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans →
      (∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂) →
      (∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
        (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
        (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
        (a₁ : ctx.carrier τ₁) (b : H.HiTy),
        bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b) →
      (∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
        env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
        H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty) →
      (∀ elems H, elems ≠ [] → env.resolve? (.tuple elems) = some H →
        ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
          (br : TupleSemBridge pc fs tupSem),
          H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs) →
      (∀ id rs ts cs trs fieldTys H,
        structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
        env.resolve? (.adt id rs ts cs trs) = some H →
        ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
          (br : TupleSemBridge pc fs tupSem),
          structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
          ∃ (_iso : HiTyRelIso H (tupleHiTyRelWithSem fs tupSem br)),
            FieldHiListResolved env fieldTys fs) →
      (∀ id vid disc rs ts cs trs vd fieldTys H,
        enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
        env.resolve? (.adt id rs ts cs trs) = some H →
        ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
          (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
          (vars[vidFin]).disc = disc ∧
          enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
          ∃ (_iso : HiTyRelIso H (enumHiTyRelWithSem vars hne enumSem br)),
            FieldHiListResolved env fieldTys (vars[vidFin]).fields) →
      ∀ {σ : SymId} {τ_b τ : SymTy} {a_l1 : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.symB σ τ_b) τ a_l1 →
        SymStateContainsEnvSymBTy Ω σ τ_b →
        (∀ e : SymBValEntry, Γ_symB.get? σ = some e →
          e.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e.valSym = [] ∧
          (ovsStripPatternsCore e.origTy).eqUpToErasedRegions (ovsStripPatternsCore τ) = true) →
        ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) {H : HiTyRel T GF Eff pc}
          (hres : env.resolve? τ = some H),
          OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊢@{IProp GF}
            ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc :=
  fun _ _ _ env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L env_exec _ γt {_}
      coh hEraseRes hEraseCoh hPatternTy hTup hStruct hEnum {_} {_} {_} {_} heval hc hpl F v_llbc {_} hres =>
    OwnValLoanFrac_evalSymVal_symB_to_hiOwnRel _ env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
      env_exec γt coh hEraseRes hEraseCoh hPatternTy hTup hStruct hEnum heval hc hpl F v_llbc hres

end SurfaceCanaries

end Aeneas.IrisWP