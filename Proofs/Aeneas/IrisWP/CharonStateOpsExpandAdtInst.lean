/-
  Phase-2 `ExpandAdtB3aHooks` Concrete Instantiation over `CharonFunStaticWf` & Native 20-Conjunct `CharonStateInterpBody`
  (`Aeneas.IrisWP.CharonStateOpsExpandAdtInst`, Milestone `M49a` / Phase 2).

  Pre-staged for promotion into `Proofs/Aeneas/IrisWP/CharonStateOpsExpandAdtInst.lean`
  (`≤ 3,450` LoC, `0` `sorry`s, `0` banned tokens, ZERO false runtime/static assumptions `[P1-B107-1..9]`):
  1. **Section 1 (`CharonAdtStaticWf` & Concrete `mkExpandAdtEnvCoherent` / `mkExpandSymBEnvCoherent`)**:
     - `CharonAdtStaticWf`: isolates ONLY the 3 minimal crate/resolver static obligations beyond
       `CharonFunStaticWf sc ac` (`aliasFuel_le`, `adtCodecEraseCoh`, `tuple_unpack_rel`) — zero
       `symTyNoSlice`, zero `resolve_noBorrows`, zero `resolve_pattern_eq`, zero `resolve_*_shape`.
     - `mkExpandAdtEnvCoherent`: concretely constructs all 4 fields of `ExpandAdtEnvCoherent sc`,
       discharging `tuple_ok` and `adt_ok` (structs + 1-variant enums) independently of `v_llbc`.
     - `mkExpandSymBEnvCoherent`: concretely constructs all 10 fields of `ExpandSymBEnvCoherent sc`.
  2. **Section 2 (Unconditional Pure & `SlotRes` Helpers)**:
     - `expandAdt_evalSymVal_symB_of_coh`, `expandAdt_tupleSlotRes_of_noProjLoans`,
       `expandAdt_prePackAdtReady_of_noProjLoans`.
  3. **Section 3 (Concrete `mkExpandAdtB3aHooks` & `ReorgOneWithEnv_expandAdt_sound_ofStaticWf{_ext}`)**:
     - Builds slim 4-field `ExpandAdtB3aHooks GF sc` directly from `CharonFunStaticWf sc ac`,
       `CharonAdtStaticWf sc`, and minimal `ExpandAdtUpstreamDelta sc` (`[P1-B107-6]`-synced).
  4. **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingInst
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdt

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg hiding TypePattern FnPtr
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonAdtStaticWf` & Concrete `mkExpandAdtEnvCoherent` / `mkExpandSymBEnvCoherent` (`M49a`) -/

section ConcreteAdtStaticBridge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Minimal crate/resolver static obligations beyond `CharonFunStaticWf sc ac` needed to
    construct `ExpandAdtEnvCoherent sc`, `ExpandSymBEnvCoherent sc`, and `AdtCodecEraseCoh`
    (`[P1-B107-1..9]`, `[P1-B115-4]`: `16 ≤ aliasFuel`, zero `symTyNoSlice`, zero `resolve_*_shape`). -/
structure CharonAdtStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  aliasFuel_le : 16 ≤ sc.ctx.aliasFuel
  adtCodecEraseCoh : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx
  tuple_unpack_rel :
    ∀ (elems : List SymTy) (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem) (hres_fs : FieldHiListResolved sc.env elems fs)
      (hres_tup : sc.env.resolve? (.tuple elems) = some (tupleHiTyRelWithSem fs tupSem br))
      (a : sc.ctx.carrier (.tuple elems)) (b : fs.HiTy),
      sc.bridge.rel (.tuple elems) (tupleHiTyRelWithSem fs tupSem br) hres_tup a b →
      FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel elems fs hres_fs
        (cast (sc.ctx.carrier_tuple elems) a) b

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_FieldHiListResolved_len_eq {env : HiTypeEnv T GF Eff pc} :
    ∀ {es : List SymTy} {fs : FieldHiList T GF Eff pc},
      FieldHiListResolved env es fs → fs.len = es.length
  | [], .nil, _ => rfl
  | _ :: _, .cons _ _, h => congrArg Nat.succ (eai_FieldHiListResolved_len_eq h.2)
  | [], .cons _ _, h | _ :: _, .nil, h => False.elim h

/-- Concrete constructor for `ExpandAdtEnvCoherent sc` from `CharonFunStaticWf sc ac`
    plus `CharonAdtStaticWf sc`. -/
noncomputable def mkExpandAdtEnvCoherent
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc) :
    ExpandAdtEnvCoherent sc where
  tuple_ok elems H_tup hres hne γt a_l1 a_hi hrel := by
    obtain ⟨fs, tupSem, br, rfl, hres_fs⟩ := hwf.hiBridge.tupResolves elems H_tup hne hres
    refine ⟨fs, hres_fs, a_hi, hadtWf.tuple_unpack_rel elems fs tupSem br hres_fs hres a_l1 a_hi hrel, fun v_llbc => ?_⟩
    cases v_llbc with
    | tuple vs =>
      by_cases hlen : vs.length = elems.length
      · dsimp only [tupleHiTyRelWithSem]; iintro Hown
        iexists vs; isplitr
        · ipureintro; exact ⟨rfl, hlen⟩
        · iexact Hown
      · dsimp only [tupleHiTyRelWithSem]; iintro Hown
        icases fs.ownRelList_wf γt a_hi vs $$ Hown with %hwf_vs
        exfalso; exact hlen (hwf_vs.1.trans (eai_FieldHiListResolved_len_eq hres_fs))
    | _ => dsimp only [tupleHiTyRelWithSem]; iintro %hf; cases hf
  adt_ok id rs ts cs trs var? fieldTys H_adt hadt hres γt a_l1 a_hi hrel := by
    cases hvr : var? with
    | none =>
      have hadt_fuel : structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) :=
        structAdtFields?_fuel_mono hadtWf.aliasFuel_le (hvr ▸ hadt)
      obtain ⟨fs, tupSem, br, hstruct, rfl, hres_fs⟩ :=
        hwf.hiBridge.structResolves id rs ts cs trs fieldTys H_adt hadt_fuel hres
      obtain ⟨tup, hunp, hcar⟩ :=
        hwf.adtCoh.struct_unpack_rel id rs ts cs trs fieldTys fs tupSem br hstruct hres_fs hres a_l1 a_hi hrel
      refine ⟨tup, fs, hres_fs, a_hi, hunp, hcar, fun v_llbc => ?_⟩
      cases v_llbc with
      | tuple vs =>
        by_cases hlen : vs.length = fieldTys.length
        · dsimp only [tupleHiTyRelWithSem]; iintro Hown
          iexists vs; isplitr
          · ipureintro; exact ⟨rfl, hlen⟩
          · iexact Hown
        · dsimp only [tupleHiTyRelWithSem]; iintro Hown
          icases fs.ownRelList_wf γt a_hi vs $$ Hown with %hwf_vs
          exfalso; exact hlen (hwf_vs.1.trans (eai_FieldHiListResolved_len_eq hres_fs))
      | _ => dsimp only [tupleHiTyRelWithSem]; iintro %hf; cases hf
    | some p =>
      rcases p with ⟨vid, disc⟩
      obtain ⟨vd, hvd⟩ := sb_structAdtFields?_enum (hvr ▸ hadt)
      have hen := enumAdtVariantFields?_fuel_mono hadtWf.aliasFuel_le hvd
      obtain ⟨vars, hne, enumSem, br, vidFin, hdisc, henum_eq, rfl, hres_fs⟩ :=
        hwf.hiBridge.enumResolves id vid disc rs ts cs trs vd fieldTys H_adt hen hres
      obtain ⟨hvid, tup, hunp, hcar⟩ :=
        hwf.adtCoh.variant_unpack_rel id vid disc rs ts cs trs fieldTys vars hne enumSem br vidFin hdisc henum_eq hres_fs hres a_l1 a_hi hrel
      rcases a_hi with ⟨k, ak⟩
      dsimp only at hvid hcar hunp; subst hvid
      have hcar' : FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel fieldTys (vars[vidFin]).fields hres_fs tup ak := by
        simpa using hcar
      refine ⟨tup, (vars[vidFin]).fields, hres_fs, ak, hunp, hcar', fun v_llbc => ?_⟩
      cases v_llbc with
      | variant d vs =>
        by_cases hd : d = disc
        · subst hd
          by_cases hlen : vs.length = fieldTys.length
          · simp only [enumHiTyRelWithSem, enumOwnRel, hdisc, beq_self_eq_true, ↓reduceIte]
            iintro Hown; iexists vs; isplitr
            · ipureintro; exact ⟨rfl, hlen⟩
            · iexact Hown
          · simp only [enumHiTyRelWithSem, enumOwnRel, hdisc, beq_self_eq_true, ↓reduceIte]
            iintro Hown
            icases (vars[vidFin]).fields.ownRelList_wf γt ak vs $$ Hown with %hwf_vs
            exfalso; exact hlen (hwf_vs.1.trans (eai_FieldHiListResolved_len_eq hres_fs))
        · have hbeq : ((vars[vidFin]).disc == d) = false := beq_false_of_ne (fun he => hd (he.symm.trans hdisc))
          simp only [enumHiTyRelWithSem, enumOwnRel, hbeq, Bool.false_eq_true, ↓reduceIte]
          iintro %hf; cases hf
      | _ => dsimp only [enumHiTyRelWithSem, enumOwnRel]; iintro %hf; cases hf
  struct_fields_eq id rs ts cs trs fieldTys hadt :=
    hwf.henvKrate ▸ structAdtFields?_to_fieldSymTys hadt
  enum_fields_eq id vid disc rs ts cs trs fieldTys hadt :=
    hwf.henvKrate ▸ structAdtFields?_to_fieldSymTys hadt

/-- Concrete constructor for `ExpandSymBEnvCoherent sc` from `CharonFunStaticWf sc ac`
    plus `CharonAdtStaticWf sc`. -/
noncomputable def mkExpandSymBEnvCoherent
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc) :
    ExpandSymBEnvCoherent sc where
  adtCoh := hwf.adtCoh
  hEraseRes := hwf.hiBridge.eraseRes
  hEraseCoh := hwf.hiBridge.eraseCoh
  hPatternTy := hwf.hiBridge.patternTy
  hTupResolves := hwf.hiBridge.tupResolves
  hStructResolves := hwf.hiBridge.structResolves
  hEnumResolves := hwf.hiBridge.enumResolves
  aliasFuel_le := hadtWf.aliasFuel_le

end ConcreteAdtStaticBridge

/-! ## Section 2: Unconditional Pure & `SlotRes` Helpers (`M49a`) -/

section ConcreteExpandAdtHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem eai_symValContainsSymBTy_plug_hole {σ : SymId} {τ : SymTy} :
    ∀ C₀ : SymValCtx, symValContainsSymBTy σ τ (C₀.plug (.symB σ τ))
  | .hole => .symB
  | .box C₀ => .box (eai_symValContainsSymBTy_plug_hole C₀)
  | .borrowMut _ C₀ => .borrowMut (eai_symValContainsSymBTy_plug_hole C₀)
  | .loanShr _ C₀ => .loanShr (eai_symValContainsSymBTy_plug_hole C₀)
  | .tuple _ C₀ _ => .tuple (by simp) (eai_symValContainsSymBTy_plug_hole C₀)
  | .variant _ _ _ _ C₀ _ => .variant (by simp) (eai_symValContainsSymBTy_plug_hole C₀)
  | .array _ _ C₀ _ => .array (by simp) (eai_symValContainsSymBTy_plug_hole C₀)
  | .slice _ _ C₀ _ => .slice (by simp) (eai_symValContainsSymBTy_plug_hole C₀)

/-- Derives `EvalSymVal` on `wit.Γ_symB.get? σ` directly from `SymEnvCoherence.symBCoherent`
    for any target `t` (`.symHole` or `.absHole`) when `∀ el, ty_old ≠ .slice el`. -/
theorem expandAdt_evalSymVal_symB_of_coh
    (sc : CharonStateCtx T GF Eff pc krate fd) {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {t : SymLoanTarget} {σ : SymId} {ty_old : SymTy}
    (hlook : t.read? Ω = some (.symB σ ty_old)) (hns : ∀ el, ty_old ≠ .slice el) :
    ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier ty_old) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier ty_old),
      wit.Γ_symB.get? σ = some e ∧ env_exec.vals σ ty_old = some a_l1 ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans)
        wit.vals_symB e.valSym e.origTy (cast heq.symm a_l1) := by
  have hmem : SymStateContainsEnvSymBTy Ω σ ty_old := by
    cases t with
    | symHole h_u => cases h_u with
      | localHole x C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
        rw [SymValCtx.extract?_eq_some_iff] at hlook
        exact Or.inl ⟨x, v₀, hx, hlook ▸ eai_symValContainsSymBTy_plug_hole C⟩
      | anonHole u C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
        rw [SymValCtx.extract?_eq_some_iff] at hlook
        exact Or.inr (Or.inl ⟨u, v₀, hu, hlook ▸ eai_symValContainsSymBTy_plug_hole C⟩)
    | absHole aid idx C =>
      simp only [SymLoanTarget.read?] at hlook
      cases hfa : Ω.findAbs? aid <;> simp [hfa] at hlook; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hlook; rename_i e
      rw [Option.bind_eq_some_iff] at hlook; rcases hlook with ⟨vr, hvr, hex⟩
      have hpl := SymValCtx.extract?_eq_some_iff.mp hex
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, ?_⟩)
      cases e <;> simp [AbsProjEntry.loanVal?] at hvr <;> subst hvr
      · cases C <;> simp [SymValCtx.plug] at hpl
      · exact Or.inl ⟨_, vr, List.mem_of_getElem? he, hpl ▸ eai_symValContainsSymBTy_plug_hole C⟩
      · cases C <;> simp [SymValCtx.plug] at hpl
      · exact Or.inr ⟨_, vr, List.mem_of_getElem? he, hpl ▸ eai_symValContainsSymBTy_plug_hole C⟩
  rcases hcoh.symBCoherent σ ty_old hmem with
    ⟨e, a_l1, heq, hg, _, hv, hev⟩ | ⟨el, _, _, _, _, _, _, rfl, _⟩
  · exact ⟨e, a_l1, heq, hg, hv, hev⟩
  · exact absurd rfl (hns el)

/-- Discharges `ExpandAdtTupleSlotRes` whenever `Ω₁.abs` has no `.projLoans σ (.tuple _) _` entries. -/
theorem expandAdt_tupleSlotRes_of_noProjLoans
    (sc : CharonStateCtx T GF Eff pc krate fd) {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {abs : List RegionAbs} {σ : SymId} {σs : List SymId} {elemTys : List SymTy}
    {origTup : rightProdType (elemTys.map sc.ctx.carrier)}
    (hno : ∀ A ∈ abs, ∀ ts' R, .projLoans σ (.tuple ts') R ∉ A.entries) :
    ExpandAdtTupleSlotRes sc.env sc.ctx sc.bridge L γt slotRes U abs σ σs elemTys origTup :=
  ExpandAdtTupleSlotRes.of_noProjLoans hno

/-- Discharges `ExpandAdtPrePackAdtReady` whenever `Ω₁.abs` has no `.projLoans σ (.adt ...) _` entries. -/
theorem expandAdt_prePackAdtReady_of_noProjLoans
    (sc : CharonStateCtx T GF Eff pc krate fd) {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {abs : List RegionAbs} {σ : SymId} {id : TypeDeclId} {rs : List RegionVar}
    {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {vid? : Option VariantId}
    {fieldTys : List SymTy} {origTup : rightProdType (fieldTys.map sc.ctx.carrier)} {σs : List SymId}
    (hno : ∀ A ∈ abs, ∀ id' rs' ts' cs' trs' R, .projLoans σ (.adt id' rs' ts' cs' trs') R ∉ A.entries) :
    ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge L γt slotRes U abs σ id rs ts cs trs vid? fieldTys origTup σs :=
  ExpandAdtPrePackAdtReady.of_noProjLoans hno

end ConcreteExpandAdtHelpers

/-! ## Section 3: Concrete `mkExpandAdtB3aHooks` & `ReorgOneWithEnv_expandAdt_sound_ofStaticWf{_ext}` (`M49a`) -/

section ConcreteExpandAdtInstantiation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Concrete slim `ExpandAdtB3aHooks GF sc` constructed directly from `CharonFunStaticWf sc ac`,
    `CharonAdtStaticWf sc`, and minimal post-`#48` `ExpandAdtUpstreamDelta sc`
    (zero `ExpandAdtB3aSupply`, zero `CharonExpandAdtRuntimeInv`). -/
noncomputable def mkExpandAdtB3aHooks
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc) :
    ExpandAdtB3aHooks GF sc where
  ecoh := mkExpandAdtEnvCoherent hwf hadtWf
  hbcoh := mkExpandSymBEnvCoherent hwf hadtWf
  hadt_erase := hadtWf.adtCodecEraseCoh
  delta := delta

/-- Direct `extPin`-parameterized `ReorgOneWithEnv` soundness theorem from
    `CharonFunStaticWf` + `CharonAdtStaticWf` + `ExpandAdtUpstreamDelta` (`[P1-B107-6]`-synced). -/
theorem ReorgOneWithEnv_expandAdt_sound_ofStaticWf_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisExpand : IsExpandAdtStep sc.ctx sc.sglobSig sc.opaqueAdts hstep)
    (hextPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet slotRes' F_abs',
      (slotRes' = slotRes ∨
        (∃ Ω₁ t σ σ' innerTy h1 h2 h3 h4 h5 h6,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.expandSymBBox (Ω₁ := Ω₁) (t := t) (σ := σ) (σ' := σ') (innerTy := innerTy) h1 h2 h3 h4 h5 h6⟩ ∧
          slotRes' = slotRes.precomp (boxSlotResKey σ σ')) ∨
        (∃ σs : List SymId, (∀ s ∈ σs, Ω.SymFresh s) ∧
          ∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a)) →
      (F_abs' = F_abs ∨ ∃ (Ω₁ : SymState) (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
        (∃ (t : SymLoanTarget) (w : SymVal), (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) ∧
          (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
          t.replaceWithVal? Ω w = some Ω₁) ∧
        (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) ∧
        (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ' τ rs, e' = .projLoans σ' τ rs ∧ Ω.SymFresh σ') ∧
        Ω'.abs = Ω₁.abs.map (fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] }) ∧
        F_abs' = fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L S slotRes' U edges ectx F_abs' shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) :=
  ReorgOneWithEnv_expandAdt_sound_ext sc (mkExpandAdtB3aHooks sc hwf hadtWf delta)
    extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ hstep hisExpand hextPin

/-- Default-hook `ReorgOneWithEnv` soundness theorem from
    `CharonFunStaticWf` + `CharonAdtStaticWf` + `ExpandAdtUpstreamDelta`. -/
theorem ReorgOneWithEnv_expandAdt_sound_ofStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisExpand : IsExpandAdtStep sc.ctx sc.sglobSig sc.opaqueAdts hstep) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_expandAdt_sound sc (mkExpandAdtB3aHooks sc hwf hadtWf delta)
    γt γf fr env_exec TermPost Ψ hstep hisExpand

end ConcreteExpandAdtInstantiation

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section ExpandAdtInstCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

private example
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc) :
    ExpandAdtEnvCoherent sc × ExpandSymBEnvCoherent sc :=
  (mkExpandAdtEnvCoherent hwf hadtWf, mkExpandSymBEnvCoherent hwf hadtWf)

private example
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc) :
    ExpandAdtB3aHooks GF sc :=
  mkExpandAdtB3aHooks sc hwf hadtWf delta

private example
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (h1 : t.read? Ω = some (.sym σ (.box innerTy)))
    (h2 : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (h3 : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (h4 : innerTy.hasBorrows = false ∧ innerTy.isSlice = false) (h5 : Ω.SymFresh σ')
    (h6 : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.box innerTy) with
       | some a_box => pure (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))
       | none => Aeneas.ITree.ub "missing sym box") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_expandAdt_sound_ofStaticWf sc hwf hadtWf delta γt γf fr env_exec TermPost Ψ
    (.expandSymBox h1 h2 h3 h4 h5 h6)
    (.inr (.inr (.inr (.inr (.inl ⟨t, σ, σ', innerTy, h1, h2, h3, h4, h5, h6, rfl⟩)))))

private example
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (h1 : t.read? Ω = some (.sym σ (.tuple elemTys)))
    (h2 : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (h3 : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (h4 : ∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false)
    (h5 : σs.length = elemTys.length) (h6 : σs.Nodup) (h7 : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (h8 : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.tuple elemTys) with
       | none => Aeneas.ITree.ub "missing sym tuple"
       | some a_tup =>
         let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
         match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
         | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
         | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_expandAdt_sound_ofStaticWf sc hwf hadtWf delta γt γf fr env_exec TermPost Ψ
    (.expandSymTuple h1 h2 h3 h4 h5 h6 h7 h8)
    (.inl ⟨t, σ, elemTys, σs, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩)

private example
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ac) (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (h1 : t.read? Ω = some (.symB σ (.tuple elemTys)))
    (h2 : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (h3 : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (h4 : σs.length = elemTys.length) (h5 : σs.Nodup) (h6 : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (h7 : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
        (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true))
    (h8 : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.tuple elemTys) with
       | none => Aeneas.ITree.ub "missing symB tuple"
       | some a_tup =>
         let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
         match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
         | some Γ' => pure (prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys tup (env_exec.withVals (fun _ => Γ')))
         | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr
          { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } env') :=
  ReorgOneWithEnv_expandAdt_sound_ofStaticWf sc hwf hadtWf delta γt γf fr env_exec TermPost Ψ
    (.expandSymBTuple h1 h2 h3 h4 h5 h6 h7 h8)
    (.inr (.inl ⟨Ω₁, t, σ, elemTys, σs, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩))

end ExpandAdtInstCanaries

end Aeneas.IrisWP
