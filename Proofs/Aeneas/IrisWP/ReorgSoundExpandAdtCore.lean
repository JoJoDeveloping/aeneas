/-
  Phase-2 Wave-3B Soundness Core Helpers for ADT / Tuple / Box Symbolic Expansions
  (`Aeneas.IrisWP.ReorgSoundExpandAdtCore`, Milestone `M49a`).

  Sections 1–3 (`≤ 3,450` LoC, `0` `sorry`s, `0` banned tokens):
  1. `ExpandAdtEnvCoherent`, `expand_focus_ctx` (with `e.inner.containsPlainSym`),
     & `BoxDerefPtrCoherence_write_symExpand`
  2. `OwnValLoanFrac_expandSym{Box,Tuple,Struct}` & Phase-2 `valSymBShrFracSum_expandSymB*`
     (`SymBValEntry.inner : SymBInnerSnap`)
  3. `expandProjEntriesF`, `InterpAbsShrDagEager_expandProjEntries`,
     `CallShrWandsBag.remapProjExpand` (`fAbsFreeCoherent`), & `expandAdt_prePack*Backs`
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateDagCombinators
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

/-! ## Section 1: Coherence Predicates, `SymValCtx` Focus/Plug, & `BoxDerefPtrCoherence` -/

section PrelimAndFocus

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Resolver coherence on `(sc.env, sc.ctx, sc.bridge)` for non-empty tuples and transparent
    structs / single-variant enums (`expandSymTuple`, `expandSymStruct`). -/
structure ExpandAdtEnvCoherent (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  tuple_ok :
    ∀ (elems : List SymTy) (H_tup : HiTyRel T GF Eff pc)
      (hres : sc.env.resolve? (.tuple elems) = some H_tup),
      elems ≠ [] →
      ∀ (γt : LLBCThreadId) (a_l1 : sc.ctx.carrier (.tuple elems)) (a_hi : H_tup.HiTy),
        sc.bridge.rel (.tuple elems) H_tup hres a_l1 a_hi →
        ∃ (fs : FieldHiList T GF Eff pc) (hres_fs : FieldHiListResolved sc.env elems fs)
          (b_fs : fs.HiTy),
          FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel elems fs hres_fs
            (cast (sc.ctx.carrier_tuple elems) a_l1) b_fs ∧
          (∀ v_llbc : LLBCVal, H_tup.ownRel γt a_hi v_llbc ⊢@{IProp GF}
            ∃ vs : List LLBCVal, ⌜v_llbc = .tuple vs ∧ vs.length = elems.length⌝ ∗
              fs.ownRelList γt b_fs vs)
  adt_ok :
    ∀ (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
      (trs : List SymTraitRef) (var? : Option (VariantId × Int)) (fieldTys : List SymTy)
      (H_adt : HiTyRel T GF Eff pc)
      (_hadt : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys))
      (hres : sc.env.resolve? (.adt id rs ts cs trs) = some H_adt)
      (γt : LLBCThreadId) (a_l1 : sc.ctx.carrier (.adt id rs ts cs trs)) (a_hi : H_adt.HiTy),
      sc.bridge.rel (.adt id rs ts cs trs) H_adt hres a_l1 a_hi →
      match var? with
      | none =>
        ∃ (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (fs : FieldHiList T GF Eff pc)
          (hres_fs : FieldHiListResolved sc.env fieldTys fs) (b_fs : fs.HiTy),
          sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_l1 = some tup ∧
          FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel fieldTys fs hres_fs tup b_fs ∧
          (∀ v_llbc : LLBCVal, H_adt.ownRel γt a_hi v_llbc ⊢@{IProp GF}
            ∃ vs : List LLBCVal, ⌜v_llbc = .tuple vs ∧ vs.length = fieldTys.length⌝ ∗
              fs.ownRelList γt b_fs vs)
      | some (vid, disc) =>
        ∃ (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (fs : FieldHiList T GF Eff pc)
          (hres_fs : FieldHiListResolved sc.env fieldTys fs) (b_fs : fs.HiTy),
          sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_l1 = some (vid, disc, ⟨fieldTys, tup⟩) ∧
          FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel fieldTys fs hres_fs tup b_fs ∧
          (∀ v_llbc : LLBCVal, H_adt.ownRel γt a_hi v_llbc ⊢@{IProp GF}
            ∃ vs : List LLBCVal, ⌜v_llbc = .variant disc vs ∧ vs.length = fieldTys.length⌝ ∗
              fs.ownRelList γt b_fs vs)
  struct_fields_eq :
    ∀ id rs ts cs trs fieldTys,
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (none, fieldTys) →
      structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys
  enum_fields_eq :
    ∀ id vid disc rs ts cs trs fieldTys,
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (some (vid, disc), fieldTys) →
      enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys

/-- Enclosing `.loanShr ℓ _` loan IDs along a 1-hole `SymValCtx` path. -/
def ctxEnclosesLoanShr (ℓ : LLBC.Loan) : SymValCtx → Bool
  | .hole => false
  | .loanShr ℓ' C => (ℓ' == ℓ) || ctxEnclosesLoanShr ℓ C
  | .box C | .borrowMut _ C | .tuple _ C _ | .variant _ _ _ _ C _
  | .array _ _ C _ | .slice _ _ C _ => ctxEnclosesLoanShr ℓ C

/-- Enclosing `.loanShr ℓ _` loan IDs along a `SymLoanTarget` path. -/
def targetEnclosesLoanShr (ℓ : LLBC.Loan) : SymLoanTarget → Bool
  | .symHole h => ctxEnclosesLoanShr ℓ h.ctx
  | .absHole _ _ C => ctxEnclosesLoanShr ℓ C

theorem ctxEnclosesLoanShr_false_of_not_inside {ℓ : LLBC.Loan} :
    ∀ C : SymValCtx, C.insideLoanShr = false → ctxEnclosesLoanShr ℓ C = false
  | .hole, _ => rfl
  | .loanShr _ _, h => by simp [SymValCtx.insideLoanShr] at h
  | .box C, h | .borrowMut _ C, h | .tuple _ C _, h | .variant _ _ _ _ C _, h
  | .array _ _ C _, h | .slice _ _ C _, h =>
    ctxEnclosesLoanShr_false_of_not_inside C (by simpa [SymValCtx.insideLoanShr] using h)

theorem targetEnclosesLoanShr_false_of_not_inside {ℓ : LLBC.Loan} {t : SymLoanTarget}
    (h : t.insideLoanShr = false) : targetEnclosesLoanShr ℓ t = false := by
  cases t with
  | symHole h₀ => exact ctxEnclosesLoanShr_false_of_not_inside h₀.ctx h
  | absHole _ _ C => exact ctxEnclosesLoanShr_false_of_not_inside C h

/-- Unconditional `tupleHiTyRel` satisfaction of `ExpandAdtEnvCoherent.tuple_ok`. -/
theorem tupleHiTyRel_satisfies_tuple_ok
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {elems : List SymTy} {fs : FieldHiList T GF Eff pc}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    {hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog}
    {htys : sizedFields.map (·.2) = fs.tys}
    {hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true}
    (hres_fs : FieldHiListResolved env elems fs)
    (hres : env.resolve? (.tuple elems) = some (tupleHiTyRel fs sizedFields head hwf htys hnp))
    (γt : LLBCThreadId) (a_l1 : ctx.carrier (.tuple elems))
    (a_hi : (tupleHiTyRel fs sizedFields head hwf htys hnp).HiTy) (v_llbc : LLBCVal)
    (hrel : bridge.rel (.tuple elems) (tupleHiTyRel fs sizedFields head hwf htys hnp) hres a_l1 a_hi) :
    ∃ (fs' : FieldHiList T GF Eff pc) (hres_fs' : FieldHiListResolved env elems fs') (b_fs : fs'.HiTy),
      FieldHiListCarrierRel env ctx bridge.rel elems fs' hres_fs' (cast (ctx.carrier_tuple elems) a_l1) b_fs ∧
      ((tupleHiTyRel fs sizedFields head hwf htys hnp).ownRel γt a_hi v_llbc ⊢@{IProp GF}
        ∃ vs : List LLBCVal, ⌜v_llbc = .tuple vs ∧ vs.length = elems.length⌝ ∗ fs'.ownRelList γt b_fs vs) := by
  refine ⟨fs, hres_fs, a_hi, bridge.rel_tuple elems fs sizedFields head hwf htys hnp hres_fs hres a_l1 a_hi hrel, ?_⟩
  cases v_llbc with
  | tuple vs =>
    have hlen_fs : ∀ {es : List SymTy} {fs₀ : FieldHiList T GF Eff pc},
        FieldHiListResolved env es fs₀ → fs₀.len = es.length := by
      intro es; induction es with
      | nil => intro fs₀ h; cases fs₀ with | nil => rfl | cons _ _ => cases h
      | cons _ _ ih => intro fs₀ h; cases fs₀ with | nil => cases h | cons _ _ => exact congrArg Nat.succ (ih h.2)
    have hlen_own : ∀ (fs₀ : FieldHiList T GF Eff pc) (b₀ : fs₀.HiTy) (vs₀ : List LLBCVal),
        fs₀.ownRelList γt b₀ vs₀ ⊢@{IProp GF} ⌜vs₀.length = fs₀.len⌝ := by
      intro fs₀; induction fs₀ with
      | nil =>
        intro () vs₀; cases vs₀ with
        | nil => iintro _; ipureintro; rfl
        | cons _ _ => dsimp only [FieldHiList.ownRelList]; iintro %hf; cases hf
      | cons _ _ ih =>
        intro (b₁, b₂) vs₀; cases vs₀ with
        | nil => dsimp only [FieldHiList.ownRelList]; iintro %hf; cases hf
        | cons _ _ => dsimp only [FieldHiList.ownRelList, FieldHiList.len]; iintro ⟨_, Ht⟩; icases ih b₂ _ $$ Ht with %hl; ipureintro; exact congrArg Nat.succ hl
    dsimp only [tupleHiTyRel, tupleHiTyRelWithSem]; iintro Hown
    icases hlen_own fs a_hi vs $$ Hown with %hl; iexists vs; isplitr; · { ipureintro; exact ⟨rfl, hl.trans (hlen_fs hres_fs)⟩ }; iexact Hown
  | _ => dsimp only [tupleHiTyRel, tupleHiTyRelWithSem]; iintro %hf; cases hf

/-- Bridge `structAdtFields?` (`Reorg.lean`) to `structFieldSymTys?` / `enumVariantFieldSymTys?` (`OwnValCore.lean`). -/
theorem structAdtFields?_to_fieldSymTys
    {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    (hadt : structAdtFields? krateEnv opaqueAdts id rs ts cs trs = some (var?, fieldTys)) :
    match var? with
    | none => structFieldSymTys? krateEnv id rs ts cs trs = some fieldTys
    | some (vid, disc) => enumVariantFieldSymTys? krateEnv id vid disc rs ts cs trs = some fieldTys := by
  have hadt' := hadt
  dsimp only [structAdtFields?] at hadt'
  cases hop : opaqueAdts.contains id <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hadt'
  · cases htd : (krateEnv.typeDecls[id]?).join <;> simp only [htd] at hadt'
    · cases hadt'
    · rename_i td
      split at hadt'; · cases hadt'
      split at hadt'; · cases hadt'
      cases hkind : td.kind with
      | Struct fields =>
        rw [hkind] at hadt'; dsimp only at hadt'
        split at hadt'; · cases hadt'
        rename_i rawTys hmap
        dsimp only at hadt'
        split at hadt'; · cases hadt'
        rename_i hns
        simp only [Pure.pure] at hadt'
        rcases hadt' with ⟨rfl, rfl⟩
        have hlist : SymTy.ofLLBCTyList? krateEnv 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 = some rawTys := by
          clear htd hkind hadt hns
          induction fields generalizing rawTys with
          | nil => cases hmap; rw [SymTy.ofLLBCTyList?.eq_def]; rfl
          | cons f fs ih =>
            rw [List.map_cons, SymTy.ofLLBCTyList?.eq_def]; dsimp only
            change Option.bind (SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty))
              (fun y => Option.bind _ (fun ys => some (y :: ys))) = some rawTys at hmap
            cases hy : SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty) with
            | none => rw [hy] at hmap; cases hmap
            | some y =>
              rw [hy] at hmap; dsimp only [Option.bind] at hmap
              split at hmap; · cases hmap
              rename_i ys hys; cases hmap; simp [ih ys hys, Pure.pure]
        simp only [structFieldSymTys?, htd, hkind, hlist]
      | Enum vs =>
        rw [hkind] at hadt'
        cases vs with
        | nil => cases hadt'
        | cons vd tl =>
          cases tl with
          | cons _ _ => cases hadt'
          | nil =>
            dsimp only at hadt'
            split at hadt'; · cases hadt'
            rename_i rawTys hmap
            dsimp only at hadt'
            split at hadt'; · cases hadt'
            rename_i hns
            simp only [Pure.pure] at hadt'
            rcases hadt' with ⟨rfl, rfl⟩
            have hlist : SymTy.ofLLBCTyList? krateEnv 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 = some rawTys := by
              clear htd hkind hadt hns
              generalize vd.fields = vfs at hmap ⊢
              induction vfs generalizing rawTys with
              | nil => cases hmap; rw [SymTy.ofLLBCTyList?.eq_def]; rfl
              | cons f fs ih =>
                rw [List.map_cons, SymTy.ofLLBCTyList?.eq_def]; dsimp only
                change Option.bind (SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty))
                  (fun y => Option.bind _ (fun ys => some (y :: ys))) = some rawTys at hmap
                cases hy : SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty) with
                | none => rw [hy] at hmap; cases hmap
                | some y =>
                  rw [hy] at hmap; dsimp only [Option.bind] at hmap
                  split at hmap; · cases hmap
                  rename_i ys hys; cases hmap; simp [ih ys hys, Pure.pure]
            simp only [enumVariantFieldSymTys?, htd, hkind, List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte, hlist]
      | Union _ | Opaque | Alias _ | Error _ => rw [hkind] at hadt'; cases hadt'
  · cases hadt'

/-! ### Generalized 1-Hole Focus/Plug (`expand_focus_ctx`) for Any `SymValCtx` -/

private theorem expand_focus_pattern_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {C : SymValCtx} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} {v_hole : SymVal} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal}
    (hne : C ≠ .hole) (hne_shr : ∀ ℓ C', C ≠ .loanShr ℓ C')
    (hrec : OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) base v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug v_hole') base v_llbc)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (.pattern base pat) v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug v_hole') (.pattern base pat) v_llbc) := by
  have hnot := ovs_pattern_hnot_of_plug (C := C) (v_hole := v_hole) hne hne_shr
  refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).1.trans (hrec.trans ?_)
  iintro ⟨%τ_sub, %v_sub, Hsub, Hwand⟩; iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
  iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
  have hnot' := ovs_pattern_hnot_of_plug (C := C) (v_hole := v_hole') hne hne_shr
  iapply (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F (C.plug v_hole') base pat v_llbc hnot').2
  iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro; exact hctx

private theorem expand_focus_list_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal}
    {C_wrap : SymValCtx} {v_hole : SymVal}
    (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal)
    (hτp : τ_pre.length = pre.length) (hvsp : vs_pre.length = pre.length)
    (hrec : OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid))
    (hsym : ∀ σ, σ ∈ symsInCtx C_i → σ ∈ symsInCtx C_wrap) (hsymB : ∀ σ, σ ∈ symBsInCtx C_i → σ ∈ symBsInCtx C_wrap)
    (hpre_s : ∀ f ∈ pre, ∀ σ, f.containsSym σ = true → σ ∈ symsInCtx C_wrap)
    (hpost_s : ∀ f ∈ post, ∀ σ, f.containsSym σ = true → σ ∈ symsInCtx C_wrap)
    (hpre_b : ∀ f ∈ pre, ∀ σ, f.containsSymB σ = true → σ ∈ symBsInCtx C_wrap)
    (hpost_b : ∀ f ∈ post, ∀ σ, f.containsSymB σ = true → σ ∈ symBsInCtx C_wrap)
    (hshr : ∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → ctxEnclosesLoanShr ℓ C_wrap = true) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C_wrap → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C_wrap → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C_wrap → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_wrap = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
          OwnValLoanFracList env L Γ' Γ_symB' S γt F 0
            (pre ++ C_i.plug v_hole' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)) := by
  refine (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
    τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).1.trans ?_
  iintro ⟨Hmid, Hpre, Hpost⟩; irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
  icases hrec $$ Hmid with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
  iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
  iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
  have hctx_list : OvsListCtxPreserves (pre ++ post) L L Γ Γ' Γ_symB Γ_symB' S S :=
    ⟨fun _ _ _ _ => rfl,
     fun g hg σ hs => by rcases List.mem_append.mp hg with hp | hq; exact hctx.1 σ (hpre_s g hp σ hs); exact hctx.1 σ (hpost_s g hq σ hs),
     fun g hg σ hs => by rcases List.mem_append.mp hg with hp | hq; exact hctx.2.1 σ (hpre_b g hp σ hs); exact hctx.2.1 σ (hpost_b g hq σ hs),
     fun g hg σ e hs hgB => ⟨fun _ _ => rfl,
       by rcases List.mem_append.mp hg with hp | hq; exact hctx.2.2.1 σ e (hpre_b g hp σ hs) hgB; exact hctx.2.2.1 σ e (hpost_b g hq σ hs) hgB,
       fun _ _ => rfl⟩,
     fun _ _ _ _ => rfl⟩
  ihave Hmid' := Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
  · ipureintro; exact ⟨fun σ hs => hctx.1 σ (hsym σ hs), fun σ hs => hctx.2.1 σ (hsymB σ hs),
      fun σ e hs => hctx.2.2.1 σ e (hsymB σ hs), fun ℓ hl => hctx.2.2.2.1 ℓ (hshr ℓ hl), hctx.2.2.2.2⟩
  have hplug := ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug v_hole') post
    τ_pre τ_mid τ_post vs_pre v_mid vs_post .hole (F.atIdx pre.length) hτp hvsp hctx_list
  rw [BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
  ihave Hout := hplug $$ Hmid' Hpre Hpost
  iapply (OwnValLoanFracList_congr_ctx env γt
    (F₁ := F.plugPath [pre.length] (F.atIdx pre.length)) (F₂ := F)
    0 (pre ++ C_i.plug v_hole' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ => rfl)
    (fun i _ p ℓ => BorShrFracMap.plugPath_atPath_self [pre.length] F ((0 + i) :: p) ℓ)).1
  iexact Hout

private theorem expand_focus_list_wrap {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} (C_wrap : SymValCtx)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (v_hole : SymVal)
    (τs : List SymTy) (vs : List LLBCVal) (τ_all : SymTy) (v_llbc_all : LLBCVal)
    (mkV : List SymVal → SymVal) (heq_plug : ∀ v', C_wrap.plug v' = mkV (pre ++ C_i.plug v' :: post))
    (heq_F : F.atCtx C_wrap = (F.atIdx pre.length).atCtx C_i)
    (hlen_τ : τs.length = pre.length + 1 + post.length) (hlen_v : vs.length = pre.length + 1 + post.length)
    (hsym : ∀ σ, σ ∈ symsInCtx C_i → σ ∈ symsInCtx C_wrap) (hsymB : ∀ σ, σ ∈ symBsInCtx C_i → σ ∈ symBsInCtx C_wrap)
    (hpre_s : ∀ f ∈ pre, ∀ σ, f.containsSym σ = true → σ ∈ symsInCtx C_wrap) (hpost_s : ∀ f ∈ post, ∀ σ, f.containsSym σ = true → σ ∈ symsInCtx C_wrap)
    (hpre_b : ∀ f ∈ pre, ∀ σ, f.containsSymB σ = true → σ ∈ symBsInCtx C_wrap) (hpost_b : ∀ f ∈ post, ∀ σ, f.containsSymB σ = true → σ ∈ symBsInCtx C_wrap)
    (hshr : ∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → ctxEnclosesLoanShr ℓ C_wrap = true)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal), OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid))
    (hrepack : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal)
        (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy) (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal),
      τs = τ_pre ++ τ_mid :: τ_post → vs = vs_pre ++ v_mid :: vs_post → τ_pre.length = pre.length → vs_pre.length = pre.length →
      OwnValLoanFracList env L Γ' Γ_symB' S γt F 0
        (pre ++ C_i.plug v_hole' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ' Γ_symB' S γt F (mkV (pre ++ C_i.plug v_hole' :: post)) τ_all v_llbc_all) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ C_i.plug v_hole :: post) τs vs ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal), OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C_wrap) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C_wrap → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_wrap → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C_wrap → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_wrap = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C_wrap) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F (C_wrap.plug v_hole') τ_all v_llbc_all) := by
  obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append hlen_τ
  obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp, _⟩ := ovs_list_split_append hlen_v
  rw [heq_F]
  refine (expand_focus_list_step (C_wrap := C_wrap) τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp
    (hrec τ_mid v_mid) hsym hsymB hpre_s hpost_s hpre_b hpost_b hshr).trans ?_
  iintro ⟨%τ_sub, %v_sub, Hsub, Hwand⟩; iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
  iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; rw [heq_plug v_hole']
  iapply (hrepack Γ' Γ_symB' v_hole' τ_pre τ_mid τ_post vs_pre v_mid vs_post rfl rfl hτp hvsp)
  iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro; exact hctx

private theorem expand_focus_array_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} (elemTy : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal), OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.array elemTy pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.array elemTy pre C_i post)) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx (.array elemTy pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx (.array elemTy pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx (.array elemTy pre C_i post) → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ (.array elemTy pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.array elemTy pre C_i post)) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.array elemTy pre C_i post).plug v_hole') τ v_llbc) := by
  cases τ with
  | pattern base pat =>
    exact expand_focus_pattern_step (fun h => by cases h) (fun _ _ h => by cases h)
      (expand_focus_array_step elemTy pre C_i post v_hole base v_llbc hrec)
  | array elemTy' len =>
    cases v_llbc with
    | array vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' _ len vs).1.trans ?_; iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      irevert Hlist; rw [hlen_p, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
      have hwrap := expand_focus_list_wrap (env := env) (L := L) (S := S) (.array elemTy pre C_i post) pre C_i post v_hole (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy') vs (.array elemTy' len) (.array vs) (.array elemTy) (fun _ => rfl)
        (BorShrFracMap.atCtx_array elemTy pre C_i post F) (by simp; omega) (hl2.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
          rw [hve]; iintro H; iapply (OwnValLoanFrac_array_iff env L Γ' ΓB' S γt F elemTy elemTy' (pre ++ C_i.plug v' :: post) len (vp ++ vm :: vq)).2
          have hvl : vq.length = post.length := by have h := hl2.trans hlen_p; simp [hve, h2] at h; omega
          have hlp' : (pre ++ C_i.plug v' :: post).length = pre.length + 1 + post.length := by simp; omega
          isplitr; · { ipureintro; exact ⟨by omega, by simp [h2, hvl]⟩ }
          rw [hlp', ovs_replicate_split elemTy' pre.length post.length, ← hte]; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_slice_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} (elemTy : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal), OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.slice elemTy pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.slice elemTy pre C_i post)) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx (.slice elemTy pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx (.slice elemTy pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx (.slice elemTy pre C_i post) → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ (.slice elemTy pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.slice elemTy pre C_i post)) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.slice elemTy pre C_i post).plug v_hole') τ v_llbc) := by
  cases τ with
  | pattern base pat =>
    exact expand_focus_pattern_step (fun h => by cases h) (fun _ _ h => by cases h)
      (expand_focus_slice_step elemTy pre C_i post v_hole base v_llbc hrec)
  | slice elemTy' =>
    cases v_llbc with
    | slice vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' _ vs).1.trans ?_; iintro ⟨%hl, Hlist⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      irevert Hlist; rw [hlen_p, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
      have hwrap := expand_focus_list_wrap (env := env) (L := L) (S := S) (.slice elemTy pre C_i post) pre C_i post v_hole (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy') vs (.slice elemTy') (.slice vs) (.slice elemTy) (fun _ => rfl)
        (BorShrFracMap.atCtx_slice elemTy pre C_i post F) (by simp; omega) (hl.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve _ h2 => by
          rw [hve]; iintro H; iapply (OwnValLoanFrac_slice_iff env L Γ' ΓB' S γt F elemTy elemTy' (pre ++ C_i.plug v' :: post) (vp ++ vm :: vq)).2
          have hvl : vq.length = post.length := by have h := hl.trans hlen_p; simp [hve, h2] at h; omega
          have hlp' : (pre ++ C_i.plug v' :: post).length = pre.length + 1 + post.length := by simp; omega
          isplitr; · { ipureintro; simp [h2, hvl] }; rw [hlp', ovs_replicate_split elemTy' pre.length post.length, ← hte]; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | array elemTy' len =>
    cases v_llbc with
    | array vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' _ len vs).1.trans ?_; iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      irevert Hlist; rw [hlen_p, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
      have hwrap := expand_focus_list_wrap (env := env) (L := L) (S := S) (.slice elemTy pre C_i post) pre C_i post v_hole (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy') vs (.array elemTy' len) (.array vs) (.slice elemTy) (fun _ => rfl)
        (BorShrFracMap.atCtx_slice elemTy pre C_i post F) (by simp; omega) (hl2.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve _ h2 => by
          rw [hve]; iintro H; iapply (OwnValLoanFrac_slice_at_array_iff env L Γ' ΓB' S γt F elemTy elemTy' (pre ++ C_i.plug v' :: post) len (vp ++ vm :: vq)).2
          have hvl : vq.length = post.length := by have h := hl2.trans hlen_p; simp [hve, h2] at h; omega
          have hlp' : (pre ++ C_i.plug v' :: post).length = pre.length + 1 + post.length := by simp; omega
          isplitr; · { ipureintro; exact ⟨by omega, by simp [h2, hvl]⟩ }
          rw [hlp', ovs_replicate_split elemTy' pre.length post.length, ← hte]; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_tuple_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal), OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.tuple pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.tuple pre C_i post)) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx (.tuple pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx (.tuple pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx (.tuple pre C_i post) → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ (.tuple pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.tuple pre C_i post)) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.tuple pre C_i post).plug v_hole') τ v_llbc) := by
  cases τ with
  | pattern base pat =>
    exact expand_focus_pattern_step (fun h => by cases h) (fun _ _ h => by cases h)
      (expand_focus_tuple_step pre C_i post v_hole base v_llbc hrec)
  | tuple τs =>
    cases v_llbc with
    | tuple vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F _ τs vs).1.trans ?_; iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      have hwrap := expand_focus_list_wrap (env := env) (L := L) (S := S) (.tuple pre C_i post) pre C_i post v_hole τs vs (.tuple τs) (.tuple vs) SymVal.tuple (fun _ => rfl)
        (BorShrFracMap.atCtx_tuple pre C_i post F) (hl1.symm.trans hlen_p) (hl2.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
          rw [hte, hve]; iintro H; iapply (OwnValLoanFrac_tuple_iff env L Γ' ΓB' S γt F (pre ++ C_i.plug v' :: post) (τp ++ τm :: τq) (vp ++ vm :: vq)).2
          isplitr; · { ipureintro; have htl := congrArg List.length hte; have hvl := congrArg List.length hve; rw [hl1.symm.trans hlen_p] at htl; rw [hl2.trans hlen_p] at hvl; simp [h1, h2] at htl hvl ⊢; exact ⟨by omega, by omega⟩ }; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | adt id rs ts cs trs => cases hst : structFieldSymTys? env.krate id rs ts cs trs with
    | none => cases v_llbc <;> (simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; cases hf)
    | some fTys =>
      cases v_llbc with
      | tuple vs =>
        simp only [SymValCtx.plug]; refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F _ id rs ts cs trs vs hst).1.trans ?_; iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
        have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hwrap := expand_focus_list_wrap (env := env) (L := L) (S := S) (.tuple pre C_i post) pre C_i post v_hole fTys vs (.adt id rs ts cs trs) (.tuple vs) SymVal.tuple (fun _ => rfl)
          (BorShrFracMap.atCtx_tuple pre C_i post F) (hl1.symm.trans hlen_p) (hl2.trans hlen_p)
          (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
          (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
          (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
          (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
          (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
          (fun _ h => h) hrec
          (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
            rw [hve]; iintro H; iapply (OwnValLoanFrac_struct_iff env L Γ' ΓB' S γt F (pre ++ C_i.plug v' :: post) id rs ts cs trs (vp ++ vm :: vq) hst).2
            isplitr; · { ipureintro; have htl := congrArg List.length hte; have hvl := congrArg List.length hve; rw [hl1.symm.trans hlen_p] at htl; rw [hl2.trans hlen_p] at hvl; simp [hte, h1, h2] at htl hvl ⊢; exact ⟨by omega, by omega⟩ }
            rw [hte]; iexact H)
        dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_variant_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal), OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.variant tyId vid disc pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.variant tyId vid disc pre C_i post)) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx (.variant tyId vid disc pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx (.variant tyId vid disc pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx (.variant tyId vid disc pre C_i post) → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ (.variant tyId vid disc pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.variant tyId vid disc pre C_i post)) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.variant tyId vid disc pre C_i post).plug v_hole') τ v_llbc) := by
  cases τ with
  | pattern base pat =>
    exact expand_focus_pattern_step (fun h => by cases h) (fun _ _ h => by cases h)
      (expand_focus_variant_step tyId vid disc pre C_i post v_hole base v_llbc hrec)
  | adt id rs ts cs trs =>
    cases v_llbc with
    | variant d' vs =>
      by_cases hcond : tyId = id ∧ disc = d'
      · rcases hcond with ⟨rfl, rfl⟩
        cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => cases vs <;> (simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf)
        | some vTys =>
          simp only [SymValCtx.plug]; refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc _ rs ts cs trs vs hen).1.trans ?_; iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
          have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
          have hwrap := expand_focus_list_wrap (env := env) (L := L) (S := S) (.variant tyId vid disc pre C_i post) pre C_i post v_hole vTys vs (.adt tyId rs ts cs trs) (.variant disc vs) (SymVal.variant tyId vid disc) (fun _ => rfl)
            (BorShrFracMap.atCtx_variant tyId vid disc pre C_i post F) (hl1.symm.trans hlen_p) (hl2.trans hlen_p)
            (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
            (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
            (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
            (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
            (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
            (fun _ h => h) hrec
            (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
              rw [hve]; iintro H; iapply (OwnValLoanFrac_variant_iff env L Γ' ΓB' S γt F tyId vid disc (pre ++ C_i.plug v' :: post) rs ts cs trs (vp ++ vm :: vq) hen).2
              isplitr; · { ipureintro; have htl := congrArg List.length hte; have hvl := congrArg List.length hve; rw [hl1.symm.trans hlen_p] at htl; rw [hl2.trans hlen_p] at hvl; simp [hte, h1, h2] at htl hvl ⊢; exact ⟨by omega, by omega⟩ }
              rw [hte]; iexact H)
          dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
      · have hcond_f : (tyId == id && disc == d') = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h1 : tyId = id
          · right; intro h2; exact hcond ⟨h1, h2⟩
          · left; exact h1
        simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

/-- General 1-hole focus/plug lemma for `OwnValLoanFrac` supporting ALL `SymValCtx` constructors
    (including `.borrowMut` sized/unsized and `.loanShr` unpinned or `.compound` with `ownsSnap = false`). -/
theorem expand_focus_ctx {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} :
    ∀ (C : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
             (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
               ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug v_hole') τ v_llbc)
  | .hole, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]; iintro H; iexists τ, v_llbc; isplitl [H]; · iexact H
    iintro %Γ' %Γ_symB' %v_hole' _ H'; iexact H'
  | .box C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    cases τ with
    | pattern base pat => exact expand_focus_pattern_step (fun h => by cases h) (fun _ _ h => by cases h) (expand_focus_ctx (.box C_i) Γ Γ_symB γt F v_hole base v_llbc hno)
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).1.trans ((expand_focus_ctx C_i Γ Γ_symB γt F.atInner v_hole innerTy inner_v hno).trans ?_)
        iintro ⟨%τ_sub, %v_sub, Hsub, Hwand⟩; iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
        iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; iapply (OwnValLoanFrac_box_iff env L Γ' Γ_symB' S γt F (C_i.plug v_hole') innerTy p_heap inner_v).2
        iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro; exact ⟨fun σ hs => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs),
          fun σ hs => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs), fun σ e hs => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs), hctx.2.2.2⟩
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .borrowMut ℓ C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    cases τ with
    | pattern base pat => exact expand_focus_pattern_step (fun h => by cases h) (fun _ _ h => by cases h) (expand_focus_ctx (.borrowMut ℓ C_i) Γ Γ_symB γt F v_hole base v_llbc hno)
    | ref ρ innerTy rk => cases rk with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Mut =>
        cases hsz : isUnsizedTarget env innerTy with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ innerTy v_llbc hsz).1.trans ?_
          iintro ⟨%v_in, %heq, Hmid⟩; icases (expand_focus_ctx C_i Γ Γ_symB γt F.atInner v_hole innerTy v_in hno) $$ Hmid with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
          iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
          iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') ρ innerTy v_llbc hsz).2
          iexists v_in; isplitr; · { ipureintro; exact heq }; iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
          ipureintro; exact ⟨fun σ hs => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs), fun σ hs => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs),
            fun σ e hs => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs), hctx.2.2.2⟩
        | true =>
          cases hsem : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsz, hsem]; iintro %hf; cases hf
          | some I =>
            have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simp only [isUnsizedTarget, hsem, Bool.not_eq_true'] at hsz; exact hsz
            by_cases hC : C_i = .hole
            · subst hC
              simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_hole ρ innerTy v_llbc hsem hunsized).1.trans ?_
              iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hmid⟩
              iexists innerTy, v_in; isplitl [Hmid]; · iexact Hmid
              iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ' Γ_symB' S γt F ℓ v_hole' ρ innerTy v_llbc hsem hunsized).2
              iexists ℓ_w, p', v_in
              isplitr; · { ipureintro; exact hv }
              isplitr; · iexact Haddr
              isplitl [Hdisj]
              · icases Hdisj with (%hlw | Hrest)
                · ileft; ipureintro; exact hlw
                · iright; icases Hrest with ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %hm⟩
                  rcases hm with ⟨hm1, hm2, hm3, _, hm4⟩
                  iexists p_thin, N, arrMiniTy, id, off
                  isplitr; · iexact Hat
                  isplitr; · iexact Hpm
                  ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                  rcases hctx.2.2.2.2 with hszf | hvh
                  · rw [hsz] at hszf; cases hszf
                  · cases v_hole' <;> simp_all
              isplitl [Hpl]; · iexact Hpl
              iexact Hsub'
            · refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ innerTy v_llbc hsem hunsized).1.trans ?_
              iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hmid⟩; icases (expand_focus_ctx C_i Γ Γ_symB γt F.atInner v_hole innerTy v_in hno) $$ Hmid with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
              iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
              iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') ρ innerTy v_llbc hsem hunsized).2
              iexists ℓ_w, p', v_in
              isplitr; · { ipureintro; exact hv }
              isplitr; · iexact Haddr
              isplitl [Hdisj]
              · icases Hdisj with (%hlw | Hrest)
                · ileft; ipureintro; exact hlw
                · iright; icases Hrest with ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %hm⟩
                  rcases hm with ⟨hm1, hm2, hm3, hmatch, hm4⟩
                  iexists p_thin, N, arrMiniTy, id, off
                  isplitr; · iexact Hat
                  isplitr; · iexact Hpm
                  ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                  cases C_i with
                  | hole => exact absurd rfl hC
                  | slice _ pre _ post => simp [SymValCtx.plug] at hmatch ⊢; exact hmatch
                  | box _ | borrowMut _ _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ =>
                    simp [SymValCtx.plug] at hmatch ⊢
              isplitl [Hpl]; · iexact Hpl
              iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro; exact ⟨fun σ hs => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs),
                fun σ hs => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs), fun σ e hs => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs), hctx.2.2.2⟩
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .loanShr ℓ C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    have hns : S.ownsSnapFn (L ℓ) = false := hno ℓ (by simp [ctxEnclosesLoanShr])
    have hno_in : ∀ ℓ', ctxEnclosesLoanShr ℓ' C_i = true → S.ownsSnapFn (L ℓ') = false := fun ℓ' h => hno ℓ' (by simp [ctxEnclosesLoanShr, h])
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_loanShr]; cases hp : S.get? (L ℓ) with
    | none =>
      refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ v_llbc hp).1.trans ?_
      iintro ⟨%u_snap, %hv, Hmid⟩; icases (expand_focus_ctx C_i Γ Γ_symB γt F.atInner v_hole τ u_snap hno_in) $$ Hmid with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
      iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
      iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; iapply (OwnValLoanFrac_loanShr_unfolded_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') τ v_llbc hp).2
      iexists u_snap; isplitr; · { ipureintro; exact hv }; iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
      ipureintro; exact ⟨fun σ hs => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs), fun σ hs => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs),
        fun σ e hs => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs), fun ℓ' hl => hctx.2.2.2.1 ℓ' (by simp [ctxEnclosesLoanShr, hl]), hctx.2.2.2.2⟩
    | some pin =>
      have hos : pin.ownsSnap = false := by simpa [ShrLoanPin.ownsSnapFn, hp] using hns
      refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ v_llbc hp hos).1.trans ?_
      iintro ⟨%hv, Hmid⟩; icases (expand_focus_ctx C_i Γ Γ_symB γt F.atInner v_hole τ pin.valLlbc hno_in) $$ Hmid with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
      iexists τ_sub, v_sub; isplitl [Hsub]; · iexact Hsub
      iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'; iapply (OwnValLoanFrac_loanShr_compound_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') τ v_llbc hp hos).2
      isplitr; · { ipureintro; exact hv }; iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
      ipureintro; exact ⟨fun σ hs => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs), fun σ hs => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs),
        fun σ e hs => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs), fun ℓ' hl => hctx.2.2.2.1 ℓ' (by simp [ctxEnclosesLoanShr, hl]), hctx.2.2.2.2⟩
  | .tuple pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_tuple_step pre C_i post v_hole τ v_llbc
      (fun τm vm => expand_focus_ctx C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τm vm hno)
  | .variant tyId vid disc pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_variant_step tyId vid disc pre C_i post v_hole τ v_llbc
      (fun τm vm => expand_focus_ctx C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τm vm hno)
  | .array elemTy pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_array_step elemTy pre C_i post v_hole τ v_llbc
      (fun τm vm => expand_focus_ctx C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τm vm hno)
  | .slice elemTy pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_slice_step elemTy pre C_i post v_hole τ v_llbc
      (fun τm vm => expand_focus_ctx C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τm vm hno)

/-! ### `BoxDerefPtrCoherence` Preservation Across `.sym`/`.symB` Expansion -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_append_cons_cases {α : Type} :
    ∀ (p₁ p₂ q₁ q₂ : List α) (x₁ x₂ : α),
      p₁ ++ x₁ :: q₁ = p₂ ++ x₂ :: q₂ →
      (p₁.length = p₂.length ∧ p₁ = p₂ ∧ x₁ = x₂ ∧ q₁ = q₂) ∨
      (p₁.length < p₂.length ∧ ∃ mid : List α, p₂ = p₁ ++ x₁ :: mid ∧ q₁ = mid ++ x₂ :: q₂ ∧ p₂.length = p₁.length + 1 + mid.length) ∨
      (p₂.length < p₁.length ∧ ∃ mid : List α, p₁ = p₂ ++ x₂ :: mid ∧ q₂ = mid ++ x₁ :: q₁ ∧ p₁.length = p₂.length + 1 + mid.length)
  | [], [], q₁, q₂, x₁, x₂, h => by simp only [List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨rfl, rfl, h⟩
  | [], a :: p₂, q₁, q₂, x₁, x₂, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨by simp, p₂, rfl, rfl, by simp; omega⟩)
  | a :: p₁, [], q₁, q₂, x₁, x₂, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨by simp, p₁, rfl, rfl, by simp; omega⟩)
  | a₁ :: p₁, a₂ :: p₂, q₁, q₂, x₁, x₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, htl⟩
    rcases list_append_cons_cases p₁ p₂ q₁ q₂ x₁ x₂ htl with ⟨hl, rfl, rfl, rfl⟩ | ⟨hl, mid, rfl, rfl, hm⟩ | ⟨hl, mid, rfl, rfl, hm⟩
    · exact Or.inl ⟨by simp, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨by simp, mid, rfl, rfl, by simp [hm]; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp, mid, rfl, rfl, by simp [hm]; omega⟩)

def updSymCtx (w : SymVal) : SymValCtx → SymValCtx → SymValCtx
  | .hole, _ => .hole
  | .box C₁, .box C₂ => .box (updSymCtx w C₁ C₂) | .box C₁, _ => .box C₁
  | .borrowMut ℓ C₁, .borrowMut _ C₂ => .borrowMut ℓ (updSymCtx w C₁ C₂) | .borrowMut ℓ C₁, _ => .borrowMut ℓ C₁
  | .loanShr ℓ C₁, .loanShr _ C₂ => .loanShr ℓ (updSymCtx w C₁ C₂) | .loanShr ℓ C₁, _ => .loanShr ℓ C₁
  | .tuple p₁ C₁ q₁, .tuple p₂ C₂ q₂ =>
    if p₁.length = p₂.length then .tuple p₁ (updSymCtx w C₁ C₂) q₁ else if p₁.length < p₂.length then .tuple p₁ C₁ (p₂.drop (p₁.length + 1) ++ C₂.plug w :: q₂) else .tuple (p₂ ++ C₂.plug w :: p₁.drop (p₂.length + 1)) C₁ q₁
  | .variant t v d p₁ C₁ q₁, .variant _ _ _ p₂ C₂ q₂ =>
    if p₁.length = p₂.length then .variant t v d p₁ (updSymCtx w C₁ C₂) q₁ else if p₁.length < p₂.length then .variant t v d p₁ C₁ (p₂.drop (p₁.length + 1) ++ C₂.plug w :: q₂) else .variant t v d (p₂ ++ C₂.plug w :: p₁.drop (p₂.length + 1)) C₁ q₁
  | .array et p₁ C₁ q₁, .array _ p₂ C₂ q₂ =>
    if p₁.length = p₂.length then .array et p₁ (updSymCtx w C₁ C₂) q₁ else if p₁.length < p₂.length then .array et p₁ C₁ (p₂.drop (p₁.length + 1) ++ C₂.plug w :: q₂) else .array et (p₂ ++ C₂.plug w :: p₁.drop (p₂.length + 1)) C₁ q₁
  | .slice et p₁ C₁ q₁, .slice _ p₂ C₂ q₂ =>
    if p₁.length = p₂.length then .slice et p₁ (updSymCtx w C₁ C₂) q₁ else if p₁.length < p₂.length then .slice et p₁ C₁ (p₂.drop (p₁.length + 1) ++ C₂.plug w :: q₂) else .slice et (p₂ ++ C₂.plug w :: p₁.drop (p₂.length + 1)) C₁ q₁
  | .tuple p₁ C₁ q₁, _ => .tuple p₁ C₁ q₁ | .variant t v d p₁ C₁ q₁, _ => .variant t v d p₁ C₁ q₁ | .array et p₁ C₁ q₁, _ => .array et p₁ C₁ q₁ | .slice et p₁ C₁ q₁, _ => .slice et p₁ C₁ q₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymCtx_llbc (w : SymVal) :
    ∀ (C₁ C₂ : SymValCtx) (llbc : LLBCVal), symValCtxLLBC? (updSymCtx w C₁ C₂) llbc = symValCtxLLBC? C₁ llbc
  | .hole, _, _ => rfl
  | .box C₁, C₂, llbc => by
    cases C₂ with
    | box C₂' => cases llbc with | box _ _ => simp [updSymCtx, symValCtxLLBC?, updSymCtx_llbc w C₁ C₂'] | _ => rfl
    | _ => rfl
  | .borrowMut ℓ C₁, C₂, llbc => by
    cases C₂ with
    | borrowMut _ C₂' => cases llbc with | borrowMut _ _ => simp [updSymCtx, symValCtxLLBC?, updSymCtx_llbc w C₁ C₂'] | _ => rfl
    | _ => rfl
  | .loanShr ℓ C₁, C₂, llbc => by
    cases C₂ with
    | loanShr _ C₂' => cases llbc with | loanShr _ _ => simp [updSymCtx, symValCtxLLBC?, updSymCtx_llbc w C₁ C₂'] | _ => rfl
    | _ => rfl
  | .tuple p₁ C₁ _, C₂, llbc => by
    cases C₂ with
    | tuple p₂ C₂' _ =>
      cases llbc with
      | tuple vs =>
        dsimp only [updSymCtx]; split
        · simp only [symValCtxLLBC?]; cases vs[p₁.length]? <;> simp [updSymCtx_llbc w C₁ C₂']
        · split
          · simp [symValCtxLLBC?]
          · rename_i hlt; have hle := Nat.le_of_not_lt hlt
            simp [symValCtxLLBC?, show (p₂ ++ C₂'.plug w :: p₁.drop (p₂.length + 1)).length = p₁.length by simp [List.length_drop]; omega]
      | _ => dsimp only [updSymCtx]; split <;> (try split) <;> simp [symValCtxLLBC?.eq_def]
    | _ => rfl
  | .array _ p₁ C₁ _, C₂, llbc => by
    cases C₂ with
    | array _ p₂ C₂' _ =>
      cases llbc with
      | array vs =>
        dsimp only [updSymCtx]; split
        · simp only [symValCtxLLBC?]; cases vs[p₁.length]? <;> simp [updSymCtx_llbc w C₁ C₂']
        · split
          · simp [symValCtxLLBC?]
          · rename_i hlt; have hle := Nat.le_of_not_lt hlt
            simp [symValCtxLLBC?, show (p₂ ++ C₂'.plug w :: p₁.drop (p₂.length + 1)).length = p₁.length by simp [List.length_drop]; omega]
      | _ => dsimp only [updSymCtx]; split <;> (try split) <;> simp [symValCtxLLBC?.eq_def]
    | _ => rfl
  | .slice _ p₁ C₁ _, C₂, llbc => by
    cases C₂ with
    | slice _ p₂ C₂' _ =>
      cases llbc with
      | slice vs =>
        dsimp only [updSymCtx]; split
        · simp only [symValCtxLLBC?]; cases vs[p₁.length]? <;> simp [updSymCtx_llbc w C₁ C₂']
        · split
          · simp [symValCtxLLBC?]
          · rename_i hlt; have hle := Nat.le_of_not_lt hlt
            simp [symValCtxLLBC?, show (p₂ ++ C₂'.plug w :: p₁.drop (p₂.length + 1)).length = p₁.length by simp [List.length_drop]; omega]
      | array vs =>
        dsimp only [updSymCtx]; split <;> (try split) <;> simp [symValCtxLLBC?.eq_def]
      | _ => dsimp only [updSymCtx]; split <;> (try split) <;> simp [symValCtxLLBC?.eq_def]
    | _ => rfl
  | .variant _ _ _ p₁ C₁ _, C₂, llbc => by
    cases C₂ with
    | variant _ _ _ p₂ C₂' _ =>
      cases llbc with
      | variant _ vs =>
        dsimp only [updSymCtx]; split
        · simp only [symValCtxLLBC?]; split
          · cases vs[p₁.length]? <;> simp [updSymCtx_llbc w C₁ C₂']
          · rfl
        · split
          · simp [symValCtxLLBC?]
          · rename_i hlt; have hle := Nat.le_of_not_lt hlt
            simp [symValCtxLLBC?, show (p₂ ++ C₂'.plug w :: p₁.drop (p₂.length + 1)).length = p₁.length by simp [List.length_drop]; omega]
      | _ => dsimp only [updSymCtx]; split <;> (try split) <;> simp [symValCtxLLBC?.eq_def]
    | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def plugShapeRel (v₁ v₁' : SymVal) : Prop :=
  match v₁ with
  | .box _ => ∃ inner', v₁' = .box inner'
  | .tuple fs => ∃ fs', v₁' = .tuple fs' ∧ fs'.length = fs.length
  | .variant t v d fs => ∃ fs', v₁' = .variant t v d fs' ∧ fs'.length = fs.length
  | .array et es => ∃ es', v₁' = .array et es' ∧ es'.length = es.length
  | .slice et es => ∃ es', v₁' = .slice et es' ∧ es'.length = es.length
  | .borrowMut ℓ _ => ∃ inner', v₁' = .borrowMut ℓ inner'
  | .boxDerefPtr bp it => v₁' = .boxDerefPtr bp it
  | _ => True

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem plugShapeRel_self (v : SymVal) : plugShapeRel v v := by
  cases v <;> simp [plugShapeRel]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymCtx_list_plug_helper {v_old w v₁ : SymVal}
    (hsame : v₁ = v_old → (∃ σ τ, v₁ = .sym σ τ) ∨ (∃ σ τ, v₁ = .symB σ τ))
    {mk : List SymVal → SymVal} {p₁ q₁ p₂ q₂ : List SymVal} {C₁' C₂' : SymValCtx}
    (ih : ∀ C₂, C₁'.plug v₁ = C₂.plug v_old →
      ∃ v₁', (updSymCtx w C₁' C₂).plug v₁' = C₂.plug w ∧ (C₁' ≠ .hole ∨ C₂ ≠ .hole → plugShapeRel v₁ v₁'))
    (heq : p₁ ++ C₁'.plug v₁ :: q₁ = p₂ ++ C₂'.plug v_old :: q₂) :
    ∃ v₁',
      (if p₁.length = p₂.length then mk (p₁ ++ (updSymCtx w C₁' C₂').plug v₁' :: q₁)
       else if p₁.length < p₂.length then mk (p₁ ++ C₁'.plug v₁' :: (p₂.drop (p₁.length + 1) ++ C₂'.plug w :: q₂))
       else mk ((p₂ ++ C₂'.plug w :: p₁.drop (p₂.length + 1)) ++ C₁'.plug v₁' :: q₁)) = mk (p₂ ++ C₂'.plug w :: q₂) ∧
      plugShapeRel v₁ v₁' := by
  rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v₁) (C₂'.plug v_old) heq with
    ⟨hlen, rfl, hmid, rfl⟩ | ⟨hlt, mid, rfl, rfl, _⟩ | ⟨hlt, mid, rfl, rfl, _⟩
  · obtain ⟨v₁', hpl, hres⟩ := ih C₂' hmid
    by_cases h1 : C₁' = .hole
    · subst h1
      by_cases h2 : C₂' = .hole
      · subst h2; simp only [SymValCtx.plug, updSymCtx] at hmid hpl ⊢
        refine ⟨w, by simp, ?_⟩
        rcases hsame hmid with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [h, plugShapeRel]
      · exact ⟨v₁', by simp [hpl], hres (Or.inr h2)⟩
    · exact ⟨v₁', by simp [hpl], hres (Or.inl h1)⟩
  · have hdrop : (p₁ ++ C₁'.plug v₁ :: mid).drop (p₁.length + 1) = mid := by simp [List.drop_append]
    exact ⟨v₁, by simp [hdrop, List.append_assoc], plugShapeRel_self v₁⟩
  · have hdrop : (p₂ ++ C₂'.plug v_old :: mid).drop (p₂.length + 1) = mid := by simp [List.drop_append]
    have hne : (p₂ ++ C₂'.plug v_old :: mid).length ≠ p₂.length := by simp
    have hnlt : ¬ (p₂ ++ C₂'.plug v_old :: mid).length < p₂.length := by simp
    exact ⟨v₁, by simp only [ite_eq_right hne, ite_eq_right hnlt, hdrop, List.append_assoc, List.cons_append], plugShapeRel_self v₁⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymCtx_plug_gen {v_old w : SymVal} :
    ∀ (C₁ C₂ : SymValCtx) (v₁ : SymVal),
      (∀ C : SymValCtx, C ≠ .hole → C.plug v₁ = v_old → False) →
      (v₁ = v_old → (∃ σ τ, v₁ = .sym σ τ) ∨ (∃ σ τ, v₁ = .symB σ τ)) →
      C₁.plug v₁ = C₂.plug v_old →
      ∃ v₁' : SymVal, (updSymCtx w C₁ C₂).plug v₁' = C₂.plug w ∧
        (C₁ ≠ .hole ∨ C₂ ≠ .hole → plugShapeRel v₁ v₁')
  | .hole, C₂, v₁, _, _, heq => by
    cases C₂ with
    | hole => exact ⟨w, rfl, fun h => h.elim (fun h1 => absurd rfl h1) (fun h2 => absurd rfl h2)⟩
    | box C₂' => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.box (C₂'.plug w), rfl, fun _ => ⟨_, rfl⟩⟩
    | borrowMut ℓ₂ C₂' => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.borrowMut ℓ₂ (C₂'.plug w), by simp [updSymCtx, SymValCtx.plug, heq.1.symm], fun _ => by simp [plugShapeRel, heq.1.symm]⟩
    | loanShr ℓ₂ C₂' => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.loanShr ℓ₂ (C₂'.plug w), by simp [updSymCtx, SymValCtx.plug, heq.1.symm], fun _ => trivial⟩
    | tuple p₂ C₂' q₂ => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.tuple (p₂ ++ C₂'.plug w :: q₂), by simp [updSymCtx, SymValCtx.plug], fun _ => ⟨_, rfl, by simp [heq]⟩⟩
    | variant tid vid d p₂ C₂' q₂ => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.variant tid vid d (p₂ ++ C₂'.plug w :: q₂), by simp [updSymCtx, SymValCtx.plug], fun _ => by simp [plugShapeRel, heq]⟩
    | array et p₂ C₂' q₂ => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.array et (p₂ ++ C₂'.plug w :: q₂), by simp [updSymCtx, SymValCtx.plug], fun _ => by simp [plugShapeRel, heq]⟩
    | slice et p₂ C₂' q₂ => cases v₁ <;> simp [SymValCtx.plug] at heq; exact ⟨.slice et (p₂ ++ C₂'.plug w :: q₂), by simp [updSymCtx, SymValCtx.plug], fun _ => by simp [plugShapeRel, heq]⟩
  | .box C₁', C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.box C₁') (fun h => by cases h) heq)
    | box C₂' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_plug_gen C₁' C₂' v₁ hnd hsame heq
      by_cases h1 : C₁' = .hole
      · subst h1
        by_cases h2 : C₂' = .hole
        · subst h2; simp only [SymValCtx.plug, updSymCtx] at heq hpl ⊢; refine ⟨w, rfl, fun _ => ?_⟩
          rcases hsame heq with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [h, plugShapeRel]
        · exact ⟨v₁', by simp [updSymCtx, SymValCtx.plug]; exact hpl, fun _ => hres (Or.inr h2)⟩
      · exact ⟨v₁', by simp [updSymCtx, SymValCtx.plug]; exact hpl, fun _ => hres (Or.inl h1)⟩
    | _ => simp [SymValCtx.plug] at heq
  | .borrowMut ℓ₁ C₁', C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.borrowMut ℓ₁ C₁') (fun h => by cases h) heq)
    | borrowMut ℓ₂ C₂' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq⟩
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_plug_gen C₁' C₂' v₁ hnd hsame heq
      by_cases h1 : C₁' = .hole
      · subst h1; by_cases h2 : C₂' = .hole
        · subst h2; simp only [SymValCtx.plug, updSymCtx] at heq hpl ⊢; refine ⟨w, rfl, fun _ => ?_⟩
          rcases hsame heq with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [h, plugShapeRel]
        · exact ⟨v₁', by simp [updSymCtx, SymValCtx.plug]; exact hpl, fun _ => hres (Or.inr h2)⟩
      · exact ⟨v₁', by simp [updSymCtx, SymValCtx.plug]; exact hpl, fun _ => hres (Or.inl h1)⟩
    | _ => simp [SymValCtx.plug] at heq
  | .loanShr ℓ₁ C₁', C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.loanShr ℓ₁ C₁') (fun h => by cases h) heq)
    | loanShr ℓ₂ C₂' =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq⟩
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_plug_gen C₁' C₂' v₁ hnd hsame heq
      by_cases h1 : C₁' = .hole
      · subst h1; by_cases h2 : C₂' = .hole
        · subst h2; simp only [SymValCtx.plug, updSymCtx] at heq hpl ⊢; refine ⟨w, rfl, fun _ => ?_⟩
          rcases hsame heq with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [h, plugShapeRel]
        · exact ⟨v₁', by simp [updSymCtx, SymValCtx.plug]; exact hpl, fun _ => hres (Or.inr h2)⟩
      · exact ⟨v₁', by simp [updSymCtx, SymValCtx.plug]; exact hpl, fun _ => hres (Or.inl h1)⟩
    | _ => simp [SymValCtx.plug] at heq
  | .tuple p₁ C₁' q₁, C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.tuple p₁ C₁' q₁) (fun h => by cases h) heq)
    | tuple p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_list_plug_helper (v_old := v_old) (w := w) (v₁ := v₁) hsame (mk := SymVal.tuple)
        (fun C₂ hq => updSymCtx_plug_gen (v_old := v_old) (w := w) C₁' C₂ v₁ hnd hsame hq) heq
      refine ⟨v₁', ?_, fun _ => hres⟩; dsimp only [updSymCtx]; split
      · simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl
      · split <;> (simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl)
    | _ => simp [SymValCtx.plug] at heq
  | .variant t v d p₁ C₁' q₁, C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.variant t v d p₁ C₁' q₁) (fun h => by cases h) heq)
    | variant _ _ _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, hlist⟩
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_list_plug_helper (v_old := v_old) (w := w) (v₁ := v₁) hsame (mk := SymVal.variant t v d)
        (fun C₂ hq => updSymCtx_plug_gen (v_old := v_old) (w := w) C₁' C₂ v₁ hnd hsame hq) hlist
      refine ⟨v₁', ?_, fun _ => hres⟩; dsimp only [updSymCtx]; split
      · simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl
      · split <;> (simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl)
    | _ => simp [SymValCtx.plug] at heq
  | .array et p₁ C₁' q₁, C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.array et p₁ C₁' q₁) (fun h => by cases h) heq)
    | array _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, hlist⟩
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_list_plug_helper (v_old := v_old) (w := w) (v₁ := v₁) hsame (mk := SymVal.array et)
        (fun C₂ hq => updSymCtx_plug_gen (v_old := v_old) (w := w) C₁' C₂ v₁ hnd hsame hq) hlist
      refine ⟨v₁', ?_, fun _ => hres⟩; dsimp only [updSymCtx]; split
      · simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl
      · split <;> (simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl)
    | _ => simp [SymValCtx.plug] at heq
  | .slice et p₁ C₁' q₁, C₂, v₁, hnd, hsame, heq => by
    cases C₂ with
    | hole => exact False.elim (hnd (.slice et p₁ C₁' q₁) (fun h => by cases h) heq)
    | slice _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, hlist⟩
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_list_plug_helper (v_old := v_old) (w := w) (v₁ := v₁) hsame (mk := SymVal.slice et)
        (fun C₂ hq => updSymCtx_plug_gen (v_old := v_old) (w := w) C₁' C₂ v₁ hnd hsame hq) hlist
      refine ⟨v₁', ?_, fun _ => hres⟩; dsimp only [updSymCtx]; split
      · simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl
      · split <;> (simp only [SymValCtx.plug]; simp only [*] at hpl; exact hpl)
    | _ => simp [SymValCtx.plug] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymCtx_list_hole_comp {v_old w v_s : SymVal} {p₁ q₁ p₂ q₂ : List SymVal} {C₂' : SymValCtx}
    (heq : p₁ ++ v_s :: q₁ = p₂ ++ C₂'.plug v_old :: q₂) :
    ∃ pre' post', pre'.length = p₁.length ∧
      (if p₁.length = p₂.length then (p₁, q₁)
       else if p₁.length < p₂.length then (p₁, p₂.drop (p₁.length + 1) ++ C₂'.plug w :: q₂)
       else (p₂ ++ C₂'.plug w :: p₁.drop (p₂.length + 1), q₁)) = (pre', post') := by
  by_cases h1 : p₁.length = p₂.length
  · exact ⟨p₁, q₁, rfl, by simp [h1]⟩
  · by_cases h2 : p₁.length < p₂.length
    · exact ⟨p₁, p₂.drop (p₁.length + 1) ++ C₂'.plug w :: q₂, rfl, by simp [h1, h2]⟩
    · rcases list_append_cons_cases p₁ p₂ q₁ q₂ v_s (C₂'.plug v_old) heq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, mid, rfl, rfl, hm⟩
      · exact absurd h h1
      · exact absurd h h2
      · have hdrop : (p₂ ++ C₂'.plug v_old :: mid).drop (p₂.length + 1) = mid := by simp [List.drop_append]
        have hne : (p₂ ++ C₂'.plug v_old :: mid).length ≠ p₂.length := by simp
        have hnlt : ¬ (p₂ ++ C₂'.plug v_old :: mid).length < p₂.length := by simp
        exact ⟨p₂ ++ C₂'.plug w :: mid, q₁, by simp [hm]; omega, by simp only [ite_eq_right hne, ite_eq_right hnlt, hdrop]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymCtx_comp_step {v_old w : SymVal}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ)) :
    ∀ (C₁ S C₂ : SymValCtx) (v_s : SymVal),
      (∀ σ τ, S.plug v_s ≠ .sym σ τ ∧ S.plug v_s ≠ .symB σ τ) →
      (C₁.comp S).plug v_s = C₂.plug v_old →
      match S with
      | .tuple pre .hole post => ∃ pre' post', pre'.length = pre.length ∧
          updSymCtx w (C₁.comp (.tuple pre .hole post)) C₂ = (updSymCtx w C₁ C₂).comp (.tuple pre' .hole post')
      | .variant tid vid d pre .hole post => ∃ pre' post', pre'.length = pre.length ∧
          updSymCtx w (C₁.comp (.variant tid vid d pre .hole post)) C₂ = (updSymCtx w C₁ C₂).comp (.variant tid vid d pre' .hole post')
      | .array et pre .hole post => ∃ pre' post', pre'.length = pre.length ∧
          updSymCtx w (C₁.comp (.array et pre .hole post)) C₂ = (updSymCtx w C₁ C₂).comp (.array et pre' .hole post')
      | .slice et pre .hole post => ∃ pre' post', pre'.length = pre.length ∧
          updSymCtx w (C₁.comp (.slice et pre .hole post)) C₂ = (updSymCtx w C₁ C₂).comp (.slice et pre' .hole post')
      | .box .hole => updSymCtx w (C₁.comp (.box .hole)) C₂ = (updSymCtx w C₁ C₂).comp (.box .hole)
      | .borrowMut ℓ .hole => updSymCtx w (C₁.comp (.borrowMut ℓ .hole)) C₂ = (updSymCtx w C₁ C₂).comp (.borrowMut ℓ .hole)
      | _ => True := by
  have hnot_eq : ∀ {v₁ : SymVal}, (∀ σ τ, v₁ ≠ .sym σ τ ∧ v₁ ≠ .symB σ τ) → v₁ ≠ v_old := fun hne heq => by
    rcases hleaf with ⟨σ, τ, rfl⟩ | ⟨σ, τ, rfl⟩
    · exact (hne σ τ).1 heq
    · exact (hne σ τ).2 heq
  intro C₁; induction C₁ with
  | hole =>
    intro S C₂ v_s hne heq; simp only [SymValCtx.comp_hole_left, updSymCtx] at heq ⊢
    cases S with
    | tuple pre S_i post =>
      cases S_i with
      | hole =>
        cases C₂ with
        | hole => exact absurd heq (hnot_eq hne)
        | tuple p₂ C₂' q₂ =>
          let ⟨pre', post', hl, _⟩ := updSymCtx_list_hole_comp (w := w) (SymVal.tuple.inj heq)
          refine ⟨pre', post', hl, ?_⟩; dsimp only [updSymCtx]; split
          · simp_all
          · split <;> simp_all
        | _ => simp [SymValCtx.plug] at heq
      | _ => trivial
    | variant t v d pre S_i post =>
      cases S_i with
      | hole =>
        cases C₂ with
        | hole => exact absurd heq (hnot_eq hne)
        | variant _ _ _ p₂ C₂' q₂ =>
          let ⟨pre', post', hl, _⟩ := updSymCtx_list_hole_comp (w := w) (SymVal.variant.inj heq).2.2.2
          refine ⟨pre', post', hl, ?_⟩; dsimp only [updSymCtx]; split
          · simp_all
          · split <;> simp_all
        | _ => simp [SymValCtx.plug] at heq
      | _ => trivial
    | array et pre S_i post =>
      cases S_i with
      | hole =>
        cases C₂ with
        | hole => exact absurd heq (hnot_eq hne)
        | array _ p₂ C₂' q₂ =>
          let ⟨pre', post', hl, _⟩ := updSymCtx_list_hole_comp (w := w) (SymVal.array.inj heq).2
          refine ⟨pre', post', hl, ?_⟩; dsimp only [updSymCtx]; split
          · simp_all
          · split <;> simp_all
        | _ => simp [SymValCtx.plug] at heq
      | _ => trivial
    | slice et pre S_i post =>
      cases S_i with
      | hole =>
        cases C₂ with
        | hole => exact absurd heq (hnot_eq hne)
        | slice _ p₂ C₂' q₂ =>
          let ⟨pre', post', hl, _⟩ := updSymCtx_list_hole_comp (w := w) (SymVal.slice.inj heq).2
          refine ⟨pre', post', hl, ?_⟩; dsimp only [updSymCtx]; split
          · simp_all
          · split <;> simp_all
        | _ => simp [SymValCtx.plug] at heq
      | _ => trivial
    | box S_i =>
      cases S_i with
      | hole => cases C₂ <;> simp [updSymCtx, SymValCtx.plug] at heq ⊢
      | _ => trivial
    | borrowMut _ S_i =>
      cases S_i with
      | hole => cases C₂ <;> simp [updSymCtx, SymValCtx.plug] at heq ⊢
      | _ => trivial
    | _ => trivial
  | box C₁' ih =>
    intro S C₂ v_s hne heq; cases C₂ with
    | hole => rcases hleaf with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [SymValCtx.comp, SymValCtx.plug, h] at heq
    | box C₂' =>
      simp only [SymValCtx.comp, SymValCtx.plug, SymVal.box.injEq] at heq
      have hsub := ih S C₂' v_s hne heq
      cases S with
      | tuple pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | variant t v d pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | array et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | slice et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | box S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hsub] | _ => trivial
      | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hsub] | _ => trivial
      | _ => trivial
    | _ => simp [SymValCtx.comp, SymValCtx.plug] at heq
  | borrowMut _ C₁' ih =>
    intro S C₂ v_s hne heq; cases C₂ with
    | hole => rcases hleaf with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [SymValCtx.comp, SymValCtx.plug, h] at heq
    | borrowMut _ C₂' =>
      simp only [SymValCtx.comp, SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨_, heq⟩
      have hsub := ih S C₂' v_s hne heq
      cases S with
      | tuple pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | variant t v d pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | array et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | slice et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | box S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hsub] | _ => trivial
      | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hsub] | _ => trivial
      | _ => trivial
    | _ => simp [SymValCtx.comp, SymValCtx.plug] at heq
  | loanShr _ C₁' ih =>
    intro S C₂ v_s hne heq; cases C₂ with
    | hole => rcases hleaf with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [SymValCtx.comp, SymValCtx.plug, h] at heq
    | loanShr _ C₂' =>
      simp only [SymValCtx.comp, SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨_, heq⟩
      have hsub := ih S C₂' v_s hne heq
      cases S with
      | tuple pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | variant t v d pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | array et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | slice et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hrec]⟩ | _ => trivial
      | box S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hsub] | _ => trivial
      | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hsub] | _ => trivial
      | _ => trivial
    | _ => simp [SymValCtx.comp, SymValCtx.plug] at heq
  | tuple p₁ C₁' q₁ ih | variant _ _ _ p₁ C₁' q₁ ih | array _ p₁ C₁' q₁ ih | slice _ p₁ C₁' q₁ ih =>
    intro S C₂ v_s hne heq; cases C₂ with
    | hole => rcases hleaf with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩ <;> simp [SymValCtx.comp, SymValCtx.plug, h] at heq
    | tuple p₂ C₂' q₂ | variant _ _ _ p₂ C₂' q₂ | array _ p₂ C₂' q₂ | slice _ p₂ C₂' q₂ =>
      simp only [SymValCtx.comp, SymValCtx.plug, SymVal.tuple.injEq, SymVal.variant.injEq, SymVal.array.injEq, SymVal.slice.injEq] at heq
      all_goals (
        try (rcases heq with ⟨_, _, _, heq⟩)
        try (rcases heq with ⟨_, heq⟩))
      all_goals (
        by_cases hlen : p₁.length = p₂.length
        · rcases list_append_cons_cases p₁ p₂ q₁ q₂ ((C₁'.comp S).plug v_s) (C₂'.plug v_old) heq with ⟨_, _, hm, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · have hsub := ih S C₂' v_s hne hm
            cases S with
            | tuple pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hlen, hrec]⟩ | _ => trivial
            | variant t v d pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hlen, hrec]⟩ | _ => trivial
            | array et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hlen, hrec]⟩ | _ => trivial
            | slice et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hrec⟩; exact ⟨pre', post', hl, by simp [updSymCtx, SymValCtx.comp, hlen, hrec]⟩ | _ => trivial
            | box S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hlen, hsub] | _ => trivial
            | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hlen, hsub] | _ => trivial
            | _ => trivial
          · omega
          · omega
        · cases S with
          | tuple pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymCtx, SymValCtx.comp, hlen]; by_cases hlt : p₁.length < p₂.length <;> simp [hlt, SymValCtx.comp]⟩ | _ => trivial
          | variant t v d pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymCtx, SymValCtx.comp, hlen]; by_cases hlt : p₁.length < p₂.length <;> simp [hlt, SymValCtx.comp]⟩ | _ => trivial
          | array et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymCtx, SymValCtx.comp, hlen]; by_cases hlt : p₁.length < p₂.length <;> simp [hlt, SymValCtx.comp]⟩ | _ => trivial
          | slice et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymCtx, SymValCtx.comp, hlen]; by_cases hlt : p₁.length < p₂.length <;> simp [hlt, SymValCtx.comp]⟩ | _ => trivial
          | box S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hlen]; by_cases hlt : p₁.length < p₂.length <;> simp [hlt, SymValCtx.comp] | _ => trivial
          | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymCtx, SymValCtx.comp, hlen]; by_cases hlt : p₁.length < p₂.length <;> simp [hlt, SymValCtx.comp] | _ => trivial
          | _ => trivial)
    | _ => simp [SymValCtx.comp, SymValCtx.plug] at heq

private def updSymHole (h_upd : SymHole) (w : SymVal) : SymHole → SymHole
  | .localHole x₁ C₁ => match h_upd with
    | .localHole x₂ C₂ => if x₁ == x₂ then .localHole x₁ (updSymCtx w C₁ C₂) else .localHole x₁ C₁ | _ => .localHole x₁ C₁
  | .anonHole u₁ C₁ => match h_upd with
    | .anonHole u₂ C₂ => if u₁ == u₂ then .anonHole u₁ (updSymCtx w C₁ C₂) else .anonHole u₁ C₁ | _ => .anonHole u₁ C₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymHole_llbc (h_upd : SymHole) (w : SymVal) (hb : SymHole) (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    holeLLBCVal? llbcLoc llbcAnon (updSymHole h_upd w hb) = holeLLBCVal? llbcLoc llbcAnon hb := by
  cases hb <;> cases h_upd <;> simp only [updSymHole] <;> try split <;> simp [holeLLBCVal?, updSymCtx_llbc]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symHole_write?_cases {Ω Ω' : SymState} {h_upd : SymHole} {v_old w : SymVal}
    (hread : h_upd.read? Ω = some v_old) (hwrite : h_upd.write? Ω w = some Ω') :
    (∃ x₂ C₂ v₀, h_upd = .localHole x₂ C₂ ∧ Ω.getLocal? x₂ = some (.live v₀) ∧ C₂.plug v_old = v₀ ∧ Ω' = Ω.setLocal x₂ (.live (C₂.plug w))) ∨
    (∃ u₂ C₂ v₀, h_upd = .anonHole u₂ C₂ ∧ Ω.getAnon? u₂ = some v₀ ∧ C₂.plug v_old = v₀ ∧ Ω' = Ω.setAnon u₂ (C₂.plug w)) := by
  cases h_upd with
  | localHole x₂ C₂ =>
    dsimp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hx : Ω.getLocal? x₂ with
    | none => simp [hx] at hread
    | some sl => cases sl with
      | dead => simp [hx] at hread
      | live v₀ =>
        simp only [hx] at hread hwrite; rw [hread] at hwrite
        simp only [Option.isSome_some] at hwrite
        injection hwrite with hEq
        exact Or.inl ⟨x₂, C₂, v₀, rfl, hx, (SymValCtx.extract?_eq_some_iff.mp hread).symm, hEq.symm⟩
  | anonHole u₂ C₂ =>
    dsimp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hu : Ω.getAnon? u₂ with
    | none => simp [hu] at hread
    | some v₀ =>
      simp only [hu] at hread hwrite; rw [hread] at hwrite
      simp only [Option.isSome_some] at hwrite
      injection hwrite with hEq
      exact Or.inr ⟨u₂, C₂, v₀, rfl, hu, (SymValCtx.extract?_eq_some_iff.mp hread).symm, hEq.symm⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymHole_read?_gen {Ω Ω' : SymState} {h_upd : SymHole} {v_old w : SymVal}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hread : h_upd.read? Ω = some v_old) (hwrite : h_upd.write? Ω w = some Ω')
    (hb : SymHole) (v₁ : SymVal) (hr : hb.read? Ω = some v₁) :
    ∃ v₁' : SymVal, (updSymHole h_upd w hb).read? Ω' = some v₁' ∧
      ((∀ σ τ, v₁ ≠ .sym σ τ ∧ v₁ ≠ .symB σ τ) → plugShapeRel v₁ v₁') := by
  rcases symHole_write?_cases hread hwrite with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
  · cases hb with
    | anonHole _ _ => exact ⟨v₁, by simpa [updSymHole, SymHole.read?] using hr, fun _ => plugShapeRel_self v₁⟩
    | localHole x₁ C₁ =>
      by_cases hxy : x₁ = x₂
      · subst hxy; simp only [SymHole.read?, hx] at hr
        obtain ⟨v₁', hpl, hres⟩ := updSymCtx_plug_gen (v_old := v_old) (w := w) C₁ C₂ v₁
          (fun C hneq heq => by cases C with | hole => exact hneq rfl | _ => rcases hleaf with ⟨_, _, hv⟩ | ⟨_, _, hv⟩ <;> (simp [hv, SymValCtx.plug] at heq))
          (fun heq => by rcases hleaf with ⟨σ, τ, hv⟩ | ⟨σ, τ, hv⟩; { exact Or.inl ⟨σ, τ, heq.trans hv⟩ }; { exact Or.inr ⟨σ, τ, heq.trans hv⟩ })
          ((SymValCtx.extract?_eq_some_iff.mp hr).symm.trans hrt.symm)
        refine ⟨v₁', by simp [updSymHole, SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff, hpl], fun hne => ?_⟩
        by_cases hc : C₁ = .hole
        · subst hc; refine hres (Or.inr fun hc2 => ?_)
          subst hc2; simp only [SymValCtx.plug] at hrt; simp only [SymValCtx.extract?_hole, Option.some.injEq] at hr
          rcases hleaf with ⟨σ, τ, hv⟩ | ⟨σ, τ, hv⟩
          · exact (hne σ τ).1 (hr.symm.trans (hrt.symm.trans hv))
          · exact (hne σ τ).2 (hr.symm.trans (hrt.symm.trans hv))
        · exact hres (Or.inl hc)
      · exact ⟨v₁, by simpa [updSymHole, beq_false_of_ne hxy, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] using hr, fun _ => plugShapeRel_self v₁⟩
  · cases hb with
    | localHole _ _ => exact ⟨v₁, by simpa [updSymHole, SymHole.read?] using hr, fun _ => plugShapeRel_self v₁⟩
    | anonHole u₁ C₁ =>
      by_cases huv : u₁ = u₂
      · subst huv; simp only [SymHole.read?, hu] at hr
        obtain ⟨v₁', hpl, hres⟩ := updSymCtx_plug_gen (v_old := v_old) (w := w) C₁ C₂ v₁
          (fun C hneq heq => by cases C with | hole => exact hneq rfl | _ => rcases hleaf with ⟨_, _, hv⟩ | ⟨_, _, hv⟩ <;> (simp [hv, SymValCtx.plug] at heq))
          (fun heq => by rcases hleaf with ⟨σ, τ, hv⟩ | ⟨σ, τ, hv⟩; { exact Or.inl ⟨σ, τ, heq.trans hv⟩ }; { exact Or.inr ⟨σ, τ, heq.trans hv⟩ })
          ((SymValCtx.extract?_eq_some_iff.mp hr).symm.trans hrt.symm)
        refine ⟨v₁', by simp [updSymHole, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff, hpl], fun hne => ?_⟩
        by_cases hc : C₁ = .hole
        · subst hc; refine hres (Or.inr fun hc2 => ?_)
          subst hc2; simp only [SymValCtx.plug] at hrt; simp only [SymValCtx.extract?_hole, Option.some.injEq] at hr
          rcases hleaf with ⟨σ, τ, hv⟩ | ⟨σ, τ, hv⟩
          · exact (hne σ τ).1 (hr.symm.trans (hrt.symm.trans hv))
          · exact (hne σ τ).2 (hr.symm.trans (hrt.symm.trans hv))
        · exact hres (Or.inl hc)
      · exact ⟨v₁, by simpa [updSymHole, beq_false_of_ne huv, SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huv)] using hr, fun _ => plugShapeRel_self v₁⟩

/-- Unconditional preservation of `BoxDerefPtrCoherence` across any `SymHole` write of a
    `boxDerefPtr`-free value `w` at a `.sym`/`.symB` leaf. -/
theorem BoxDerefPtrCoherence_write_symExpand (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω Ω' : SymState} {h_upd : SymHole} {v_old w : SymVal}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hread : h_upd.read? Ω = some v_old) (hwrite : h_upd.write? Ω w = some Ω')
    (hnobox : boxDerefPtrPlacesInVal w = []) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω' := by
  have hcases := symHole_write?_cases hread hwrite
  have hres_upd : ∀ {bp : SymPlace} {hb : SymHole}, ResolvePlace Ω bp hb → ResolvePlace Ω' bp (updSymHole h_upd w hb) := by
    have hloc_pres : ∀ x v, Ω.getLocal? x = some (.live v) → ∃ v', Ω'.getLocal? x = some (.live v') := fun x v hx => by
      rcases hcases with ⟨x₂, _, _, rfl, _, _, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
      · by_cases hxy : x = x₂
        · exact ⟨_, by subst hxy; exact SymState.getLocal?_setLocal_self _ _ _⟩
        · exact ⟨v, by simpa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] using hx⟩
      · exact ⟨v, hx⟩
    have hcomp_step : ∀ {h : SymHole} {S : SymValCtx} {v_s : SymVal},
        (∀ σ τ, S.plug v_s ≠ .sym σ τ ∧ S.plug v_s ≠ .symB σ τ) → h.read? Ω = some (S.plug v_s) →
        match S with
        | .tuple pre .hole post => ∃ pre' post', pre'.length = pre.length ∧ updSymHole h_upd w (h.comp (.tuple pre .hole post)) = (updSymHole h_upd w h).comp (.tuple pre' .hole post')
        | .variant tid vid d pre .hole post => ∃ pre' post', pre'.length = pre.length ∧ updSymHole h_upd w (h.comp (.variant tid vid d pre .hole post)) = (updSymHole h_upd w h).comp (.variant tid vid d pre' .hole post')
        | .array et pre .hole post => ∃ pre' post', pre'.length = pre.length ∧ updSymHole h_upd w (h.comp (.array et pre .hole post)) = (updSymHole h_upd w h).comp (.array et pre' .hole post')
        | .slice et pre .hole post => ∃ pre' post', pre'.length = pre.length ∧ updSymHole h_upd w (h.comp (.slice et pre .hole post)) = (updSymHole h_upd w h).comp (.slice et pre' .hole post')
        | .box .hole => updSymHole h_upd w (h.comp (.box .hole)) = (updSymHole h_upd w h).comp (.box .hole)
        | .borrowMut ℓ .hole => updSymHole h_upd w (h.comp (.borrowMut ℓ .hole)) = (updSymHole h_upd w h).comp (.borrowMut ℓ .hole)
        | _ => True := by
      intro h S v_s hne hr; rcases hcases with ⟨x₂, C₂, _, rfl, hx₂, hrt₂, _⟩ | ⟨u₂, C₂, _, rfl, hu₂, hrt₂, _⟩
      · cases h with
        | anonHole _ _ =>
          cases S with
          | tuple pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | variant tid vid d pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | array et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | slice et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | box S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp] | _ => trivial
          | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp] | _ => trivial
          | _ => trivial
        | localHole x₁ C₁ =>
          by_cases hxy : x₁ = x₂
          · subst hxy; simp only [SymHole.read?, hx₂] at hr
            have hsub := updSymCtx_comp_step (w := w) hleaf C₁ S C₂ v_s hne (by rw [SymValCtx.plug_comp, ← SymValCtx.extract?_eq_some_iff.mp hr, hrt₂])
            cases S with
            | tuple pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | variant tid vid d pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | array et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | slice et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | box S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp, hsub] | _ => trivial
            | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp, hsub] | _ => trivial
            | _ => trivial
          · cases S with
            | tuple pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne hxy, SymHole.comp]⟩ | _ => trivial
            | variant tid vid d pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne hxy, SymHole.comp]⟩ | _ => trivial
            | array et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne hxy, SymHole.comp]⟩ | _ => trivial
            | slice et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne hxy, SymHole.comp]⟩ | _ => trivial
            | box S_i => cases S_i with | hole => simp [updSymHole, beq_false_of_ne hxy, SymHole.comp] | _ => trivial
            | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymHole, beq_false_of_ne hxy, SymHole.comp] | _ => trivial
            | _ => trivial
      · cases h with
        | localHole _ _ =>
          cases S with
          | tuple pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | variant tid vid d pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | array et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | slice et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, SymHole.comp]⟩ | _ => trivial
          | box S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp] | _ => trivial
          | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp] | _ => trivial
          | _ => trivial
        | anonHole u₁ C₁ =>
          by_cases huv : u₁ = u₂
          · subst huv; simp only [SymHole.read?, hu₂] at hr
            have hsub := updSymCtx_comp_step (w := w) hleaf C₁ S C₂ v_s hne (by rw [SymValCtx.plug_comp, ← SymValCtx.extract?_eq_some_iff.mp hr, hrt₂])
            cases S with
            | tuple pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | variant tid vid d pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | array et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | slice et pre S_i post => cases S_i with | hole => rcases hsub with ⟨pre', post', hl, hr'⟩; exact ⟨pre', post', hl, by simp [updSymHole, SymHole.comp, hr']⟩ | _ => trivial
            | box S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp, hsub] | _ => trivial
            | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymHole, SymHole.comp, hsub] | _ => trivial
            | _ => trivial
          · cases S with
            | tuple pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne huv, SymHole.comp]⟩ | _ => trivial
            | variant tid vid d pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne huv, SymHole.comp]⟩ | _ => trivial
            | array et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne huv, SymHole.comp]⟩ | _ => trivial
            | slice et pre S_i post => cases S_i with | hole => exact ⟨pre, post, rfl, by simp [updSymHole, beq_false_of_ne huv, SymHole.comp]⟩ | _ => trivial
            | box S_i => cases S_i with | hole => simp [updSymHole, beq_false_of_ne huv, SymHole.comp] | _ => trivial
            | borrowMut ℓ S_i => cases S_i with | hole => simp [updSymHole, beq_false_of_ne huv, SymHole.comp] | _ => trivial
            | _ => trivial
    intro bp hb hres; induction hres with
    | @loc x v hlook => obtain ⟨v', hv'⟩ := hloc_pres x v hlook; rw [show updSymHole h_upd w (.localHole x .hole) = .localHole x .hole by cases h_upd <;> simp [updSymHole, updSymCtx]]; exact .loc hv'
    | @fieldTuple p h fid pre post f hp hrt hfid ih =>
      obtain ⟨v₁', hrt', hres⟩ := updSymHole_read?_gen hleaf hread hwrite h (.tuple (pre ++ f :: post)) hrt
      obtain ⟨fs', hrt_eq, _⟩ := hres (by simp); rw [hrt_eq] at hrt'
      obtain ⟨pre', _, hplen, hcomp⟩ := hcomp_step (h := h) (S := .tuple pre .hole post) (v_s := f) (by simp [SymValCtx.plug]) hrt
      obtain ⟨f', hf', _⟩ := updSymHole_read?_gen hleaf hread hwrite (h.comp (.tuple pre .hole post)) f (by rw [SymHole.read?_comp, hrt]; simp [SymValCtx.extract?])
      rw [hcomp, SymHole.read?_comp, hrt'] at hf'; have hfs := SymValCtx.extract?_eq_some_iff.mp hf'; simp only [SymValCtx.plug, SymVal.tuple.injEq] at hfs; rw [hcomp]; exact .fieldTuple ih (hfs ▸ hrt') (hplen.trans hfid)
    | @fieldVariant p h tyId vid disc fid pre post f hp hrt hfid ih =>
      obtain ⟨v₁', hrt', hres⟩ := updSymHole_read?_gen hleaf hread hwrite h (.variant tyId vid disc (pre ++ f :: post)) hrt
      obtain ⟨fs', hrt_eq, _⟩ := hres (by simp); rw [hrt_eq] at hrt'
      obtain ⟨pre', _, hplen, hcomp⟩ := hcomp_step (h := h) (S := .variant tyId vid disc pre .hole post) (v_s := f) (by simp [SymValCtx.plug]) hrt
      obtain ⟨f', hf', _⟩ := updSymHole_read?_gen hleaf hread hwrite (h.comp (.variant tyId vid disc pre .hole post)) f (by rw [SymHole.read?_comp, hrt]; simp [SymValCtx.extract?])
      rw [hcomp, SymHole.read?_comp, hrt'] at hf'; have hfs := SymValCtx.extract?_eq_some_iff.mp hf'; simp only [SymValCtx.plug, SymVal.variant.injEq] at hfs; rw [hcomp]; exact .fieldVariant ih (hfs.2.2.2 ▸ hrt') (hplen.trans hfid)
    | @indexArray p h elemTy idx fromEnd pre post e hp hrt hidx ih =>
      obtain ⟨v₁', hrt', hres⟩ := updSymHole_read?_gen hleaf hread hwrite h (.array elemTy (pre ++ e :: post)) hrt
      obtain ⟨es', hrt_eq, hlen'⟩ := hres (by simp); rw [hrt_eq] at hrt'
      obtain ⟨pre', post', hplen, hcomp⟩ := hcomp_step (h := h) (S := .array elemTy pre .hole post) (v_s := e) (by simp [SymValCtx.plug]) hrt
      obtain ⟨e', he', _⟩ := updSymHole_read?_gen hleaf hread hwrite (h.comp (.array elemTy pre .hole post)) e (by rw [SymHole.read?_comp, hrt]; simp [SymValCtx.extract?])
      rw [hcomp, SymHole.read?_comp, hrt'] at he'; have hes := SymValCtx.extract?_eq_some_iff.mp he'; simp only [SymValCtx.plug, SymVal.array.injEq] at hes
      have hlp : post'.length = post.length := by have h1 := congrArg List.length hes.2; rw [h1] at hlen'; simp at hlen'; omega
      rw [hcomp]; exact .indexArray ih (hes.2 ▸ hrt') (by rw [hplen, hlp]; exact hidx)
    | @indexSlice p h elemTy idx fromEnd pre post e hp hrt hidx ih =>
      obtain ⟨v₁', hrt', hres⟩ := updSymHole_read?_gen hleaf hread hwrite h (.slice elemTy (pre ++ e :: post)) hrt
      obtain ⟨es', hrt_eq, hlen'⟩ := hres (by simp); rw [hrt_eq] at hrt'
      obtain ⟨pre', post', hplen, hcomp⟩ := hcomp_step (h := h) (S := .slice elemTy pre .hole post) (v_s := e) (by simp [SymValCtx.plug]) hrt
      obtain ⟨e', he', _⟩ := updSymHole_read?_gen hleaf hread hwrite (h.comp (.slice elemTy pre .hole post)) e (by rw [SymHole.read?_comp, hrt]; simp [SymValCtx.extract?])
      rw [hcomp, SymHole.read?_comp, hrt'] at he'; have hes := SymValCtx.extract?_eq_some_iff.mp he'; simp only [SymValCtx.plug, SymVal.slice.injEq] at hes
      have hlp : post'.length = post.length := by have h1 := congrArg List.length hes.2; rw [h1] at hlen'; simp at hlen'; omega
      rw [hcomp]; exact .indexSlice ih (hes.2 ▸ hrt') (by rw [hplen, hlp]; exact hidx)
    | @derefMut p h ℓ inner hp hrt ih =>
      obtain ⟨v₁', hrt', hres⟩ := updSymHole_read?_gen hleaf hread hwrite h (.borrowMut ℓ inner) hrt
      obtain ⟨inner', hrt_eq⟩ := hres (by simp); rw [hrt_eq] at hrt'
      rw [hcomp_step (h := h) (S := .borrowMut ℓ .hole) (v_s := inner) (by simp [SymValCtx.plug]) hrt]; exact .derefMut ih hrt'
    | @derefBox p h inner hp hrt ih =>
      obtain ⟨v₁', hrt', hres⟩ := updSymHole_read?_gen hleaf hread hwrite h (.box inner) hrt
      obtain ⟨inner', hrt_eq⟩ := hres (by simp); rw [hrt_eq] at hrt'
      rw [hcomp_step (h := h) (S := .box .hole) (v_s := inner) (by simp [SymValCtx.plug]) hrt]; exact .derefBox ih hrt'
    | @derefBoxPtr p boxPlace h h_box innerTy inner hp hrt hbox hrtBox ihp ihBox =>
      obtain ⟨v₁', hrt', hres1⟩ := updSymHole_read?_gen hleaf hread hwrite h (.boxDerefPtr boxPlace innerTy) hrt
      have hrt_eq := hres1 (by simp); rw [hrt_eq] at hrt'
      obtain ⟨v₂', hrtBox', hres2⟩ := updSymHole_read?_gen hleaf hread hwrite h_box (.box inner) hrtBox
      obtain ⟨inner', hrtBox_eq⟩ := hres2 (by simp); rw [hrtBox_eq] at hrtBox'
      rw [hcomp_step (h := h_box) (S := .box .hole) (v_s := inner) (by simp [SymValCtx.plug]) hrtBox]
      exact .derefBoxPtr ihp hrt' ihBox hrtBox'
  have hrev_src : ∀ h_src bp it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
      ∃ h_src_old : SymHole, h_src_old.read? Ω = some (.boxDerefPtr bp it) ∧ ∀ llbcLoc llbcAnon, holeLLBCVal? llbcLoc llbcAnon h_src = holeLLBCVal? llbcLoc llbcAnon h_src_old := by
    have hinv_box : ∀ C₁ C₂ : SymValCtx, ∀ bp it, C₁.plug (.boxDerefPtr bp it) = C₂.plug w → ∃ v₁', (updSymCtx v_old C₁ C₂).plug v₁' = C₂.plug v_old ∧ v₁' = .boxDerefPtr bp it := fun C₁ C₂ bp it heq => by
      have hnd : ∀ C : SymValCtx, C ≠ .hole → C.plug (.boxDerefPtr bp it) = w → False := fun C _ h3 => by
        have hm := mem_boxDerefPtrPlacesInVal_plug C (.boxDerefPtr bp it) bp (by simp [boxDerefPtrPlacesInVal]); rw [h3, hnobox] at hm; cases hm
      have hsame : SymVal.boxDerefPtr bp it = w → (∃ σ τ, SymVal.boxDerefPtr bp it = .sym σ τ) ∨ (∃ σ τ, SymVal.boxDerefPtr bp it = .symB σ τ) := fun h3 => by
        have hm : bp ∈ boxDerefPtrPlacesInVal w := by rw [← h3]; simp [boxDerefPtrPlacesInVal]
        rw [hnobox] at hm; cases hm
      obtain ⟨v₁', hpl, hres⟩ := updSymCtx_plug_gen (v_old := w) (w := v_old) C₁ C₂ (.boxDerefPtr bp it) hnd hsame heq
      refine ⟨v₁', hpl, hres ?_⟩
      by_cases h1 : C₁ = .hole
      · right; intro h2; subst h1 h2; simp only [SymValCtx.plug] at heq
        have hm : bp ∈ boxDerefPtrPlacesInVal w := by rw [← heq]; simp [boxDerefPtrPlacesInVal]
        rw [hnobox] at hm; cases hm
      · exact Or.inl h1
    intro h_src bp it hsr'; rcases hcases with ⟨x₂, C₂, _, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, _, rfl, hu, hrt, rfl⟩
    · cases h_src with
      | anonHole u C₁ => exact ⟨.anonHole u C₁, hsr', fun _ _ => rfl⟩
      | localHole x₁ C₁ =>
        by_cases hxy : x₁ = x₂
        · subst hxy; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hsr'
          obtain ⟨_, hpl, rfl⟩ := hinv_box C₁ C₂ bp it (SymValCtx.extract?_eq_some_iff.mp hsr').symm
          exact ⟨.localHole x₁ (updSymCtx v_old C₁ C₂), by simp [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff, hrt, hpl], fun _ _ => by simp [holeLLBCVal?, updSymCtx_llbc]⟩
        · exact ⟨.localHole x₁ C₁, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] using hsr', fun _ _ => rfl⟩
    · cases h_src with
      | localHole x₁ C₁ => exact ⟨.localHole x₁ C₁, hsr', fun _ _ => rfl⟩
      | anonHole u₁ C₁ =>
        by_cases huv : u₁ = u₂
        · subst huv; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hsr'
          obtain ⟨_, hpl, rfl⟩ := hinv_box C₁ C₂ bp it (SymValCtx.extract?_eq_some_iff.mp hsr').symm
          exact ⟨.anonHole u₁ (updSymCtx v_old C₁ C₂), by simp [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff, hrt, hpl], fun _ _ => by simp [holeLLBCVal?, updSymCtx_llbc]⟩
        · exact ⟨.anonHole u₁ C₁, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huv)] using hsr', fun _ _ => rfl⟩
  have hanon_pres : ∀ u, (Ω.getAnon? u).isSome → (Ω'.getAnon? u).isSome := fun u hu => by
    rcases hcases with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, _, _, rfl, _, _, rfl⟩
    · exact hu
    · by_cases huv : u = u₂
      · exact by subst huv; simp [SymState.getAnon?_setAnon_self]
      · simpa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huv)] using hu
  unfold BoxDerefPtrCoherence; iintro ⟨%halive, #Hlist⟩
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hmem => by
    have hm := (allBoxDerefPtrPlaces_write?_sub hwrite bp hmem).elim (fun h => by rw [hnobox] at h; cases h) id
    obtain ⟨hb, inner, hres, hrb⟩ := halive bp hm; obtain ⟨_, hrb', hfn⟩ := updSymHole_read?_gen hleaf hread hwrite hb (.box inner) hrb
    obtain ⟨inner', hrb_new⟩ := hfn (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩); rw [hrb_new] at hrb'; exact ⟨updSymHole h_upd w hb, inner', hres_upd hres, hrb'⟩
  isplitr; · ipureintro; exact halive'
  suffices hstep : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF} BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω' bp by
    suffices hgen : ∀ ps : List SymPlace, (∀ bp ∈ ps, ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF} BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω' bp) →
        ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF} ([∗list] q ∈ ps, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω' q) by
      iapply (hgen Ω'.allBoxDerefPtrPlaces hstep); iexact Hlist
    intro ps hps; induction ps with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons bp bps ih =>
      iintro #HL; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr
      · iapply (hps bp (.head _)); iexact HL
      · iapply (ih fun q hq => hps q (.tail _ hq)); iexact HL
  intro bp hmem'; iintro #HL; have hm := (allBoxDerefPtrPlaces_write?_sub hwrite bp hmem').elim (fun h => by rw [hnobox] at h; cases h) id
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hm) $$ HL with #Hbp
  unfold BoxDerefPtrTargetCoh; icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hrb, hll_hb, hraw⟩, #Hbak⟩
  obtain ⟨_, hrb', hfn⟩ := updSymHole_read?_gen hleaf hread hwrite hb (.box inner) hrb; obtain ⟨inner', hrb_new⟩ := hfn (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩); rw [hrb_new] at hrb'
  iexists updSymHole h_upd w hb, inner', p_heap, inner_v; isplitr
  · ipureintro; refine ⟨hres_upd hres, hrb', (updSymHole_llbc h_upd w hb llbcLoc llbcAnon).trans hll_hb, fun h_src it hsr' => ?_⟩
    obtain ⟨h_src_old, hsr_old, hll_src⟩ := hrev_src h_src bp it hsr'; exact (hll_src llbcLoc llbcAnon).trans (hraw h_src_old it hsr_old)
  · have hbak_loc : ∀ Ω₁ Ω₂ x C₁ C₂, boxTargetBak env fr localPty? Ω₁ (.localHole x C₁) = boxTargetBak env fr localPty? Ω₂ (.localHole x C₂) := fun _ _ _ _ _ => rfl
    cases hb with
    | localHole x C =>
      cases h_upd with
      | localHole x₂ C₂ =>
        by_cases hx : x = x₂
        · simp only [updSymHole, beq_iff_eq, hx, ↓reduceIte]; rw [hbak_loc Ω' Ω _ _ C]; iexact Hbak
        · simp only [updSymHole, beq_iff_eq, hx, ↓reduceIte]; rw [hbak_loc Ω' Ω _ C C]; iexact Hbak
      | anonHole _ _ => dsimp only [updSymHole]; rw [hbak_loc Ω' Ω _ C C]; iexact Hbak
    | anonHole u C =>
      have hu_some : (Ω.getAnon? u).isSome := by simp only [SymHole.read?] at hrb; cases hg : Ω.getAnon? u <;> simp_all
      cases h_upd with
      | localHole _ _ => dsimp only [updSymHole, boxTargetBak]; ipureintro; exact hanon_pres u hu_some
      | anonHole u₂ C₂ =>
        by_cases hu : u = u₂
        · subst hu; simp only [updSymHole, beq_iff_eq, ↓reduceIte, boxTargetBak]; ipureintro; exact hanon_pres u hu_some
        · simp only [updSymHole, beq_iff_eq, hu, ↓reduceIte, boxTargetBak]; ipureintro; exact hanon_pres u hu_some

end PrelimAndFocus

/-! ## Section 2: Borrow-Free `.sym` Expansions, `bindSym*` Bridges, & `valSymBShrFracSum` Conservation -/

section ExpandSymAndFracConservation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Build `Γ'` and `OwnValLoanFracList` for `((σs.zip tys).map (fun (σ', ty) => .sym σ' ty))`
    from `fs.ownRelList` and `FieldHiListCarrierRel` (`expandSymTuple` / `expandSymStruct`). -/
private theorem insertFieldHiListSym
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} :
    ∀ (k : Nat) (σs : List SymId) (tys : List SymTy) (fs : FieldHiList T GF Eff pc)
      (tup : rightProdType (tys.map ctx.carrier)) (b_fs : fs.HiTy) (vs : List LLBCVal)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_l1 : SymValEnv ctx)
      (hres_fs : FieldHiListResolved env tys fs),
      σs.Nodup → σs.length = tys.length → vs.length = tys.length →
      FieldHiListCarrierRel env ctx bridge.rel tys fs hres_fs tup b_fs →
      fs.ownRelList γt b_fs vs ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_l1' : SymValEnv ctx),
          ⌜bindSymsRightProd? ctx σs tys tup Γ_l1 = some Γ_l1' ∧
           (∀ σ' τ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_l1' σ' τ' = Γ_l1 σ' τ') ∧
           (∀ (i : Nat) σᵢ tyᵢ, σs[i]? = some σᵢ → tys[i]? = some tyᵢ →
             ∃ (Hᵢ : HiTyRel T GF Eff pc) (hresᵢ : env.resolve? tyᵢ = some Hᵢ) (aᵢ : Hᵢ.HiTy) (aᵢ_l1 : ctx.carrier tyᵢ),
               Γ'.Binds σᵢ Hᵢ aᵢ ∧ Γ_l1' σᵢ tyᵢ = some aᵢ_l1 ∧ bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ)⌝ ∗
          OwnValLoanFracList env L Γ' Γ_symB S γt F k ((σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty) tys vs
  | k, [], [], .nil, _, (), [], Γ, Γ_l1, _, _, _, _, _ => by
    dsimp only [FieldHiList.ownRelList]
    iintro _; iexists Γ, Γ_l1
    isplitr; · ipureintro; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ hs => by simp at hs⟩
    · simp only [List.zip_nil_left, List.map_nil]; iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).mpr; itrivial
  | k, [σ], [ty], .cons H .nil, a_tup, (b, ()), [v], Γ, Γ_l1, hres_fs, _, _, _, hrel => by
    have hrel₀ : bridge.rel ty H hres_fs.1 a_tup b := by dsimp only [FieldHiListCarrierRel] at hrel; exact hrel
    dsimp only [FieldHiList.ownRelList]; iintro ⟨Hown, _⟩
    let Γ' := Γ.insert σ H b; let Γ_l1' := Γ_l1.insert σ ty a_tup
    iexists Γ', Γ_l1'; isplitr
    · ipureintro; refine ⟨by simp [bindSymsRightProd?, Γ_l1'], fun σ' τ' hne => ?_, fun i σᵢ tyᵢ hs ht => ?_⟩
      · have hne' : σ' ≠ σ := fun he => hne (he ▸ .head _)
        exact ⟨SymValTypedEnv.get?_insert_ne Γ hne' H b, SymValEnv.insert_ne Γ_l1 ty τ' a_tup (Or.inl hne')⟩
      · cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
                  exact ⟨H, hres_fs.1, b, a_tup, SymValTypedEnv.binds_insert_self Γ σ H b, SymValEnv.insert_self Γ_l1 σ ty a_tup, hrel₀⟩
        | succ _ => simp at hs
    · simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
      iapply (OwnValLoanFracList_cons_iff env L Γ' Γ_symB S γt F k (.sym σ ty) [] ty [] v []).mpr
      isplitl [Hown]
      · iapply (OwnValLoanFrac_sym_iff env L Γ' Γ_symB S γt (F.atIdx k) σ ty ty v b hres_fs.1 (SymValTypedEnv.binds_insert_self Γ σ H b)).mpr; iexact Hown
      · iapply (OwnValLoanFracList_nil_iff env L Γ' Γ_symB S γt F (k + 1)).mpr; itrivial
  | k, σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, .cons H₁ (.cons H₂ rest), tup, (b₁, b_rest), v₁ :: vs,
      Γ, Γ_l1, hres_fs, hnd, hlen, hvlen, hrel => by
    rw [List.nodup_cons] at hnd; simp only [List.length_cons, Nat.succ.injEq] at hlen hvlen
    cases vs with
    | nil => simp at hvlen
    | cons v₂ vs' =>
      have hrel_pair : bridge.rel ty₁ H₁ hres_fs.1 tup.1 b₁ ∧
          FieldHiListCarrierRel env ctx bridge.rel (ty₂ :: tys) (.cons H₂ rest) hres_fs.2 tup.2 b_rest := hrel
      dsimp only [FieldHiList.ownRelList]; iintro ⟨Hhd, Htl⟩
      let Γ₁ := Γ.insert σ₁ H₁ b₁; let a₁_tup := tup.1
      let Γ_l1₁ := Γ_l1.insert σ₁ ty₁ a₁_tup
      have hrec := insertFieldHiListSym (env := env) (L := L) (Γ_symB := Γ_symB) (S := S) (γt := γt) (F := F) (k + 1) (σ₂ :: σs) (ty₂ :: tys) (.cons H₂ rest) tup.2
          b_rest (v₂ :: vs') Γ₁ Γ_l1₁ hres_fs.2 hnd.2 (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hrel_pair.2
      dsimp only [FieldHiList.ownRelList] at hrec
      icases hrec $$ Htl with ⟨%Γ', %Γ_l1', %⟨hbind, hpres, hget⟩, Htl'⟩
      iexists Γ', Γ_l1'; isplitr
      · ipureintro; refine ⟨by unfold bindSymsRightProd?; exact hbind, fun σ' τ' hnot => ?_, fun i σᵢ tyᵢ hs ht => ?_⟩
        · have hne1 : σ' ≠ σ₁ := fun he => hnot (he ▸ .head _)
          exact ⟨(hpres σ' τ' (fun hm => hnot (.tail _ hm))).1.trans (SymValTypedEnv.get?_insert_ne Γ hne1 H₁ b₁),
            (hpres σ' τ' (fun hm => hnot (.tail _ hm))).2.trans (SymValEnv.insert_ne Γ_l1 ty₁ τ' a₁_tup (Or.inl hne1))⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
            obtain ⟨b₀, hg0, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self Γ σ₁ H₁ b₁
            exact ⟨H₁, hres_fs.1, b₁, a₁_tup, ⟨b₀, (hpres σ₁ ty₁ hnd.1).1.trans hg0, hH, hbeq⟩,
              (hpres σ₁ ty₁ hnd.1).2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ a₁_tup), hrel_pair.1⟩
          | succ j => exact hget j σᵢ tyᵢ hs ht
      · simp only [List.zip_cons_cons, List.map_cons]
        have hcons := OwnValLoanFracList_cons_iff env L Γ' Γ_symB S γt F k (.sym σ₁ ty₁)
          ((σ₂ :: σs).zip (ty₂ :: tys) |>.map fun (σ', ty) => SymVal.sym σ' ty) ty₁ (ty₂ :: tys) v₁ (v₂ :: vs')
        simp only [List.zip_cons_cons, List.map_cons] at hcons
        iapply hcons.mpr
        isplitl [Hhd]
        · obtain ⟨b₀, hg0, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self Γ σ₁ H₁ b₁
          iapply (OwnValLoanFrac_sym_iff env L Γ' Γ_symB S γt (F.atIdx k) σ₁ ty₁ ty₁ v₁ b₁ hres_fs.1
            ⟨b₀, (hpres σ₁ ty₁ hnd.1).1.trans hg0, hH, hbeq⟩).mpr; iexact Hhd
        · iexact Htl'
  | _, _, tys, .nil, _, _, _ :: _, _, _, hres_fs, _, _, hvlen, _ => by cases tys with | nil => cases hvlen | cons _ _ => exact False.elim hres_fs
  | _, [], _ :: _, _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, [_], _ :: _ :: _, _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _ :: _, [_], _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, _ :: _, .nil, _, _, _, _, _, hres_fs, _, _, _, _ => by exact False.elim hres_fs
  | _, [_], [_], .cons _ (.cons _ _), _, _, _, _, _, hres_fs, _, _, _, _ => by simp [FieldHiListResolved] at hres_fs
  | _, _ :: _ :: _, _ :: _ :: _, .cons _ .nil, _, _, _, _, _, hres_fs, _, _, _, _ => by simp [FieldHiListResolved] at hres_fs
  | _, [_], [_], .cons _ .nil, _, _, [], _, _, _, _, _, hvlen, _ => by simp at hvlen
  | _, [_], [_], .cons _ .nil, _, _, _ :: _ :: _, _, _, _, _, _, hvlen, _ => by simp at hvlen

/-- `bindSymPairsTyped?` over `unpackRightProd` agrees with `bindSymsRightProd?`. -/
theorem bindSymPairsTyped?_unpackRightProd_eq {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy) (tup : rightProdType (tys.map ctx.carrier)) (Γ : SymValEnv ctx),
      σs.length = tys.length →
      bindSymPairsTyped? ctx (σs.zip tys) (unpackRightProd ctx tys tup) Γ = bindSymsRightProd? ctx σs tys tup Γ
  | [], [], (), Γ, _ => rfl
  | [_], [_], _, _, _ => by simp [unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?]
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, (a₁, tl), Γ, hlen => by
    simp only [List.zip_cons_cons, unpackRightProd, bindSymPairsTyped?, ↓reduceDIte, bindSymsRightProd?]
    exact bindSymPairsTyped?_unpackRightProd_eq (σ₂ :: σs) (ty₂ :: tys) tl (Γ.insert σ₁ ty₁ a₁) (Nat.succ.inj hlen)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by simp at h

/-- Value-level soundness for `expandSymBox` on `OwnValLoanFrac`. -/
theorem expandAdt_expandSymBox
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    {σ σ' : SymId} {innerTy : SymTy} {v_llbc : LLBCVal}
    {H_box : HiTyRel T GF Eff pc} {a_box_hi : H_box.HiTy} {a_box_l1 : ctx.carrier (.box innerTy)}
    (hres_box : env.resolve? (.box innerTy) = some H_box) (hb : Γ.Binds σ H_box a_box_hi)
    (hrel_box : bridge.rel (.box innerTy) H_box hres_box a_box_l1 a_box_hi) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.box innerTy)) (.box innerTy) v_llbc ⊢@{IProp GF}
      ∃ (H_in : HiTyRel T GF Eff pc) (hres_in : env.resolve? innerTy = some H_in) (a_in_hi : H_in.HiTy),
        ⌜bridge.rel innerTy H_in hres_in (cast (ctx.carrier_box innerTy) a_box_l1) a_in_hi⌝ ∗
        OwnValLoanFrac env L (Γ.insert σ' H_in a_in_hi) Γ_symB S γt F (.box (.sym σ' innerTy)) (.box innerTy) v_llbc := by
  have hrb := resolveSymHiTyRel?_box env innerTy; dsimp only [HiTypeEnv.resolve?] at hres_box; rw [hres_box] at hrb
  cases hri : resolveSymHiTyRel? env innerTy with
  | none => rw [hri] at hrb; cases hrb
  | some H_in =>
    rw [hri] at hrb; dsimp only at hrb
    split at hrb
    · rename_i hsz; cases hrb
      have hrel_in := (bridge.rel_box innerTy H_in hsz hri hres_box a_box_l1 a_box_hi).mp hrel_box
      refine (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ (.box innerTy) (.box innerTy) v_llbc a_box_hi hres_box hb).1.trans ?_
      cases v_llbc with
      | box p_heap inner_v =>
        dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]
        iintro Hown; iexists H_in, hri, (a_box_hi : H_in.HiTy); isplitr; · ipureintro; exact hrel_in
        iapply (OwnValLoanFrac_box_iff env L (Γ.insert σ' H_in a_box_hi) Γ_symB S γt F (.sym σ' innerTy) innerTy p_heap inner_v).2
        iapply (OwnValLoanFrac_sym_iff env L (Γ.insert σ' H_in a_box_hi) Γ_symB S γt F.atInner σ' innerTy innerTy inner_v
          (a_box_hi : H_in.HiTy) hri (H_τ := H_in) (SymValTypedEnv.binds_insert_self Γ σ' H_in a_box_hi)).2; iexact Hown
      | _ => dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]; iintro %hf; cases hf
    · cases hrb

/-- Value-level soundness for `expandSymTuple` on `OwnValLoanFrac`. -/
theorem expandAdt_expandSymTuple
    {sc : CharonStateCtx T GF Eff pc krate fd} (hcoh_env : ExpandAdtEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    {σ : SymId} {elemTys : List SymTy} {σs : List SymId} {v_llbc : LLBCVal}
    {H_tup : HiTyRel T GF Eff pc} {a_tup_hi : H_tup.HiTy} {a_tup_l1 : sc.ctx.carrier (.tuple elemTys)}
    (Γ_l1 : SymValEnv sc.ctx) (hnodup : σs.Nodup) (hlen : σs.length = elemTys.length)
    (hres_tup : sc.env.resolve? (.tuple elemTys) = some H_tup) (hb : Γ.Binds σ H_tup a_tup_hi)
    (hrel_tup : sc.bridge.rel (.tuple elemTys) H_tup hres_tup a_tup_l1 a_tup_hi) :
    OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.sym σ (.tuple elemTys)) (.tuple elemTys) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_l1' : SymValEnv sc.ctx),
        ⌜bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup_l1) Γ_l1 = some Γ_l1' ∧
         (∀ σ' τ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_l1' σ' τ' = Γ_l1 σ' τ') ∧
         (∀ (i : Nat) σᵢ tyᵢ, σs[i]? = some σᵢ → elemTys[i]? = some tyᵢ →
           ∃ (Hᵢ : HiTyRel T GF Eff pc) (hresᵢ : sc.env.resolve? tyᵢ = some Hᵢ) (aᵢ : Hᵢ.HiTy) (aᵢ_l1 : sc.ctx.carrier tyᵢ),
             Γ'.Binds σᵢ Hᵢ aᵢ ∧ Γ_l1' σᵢ tyᵢ = some aᵢ_l1 ∧ sc.bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ)⌝ ∗
        OwnValLoanFrac sc.env L Γ' Γ_symB S γt F (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) (.tuple elemTys) v_llbc := by
  cases elemTys with
  | nil =>
    have hnil : σs = [] := List.length_eq_zero_iff.mp hlen; subst hnil
    have hunit : H_tup = unitHiTyRel pc := by dsimp only [HiTypeEnv.resolve?] at hres_tup; rw [resolveSymHiTyRel?.eq_def] at hres_tup; simp at hres_tup; exact hres_tup.symm
    subst hunit; cases a_tup_hi; refine (OwnValLoanFrac_sym_iff sc.env L Γ Γ_symB S γt F σ (.tuple []) (.tuple []) v_llbc () hres_tup hb).1.trans ?_
    rw [unitHiTyRel_ownRel]; iintro %hv; subst hv
    rw [show (LLBCVal.unit : LLBCVal) = .tuple [] from rfl]; iexists Γ, Γ_l1
    isplitr; · ipureintro; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ hs => by simp at hs⟩
    · simp only [List.zip_nil_left, List.map_nil]
      iapply (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F [] [] []).2; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
      iapply (OwnValLoanFracList_nil_iff sc.env L Γ Γ_symB S γt F 0).2; itrivial
  | cons e es =>
    obtain ⟨fs, hres_fs, b_fs, hrel_fs, hown_fs⟩ := hcoh_env.tuple_ok (e :: es) H_tup hres_tup (by simp) γt a_tup_l1 a_tup_hi hrel_tup
    refine (OwnValLoanFrac_sym_iff sc.env L Γ Γ_symB S γt F σ (.tuple (e :: es)) (.tuple (e :: es)) v_llbc a_tup_hi hres_tup hb).1.trans ?_
    refine (hown_fs v_llbc).trans ?_; iintro ⟨%vs, %hv_pair, Hlist⟩; rcases hv_pair with ⟨hv, hvlen⟩; subst hv
    icases insertFieldHiListSym 0 σs (e :: es) fs (cast (sc.ctx.carrier_tuple (e :: es)) a_tup_l1) b_fs vs Γ Γ_l1
      hres_fs hnodup hlen hvlen hrel_fs $$ Hlist with ⟨%Γ', %Γ_l1', %hmeta, Hfrac_list⟩
    iexists Γ', Γ_l1'; isplitr; · ipureintro; exact hmeta
    iapply (OwnValLoanFrac_tuple_iff sc.env L Γ' Γ_symB S γt F ((σs.zip (e :: es)).map fun (σ', ty) => .sym σ' ty) (e :: es) vs).2
    isplitr; · { ipureintro; simp [hlen, hvlen] }; iexact Hfrac_list

/-- Value-level soundness for `expandSymStruct` (`var? = none` and `var? = some (vid, disc)`) on `OwnValLoanFrac`. -/
theorem expandAdt_expandSymStruct
    {sc : CharonStateCtx T GF Eff pc krate fd} (hcoh_env : ExpandAdtEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId} {v_llbc : LLBCVal}
    {H_adt : HiTyRel T GF Eff pc} {a_adt_hi : H_adt.HiTy} {a_adt_l1 : sc.ctx.carrier (.adt id rs ts cs trs)}
    (Γ_l1 : SymValEnv sc.ctx) (hadt : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys))
    (hnodup : σs.Nodup) (hlen : σs.length = fieldTys.length)
    (hres_adt : sc.env.resolve? (.adt id rs ts cs trs) = some H_adt) (hb : Γ.Binds σ H_adt a_adt_hi)
    (hrel_adt : sc.bridge.rel (.adt id rs ts cs trs) H_adt hres_adt a_adt_l1 a_adt_hi) :
    OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_l1' : SymValEnv sc.ctx),
        ⌜(match var? with
          | none => ∃ tup, sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt_l1 = some tup ∧
              bindSymsRightProd? sc.ctx σs fieldTys tup Γ_l1 = some Γ_l1'
          | some (vid, disc) => ∃ tup, sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt_l1 = some (vid, disc, ⟨fieldTys, tup⟩) ∧
              bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fieldTys tup) Γ_l1 = some Γ_l1') ∧
         (∀ σ' τ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_l1' σ' τ' = Γ_l1 σ' τ') ∧
         (∀ (i : Nat) σᵢ tyᵢ, σs[i]? = some σᵢ → fieldTys[i]? = some tyᵢ →
           ∃ (Hᵢ : HiTyRel T GF Eff pc) (hresᵢ : sc.env.resolve? tyᵢ = some Hᵢ) (aᵢ : Hᵢ.HiTy) (aᵢ_l1 : sc.ctx.carrier tyᵢ),
             Γ'.Binds σᵢ Hᵢ aᵢ ∧ Γ_l1' σᵢ tyᵢ = some aᵢ_l1 ∧ sc.bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ)⌝ ∗
        OwnValLoanFrac sc.env L Γ' Γ_symB S γt F
          (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
           match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) (.adt id rs ts cs trs) v_llbc := by
  have hadt_ok := hcoh_env.adt_ok id rs ts cs trs var? fieldTys H_adt hadt hres_adt γt a_adt_l1 a_adt_hi hrel_adt
  refine (OwnValLoanFrac_sym_iff sc.env L Γ Γ_symB S γt F σ (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_llbc a_adt_hi hres_adt hb).1.trans ?_
  cases var? with
  | none =>
    have hfs_sym := hcoh_env.struct_fields_eq id rs ts cs trs fieldTys hadt
    obtain ⟨tup, fs, hres_fs, b_fs, hunp, hrel_fs, hown_fs⟩ := hadt_ok
    refine (hown_fs v_llbc).trans ?_; iintro ⟨%vs, %hv_pair, Hlist⟩; rcases hv_pair with ⟨hv, hvlen⟩; subst hv
    icases insertFieldHiListSym 0 σs fieldTys fs tup b_fs vs Γ Γ_l1
      hres_fs hnodup hlen hvlen hrel_fs $$ Hlist with ⟨%Γ', %Γ_l1', %hmeta, Hfrac_list⟩
    iexists Γ', Γ_l1'; isplitr; · ipureintro; exact ⟨⟨tup, hunp, hmeta.1⟩, hmeta.2⟩
    iapply (OwnValLoanFrac_struct_iff sc.env L Γ' Γ_symB S γt F ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty) id rs ts cs trs vs hfs_sym).2
    isplitr; · { ipureintro; simp [hlen, hvlen] }; iexact Hfrac_list
  | some p =>
    rcases p with ⟨vid, disc⟩
    have hfs_sym := hcoh_env.enum_fields_eq id vid disc rs ts cs trs fieldTys hadt
    obtain ⟨tup, fs, hres_fs, b_fs, hunp, hrel_fs, hown_fs⟩ := hadt_ok
    refine (hown_fs v_llbc).trans ?_; iintro ⟨%vs, %hv_pair, Hlist⟩; rcases hv_pair with ⟨hv, hvlen⟩; subst hv
    icases insertFieldHiListSym 0 σs fieldTys fs tup b_fs vs Γ Γ_l1
      hres_fs hnodup hlen hvlen hrel_fs $$ Hlist with ⟨%Γ', %Γ_l1', %hmeta, Hfrac_list⟩
    iexists Γ', Γ_l1'; isplitr
    · ipureintro; refine ⟨⟨tup, hunp, ?_⟩, hmeta.2⟩
      rw [bindSymPairsTyped?_unpackRightProd_eq σs fieldTys tup Γ_l1 hlen]; exact hmeta.1
    iapply (OwnValLoanFrac_variant_iff sc.env L Γ' Γ_symB S γt F id vid disc ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty) rs ts cs trs vs hfs_sym).2
    isplitr; · { ipureintro; simp [hlen, hvlen] }; iexact Hfrac_list

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Phase-2 conservation of `valSymBShrFracSum` across `expandSymBBox` (supporting both `.none` and `.fields [s_in]`). -/
theorem valSymBShrFracSum_expandSymBBox_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (Γ_symB Γ_symB' : SymBValEnv) (σ σ' : SymId) (innerTy : SymTy)
    {e : SymBValEntry} {inner : SymVal} {s_in : SymBInnerSnap}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .box inner)
    (hinn : (e.inner = .none ∧ s_in = .none) ∨ e.inner = .fields [s_in])
    (hcase : (innerTy.hasBorrows = true ∧ ∃ e', Γ_symB'.get? σ' = some e' ∧ e'.valSym = inner ∧
        e'.fracMap = e.fracMap.atInner ∧ e'.inner = s_in) ∨
      (innerTy.hasBorrows = false ∧ inner.hasNoLoansOrBorrows = true ∧ s_in.shrFracSum ownsSnap L ℓ_phys = 0)) :
    valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys (.box (SymVal.mkSym σ' innerTy)) =
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.symB σ (.box innerTy)) := by
  have hsum_in : e.inner.shrFracSum ownsSnap L ℓ_phys = s_in.shrFracSum ownsSnap L ℓ_phys := by
    rcases hinn with ⟨h1, h2⟩ | h1
    · rw [h1, h2]
    · rw [h1, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only; rw [Rat.add_zero]
  rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
  rw [hget]; dsimp only; rw [he, valShrFracSum.eq_def, hsum_in]; dsimp only
  rcases hcase with ⟨ht, e', hg', hv', hf', hi'⟩ | ⟨hf, hnl, hs0⟩
  · simp only [SymVal.mkSym, ht, ↓reduceIte]; rw [valSymBShrFracSum.eq_def]; dsimp only
    rw [hg']; dsimp only; rw [hv', hf', hi']
  · simp only [SymVal.mkSym, hf, Bool.false_eq_true, ↓reduceIte]
    rw [valSymBShrFracSum.eq_def]
    rw [valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys e.fracMap.atInner inner hnl, hs0, Rat.add_zero]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symBInnerSnap_shrFracSumList_eq_zero (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) : ∀ n, SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys (List.replicate n .none) = 0
  | 0 => by rw [SymBInnerSnap.shrFracSumList.eq_def]; rfl
  | n + 1 => by
    rw [List.replicate_succ, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
    rw [SymBInnerSnap.shrFracSum_none, symBInnerSnap_shrFracSumList_eq_zero ownsSnap L ℓ_phys n, Rat.add_zero]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Phase-2 conservation of `valSymBShrFracSum` across `expandSymBTuple` / `expandSymBStruct`
    (supporting both `e.inner = .none` and `e.inner = .fields ss`). -/
theorem valSymBShrFracSum_expandSymBList_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (Γ_symB Γ_symB' : SymBValEnv) (σ : SymId) (τ_b : SymTy)
    (σs : List SymId) (tys : List SymTy) {e : SymBValEntry} {fs : List SymVal} {ss_in : List SymBInnerSnap}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .tuple fs ∨ ∃ tid vid disc, e.valSym = .variant tid vid disc fs)
    (hinn : (e.inner = .none ∧ ss_in = List.replicate tys.length .none) ∨
      (e.inner = .fields ss_in ∧ ss_in.length = tys.length))
    (hlen : σs.length = tys.length) (hflen : fs.length = tys.length)
    (hmk : ∀ i σᵢ tyᵢ fᵢ sᵢ, σs[i]? = some σᵢ → tys[i]? = some tyᵢ → fs[i]? = some fᵢ → ss_in[i]? = some sᵢ →
      (tyᵢ.hasBorrows = true → ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧ eᵢ.valSym = fᵢ ∧ eᵢ.fracMap = e.fracMap.atIdx i ∧ eᵢ.inner = sᵢ) ∧
      (tyᵢ.hasBorrows = false → fᵢ.hasNoLoansOrBorrows = true ∧ sᵢ.shrFracSum ownsSnap L ℓ_phys = 0)) :
    valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_phys ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) =
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.symB σ τ_b) := by
  have hslen : ss_in.length = tys.length := by
    rcases hinn with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp
    · exact h
  have hsum_in : e.inner.shrFracSum ownsSnap L ℓ_phys = SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss_in := by
    rcases hinn with ⟨h1, rfl⟩ | ⟨h1, _⟩
    · rw [h1, SymBInnerSnap.shrFracSum_none, symBInnerSnap_shrFracSumList_eq_zero]
    · rw [h1, SymBInnerSnap.shrFracSum.eq_def]
  have hrhs : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.symB σ τ_b) =
      valShrFracSumList ownsSnap L e.fracMap ℓ_phys 0 fs + SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss_in := by
    rw [valSymBShrFracSum.eq_def]; dsimp only; rw [hget]; dsimp only; rw [hsum_in]
    rcases he with h1 | ⟨_, _, _, h1⟩ <;> rw [h1, valShrFracSum.eq_def]
  rw [hrhs]
  suffices aux : ∀ (k : Nat) (ss : List SymId) (ts : List SymTy) (gs : List SymVal) (snaps : List SymBInnerSnap),
      ss.length = ts.length → gs.length = ts.length → snaps.length = ts.length →
      (∀ i σᵢ tyᵢ gᵢ sᵢ, ss[i]? = some σᵢ → ts[i]? = some tyᵢ → gs[i]? = some gᵢ → snaps[i]? = some sᵢ →
        (tyᵢ.hasBorrows = true → ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧ eᵢ.valSym = gᵢ ∧ eᵢ.fracMap = e.fracMap.atIdx (k + i) ∧ eᵢ.inner = sᵢ) ∧
        (tyᵢ.hasBorrows = false → gᵢ.hasNoLoansOrBorrows = true ∧ sᵢ.shrFracSum ownsSnap L ℓ_phys = 0)) →
      valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_phys ((ss.zip ts).map fun (σ', ty) => SymVal.mkSym σ' ty) =
        valShrFracSumList ownsSnap L e.fracMap ℓ_phys k gs + SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys snaps from
    aux 0 σs tys fs ss_in hlen hflen hslen (fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsn => by simpa using hmk i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsn)
  intro k ss ts gs snaps hl1 hl2 hl3 hbind
  induction ss generalizing k ts gs snaps with
  | nil =>
    cases ts <;> cases gs <;> cases snaps <;> simp at hl1 hl2 hl3 ⊢
    rw [valSymBShrFracSumList.eq_def, valShrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
    exact (Rat.add_zero 0).symm
  | cons s ss ih =>
    cases ts with | nil => simp at hl1 | cons t ts =>
    cases gs with | nil => simp at hl2 | cons g gs =>
    cases snaps with | nil => simp at hl3 | cons sn snaps =>
      simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2 hl3; simp only [List.zip_cons_cons, List.map_cons]
      rw [valSymBShrFracSumList.eq_def, valShrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      have hhd := hbind 0 s t g sn rfl rfl rfl rfl
      have hhd_eq : valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys (SymVal.mkSym s t) =
          valShrFracSum ownsSnap L (e.fracMap.atIdx k) ℓ_phys g + sn.shrFracSum ownsSnap L ℓ_phys := by
        cases ht : t.hasBorrows with
        | true =>
          obtain ⟨e₀, hg₀, hv₀, hf₀, hi₀⟩ := hhd.1 ht
          simp only [Nat.add_zero] at hf₀
          simp only [SymVal.mkSym, ht, ↓reduceIte]; rw [valSymBShrFracSum.eq_def]; dsimp only
          rw [hg₀]; dsimp only; rw [hv₀, hf₀, hi₀]
        | false =>
          obtain ⟨hnl, hs0⟩ := hhd.2 ht
          simp only [SymVal.mkSym, ht, Bool.false_eq_true, ↓reduceIte]; rw [valSymBShrFracSum.eq_def]
          rw [valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys (e.fracMap.atIdx k) g hnl, hs0, Rat.add_zero]
      have htl_eq := ih (k + 1) ts gs snaps hl1 hl2 hl3 (fun j σⱼ tyⱼ gⱼ sⱼ hs ht hg hsn => by
        have hb := hbind (j + 1) σⱼ tyⱼ gⱼ sⱼ hs ht hg hsn
        refine ⟨fun hbt => ?_, hb.2⟩; obtain ⟨eⱼ, hgⱼ, hvⱼ, hfⱼ, hiⱼ⟩ := hb.1 hbt
        exact ⟨eⱼ, hgⱼ, hvⱼ, hfⱼ.trans (congrArg (fun n => e.fracMap.atIdx n) (by omega)), hiⱼ⟩)
      rw [hhd_eq, htl_eq]; grind

end ExpandSymAndFracConservation

/-! ## Section 3: `expandProjEntriesF`, `InterpAbsShrDagEager_expandProjEntries`, `CallShrWandsBag.remapProjExpand`, & `prePack*Backs` -/

section DagPrePackAndEntries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hasBorrows_of_giveBackSlotTy?_some (r : RegionVar) :
    ∀ (τ : SymTy), (τ.giveBackSlotTy? [r]).isSome = true → τ.hasBorrows = true
  | .ref _ _ .Mut, _ => by simp [SymTy.hasBorrows]
  | .box inner, h | .pattern inner _, h | .array inner _, h | .slice inner, h => by
    simpa [SymTy.giveBackSlotTy?, SymTy.hasBorrows] using
      hasBorrows_of_giveBackSlotTy?_some r inner (by cases hc : inner.giveBackSlotTy? [r] <;> simp_all [SymTy.giveBackSlotTy?])
  | .tuple elems, h => by
    have hex : ∃ e ∈ elems, (e.giveBackSlotTy? [r]).isSome = true := by
      have hm : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := by
        intro hnil; rw [SymTy.giveBackSlotTy?, hnil] at h; cases h
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hm
      obtain ⟨⟨e, he⟩, _, hgb⟩ := List.mem_filterMap.mp ht
      exact ⟨e, he, by simp [hgb]⟩
    rcases hex with ⟨e, he, hgb⟩
    have hbt := hasBorrows_of_giveBackSlotTy?_some r e hgb
    simp only [SymTy.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨e, he, hbt⟩
  | .adt _ rs ts _ _, h => by
    simp only [SymTy.giveBackSlotTy?] at h; split at h <;> try contradiction
    rename_i hor; simp only [Bool.or_eq_true, Bool.not_eq_true'] at hor
    rcases hor with hrs | hts
    · cases rs with
      | nil => simp at hrs
      | cons _ _ => simp [SymTy.hasBorrows]
    · have hne : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := by
        intro hn; rw [hn] at hts; cases hts
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨⟨e, he⟩, _, hgb⟩ := List.mem_filterMap.mp ht
      have hbt := hasBorrows_of_giveBackSlotTy?_some r e (by simp [hgb])
      simp only [SymTy.hasBorrows, Bool.or_eq_true, List.any_eq_true, List.mem_attach]
      exact Or.inl (Or.inr ⟨⟨e, he⟩, by simp, hbt⟩)
  | .scalar _, h | .rawPtr _ _, h | .fnDef _ _, h | .fnPtr _ _, h | .typeVar _, h | .never, h
  | .traitType _ _, h | .ref _ _ .Shared, h => by simp [SymTy.giveBackSlotTy?] at h

/-- Lockstep `F_abs` entry updater matching flatMap projection expansion on `List AbsProjEntry`. -/
def expandProjEntriesF (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    List AbsProjEntry → List AbsEntryFrac → List AbsEntryFrac
  | [], _ => []
  | e :: es, f :: fs =>
    (if pred e then (rep e).map fun _ => AbsEntryFrac.none else [f]) ++ expandProjEntriesF pred rep es fs
  | _ :: _, [] => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjEntriesF_len (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es.length = fs.length →
      (es.flatMap fun e => if pred e then rep e else [e]).length = (expandProjEntriesF pred rep es fs).length
  | [], [], _ => rfl
  | e :: es, f :: fs, h => by
    simp only [List.flatMap_cons, expandProjEntriesF, List.length_append]
    have ih := expandProjEntriesF_len pred rep es fs (Nat.succ.inj h)
    cases pred e <;> simp [ih]
  | _ :: _, [], h | [], _ :: _, h => by simp at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjEntriesF_not_parked (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ f ∈ fs, f ≠ .parked) →
      ∀ f ∈ expandProjEntriesF pred rep es fs, f ≠ .parked
  | [], _, _, _, hm => by cases hm
  | _ :: _, [], _, _, hm => by cases hm
  | e :: es, f :: fs, hnp, g, hg => by
    simp only [expandProjEntriesF, List.mem_append] at hg
    rcases hg with h1 | h2
    · cases hp : pred e <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.mem_map] at h1
      · exact h1 ▸ hnp f (.head _)
      · rcases h1 with ⟨_, _, rfl⟩; intro hc; cases hc
    · exact expandProjEntriesF_not_parked pred rep es fs (fun z hz => hnp z (.tail _ hz)) g h2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem abs_find_of_mem_nodup {Ω : SymState} {A : RegionAbs}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hA : A ∈ Ω.abs) : Ω.findAbs? A.id = some A := by
  cases hf : Ω.findAbs? A.id with
  | none => exfalso; simp [SymState.findAbs?] at hf; exact absurd rfl (hf A hA)
  | some B =>
    have hB : B ∈ Ω.abs := by simp only [SymState.findAbs?] at hf; exact List.mem_of_find?_eq_some hf
    have hid : B.id = A.id := by simp only [SymState.findAbs?] at hf; exact beq_iff_eq.mp (by simpa using List.find?_some hf)
    have hsub : ∀ xs : List RegionAbs, (xs.map RegionAbs.id).Nodup → ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b := by
      intro xs; induction xs with
      | nil => intro _ a ha; cases ha
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map]; intro hn a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso; exact hn.1 ⟨b, hb', hab.symm⟩
        · exfalso; exact hn.1 ⟨a, ha', hab⟩
        · exact ih hn.2 a ha' b hb' hab
    rw [hsub Ω.abs hnd B hB A hA hid]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandCore_bigSepL_mono_mem {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  apply BigSepL.bigSepL_mono; intro _ x hx; exact h x (List.mem_of_getElem? hx)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem expandProjEntriesF_congr_rep (pred : AbsProjEntry → Bool)
    {rep₁ rep₂ : AbsProjEntry → List AbsProjEntry} (h : ∀ e, pred e = true → rep₁ e = rep₂ e) :
    ∀ es fs, expandProjEntriesF pred rep₁ es fs = expandProjEntriesF pred rep₂ es fs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | e :: es, f :: fs => by
    simp only [expandProjEntriesF]; cases hp : pred e
    · simp [expandProjEntriesF_congr_rep pred h es fs]
    · simp [h e hp, expandProjEntriesF_congr_rep pred h es fs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem expandProj_filter_isLoanShr_eq (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
      ((es.flatMap fun e => if pred e then rep e else [e]).zip (expandProjEntriesF pred rep es fs)).filter (fun p => p.1.isLoanShr) =
        (es.zip fs).filter (fun p => p.1.isLoanShr)
  | [], [], _ => rfl
  | e :: es, f :: fs, hlen => by
    have ih := expandProj_filter_isLoanShr_eq pred rep hpred hrep es fs (Nat.succ.inj hlen)
    simp only [List.flatMap_cons, expandProjEntriesF]
    cases hp : pred e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons, List.filter_cons]
      cases e.isLoanShr <;> simp [ih]
    | true =>
      obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
      have hzip : (rep (.projLoans σ τ rs)).zip ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none) =
          (rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none) := by
        induction rep (.projLoans σ τ rs) with | nil => rfl | cons x xs ihx => simp [ihx]
      have hnone : ((rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none)).filter (fun p => p.1.isLoanShr) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp_m
        rcases List.mem_map.mp hp_m with ⟨x, hx, rfl⟩
        obtain ⟨_, _, _, rfl⟩ := hrep _ hp x hx
        simp [AbsProjEntry.isLoanShr]
      simp only [↓reduceIte]
      have hzip_len : (rep (.projLoans σ τ rs)).length = ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none).length := by simp
      rw [List.zip_append hzip_len, hzip]
      change ((rep (.projLoans σ τ rs)).map (fun x => (x, AbsEntryFrac.none)) ++ _).filter (fun p => p.1.isLoanShr) = _
      rw [List.filter_append, hnone, List.nil_append, List.zip_cons_cons, List.filter_cons]
      simp only [AbsProjEntry.isLoanShr]; exact ih
  | _ :: _, [], h | [], _ :: _, h => by simp at h

/-- Phase-2 `InterpAbsShrDagEager` preservation across any `.projLoans`-only entry expansion
    (`expandSym{Box,Tuple,Struct}InEntries`). -/
theorem InterpAbsShrDagEager_expandProjEntries
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) :
    let stepE : List AbsProjEntry → List AbsProjEntry := List.flatMap fun e => if pred e then rep e else [e]
    let Ω' : SymState := { Ω with abs := Ω.abs.map fun A => { A with entries := stepE A.entries } }
    let F_abs' : AbsId → List AbsEntryFrac := fun aid =>
      match Ω.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    (Ω.abs.map RegionAbs.id).Nodup →
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs' Ω' := by
  intro stepE Ω' F_abs' hnd
  have hent_proj : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar) (f : AbsEntryFrac),
      InterpAbsEntryF env L Γ Γ_symB S γt (.projLoans σ τ rs) f ⊣⊢@{IProp GF} ⌜f = .none⌝ := fun _ _ _ _ => by
    unfold InterpAbsEntryF InterpAbsEntry; dsimp only
    isplit
    · iintro ⟨%hf, _⟩; ipureintro; exact hf
    · iintro %hf; isplitr; · { ipureintro; exact hf }; · itrivial
  have hnon_shr_list : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
      ([∗list] p ∈ (es.zip fs).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
        ([∗list] p ∈ ((stepE es).zip (expandProjEntriesF pred rep es fs)).filter (fun p => !p.1.isLoanShr),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
    intro es; induction es with
    | nil => intro fs h; cases fs with | nil => exact .rfl | cons _ _ => cases h
    | cons e es ih =>
      intro fs h; cases fs with | nil => cases h | cons f fs =>
        have h1 := ih fs (Nat.succ.inj h)
        simp only [List.zip_cons_cons, List.filter_cons, stepE, List.flatMap_cons, expandProjEntriesF]
        cases hp : pred e with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons, List.filter_cons]
          cases e.isLoanShr <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          · iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]; · iexact Hhd
            iapply h1; iexact Htl
          · exact h1
        | true =>
          simp only [↓reduceIte]; obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
          simp only [AbsProjEntry.isLoanShr, Bool.not_false, ↓reduceIte]
          have hzip : (rep (.projLoans σ τ rs)).zip ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none) =
              (rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none) := by
            induction rep (.projLoans σ τ rs) with | nil => rfl | cons x xs ihx => simp [ihx]
          have hfilt : ((rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none)).filter (fun p => !p.1.isLoanShr) =
              (rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none) := by
            rw [List.filter_eq_self]; intro p hp_m
            rcases List.mem_map.mp hp_m with ⟨x, hx, rfl⟩
            obtain ⟨_, _, _, rfl⟩ := hrep _ hp x hx
            rfl
          have hzip_len : (rep (.projLoans σ τ rs)).length = ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none).length := by simp
          have hza0 : (rep (.projLoans σ τ rs) ++ stepE es).zip
              (List.map (fun _ => AbsEntryFrac.none) (rep (.projLoans σ τ rs)) ++ expandProjEntriesF pred rep es fs) =
              (rep (.projLoans σ τ rs)).zip (List.map (fun _ => AbsEntryFrac.none) (rep (.projLoans σ τ rs))) ++
                (stepE es).zip (expandProjEntriesF pred rep es fs) := List.zip_append hzip_len
          have hza := congrArg (List.filter fun p : AbsProjEntry × AbsEntryFrac => !p.1.isLoanShr) hza0
          rw [hzip, List.filter_append, hfilt] at hza
          change ([∗list] p ∈ (AbsProjEntry.projLoans σ τ rs, f) :: List.filter (fun p => !p.fst.isLoanShr) (es.zip fs), _) ⊢
            [∗list] p ∈ List.filter (fun p => !p.fst.isLoanShr)
              ((rep (.projLoans σ τ rs) ++ stepE es).zip (List.map (fun x => AbsEntryFrac.none) (rep (.projLoans σ τ rs)) ++ expandProjEntriesF pred rep es fs)), _
          rw [hza]
          have hemp_rep : iprop(emp) ⊢@{IProp GF} ([∗list] p ∈ (rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
            rw [BigSepL.bigSepL_map]
            suffices hs : ∀ xs : List AbsProjEntry, (∀ x ∈ xs, ∃ σ τ rs, x = .projLoans σ τ rs) →
                iprop(emp) ⊢@{IProp GF} ([∗list] x ∈ xs, InterpAbsEntryF env L Γ Γ_symB S γt x AbsEntryFrac.none) from hs _ (hrep _ hp)
            intro xs hxs; induction xs with
            | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            | cons x xs ihx =>
              obtain ⟨σ', τ', rs', rfl⟩ := hxs x (.head _)
              iintro Hemp; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []
              · iapply (hent_proj σ' τ' rs' .none).2; ipureintro; rfl
              · iapply (ihx fun y hy => hxs y (.tail _ hy)); iexact Hemp
          iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨_, Htl⟩
          iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl []
          · iapply hemp_rep; itrivial
          · iapply h1; iexact Htl
  unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_req, hmem_req, hfr_req⟩, Hlist⟩; isplitr
  · ipureintro; refine ⟨by simpa [Ω', List.flatMap_map] using hnd_req, fun B hB p hp => ?_, fun aid haid => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; obtain ⟨snap, hsn⟩ := hmem_req A hA p hp
      refine ⟨snap, List.mem_flatMap.mpr ⟨.loanShr p.1 snap, hsn, ?_⟩⟩
      cases hc : pred (.loanShr p.1 snap) with
      | false => simp
      | true => obtain ⟨_, _, _, hno⟩ := hpred _ hc; cases hno
    · exact hfr_req aid fun ⟨A, hA, hid⟩ => haid ⟨{ A with entries := stepE A.entries }, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
  · dsimp only [Ω']; rw [BigSepL.bigSepL_map]; refine (BI.entails_trans ?_ .rfl); clear hnd_req hmem_req hfr_req
    refine expandCore_bigSepL_mono_mem fun A hA => ?_
    have hfA : F_abs' A.id = expandProjEntriesF pred rep A.entries (F_abs A.id) := by
      dsimp only [F_abs']; rw [abs_find_of_mem_nodup hnd hA]
    rw [hfA]; unfold OwnAbsShrEntryEager
    iintro ⟨%hlen, Hshr0, Hnl0⟩
    isplitr; · ipureintro; exact expandProjEntriesF_len pred rep A.entries (F_abs A.id) hlen
    isplitl [Hshr0]
    · rw [expandProj_filter_isLoanShr_eq pred rep hpred hrep A.entries (F_abs A.id) hlen]; iexact Hshr0
    · cases hrs : shrReqs A.id with
      | nil => iapply (hnon_shr_list A.entries (F_abs A.id) hlen); iexact Hnl0
      | cons r rs =>
        iintro Hpool Hreqs; ihave Hnl := Hnl0 $$ Hpool Hreqs; imod Hnl with ⟨Hpool', Hent⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply (hnon_shr_list A.entries (F_abs A.id) hlen); iexact Hent

/-! ### Phase-2 `CallShrWandsBag` & `fAbsFreeCoherent` Across `expandProjEntriesF` -/

/-- Exact index-remapping function tracking every `pred`-false entry through
    `es.flatMap fun e => if pred e then rep e else [e]`. -/
def expandProjMapIdx (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    List AbsProjEntry → Nat → Nat
  | [], k => k
  | _ :: _, 0 => 0
  | e :: es, k + 1 => (if pred e then (rep e).length else 1) + expandProjMapIdx pred rep es k

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjMapIdx_getElem? (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) (idx : Nat) (e : AbsProjEntry),
      es.length = fs.length → es[idx]? = some e → pred e = false →
      (es.flatMap fun x => if pred x then rep x else [x])[expandProjMapIdx pred rep es idx]? = some e ∧
      (expandProjEntriesF pred rep es fs)[expandProjMapIdx pred rep es idx]? = fs[idx]?
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | e₀ :: es, f₀ :: fs, 0, e, _, hget, hnf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    simp [expandProjMapIdx, List.flatMap_cons, expandProjEntriesF, hnf]
  | e₀ :: es, f₀ :: fs, idx + 1, e, hlen, hget, hnf => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.getElem?_cons_succ] at hget
    obtain ⟨h1, h2⟩ := expandProjMapIdx_getElem? pred rep es fs idx e hlen hget hnf
    simp only [expandProjMapIdx, List.flatMap_cons, expandProjEntriesF]
    have hl_p : (if pred e₀ then rep e₀ else [e₀]).length = if pred e₀ then (rep e₀).length else 1 := by
      cases pred e₀ <;> rfl
    have hl_f : (if pred e₀ then (rep e₀).map (fun _ => AbsEntryFrac.none) else [f₀]).length =
        if pred e₀ then (rep e₀).length else 1 := by
      cases pred e₀ <;> simp
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simpa [hl_p, hl_f] using ⟨h1, h2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjMapIdx_inj (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    ∀ (es : List AbsProjEntry) (i₁ i₂ : Nat) (e₁ e₂ : AbsProjEntry),
      es[i₁]? = some e₁ → pred e₁ = false →
      es[i₂]? = some e₂ → pred e₂ = false →
      expandProjMapIdx pred rep es i₁ = expandProjMapIdx pred rep es i₂ → i₁ = i₂
  | [], _, _, _, _, h1, _, _, _, _ => by simp at h1
  | _ :: _, 0, 0, _, _, _, _, _, _, _ => rfl
  | e₀ :: _, 0, k₂ + 1, e₁, _, h1, hp1, _, _, heq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
    simp [expandProjMapIdx, hp1] at heq; omega
  | e₀ :: _, k₁ + 1, 0, _, e₂, _, _, h2, hp2, heq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
    simp [expandProjMapIdx, hp2] at heq
  | e₀ :: es, k₁ + 1, k₂ + 1, e₁, e₂, h1, hp1, h2, hp2, heq => by
    simp only [expandProjMapIdx, Nat.add_left_cancel_iff] at heq
    exact congrArg Nat.succ (expandProjMapIdx_inj pred rep es k₁ k₂ e₁ e₂ h1 hp1 h2 hp2 heq)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjEntries_orig_of_nonPred (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) :
    ∀ (es : List AbsProjEntry) (idx' : Nat) (e' : AbsProjEntry),
      (es.flatMap fun e => if pred e then rep e else [e])[idx']? = some e' →
      (∀ σ τ rs, e' ≠ .projLoans σ τ rs) →
      ∃ idx, es[idx]? = some e' ∧ pred e' = false ∧ idx' = expandProjMapIdx pred rep es idx
  | [], idx', _, h, _ => by simp at h
  | e₀ :: es, idx', e', hget, hne => by
    simp only [List.flatMap_cons] at hget
    cases hp₀ : pred e₀ with
    | true =>
      simp only [hp₀, ↓reduceIte] at hget
      by_cases hlt : idx' < (rep e₀).length
      · rw [List.getElem?_append_left hlt] at hget
        obtain ⟨σ, τ, rs, hc⟩ := hrep e₀ hp₀ e' (List.mem_of_getElem? hget)
        exact absurd hc (hne σ τ rs)
      · have hle : (rep e₀).length ≤ idx' := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hle] at hget
        obtain ⟨k, hk, hnk, hik⟩ := expandProjEntries_orig_of_nonPred pred rep hrep es (idx' - (rep e₀).length) e' hget hne
        exact ⟨k + 1, hk, hnk, by simp [expandProjMapIdx, hp₀]; omega⟩
    | false =>
      simp only [hp₀, Bool.false_eq_true, ↓reduceIte] at hget
      cases idx' with
      | zero =>
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact ⟨0, rfl, hp₀, rfl⟩
      | succ j =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hget
        obtain ⟨k, hk, hnk, hik⟩ := expandProjEntries_orig_of_nonPred pred rep hrep es j e' hget hne
        exact ⟨k + 1, hk, hnk, by simp [expandProjMapIdx, hp₀, hik, Nat.add_comm]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjEntriesF_rep_getElem? (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) :
    ∀ (es : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac) (idx' : Nat) (σ : SymId) (τ : SymTy) (rs : List RegionVar),
      es.length = fs₁.length → es.length = fs₂.length →
      (es.flatMap fun e => if pred e then rep e else [e])[idx']? = some (AbsProjEntry.projLoans σ τ rs) →
      (∀ idx : Nat, es[idx]? = some (AbsProjEntry.projLoans σ τ rs) → pred (AbsProjEntry.projLoans σ τ rs) = false → fs₁[idx]? = fs₂[idx]?) →
      (expandProjEntriesF pred rep es fs₁)[idx']? = (expandProjEntriesF pred rep es fs₂)[idx']?
  | [], _, _, _, _, _, _, h1, _, hg, _ => by simp at hg
  | _ :: _, [], _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _, [], _, _, _, _, _, h2, _, _ => by simp at h2
  | e₀ :: es, f₁ :: fs₁, f₂ :: fs₂, idx', σ, τ, rs, hl1, hl2, hg, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
    simp only [List.flatMap_cons, expandProjEntriesF] at hg ⊢
    cases hp₀ : pred e₀ with
    | true =>
      simp only [hp₀, ↓reduceIte] at hg ⊢
      by_cases hlt : idx' < (rep e₀).length
      · have hlt1 : idx' < ((rep e₀).map fun _ => AbsEntryFrac.none).length := by simp [hlt]
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt1]
      · have hle : (rep e₀).length ≤ idx' := Nat.le_of_not_lt hlt
        have hle1 : ((rep e₀).map fun _ => AbsEntryFrac.none).length ≤ idx' := by simp [hle]
        rw [List.getElem?_append_right hle] at hg
        rw [List.getElem?_append_right hle1, List.getElem?_append_right hle1]
        simp only [List.length_map]
        exact expandProjEntriesF_rep_getElem? pred rep hpred es fs₁ fs₂ (idx' - (rep e₀).length) σ τ rs hl1 hl2 hg
          fun (idx : Nat) hidx hnf => heq (idx + 1) hidx hnf
    | false =>
      simp only [hp₀, Bool.false_eq_true, ↓reduceIte] at hg ⊢
      cases idx' with
      | zero =>
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg ⊢
        subst hg; exact Option.some.inj (heq 0 rfl hp₀)
      | succ j =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hg ⊢
        exact expandProjEntriesF_rep_getElem? pred rep hpred es fs₁ fs₂ j σ τ rs hl1 hl2 hg
          fun idx hidx hnf => heq (idx + 1) hidx hnf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandProjMapIdx_set_nonPred (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    ∀ (es : List AbsProjEntry) (idx_t : Nat) (e_new : AbsProjEntry) (idx : Nat),
      (∀ e₀, es[idx_t]? = some e₀ → pred e₀ = false) → pred e_new = false →
      expandProjMapIdx pred rep (es.set idx_t e_new) idx = expandProjMapIdx pred rep es idx
  | [], _, _, _, _, _ => by simp
  | e₀ :: es, 0, e_new, idx, h0, hnew => by
    cases idx with
    | zero => rfl
    | succ k => simp [expandProjMapIdx, List.set_cons_zero, h0 e₀ rfl, hnew]
  | e₀ :: es, idx_t + 1, e_new, idx, h0, hnew => by
    cases idx with
    | zero => rfl
    | succ k =>
      simp only [List.set_cons_succ, expandProjMapIdx]
      rw [expandProjMapIdx_set_nonPred pred rep es idx_t e_new k (fun x hx => h0 x hx) hnew]

/-- Remap active `w.parkedIn` indices across `expandProjEntriesF pred rep` on `Ω₁`. -/
def CallShrWandsBag.remapProjExpand {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) (Ω₁ : SymState) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled then
            match Ω₁.findAbs? p.aid with
            | some A => { p with idx := expandProjMapIdx pred rep A.entries p.idx }
            | none => p
          else p
        hinTokens := by
          have hm : (w.parkedIn.map fun p =>
              if !p.isCancelled then
                match Ω₁.findAbs? p.aid with
                | some A => { p with idx := expandProjMapIdx pred rep A.entries p.idx }
                | none => p
              else p).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split; · cases Ω₁.findAbs? p.aid <;> rfl
            · rfl
          rw [hm]; exact w.hinTokens } }

theorem CallShrWandsBag.remapProjExpand_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) (Ω₁ : SymState) :
    (bag.remapProjExpand pred rep Ω₁).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold CallShrWandsBag.inv CallShrWandsBag.remapProjExpand; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_ _} _ => .rfl), BigSepL.bigSepL_mono (fun {_ _} _ => .rfl)⟩

theorem CallShrWandsBag.remapProjExpand_cancelledFracSym {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) (Ω₁ : SymState)
    (ℓ_root : LLBC.Loan) :
    (bag.remapProjExpand pred rep Ω₁).cancelledFracSym ℓ_root = bag.cancelledFracSym ℓ_root := by
  unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs CallShrWandsBag.remapProjExpand
  dsimp only; congr 1
  induction bag.wands with | nil => rfl | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
    split; · cases Ω₁.findAbs? p.aid <;> rfl
    · rfl

theorem fAbsFreeCoherent_remapProjExpand {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {Ω₁ : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hnd : (Ω₁.abs.map RegionAbs.id).Nodup)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω₁ F_abs F_abs_free bag) :
    let stepE : List AbsProjEntry → List AbsProjEntry := List.flatMap fun e => if pred e then rep e else [e]
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := stepE A.entries } }
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    let F_abs_free' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs_free aid) | none => F_abs_free aid
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' (bag.remapProjExpand pred rep Ω₁) := by
  intro stepE Ω' F_abs' F_abs_free'
  rcases hf with ⟨hp_ok, ⟨hrel_nd, hrel_ok⟩, hA_ok, hwf⟩
  have hnot_pred_bs : ∀ ℓ ty, pred (.borrowShr ℓ ty) = false := fun ℓ ty => by
    cases hp : pred (.borrowShr ℓ ty) with
    | false => rfl
    | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno
  refine ⟨fun w hw p hp hnc => ?_, ⟨hrel_nd, fun r hr => ?_⟩, fun A' hA' => ?_, ?_⟩
  · dsimp only [CallShrWandsBag.remapProjExpand] at hw
    rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
    rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    by_cases hc₀ : p₀.isCancelled = true
    · simp [hc₀] at hnc
    · have hnc₀ : p₀.isCancelled = false := Bool.eq_false_iff.mpr hc₀
      obtain ⟨A₀, hA₀, hid₀, ty, hget₀⟩ := hp_ok w₀ hw₀ p₀ hp₀ hnc₀
      have hfa : Ω₁.findAbs? p₀.aid = some A₀ := hid₀ ▸ abs_find_of_mem_nodup hnd hA₀
      simp only [hnc₀, Bool.not_false, ↓reduceIte, hfa] at hnc ⊢
      have hm_get := (expandProjMapIdx_getElem? pred rep A₀.entries (F_abs A₀.id) p₀.idx (.borrowShr p₀.ℓ_in ty)
        (hA_ok A₀ hA₀).2.1.symm hget₀ (hnot_pred_bs p₀.ℓ_in ty)).1
      exact ⟨{ A₀ with entries := stepE A₀.entries }, List.mem_map.mpr ⟨A₀, hA₀, rfl⟩, hid₀, ty, hm_get⟩
  · obtain ⟨hnl, hsum⟩ := hrel_ok r hr
    refine ⟨?_, ?_⟩
    · intro hl; apply hnl
      rw [← mem_allLoans_iff_containsLoan] at hl ⊢
      simp only [SymState.allLoans, List.mem_append, List.mem_flatMap, List.mem_map, Ω'] at hl ⊢
      rcases hl with ((⟨p, hp, hpl⟩ | ⟨p, hp, hpl⟩) | ⟨p, hp, hpl⟩) | ⟨B', hB', ha⟩
      · exact Or.inl (Or.inl (Or.inl ⟨p, hp, hpl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp, hpl⟩))
      · exact Or.inl (Or.inr ⟨p, hp, hpl⟩)
      · obtain ⟨B, hB, rfl⟩ := hB'
        simp only [loansInAbs] at ha; obtain ⟨e', he', hc'⟩ := List.mem_flatMap.mp ha
        obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'
        cases hp : pred e₀ with
        | false => simp [hp] at hm; subst hm; exact Or.inr ⟨B, hB, List.mem_flatMap.mpr ⟨e', he₀, hc'⟩⟩
        | true =>
          simp [hp] at hm; obtain ⟨_, _, _, rfl⟩ := hrep e₀ hp e' hm
          cases hc'
    · rw [CallShrWandsBag.remapProjExpand_cancelledFracSym]; exact hsum
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨hnp, hl1, hl2, hidx_loop⟩ := hA_ok A hA
    have hfa : Ω₁.findAbs? A.id = some A := abs_find_of_mem_nodup hnd hA
    have hfa_f : F_abs' A.id = expandProjEntriesF pred rep A.entries (F_abs A.id) := by dsimp only [F_abs']; rw [hfa]
    have hff_f : F_abs_free' A.id = expandProjEntriesF pred rep A.entries (F_abs_free A.id) := by dsimp only [F_abs_free']; rw [hfa]
    refine ⟨hfa_f ▸ expandProjEntriesF_not_parked pred rep A.entries (F_abs A.id) hnp,
      by rw [hfa_f]; exact (expandProjEntriesF_len pred rep A.entries (F_abs A.id) hl1.symm).symm,
      by rw [hff_f]; exact (expandProjEntriesF_len pred rep A.entries (F_abs_free A.id) hl2.symm).symm, ?_⟩
    intro idx' e' he'
    by_cases hpl : ∃ σ τ rs, e' = AbsProjEntry.projLoans σ τ rs
    · obtain ⟨σ, τ, rs, rfl⟩ := hpl
      dsimp only; rw [hff_f, hfa_f]
      exact expandProjEntriesF_rep_getElem? pred rep hpred A.entries (F_abs_free A.id) (F_abs A.id) idx' σ τ rs hl2.symm hl1.symm he'
        fun idx hidx _ => (hidx_loop idx (.projLoans σ τ rs) hidx)
    · have hne : ∀ σ τ rs, e' ≠ AbsProjEntry.projLoans σ τ rs := fun σ τ rs h => hpl ⟨σ, τ, rs, h⟩
      obtain ⟨idx, hidx, hnp_e, hidx_eq⟩ := expandProjEntries_orig_of_nonPred pred rep hrep A.entries idx' e' he' hne
      subst hidx_eq
      have hg_f := (expandProjMapIdx_getElem? pred rep A.entries (F_abs A.id) idx e' hl1.symm hidx hnp_e).2
      have hg_ff := (expandProjMapIdx_getElem? pred rep A.entries (F_abs_free A.id) idx e' hl2.symm hidx hnp_e).2
      have horig := hidx_loop idx e' hidx
      cases hce : e' with
      | borrowShr ℓ_in ty =>
        subst hce; dsimp only at horig ⊢
        have hsum_eq : (bag.remapProjExpand pred rep Ω₁).parkedActiveFracAt A.id (expandProjMapIdx pred rep A.entries idx) =
            bag.parkedActiveFracAt A.id idx := by
          unfold CallShrWandsBag.parkedActiveFracAt CallShrWandsBag.remapProjExpand; dsimp only
          congr 1
          suffices hws : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt), (∀ w ∈ ws, w ∈ bag.wands) →
              (ws.map fun (w : CallShrRegionWand T GF Eff pc S L γt) => { w with
                parkedIn := w.parkedIn.map fun (p : CallParkedBorrow) =>
                  if !p.isCancelled then match Ω₁.findAbs? p.aid with | some A => { p with idx := expandProjMapIdx pred rep A.entries p.idx } | none => p else p
                hinTokens := by
                  have hm : (w.parkedIn.map fun (p : CallParkedBorrow) =>
                      if !p.isCancelled then match Ω₁.findAbs? p.aid with | some A => { p with idx := expandProjMapIdx pred rep A.entries p.idx } | none => p else p).map
                      (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
                    rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
                    split; · cases Ω₁.findAbs? p.aid <;> rfl
                    · rfl
                  rw [hm]; exact w.hinTokens }).flatMap
                (fun w => w.parkedIn.map fun p => if !p.isCancelled && p.aid == A.id && p.idx == expandProjMapIdx pred rep A.entries idx then p.q_in.val else 0) =
              ws.flatMap (fun w => w.parkedIn.map fun p => if !p.isCancelled && p.aid == A.id && p.idx == idx then p.q_in.val else 0) from
            hws bag.wands fun _ h => h
          intro ws hws_mem; induction ws with | nil => rfl | cons w ws ih =>
            simp only [List.map_cons, List.flatMap_cons, ih fun z hz => hws_mem z (.tail _ hz)]; congr 1
            rw [List.map_map]; apply List.map_congr_left; intro p hp_m
            dsimp only [Function.comp_def]
            by_cases hc : p.isCancelled = true
            · simp [hc]
            · have hnc : p.isCancelled = false := Bool.eq_false_iff.mpr hc
              obtain ⟨B, hB, hidB, tyB, hgetB⟩ := hp_ok w (hws_mem w (.head _)) p hp_m hnc
              have hfb : Ω₁.findAbs? p.aid = some B := hidB ▸ abs_find_of_mem_nodup hnd hB
              simp only [hnc, Bool.not_false, ↓reduceIte, hfb]
              by_cases haid : p.aid = A.id
              · have hBA : B = A := by rw [haid, hfa] at hfb; cases hfb; rfl
                rw [hBA] at hgetB ⊢; simp only [haid, beq_self_eq_true, Bool.true_and]
                have hbeq : (expandProjMapIdx pred rep A.entries p.idx == expandProjMapIdx pred rep A.entries idx) = (p.idx == idx) := by
                  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                  exact ⟨expandProjMapIdx_inj pred rep A.entries p.idx idx (.borrowShr p.ℓ_in tyB) (.borrowShr ℓ_in ty)
                    hgetB (hnot_pred_bs p.ℓ_in tyB) hidx hnp_e, fun h => h ▸ rfl⟩
                simp only [hbeq]
              · simp [haid]
        rw [hsum_eq]; refine ⟨fun w hw p hp hnc hpa hpi => ?_, ?_⟩
        · dsimp only [CallShrWandsBag.remapProjExpand] at hw
          rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
          rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
          by_cases hc₀ : p₀.isCancelled = true
          · simp [hc₀] at hnc
          · have hnc₀ : p₀.isCancelled = false := Bool.eq_false_iff.mpr hc₀
            obtain ⟨B, hB, hidB, tyB, hgetB⟩ := hp_ok w₀ hw₀ p₀ hp₀ hnc₀
            have hfb : Ω₁.findAbs? p₀.aid = some B := hidB ▸ abs_find_of_mem_nodup hnd hB
            simp only [hnc₀, Bool.not_false, ↓reduceIte, hfb] at hpa hpi ⊢
            have hBA : B = A := by rw [hpa, hfa] at hfb; cases hfb; rfl
            rw [hBA] at hgetB hpi
            have hpi₀ := expandProjMapIdx_inj pred rep A.entries p₀.idx idx (.borrowShr p₀.ℓ_in tyB) (.borrowShr ℓ_in ty)
              hgetB (hnot_pred_bs p₀.ℓ_in tyB) hidx hnp_e hpi
            exact horig.1 w₀ hw₀ p₀ hp₀ hnc₀ hpa hpi₀
        · rw [hff_f, hfa_f, hg_ff, hg_f]; exact horig.2
      | _ => subst hce; dsimp only at horig ⊢; rw [hff_f, hfa_f, hg_ff, hg_f]; exact horig
  · clear hA_ok hp_ok hrel_nd hrel_ok
    suffices hwf_gen : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)), CallShrWandsBag.WandListWf Ω₁ ws bag.relays →
        CallShrWandsBag.WandListWf Ω' (ws.map fun w => { w with
          parkedIn := w.parkedIn.map fun p => if !p.isCancelled then match Ω₁.findAbs? p.aid with | some A => { p with idx := expandProjMapIdx pred rep A.entries p.idx } | none => p else p
          hinTokens := by
            have hm : (w.parkedIn.map fun p => if !p.isCancelled then match Ω₁.findAbs? p.aid with | some A => { p with idx := expandProjMapIdx pred rep A.entries p.idx } | none => p else p).map
                (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
              rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split; · cases Ω₁.findAbs? p.aid <;> rfl
              · rfl
            rw [hm]; exact w.hinTokens }) bag.relays from hwf_gen bag.wands hwf
    intro ws; induction ws with | nil => intro _; trivial | cons w ws ih =>
      intro hwf_c; unfold CallShrWandsBag.WandListWf at hwf_c ⊢; rcases hwf_c with ⟨h1, h2, h3, h4, h5, h6, h7, h8, htl⟩
      refine ⟨h1, fun p hp w' hw' => by rcases List.mem_map.mp hw' with ⟨w₀, hw₀, rfl⟩; exact h2 p hp w₀ hw₀,
        fun p hp => ⟨fun q hq => by
          rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩; by_cases hc : q₀.isCancelled = true
          · simp [hc, (h3 p hp).1 q₀ hq₀]
          · simp only [hc, Bool.not_false, ↓reduceIte]; cases Ω₁.findAbs? q₀.aid <;> exact (h3 p hp).1 q₀ hq₀,
          fun w' hw' q hq => by
          rcases List.mem_map.mp hw' with ⟨w₀, hw₀, rfl⟩; rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩; by_cases hc : q₀.isCancelled = true
          · simp [hc, (h3 p hp).2 w₀ hw₀ q₀ hq₀]
          · simp only [hc, Bool.not_false, ↓reduceIte]; cases Ω₁.findAbs? q₀.aid <;> exact (h3 p hp).2 w₀ hw₀ q₀ hq₀⟩,
        fun q hq hnc => by
          rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩; by_cases hc : q₀.isCancelled = true
          · simp [hc] at hnc
          · simp only [hc, Bool.not_false, ↓reduceIte] at hnc ⊢; cases Ω₁.findAbs? q₀.aid <;> exact h4 q₀ hq₀ (Bool.eq_false_iff.mpr hc),
        fun q hq hqc => by
          rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
          have hc : q₀.isCancelled = true := by cases hcn : q₀.isCancelled; exfalso; simp [hcn] at hqc; cases hΩ : Ω₁.findAbs? q₀.aid <;> simp [hΩ, hcn] at hqc; rfl
          simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; obtain ⟨hloc, hown⟩ := h5 q₀ hq₀ hc
          refine ⟨hloc.imp (fun ⟨A, hA, hid, sn, hsn⟩ => ⟨{ A with entries := stepE A.entries }, List.mem_map.mpr ⟨A, hA, rfl⟩, hid, sn,
            List.mem_flatMap.mpr ⟨.loanShr q₀.ℓ_in sn, hsn, by cases hpr : pred (.loanShr q₀.ℓ_in sn) with | false => simp | true => obtain ⟨_, _, _, hno⟩ := hpred _ hpr; cases hno⟩⟩) id,
            fun w' hw' => by rcases List.mem_map.mp hw' with ⟨w₀, hw₀, rfl⟩; exact hown w₀ hw₀⟩,
        h6, h7, fun p hp hnc => (h8 p hp hnc).imp (fun ⟨A, hA, hid, sn, hsn⟩ => ⟨{ A with entries := stepE A.entries }, List.mem_map.mpr ⟨A, hA, rfl⟩, hid, sn,
          List.mem_flatMap.mpr ⟨.loanShr p.1 sn, hsn, by cases hpr : pred (.loanShr p.1 sn) with | false => simp | true => obtain ⟨_, _, _, hno⟩ := hpred _ hpr; cases hno⟩⟩) id,
        ih htl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_preMapBack_pres {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (backFn? : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx)) :
    ∀ (xs : List RegionAbs) (env : SymExecEnv ctx),
      let env' := xs.foldl (fun acc A => match backFn? A with | none => acc | some f => acc.preMapBack A.id f) env
      env'.vals = env.vals ∧ env'.innerOrigin = env.innerOrigin ∧ env'.usedOrigins = env.usedOrigins ∧
      (∀ aid, (∀ A ∈ xs, A.id ≠ aid) → env'.backs aid = env.backs aid)
  | [], _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | A :: xs, env => by
    have step : let e1 := match backFn? A with | none => env | some f => env.preMapBack A.id f
        e1.vals = env.vals ∧ e1.innerOrigin = env.innerOrigin ∧ e1.usedOrigins = env.usedOrigins ∧ ∀ aid, A.id ≠ aid → e1.backs aid = env.backs aid := by
      cases backFn? A with
      | none => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      | some f =>
        refine ⟨rfl, rfl, rfl, fun aid hne => ?_⟩
        simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hne.symm]
    have ih := foldl_preMapBack_pres backFn? xs (match backFn? A with | none => env | some f => env.preMapBack A.id f)
    exact ⟨ih.1.trans step.1, ih.2.1.trans step.2.1, ih.2.2.1.trans step.2.2.1,
      fun aid hne => (ih.2.2.2 aid fun B hB => hne B (.tail _ hB)).trans (step.2.2.2 aid (hne A (.head _)))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_preMapBack_backs_mem {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (backFn? : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx)) :
    ∀ (xs : List RegionAbs) (env : SymExecEnv ctx) (A : RegionAbs),
      (xs.map RegionAbs.id).Nodup → A ∈ xs →
      (xs.foldl (fun acc B => match backFn? B with | none => acc | some f => acc.preMapBack B.id f) env).backs A.id =
        match backFn? A with | none => env.backs A.id | some f => fun m => env.backs A.id (f m)
  | B :: xs, env, A, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [List.foldl_cons, (foldl_preMapBack_pres backFn? xs _).2.2.2 A.id fun C hC hEq => hnd.1 ⟨C, hC, hEq⟩]
      cases backFn? A <;> simp [SymExecEnv.preMapBack, SymExecEnv.insertBack]
    · have ih := foldl_preMapBack_backs_mem backFn? xs (match backFn? B with | none => env | some f => env.preMapBack B.id f) A hnd.2 htl
      have hne_id : A.id ≠ B.id := fun he => hnd.1 ⟨A, htl, he⟩
      rw [List.foldl_cons, ih]; cases backFn? B with
      | none => rfl
      | some f => simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hne_id]
  | [], _, _, _, hmem => by cases hmem

/-- Generic `InterpAbsDag` lifting for `abs.foldl` pre-map passes (`prePack{Box,Tuple,Adt}Backs`). -/
theorem InterpAbsDag_foldl_preMapBack {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (backFn? : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx))
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hproj_coh : ProjSlotTyCoherent { Ω with abs := Ω.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } })
    (hsr_fn : SlotResEraseCoherent ctx slotRes₁ L U (· ∈ Ω.allLoans) → SlotResEraseCoherent ctx slotRes₂ L U (· ∈ Ω.allLoans))
    (hslot_A : ∀ A ∈ Ω.abs, ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
      ∀ a : ctx.carrier p.2, (slotRes₁ p.1 p.2 a ⊢@{IProp GF} slotRes₂ p.1 p.2 a) ∧ (slotRes₂ p.1 p.2 a ⊢@{IProp GF} slotRes₁ p.1 p.2 a))
    (hpres_edge : ∀ A ∈ Ω.abs, ∀ f, backFn? A = some f → ∀ m p c i, (f m) (.edge p c i) = m (.edge p c i))
    (htrans_in : ∀ A ∈ Ω.abs, ∀ m_in : SlotValMap ctx,
      let A' := { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] }
      let f_A := (backFn? A).getD id
      InterpAbsInEntries env ctx bridge L γt slotRes₂ U m_in A'.entries -∗
      WireSlotBag env ctx bridge L γt slotRes₂ U (ectx.inWiresOf A'.id) m_in -∗
      InterpAbsInEntries env ctx bridge L γt slotRes₂ U (f_A m_in) A.entries ∗
      WireSlotBag env ctx bridge L γt slotRes₂ U (ectx.inWiresOf A.id) (f_A m_in)) :
    let stepE : List AbsProjEntry → List AbsProjEntry := List.flatMap fun e => if pred e then rep e else [e]
    let Ω' : SymState := { Ω with abs := Ω.abs.map fun A => { A with entries := stepE A.entries } }
    let F_abs' : AbsId → List AbsEntryFrac := fun aid =>
      match Ω.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    let env' := Ω.abs.foldl (fun acc A => match backFn? A with | none => acc | some f => acc.preMapBack A.id f) env_exec
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx edges F_abs' Ω' env' := by
  intro stepE Ω' F_abs' env'; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, _, hmut, hsr₁, hfr, hio, hwu, hru⟩, Hlist⟩
  have hnd := hwf_c.1; have hpres_all := foldl_preMapBack_pres backFn? Ω.abs env_exec
  have hwfc' : EdgeResCtxWF Ω' ectx :=
    ⟨by simpa [Ω', List.map_map, Function.comp_def] using hnd, hwf_c.2.1,
     fun P hP => by obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hP; exact ⟨(hwf_c.2.2.1 A hA).1, fun cid => (hwf_c.2.2.1 A hA).2 cid |>.trans
       ⟨fun ⟨C, hC, hc⟩ => ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, hc⟩, fun ⟨C, hC, hc⟩ => by obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact ⟨C₀, hC₀, hc⟩⟩⟩,
     fun P hP k hk => by
       obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hP; obtain ⟨h1, h2, h3⟩ := hwf_c.2.2.2.1 A hA k hk
       exact ⟨h1, fun B hB => by obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact h2 B₀ hB₀, fun B hB => by obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact h3 B₀ hB₀⟩,
     by simpa [Ω', List.flatMap_map] using hwf_c.2.2.2.2.1, by simpa [Ω', List.flatMap_map] using hwf_c.2.2.2.2.2.1,
     fun A hA B hB => by obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact hwf_c.2.2.2.2.2.2.1 A₀ hA₀ B₀ hB₀,
     fun aid ha => hwf_c.2.2.2.2.2.2.2 aid fun ⟨A, hA, hid⟩ => ha ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩⟩
  have hwfe' : HandoffEdgesWF Ω' edges := fun e he => by obtain ⟨h1, ⟨P, hP, hp⟩, ⟨C, hC, hc1, hc2⟩⟩ := hwf_e e he; exact ⟨h1, ⟨_, List.mem_map.mpr ⟨P, hP, rfl⟩, hp⟩, ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, hc1, hc2⟩⟩
  have hmem_back : ∀ A ∈ Ω.abs, ∀ e ∈ stepE A.entries, (e ∈ A.entries) ∨ ∃ σ τ rs, e = .projLoans σ τ rs := fun A _ e he => by
    obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he; cases hp : pred e₀ with | false => simp [hp] at hm; exact Or.inl (hm ▸ he₀) | true => simp [hp] at hm; exact Or.inr (hrep e₀ hp e hm)
  have hloans' : ∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢; rcases hℓ with h1 | h2 | h3 | ⟨B, hB, hm⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; obtain ⟨e, he, hcl⟩ := List.any_eq_true.mp hm
      rcases hmem_back A hA e he with ho | ⟨_, _, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, ho, hcl⟩⟩))
      · simp [AbsProjEntry.containsLoan] at hcl
  have hmut' : MutLoanSlotTyCoherent env L U Ω' := fun A₁ hA₁ e₁ he₁ ℓ v he hv => by
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA₁
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₀ hA₀ e₁ ((hmem_back A₀ hA₀ e₁ he₁).elim id (fun ⟨_, _, _, h⟩ => by subst he; cases h)) ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ?_⟩
    · unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨hcomp.1, fun B hB e he' => ?_⟩; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      rcases hmem_back B₀ hB₀ e he' with ho | ⟨_, _, _, rfl⟩
      · exact hcomp.2 B₀ hB₀ e ho
      · rfl
    · rcases hty with h1 | h2 | ⟨B, hB, e, he_b, hsub⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact Or.inr (Or.inr ⟨B₀, hB₀, e, (hmem_back B₀ hB₀ e he_b).elim id (fun ⟨_, _, _, hn⟩ => by subst hn; rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h), hsub⟩)
  isplitr
  · ipureintro; refine ⟨hwfc', hwfe', hEnv, hproj_coh, hmut', (hsr_fn hsr₁).mono_active hloans', fun aid haid => ?_,
      fun ℓ hℓ => by rw [hpres_all.2.1, hpres_all.2.2.1]; exact hio ℓ (hloans' ℓ hℓ),
      fun A hA o r τ ho => by obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA; rw [hpres_all.2.2.1]; exact hwu A₀ hA₀ o r τ ho,
      fun A hA k hk o r ho => by obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA; rw [hpres_all.2.2.1]; exact hru A₀ hA₀ k hk o r ho⟩
    have hf : Ω.AbsIdFresh aid := fun ⟨A, hA, hid⟩ => haid ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
    rw [hpres_all.2.2.2 aid fun A hA hid => hf ⟨A, hA, hid⟩]; exact hfr aid hf
  · dsimp only [Ω']; rw [BigSepL.bigSepL_map]; refine (BI.entails_trans ?_ .rfl); clear hwfc' hwfe' hmut' hloans'
    refine expandCore_bigSepL_mono_mem fun A hA => ?_
    have hfA : F_abs' A.id = expandProjEntriesF pred rep A.entries (F_abs A.id) := by dsimp only [F_abs']; rw [abs_find_of_mem_nodup hnd hA]
    have hlen_get : OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
        ⌜A.entries.length = (F_abs A.id).length⌝ ∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx env_exec edges A (F_abs A.id) := by
      unfold OwnAbsDagEntry InterpAbsDagWand; iintro ⟨%held, Hheld, %hl, Hw⟩; isplitr; · { ipureintro; exact hl }
      iexists held; isplitl [Hheld]; · iexact Hheld
      isplitr; · { ipureintro; exact hl }
      iexact Hw
    rw [hfA]; iintro HA; ihave HA_sr0 := (OwnAbsDagEntry_congr_slotRes (fun p hp a => by refine ⟨(hslot_A A hA p hp a).1, (hslot_A A hA p hp a).2⟩)).1 $$ HA
    ihave ⟨%hlen_A, HA_sr⟩ := hlen_get $$ HA_sr0
    have hpe : ∀ m_in p c i, ((backFn? A).getD id m_in) (.edge p c i) = m_in (.edge p c i) := by cases hb : backFn? A with | none => intros; rfl | some f => exact hpres_edge A hA f hb
    have hback_eq : (env_exec.preMapBack A.id ((backFn? A).getD id)).backs A.id = env'.backs A.id := by
      rw [foldl_preMapBack_backs_mem backFn? Ω.abs env_exec A hnd hA]; cases hb : backFn? A <;> simp [SymExecEnv.preMapBack, SymExecEnv.insertBack]
    have hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out → OutputKeyDom { A with entries := stepE A.entries } (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out := fun m_out hdom => by
      refine OutputKeyDom_mono (ctx := ctx) (A := A) (A' := { A with entries := stepE A.entries }) rfl (fun k hk => ?_) hdom
      rcases List.mem_append.mp hk with hk1 | hk2
      · obtain ⟨⟨k₀, τ₀⟩, hm₀, rfl⟩ := List.mem_map.mp hk1; refine List.mem_append_left _ (List.mem_map.mpr ⟨(k₀, τ₀), ?_, rfl⟩)
        rcases List.mem_append.mp hm₀ with ha1 | hw1
        · exact List.mem_append_left _ (by
            obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp ha1; refine List.mem_flatMap.mpr ⟨e, List.mem_flatMap.mpr ⟨e, he, ?_⟩, hke⟩
            cases hp : pred e <;> simp; obtain ⟨_, _, _, rfl⟩ := hpred e hp; simp [absOutKeysOfEntry] at hke)
        · exact List.mem_append_right _ hw1
      · exact List.mem_append_right _ hk2
    have htrans_out : ∀ m_out, InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes₂ U m_out A.entries (F_abs A.id) ⊢@{IProp GF}
          InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes₂ U m_out (stepE A.entries) (expandProjEntriesF pred rep A.entries (F_abs A.id)) := fun m_out => by
      unfold InterpAbsOutEntries; iintro ⟨%hlen, Hlist⟩; isplitr; · { ipureintro; exact expandProjEntriesF_len pred rep A.entries (F_abs A.id) hlen }
      suffices hs : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
          ([∗list] p ∈ es.zip fs, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes₂ U m_out p.1 p.2) ⊢@{IProp GF}
            ([∗list] p ∈ (stepE es).zip (expandProjEntriesF pred rep es fs), InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes₂ U m_out p.1 p.2) by
        iapply (hs A.entries (F_abs A.id) hlen); iexact Hlist
      intro es; induction es with
      | nil => intro fs h; cases fs with | nil => exact .rfl | cons _ _ => cases h
      | cons e es ih =>
        intro fs h; cases fs with | nil => cases h | cons f fs =>
          simp only [List.zip_cons_cons, stepE, List.flatMap_cons, expandProjEntriesF]; have h1 := ih fs (Nat.succ.inj h); cases hp : pred e with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons]
            iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]; · iexact Hhd
            iapply h1; iexact Htl
          | true =>
            simp only [↓reduceIte]; obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
            have hzip : (rep (.projLoans σ τ rs)).zip ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none) = (rep (.projLoans σ τ rs)).map fun x => (x, AbsEntryFrac.none) := by
              induction rep (.projLoans σ τ rs) with | nil => rfl | cons x xs ihx => simp [ihx]
            rw [List.zip_append (by simp), hzip]
            iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨_, Htl⟩
            iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl []
            · rw [BigSepL.bigSepL_map]
              suffices hs2 : ∀ l : List AbsProjEntry, (∀ x ∈ l, ∃ σ' τ' rs', x = .projLoans σ' τ' rs') →
                  iprop(emp) ⊢@{IProp GF} ([∗list] x ∈ l, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes₂ U m_out x AbsEntryFrac.none) by
                iapply (hs2 _ (hrep _ hp)); itrivial
              intro l hl; induction l with
              | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
              | cons x xs ihx =>
                obtain ⟨σ', τ', rs', rfl⟩ := hl x (.head _)
                iintro Hemp; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []
                · unfold InterpAbsOutEntry; itrivial
                · iapply (ihx fun y hy => hl y (.tail _ hy)); iexact Hemp
            · iapply h1; iexact Htl
    iapply (OwnAbsDagEntry_congr_back (ectx := ectx) (A := { A with entries := stepE A.entries }) hback_eq)
    iapply (OwnAbsDagEntry_preMap (A := A) (A' := { A with entries := stepE A.entries }) (fs := F_abs A.id) (fs' := expandProjEntriesF pred rep A.entries (F_abs A.id))
      ((backFn? A).getD id) rfl rfl (by dsimp only [stepE]; exact expandProjEntriesF_len pred rep A.entries (F_abs A.id) hlen_A)
      hwf_c.2.1 (Or.inr fun e he _ => (hwf_e e he).1) hpe (htrans_in A hA) hout_dom htrans_out)
    iexact HA_sr

/-- Key remap for `InterpAbsDag_prePackBoxBacks`: routes `.proj σ' r ↦ .proj σ r`. -/
def boxSlotResKey (σ σ' : SymId) : BackSlotKey → BackSlotKey
  | .proj s r => if s == σ' then .proj σ r else .proj s r
  | k => k

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_comm_list {α β : Type} :
    ∀ (xs : List α) (ys : List β) (Φ : α → β → IProp GF),
      ([∗list] x ∈ xs, [∗list] y ∈ ys, Φ x y) ⊢@{IProp GF} ([∗list] y ∈ ys, [∗list] x ∈ xs, Φ x y)
  | [], ys, _ => by
    induction ys with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons y ys ih =>
      iintro _; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iapply ih; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs, ys, Φ => by
    suffices h : ∀ (zs : List β),
        ([∗list] y ∈ zs, Φ x y) ∗ ([∗list] y ∈ zs, [∗list] x ∈ xs, Φ x y) ⊢@{IProp GF} ([∗list] y ∈ zs, [∗list] x ∈ x :: xs, Φ x y) by
      exact (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl (bigSepL_comm_list xs ys Φ)) (h ys))
    intro zs; induction zs with
    | nil => iintro ⟨_, _⟩; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons y zs ih =>
      iintro ⟨Hx, Hys⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hx with ⟨Hxy, Hx_tl⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hys with ⟨Hy_xs, Hys_tl⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hxy Hy_xs]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hxy Hy_xs
      · iapply ih; isplitl [Hx_tl]; { iexact Hx_tl }; iexact Hys_tl

private theorem interpAbsIn_projExpandList_transpose {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (m : SlotValMap ctx) (R : List RegionVar) (fields : List (SymId × SymTy)) :
    ([∗list] e' ∈ fields.filterMap (fun (σᵢ, tᵢ) =>
        let Rᵢ := R.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none),
      InterpAbsInEntry env ctx bridge L γt slotRes U m e') ⊢@{IProp GF}
    ([∗list] r ∈ R, [∗list] p ∈ fields,
      match p.2.giveBackSlotTy? [r] with | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj p.1 r) τ_s m | none => iprop(emp)) := by
  refine BI.entails_trans ?_ (bigSepL_comm_list fields R _); induction fields with
  | nil => exact .rfl
  | cons p ps ih =>
    rcases p with ⟨σᵢ, tᵢ⟩
    have hflt_sub : ∀ xs : List RegionVar, ([∗list] r ∈ xs.filter (tᵢ.containsRegion ·),
          match tᵢ.giveBackSlotTy? [r] with | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σᵢ r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
        ([∗list] r ∈ xs, match tᵢ.giveBackSlotTy? [r] with | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σᵢ r) τ_s m | none => iprop(emp)) := by
      intro xs; induction xs with
      | nil => exact .rfl
      | cons r xs ihx =>
        simp only [List.filter_cons]; cases hcr : tᵢ.containsRegion r with
        | true =>
          simp only [↓reduceIte]; iintro H
          icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hr, Hxs⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]
          · iexact Hr
          · iapply ihx; iexact Hxs
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; iintro H
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []
          · cases hgb : tᵢ.giveBackSlotTy? [r] with
            | none => itrivial
            | some _ => exfalso; have hc := os_containsRegion_of_giveBackSlotTy?_some r hgb; rw [hc] at hcr; cases hcr
          · iapply ihx; iexact H
    simp only [List.filterMap_cons]; cases hc : (tᵢ.hasBorrows && !(R.filter (tᵢ.containsRegion ·)).isEmpty) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; iintro H
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []
      · have hsub_R : ∀ xs : List RegionVar, (∀ r ∈ xs, r ∈ R) →
            iprop(emp) ⊢@{IProp GF} ([∗list] r ∈ xs, match tᵢ.giveBackSlotTy? [r] with
              | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σᵢ r) τ_s m | none => iprop(emp)) := by
          intro xs hxs; induction xs with
          | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          | cons r rs ihr =>
            iintro Hemp; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []
            · cases hgb : tᵢ.giveBackSlotTy? [r] with
              | none => itrivial
              | some _ =>
                exfalso; have h1 := hasBorrows_of_giveBackSlotTy?_some r tᵢ (by simp [hgb])
                have hm : r ∈ R.filter (tᵢ.containsRegion ·) := List.mem_filter.mpr ⟨hxs r (.head _), os_containsRegion_of_giveBackSlotTy?_some r hgb⟩
                rw [h1] at hc
                cases hf : R.filter (tᵢ.containsRegion ·) with
                | nil => rw [hf] at hm; cases hm
                | cons _ _ => simp [hf] at hc
            · iapply ihr (fun r' hr' => hxs r' (.tail _ hr')); iexact Hemp
        iapply hsub_R R (fun _ h => h); itrivial
      · iapply ih; iexact H
    | true =>
      simp only [↓reduceIte]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
      · irevert Hhd; dsimp only [InterpAbsInEntry]; exact BI.entails_wand (hflt_sub R)
      · iapply ih; iexact Htl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_prePackProjList_lookup {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (σ : SymId) (σs : List SymId) (hnotin : σ ∉ σs) (stepR : RegionVar → SlotValMap ctx → SlotValMap ctx)
    (honly : ∀ r acc k, k ≠ .proj σ r → stepR r acc k = acc k)
    (hcongr : ∀ r m₁ m₂, (∀ s ∈ σs, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) → m₁ (.proj σ r) = m₂ (.proj σ r) → stepR r m₁ (.proj σ r) = stepR r m₂ (.proj σ r))
    (hidem : ∀ r m, stepR r (stepR r m) (.proj σ r) = stepR r m (.proj σ r)) :
    ∀ (rs : List RegionVar) (acc : SlotValMap ctx),
      (∀ k, (∀ r ∈ rs, k ≠ .proj σ r) → (rs.foldl (fun a r => stepR r a) acc) k = acc k) ∧
      (∀ r ∈ rs, (rs.foldl (fun a r => stepR r a) acc) (.proj σ r) = (stepR r acc) (.proj σ r))
  | [], acc => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | r₀ :: rs, acc => by
    have ih := foldl_prePackProjList_lookup σ σs hnotin stepR honly hcongr hidem rs (stepR r₀ acc)
    have heq_f : ∀ s ∈ σs, ∀ r', (stepR r₀ acc) (.proj s r') = acc (.proj s r') := fun s hs r' =>
      honly r₀ acc (.proj s r') fun he => hnotin (by cases he; exact hs)
    refine ⟨fun k hk => (ih.1 k fun r hr => hk r (.tail _ hr)).trans (honly r₀ acc k (hk r₀ (.head _))), fun r hr => ?_⟩
    rw [List.foldl_cons]
    by_cases heq_r : r = r₀
    · subst heq_r
      by_cases hmem : r ∈ rs
      · exact (ih.2 r hmem).trans (hidem r acc)
      · exact ih.1 (.proj σ r) fun r' hr' he => hmem (by cases he; exact hr')
    · rcases List.mem_cons.mp hr with rfl | htl
      · exact absurd rfl heq_r
      · exact (ih.2 r htl).trans (hcongr r (stepR r₀ acc) acc heq_f (honly r₀ acc (.proj σ r) fun he => heq_r (by cases he; rfl)))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem wire_ne_proj {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {ectx : EdgeResCtx ctx GF} {aid : AbsId} {s : SymId} {r : RegionVar} {p : BackSlotKey × SymTy}
    (hp : p ∈ ectx.inWiresOf aid ∨ p ∈ ectx.outWiresOf aid) : p.1 ≠ .proj s r := fun he => by
  rcases hp with h | h
  · rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨⟨_, _, _⟩, _, hm⟩ := List.mem_map.mp h1; rw [← hm] at he; cases he
    · obtain ⟨⟨_, _, _⟩, _, hm⟩ := List.mem_map.mp h2; rw [← hm] at he; cases he
  · rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨⟨_, _, _⟩, _, hm⟩ := List.mem_map.mp h1; rw [← hm] at he; cases he
    · obtain ⟨⟨_, _, _⟩, _, hm⟩ := List.mem_map.mp h2; rw [← hm] at he; cases he

private theorem InterpAbsDag_prePackProjList {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ : SymId) (σs : List SymId) (tys : List SymTy) (targetTy : SymTy)
    (pred : AbsProjEntry → Bool) (stepR : RegionVar → SlotValMap ctx → SlotValMap ctx)
    (hpred : ∀ e, pred e = true → ∃ pat R, e = .projLoans σ pat R)
    (hnotin : σ ∉ σs)
    (hsr_fn : SlotResEraseCoherent ctx slotRes₁ L U (· ∈ Ω₁.allLoans) → SlotResEraseCoherent ctx slotRes₂ L U (· ∈ Ω₁.allLoans))
    (hslot_A : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
      ∀ a : ctx.carrier p.2, (slotRes₁ p.1 p.2 a ⊢@{IProp GF} slotRes₂ p.1 p.2 a) ∧ (slotRes₂ p.1 p.2 a ⊢@{IProp GF} slotRes₁ p.1 p.2 a))
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → pred e = true)
    (honly : ∀ r acc k, k ≠ .proj σ r → stepR r acc k = acc k)
    (hcongr : ∀ r m₁ m₂, (∀ s ∈ σs, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) → m₁ (.proj σ r) = m₂ (.proj σ r) → stepR r m₁ (.proj σ r) = stepR r m₂ (.proj σ r))
    (hidem : ∀ r m, stepR r (stepR r m) (.proj σ r) = stepR r m (.proj σ r))
    (hproj_coh : ∀ A ∈ Ω₁.abs, ∀ pat R r, .projLoans σ pat R ∈ A.entries → pred (.projLoans σ pat R) = true → r ∈ R →
      pat.giveBackSlotTy? [r] = targetTy.giveBackSlotTy? [r])
    (hpack_res : ∀ A ∈ Ω₁.abs, ∀ pat R, .projLoans σ pat R ∈ A.entries → pred (.projLoans σ pat R) = true →
      ∀ r ∈ R, ∀ slotTy, targetTy.giveBackSlotTy? [r] = some slotTy → ∀ m : SlotValMap ctx,
        ([∗list] p ∈ σs.zip tys, match p.2.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes₂ U (.proj p.1 r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes₂ U (.proj σ r) slotTy (stepR r m))
    (hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := A.entries.flatMap fun e => if pred e then (σs.zip tys).filterMap (fun (σᵢ, tᵢ) =>
          let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none) else [e] } }) :
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip tys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    let stepE := List.flatMap fun e => if pred e then rep e else [e]
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := stepE A.entries } }
    let F_abs' : AbsId → List AbsEntryFrac := fun aid =>
      match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    let env' := Ω₁.abs.foldl (fun acc A =>
      let regs := A.entries.flatMap fun e => if pred e then e.regions else []
      if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env_exec
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx edges F_abs' Ω' env' := by
  intro rep stepE Ω' F_abs' env'
  let backFn? : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx) := fun A =>
    let regs := A.entries.flatMap fun e => if pred e then e.regions else []; if regs.isEmpty then none else some fun m => regs.foldl (fun a r => stepR r a) m
  have henv_eq : env' = Ω₁.abs.foldl (fun acc A => match backFn? A with | none => acc | some f => acc.preMapBack A.id f) env_exec := by
    dsimp only [env']; congr 1; funext acc A; dsimp only [backFn?]; split <;> rfl
  rw [henv_eq]
  exact InterpAbsDag_foldl_preMapBack (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs) (L := L)
    (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes₁ := slotRes₁) (slotRes₂ := slotRes₂)
    (U := U) (ectx := ectx) (edges := edges) (F_abs := F_abs) (Ω := Ω₁) (env_exec := env_exec)
    pred rep backFn?
    (fun e h => let ⟨pat, R, h1⟩ := hpred e h; ⟨σ, pat, R, h1⟩)
    (fun e _ e' he' => by
      obtain ⟨⟨σᵢ, tᵢ⟩, _, hsp⟩ := List.mem_filterMap.mp he'
      by_cases hc : tᵢ.hasBorrows && !(e.regions.filter (tᵢ.containsRegion ·)).isEmpty
      · simp [hc] at hsp; subst hsp; exact ⟨σᵢ, tᵢ, _, rfl⟩
      · simp [hc] at hsp)
    hproj_after hsr_fn hslot_A
    (fun A _ f hf m p c i => by
      dsimp only [backFn?] at hf; split at hf <;> cases hf
      exact (foldl_prePackProjList_lookup σ σs hnotin stepR honly hcongr hidem _ m).1 (.edge p c i) fun _ _ he => by cases he)
    (fun A hA m_in => by
      let regs := A.entries.flatMap fun e => if pred e then e.regions else []; let f_A := (backFn? A).getD id
      have hf_wire : ∀ p ∈ ectx.inWiresOf A.id, (f_A m_in) p.1 = m_in p.1 := fun p hp => by
        dsimp only [f_A, backFn?]; split
        · rfl
        · exact (foldl_prePackProjList_lookup σ σs hnotin stepR honly hcongr hidem _ m_in).1 p.1 fun r _ he => wire_ne_proj (Or.inl hp) he
      iintro Hin Hwin; isplitl [Hin]
      · suffices hs : ∀ es : List AbsProjEntry, (∀ e ∈ es, e ∈ A.entries) →
            InterpAbsInEntries env ctx bridge L γt slotRes₂ U m_in (es.flatMap fun e => if pred e then rep e else [e]) ⊢@{IProp GF}
              InterpAbsInEntries env ctx bridge L γt slotRes₂ U (f_A m_in) es by
          iapply (hs A.entries (fun _ h => h)); iexact Hin
        intro es; induction es with
        | nil => intro _; unfold InterpAbsInEntries; simp only [List.flatMap_nil]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).1.trans (BigSepL.bigSepL_nil (PROP := IProp GF)).2
        | cons e es ih =>
          intro hsub; simp only [List.flatMap_cons]; unfold InterpAbsInEntries at *
          have hih := ih fun e' he' => hsub e' (.tail _ he')
          cases hp : pred e with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
            iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
            · have hkey_ne : ∀ p ∈ absInKeysOfEntry e, (f_A m_in) p.1 = m_in p.1 := fun p hp' => by
                dsimp only [f_A, backFn?]; split; · rfl
                exact (foldl_prePackProjList_lookup σ σs hnotin stepR honly hcongr hidem _ m_in).1 p.1 fun r _ he => by
                  cases e with
                  | projLoans σ₀ _ _ =>
                    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp'
                    rcases hp' with ⟨_, _, _, _, he2⟩
                    have h1 := (congrArg Prod.fst he2).trans he
                    injection h1 with hσ; subst hσ; rw [halign A hA _ (hsub _ (.head _)) rfl rfl] at hp; cases hp
                  | symProj σ₀ _ _ isL =>
                    cases isL <;> simp [absInKeysOfEntry] at hp'; rcases hp' with ⟨_, _, _, _, he2⟩
                    have h1 := (congrArg Prod.fst he2).trans he
                    injection h1 with hσ; subst hσ
                    exact absurd (halign A hA _ (hsub _ (.head _)) rfl rfl) (by simp [hp])
                  | loanMut _ _ => simp [absInKeysOfEntry] at hp'; rw [hp'] at he; cases he
                  | _ => simp [absInKeysOfEntry] at hp'
              have hcongr_w : WireSlotBag env ctx bridge L γt slotRes₂ U ([e].flatMap absInKeysOfEntry) m_in ⊢@{IProp GF}
                  WireSlotBag env ctx bridge L γt slotRes₂ U ([e].flatMap absInKeysOfEntry) (f_A m_in) := by
                rw [List.flatMap_singleton]; exact (WireSlotBag_congr_map hkey_ne).2
              have hbag := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt (U := U) slotRes₂ m_in [e]).1.trans
                (hcongr_w.trans (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt (U := U) slotRes₂ (f_A m_in) [e]).2)
              unfold InterpAbsInEntries at hbag
              have hnil_r : InterpAbsInEntry env ctx bridge L γt slotRes₂ U m_in e ⊢@{IProp GF}
                  [∗list] x ∈ [e], InterpAbsInEntry env ctx bridge L γt slotRes₂ U m_in x := by
                iintro Hx; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hx]; · iexact Hx
                iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
              have hnil_l : ([∗list] x ∈ [e], InterpAbsInEntry env ctx bridge L γt slotRes₂ U (f_A m_in) x) ⊢@{IProp GF}
                  InterpAbsInEntry env ctx bridge L γt slotRes₂ U (f_A m_in) e := by
                iintro Hx; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hx with ⟨Hx', _⟩; iexact Hx'
              iapply hnil_l; iapply hbag; iapply hnil_r; iexact Hhd
            · iapply hih; iexact Htl
          | true =>
            simp only [↓reduceIte]; obtain ⟨pat, R, rfl⟩ := hpred e hp
            iintro H; icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H with ⟨Hpre, Htl⟩
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hpre]
            · irevert Hpre; dsimp only [rep, AbsProjEntry.regions]; iintro Hpre
              ihave Htr := (interpAbsIn_projExpandList_transpose env ctx bridge L γt slotRes₂ U m_in R (σs.zip tys)) $$ Hpre
              dsimp only [InterpAbsInEntry]
              have hmono : ([∗list] r ∈ R, [∗list] p ∈ σs.zip tys,
                    match p.2.giveBackSlotTy? [r] with
                    | some τ_s => SlotResEntry env ctx bridge L γt slotRes₂ U (.proj p.1 r) τ_s m_in | none => iprop(emp)) ⊢@{IProp GF}
                  ([∗list] r ∈ R, match pat.giveBackSlotTy? [r] with
                    | some τ_s => SlotResEntry env ctx bridge L γt slotRes₂ U (.proj σ r) τ_s (f_A m_in) | none => iprop(emp)) := by
                refine expandCore_bigSepL_mono_mem fun r hr => ?_
                rw [hproj_coh A hA pat R r (hsub _ (.head _)) hp hr]
                cases hgb : targetTy.giveBackSlotTy? [r] with
                | none => iintro _; itrivial
                | some slotTy =>
                  have hr_regs : r ∈ regs := List.mem_flatMap.mpr ⟨.projLoans σ pat R, hsub _ (.head _), by simp [hp, AbsProjEntry.regions, hr]⟩
                  have hne_regs : regs.isEmpty = false := by cases hrg : regs with | nil => rw [hrg] at hr_regs; cases hr_regs | cons _ _ => rfl
                  refine (hpack_res A hA pat R (hsub _ (.head _)) hp r hr slotTy hgb m_in).trans ?_
                  rw [SlotResEntry_congr_map (show (stepR r m_in) (.proj σ r) = (f_A m_in) (.proj σ r) by
                    dsimp only [f_A, backFn?]; rw [hne_regs]; exact ((foldl_prePackProjList_lookup σ σs hnotin stepR honly hcongr hidem regs m_in).2 r hr_regs).symm)]
              irevert Htr; exact BI.entails_wand hmono
            · iapply hih; iexact Htl
      · irevert Hwin; dsimp only; iintro Hwin; iapply (WireSlotBag_congr_map hf_wire).2; iexact Hwin)

/-- `InterpAbsDag` lifting for `prePackBoxBacks` (`expandSymBBox`). -/
theorem expandAdt_prePackBoxBacks {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ σ' : SymId) (innerTy : SymTy) (hne : σ' ≠ σ)
    (hfresh_abs : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ absOutKeys A, ∀ r, p.1 ≠ .proj σ' r)
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧ (∀ r ∈ e.regions, innerTy.containsRegion r = true))
    (hproj_coh : ∀ A ∈ Ω₁.abs, ∀ bt R r, .projLoans σ (.box bt) R ∈ A.entries → r ∈ R → (SymTy.box bt).giveBackSlotTy? [r] = innerTy.giveBackSlotTy? [r])
    (hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun
      | .projLoans _ _ R =>
        let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else []
      | _ => []
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt (slotRes.precomp (boxSlotResKey σ σ')) U ectx edges F_abs' Ω'
        (prePackBoxBacks ctx Ω₁.abs σ σ' innerTy env_exec) := by
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
  let stepR := fun (r : RegionVar) (acc : SlotValMap ctx) =>
    match innerTy.giveBackSlotTy? [r] with
    | some ty_r => match acc.getTyped? (.proj σ' r) ty_r with | some a => acc.insert (.proj σ r) ty_r a | none => acc
    | none => acc
  have heq_step : expandSymBoxInEntries σ σ' innerTy = List.flatMap (fun e => if pred e then ([σ'].zip [innerTy]).filterMap (fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none) else [e]) := by
    funext es; unfold expandSymBoxInEntries; congr 1; funext e; cases e with
    | projLoans σ₀ bt R =>
      cases bt with
      | box _ =>
        by_cases h1 : σ₀ = σ
        · subst h1; simp only [pred, AbsProjEntry.regions]
          by_cases hb : innerTy.hasBorrows <;> by_cases hr : (∃ x ∈ R, innerTy.containsRegion x = true) <;>
            simp [hb, hr, List.filter_eq_nil_iff]
        · simp [pred, h1]
      | _ => simp [pred]
    | _ => rfl
  have hregs_eq : ∀ A : RegionAbs,
      (A.entries.flatMap fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []) =
      (A.entries.flatMap fun e => if pred e then e.regions else []) := fun A => by
    congr 1; funext e; cases e with | projLoans σ₀ bt R => cases bt <;> simp [pred, AbsProjEntry.regions] | _ => rfl
  have heq_env : prePackBoxBacks ctx Ω₁.abs σ σ' innerTy env_exec = Ω₁.abs.foldl (fun acc A =>
      let regs := A.entries.flatMap fun e => if pred e then e.regions else []
      if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env_exec := by
    unfold prePackBoxBacks
    suffices hgen : ∀ (xs : List RegionAbs) (env₀ : SymExecEnv ctx),
        xs.foldl (fun envAcc A =>
          let regs := A.entries.flatMap fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []
          if regs.isEmpty then envAcc else envAcc.preMapBack A.id fun m =>
            regs.foldl (fun acc r => match innerTy.giveBackSlotTy? [r] with
              | some ty_r => match acc.getTyped? (.proj σ' r) ty_r with
                | some a => acc.insert (.proj σ r) ty_r a | none => acc
              | none => acc) m) env₀ =
        xs.foldl (fun acc A =>
          let regs := A.entries.flatMap fun e => if pred e then e.regions else []
          if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env₀ from
      hgen Ω₁.abs env_exec
    intro xs env₀; induction xs generalizing env₀ with | nil => rfl | cons A xs ih =>
      simp only [List.foldl_cons, stepR, hregs_eq A]
      exact ih _
  have hslot_A : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
      ∀ a : ctx.carrier p.2, (slotRes p.1 p.2 a ⊢@{IProp GF} (slotRes.precomp (boxSlotResKey σ σ')) p.1 p.2 a) ∧
        ((slotRes.precomp (boxSlotResKey σ σ')) p.1 p.2 a ⊢@{IProp GF} slotRes p.1 p.2 a) := fun A hA p hp a => by
    have hneq : ∀ r, p.1 ≠ .proj σ' r := fun r he => by
      rcases List.mem_append.mp hp with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · rcases List.mem_append.mp h11 with h111 | h112
          · exact hfresh_abs A hA p (List.mem_append_left _ h111) r he
          · exact wire_ne_proj (Or.inl h112) he
        · exact hfresh_abs A hA p (List.mem_append_right _ h12) r he
      · exact wire_ne_proj (Or.inr h2) he
    have hsre : (slotRes.precomp (boxSlotResKey σ σ')) p.1 p.2 a = slotRes p.1 p.2 a := by
      unfold SlotResMap.precomp; cases hk : p.1 with
      | proj s r => have hne_s : s ≠ σ' := fun hs => hneq r (by rw [← hs, hk]); simp [boxSlotResKey, beq_false_of_ne hne_s]
      | _ => simp [boxSlotResKey]
    rw [hsre]; exact ⟨.rfl, .rfl⟩
  have honly : ∀ r acc k, k ≠ .proj σ r → stepR r acc k = acc k := fun r acc k hnk => by
    dsimp only [stepR]
    cases hgb : innerTy.giveBackSlotTy? [r] with
    | none => rfl
    | some ty_r => dsimp only; cases acc.getTyped? (.proj σ' r) ty_r with | none => rfl | some _ => simp [SlotValMap.insert, beq_false_of_ne hnk]
  have hcongr : ∀ r m₁ m₂, (∀ s ∈ [σ'], ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) → m₁ (.proj σ r) = m₂ (.proj σ r) → stepR r m₁ (.proj σ r) = stepR r m₂ (.proj σ r) := fun r m₁ m₂ hm hsame => by
    dsimp only [stepR]; cases hgb : innerTy.giveBackSlotTy? [r] with | none => exact hsame | some ty_r =>
      dsimp only; rw [SlotValMap.getTyped?_congr (hm σ' (.head _) r)]; cases m₂.getTyped? (.proj σ' r) ty_r with
      | none => exact hsame
      | some a => simp [SlotValMap.insert]
  have hidem : ∀ r m, stepR r (stepR r m) (.proj σ r) = stepR r m (.proj σ r) := fun r m => by
    dsimp only [stepR]; cases hgb : innerTy.giveBackSlotTy? [r] with | none => rfl | some ty_r =>
      dsimp only; have hne' : BackSlotKey.proj σ' r ≠ BackSlotKey.proj σ r := fun h => hne (by cases h; rfl)
      cases hm : m.getTyped? (.proj σ' r) ty_r with
      | none => simp [hm]
      | some a =>
        dsimp only
        have hm2 : (m.insert (.proj σ r) ty_r a).getTyped? (.proj σ' r) ty_r = some a := by
          rw [← hm]; exact SlotValMap.getTyped?_congr (by simp [SlotValMap.insert, beq_false_of_ne hne'])
        simp [hm2, SlotValMap.insert]
  have hmain := InterpAbsDag_prePackProjList (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs) (L := L)
    (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes₁ := slotRes) (slotRes₂ := slotRes.precomp (boxSlotResKey σ σ'))
    (U := U) (ectx := ectx) (edges := edges) (F_abs := F_abs) (Ω₁ := Ω₁) (env_exec := env_exec) σ [σ'] [innerTy] innerTy pred stepR
    (fun e h => by cases e with | projLoans σ₀ bt R => (cases bt with | box _ => simp [pred] at h; subst h; exact ⟨_, R, rfl⟩ | _ => simp [pred] at h) | _ => simp [pred] at h)
    (by simp [hne.symm]) (fun hsr₁ => hsr₁.precomp (boxSlotResKey σ σ') (fun ℓ hℓ => ⟨ℓ, hℓ, rfl, rfl⟩) (fun k ℓ' hk => by
      cases k with
      | loan _ => simp [boxSlotResKey] at hk; exact ⟨_, by rw [hk]⟩
      | proj _ _ => simp [boxSlotResKey] at hk; split at hk <;> cases hk
      | _ => simp [boxSlotResKey] at hk))
    hslot_A
    (fun A hA e he hs ha => by
      obtain ⟨⟨bt, hbt, hk⟩, _⟩ := halign A hA e he hs ha
      cases e with
      | projLoans σ₀ bt₀ R =>
        cases bt₀ with
        | box _ => simp [AbsProjEntry.symId?] at hs; simp [pred, hs]
        | _ => cases hbt
      | _ => simp [AbsProjEntry.kind] at hk)
    honly hcongr hidem (fun A hA pat R r hm hp hr => by cases pat with | box bt => exact hproj_coh A hA bt R r hm hr | _ => simp [pred] at hp)
    (fun A hA pat R _ _ r _ slotTy hgb m => by
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hlist; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, _⟩
      irevert Hhd; dsimp only; rw [hgb]; dsimp only
      unfold SlotResEntry; iintro ⟨%a_l1, %⟨hg, hrel⟩, Hpay⟩; iexists a_l1
      isplitr; · { ipureintro; exact ⟨by dsimp only [stepR]; rw [hgb]; dsimp only; rw [hg]; exact SlotValMap.getTyped?_insert_self m (.proj σ r) slotTy a_l1, hrel⟩ }
      · unfold LoanMutSlotPayload; dsimp only [SlotResMap.precomp, boxSlotResKey]; simp [beq_false_of_ne hne.symm]; iexact Hpay)
    (by simp only [← heq_step]; exact hproj_after)
  have hrep_eq : ∀ e : AbsProjEntry, pred e = true → (([σ'].zip [innerTy]).filterMap (fun x =>
      if (x.2.hasBorrows && !(e.regions.filter (x.2.containsRegion ·)).isEmpty) = true then some (AbsProjEntry.projLoans x.1 x.2 (e.regions.filter (x.2.containsRegion ·))) else none)) =
      (match e with | AbsProjEntry.projLoans _ _ R => let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [AbsProjEntry.projLoans σ' innerTy Rᵢ] else [] | _ => []) := fun e hp => by
    cases e with
    | projLoans σ₀ bt R =>
      cases bt with
      | box _ =>
        simp only [AbsProjEntry.regions, List.zip_cons_cons, List.zip_nil_left, List.filterMap_cons, List.filterMap_nil]
        by_cases h2 : (innerTy.hasBorrows && !(R.filter (innerTy.containsRegion ·)).isEmpty) = true <;> simp [h2]
      | _ => simp [pred] at hp
    | _ => simp [pred] at hp
  have hcongr_F : ∀ es fs, expandProjEntriesF pred (fun e => ([σ'].zip [innerTy]).filterMap (fun x =>
      if (x.2.hasBorrows && !(e.regions.filter (x.2.containsRegion ·)).isEmpty) = true then some (AbsProjEntry.projLoans x.1 x.2 (e.regions.filter (x.2.containsRegion ·))) else none)) es fs =
      expandProjEntriesF pred (fun | AbsProjEntry.projLoans _ _ R => let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [AbsProjEntry.projLoans σ' innerTy Rᵢ] else [] | _ => []) es fs :=
    expandProjEntriesF_congr_rep pred hrep_eq
  have heq_step' : (List.flatMap fun e => if pred e = true then (([σ'].zip [innerTy]).filterMap fun x =>
      if (x.2.hasBorrows && !(e.regions.filter (x.2.containsRegion ·)).isEmpty) = true then some (AbsProjEntry.projLoans x.1 x.2 (e.regions.filter (x.2.containsRegion ·))) else none) else [e]) =
      expandSymBoxInEntries σ σ' innerTy := by
    funext es; rw [heq_step]
  dsimp only at hmain
  simp only [hcongr_F, heq_step', ← heq_env] at hmain
  exact hmain

/-- Slot-resource packing readiness for `prePackTupleBacks` (`expandSymBTuple`). -/
noncomputable def ExpandAdtTupleSlotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (abs : List RegionAbs) (σ : SymId) (σs : List SymId) (elemTys : List SymTy)
    (origTup : rightProdType (elemTys.map ctx.carrier)) : Prop :=
  let origVals := unpackRightProd ctx elemTys origTup
  ∀ A ∈ abs, ∀ ts' R, .projLoans σ (.tuple ts') R ∈ A.entries → ∀ r ∈ R,
    ∀ slotTy, (SymTy.tuple elemTys).giveBackSlotTy? [r] = some slotTy → ∀ m : SlotValMap ctx,
      ([∗list] p ∈ σs.zip elemTys, match p.2.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj p.1 r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) slotTy (packActiveProjTuple ctx σ r (σs.zip elemTys) origVals m)

theorem ExpandAdtTupleSlotRes.of_noProjLoans {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {abs : List RegionAbs} {σ : SymId} {σs : List SymId} {elemTys : List SymTy}
    {origTup : rightProdType (elemTys.map ctx.carrier)}
    (hno : ∀ A ∈ abs, ∀ ts' R, .projLoans σ (.tuple ts') R ∉ A.entries) :
    ExpandAdtTupleSlotRes env ctx bridge L γt slotRes U abs σ σs elemTys origTup :=
  fun A hA ts' R hm => absurd hm (hno A hA ts' R)

/-- `InterpAbsDag` lifting for `prePackTupleBacks` (`expandSymBTuple`). -/
theorem expandAdt_prePackTupleBacks {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ : SymId) (σs : List SymId) (elemTys : List SymTy) (origTup : rightProdType (elemTys.map ctx.carrier))
    (hnotin : σ ∉ σs)
    (hsr_fn : SlotResEraseCoherent ctx slotRes₁ L U (· ∈ Ω₁.allLoans) → SlotResEraseCoherent ctx slotRes₂ L U (· ∈ Ω₁.allLoans))
    (hslot_A : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
      ∀ a : ctx.carrier p.2, (slotRes₁ p.1 p.2 a ⊢@{IProp GF} slotRes₂ p.1 p.2 a) ∧ (slotRes₂ p.1 p.2 a ⊢@{IProp GF} slotRes₁ p.1 p.2 a))
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ ts' R, e = .projLoans σ (.tuple ts') R)
    (hproj_coh : ∀ A ∈ Ω₁.abs, ∀ ts' R r, .projLoans σ (.tuple ts') R ∈ A.entries → r ∈ R →
      (SymTy.tuple ts').giveBackSlotTy? [r] = (SymTy.tuple elemTys).giveBackSlotTy? [r])
    (hpack : ExpandAdtTupleSlotRes env ctx bridge L γt slotRes₂ U Ω₁.abs σ σs elemTys origTup)
    (hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx edges F_abs' Ω' (prePackTupleBacks ctx Ω₁.abs σ σs elemTys origTup env_exec) := by
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
  let stepR := fun (r : RegionVar) (m : SlotValMap ctx) => packActiveProjTuple ctx σ r (σs.zip elemTys) (unpackRightProd ctx elemTys origTup) m
  have hcol : ∀ r m₁ m₂, (∀ s ∈ σs, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) →
      collectActiveProjSlots? ctx r m₁ (σs.zip elemTys) = collectActiveProjSlots? ctx r m₂ (σs.zip elemTys) := fun r m₁ m₂ hm => by
    suffices h : ∀ (ss : List SymId) (ts : List SymTy), (∀ s ∈ ss, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) →
        collectActiveProjSlots? ctx r m₁ (ss.zip ts) = collectActiveProjSlots? ctx r m₂ (ss.zip ts) from h σs elemTys hm
    intro ss; induction ss with | nil => intros; simp [collectActiveProjSlots?] | cons s ss ih =>
      intro ts hms; cases ts with | nil => simp [collectActiveProjSlots?] | cons t ts =>
        simp only [List.zip_cons_cons, collectActiveProjSlots?, ih ts fun z hz => hms z (.tail _ hz)]
        cases hst : t.giveBackSlotTy? [r] with
        | none => rfl
        | some sTy => simp only [SlotValMap.getTyped?_congr (hms s (.head _) r)]
  have heq_step : expandSymTupleInEntries σ σs elemTys = List.flatMap (fun e => if pred e then (σs.zip elemTys).filterMap (fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none) else [e]) := by
    funext es; unfold expandSymTupleInEntries; congr 1; funext e; cases e with
    | projLoans σ₀ bt R =>
      cases bt with
      | tuple _ => simp [pred, AbsProjEntry.regions]
      | _ => simp [pred]
    | _ => rfl
  have hregs_t : ∀ A : RegionAbs,
      (A.entries.flatMap fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []) =
      (A.entries.flatMap fun e => if pred e then e.regions else []) := fun A => by
    congr 1; funext e; cases e with | projLoans σ₀ bt R => cases bt <;> simp [pred, AbsProjEntry.regions] | _ => rfl
  have heq_env : prePackTupleBacks ctx Ω₁.abs σ σs elemTys origTup env_exec = Ω₁.abs.foldl (fun acc A =>
      let regs := A.entries.flatMap fun e => if pred e then e.regions else []
      if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env_exec := by
    unfold prePackTupleBacks
    suffices hgen : ∀ (xs : List RegionAbs) (env₀ : SymExecEnv ctx),
        xs.foldl (fun envAcc A =>
          let regs := A.entries.flatMap fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []
          if regs.isEmpty then envAcc else envAcc.preMapBack A.id fun m =>
            regs.foldl (fun acc r => packActiveProjTuple ctx σ r (σs.zip elemTys) (unpackRightProd ctx elemTys origTup) acc) m) env₀ =
        xs.foldl (fun acc A =>
          let regs := A.entries.flatMap fun e => if pred e then e.regions else []
          if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env₀ from
      hgen Ω₁.abs env_exec
    intro xs env₀; induction xs generalizing env₀ with | nil => rfl | cons A xs ih =>
      simp only [List.foldl_cons, stepR, hregs_t A]
      exact ih _
  have honly : ∀ r acc k, k ≠ .proj σ r → stepR r acc k = acc k := fun r acc k hnk => by
    dsimp only [stepR, packActiveProjTuple]
    cases hcol1 : collectActiveProjSlots? ctx r acc (σs.zip elemTys) with
    | none => rfl
    | some xs =>
      cases xs with
      | nil => rfl
      | cons p₁ xs =>
        cases xs with
        | nil => simp [SlotValMap.insert, beq_false_of_ne hnk]
        | cons p₂ ps =>
          dsimp only; cases rightProdOfTypedList? ctx ((p₁ :: p₂ :: ps).map Sigma.fst) (p₁ :: p₂ :: ps) with
          | none => rfl
          | some _ => simp [SlotValMap.insert, beq_false_of_ne hnk]
  have hcongr : ∀ r m₁ m₂, (∀ s ∈ σs, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) → m₁ (.proj σ r) = m₂ (.proj σ r) → stepR r m₁ (.proj σ r) = stepR r m₂ (.proj σ r) := fun r m₁ m₂ hm hsame => by
    dsimp only [stepR, packActiveProjTuple]; rw [hcol r m₁ m₂ hm]
    cases hcol2 : collectActiveProjSlots? ctx r m₂ (σs.zip elemTys) with
    | none => exact hsame
    | some xs =>
      cases xs with
      | nil => exact hsame
      | cons p₁ xs =>
        cases xs with
        | nil => simp [SlotValMap.insert]
        | cons p₂ ps =>
          dsimp only; cases rightProdOfTypedList? ctx ((p₁ :: p₂ :: ps).map Sigma.fst) (p₁ :: p₂ :: ps) with
          | none => exact hsame
          | some _ => simp [SlotValMap.insert]
  have hidem : ∀ r m, stepR r (stepR r m) (.proj σ r) = stepR r m (.proj σ r) := fun r m => by
    have hinv : ∀ s ∈ σs, ∀ r₀, (stepR r m) (.proj s r₀) = m (.proj s r₀) := fun s hs r₀ =>
      honly r m (.proj s r₀) fun he => hnotin (by cases he; exact hs)
    have hcol_e := hcol r (stepR r m) m hinv
    dsimp only [stepR, packActiveProjTuple] at hcol_e ⊢; rw [hcol_e]
    cases hcol2 : collectActiveProjSlots? ctx r m (σs.zip elemTys) with
    | none => simp
    | some xs =>
      cases xs with
      | nil => simp
      | cons p₁ xs =>
        cases xs with
        | nil => simp [SlotValMap.insert]
        | cons p₂ ps =>
          dsimp only; cases hrp : rightProdOfTypedList? ctx ((p₁ :: p₂ :: ps).map Sigma.fst) (p₁ :: p₂ :: ps) with
          | none => simp
          | some _ => simp [SlotValMap.insert]
  have hmain := InterpAbsDag_prePackProjList (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs) (L := L)
    (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes₁ := slotRes₁) (slotRes₂ := slotRes₂) (U := U) (ectx := ectx) (edges := edges)
    (F_abs := F_abs) (Ω₁ := Ω₁) (env_exec := env_exec) σ σs elemTys (.tuple elemTys) pred stepR
    (fun e h => by cases e with | projLoans σ₀ bt R => (cases bt with | tuple _ => simp [pred] at h; subst h; exact ⟨_, R, rfl⟩ | _ => simp [pred] at h) | _ => simp [pred] at h)
    hnotin hsr_fn hslot_A (fun A hA e he hs ha => by obtain ⟨ts', R, rfl⟩ := halign A hA e he hs ha; simp [pred])
    honly hcongr hidem (fun A hA pat R r hm hp hr => by cases pat with | tuple ts' => exact hproj_coh A hA ts' R r hm hr | _ => simp [pred] at hp)
    (fun A hA pat R hm hp => by cases pat with | tuple ts' => exact hpack A hA ts' R hm | _ => simp [pred] at hp)
    (by simp only [← heq_step]; exact hproj_after)
  have hrep_eq : (fun e : AbsProjEntry => (σs.zip elemTys).filterMap (fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (AbsProjEntry.projLoans σᵢ tᵢ Rᵢ) else none)) =
      (fun e : AbsProjEntry => (σs.zip elemTys).filterMap (fun x =>
        let Rᵢ := e.regions.filter (x.2.containsRegion ·); if x.2.hasBorrows && !Rᵢ.isEmpty then some (AbsProjEntry.projLoans x.1 x.2 Rᵢ) else none)) := rfl
  simp only [heq_step, heq_env, hrep_eq]; exact hmain

/-- Readiness bundle for `prePackAdtBacks` (`expandSymBStruct`). -/
noncomputable def ExpandAdtPrePackAdtReady {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (abs : List RegionAbs) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (vid? : Option VariantId) (fieldTys : List SymTy)
    (origTup : rightProdType (fieldTys.map ctx.carrier)) (σs : List SymId) : Prop :=
  let adtTy : SymTy := .adt id rs ts cs trs
  let origVals := unpackRightProd ctx fieldTys origTup
  let stepR := fun (r : RegionVar) (acc : SlotValMap ctx) =>
    match adtTy.giveBackSlotTy? [r] with
    | none => acc
    | some slotAdtTy => match collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with
      | none => acc
      | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
        | none => acc
        | some tup' => match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
          | none => acc
          | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
  ∀ A ∈ abs, ∀ id' rs' ts' cs' trs' R, .projLoans σ (.adt id' rs' ts' cs' trs') R ∈ A.entries →
    (SymTy.adt id' rs' ts' cs' trs').eqUpToErasedRegions adtTy = true ∧
    ∀ r ∈ R, (SymTy.adt id' rs' ts' cs' trs').giveBackSlotTy? [r] = adtTy.giveBackSlotTy? [r] ∧
      ∀ slotAdtTy, adtTy.giveBackSlotTy? [r] = some slotAdtTy → ∀ m : SlotValMap ctx,
        ([∗list] p ∈ σs.zip fieldTys, match p.2.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj p.1 r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) slotAdtTy (stepR r m)

theorem ExpandAdtPrePackAdtReady.of_noProjLoans {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {abs : List RegionAbs} {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {vid? : Option VariantId} {fieldTys : List SymTy}
    {origTup : rightProdType (fieldTys.map ctx.carrier)} {σs : List SymId}
    (hno : ∀ A ∈ abs, ∀ id' rs' ts' cs' trs' R, .projLoans σ (.adt id' rs' ts' cs' trs') R ∉ A.entries) :
    ExpandAdtPrePackAdtReady env ctx bridge L γt slotRes U abs σ id rs ts cs trs vid? fieldTys origTup σs :=
  fun A hA id' rs' ts' cs' trs' R hm => absurd hm (hno A hA id' rs' ts' cs' trs' R)

/-- `InterpAbsDag` lifting for `prePackAdtBacks` (`expandSymBStruct`). -/
theorem expandAdt_prePackAdtBacks {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid? : Option VariantId) (fieldTys : List SymTy) (origTup : rightProdType (fieldTys.map ctx.carrier)) (σs : List SymId)
    (hnotin : σ ∉ σs)
    (hsr_fn : SlotResEraseCoherent ctx slotRes₁ L U (· ∈ Ω₁.allLoans) → SlotResEraseCoherent ctx slotRes₂ L U (· ∈ Ω₁.allLoans))
    (hslot_A : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
      ∀ a : ctx.carrier p.2, (slotRes₁ p.1 p.2 a ⊢@{IProp GF} slotRes₂ p.1 p.2 a) ∧ (slotRes₂ p.1 p.2 a ⊢@{IProp GF} slotRes₁ p.1 p.2 a))
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ id' rs' ts' cs' trs' R, e = .projLoans σ (.adt id' rs' ts' cs' trs') R)
    (hready : ExpandAdtPrePackAdtReady env ctx bridge L γt slotRes₂ U Ω₁.abs σ id rs ts cs trs vid? fieldTys origTup σs)
    (hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx edges F_abs' Ω'
        (prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs vid? fieldTys origTup (σs.zip fieldTys) env_exec) := by
  let adtTy : SymTy := .adt id rs ts cs trs; let origVals := unpackRightProd ctx fieldTys origTup
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
  let stepR := fun (r : RegionVar) (acc : SlotValMap ctx) =>
    match adtTy.giveBackSlotTy? [r] with
    | none => acc
    | some slotAdtTy => match collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with
      | none => acc
      | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
        | none => acc
        | some tup' => match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
          | none => acc
          | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
  have hcol : ∀ r m₁ m₂ xs, (∀ s ∈ σs, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) →
      (∀ p ∈ xs, p.1.1 ∈ σs) → collectAdtUpdFields? ctx r m₁ xs = collectAdtUpdFields? ctx r m₂ xs := fun r m₁ m₂ xs hm hsub => by
    induction xs with | nil => rfl | cons x xs ih =>
      rcases x with ⟨⟨σ_f, ty_f⟩, ⟨τ', a_f⟩⟩; simp only [collectAdtUpdFields?, ih fun p hp => hsub p (.tail _ hp)]
      cases hcol2 : collectAdtUpdFields? ctx r m₂ xs with | none => rfl | some tl =>
        split
        · cases hst : ty_f.giveBackSlotTy? [r] with
          | none => rfl
          | some sTy => simp only [SlotValMap.getTyped?_congr (hm σ_f (hsub _ (.head _)) r)]
        · rfl
  have heq_step : expandSymStructInEntries σ σs fieldTys = List.flatMap (fun e => if pred e then (σs.zip fieldTys).filterMap (fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none) else [e]) := by
    funext es; unfold expandSymStructInEntries; congr 1; funext e; cases e with
    | projLoans σ₀ bt R =>
      cases bt with
      | adt _ _ _ _ _ => simp [pred, AbsProjEntry.regions]
      | _ => simp [pred]
    | _ => rfl
  have hregs_eq : ∀ A ∈ Ω₁.abs, (A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []) =
      (A.entries.flatMap fun e => if pred e then e.regions else []) := fun A hA => by
    suffices haux : ∀ es : List AbsProjEntry, (∀ e ∈ es, e ∈ A.entries) →
        (es.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []) =
        (es.flatMap fun e => if pred e then e.regions else []) from haux A.entries fun _ h => h
    intro es hsub; induction es with | nil => rfl | cons e es ih =>
      simp only [List.flatMap_cons]; rw [ih fun x hx => hsub x (.tail _ hx)]; congr 1
      cases e with
      | projLoans σ₀ bt R =>
        cases bt with
        | adt id' rs' ts' cs' trs' =>
          by_cases hσ : σ₀ = σ
          · subst hσ; have heq := (hready A hA id' rs' ts' cs' trs' R (hsub _ (.head _))).1
            dsimp only [adtTy]; simp [pred, AbsProjEntry.regions, heq]
          · simp [pred, beq_false_of_ne hσ]
        | _ => dsimp only [adtTy]; simp [pred, SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion]
      | _ => simp [pred]
  have hstep_eq : ∀ r acc,
      (match adtTy.giveBackSlotTy? [r] with
       | none => acc
       | some slotAdtTy => match collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with
         | none => acc
         | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
           | none => acc
           | some tup' =>
             match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
             | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
             | none => acc) = stepR r acc := fun r acc => by
    dsimp only [stepR]
    cases adtTy.giveBackSlotTy? [r] with
    | none => rfl
    | some slotAdtTy =>
      dsimp only
      cases collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with
      | none => rfl
      | some updVals =>
        dsimp only
        cases rightProdOfTypedList? ctx fieldTys updVals with
        | none => rfl
        | some tup' =>
          dsimp only
          cases (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') <;> rfl
  have heq_env : prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs vid? fieldTys origTup (σs.zip fieldTys) env_exec =
      Ω₁.abs.foldl (fun acc A =>
        let regs := A.entries.flatMap fun e => if pred e then e.regions else []
        if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env_exec := by
    unfold prePackAdtBacks
    suffices hgen : ∀ (xs : List RegionAbs) (env₀ : SymExecEnv ctx), (∀ A ∈ xs, A ∈ Ω₁.abs) →
        xs.foldl (fun (envAcc : SymExecEnv ctx) (A : RegionAbs) =>
          let regs := A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []
          if regs.isEmpty then envAcc else envAcc.preMapBack A.id fun m =>
            regs.foldl (fun acc r =>
              match adtTy.giveBackSlotTy? [r] with
              | none => acc
              | some slotAdtTy => match collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with
                | none => acc
                | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
                  | none => acc
                  | some tup' =>
                    match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
                    | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
                    | none => acc) m) env₀ =
        xs.foldl (fun (acc : SymExecEnv ctx) (A : RegionAbs) =>
          let regs := A.entries.flatMap fun e => if pred e then e.regions else []
          if regs.isEmpty then acc else acc.preMapBack A.id fun m => regs.foldl (fun a r => stepR r a) m) env₀ from
      hgen Ω₁.abs env_exec (fun _ h => h)
    intro xs env₀ hsub; induction xs generalizing env₀ with | nil => rfl | cons A xs ih =>
      have hregs_a := hregs_eq A (hsub A (.head _))
      have hhead : (if (A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []).isEmpty then env₀ else env₀.preMapBack A.id fun m =>
            (A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []).foldl (fun acc r =>
              match adtTy.giveBackSlotTy? [r] with
              | none => acc
              | some slotAdtTy => match collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with
                | none => acc
                | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
                  | none => acc
                  | some tup' =>
                    match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
                    | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
                    | none => acc) m) =
          (if (A.entries.flatMap fun e => if pred e then e.regions else []).isEmpty then env₀ else env₀.preMapBack A.id fun m =>
            (A.entries.flatMap fun e => if pred e then e.regions else []).foldl (fun a r => stepR r a) m) := by
        rw [hregs_a]; split
        · rfl
        · congr 1; funext m; congr 1; funext acc r; exact hstep_eq r acc
      rw [List.foldl_cons, List.foldl_cons]; dsimp only
      rw [hhead]; exact ih _ fun B hB => hsub B (.tail _ hB)
  have honly : ∀ r acc k, k ≠ .proj σ r → stepR r acc k = acc k := fun r acc k hnk => by
    dsimp only [stepR]
    cases h1 : adtTy.giveBackSlotTy? [r] with | none => rfl | some slotAdtTy =>
    dsimp only; cases h2 : collectAdtUpdFields? ctx r acc ((σs.zip fieldTys).zip origVals) with | none => rfl | some updVals =>
    dsimp only; cases h3 : rightProdOfTypedList? ctx fieldTys updVals with | none => rfl | some tup' =>
    dsimp only; cases h4 : (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
    | none => rfl | some a_new => dsimp only; split <;> simp [SlotValMap.insert, beq_false_of_ne hnk]
  have hcongr : ∀ r m₁ m₂, (∀ s ∈ σs, ∀ r₀, m₁ (.proj s r₀) = m₂ (.proj s r₀)) → m₁ (.proj σ r) = m₂ (.proj σ r) → stepR r m₁ (.proj σ r) = stepR r m₂ (.proj σ r) := fun r m₁ m₂ hm hsame => by
    dsimp only [stepR]; rw [hcol r m₁ m₂ ((σs.zip fieldTys).zip origVals) hm fun p hp => (List.of_mem_zip (List.of_mem_zip hp).1).1]
    cases h1 : adtTy.giveBackSlotTy? [r] with | none => exact hsame | some slotAdtTy =>
    dsimp only; cases h2 : collectAdtUpdFields? ctx r m₂ ((σs.zip fieldTys).zip origVals) with | none => exact hsame | some updVals =>
    dsimp only; cases h3 : rightProdOfTypedList? ctx fieldTys updVals with | none => exact hsame | some tup' =>
    dsimp only; cases h4 : (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
    | none => exact hsame
    | some a_new =>
      dsimp only; split
      · simp [SlotValMap.insert]
      · exact hsame
  have hidem : ∀ r m, stepR r (stepR r m) (.proj σ r) = stepR r m (.proj σ r) := fun r m => by
    have hinv : ∀ s ∈ σs, ∀ r₀, (stepR r m) (.proj s r₀) = m (.proj s r₀) := fun s hs r₀ =>
      honly r m (.proj s r₀) fun he => hnotin (by cases he; exact hs)
    have hcol_e := hcol r (stepR r m) m ((σs.zip fieldTys).zip origVals) hinv fun p hp => (List.of_mem_zip (List.of_mem_zip hp).1).1
    dsimp only [stepR] at hcol_e ⊢; rw [hcol_e]
    cases h1 : adtTy.giveBackSlotTy? [r] with | none => simp | some slotAdtTy =>
    dsimp only; cases h2 : collectAdtUpdFields? ctx r m ((σs.zip fieldTys).zip origVals) with | none => simp | some updVals =>
    dsimp only; cases h3 : rightProdOfTypedList? ctx fieldTys updVals with | none => simp | some tup' =>
    dsimp only; cases h4 : (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
    | none => simp | some a_new => dsimp only; split <;> simp [*, SlotValMap.insert]
  have hmain := InterpAbsDag_prePackProjList (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs) (L := L)
    (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes₁ := slotRes₁) (slotRes₂ := slotRes₂) (U := U) (ectx := ectx) (edges := edges)
    (F_abs := F_abs) (Ω₁ := Ω₁) (env_exec := env_exec) σ σs fieldTys adtTy pred stepR
    (fun e h => by cases e with | projLoans σ₀ bt R => (cases bt with | adt _ _ _ _ _ => simp [pred] at h; subst h; exact ⟨_, R, rfl⟩ | _ => simp [pred] at h) | _ => simp [pred] at h)
    hnotin hsr_fn hslot_A
    (fun A hA e he hs ha => by obtain ⟨_, _, _, _, _, R, rfl⟩ := halign A hA e he hs ha; simp [pred])
    honly hcongr hidem
    (fun A hA pat R r hm hp hr => by
      cases pat with
      | adt id' rs' ts' cs' trs' => exact (hready A hA id' rs' ts' cs' trs' R hm).2 r hr |>.1
      | _ => simp [pred] at hp)
    (fun A hA pat R hm hp r hr => by
      cases pat with
      | adt id' rs' ts' cs' trs' => exact (hready A hA id' rs' ts' cs' trs' R hm).2 r hr |>.2
      | _ => simp [pred] at hp)
    (by simp only [← heq_step]; exact hproj_after)
  simp only [heq_step, heq_env]; exact hmain

end DagPrePackAndEntries

end Aeneas.IrisWP
