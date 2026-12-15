/-
  Phase-2 Mode-B Scalar & Pending-Body Repack Instantiation (`Aeneas.IrisWP.EvalRvalSoundInstCore`,
  Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstCore`
  Discharges the Mode-B scalar repack fields of `CharonRvalStaticWf sc ctx`:
  - Helpers: `ers_inst_symVal_noLoans_noBorrows_props`, `ers_inst_stateWF_of_pushPendingAnon_plain`,
    `ers_inst_scalar_hi_of_rel`, `ers_inst_scalar_sized_and_check`,
    `ers_inst_push_plain_bodyPending`, `ers_inst_drop_last_plain_bodyPending`.
  - `#7` (`ers_inst_scalarUnaryOut_repack_p2`)
  - `#8` (`ers_inst_scalarBinaryOut_repack_p2`)
  - `#9` (`ers_inst_scalarIntPush_repack_p2`)
  - `#11` (`ers_inst_checkedBinaryOut_repack_p2`, using `WithOverflowTupleCompat` & outer-alias
    stripping on `SymTyAppCompat.structTuple`)
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundInstPure
import Proofs.Aeneas.IrisWP.OwnStateLedgerEvac

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ModeBScalarRepacks

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_symVal_noLoans_noBorrows_props {v : SymVal}
    (hnl : v.hasLoans = false) (hnb : v.hasBorrows = false) :
    v.hasMutOrResBorrows = false ∧
    v.hasNoSymB = true ∧
    mutLoansInVal v = [] ∧ shrLoansInVal v = [] ∧
    mutBorrowsInVal v = [] ∧ shrBorrowsInVal v = [] ∧ resBorrowsInVal v = [] := by
  have h1 : v.hasMutOrResBorrows = false := by
    by_contra hcon
    have hnb' : v.hasBorrows = true := by
      induction v using SymVal.ind with
      | borrowMut _ _ _ => simp [SymVal.hasBorrows]
      | borrowRes _ _ => simp [SymVal.hasBorrows]
      | box _ ih | loanShr _ _ ih =>
        simp only [SymVal.hasMutOrResBorrows] at hcon
        simp only [SymVal.hasBorrows]; exact ih hcon
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_true, List.mem_attach, true_and,
          Subtype.exists] at hcon
        rcases hcon with ⟨f, hf, hfc⟩
        simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨f, hf, ih f hf hfc⟩
      | _ => simp [SymVal.hasMutOrResBorrows] at hcon
    rw [hnb'] at hnb; cases hnb
  have hnoSB : v.hasNoSymB = true := by
    by_contra hcon
    have hnb' : v.hasBorrows = true := by
      induction v using SymVal.ind with
      | symB _ _ => simp [SymVal.hasBorrows]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simp only [SymVal.hasNoSymB] at hcon
        simp only [SymVal.hasBorrows]; exact ih hcon
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and,
          Subtype.exists] at hcon
        have hex : ∃ f ∈ fs, f.hasNoSymB ≠ true := by
          by_contra hall
          apply hcon
          rw [Bool.eq_false_iff]; intro hf
          rw [List.any_eq_true] at hf
          rcases hf with ⟨⟨f, hm⟩, _, hfn⟩
          have : f.hasNoSymB = true := by by_contra h'; exact hall ⟨f, hm, h'⟩
          rw [this] at hfn; simp at hfn
        rcases hex with ⟨f, hf, hfc⟩
        simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨f, hf, ih f hf hfc⟩
      | _ => simp [SymVal.hasNoSymB] at hcon
    rw [hnb'] at hnb; cases hnb
  have hml : mutLoansInVal v = [] := by
    by_contra hne
    obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    have : v.hasLoans = true := by
      have : v.containsLoan ℓ = true :=
        SymVal.containsLoan_of_containsLoanMut ((mem_mutLoansInVal_iff ℓ v).mp hmem)
      exact SymVal.hasLoans_of_containsLoan this
    rw [this] at hnl; cases hnl
  have hsl : shrLoansInVal v = [] := by
    by_contra hne
    obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    have : v.hasLoans = true := by
      have : v.containsLoan ℓ = true :=
        SymVal.containsLoan_of_containsLoanShr ((mem_shrLoansInVal_iff ℓ v).mp hmem)
      exact SymVal.hasLoans_of_containsLoan this
    rw [this] at hnl; cases hnl
  have hmb : mutBorrowsInVal v = [] := by
    by_contra hne
    obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    have h1' : v.hasBorrows = true := by
      induction v using SymVal.ind with
      | borrowMut _ _ _ => simp [SymVal.hasBorrows]
      | box _ ih | loanShr _ _ ih =>
        simp only [mutBorrowsInVal] at hmem
        simp only [SymVal.hasBorrows]; exact ih hmem
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [mutBorrowsInVal, collectInVal, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists] at hmem
        rcases hmem with ⟨f, hf, hfm⟩
        simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨f, hf, ih f hf hfm⟩
      | _ => simp [mutBorrowsInVal] at hmem
    rw [h1'] at hnb; cases hnb
  have hsb : shrBorrowsInVal v = [] := by
    by_contra hne
    obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    have h1' : v.hasBorrows = true := by
      induction v using SymVal.ind with
      | borrowShr _ _ => simp [SymVal.hasBorrows]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simp only [shrBorrowsInVal] at hmem
        simp only [SymVal.hasBorrows]; exact ih hmem
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [shrBorrowsInVal, collectInVal, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists] at hmem
        rcases hmem with ⟨f, hf, hfm⟩
        simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨f, hf, ih f hf hfm⟩
      | _ => simp [shrBorrowsInVal] at hmem
    rw [h1'] at hnb; cases hnb
  have hrb : resBorrowsInVal v = [] := by
    by_contra hne
    obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    have h1' : v.hasBorrows = true := by
      induction v using SymVal.ind with
      | borrowRes _ _ => simp [SymVal.hasBorrows]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simp only [resBorrowsInVal] at hmem
        simp only [SymVal.hasBorrows]; exact ih hmem
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [resBorrowsInVal, collectInVal, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists] at hmem
        rcases hmem with ⟨f, hf, hfm⟩
        simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨f, hf, ih f hf hfm⟩
      | _ => simp [resBorrowsInVal] at hmem
    rw [h1'] at hnb; cases hnb
  exact ⟨h1, hnoSB, hml, hsl, hmb, hsb, hrb⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_stateWF_of_pushPendingAnon_plain
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState} {v : SymVal}
    (hwf : StateWF krate opaqueAdts ext (pushPendingAnon Ω v))
    (hnl : v.hasLoans = false) (hnb : v.hasBorrows = false) :
    StateWF krate opaqueAdts ext Ω := by
  obtain ⟨_, _, hml, hsl, hmb, hsb, hrb⟩ := ers_inst_symVal_noLoans_noBorrows_props hnl hnb
  have hfr : Ω.AnonFresh Ω.freshAnon := Ω.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have herase : (pushPendingAnon Ω v).eraseAnon Ω.freshAnon = Ω := by
    refine SymState.ext rfl ?_ rfl rfl
    apply Std.ExtTreeMap.ext_getElem?; intro k
    by_cases heq : k = Ω.freshAnon
    · subst heq; simp [pushPendingAnon, SymState.eraseAnon, SymState.setAnon, hfr]
    · simp [pushPendingAnon, SymState.eraseAnon, SymState.setAnon,
        Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Ne.symm heq]
  have hnoLB : v.hasNoLoansOrBorrows = true := by
    simp [SymVal.hasNoLoansOrBorrows, hnl, hnb]
  have hp := srelWF_partialStateWF_eraseAnon hwf.partialWF Ω.freshAnon
  have hc := hwf.countingWF.eraseAnon (u := Ω.freshAnon) (v := v)
    (by simp [pushPendingAnon, SymState.getAnon?_setAnon_self]) hnoLB
  rw [herase] at hp hc
  exact ⟨hp, hc⟩

theorem ers_inst_scalar_hi_of_rel
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ctx)
    (s_out : ScalarTy) (a_out : sc.ctx.carrier (.scalar s_out))
    (mv_out : MrValue) (ty_out : Ty)
    (hrel : CharonEvalScalarRel sc s_out a_out mv_out ty_out)
    (γt : LLBCThreadId) :
    ∃ (H_out : HiTyRel T GF Eff pc) (hresH : sc.env.resolve? (.scalar s_out) = some H_out)
      (a_hi : H_out.HiTy) (v_llbc : LLBCVal),
      sc.bridge.rel (.scalar s_out) H_out hresH a_out a_hi ∧
      v_llbc ≠ .bot ∧ (∀ p_h v_in, v_llbc ≠ .box p_h v_in) ∧
      (∀ ity' k, s_out = .Integer ity' → mv_out = .Int k → v_llbc = .int k) ∧
      (∀ b, s_out = .Bool → mv_out = .Bool b → v_llbc = .bool b) ∧
      (⊢@{IProp GF} □ H_out.ownRel γt a_hi v_llbc) ∧
      (∀ t_app rty,
        SymTyAppCompat sc.env (.scalar s_out) t_app →
        TyApp.resolve? T pc ctx.κ t_app false 64 = .ok rty →
        (⊢@{IProp GF} concretizesApp ctx.κ t_app v_llbc mv_out 64 ∗
          (evalTyAppPreds ctx.κ t_app).ownNoAddr γt v_llbc) ∧
        rty.ty = ty_out) := by
  have _hκ := hwf.hκ
  have h8 := hwf.hPtrBytes8
  have h64 : (Target.ptrSize T).bytesNat * 8 = 64 := by rw [h8]
  cases s_out with
  | Bool =>
    rcases hrel with ⟨rfl, rfl⟩
    let b : Bool := cast sc.ctx.carrier_bool a_out
    have hres : sc.env.resolve? (.scalar .Bool) = some (boolHiTyRel pc) := by
      dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_bool pc
    refine ⟨boolHiTyRel pc, hres, b, .bool b, ?_, by simp, fun _ _ h => by cases h,
      fun _ _ hs _ => by cases hs, fun b' _ hm => by cases hm; rfl, ?_, ?_⟩
    · exact (sc.bridge.rel_bool hres a_out b).mpr rfl
    · iintro _; imodintro; rfl
    · intro t_app rty hcomp hres_t
      obtain ⟨⟨rty_h, hr_h, hty_h, _⟩, hpreds_fn⟩ := hwf.exprWf.compat_hiSem_eq hcomp hres
      obtain ⟨hown, _, hna, hconc⟩ := hpreds_fn rfl
      rw [hres_t] at hr_h; cases hr_h
      refine ⟨?_, hty_h⟩
      iintro _
      rw [hconc, hna]
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      · exact ⟨b, rfl⟩
  | Char =>
    rcases hrel with ⟨rfl, rfl⟩
    let ch : Char := cast sc.ctx.carrier_char a_out
    have hres : sc.env.resolve? (.scalar .Char) = some (charHiTyRel pc) := by
      dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_char pc
    refine ⟨charHiTyRel pc, hres, ch, .char ch.val, ?_, by simp, fun _ _ h => by cases h,
      fun _ _ hs _ => by cases hs, fun _ hs _ => by cases hs, ?_, ?_⟩
    · exact (sc.bridge.rel_char hres a_out ch).mpr rfl
    · iintro _; imodintro; exact ⟨ch, rfl, rfl⟩
    · intro t_app rty hcomp hres_t
      obtain ⟨⟨rty_h, hr_h, hty_h, _⟩, hpreds_fn⟩ := hwf.exprWf.compat_hiSem_eq hcomp hres
      obtain ⟨hown, _, hna, hconc⟩ := hpreds_fn rfl
      rw [hres_t] at hr_h; cases hr_h
      refine ⟨?_, hty_h⟩
      iintro _
      rw [hconc, hna]
      isplitr
      · unfold charHiTyRel; dsimp only [HiTyRel.semInterp]
        exact ⟨rfl, rfl⟩
      · exact ⟨ch.val, rfl, ers_char_to_u32_valid ch⟩
  | Float _ => exact False.elim hrel
  | Integer it =>
    cases it with
    | Unsigned uty =>
      rcases hrel with ⟨rfl, rfl⟩
      let u_raw := cast (sc.ctx.carrier_uint uty) a_out
      let u64 : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty :=
        cast (congrArg (fun k => _root_.Aeneas.Std.UScalar k uty) h64.symm) u_raw
      obtain ⟨al, hsz, hal⟩ := uScalarResolved_meta (T := T) uty
      have hres : sc.env.resolve? (.scalar (.Integer (.Unsigned uty))) =
          some (uScalarHiTyRel pc uty al hsz hal) := by
        dsimp only [HiTypeEnv.resolve?]
        rw [resolveSymHiTyRel?_uint]
        unfold resolveUScalarHiTyRel?
        simp [hsz, hal]
      refine ⟨uScalarHiTyRel pc uty al hsz hal, hres, u64, .int u_raw.val, ?_, by simp,
        fun _ _ h => by cases h, fun _ k _ hm => by cases hm; rfl, fun _ hs _ => by cases hs, ?_, ?_⟩
      · exact (sc.bridge.rel_uint uty al hsz hal hres a_out u64).mpr (by simp [u64])
      · iintro _; imodintro; exact ⟨rfl, by simp [u64]⟩
      · intro t_app rty hcomp hres_t
        obtain ⟨⟨rty_h, hr_h, hty_h, _⟩, hpreds_fn⟩ := hwf.exprWf.compat_hiSem_eq hcomp hres
        obtain ⟨hown, _, hna, hconc⟩ := hpreds_fn rfl
        rw [hres_t] at hr_h; cases hr_h
        refine ⟨?_, by rw [hty_h]; simp [uScalarHiTyRel, mkPrimHiTyRelOfSpec, uScalarHiSpec, UIntTy.toMiniIntType, ers_uIntTy_toMiniIntType_eq h8 uty]⟩
        iintro _
        rw [hconc, hna]
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        · exact ⟨u_raw.val, rfl, by
            have := u_raw.hBounds
            simpa [UIntTy.toMiniIntType, _root_.Aeneas.Std.IntType.canRepresent_unsigned_iff h8] using this⟩
    | Signed ity =>
      rcases hrel with ⟨rfl, rfl⟩
      let i_raw := cast (sc.ctx.carrier_int ity) a_out
      let i64 : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity :=
        cast (congrArg (fun k => _root_.Aeneas.Std.IScalar k ity) h64.symm) i_raw
      obtain ⟨al, hsz, hal⟩ := iScalarResolved_meta (T := T) ity
      have hres : sc.env.resolve? (.scalar (.Integer (.Signed ity))) =
          some (iScalarHiTyRel pc ity al hsz hal) := by
        dsimp only [HiTypeEnv.resolve?]
        rw [resolveSymHiTyRel?_int]
        unfold resolveIScalarHiTyRel?
        simp [hsz, hal]
      refine ⟨iScalarHiTyRel pc ity al hsz hal, hres, i64, .int i_raw.val, ?_, by simp,
        fun _ _ h => by cases h, fun _ k _ hm => by cases hm; rfl, fun _ hs _ => by cases hs, ?_, ?_⟩
      · exact (sc.bridge.rel_sint ity al hsz hal hres a_out i64).mpr (by simp [i64])
      · iintro _; imodintro; exact ⟨rfl, by simp [i64]⟩
      · intro t_app rty hcomp hres_t
        obtain ⟨⟨rty_h, hr_h, hty_h, _⟩, hpreds_fn⟩ := hwf.exprWf.compat_hiSem_eq hcomp hres
        obtain ⟨hown, _, hna, hconc⟩ := hpreds_fn rfl
        rw [hres_t] at hr_h; cases hr_h
        refine ⟨?_, by rw [hty_h]; simp [iScalarHiTyRel, mkPrimHiTyRelOfSpec, iScalarHiSpec, IntTy.toMiniIntType, ers_intTy_toMiniIntType_eq h8 ity]⟩
        iintro _
        rw [hconc, hna]
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        · exact ⟨i_raw.val, rfl, by
            have := i_raw.hBounds
            simpa [IntTy.toMiniIntType, _root_.Aeneas.Std.IntType.canRepresent_signed_iff h8] using this⟩

theorem ers_inst_scalar_sized_and_check
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (_hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (s_out : ScalarTy) (a_out : sc.ctx.carrier (.scalar s_out))
    (mv_out : MrValue) (ty_out : Ty)
    (hrel : CharonEvalScalarRel sc s_out a_out mv_out ty_out)
    (t_out : TyApp) (rty_out : ResolvedTy)
    (_hcomp_out : SymTyAppCompat sc.env (.scalar s_out) t_out)
    (hres_out : TyApp.resolve? T pc ctx.κ t_out false 64 = .ok rty_out)
    (hty_out_eq : rty_out.ty = ty_out)
    {v_llbc : LLBCVal} :
    rty_out.pointee.layout.isSized = true ∧
    (iprop(concretizesApp ctx.κ t_out v_llbc mv_out 64 ∗
        (evalTyAppPreds ctx.κ t_out).ownNoAddr ci.γt v_llbc ∗ (emp : IProp GF)) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv_out rty_out.ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ t_out v_llbc mv_out 64 ∗
          (evalTyAppPreds ctx.κ t_out).ownNoAddr ci.γt v_llbc ∗ emp) }}) := by
  have hlay_eq := LLBC.Poly.resolvePoly?_layout pc.oracleValid pc.polyTysWf ctx.κ.monoEnvWf hres_out
  have hsized : rty_out.pointee.layout.isSized = true := by
    cases s_out with
    | Float _ => exact False.elim hrel
    | Bool =>
      rcases hrel with ⟨_, rfl⟩; rw [hty_out_eq] at hlay_eq
      have : Ty.Bool.layout? T = some (.Sized Size.ONE Align.ONE) := rfl
      rw [this] at hlay_eq; cases hlay_eq; rfl
    | Char =>
      rcases hrel with ⟨_, rfl⟩; rw [hty_out_eq] at hlay_eq
      have : IntType.charType.layout? T =
          some (.Sized (Size.fromBytesConst 4) (min ⟨2⟩ (Target.intMaxAlign T))) := rfl
      rw [this] at hlay_eq; cases hlay_eq; rfl
    | Integer it =>
      cases it with
      | Unsigned uty =>
        rcases hrel with ⟨_, rfl⟩; rw [hty_out_eq] at hlay_eq
        obtain ⟨al, _, hal⟩ := uScalarResolved_meta (T := T) uty
        have hl : (Ty.Int (UIntTy.toMiniIntType T uty)).layout? T =
            some (.Sized (UIntTy.toMiniIntType T uty).size al) := by
          unfold Ty.layout? Ty.layout; simp [hal]
        rw [hl] at hlay_eq; cases hlay_eq; rfl
      | Signed ity =>
        rcases hrel with ⟨_, rfl⟩; rw [hty_out_eq] at hlay_eq
        obtain ⟨al, _, hal⟩ := iScalarResolved_meta (T := T) ity
        have hl : (Ty.Int (IntTy.toMiniIntType T ity)).layout? T =
            some (.Sized (IntTy.toMiniIntType T ity).size al) := by
          unfold Ty.layout? Ty.layout; simp [hal]
        rw [hl] at hlay_eq; cases hlay_eq; rfl
  refine ⟨hsized, ?_⟩
  have hpure : (pc.env.checkValueDerefLang mv_out rty_out.ty).run =
      _root_.ITree.ITree.ret (.ok ()) := by
    cases s_out with
    | Float _ => exact False.elim hrel
    | Bool => rcases hrel with ⟨rfl, rfl⟩; rw [hty_out_eq]; rfl
    | Char => rcases hrel with ⟨rfl, rfl⟩; rw [hty_out_eq]; rfl
    | Integer it =>
      cases it with
      | Unsigned _ => rcases hrel with ⟨rfl, rfl⟩; rw [hty_out_eq]; rfl
      | Signed _ => rcases hrel with ⟨rfl, rfl⟩; rw [hty_out_eq]; rfl
  iintro H
  rw [hpure, embedLangStep_pure]
  iapply IrisITree.wpi_pure
  iexact H

private theorem ers_inst_evalSymVal_congr_anons_stat
    {opaqueAdts : List TypeDeclId}
    {sglobSig : StaticGlobalSig Eff krate fd sc.ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv sc.ctx}
    (P : SymId → Prop)
    (hP_all : ∀ σ ∈ Ω₁.allSyms, P σ)
    (hloc : Ω₁.locals = Ω₂.locals) (habs : Ω₁.abs = Ω₂.abs)
    (hstat : ∀ ℓ, Ω₁.getStaticLoan? ℓ = Ω₂.getStaticLoan? ℓ)
    (hfind : ∀ ℓ t, t.isHoleTarget = true → findLoanShr? Ω₁ ℓ = some t →
      findLoanShr? Ω₂ ℓ = some t)
    (hread_hole : ∀ ℓ (h : SymHole) sn, findLoanShr? Ω₁ ℓ = some (.symHole h) →
      h.read? Ω₁ = some (.loanShr ℓ sn) → h.read? Ω₂ = some (.loanShr ℓ sn))
    (hvals : ∀ σ, P σ → ∀ τ, Γ₂.sym σ τ = Γ₁.sym σ τ)
    (hstat_vals : ∀ ℓ τ, Γ₂.stat ℓ τ = Γ₁.stat ℓ τ) :
    ∀ {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      (∀ σ, v.containsSym σ = true → P σ) →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω₂ Γ₂ v τ a := by
  have hread_tgt : ∀ ℓ (t : SymReadTarget) sn, t.isHoleTarget = true →
      findLoanShr? Ω₁ ℓ = some t → t.read? Ω₁ = some (.loanShr ℓ sn) →
      t.read? Ω₂ = some (.loanShr ℓ sn) := fun ℓ t sn ht hf hr => by
    cases t with
    | symHole h => exact hread_hole ℓ h sn hf hr
    | absHole aid idx k => simp [SymReadTarget.read?, SymState.findAbs?, habs] at hr ⊢; exact hr
    | staticLoan _ _ _ | global _ _ => cases ht
  have hsnap_in : ∀ (t : SymReadTarget) ℓ sn, t.isHoleTarget = true →
      t.read? Ω₁ = some (.loanShr ℓ sn) → ∀ σ, sn.containsSym σ = true → σ ∈ Ω₁.allSyms := by
    intro t ℓ sn ht hr σ hcs
    apply (mem_allSyms_iff_containsSym Ω₁ σ).mpr
    cases t with
    | symHole sh =>
      cases sh with
      | localHole x C =>
        simp [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω₁.getLocal? x <;> simp [hx] at hr
        rename_i sl; cases sl <;> simp at hr
        exact Or.inl ⟨x, _, hx, (SymValCtx.extract?_eq_some_iff _ _ _).mp hr ▸ SymVal.containsSym_plug_mono _ _ hcs⟩
      | anonHole u C =>
        simp [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω₁.getAnon? u <;> simp [hu] at hr
        exact Or.inr (Or.inl ⟨u, _, hu, (SymValCtx.extract?_eq_some_iff _ _ _).mp hr ▸ SymVal.containsSym_plug_mono _ _ hcs⟩)
    | absHole aid idx _ =>
      simp [SymReadTarget.read?] at hr
      cases hfa : Ω₁.findAbs? aid <;> simp [hfa] at hr
      rename_i A; rcases hr with ⟨e, he, hsn⟩
      exact Or.inr (Or.inr ⟨A, SymState.findAbs?_mem hfa, List.any_eq_true.mpr ⟨e, he, by
        cases e <;> simp [AbsProjEntry.containsSym] at hsn ⊢ <;>
          try exact hsn.2 ▸ SymVal.containsSym_plug_mono _ _ hcs⟩⟩)
    | staticLoan _ _ _ | global _ _ => cases ht
  intro v τ a hsub hev
  induction hev with
  | bool b => exact .bool b
  | uint uty n u hu => exact .uint uty n u hu
  | sint ity n i hi => exact .sint ity n i hi
  | char c => exact .char c
  | fnDef hfp heq => exact .fnDef hfp heq
  | boxDerefPtr hty heq => exact .boxDerefPtr hty heq
  | @sym σ_s τ_s a_s hget hty heq =>
    have hmem := hsub σ_s (by simp [SymVal.containsSym])
    exact .sym (by rw [hvals σ_s hmem τ_s]; exact hget) hty heq
  | @symB σ_s τ_s a_s hget hty heq =>
    have hmem := hsub σ_s (by simp [SymVal.containsSym])
    exact .symB (by rw [hvals σ_s hmem τ_s]; exact hget) hty heq
  | @symSliceAsArray σ_s et len a_sl a_arr hget hty hlen hca heq =>
    have hmem := hsub σ_s (by simp [SymVal.containsSym])
    exact .symSliceAsArray (by rw [hvals σ_s hmem (.slice et)]; exact hget) hty hlen hca heq
  | @symBSliceAsArray σ_s et len a_sl a_arr hget hty hlen hca heq =>
    have hmem := hsub σ_s (by simp [SymVal.containsSym])
    exact .symBSliceAsArray (by rw [hvals σ_s hmem (.slice et)]; exact hget) hty hlen hca heq
  | box _ ih => exact .box (ih (by simpa [SymVal.containsSym] using hsub))
  | borrowMut _ ih => exact .borrowMut (ih (by simpa [SymVal.containsSym] using hsub))
  | @borrowShrLocal ℓ τ_b t_loan snap _ _ hf ht hr _ ih =>
    exact .borrowShrLocal (hfind ℓ t_loan ht hf) ht (hread_tgt ℓ t_loan snap ht hf hr)
      (ih fun σ hcs => hP_all σ (hsnap_in t_loan ℓ snap ht hr σ hcs))
  | @borrowRes ℓ τ_b t_loan snap _ _ hf ht hr _ ih =>
    exact .borrowRes (hfind ℓ t_loan ht hf) ht (hread_tgt ℓ t_loan snap ht hf hr)
      (ih fun σ hcs => hP_all σ (hsnap_in t_loan ℓ snap ht hr σ hcs))
  | borrowShrStatic hs hl hty heq => exact .borrowShrStatic hs hl hty heq
  | @borrowShrDynStatic ℓ ty_s _ a_st hs hnot hget hty heq =>
    exact .borrowShrDynStatic ((hstat ℓ).symm.trans hs) hnot (by rw [hstat_vals]; exact hget) hty heq
  | loanShr _ ih => exact .loanShr (ih (by simpa [SymVal.containsSym] using hsub))
  | array hty hlen _ ih =>
    exact .array hty hlen (by
      induction ih with
      | nil => exact .nil
      | cons _ _ ih1 ih2 =>
        exact .cons (ih1 (fun σ hs => hsub σ (by simp [SymVal.containsSym, hs])))
          (ih2 (fun σ hs => by
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs ⊢
            rcases hs with ⟨f, hf, hcf⟩
            exact hsub σ (by simp [SymVal.containsSym]; exact ⟨f, .tail _ hf, hcf⟩))))
  | slice hty _ ih =>
    exact .slice hty (by
      induction ih with
      | nil => exact .nil
      | cons _ _ ih1 ih2 =>
        exact .cons (ih1 (fun σ hs => hsub σ (by simp [SymVal.containsSym, hs])))
          (ih2 (fun σ hs => by
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs ⊢
            rcases hs with ⟨f, hf, hcf⟩
            exact hsub σ (by simp [SymVal.containsSym]; exact ⟨f, .tail _ hf, hcf⟩))))
  | arrayAsSlice hty _ ih =>
    exact .arrayAsSlice hty (by
      induction ih with
      | nil => exact .nil
      | cons _ _ ih1 ih2 =>
        exact .cons (ih1 (fun σ hs => hsub σ (by simp [SymVal.containsSym, hs])))
          (ih2 (fun σ hs => by
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs ⊢
            rcases hs with ⟨f, hf, hcf⟩
            exact hsub σ (by simp [SymVal.containsSym]; exact ⟨f, .tail _ hf, hcf⟩))))
  | sliceAsArray hty hlen _ ih =>
    exact .sliceAsArray hty hlen (by
      induction ih with
      | nil => exact .nil
      | cons _ _ ih1 ih2 =>
        exact .cons (ih1 (fun σ hs => hsub σ (by simp [SymVal.containsSym, hs])))
          (ih2 (fun σ hs => by
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs ⊢
            rcases hs with ⟨f, hf, hcf⟩
            exact hsub σ (by simp [SymVal.containsSym]; exact ⟨f, .tail _ hf, hcf⟩))))
  | tuple _ heq ha ih =>
    exact .tuple (by
      induction ih with
      | nil => exact .nil
      | cons _ _ ih1 ih2 =>
        exact .cons (ih1 (fun σ hs => hsub σ (by simp [SymVal.containsSym, hs])))
          (ih2 (fun σ hs => by
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs ⊢
            rcases hs with ⟨f, hf, hcf⟩
            exact hsub σ (by simp [SymVal.containsSym]; exact ⟨f, .tail _ hf, hcf⟩)))) heq ha
  | pattern _ heq ih => exact .pattern (ih hsub) heq

private theorem ers_inst_push_plain_bodyPending
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} {env env' : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env) (extHook : CharonExtPinHook T GF sc)
    {v_new : SymVal} {τ_new : SymTy} {t_new : TyApp} {v_llbc : LLBCVal}
    {Γ' : SymValTypedEnv T GF Eff pc} (vals_symB' : SymValEnv sc.ctx)
    (hnl : v_new.hasLoans = false) (hnb : v_new.hasBorrows = false)
    (hnoSB : v_new.hasNoSymB = true) (hnoBoxP : (boxDerefPtrPlacesInVal v_new).isEmpty = true)
    (hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω v_new))
    (hΓ_agree : ∀ σ, σ ∈ Ω.allSyms → Γ'.get? σ = wit.Γ.get? σ)
    (hΓ_sb_agree : ∀ σ₀ e₀ σ, wit.Γ_symB.get? σ₀ = some e₀ →
      (e₀.valSym.containsSym σ = true ∨ e₀.inner.containsPlainSym σ = true) →
      Γ'.get? σ = wit.Γ.get? σ)
    (hcoh' : StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env wit.vals_symB wit.extShrLoans →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (pushPendingAnon Ω v_new) Γ' wit.Γ_symB wit.S wit.L env' vals_symB' wit.extShrLoans)
    (hsb' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env →
      SymBLeafCoherent sc.env sc.ctx sc.bridge (pushPendingAnon Ω v_new)
        Γ' wit.Γ_symB vals_symB' env')
    (hvals_agree : SymEnvValsAgreeOn Ω env env')
    (hstat_agree : ∀ ℓ τ, env'.vals.stat ℓ τ = env.vals.stat ℓ τ)
    (hstab : CharonExtPinExprStable sc extHook) :
    CharonStateInterpBody sc γt γf fr Ω env wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnon Ω v_new) env',
        ⌜let u_new := Ω.freshAnon
          wit'.L = wit.L ∧ wit'.Γ = Γ' ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? u_new = some τ_new ∧ wit'.anonApp? u_new = some t_new ∧
          wit'.llbcAnon u_new = v_llbc ∧ wit'.F_anon u_new = BorShrFracMap.empty ∧
          (∀ u, u ≠ u_new →
            wit'.anonTy? u = wit.anonTy? u ∧ wit'.anonApp? u = wit.anonApp? u ∧
            wit'.llbcAnon u = wit.llbcAnon u ∧ wit'.F_anon u = wit.F_anon u)⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω [v_new] env' wit' extHook := by
  let u_new := Ω.freshAnon
  let Ω_p := pushPendingAnon Ω v_new
  let anonTy'? := fun w => if w = u_new then some τ_new else wit.anonTy? w
  let anonApp'? := fun w => if w = u_new then some t_new else wit.anonApp? w
  let llbcAnon' := fun w => if w = u_new then v_llbc else wit.llbcAnon w
  let F_anon' := fun w => if w = u_new then BorShrFracMap.empty else wit.F_anon w
  have hfr_none : Ω.getAnon? u_new = none := by
    have hfr := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using hfr
  have hne_u : ∀ u v, Ω.getAnon? u = some v → u ≠ u_new := fun u v hu heq => by
    subst heq; rw [hfr_none] at hu; cases hu
  have hperm_an : Ω_p.anons.toList.Perm ((u_new, v_new) :: Ω.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω.anons v_new hfr_none
  have hhost_eq : ∀ ℓ_r, SymHoleHostedLoanShr Ω_p ℓ_r ↔ SymHoleHostedLoanShr Ω ℓ_r := by
    intro ℓ_r; constructor
    · rintro ⟨h, hr⟩
      cases h with
      | localHole x C =>
        exact ⟨.localHole x C, by simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr⟩
      | anonHole u C =>
        by_cases hu : u = u_new
        · subst hu; simp only [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanShr ℓ_r _)).mp hr ▸
            SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r _)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl; cases hnl
        · exact ⟨.anonHole u C, by
            simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr⟩
    · rintro ⟨h, hr⟩
      cases h with
      | localHole x C =>
        exact ⟨.localHole x C, by simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr⟩
      | anonHole u C =>
        have hne : u ≠ u_new := fun heq => by subst heq; simp [SymHole.read?, hfr_none] at hr
        exact ⟨.anonHole u C, by
          simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr⟩
  have hmut_eq : ∀ ℓ_r, SymHoleHostedLoanMut Ω_p ℓ_r ↔ SymHoleHostedLoanMut Ω ℓ_r := by
    intro ℓ_r; constructor
    · rintro ⟨h, t_m, hr⟩
      cases h with
      | localHole x C =>
        exact ⟨.localHole x C, t_m, by simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr⟩
      | anonHole u C =>
        by_cases hu : u = u_new
        · subst hu; simp only [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanMut ℓ_r t_m)).mp hr ▸
            SymVal.containsLoanMut_plug_self C (.loanMut ℓ_r t_m)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl; cases hnl
        · exact ⟨.anonHole u C, t_m, by
            simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr⟩
    · rintro ⟨h, t_m, hr⟩
      cases h with
      | localHole x C =>
        exact ⟨.localHole x C, t_m, by simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr⟩
      | anonHole u C =>
        have hne : u ≠ u_new := fun heq => by subst heq; simp [SymHole.read?, hfr_none] at hr
        exact ⟨.anonHole u C, t_m, by
          simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr⟩
  have hread_tgt : ∀ (h : SymHole) w, h.read? Ω = some w → h.read? Ω_p = some w := by
    intro h w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr
    | anonHole u C =>
      have hne : u ≠ u_new := fun heq => by subst heq; simp [SymHole.read?, hfr_none] at hr
      simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr
  have hsum_phys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn krate Ω_p wit.Γ_symB wit.L wit.F_loc F_anon' wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys wit.S.ownsSnapFn krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    intro ℓ_p
    have heq_an : (Ω_p.anons.toList.map fun (u, v) =>
          valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' u) ℓ_p v +
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v).sum =
        (Ω.anons.toList.map fun (u, v) =>
          valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u) ℓ_p v +
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v).sum := by
      have hp1 := (hperm_an.map fun (u, v) =>
          valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' u) ℓ_p v +
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v).sum_eq
      rw [hp1, List.map_cons, List.sum_cons]
      have h0_1 : valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' u_new) ℓ_p v_new = 0 := by
        apply valShrFracSum_eq_zero_of_not_containsBorrowShrRes
        intro ℓ' hc
        rcases hc with hc | hc
        · exact absurd (SymVal.hasBorrows_of_containsBorrowShr hc) (by rw [hnb]; decide)
        · exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
      have h0_2 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_new = 0 :=
        valSymBShrFracSum_eq_zero_of_hasNoSymB wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p hnoSB
      rw [h0_1, h0_2, Rat.zero_add, Rat.zero_add]
      congr 1; apply List.map_congr_left; intro ⟨u, w⟩ hu
      have hne := hne_u u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hu)
      simp [F_anon', hne]
    simp only [stateShrFracSumPhys, Ω_p, pushPendingAnon, SymState.setAnon] at heq_an ⊢
    rw [heq_an]
  have hsum_sym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) krate Ω_p wit.Γ_symB wit.F_loc F_anon' wit.F_abs ℓ_r wit.complSyms =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := by
    intro ℓ_r
    have heq_an : (Ω_p.anons.toList.map fun (u, v) =>
          valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_r v +
            valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v).sum =
        (Ω.anons.toList.map fun (u, v) =>
          valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_r v +
            valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v).sum := by
      have hp1 := (hperm_an.map fun (u, v) =>
          valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_r v +
            valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v).sum_eq
      rw [hp1, List.map_cons, List.sum_cons]
      have h0_1 : valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u_new) ℓ_r v_new = 0 := by
        apply valShrFracSum_eq_zero_of_not_containsBorrowShrRes
        intro ℓ' hc
        rcases hc with hc | hc
        · exact absurd (SymVal.hasBorrows_of_containsBorrowShr hc) (by rw [hnb]; decide)
        · exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
      have h0_2 : valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v_new = 0 :=
        valSymBShrFracSum_eq_zero_of_hasNoSymB _ wit.Γ_symB id ℓ_r hnoSB
      rw [h0_1, h0_2, Rat.zero_add, Rat.zero_add]
      congr 1; apply List.map_congr_left; intro ⟨u, w⟩ hu
      have hne := hne_u u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hu)
      simp [F_anon', hne]
    simpa [stateShrFracSumSym, stateShrFracSumPhys] using congrArg (fun x => _ + x + _ + _) heq_an
  have hsh_eq : ∀ ℓ_r ℓ_p,
      RootShrShadowed krate wit.S.ownsSnapFn Ω_p wit.Γ_symB wit.L wit.F_loc F_anon' wit.F_abs ℓ_r ℓ_p wit.complSyms ↔
      RootShrShadowed krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p
    have hsb_b : SymStateContainsBorrowShr Ω_p ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := by
      constructor
      · rintro (⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩)
        · exact Or.inl ⟨x, w, by simpa [Ω_p, pushPendingAnon] using hx, hc⟩
        · by_cases hu_eq : u = u_new
          · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            exact absurd (SymVal.hasBorrows_of_containsBorrowShr hc) (by rw [hnb]; decide)
          · exact Or.inr (Or.inl ⟨u, w, by simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hc⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnon] using hA, hAc⟩)
      · rintro (⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩)
        · exact Or.inl ⟨x, w, by simpa [Ω_p, pushPendingAnon] using hx, hc⟩
        · exact Or.inr (Or.inl ⟨u, w, by simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hc⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnon] using hA, hAc⟩)
    have hres0 : ∀ ℓ_v,
        stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω_p id wit.F_loc F_anon' wit.F_abs ℓ_v =
        stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v := by
      intro ℓ_v
      have h0_res : valResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u_new) ℓ_v v_new = 0 := by
        apply valResOnlyFracSum_eq_zero_of_not_containsBorrowRes
        intro ℓ' hc; exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
      have hp1 := (hperm_an.map fun (u, v) =>
          valResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_v v).sum_eq
      have hcongr : (Ω.anons.toList.map fun (u, v) =>
            valResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_v v) =
          (Ω.anons.toList.map fun (u, v) =>
            valResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_v v) := by
        apply List.map_congr_left; intro ⟨u, w⟩ hu
        have hne := hne_u u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hu)
        simp [F_anon', hne]
      simp only [stateResOnlyFracSum, Ω_p, pushPendingAnon, SymState.setAnon] at *
      rw [hp1, List.map_cons, List.sum_cons, h0_res, Rat.zero_add, hcongr]
    have h0_sb : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_new = 0 :=
      valSymBShrFracSum_eq_zero_of_hasNoSymB wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p hnoSB
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, ⟨ha1, ha2⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by simpa [Ω_p, pushPendingAnon] using hx)).imp id hsb_b.mp,
        fun u w hu => (h2 u w (by simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu)).imp id hsb_b.mp,
        fun A hA => (h3 A (by simpa [Ω_p, pushPendingAnon] using hA)).imp id hsb_b.mp,
        h4.imp id hsb_b.mp⟩,
        ⟨fun ℓ_v hv hl => by rw [← hsum_sym_eq ℓ_v]; exact (ha1 ℓ_v hv hl).imp id hsb_b.mp,
         fun ℓ_v hv hl => by rw [← hres0 ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by simpa [Ω_p, pushPendingAnon] using hx)).imp id hsb_b.mpr,
        fun u w hu => ?_,
        fun A hA => (h3 A (by simpa [Ω_p, pushPendingAnon] using hA)).imp id hsb_b.mpr,
        h4.imp id hsb_b.mpr⟩,
        ⟨fun ℓ_v hv hl => by rw [hsum_sym_eq ℓ_v]; exact (ha1 ℓ_v hv hl).imp id hsb_b.mpr,
         fun ℓ_v hv hl => by rw [hres0 ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u = u_new
      · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; exact Or.inl h0_sb
      · exact (h2 u w (by simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu)).imp id hsb_b.mpr
  unfold CharonStateInterpBody
  iintro ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hext' : extHook Ω_p wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab Ω Ω_p wit.L wit.L wit.S wit.S wit.slotRes wit.slotRes wit.U wit.U
      wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      (by simp [Ω_p, pushPendingAnon])
      (fun ℓ ty hst => ⟨by simpa [Ω_p, pushPendingAnon, SymState.getStaticLoan?] using hst, rfl⟩)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hext0
  have hmap_led : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L Γ' wit.Γ_symB wit.S γt Ω_p
        wit.F_loc F_anon' wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := (hhost_eq e.ℓ_root).mpr e.hosted
      hL := e.hL, hS := e.hS
      hsum := by rw [hsum_phys_eq e.ℓ_phys]; exact e.hsum
      hshadow := (hsh_eq e.ℓ_root e.ℓ_phys).mpr e.hshadow
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' =>
        (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt
          (fun _ _ => rfl)
          (fun σ hs => (hΓ_agree σ ((os_localLedgerEntry_snap_syms_in_state e).1 σ hs)).symm)
          (fun _ _ => rfl)
          (fun σ₀ e₀ _ hg => ⟨fun _ _ => rfl, fun σ' hs' => (hΓ_sb_agree σ₀ e₀ σ' hg hs').symm, fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).1 }
  obtain ⟨led', hled_i, hsnap_eq, hled_src⟩ := os_localLedger_transport_full wit.ledger hmap_led
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_eq ℓ).mp h) (fun _ _ => rfl)
  obtain ⟨absLed', habs_i, habs_src⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω_p)
    (F_loc₂ := wit.F_loc) (F_anon₂ := F_anon') (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A, hA, sn, hs⟩ => ⟨A, by simpa [Ω_p, pushPendingAnon] using hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A₀, hA₀, hid₀, sn₀, hs₀⟩ := e.hosted; ⟨A₀, by simpa [Ω_p, pushPendingAnon] using hA₀, hid₀, sn₀, hs₀⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (by simpa [Ω_p, pushPendingAnon] using hA) hid hcan q hq)
    (fun e _ => congrArg (· + _) (hsum_sym_eq e.ℓ_root))
  have hstat_view : Ω_p.crateStaticView sc.sglobSig = Ω.crateStaticView sc.sglobSig := by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, Ω_p, pushPendingAnon]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_p.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries
      nodupLoans := wit.statRes.nodupLoans
      staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [hstat_view] using wit.statRes.inView x hx
      covers := fun ℓ τ hst => wit.statRes.covers ℓ τ (by simpa [hstat_view] using hst) }
  obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω_p)
    (fun ℓ symTy hst _ => by simpa [Ω_p, pushPendingAnon, SymState.getStaticLoan?] using hst)
    (fun _ _ _ => rfl)
    (fun _ d _ => d.hpin)
    (fun p d _ => by rw [hstat_agree p.1 p.2]; exact d.hstat)
  have hinj' : ExtRootLoanMapInj sc.ext Ω_p sc.sglob wit.L :=
    hinj0.mono
      (fun _ _ _ hst => by simpa [Ω_p, pushPendingAnon, SymState.getStaticLoan?] using hst)
      (fun ℓ hr => by
        rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
        · exact Or.inl ((hhost_eq ℓ).mp h1)
        · exact Or.inr (Or.inl ⟨eg, heg, rfl, by simpa [Ω_p, pushPendingAnon, SymState.getStaticLoan?] using hst⟩)
        · exact Or.inr (Or.inr (Or.inl ((hmut_eq ℓ).mp h3)))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu, w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by simpa [Ω_p, pushPendingAnon] using hxw, hb⟩)))
          · by_cases hu_eq : hu = u_new
            · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              rw [SymVal.hasBorrows_of_containsBorrowMut hb] at hnb; cases hnb
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu, w, by
                simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using huw, hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by simpa [Ω_p, pushPendingAnon] using hA, e, he, hb⟩)))))
      (fun ℓ hns => by
        rcases hns with h1 | h3 | h4
        · exact Or.inl ((hhost_eq ℓ).mp h1)
        · exact Or.inr (Or.inl ((hmut_eq ℓ).mp h3))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu, w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by simpa [Ω_p, pushPendingAnon] using hxw, hb⟩))
          · by_cases hu_eq : hu = u_new
            · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              rw [SymVal.hasBorrows_of_containsBorrowMut hb] at hnb; cases hnb
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu, w, by
                simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using huw, hb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by simpa [Ω_p, pushPendingAnon] using hA, e, he, hb⟩))))
      (fun ℓ h => (hhost_eq ℓ).mp h)
      (fun ℓ ⟨A, hA, sn, hsn⟩ => ⟨A, by simpa [Ω_p, pushPendingAnon] using hA, sn, hsn⟩)
  have hwire' : CharonWireCoherent Ω_p env'.innerOrigin wit.ectx := by
    rw [hvals_agree.2.2]
    exact CharonWireCoherent_of_abs_eq (by simp [Ω_p, pushPendingAnon]) hwire0
  have hpin_all' : AllShrRefLoansPinned Ω_p wit.Γ_symB wit.S wit.L (led'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ hc => hpin0.1 x v (by simpa [Ω_p, pushPendingAnon] using hx) ℓ hc,
      fun u v hu ℓ hc => ?_,
      fun A hA => hpin0.2.2.1 A (by simpa [Ω_p, pushPendingAnon] using hA),
      hpin0.2.2.2.1,
      hsnap_eq ▸ hpin0.2.2.2.2⟩
    by_cases hu_eq : u = u_new
    · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
      rcases hc with hc | hc
      · exact absurd (SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hc)) (by rw [hnl]; decide)
      · exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
    · exact hpin0.2.1 u v (by simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu) ℓ hc
  have hloans_sub : ∀ ℓ, ℓ ∈ Ω_p.allLoans → ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v, hx, hl⟩ | ⟨u, v, hu, hl⟩ | ⟨A, hA, hl⟩
    · exact Or.inl ⟨x, v, by simpa [Ω_p, pushPendingAnon] using hx, hl⟩
    · by_cases hu_eq : u = u_new
      · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
        rw [SymVal.hasLoans_of_containsLoan hl] at hnl; cases hnl
      · exact Or.inr (Or.inl ⟨u, v, by simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hl⟩)
    · exact Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnon] using hA, hl⟩)
  have hmut_rev : ∀ ℓ e len, Ω_p.hasLoanMutAt ℓ e len = true → Ω.hasLoanMutAt ℓ e len = true := by
    intro ℓ e len hm
    obtain ⟨h_l, hr_l⟩ := hasLoanMutAt_implies_read? hm
    cases h_l with
    | localHole x C =>
      exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.localHole x C))
        (by simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr_l)
    | anonHole u C =>
      by_cases hu_eq : u = u_new
      · subst hu_eq; simp only [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_l
        have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanMut ℓ (.array e len))).mp hr_l ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ (.array e len))
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl; cases hnl
      · exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.anonHole u C))
          (by simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_l)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_p :=
    ⟨fun ℓ e₁ e₂ len ⟨h1, ℓ_a, e_a, l_a, h2, h3⟩ =>
        huns0.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ h1, ℓ_a, e_a, l_a, hmut_rev ℓ_a e_a l_a h2, h3⟩,
     fun ℓ_a e_a l_a h1 hU A hA =>
        huns0.2.1 ℓ_a e_a l_a (hmut_rev ℓ_a e_a l_a h1) hU A (by simpa [Ω_p, pushPendingAnon] using hA),
     fun ℓ e_a l_a n h1 => huns0.2.2.1 ℓ e_a l_a n (hmut_rev ℓ e_a l_a h1),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns0.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_rev ℓ₁ e₁ l₁ h1) (hmut_rev ℓ₂ e₂ l₂ h2)⟩
  have hqret' : ∀ e ∈ led'.entries, e.q_ret.isSome = true := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact hret0 e₀ he₀
  have hlocSide' : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    hls0.transport_ledger fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := hled_src e he
      exact ⟨e₀, he₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_src e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := has0.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) has0.2
  have hff' : CallShrWandsBag.fAbsFreeCoherent Ω_p wit.F_abs wit.F_abs_free wit.callShrBag := by
    simpa [CallShrWandsBag.fAbsFreeCoherent, Ω_p, pushPendingAnon] using hff0
  have hbp_none : ∀ u, (Ω.getAnon? u).isSome → anonTy'? u = wit.anonTy? u ∧
      anonApp'? u = wit.anonApp? u ∧ llbcAnon' u = wit.llbcAnon u ∧ F_anon' u = wit.F_anon u := by
    intro u hu; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hu
    have hne := hne_u u w hw
    simp [anonTy'?, anonApp'?, llbcAnon', F_anon', hne]
  have halive_p : Ω_p.boxDerefPtrsAlive := by
    obtain ⟨halive0, _⟩ := hwf0.partialWF.boxDerefPtrsAlive?
    rw [SymState.boxDerefPtrsAlive]
    intro bp hmem
    have hmem0 : bp ∈ Ω.allBoxDerefPtrPlaces := by
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, v, hx, hbp⟩ | ⟨u, v, hu, hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, v, by simpa [Ω_p, pushPendingAnon] using hx, hbp⟩)
      · by_cases hu_eq : u = u_new
        · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
          simp [List.isEmpty_iff] at hnoBoxP; rw [hnoBoxP] at hbp; cases hbp
        · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u, v, by
            simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hbp⟩)
    obtain ⟨hb, inner, hr_bp, hrd⟩ := halive0 bp hmem0
    have hres_p : ResolvePlace Ω_p bp hb := by
      clear hrd hmem0 hmem
      induction hr_bp with
      | loc hx => exact .loc (by simpa [Ω_p, pushPendingAnon] using hx)
      | fieldTuple _ hr hf ih => exact .fieldTuple ih (hread_tgt _ _ hr) hf
      | fieldVariant _ hr hf ih => exact .fieldVariant ih (hread_tgt _ _ hr) hf
      | indexArray _ hr hi ih => exact .indexArray ih (hread_tgt _ _ hr) hi
      | indexSlice _ hr hi ih => exact .indexSlice ih (hread_tgt _ _ hr) hi
      | derefMut _ hr ih => exact .derefMut ih (hread_tgt _ _ hr)
      | derefBox _ hr ih => exact .derefBox ih (hread_tgt _ _ hr)
      | derefBoxPtr _ hr _ hrb ih1 ih2 => exact .derefBoxPtr ih1 (hread_tgt _ _ hr) ih2 (hread_tgt _ _ hrb)
    exact ⟨hb, inner, hres_p, hread_tgt hb (.box inner) hrd⟩
  have hbdp_p : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon' Ω_p := by
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive_p ?_ ?_ $$ Hbdp
    · intro bp hmem
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, v, hx, hbp⟩ | ⟨u, v, hu, hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, v, by simpa [Ω_p, pushPendingAnon] using hx, hbp⟩)
      · by_cases hu_eq : u = u_new
        · subst hu_eq; simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
          simp [List.isEmpty_iff] at hnoBoxP; rw [hnoBoxP] at hbp; cases hbp
        · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u, v, by
            simpa [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hbp⟩)
    · intro bp hb inner p_heap inner_v _ hres hr hll hraw
      have hres_p : ResolvePlace Ω_p bp hb := by
        induction hres with
        | loc hx => exact .loc (by simpa [Ω_p, pushPendingAnon] using hx)
        | fieldTuple _ hr' hf ih => exact .fieldTuple ih (hread_tgt _ _ hr') hf
        | fieldVariant _ hr' hf ih => exact .fieldVariant ih (hread_tgt _ _ hr') hf
        | indexArray _ hr' hi ih => exact .indexArray ih (hread_tgt _ _ hr') hi
        | indexSlice _ hr' hi ih => exact .indexSlice ih (hread_tgt _ _ hr') hi
        | derefMut _ hr' ih => exact .derefMut ih (hread_tgt _ _ hr')
        | derefBox _ hr' ih => exact .derefBox ih (hread_tgt _ _ hr')
        | derefBoxPtr _ hr' _ hrb ih1 ih2 => exact .derefBoxPtr ih1 (hread_tgt _ _ hr') ih2 (hread_tgt _ _ hrb)
      have hll_p : holeLLBCVal? wit.llbcLoc llbcAnon' hb = some (.box p_heap inner_v) := by
        cases hb with
        | localHole x C => exact hll
        | anonHole u C =>
          simp only [SymHole.read?] at hr
          cases hu : Ω.getAnon? u <;> simp [hu] at hr
          simpa [holeLLBCVal?, llbcAnon', hne_u u _ hu] using hll
      have hraw_p : ∀ h_src it, h_src.read? Ω_p = some (.boxDerefPtr bp it) →
          holeLLBCVal? wit.llbcLoc llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
        intro h_src it hr_s
        cases h_src with
        | localHole x C => exact hraw (.localHole x C) it (by simpa [SymHole.read?, Ω_p, pushPendingAnon] using hr_s)
        | anonHole u C =>
          by_cases hu_eq : u = u_new
          · subst hu_eq; simp [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_s
            have hex := (SymValCtx.extract?_eq_some_iff C v_new (.boxDerefPtr bp it)).mp hr_s
            have hbp_in : bp ∈ boxDerefPtrPlacesInVal v_new :=
              hex ▸ boxDerefPtrPlacesInVal_plug C (.boxDerefPtr bp it)
            simp [List.isEmpty_iff] at hnoBoxP; rw [hnoBoxP] at hbp_in; cases hbp_in
          · have hr0 : (SymHole.anonHole u C).read? Ω = some (.boxDerefPtr bp it) := by
              simpa [SymHole.read?, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_s
            simpa [holeLLBCVal?, llbcAnon', hu_eq] using hraw (.anonHole u C) it hr0
      refine ⟨inner, inner_v, hres_p, hread_tgt hb (.box inner) hr, hll_p, hraw_p,
        (fun _ _ _ => FramePreservesLocal_refl _ _), fun u C hhb => ?_⟩
      subst hhb; simp only [SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp [hu] at hr
      simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u _ hu)]
  have hmem_sb_sym : ∀ {σ₀} {Ω₀ : SymState}, σ₀ ∈ Ω₀.allSymBs → σ₀ ∈ Ω₀.allSyms := by
    intro σ₀ Ω₀ hmem
    apply (mem_allSyms_iff_containsSym Ω₀ σ₀).mpr
    have hc : Ω₀.containsSymB σ₀ := by
      simp only [SymState.allSymBs, List.mem_append, List.mem_flatMap] at hmem
      rcases hmem with (⟨⟨x, sl⟩, hm, hs⟩ | ⟨⟨u, v⟩, hm, hs⟩) | ⟨A, hm, hs⟩
      · cases sl with | dead _ => simp at hs | live v =>
          exact Or.inl ⟨x, v, (Ω₀.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, (mem_symBsInVal_iff σ₀ v).mp hs⟩
      · exact Or.inr (Or.inl ⟨u, v, (Ω₀.getAnon?_eq_some_iff_mem_toList u v).mpr hm, (mem_symBsInVal_iff σ₀ v).mp hs⟩)
      · exact Or.inr (Or.inr ⟨A, hm, by
          simp only [List.mem_flatMap] at hs; rcases hs with ⟨e, he, hse⟩
          cases e <;> simp [symBsInVal] at hse
          · exact ⟨_, he, (mem_symBsInVal_iff σ₀ _).mp hse⟩
          · exact ⟨_, he, (mem_symBsInVal_iff σ₀ _).mp hse⟩⟩)
    rcases hc with ⟨x, v, hx, hb⟩ | ⟨u, v, hu, hb⟩ | ⟨A, hA, e, he, hb⟩
    · exact Or.inl ⟨x, v, hx, SymVal.containsSym_of_containsSymB hb⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsSym_of_containsSymB hb⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
        cases e <;> simp [AbsProjEntry.containsSym] at hb ⊢ <;> exact SymVal.containsSym_of_containsSymB hb⟩⟩)
  let wit' : CharonStateWit sc γt Ω_p env' :=
    { L := wit.L, Γ := Γ', Γ_symB := wit.Γ_symB, vals_symB := vals_symB', S := wit.S
      anonTy? := anonTy'?, anonApp? := anonApp'?, F_loc := wit.F_loc, F_anon := F_anon'
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iexists wit'
  isplitr
  · ipureintro; refine ⟨rfl, rfl, rfl, rfl, by simp [anonTy'?], by simp [anonApp'?], by simp [llbcAnon'],
      by simp [F_anon'], fun u hu => by simp [anonTy'?, anonApp'?, llbcAnon', F_anon', hu]⟩
  unfold CharonStateInterpBodyPending
  isplitr; · ipureintro; exact hwf_next
  isplitr; · ipureintro; exact hcoh' hwf0 hcoh0
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro; exact ⟨hwire', hpin_all', huns', hsb' hsb0, hqret', hlocSide', habsSide', hbf0, hff', hext'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · change OwnLocalSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF} _
    iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω
      (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun x s hx σ hs => (hΓ_agree σ ((mem_allSyms_iff_containsSym Ω σ).mpr
        (Or.inl ⟨x, _, hx, by cases s <;> simp [LocalSlot.containsSym] at hs; exact hs⟩))).symm)
      (fun _ _ _ _ _ => rfl)
      (fun _ _ _ σ₀ e₀ _ hg => ⟨fun _ _ => rfl, fun σ' hs' => (hΓ_sb_agree σ₀ e₀ σ' hg hs').symm, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
    iexact Hloc
  isplitl [Han]
  · have hll_an : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω := by
      unfold OwnAnonSlots
      refine BigSepL.bigSepL_mono fun _ ⟨u, v⟩ hm => ?_
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
      rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
        (llbcAnon₂ := llbcAnon') (fun w hw => by subst hw; exact (hbp_none u (by simp [hu])).2.2.1.symm) u v]
      exact .rfl
    ihave Han_ll := hll_an $$ Han
    iapply (OwnAnonSlots_congr_ctx sc.env γt llbcAnon' Ω
      (fun u hu => (hbp_none u hu).1.symm)
      (fun _ _ _ _ _ => rfl)
      (fun u v hu σ hs => (hΓ_agree σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))).symm)
      (fun _ _ _ _ _ => rfl)
      (fun _ _ _ σ₀ e₀ _ hg => ⟨fun _ _ => rfl, fun σ' hs' => (hΓ_sb_agree σ₀ e₀ σ' hg hs').symm, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ => rfl)
      (fun u hu p ℓ => by rw [(hbp_none u hu).2.2.2])).1
    iexact Han_ll
  isplitl [Hpoly]
  · iapply (OwnAnonPolyVals_congr_ctx sc.env γt Ω
      (fun u v hu => (hbp_none u (by simp [hu])).1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.2.1.symm)).1
    iexact Hpoly
  isplitl [HanonMut]
  · ihave HanMut1 := (AnonMutPayloads_congr_ctx sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.placePin Ω env
      (fun u v hu => (hbp_none u (by simp [hu])).1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.2.1.symm)).1 $$ HanonMut
    iapply (AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig anonTy'?
      (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
      (fun w τ_in a_in hsub _ _ hev => ers_inst_evalSymVal_congr_anons_stat (· ∈ Ω.allSyms)
        (fun _ h => h) rfl rfl (fun _ => rfl)
        (fun _ _ _ h => h) (fun _ _ _ _ hr => hr) hvals_agree.1 (fun _ _ => hstat_agree _ _) hsub hev)
      (fun s hs τ₀ => hvals_agree.1 s hs τ₀)
      (fun σ₀ hsb₀ τ_b a_b hg => by rw [hvals_agree.1 σ₀ (hmem_sb_sym hsb₀) τ_b] at hg; exact hg)
      (fun _ _ _ _ _ _ => by rw [hvals_agree.2.2]; exact .rfl) rfl anonApp'? llbcAnon').1
    iexact HanMut1
  isplitr; · iexact hbdp_p
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag
    iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env' := by
      iintro Hl
      have hdag_g : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env ⊢@{IProp GF}
          InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt
            wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env' := by
        unfold InterpAbsDag; iintro ⟨%hh, Hl'⟩
        isplitr; · ipureintro; exact hh
        iapply (dag_bigSepL_congr fun _ _ => OwnAbsDagEntry_congr_back (ectx := wit.ectx) rfl)
        iexact Hl'
      iapply hdag_g
      iapply (InterpAbsDag_congr_ctx wit.Γ Γ' wit.Γ_symB wit.Γ_symB wit.S wit.S
        (fun _ _ => rfl) hsr_d)
      unfold InterpAbsDag; isplitr
      · ipureintro; exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      · iexact Hl
    ihave Hd' := hdag_repack $$ HdagL
    irevert Hd'; unfold InterpAbsDag; iintro ⟨%hh, Hl'⟩
    have habs_p : Ω_p.abs = Ω.abs := rfl
    isplitr
    · ipureintro
      exact ⟨habs_p ▸ hh.1, habs_p ▸ hh.2.1, habs_p ▸ hh.2.2.1,
        by simpa [ProjSlotTyCoherent, habs_p] using hh.2.2.2.1,
        ⟨fun A hA ℓ ty hm hres => hh.2.2.2.2.1.1 A (habs_p ▸ hA) ℓ ty hm hres |>.imp id
           (fun ⟨ℓ', h1, h2⟩ => ⟨ℓ', h1, fun ht => let ⟨l0, b0⟩ := h2 ht; ⟨l0, b0⟩⟩),
         fun A hA => hh.2.2.2.2.1.2 A (habs_p ▸ hA)⟩,
        hh.2.2.2.2.2.1.mono_active hloans_sub,
        by simpa [SymState.AbsIdFresh, habs_p] using hh.2.2.2.2.2.2.1,
        fun ℓ hl => hh.2.2.2.2.2.2.2.1 ℓ (hloans_sub ℓ hl),
        fun A hA => hh.2.2.2.2.2.2.2.2.1 A (habs_p ▸ hA),
        fun A hA => hh.2.2.2.2.2.2.2.2.2 A (habs_p ▸ hA)⟩
    · rw [habs_p]; iexact Hl'
  isplitl [HshrDag]
  · ihave Hshr' := (InterpAbsShrDagEager_congr_ctx wit.Γ Γ' wit.Γ_symB_free wit.Γ_symB_free wit.S wit.S
      (fun _ _ => rfl)
      (fun A hA e he σ hs =>
        (hΓ_agree σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)))).symm)
      (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ σ₀ e₀ _ hgBf =>
        have hgB : wit.Γ_symB.get? σ₀ = some e₀ :=
          (hbf0.2.2 σ₀).1 (fun _ hs => by rw [hbf0.1] at hs; cases hs) ▸ hgBf
        ⟨fun _ _ => rfl, fun σ' hs' => (hΓ_sb_agree σ₀ e₀ σ' hgB hs').symm, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ _ => rfl)).1 $$ HshrDag
    irevert Hshr'; unfold InterpAbsShrDagEager; iintro H'; iexact H'
  isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hled_i; iexact Hled
  isplitl [HabsLed]; · iapply habs_i; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdync; iexact Hdyn
  iframe Hcomp Hlb Hret

private theorem ers_inst_findSome?_eq_some_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some y => simp only [hx, Option.some.injEq] at h; subst h; exact ⟨x, .head _, hx⟩
    | none => simp only [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

private theorem ers_inst_findSome?_eq_none_iff {α β : Type} {xs : List α} {f : α → Option β} :
    xs.findSome? f = none ↔ ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons, List.mem_cons]
    cases hx : f x with
    | some y => simp [hx]
    | none =>
      simp only [hx, ih]
      exact ⟨fun h a ha => ha.elim (fun hax => hax ▸ hx) (h a), fun h a ha => h a (.inr ha)⟩

private theorem ers_inst_list_findSome?_of_perm_unique {α β : Type} {xs ys : List α}
    (hp : xs.Perm ys) (f : α → Option β)
    (huniq : ∀ a b, a ∈ xs → b ∈ xs → (f a).isSome → (f b).isSome → f a = f b) :
    xs.findSome? f = ys.findSome? f := by
  cases hx : xs.findSome? f with
  | some b =>
    obtain ⟨a, ha, hfa⟩ := ers_inst_findSome?_eq_some_mem hx
    have ha_y := hp.mem_iff.mp ha
    cases hy : ys.findSome? f with
    | none =>
      have hn := ers_inst_findSome?_eq_none_iff.mp hy a ha_y
      rw [hn] at hfa; cases hfa
    | some b' =>
      obtain ⟨a', ha', hfa'⟩ := ers_inst_findSome?_eq_some_mem hy
      have ha'_x := hp.mem_iff.mpr ha'
      have heq := huniq a a' ha ha'_x (by simp [hfa]) (by simp [hfa'])
      rw [hfa, hfa', Option.some.injEq] at heq; rw [heq]
  | none =>
    symm; apply ers_inst_findSome?_eq_none_iff.mpr
    intro a ha; exact ers_inst_findSome?_eq_none_iff.mp hx a (hp.mem_iff.mpr ha)

private theorem ers_inst_findLoanShrInVal?_none_of_not_containsLoanShr {ℓ : LLBC.Loan} {v : SymVal}
    (hnl : v.hasLoans = false) : findLoanShrInVal? ℓ v = none := by
  by_contra hne
  cases hc : findLoanShrInVal? ℓ v with
  | none => exact hne hc
  | some C =>
    obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ v C hc
    have hc_shr : v.containsLoanShr ℓ = true := by
      rw [← hex]; exact SymVal.containsLoanShr_plug_self C (.loanShr ℓ snap)
    rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hc_shr)] at hnl; cases hnl

private theorem ers_inst_findLoanShr?_pushPendingAnon_eq
    {Ω : SymState} {v : SymVal}
    (huniq : Ω.UniqueLoanDefs)
    (hnl : v.hasLoans = false) (ℓ : LLBC.Loan) :
    findLoanShr? (pushPendingAnon Ω v) ℓ = findLoanShr? Ω ℓ := by
  let u_new := Ω.freshAnon
  let Ω_p := pushPendingAnon Ω v
  have hfr_none : Ω.getAnon? u_new = none := by
    have hfr := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using hfr
  have hperm_an : Ω_p.anons.toList.Perm ((u_new, v) :: Ω.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω.anons v hfr_none
  have huniq_an : ∀ a b : LLBC.Unnamed × SymVal, a ∈ Ω_p.anons.toList → b ∈ Ω_p.anons.toList →
      (match Ω_p.getAnon? a.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole a.1 C)) | none => none).isSome →
      (match Ω_p.getAnon? b.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole b.1 C)) | none => none).isSome →
      (match Ω_p.getAnon? a.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole a.1 C)) | none => none) =
      (match Ω_p.getAnon? b.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole b.1 C)) | none => none) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ha hb h1 h2
    have hmem_of : ∀ {u₀ : LLBC.Unnamed},
        (match Ω_p.getAnon? u₀ with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole u₀ C)) | none => none).isSome →
        u₀ ≠ u_new ∧ ∃ w₀ C₀, Ω.getAnon? u₀ = some w₀ ∧ C₀.extract? w₀ = some (.loanShr ℓ _) := by
      intro u₀ hs
      by_cases hu : u₀ = u_new
      · subst hu
        simp only [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self,
          ers_inst_findLoanShrInVal?_none_of_not_containsLoanShr hnl, Option.map_none] at hs
        cases hs
      · have hg : Ω_p.getAnon? u₀ = Ω.getAnon? u₀ := by
          simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu]
        rw [hg] at hs
        cases ho : Ω.getAnon? u₀ with
        | none => rw [ho] at hs; cases hs
        | some w₀ =>
          rw [ho] at hs
          cases hf : findLoanShrInVal? ℓ w₀ with
          | none => simp [hf] at hs
          | some C₀ =>
            obtain ⟨sn₀, hex⟩ := findLoanShrInVal?_sound ℓ w₀ C₀ hf
            exact ⟨hu, w₀, C₀, ho, by rw [← hex]; exact SymValCtx.extract?_plug _ _⟩
    obtain ⟨_, w₁, C₁, hw1, hc1⟩ := hmem_of h1
    obtain ⟨_, w₂, C₂, hw2, hc2⟩ := hmem_of h2
    have heq_u : u₁ = u₂ := by
      by_contra hne12
      have hsub1 : w₁.containsLoanShr ℓ = true := by
        rw [(SymValCtx.extract?_eq_some_iff C₁ w₁ _).mp hc1]; exact SymVal.containsLoanShr_plug_self _ _
      have hsub2 : w₂.containsLoanShr ℓ = true := by
        rw [(SymValCtx.extract?_eq_some_iff C₂ w₂ _).mp hc2]; exact SymVal.containsLoanShr_plug_self _ _
      have hcnt1 : 1 ≤ (shrLoansInVal w₁).count ℓ :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w₁).mp hsub1))
      have hcnt2 : 1 ≤ (shrLoansInVal w₂).count ℓ :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w₂).mp hsub2))
      have hp_an := osf_extTreeMap_erase_cons_perm Ω.anons hw1
      have hw2' : (Ω.eraseAnon u₁).getAnon? u₂ = some w₂ := by
        simpa [SymState.eraseAnon, SymState.getAnon?, Std.ExtTreeMap.getElem?_erase,
          Std.LawfulEqCmp.compare_eq_iff_eq, hne12] using hw2
      have hm2 : (u₂, w₂) ∈ (Ω.anons.erase u₁).toList :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw2'
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm2
      have hcnt_an : 2 ≤ (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ := by
        have hperm_flat : (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).Perm
            (shrLoansInVal w₁ ++ (pre ++ (u₂, w₂) :: post).flatMap (fun p => shrLoansInVal p.2)) := by
          rw [← hsplit]; simpa using (hp_an.flatMap fun p => shrLoansInVal p.2)
        rw [hperm_flat.count_eq]
        simp only [List.count_append, List.flatMap_append, List.flatMap_cons, List.count_append]
        omega
      have hcnt_all : 2 ≤ Ω.allLoanDefs.count ℓ := by
        have hle : (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ ≤ Ω.allLoanDefs.count ℓ := by
          simp [SymState.allLoanDefs, SymState.allShrLoans, List.count_append]; omega
        omega
      have hu_le := (List.nodup_iff_count_le_one.mp huniq) ℓ
      omega
    subst heq_u; rfl
  have han_eq : Ω_p.anons.toList.findSome? (fun p =>
      match Ω_p.getAnon? p.1 with
      | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
      | none => none) =
      Ω.anons.toList.findSome? (fun p =>
      match Ω.getAnon? p.1 with
      | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
      | none => none) := by
    rw [ers_inst_list_findSome?_of_perm_unique hperm_an _ huniq_an]
    simp only [List.findSome?_cons, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self,
      ers_inst_findLoanShrInVal?_none_of_not_containsLoanShr hnl, Option.map_none]
    have hcongr : ∀ (xs : List (LLBC.Unnamed × SymVal)),
        (∀ p ∈ xs, p.1 ≠ u_new) →
        xs.findSome? (fun p =>
          match Ω_p.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
          | none => none) =
        xs.findSome? (fun p =>
          match Ω.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
          | none => none) := by
      intro xs hne; induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := hne x (.head _)
        simp only [List.findSome?_cons, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hx,
          ih (fun p hp => hne p (.tail _ hp))]
    exact hcongr Ω.anons.toList fun p hp => by
      have hm := (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp
      intro heq; subst heq; rw [hfr_none] at hm; cases hm
  unfold findLoanShr?
  simp only [Ω_p, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.getLocal?,
    SymState.findAbs?, SymState.getStaticLoan?] at *
  rw [han_eq]

private theorem ers_inst_drop_last_plain_bodyPending
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} {vs : List SymVal} {v_tail : SymVal} {env : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt (pushPendingAnons Ω (vs ++ [v_tail])) env)
    (extHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extHook)
    (hnl : v_tail.hasLoans = false) (hnb : v_tail.hasBorrows = false) :
    CharonStateInterpBodyPending sc γt γf fr Ω (vs ++ [v_tail]) env wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω vs) env,
        CharonStateInterpBodyPending sc γt γf fr Ω vs env wit' extHook := by
  let Ω_p1 := pushPendingAnons Ω vs
  let Ω_p2 := pushPendingAnons Ω (vs ++ [v_tail])
  have hsplit_eq : Ω_p2 = pushPendingAnon Ω_p1 v_tail := by
    simp [Ω_p2, Ω_p1, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil]
  let u_tail := Ω_p1.freshAnon
  have hfr_none : Ω_p1.getAnon? u_tail = none := by
    have hfr := Ω_p1.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using hfr
  have hne_u : ∀ u v, Ω_p1.getAnon? u = some v → u ≠ u_tail := fun u v hu heq => by
    subst heq; rw [hfr_none] at hu; cases hu
  obtain ⟨_, hnoSB, _, _, _, _, _⟩ := ers_inst_symVal_noLoans_noBorrows_props hnl hnb
  have hperm_an : Ω_p2.anons.toList.Perm ((u_tail, v_tail) :: Ω_p1.anons.toList) := by
    rw [hsplit_eq]; exact osf_extTreeMap_insert_none_perm Ω_p1.anons v_tail hfr_none
  have hread_fwd : ∀ (h : SymHole) w, h.read? Ω_p1 = some w → h.read? Ω_p2 = some w := by
    intro h w hr; rw [hsplit_eq]
    cases h with
    | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
    | anonHole u C =>
      have hne : u ≠ u_tail := fun heq => by subst heq; simp [SymHole.read?, hfr_none] at hr
      simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr
  have hhost_eq : ∀ ℓ_r, SymHoleHostedLoanShr Ω_p2 ℓ_r ↔ SymHoleHostedLoanShr Ω_p1 ℓ_r := by
    intro ℓ_r; constructor
    · rintro ⟨h, hr⟩; rw [hsplit_eq] at hr
      cases h with
      | localHole x C => exact ⟨.localHole x C, by simpa [SymHole.read?, pushPendingAnon] using hr⟩
      | anonHole u C =>
        by_cases hu : u = u_tail
        · subst hu; simp only [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C v_tail (.loanShr ℓ_r _)).mp hr ▸
            SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r _)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl; cases hnl
        · exact ⟨.anonHole u C, by simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr⟩
    · rintro ⟨h, hr⟩; exact ⟨h, hread_fwd h _ hr⟩
  have hmut_eq : ∀ ℓ_r, SymHoleHostedLoanMut Ω_p2 ℓ_r ↔ SymHoleHostedLoanMut Ω_p1 ℓ_r := by
    intro ℓ_r; constructor
    · rintro ⟨h, t_m, hr⟩; rw [hsplit_eq] at hr
      cases h with
      | localHole x C => exact ⟨.localHole x C, t_m, by simpa [SymHole.read?, pushPendingAnon] using hr⟩
      | anonHole u C =>
        by_cases hu : u = u_tail
        · subst hu; simp only [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C v_tail (.loanMut ℓ_r t_m)).mp hr ▸
            SymVal.containsLoanMut_plug_self C (.loanMut ℓ_r t_m)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl; cases hnl
        · exact ⟨.anonHole u C, t_m, by simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr⟩
    · rintro ⟨h, t_m, hr⟩; exact ⟨h, t_m, hread_fwd h _ hr⟩
  have hsum_phys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn krate Ω_p2 wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys wit.S.ownsSnapFn krate Ω_p1 wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    intro ℓ_p
    have hp1 := (hperm_an.map fun (u, v) =>
        valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u) ℓ_p v +
          valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v).sum_eq
    have h0_1 : valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u_tail) ℓ_p v_tail = 0 := by
      apply valShrFracSum_eq_zero_of_not_containsBorrowShrRes; intro ℓ' hc
      rcases hc with hc | hc
      · exact absurd (SymVal.hasBorrows_of_containsBorrowShr hc) (by rw [hnb]; decide)
      · exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
    have h0_2 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_tail = 0 :=
      valSymBShrFracSum_eq_zero_of_hasNoSymB wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p hnoSB
    have hloc_p : Ω_p2.locals = Ω_p1.locals := by simp [hsplit_eq, pushPendingAnon]
    have habs_p : Ω_p2.abs = Ω_p1.abs := by simp [hsplit_eq, pushPendingAnon]
    unfold stateShrFracSumPhys; rw [hloc_p, habs_p, hp1, List.map_cons, List.sum_cons, h0_1, h0_2, Rat.zero_add, Rat.zero_add]
  have hsum_sym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) krate Ω_p2 wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) krate Ω_p1 wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := by
    intro ℓ_r
    have hp1 := (hperm_an.map fun (u, v) =>
        valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v).sum_eq
    have h0_1 : valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u_tail) ℓ_r v_tail = 0 := by
      apply valShrFracSum_eq_zero_of_not_containsBorrowShrRes; intro ℓ' hc
      rcases hc with hc | hc
      · exact absurd (SymVal.hasBorrows_of_containsBorrowShr hc) (by rw [hnb]; decide)
      · exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
    have h0_2 : valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v_tail = 0 :=
      valSymBShrFracSum_eq_zero_of_hasNoSymB _ wit.Γ_symB id ℓ_r hnoSB
    have hloc_p : Ω_p2.locals = Ω_p1.locals := by simp [hsplit_eq, pushPendingAnon]
    have habs_p : Ω_p2.abs = Ω_p1.abs := by simp [hsplit_eq, pushPendingAnon]
    unfold stateShrFracSumSym stateShrFracSumPhys
    rw [hloc_p, habs_p, hp1, List.map_cons, List.sum_cons, h0_1, h0_2, Rat.zero_add, Rat.zero_add]
  have hsh_eq : ∀ ℓ_r ℓ_p,
      RootShrShadowed krate wit.S.ownsSnapFn Ω_p2 wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms ↔
      RootShrShadowed krate wit.S.ownsSnapFn Ω_p1 wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p
    have hsb_b : SymStateContainsBorrowShr Ω_p2 ℓ_r ↔ SymStateContainsBorrowShr Ω_p1 ℓ_r := by
      constructor
      · rintro (⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩)
        · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hc⟩
        · by_cases hu_eq : u = u_tail
          · subst hu_eq; simp [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            exact absurd (SymVal.hasBorrows_of_containsBorrowShr hc) (by rw [hnb]; decide)
          · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hc⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hAc⟩)
      · rintro (⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩)
        · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hc⟩
        · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hc⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hAc⟩)
    have hres0 : ∀ ℓ_v,
        stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω_p2 id wit.F_loc wit.F_anon wit.F_abs ℓ_v =
        stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω_p1 id wit.F_loc wit.F_anon wit.F_abs ℓ_v := by
      intro ℓ_v
      have h0_res : valResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u_tail) ℓ_v v_tail = 0 := by
        apply valResOnlyFracSum_eq_zero_of_not_containsBorrowRes
        intro ℓ' hc; exact absurd (SymVal.hasBorrows_of_containsBorrowRes hc) (by rw [hnb]; decide)
      have hp1 := (hperm_an.map fun (u, v) =>
          valResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_v v).sum_eq
      have hloc_p : Ω_p2.locals = Ω_p1.locals := by simp [hsplit_eq, pushPendingAnon]
      have habs_p : Ω_p2.abs = Ω_p1.abs := by simp [hsplit_eq, pushPendingAnon]
      unfold stateResOnlyFracSum; rw [hloc_p, habs_p, hp1, List.map_cons, List.sum_cons, h0_res, Rat.zero_add]
    have h0_sb : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_tail = 0 :=
      valSymBShrFracSum_eq_zero_of_hasNoSymB wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p hnoSB
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, ⟨ha1, ha2⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by simpa [hsplit_eq, pushPendingAnon] using hx)).imp id hsb_b.mp,
        fun u w hu => (h2 u w (by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu)).imp id hsb_b.mp,
        fun A hA => (h3 A (by simpa [hsplit_eq, pushPendingAnon] using hA)).imp id hsb_b.mp,
        h4.imp id hsb_b.mp⟩,
        ⟨fun ℓ_v hv hl => by rw [← hsum_sym_eq ℓ_v]; exact (ha1 ℓ_v hv hl).imp id hsb_b.mp,
         fun ℓ_v hv hl => by rw [← hres0 ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by simpa [hsplit_eq, pushPendingAnon] using hx)).imp id hsb_b.mpr,
        fun u w hu => ?_,
        fun A hA => (h3 A (by simpa [hsplit_eq, pushPendingAnon] using hA)).imp id hsb_b.mpr,
        h4.imp id hsb_b.mpr⟩,
        ⟨fun ℓ_v hv hl => by rw [hsum_sym_eq ℓ_v]; exact (ha1 ℓ_v hv hl).imp id hsb_b.mpr,
         fun ℓ_v hv hl => by rw [hres0 ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u = u_tail
      · subst hu_eq; simp [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; exact Or.inl h0_sb
      · exact (h2 u w (by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu)).imp id hsb_b.mpr
  unfold CharonStateInterpBodyPending
  iintro ⟨%hwf2, %hcoh2, %hinj2, %⟨hwire2, hpin2, huns2, hsb2, hret2, hls2, has2, hbf2, hff2, hext2⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hwf1 : StateWF krate sc.opaqueAdts sc.ext Ω_p1 :=
    ers_inst_stateWF_of_pushPendingAnon_plain (hsplit_eq ▸ hwf2) hnl hnb
  have hfind_eq : ∀ ℓ, findLoanShr? Ω_p2 ℓ = findLoanShr? Ω_p1 ℓ := fun ℓ => by
    rw [hsplit_eq]; exact ers_inst_findLoanShr?_pushPendingAnon_eq hwf1.partialWF.uniqueLoanDefs hnl ℓ
  have hfind_gh_eq : ∀ ℓ, findLoanShr? (Ω_p2.withGhostStaticLoans wit.extShrLoans) ℓ =
      findLoanShr? (Ω_p1.withGhostStaticLoans wit.extShrLoans) ℓ := fun ℓ => by
    have hcomm1 : Ω_p2.withGhostStaticLoans wit.extShrLoans =
        pushPendingAnon (Ω_p1.withGhostStaticLoans wit.extShrLoans) v_tail := by
      simp [hsplit_eq, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
    rw [hcomm1]
    exact ers_inst_findLoanShr?_pushPendingAnon_eq
      (by simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using hwf1.partialWF.uniqueLoanDefs) hnl ℓ
  have hread_bwd_hole : ∀ (h : SymHole) w, h.read? Ω_p2 = some w →
      (∀ u₀ C₀, h = .anonHole u₀ C₀ → u₀ ≠ u_tail) → h.read? Ω_p1 = some w := by
    intro h w hr hne; rw [hsplit_eq] at hr
    cases h with
    | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
    | anonHole u C =>
      simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne u C rfl)] using hr
  have hread_bwd_hole_any : ∀ (t : SymReadTarget), t.isHoleTarget = true → ∀ ℓ sn,
      findLoanShr? Ω_p2 ℓ = some t → t.read? Ω_p2 = some (.loanShr ℓ sn) → t.read? Ω_p1 = some (.loanShr ℓ sn) := by
    intro t ht ℓ sn hf hr
    cases t with
    | symHole sh =>
      refine hread_bwd_hole sh (.loanShr ℓ sn) hr ?_
      intro u₀ C₀ heq; subst heq; rw [hsplit_eq] at hr
      intro hu; subst hu; simp [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
      have hcon := (SymValCtx.extract?_eq_some_iff C₀ v_tail (.loanShr ℓ sn)).mp hr ▸
        SymVal.containsLoanShr_plug_self C₀ (.loanShr ℓ sn)
      rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl; cases hnl
    | absHole aid idx _ =>
      simpa [SymReadTarget.read?, hsplit_eq, pushPendingAnon] using hr
    | staticLoan _ _ _ | global _ _ => cases ht
  have hev_p21 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_p2 env.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_p1 env.vals v τ a := by
    intro v τ a hev
    exact ers_inst_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      (by simp [hsplit_eq, pushPendingAnon]) (by simp [hsplit_eq, pushPendingAnon])
      (fun ℓ => by simp [hsplit_eq, pushPendingAnon])
      (fun ℓ t ht hf => by rw [← hfind_eq ℓ]; exact hf)
      (fun ℓ sh sn hf hr => hread_bwd_hole_any (.symHole sh) rfl ℓ sn hf hr)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial) hev
  have hev_gh_p21 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_p2.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_p1.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := by
    intro v τ a hev
    exact ers_inst_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      (by simp [hsplit_eq, pushPendingAnon, SymState.withGhostStaticLoans])
      (by simp [hsplit_eq, pushPendingAnon, SymState.withGhostStaticLoans])
      (fun ℓ => by simp [hsplit_eq, pushPendingAnon, SymState.withGhostStaticLoans])
      (fun ℓ t ht hf => by rw [← hfind_gh_eq ℓ]; exact hf)
      (fun ℓ sh sn _ hr => by
        rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl (t := .symHole sh)] at hr ⊢
        exact hread_bwd_hole sh (.loanShr ℓ sn) hr (fun u₀ C₀ heq hu => by
          subst heq hu; rw [hsplit_eq] at hr
          simp [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C₀ v_tail (.loanShr ℓ sn)).mp hr ▸
            SymVal.containsLoanShr_plug_self C₀ (.loanShr ℓ sn)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl; cases hnl))
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial) hev
  have hsub_symB : ∀ σ_b, Ω_p1.containsSymB σ_b → Ω_p2.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, e, he, hs⟩
    · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hs⟩
    · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hs⟩)
    · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, e, he, hs⟩)
  have hcoh1 : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_p1 wit.Γ wit.Γ_symB wit.S wit.L env wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun gid entry hg => by
        simpa [StaticGlobalSigValid, hsplit_eq, pushPendingAnon, SymState.getStaticLoan?] using hcoh2.staticSigValid gid entry hg
      staticLoansWf := by simpa [hsplit_eq, pushPendingAnon] using hcoh2.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh2.symCoherent σ τ' ?_
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, hs⟩
        · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hs⟩
        · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hs⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hs⟩)
      symBCoherent := fun σ τ' hc => by
        have hc2 : SymStateContainsEnvSymBTy Ω_p2 σ τ' := by
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, hs⟩
          · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hs⟩
          · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hs⟩)
          · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hs⟩)
        rcases hcoh2.symBCoherent σ τ' hc2 with
          ⟨e, a_l1, heq, hg, heqo, hval, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, heqo, hval, hev_gh_p21 hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev_gh_p21 hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs =>
        hcoh2.symBPlainSymCoherent σ_b e σ τ₀ (hsub_symB σ_b hcB) hg hcs
      symBInnerCoherent := fun σ_b e hcB hg =>
        SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_gh_p21 hev) e.inner e.valSym e.origTy
          (fun _ _ => trivial) (hcoh2.symBInnerCoherent σ_b e (hsub_symB σ_b hcB) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin => by
        obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ := hcoh2.pinCoherent ℓ_root snap H a_hi w u ⟨h, hread_fwd h _ hr⟩ hpin
        exact ⟨τ_s, hres, a_l1, hbr, hev_p21 hev⟩
      sglobCoherent := hcoh2.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc2 : _ := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
          · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hb⟩
          · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hAb⟩)
        rcases hcoh2.shrLoanSnapEval ℓ ty_b τ hc2 heq hcar with
          ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | h2 | h3
        · have hf1 : findLoanShr? Ω_p1 ℓ = some t_loan := by rw [← hfind_eq ℓ]; exact hf
          have hr1 : t_loan.read? Ω_p1 = some (.loanShr ℓ snap) := hread_bwd_hole_any t_loan ht ℓ snap hf hr
          exact Or.inl ⟨t_loan, snap, hf1, ht, hr1, a_snap, hev_p21 hev⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩)
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc2 : _ := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩
          · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hb⟩
          · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hb⟩)
        obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := hcoh2.resLoanSnapEval ℓ ty_b τ hc2 heq hcar
        have hf1 : findLoanShr? Ω_p1 ℓ = some t_loan := by rw [← hfind_eq ℓ]; exact hf
        have hr1 : t_loan.read? Ω_p1 = some (.loanShr ℓ snap) := hread_bwd_hole_any t_loan ht ℓ snap hf hr
        exact ⟨t_loan, snap, hf1, ht, hr1, a_snap, hev_p21 hev⟩ }
  have hmap_led : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_p1
        wit.F_loc wit.F_anon wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := (hhost_eq e.ℓ_root).mp e.hosted
      hL := e.hL, hS := e.hS
      hsum := by rw [← hsum_phys_eq e.ℓ_phys]; exact e.hsum
      hshadow := (hsh_eq e.ℓ_root e.ℓ_phys).mp e.hshadow
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  obtain ⟨led', hled_i, hsnap_eq, hled_src⟩ := os_localLedger_transport_full wit.ledger hmap_led
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_eq ℓ).mpr h) (fun _ _ => rfl)
  obtain ⟨absLed', habs_i, habs_src⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω_p1)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A, hA, sn, hs⟩ => ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A₀, hA₀, hid₀, sn₀, hs₀⟩ := e.hosted; ⟨A₀, by simpa [hsplit_eq, pushPendingAnon] using hA₀, hid₀, sn₀, hs₀⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (by simpa [hsplit_eq, pushPendingAnon] using hA) hid hcan q hq)
    (fun e _ => congrArg (· + _) (hsum_sym_eq e.ℓ_root).symm)
  have hstat_view : Ω_p1.crateStaticView sc.sglobSig = Ω_p2.crateStaticView sc.sglobSig := by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, hsplit_eq, pushPendingAnon]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_p1.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [hstat_view] using wit.statRes.inView x hx
      covers := fun ℓ τ hst => wit.statRes.covers ℓ τ (by simpa [hstat_view] using hst) }
  obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env.vals) (Ω₂ := Ω_p1)
    (fun ℓ symTy hst _ => by simpa [hsplit_eq, pushPendingAnon, SymState.getStaticLoan?] using hst)
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin) (fun _ d _ => d.hstat)
  have hinj1 : ExtRootLoanMapInj sc.ext Ω_p1 sc.sglob wit.L :=
    hinj2.mono
      (fun _ _ _ hst => by simpa [hsplit_eq, pushPendingAnon, SymState.getStaticLoan?] using hst)
      (fun ℓ hr => by
        rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
        · exact Or.inl ((hhost_eq ℓ).mpr h1)
        · exact Or.inr (Or.inl ⟨eg, heg, rfl, by simpa [hsplit_eq, pushPendingAnon, SymState.getStaticLoan?] using hst⟩)
        · exact Or.inr (Or.inr (Or.inl ((hmut_eq ℓ).mpr h3)))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu, w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by simpa [hsplit_eq, pushPendingAnon] using hxw, hb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu, w, by
              simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u hu w huw)] using huw, hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by simpa [hsplit_eq, pushPendingAnon] using hA, e, he, hb⟩)))))
      (fun ℓ hns => by
        rcases hns with h1 | h3 | h4
        · exact Or.inl ((hhost_eq ℓ).mpr h1)
        · exact Or.inr (Or.inl ((hmut_eq ℓ).mpr h3))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu, w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by simpa [hsplit_eq, pushPendingAnon] using hxw, hb⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu, w, by
              simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u hu w huw)] using huw, hb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by simpa [hsplit_eq, pushPendingAnon] using hA, e, he, hb⟩))))
      (fun ℓ h => (hhost_eq ℓ).mpr h)
      (fun ℓ ⟨A, hA, sn, hsn⟩ => ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, sn, hsn⟩)
  have hwire1 : CharonWireCoherent Ω_p1 env.innerOrigin wit.ectx :=
    CharonWireCoherent_of_abs_eq (by simp [hsplit_eq, pushPendingAnon]) hwire2
  have hpin1 : AllShrRefLoansPinned Ω_p1 wit.Γ_symB wit.S wit.L (led'.entries.map (·.snap)) wit.complSyms :=
    ⟨fun x v hx => hpin2.1 x v (by simpa [hsplit_eq, pushPendingAnon] using hx),
     fun u v hu => hpin2.2.1 u v (by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u v hu)] using hu),
     fun A hA => hpin2.2.2.1 A (by simpa [hsplit_eq, pushPendingAnon] using hA),
     fun σ e hc => hpin2.2.2.2.1 σ e (hc.imp hsub_symB id),
     hsnap_eq ▸ hpin2.2.2.2.2⟩
  have hloans_sub : ∀ ℓ, ℓ ∈ Ω_p1.allLoans → ℓ ∈ Ω_p2.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v, hx, hl⟩ | ⟨u, v, hu, hl⟩ | ⟨A, hA, hl⟩
    · exact Or.inl ⟨x, v, by simpa [hsplit_eq, pushPendingAnon] using hx, hl⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u v hu)] using hu, hl⟩)
    · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hl⟩)
  have hmut_fwd : ∀ ℓ e len, Ω_p1.hasLoanMutAt ℓ e len = true → Ω_p2.hasLoanMutAt ℓ e len = true := fun ℓ e len hm => by
    obtain ⟨h_l, hr_l⟩ := hasLoanMutAt_implies_read? hm
    exact read?_loanMut_implies_hasLoanMutAt (t := .symHole h_l) (hread_fwd h_l (.loanMut ℓ (.array e len)) hr_l)
  have huns1 : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_p1 :=
    ⟨fun ℓ e₁ e₂ len ⟨h1, ℓ_a, e_a, l_a, h2, h3⟩ =>
        huns2.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ h1, ℓ_a, e_a, l_a, hmut_fwd ℓ_a e_a l_a h2, h3⟩,
     fun ℓ_a e_a l_a h1 hU A hA =>
        huns2.2.1 ℓ_a e_a l_a (hmut_fwd ℓ_a e_a l_a h1) hU A (by simpa [hsplit_eq, pushPendingAnon] using hA),
     fun ℓ e_a l_a n h1 => huns2.2.2.1 ℓ e_a l_a n (hmut_fwd ℓ e_a l_a h1),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns2.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_fwd ℓ₁ e₁ l₁ h1) (hmut_fwd ℓ₂ e₂ l₂ h2)⟩
  have hsb1 : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_p1 wit.Γ wit.Γ_symB wit.vals_symB env :=
    ⟨fun s hs => hsb2.1 s (hloans_sub_syms : s ∈ Ω_p2.allSyms := by
        rw [mem_allSyms_iff_containsSym] at hs ⊢
        rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u, w, hu, hcs⟩ | ⟨A, hA, hcs⟩
        · exact Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hcs⟩
        · exact Or.inr (Or.inl ⟨u, w, by simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hcs⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [hsplit_eq, pushPendingAnon] using hA, hcs⟩)),
     fun ℓ ty hs => hsb2.2.1 ℓ ty (by simpa [hsplit_eq, pushPendingAnon, SymState.getStaticLoan?] using hs),
     fun σ e hc hg => hsb2.2.2 σ e (hsub_symB σ hc) hg⟩
  have hqret1 : ∀ e ∈ led'.entries, e.q_ret.isSome = true := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact hret2 e₀ he₀
  have hlocSide1 : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    hls2.transport_ledger fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact ⟨e₀, he₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide1 : wit.absShrSide.Covers (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_src e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := has2.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) has2.2
  have hff1 : CallShrWandsBag.fAbsFreeCoherent Ω_p1 wit.F_abs wit.F_abs_free wit.callShrBag := by
    simpa [CallShrWandsBag.fAbsFreeCoherent, hsplit_eq, pushPendingAnon] using hff2
  have hext1 : extHook Ω_p1 wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab Ω_p2 Ω_p1 wit.L wit.L wit.S wit.S wit.slotRes wit.slotRes wit.U wit.U
      wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      (by simp [hsplit_eq, pushPendingAnon])
      (fun ℓ ty hst => ⟨by simpa [hsplit_eq, pushPendingAnon, SymState.getStaticLoan?] using hst, rfl⟩)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hext2
  have halive1 : Ω_p1.boxDerefPtrsAlive := hwf1.partialWF.boxDerefPtrsAlive
  have hbdp1 : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω_p1 := by
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive1 ?_ ?_ $$ Hbdp
    · intro bp hmem
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, w, hx, hbp⟩ | ⟨u, w, hu, hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, w, by simpa [hsplit_eq, pushPendingAnon] using hx, hbp⟩)
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u, w, by
          simpa [hsplit_eq, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hu)] using hu, hbp⟩)
    · intro bp hb inner p_heap inner_v hmem1 hres2 hr2 hll hraw2
      obtain ⟨hb1, inner1, hres1, hr1⟩ := halive1 bp hmem1
      have hres2' : ResolvePlace Ω_p2 bp hb1 := by
        clear hres2 hr2 hr1; induction hres1 with
        | loc hx => exact .loc (by simpa [hsplit_eq, pushPendingAnon] using hx)
        | fieldTuple _ hr hf ih => exact .fieldTuple ih (hread_fwd _ _ hr) hf
        | fieldVariant _ hr hf ih => exact .fieldVariant ih (hread_fwd _ _ hr) hf
        | indexArray _ hr hi ih => exact .indexArray ih (hread_fwd _ _ hr) hi
        | indexSlice _ hr hi ih => exact .indexSlice ih (hread_fwd _ _ hr) hi
        | derefMut _ hr ih => exact .derefMut ih (hread_fwd _ _ hr)
        | derefBox _ hr ih => exact .derefBox ih (hread_fwd _ _ hr)
        | derefBoxPtr _ hr _ hrb ih1 ih2 => exact .derefBoxPtr ih1 (hread_fwd _ _ hr) ih2 (hread_fwd _ _ hrb)
      obtain rfl := ResolvePlace_inj hwf2.partialWF.uniqueMutBorrows hres2 hres2'
      have h12 := hr2.symm.trans (hread_fwd hb _ hr1)
      cases h12
      refine ⟨inner1, inner_v, hres1, hr1, hll, ?_, (fun _ _ _ => FramePreservesLocal_refl _ _), fun u C hhb => ?_⟩
      · intro h_src it hrs
        exact hraw2 h_src it (hread_fwd h_src _ hrs)
      · subst hhb; simp only [SymHole.read?] at hr1; cases hu : Ω_p1.getAnon? u <;> simp [hu] at hr1; simp [hu]
  let wit' : CharonStateWit sc γt Ω_p1 env :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := wit.F_loc, F_anon := wit.F_anon
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iexists wit'
  unfold CharonStateInterpBodyPending
  isplitr; · ipureintro; exact hwf1
  isplitr; · ipureintro; exact hcoh1
  isplitr; · ipureintro; exact hinj1
  isplitr; · ipureintro; exact ⟨hwire1, hpin1, huns1, hsb1, hqret1, hlocSide1, habsSide1, hbf2, hff1, hext1⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · exact (by change OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_p2 ⊢ _; rw [show OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_p2 = OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_p1 from rfl]; exact .rfl) $$ Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanonMut]; · iexact HanonMut
  isplitr; · iexact hbdp1
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag
    iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have habs_p : Ω_p2.abs = Ω_p1.abs := by simp [hsplit_eq, pushPendingAnon]
    isplitr
    · ipureintro
      exact ⟨habs_p ▸ hwc_d, habs_p ▸ hwe_d, habs_p ▸ hEnv_d,
        by simpa [ProjSlotTyCoherent, habs_p] using hcoh_d,
        ⟨fun A hA ℓ ty hm hres => hmut_d.1 A (habs_p ▸ hA) ℓ ty hm hres |>.imp id
           (fun ⟨ℓ', h1, h2⟩ => ⟨ℓ', h1, fun ht => by
             obtain ⟨l0, b0⟩ := h2 ht; exact ⟨l0, b0⟩⟩),
         fun A hA => hmut_d.2 A (habs_p ▸ hA)⟩,
        hsr_d.mono_active hloans_sub,
        by simpa [SymState.AbsIdFresh, habs_p] using hfr_d,
        fun ℓ hl => hio_d ℓ (hloans_sub ℓ hl),
        fun A hA => hwu_d A (habs_p ▸ hA),
        fun A hA => hru_d A (habs_p ▸ hA)⟩
    · rw [← habs_p]; iexact HdagL
  isplitl [HshrDag]
  · have habs_p : Ω_p2.abs = Ω_p1.abs := by simp [hsplit_eq, pushPendingAnon]
    irevert HshrDag; unfold InterpAbsShrDagEager; rw [habs_p]; iintro H'; iexact H'
  isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hled_i; iexact Hled
  isplitl [HabsLed]; · iapply habs_i; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdync; iexact Hdyn
  iframe Hcomp Hlb Hret

theorem ers_inst_scalarUnaryOut_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Reg.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (v_in : SymVal) (s_in : ScalarTy) (mv_in : MrValue) (ty_in : Ty)
    (σ_out : SymId) (s_out : ScalarTy) (a_out : sc.ctx.carrier (.scalar s_out))
    (mv_out : MrValue) (ty_out : Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hnl : v_in.hasLoans = false) (hnb : v_in.hasBorrows = false)
    (hfresh : Ω₁.SymFresh σ_out)
    (hrel : CharonEvalScalarRel sc s_out a_out mv_out ty_out) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₁ [(v_in, .scalar s_in, mv_in, ty_in)] env₁ extHook -∗
    val_valid T pc.env mv_out ty_out -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω₁
      [(.sym σ_out (.scalar s_out), .scalar s_out, mv_out, ty_out)]
      (env₁.insertVal σ_out (.scalar s_out) a_out) extHook := by
  iintro HsimP #Hvv_out
  unfold CharonSimInvPending CharonStateInterpPending
  icases HsimP with ⟨%hNoUb, ⟨%wit₁, Hbody₁, _Hpend₁⟩, Hpool, Hext⟩
  icases CharonStateInterpBodyPending_stateWF sc ci.γt ci.γf fr Ω₁ [v_in] env₁ wit₁ extHook $$ Hbody₁ with
    ⟨%hwf_p1, Hbody₁⟩
  have hwf_Ω₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁ := by
    have hp' : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω₁ v_in) := by
      simpa [pushPendingAnons_cons, pushPendingAnons_nil] using hwf_p1
    exact ers_inst_stateWF_of_pushPendingAnon_plain hp' hnl hnb
  icases hbase.dropPlainScalarPending_p2 ci.γt ci.γf fr Ω₁ env₁ v_in wit₁ extHook hstab hwf_Ω₁ hnl hnb $$ Hbody₁ with
    ⟨%wit₀, Hbody₀⟩
  rcases hdestTy with ⟨τ_dest, hmap_d, heq_d⟩
  obtain rfl := symTy_eqUpToRegions_scalar_right heq_d
  obtain ⟨t_out, hcomp_out⟩ := hdestCompat (.scalar s_out) hmap_d
  obtain ⟨rty_out, htr_out, hnc_out, hres_out, hwf_ty_out⟩ := hwf.exprWf.compat_resolves_wf _ _ hcomp_out
  obtain ⟨H_out, hresH, a_hi, v_llbc, hbr, hne_bot, hne_box, _, _, HownRel, hsc_prop⟩ :=
    ers_inst_scalar_hi_of_rel sc ctx hwf s_out a_out mv_out ty_out hrel ci.γt
  obtain ⟨Hconc_na, hty_out_eq⟩ := hsc_prop t_out rty_out hcomp_out hres_out
  obtain ⟨hsz_out, hDeref⟩ := ers_inst_scalar_sized_and_check hwf ci TermPost s_out a_out mv_out ty_out
    hrel t_out rty_out hcomp_out hres_out hty_out_eq (v_llbc := v_llbc)
  ihave #HownRel_pers := HownRel $$ []
  ihave ⟨#Hc_out, Hna_out⟩ := Hconc_na $$ []
  have hbody₀' : CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₁ [] env₁ wit₀ extHook := Hbody₀
  icases hbase.insertFreshSym_push_modeB_p2 ci.γt ci.γf fr Ω₁ [] env₁ wit₀ extHook σ_out (.scalar s_out) a_out
      hresH a_hi t_out v_llbc hstab hfresh rfl hbr hcomp_out hne_bot hne_box
      $$ hbody₀' HownRel_pers Hna_out with
    ⟨%wit₂, %⟨hτ_u, ht_u, hl_u, _hpres, _hagr⟩, Hov₂, Hna₂, Hbody₂⟩
  have hpend_emp : ⊢@{IProp GF}
      PendingRuntimeMatch sc ci TermPost wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S
        wit₀.anonTy? wit₀.anonApp? wit₀.F_anon wit₀.llbcAnon Ω₁ [] := by
    unfold PendingRuntimeMatch; iintro _; itrivial
  ihave Hpend₀ := hpend_emp $$ []
  rw [← hty_out_eq] at Hvv_out hDeref ⊢
  exact CharonSimInvPending_snoc_of_wit hbase hNoUb wit₀ wit₂ rfl
    (fun _ hu => False.elim (by cases hu))
    hτ_u ht_u hl_u
    hcomp_out htr_out hnc_out hres_out hsz_out hwf_ty_out rfl
    hne_bot (by cases v_llbc <;> simp at hne_bot ⊢) (by cases v_llbc <;> simp at hne_bot ⊢)
    (by cases v_llbc <;> simp at hne_bot ⊢) (Or.inr (by cases v_llbc <;> simp at hne_bot ⊢))
    (fun p_h v_in hb => False.elim (hne_box p_h v_in hb)) hDeref
    $$ Hbody₂ Hpend₀ Hov₂ Hc_out Hna₂ Hvv_out [] Hpool Hext

theorem ers_inst_scalarBinaryOut_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Reg.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₂ : SymState) (env₂ : SymExecEnv sc.ctx)
    (v_l : SymVal) (s_l : ScalarTy) (mv_l : MrValue) (ty_l : Ty)
    (v_r : SymVal) (s_r : ScalarTy) (mv_r : MrValue) (ty_r : Ty)
    (σ_out : SymId) (s_out : ScalarTy) (a_out : sc.ctx.carrier (.scalar s_out))
    (mv_out : MrValue) (ty_out : Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hnl_l : v_l.hasLoans = false) (hnb_l : v_l.hasBorrows = false)
    (hnl_r : v_r.hasLoans = false) (hnb_r : v_r.hasBorrows = false)
    (hfresh : Ω₂.SymFresh σ_out)
    (hrel : CharonEvalScalarRel sc s_out a_out mv_out ty_out) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₂
      [(v_l, .scalar s_l, mv_l, ty_l), (v_r, .scalar s_r, mv_r, ty_r)] env₂ extHook -∗
    val_valid T pc.env mv_out ty_out -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω₂
      [(.sym σ_out (.scalar s_out), .scalar s_out, mv_out, ty_out)]
      (env₂.insertVal σ_out (.scalar s_out) a_out) extHook := by
  iintro HsimP #Hvv_out
  unfold CharonSimInvPending CharonStateInterpPending
  icases HsimP with ⟨%hNoUb, ⟨%wit₂, Hbody₂, _Hpend₂⟩, Hpool, Hext⟩
  icases CharonStateInterpBodyPending_stateWF sc ci.γt ci.γf fr Ω₂ [v_l, v_r] env₂ wit₂ extHook $$ Hbody₂ with
    ⟨%hwf_p2, Hbody₂⟩
  have hwf_p1 : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω₂ v_l) := by
    have hp' : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon (pushPendingAnon Ω₂ v_l) v_r) := by
      simpa [pushPendingAnons_cons, pushPendingAnons_nil] using hwf_p2
    exact ers_inst_stateWF_of_pushPendingAnon_plain hp' hnl_r hnb_r
  have hwf_Ω₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ :=
    ers_inst_stateWF_of_pushPendingAnon_plain hwf_p1 hnl_l hnb_l
  have hbody₂_eq : ([v_l, v_r] : List SymVal) = [v_l] ++ [v_r] := rfl
  rw [hbody₂_eq] at Hbody₂ wit₂
  icases ers_inst_drop_last_plain_bodyPending ci.γt ci.γf fr wit₂ extHook hstab hnl_r hnb_r $$ Hbody₂ with
    ⟨%wit₁, Hbody₁⟩
  icases hbase.dropPlainScalarPending_p2 ci.γt ci.γf fr Ω₂ env₂ v_l wit₁ extHook hstab hwf_Ω₂ hnl_l hnb_l $$ Hbody₁ with
    ⟨%wit₀, Hbody₀⟩
  rcases hdestTy with ⟨τ_dest, hmap_d, heq_d⟩
  obtain rfl := symTy_eqUpToRegions_scalar_right heq_d
  obtain ⟨t_out, hcomp_out⟩ := hdestCompat (.scalar s_out) hmap_d
  obtain ⟨rty_out, htr_out, hnc_out, hres_out, hwf_ty_out⟩ := hwf.exprWf.compat_resolves_wf _ _ hcomp_out
  obtain ⟨H_out, hresH, a_hi, v_llbc, hbr, hne_bot, hne_box, _, _, HownRel, hsc_prop⟩ :=
    ers_inst_scalar_hi_of_rel sc ctx hwf s_out a_out mv_out ty_out hrel ci.γt
  obtain ⟨Hconc_na, hty_out_eq⟩ := hsc_prop t_out rty_out hcomp_out hres_out
  obtain ⟨hsz_out, hDeref⟩ := ers_inst_scalar_sized_and_check hwf ci TermPost s_out a_out mv_out ty_out
    hrel t_out rty_out hcomp_out hres_out hty_out_eq (v_llbc := v_llbc)
  ihave #HownRel_pers := HownRel $$ []
  ihave ⟨#Hc_out, Hna_out⟩ := Hconc_na $$ []
  have hbody₀' : CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₂ [] env₂ wit₀ extHook := Hbody₀
  icases hbase.insertFreshSym_push_modeB_p2 ci.γt ci.γf fr Ω₂ [] env₂ wit₀ extHook σ_out (.scalar s_out) a_out
      hresH a_hi t_out v_llbc hstab hfresh rfl hbr hcomp_out hne_bot hne_box
      $$ hbody₀' HownRel_pers Hna_out with
    ⟨%wit₃, %⟨hτ_u, ht_u, hl_u, _hpres, _hagr⟩, Hov₃, Hna₃, Hbody₃⟩
  have hpend_emp : ⊢@{IProp GF}
      PendingRuntimeMatch sc ci TermPost wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S
        wit₀.anonTy? wit₀.anonApp? wit₀.F_anon wit₀.llbcAnon Ω₂ [] := by
    unfold PendingRuntimeMatch; iintro _; itrivial
  ihave Hpend₀ := hpend_emp $$ []
  rw [← hty_out_eq] at Hvv_out hDeref ⊢
  exact CharonSimInvPending_snoc_of_wit hbase hNoUb wit₀ wit₃ rfl
    (fun _ hu => False.elim (by cases hu))
    hτ_u ht_u hl_u
    hcomp_out htr_out hnc_out hres_out hsz_out hwf_ty_out rfl
    hne_bot (by cases v_llbc <;> simp at hne_bot ⊢) (by cases v_llbc <;> simp at hne_bot ⊢)
    (by cases v_llbc <;> simp at hne_bot ⊢) (Or.inr (by cases v_llbc <;> simp at hne_bot ⊢))
    (fun p_h v_in hb => False.elim (hne_box p_h v_in hb)) hDeref
    $$ Hbody₃ Hpend₀ Hov₃ Hc_out Hna₃ Hvv_out [] Hpool Hext

theorem ers_inst_scalarIntPush_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Reg.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (it : IntegerTy) (n : Int) (a_n : sc.ctx.carrier (.scalar (.Integer it)))
    (hstab : CharonExtPinExprStable sc extHook)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hint : intToIntegerCarrier? sc.ctx it n = some a_n) :
    CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
    val_valid T pc.env (.Int n) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)) -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω₁
      [(.int it n, .scalar (.Integer it), .Int n, .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it))]
      env₁ extHook := by
  have h8 := hwf.base.hPtrBytes8
  have hrel : CharonEvalScalarRel sc (.Integer it) a_n (.Int n) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)) := by
    cases it with
    | Unsigned uty =>
      simp only [intToIntegerCarrier?, Option.bind_eq_some_iff] at hint
      rcases hint with ⟨u, hu, rfl⟩
      have hu_val := _root_.Aeneas.Std.UScalar.ofInt?_val (m := 64) (t := uty) (n := n) hu
      refine ⟨by simp [hu_val], congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 uty)⟩
    | Signed ity =>
      simp only [intToIntegerCarrier?, Option.bind_eq_some_iff] at hint
      rcases hint with ⟨i, hi, rfl⟩
      have hi_val := _root_.Aeneas.Std.IScalar.ofInt?_val (m := 64) (t := ity) (n := n) hi
      refine ⟨by simp [hi_val], congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 ity)⟩
  rcases hdestTy with ⟨τ_dest, hmap_d, heq_d⟩
  obtain rfl := symTy_eqUpToRegions_scalar_right heq_d
  obtain ⟨t_out, hcomp_out⟩ := hdestCompat (.scalar (.Integer it)) hmap_d
  obtain ⟨rty_out, htr_out, hnc_out, hres_out, hwf_ty_out⟩ := hwf.exprWf.compat_resolves_wf _ _ hcomp_out
  obtain ⟨_H_out, _hresH, _a_hi, v_llbc, _hbr, hne_bot, hne_box, hv_int, _, _HownRel, hsc_prop⟩ :=
    ers_inst_scalar_hi_of_rel sc ctx hwf (.Integer it) a_n (.Int n) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)) hrel ci.γt
  obtain ⟨Hconc_na, hty_out_eq⟩ := hsc_prop t_out rty_out hcomp_out hres_out
  obtain ⟨hsz_out, hDeref⟩ := ers_inst_scalar_sized_and_check hwf ci TermPost (.Integer it) a_n
    (.Int n) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)) hrel t_out rty_out hcomp_out hres_out hty_out_eq (v_llbc := v_llbc)
  have hv_llbc_eq : v_llbc = .int n := hv_int it n rfl rfl
  subst hv_llbc_eq
  ihave ⟨#Hc_out, Hna_out⟩ := Hconc_na $$ []
  iintro Hsim #Hvv
  unfold CharonSimInv
  icases Hsim with ⟨%hNoUb, Hstate, Hpool, Hext⟩
  icases CharonStateInterp_stateWF sc ci.γt ci.γf fr Ω₁ env₁ extHook $$ Hstate with ⟨%hwf_Ω₁, Hstate⟩
  refine (CharonStateInterp_elim fun wit₀ => ?_) $$ Hstate Hpool Hext
  iintro Hbody₀ Hpool Hext
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω₁ (.int it n)) := by
    have hp := StateWFWithPending.push_copy (v := .int it n) (pending := []) hwf_Ω₁
      (.int it n) rfl rfl (fun _ _ => by simp [SymVal.countSymBRegion])
      (by simp [symsInVal, collectInVal]) (fun σ hm => by simp [symsInVal, collectInVal] at hm)
      (fun _ hm => by simp [shrBorrowsInVal, collectInVal] at hm)
    simpa [pushPendingAnons_cons, pushPendingAnons_nil] using hp
  have hev_p12 : ∀ {w τ_w a_w},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals w τ_w a_w →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (pushPendingAnon Ω₁ (.int it n)) env₁.vals w τ_w a_w :=
    fun {_ _ _} hev => ers_inst_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      (by simp [pushPendingAnon]) (by simp [pushPendingAnon]) (fun _ => by simp [pushPendingAnon])
      (fun ℓ t ht hf => by rw [ers_inst_findLoanShr?_pushPendingAnon_eq hwf_Ω₁.partialWF.uniqueLoanDefs rfl ℓ]; exact hf)
      (fun ℓ sh sn _ hr => by
        cases sh with
        | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
        | anonHole u C =>
          have hne : u ≠ Ω₁.freshAnon := fun heq => by
            subst heq; have hfr := Ω₁.freshAnon_isFresh
            simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymHole.read?, hfr] at hr
          simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial) hev
  have hev_gh12 : ∀ {w τ_w a_w} (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
      (vals_symB : SymValEnv sc.ctx),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans extShrLoans) vals_symB w τ_w a_w →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig ((pushPendingAnon Ω₁ (.int it n)).withGhostStaticLoans extShrLoans) vals_symB w τ_w a_w := by
    intro w τ_w a_w extShrLoans vals_symB hev
    have hcomm : (pushPendingAnon Ω₁ (.int it n)).withGhostStaticLoans extShrLoans =
        pushPendingAnon (Ω₁.withGhostStaticLoans extShrLoans) (.int it n) := by
      simp [SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
    rw [hcomm]
    exact ers_inst_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      (by simp [pushPendingAnon]) (by simp [pushPendingAnon]) (fun _ => by simp [pushPendingAnon])
      (fun ℓ t ht hf => by
        rw [ers_inst_findLoanShr?_pushPendingAnon_eq
          (by simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using hwf_Ω₁.partialWF.uniqueLoanDefs) rfl ℓ]
        exact hf)
      (fun ℓ sh sn _ hr => by
        cases sh with
        | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
        | anonHole u C =>
          have hne : u ≠ (Ω₁.withGhostStaticLoans extShrLoans).freshAnon := fun heq => by
            subst heq; have hfr := (Ω₁.withGhostStaticLoans extShrLoans).freshAnon_isFresh
            simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymHole.read?, hfr] at hr
          simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial) hev
  have hcoh_fn : ∀ wit₀ : CharonStateWit sc ci.γt Ω₁ env₁,
      StateWF krate sc.opaqueAdts sc.ext Ω₁ →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω₁ wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env₁ wit₀.vals_symB wit₀.extShrLoans →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (pushPendingAnon Ω₁ (.int it n)) wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env₁ wit₀.vals_symB wit₀.extShrLoans :=
    fun wit₀ _ hcoh0 =>
    { staticSigValid := fun gid entry hg => by
        simpa [StaticGlobalSigValid, pushPendingAnon, SymState.getStaticLoan?] using hcoh0.staticSigValid gid entry hg
      staticLoansWf := by simpa [pushPendingAnon] using hcoh0.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh0.symCoherent σ τ' ?_
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, hs⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hs⟩
        · by_cases hu_eq : u = Ω₁.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hs
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hs⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hs⟩)
      symBCoherent := fun σ τ' hc => by
        have hc0 : SymStateContainsEnvSymBTy Ω₁ σ τ' := by
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, hs⟩
          · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hs⟩
          · by_cases hu_eq : u = Ω₁.freshAnon
            · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hs
            · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hs⟩)
          · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hs⟩)
        rcases hcoh0.symBCoherent σ τ' hc0 with
          ⟨e, a_l1, heq, hg, heqo, hval, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, heqo, hval, hev_gh12 wit₀.extShrLoans wit₀.vals_symB hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev_gh12 wit₀.extShrLoans wit₀.vals_symB hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs => by
        have hc0 : Ω₁.containsSymB σ_b := by
          rcases hcB with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
          · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
          · by_cases hu_eq : u = Ω₁.freshAnon
            · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hb
            · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
        exact hcoh0.symBPlainSymCoherent σ_b e σ τ₀ hc0 hg hcs
      symBInnerCoherent := fun σ_b e hcB hg => by
        have hc0 : Ω₁.containsSymB σ_b := by
          rcases hcB with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
          · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
          · by_cases hu_eq : u = Ω₁.freshAnon
            · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hb
            · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
        exact SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_gh12 wit₀.extShrLoans wit₀.vals_symB hev)
          e.inner e.valSym e.origTy (fun _ _ => trivial) (hcoh0.symBInnerCoherent σ_b e hc0 hg)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin => by
        have hr0 : h.read? Ω₁ = some (.loanShr ℓ_root snap) := by
          cases h with
          | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
          | anonHole u₀ C =>
            by_cases hu_eq : u₀ = Ω₁.freshAnon
            · subst hu_eq; simp only [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
              have hcon := (SymValCtx.extract?_eq_some_iff C (.int it n) (.loanShr ℓ_root snap)).mp hr ▸
                SymVal.containsLoanShr_plug_self C (.loanShr ℓ_root snap)
              have : (SymVal.int it n).hasLoans = true :=
                SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)
              cases this
            · simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr
        obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ := hcoh0.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr0⟩ hpin
        exact ⟨τ_s, hres, a_l1, hbr, hev_p12 hev⟩
      sglobCoherent := hcoh0.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc0 : _ := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
          · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
          · by_cases hu_eq : u = Ω₁.freshAnon
            · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hb
            · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
        rcases hcoh0.shrLoanSnapEval ℓ ty_b τ hc0 heq hcar with ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | h2 | h3
        · have hf2 : findLoanShr? (pushPendingAnon Ω₁ (.int it n)) ℓ = some t_loan := by
            rw [ers_inst_findLoanShr?_pushPendingAnon_eq hwf_Ω₁.partialWF.uniqueLoanDefs rfl ℓ]; exact hf
          have hr2 : t_loan.read? (pushPendingAnon Ω₁ (.int it n)) = some (.loanShr ℓ snap) := by
            cases t_loan with
            | symHole sh =>
              cases sh with
              | localHole x C => simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon] using hr
              | anonHole u C =>
                have hne : u ≠ Ω₁.freshAnon := fun heq => by
                  subst heq; have hfr := Ω₁.freshAnon_isFresh
                  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymReadTarget.read?, SymHole.read?, hfr] at hr
                simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr
            | absHole aid idx _ => simpa [SymReadTarget.read?, pushPendingAnon] using hr
            | staticLoan _ _ _ | global _ _ => cases ht
          exact Or.inl ⟨t_loan, snap, hf2, ht, hr2, a_snap, hev_p12 hev⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩)
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc0 : _ := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩
          · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
          · by_cases hu_eq : u = Ω₁.freshAnon
            · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hb
            · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
        obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := hcoh0.resLoanSnapEval ℓ ty_b τ hc0 heq hcar
        have hf2 : findLoanShr? (pushPendingAnon Ω₁ (.int it n)) ℓ = some t_loan := by
          rw [ers_inst_findLoanShr?_pushPendingAnon_eq hwf_Ω₁.partialWF.uniqueLoanDefs rfl ℓ]; exact hf
        have hr2 : t_loan.read? (pushPendingAnon Ω₁ (.int it n)) = some (.loanShr ℓ snap) := by
          cases t_loan with
          | symHole sh =>
            cases sh with
            | localHole x C => simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon] using hr
            | anonHole u C =>
              have hne : u ≠ Ω₁.freshAnon := fun heq => by
                subst heq; have hfr := Ω₁.freshAnon_isFresh
                simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymReadTarget.read?, SymHole.read?, hfr] at hr
              simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hr
          | absHole aid idx _ => simpa [SymReadTarget.read?, pushPendingAnon] using hr
          | staticLoan _ _ _ | global _ _ => cases ht
        exact ⟨t_loan, snap, hf2, ht, hr2, a_snap, hev_p12 hev⟩ }
  have hsb_fn : ∀ wit₀ : CharonStateWit sc ci.γt Ω₁ env₁,
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₁ wit₀.Γ wit₀.Γ_symB wit₀.vals_symB env₁ →
      SymBLeafCoherent sc.env sc.ctx sc.bridge (pushPendingAnon Ω₁ (.int it n)) wit₀.Γ wit₀.Γ_symB wit₀.vals_symB env₁ :=
    fun wit₀ hsb0 =>
    ⟨fun s hs => hsb0.1 s (by
        rw [mem_allSyms_iff_containsSym] at hs ⊢
        rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u, w, hu, hcs⟩ | ⟨A, hA, hcs⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hcs⟩
        · by_cases hu_eq : u = Ω₁.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hcs
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hcs⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hcs⟩)),
     fun ℓ ty hs => hsb0.2.1 ℓ ty (by simpa [pushPendingAnon, SymState.getStaticLoan?] using hs),
     fun σ e hc hg => hsb0.2.2 σ e (by
        rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
        · by_cases hu_eq : u = Ω₁.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; cases hb
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)) hg⟩
  icases ers_inst_push_plain_bodyPending ci.γt ci.γf fr wit₀ extHook (v_new := .int it n) (τ_new := .scalar (.Integer it))
      (t_new := t_out) (v_llbc := .int n) (Γ' := wit₀.Γ) wit₀.vals_symB
      rfl rfl rfl rfl hwf_next (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (hcoh_fn wit₀) (hsb_fn wit₀)
      (SymEnvValsAgreeOn_refl Ω₁ env₁) (fun _ _ => rfl) hstab $$ Hbody₀ with
    ⟨%wit₁, %⟨_, hΓ₁, _, _, hτ₁, ht₁, hl₁, _, _⟩, Hbody₁⟩
  have hov₁ : ⊢@{IProp GF}
      OwnValLoanFrac sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S ci.γt (wit₁.F_anon Ω₁.freshAnon)
        (.int it n) (.scalar (.Integer it)) (.int n) := by
    iintro _; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp
  ihave Hov₁ := hov₁ $$ []
  have hpend_emp : ⊢@{IProp GF}
      PendingRuntimeMatch sc ci TermPost wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S
        wit₀.anonTy? wit₀.anonApp? wit₀.F_anon wit₀.llbcAnon Ω₁ [] := by
    unfold PendingRuntimeMatch; iintro _; itrivial
  ihave Hpend₀ := hpend_emp $$ []
  rw [← hty_out_eq] at Hvv hDeref ⊢
  exact CharonSimInvPending_snoc_of_wit hbase hNoUb wit₀ wit₁ rfl
    (fun _ hu => False.elim (by cases hu))
    hτ₁ ht₁ hl₁
    hcomp_out htr_out hnc_out hres_out hsz_out hwf_ty_out rfl
    hne_bot (by simp) (by simp) (by simp) (Or.inr (by simp))
    (fun p_h v_in hb => False.elim (hne_box p_h v_in hb)) hDeref
    $$ Hbody₁ Hpend₀ Hov₁ Hc_out Hna_out Hvv [] Hpool Hext

private theorem ers_inst_oracle_lookup?_mem {oracle : LayoutOracle} {declId : Nat}
    {typeArgKeys : List NominalTyKey} {constArgs : List Int}
    {traitArgKeys : List (Option TraitArgKey)} {e : OracleEntry}
    (h : oracle.lookup? declId typeArgKeys constArgs traitArgKeys = some e) :
    e ∈ oracle.entries :=
  (layoutOracle_lookup?_mem_and_keys h).1

private theorem ers_inst_scalar_ty_of_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (s : ScalarTy) (hs_nb : ∀ f, s ≠ .Float f)
    {t : TyApp} {rty : ResolvedTy}
    (hcomp : SymTyAppCompat sc.env (.scalar s) t)
    (hres : TyApp.resolve? T pc ctx.κ t false 64 = .ok rty) :
    rty.ty = match s with
      | .Bool => .Bool
      | .Char => IntType.charType
      | .Integer ity => .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity)
      | .Float _ => .Bool := by
  have h8 := hwf.base.hPtrBytes8
  cases s with
  | Float f => exact False.elim (hs_nb f rfl)
  | Bool =>
    have hresH : sc.env.resolve? (.scalar .Bool) = some (boolHiTyRel pc) := by
      dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_bool pc
    obtain ⟨rty_h, hr_h, hty_h, _⟩ := (hwf.exprWf.compat_hiSem_eq hcomp hresH).1
    rw [hres] at hr_h; cases hr_h; exact hty_h
  | Char =>
    have hresH : sc.env.resolve? (.scalar .Char) = some (charHiTyRel pc) := by
      dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_char pc
    obtain ⟨rty_h, hr_h, hty_h, _⟩ := (hwf.exprWf.compat_hiSem_eq hcomp hresH).1
    rw [hres] at hr_h; cases hr_h; exact hty_h
  | Integer it =>
    cases it with
    | Unsigned uty =>
      obtain ⟨al, hsz, hal⟩ := uScalarResolved_meta (T := T) uty
      have hresH : sc.env.resolve? (.scalar (.Integer (.Unsigned uty))) =
          some (uScalarHiTyRel pc uty al hsz hal) := by
        dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_uint]; unfold resolveUScalarHiTyRel?; simp [hsz, hal]
      obtain ⟨rty_h, hr_h, hty_h, _⟩ := (hwf.exprWf.compat_hiSem_eq hcomp hresH).1
      rw [hres] at hr_h; cases hr_h
      rw [hty_h]; simp [uScalarHiTyRel, mkPrimHiTyRelOfSpec, uScalarHiSpec, UIntTy.toMiniIntType, ers_uIntTy_toMiniIntType_eq h8 uty]
    | Signed ity =>
      obtain ⟨al, hsz, hal⟩ := iScalarResolved_meta (T := T) ity
      have hresH : sc.env.resolve? (.scalar (.Integer (.Signed ity))) =
          some (iScalarHiTyRel pc ity al hsz hal) := by
        dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_int]; unfold resolveIScalarHiTyRel?; simp [hsz, hal]
      obtain ⟨rty_h, hr_h, hty_h, _⟩ := (hwf.exprWf.compat_hiSem_eq hcomp hresH).1
      rw [hres] at hr_h; cases hr_h
      rw [hty_h]; simp [iScalarHiTyRel, mkPrimHiTyRelOfSpec, iScalarHiSpec, IntTy.toMiniIntType, ers_intTy_toMiniIntType_eq h8 ity]

private theorem ers_inst_checkedTuple_strip_resolve
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hOvTup : WithOverflowTupleCompat T pc.bundle)
    (ity : IntegerTy) (tupTy : Ty)
    (hwith : (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).withOverflow T = .ret tupTy)
    {t : TyApp}
    (hcomp : SymTyAppCompat sc.env (.tuple [.scalar (.Integer ity), .scalar .Bool]) t) :
    ∃ id tyApps cArgs trArgs rty fieldApps,
      let t_tup := TyApp.poly id tyApps cArgs trArgs
      SymTyAppCompat sc.env (.tuple [.scalar (.Integer ity), .scalar .Bool]) t_tup ∧
      TyApp.TraitRefsWf T pc.env.prog t_tup ∧ TyAppNoCycleStubs t_tup ∧
      TyApp.resolve? T pc ctx.κ t_tup false 64 = .ok rty ∧
      rty.ty = tupTy ∧ rty.pointee.layout.isSized = true ∧ tupTy.Wf T pc.env.prog ∧
      fieldApps.length = 2 ∧
      (∀ γt vs, (evalTyAppPreds ctx.κ t_tup).ownNoAddr γt (.tuple vs) =
        iprop(⌜vs.length = 2⌝ ∗ evalOwnNoAddrList ctx.κ (evalTyAppPreds ctx.κ) fieldApps γt vs 64)) ∧
      (∀ vs mvs, concretizesApp ctx.κ t_tup (.tuple vs) (.Tuple mvs) 64 =
        iprop(⌜vs.length = 2 ∧ mvs.length = 2⌝ ∗ concretizesList ctx.κ 64 fieldApps vs mvs ∗
          val_valid T pc.env (.Tuple mvs) tupTy)) ∧
      (∃ t0, fieldApps[0]? = some t0 ∧ SymTyAppCompat sc.env (.scalar (.Integer ity)) t0) ∧
      (∃ t1, fieldApps[1]? = some t1 ∧ SymTyAppCompat sc.env (.scalar .Bool) t1) := by
  have hκ := hwf.base.hκ
  have h8 := hwf.base.hPtrBytes8
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' →
      τ' = .tuple [.scalar (.Integer ity), .scalar .Bool] →
      ∃ id tyApps cArgs trArgs rty fieldApps,
        let t_tup := TyApp.poly id tyApps cArgs trArgs
        SymTyAppCompat sc.env (.tuple [.scalar (.Integer ity), .scalar .Bool]) t_tup ∧
        TyApp.TraitRefsWf T pc.env.prog t_tup ∧ TyAppNoCycleStubs t_tup ∧
        TyApp.resolve? T pc ctx.κ t_tup false 64 = .ok rty ∧
        rty.ty = tupTy ∧ rty.pointee.layout.isSized = true ∧ tupTy.Wf T pc.env.prog ∧
        fieldApps.length = 2 ∧
        (∀ γt vs, (evalTyAppPreds ctx.κ t_tup).ownNoAddr γt (.tuple vs) =
          iprop(⌜vs.length = 2⌝ ∗ evalOwnNoAddrList ctx.κ (evalTyAppPreds ctx.κ) fieldApps γt vs 64)) ∧
        (∀ vs mvs, concretizesApp ctx.κ t_tup (.tuple vs) (.Tuple mvs) 64 =
          iprop(⌜vs.length = 2 ∧ mvs.length = 2⌝ ∗ concretizesList ctx.κ 64 fieldApps vs mvs ∗
            val_valid T pc.env (.Tuple mvs) tupTy)) ∧
        (∃ t0, fieldApps[0]? = some t0 ∧ SymTyAppCompat sc.env (.scalar (.Integer ity)) t0) ∧
        (∃ t1, fieldApps[1]? = some t1 ∧ SymTyAppCompat sc.env (.scalar .Bool) t1) := by
    intro τ' t' hc; induction hc with
    | typeVar .. | adtAlias .. | patternPoly .. =>
      rename_i ih; exact ih
    | @structTuple τs id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
        mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        htup hnp hlen_sf hlen_f hlay_fn hf_comp hname_tup htwf _ =>
      intro heq_τ; cases heq_τ
      let t_tup := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.tuple [.scalar (.Integer ity), .scalar .Bool]) t_tup :=
        .structTuple hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hnp hlen_sf hlen_f hlay_fn hf_comp hname_tup htwf
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, hwf_w⟩ := hwf.exprWf.compat_resolves_wf _ _ hc_self
      rw [hκ] at hres hrl htrs hres_w
      rw [hres] at hres_w; cases hres_w
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
      let subTrs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrs)
      have hlen2 : fields.length = 2 := hlen_f.symm
      have hlen_sf2 : sizedFields.length = 2 := hlen_sf.symm
      have hlen_fa : fieldApps.length = 2 := by simp [fieldApps, hlen2]
      have hsf_ex : ∃ p0 p1, sizedFields = [p0, p1] := by
        cases sizedFields with | nil => cases hlen_sf2 | cons p0 rest =>
          cases rest with | nil => cases hlen_sf2 | cons p1 rest2 =>
            cases rest2 with | nil => exact ⟨p0, p1, rfl⟩ | cons _ _ => cases hlen_sf2
      have hfa_ex : ∃ f0 f1, fields = [f0, f1] := by
        cases fields with | nil => cases hlen2 | cons f0 rest =>
          cases rest with | nil => cases hlen2 | cons f1 rest2 =>
            cases rest2 with | nil => exact ⟨f0, f1, rfl⟩ | cons _ _ => cases hlen2
      rcases hsf_ex with ⟨⟨off0, fty0⟩, ⟨off1, fty1⟩, hsf_eq⟩
      rcases hfa_ex with ⟨f0, f1, hf_eq⟩
      have hc0 : SymTyAppCompat sc.env (.scalar (.Integer ity)) (TyApp.poly f0 subApps mConsts' subTrs) :=
        hf_comp 0 (.scalar (.Integer ity)) _ rfl (by simp [hf_eq])
      have hc1 : SymTyAppCompat sc.env (.scalar .Bool) (TyApp.poly f1 subApps mConsts' subTrs) :=
        hf_comp 1 (.scalar .Bool) _ rfl (by simp [hf_eq])
      obtain ⟨rty0, _, _, hres0, hty0, _, _⟩ := hlay_fn 0 _ off0 fty0 (by simp [hf_eq]) (by simp [hsf_eq])
      obtain ⟨rty1, _, _, hres1, hty1, _, _⟩ := hlay_fn 1 _ off1 fty1 (by simp [hf_eq]) (by simp [hsf_eq])
      rw [hκ] at hres0 hres1
      have hfty0 : fty0 = .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity) := by
        rw [← hty0]; exact ers_inst_scalar_ty_of_compat hwf (.Integer ity) (fun _ h => by cases h) hc0 hres0
      have hfty1 : fty1 = .Bool := by
        rw [← hty1]; exact ers_inst_scalar_ty_of_compat hwf .Bool (fun _ h => by cases h) hc1 hres1
      have hrtup_eq : rty.ty = tupTy := by
        have hrp := hres
        unfold TyApp.resolve? at hrp
        simp only [hrl, htrs, bind, Except.bind] at hrp
        have hgp' : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') := hgp
        conv at hrp => lhs; unfold MiniRust.Poly.resolvePoly?
        simp only [hgp', hadt, hkind, bind, Except.bind] at hrp
        split at hrp <;> try cases hrp
        obtain ⟨typeArgKeys, _, hrp1⟩ := ers_except_bind_ok hrp
        obtain ⟨mConsts_r, _, hrp2⟩ := ers_except_bind_ok hrp1
        obtain ⟨traitArgKeys, _, hrp3⟩ := ers_except_bind_ok hrp2
        cases hent : pc.bundle.oracle.lookup? declId typeArgKeys mConsts_r traitArgKeys with
        | none =>
          simp only [hent, bind, Except.bind] at hrp3
          obtain ⟨_, _, hrp4⟩ := ers_except_bind_ok hrp3
          obtain ⟨_, _, hrp5⟩ := ers_except_bind_ok hrp4
          obtain ⟨_, _, hrp6⟩ := ers_except_bind_ok hrp5
          simp [throw, throwThe, MonadExceptOf.throw] at hrp6
        | some entry =>
          simp only [hent] at hrp3
          split at hrp3 <;> try cases hrp3
          cases hpi : entry.pointeeInfo with
          | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrp3
          | some pi =>
            simp only [hpi, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hrp3
            have he_ty : entry.monoTy = rty.ty := by rw [← hrp3]
            have hmem_ent := ers_inst_oracle_lookup?_mem hent
            have hmono_eq : entry.monoTy = .Tuple [(off0, .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity)), (off1, .Bool)] head none := by
              rw [he_ty, htup, hsf_eq, hfty0, hfty1]
            have hstd : isStdIntType (Target.ptrSize T).bytesNat (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity) = true := by
              rw [h8]; cases ity with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide
            rw [← he_ty]
            exact hOvTup entry hmem_ent off0 off1 _ head hmono_eq (by rw [he_ty]; exact hnp) hstd tupTy hwith
      have hwf_tup : tupTy.Wf T pc.env.prog := hrtup_eq ▸ hwf_w
      have hsz_tup : rty.pointee.layout.isSized = true := by
        have hlay := LLBC.Poly.resolvePoly?_layout pc.oracleValid pc.polyTysWf ctx.κ.monoEnvWf hres
        rw [hrtup_eq] at hlay
        obtain ⟨al_w, _, hw_ret⟩ := ers_integerTy_withOverflow_ret (T := T) h8 ity
        rw [hw_ret, Specr.ITree.pure.injEq] at hwith
        subst hwith
        have hl_t : (_root_.MiniRust.Ty.Tuple [(Size.ZERO, .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity)),
            ((_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).size, .Bool)]
            ⟨(_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).size + ⟨al_w.bytesNat⟩, al_w, none⟩ none).layout? T =
            some (.Sized ((_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).size + ⟨al_w.bytesNat⟩) al_w) := by
          unfold _root_.MiniRust.Ty.layout? _root_.MiniRust.Ty.layout; rfl
        rw [hl_t] at hlay; cases hlay; rfl
      have hct' : resolveConstsAndTraits T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
          cArgs' trArgs' 63 = .ok (mConsts', rTraits') := by
        simpa [resolveConstsAndTraits] using hct
      refine ⟨id, tyApps, cArgs, trArgs, rty, fieldApps, hc_self, htr_w, hnc_w, hres, hrtup_eq,
        hsz_tup, hwf_tup, hlen_fa, ?_, ?_, ⟨_, by simp [fieldApps, hf_eq], hc0⟩, ⟨_, by simp [fieldApps, hf_eq], hc1⟩⟩
      · intro γt vs
        have hna := evalTyAppPreds_poly_ownNoAddr_struct ctx.κ hres hrl htrs hgp hadt hkind hct' hnone
          hnotBox hnotUC htup γt vs
        simpa [hlen2, fieldApps, hκ] using hna
      · intro vs mvs
        rw [concretizesApp_poly]
        unfold concretizesPolyApp
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct', hnone, hnotBox, hnotUC,
          Bool.false_eq_true, ↓reduceIte, hkind, htup, hrtup_eq, hlen2, fieldApps]
        rfl
    | hiResolved hleaf .. => intro heq; subst heq; cases hleaf
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_checkedBinaryOut_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hOvTup : WithOverflowTupleCompat T pc.bundle)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Reg.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₂ : SymState) (env₂ : SymExecEnv sc.ctx)
    (v_l : SymVal) (mv_l : MrValue) (ty_l : Ty)
    (v_r : SymVal) (mv_r : MrValue) (ty_r : Ty)
    (ity : IntegerTy) (σ_v σ_ov : SymId)
    (a_v : sc.ctx.carrier (.scalar (.Integer ity))) (a_ov : sc.ctx.carrier (.scalar .Bool))
    (out_i : Int) (ov : Bool) (tupTy : Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.tuple [.scalar (.Integer ity), .scalar .Bool]))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hnl_l : v_l.hasLoans = false) (hnb_l : v_l.hasBorrows = false)
    (hnl_r : v_r.hasLoans = false) (hnb_r : v_r.hasBorrows = false)
    (hfr_v : Ω₂.SymFresh σ_v) (hfr_ov : Ω₂.SymFresh σ_ov) (hne : σ_v ≠ σ_ov)
    (hrel_v : CharonEvalScalarRel sc (.Integer ity) a_v (.Int out_i) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity)))
    (hrel_ov : CharonEvalScalarRel sc .Bool a_ov (.Bool ov) .Bool)
    (hwith : (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).withOverflow T = .ret tupTy) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₂
      [(v_l, .scalar (.Integer ity), mv_l, ty_l), (v_r, .scalar (.Integer ity), mv_r, ty_r)] env₂ extHook -∗
    val_valid T pc.env (.Tuple [.Int out_i, .Bool ov]) tupTy -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω₂
      [(.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)],
        .tuple [.scalar (.Integer ity), .scalar .Bool],
        .Tuple [.Int out_i, .Bool ov], tupTy)]
      ((env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool) a_ov)
      extHook := by
  iintro HsimP #Hvv_tup
  unfold CharonSimInvPending CharonStateInterpPending
  icases HsimP with ⟨%hNoUb, ⟨%wit₂, Hbody₂, _Hpend₂⟩, Hpool, Hext⟩
  icases CharonStateInterpBodyPending_stateWF sc ci.γt ci.γf fr Ω₂ [v_l, v_r] env₂ wit₂ extHook $$ Hbody₂ with
    ⟨%hwf_p2, Hbody₂⟩
  have hwf_p1 : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω₂ v_l) := by
    have hp' : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon (pushPendingAnon Ω₂ v_l) v_r) := by
      simpa [pushPendingAnons_cons, pushPendingAnons_nil] using hwf_p2
    exact ers_inst_stateWF_of_pushPendingAnon_plain hp' hnl_r hnb_r
  have hwf_Ω₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ :=
    ers_inst_stateWF_of_pushPendingAnon_plain hwf_p1 hnl_l hnb_l
  have hbody₂_eq : ([v_l, v_r] : List SymVal) = [v_l] ++ [v_r] := rfl
  rw [hbody₂_eq] at Hbody₂ wit₂
  icases ers_inst_drop_last_plain_bodyPending ci.γt ci.γf fr wit₂ extHook hstab hnl_r hnb_r $$ Hbody₂ with
    ⟨%wit₁, Hbody₁⟩
  icases hbase.dropPlainScalarPending_p2 ci.γt ci.γf fr Ω₂ env₂ v_l wit₁ extHook hstab hwf_Ω₂ hnl_l hnb_l $$ Hbody₁ with
    ⟨%wit₀, Hbody₀⟩
  icases CharonStateInterpBody_evacuateFreshSyms sc ci.γt ci.γf fr Ω₂ env₂ wit₀ [σ_v, σ_ov] extHook
      (fun s hs => by rcases List.mem_cons.mp hs with rfl | h'; exact hfr_v; rcases List.mem_cons.mp h' with rfl | h''; exact hfr_ov; cases h'')
      $$ Hbody₀ with
    ⟨%wit_e, %⟨hevac_sb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hbody_e⟩
  have hnot_v_all : σ_v ∉ Ω₂.allSyms := fun hm =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω₂ σ_v hm) hfr_v)
  have hnot_ov_all : σ_ov ∉ Ω₂.allSyms := fun hm =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω₂ σ_ov hm) hfr_ov)
  have h8 := hwf.base.hPtrBytes8
  let τ_v : SymTy := .scalar (.Integer ity)
  let τ_ov : SymTy := .scalar .Bool
  let τ_tup : SymTy := .tuple [τ_v, τ_ov]
  let v_tup : SymVal := .tuple [.sym σ_v τ_v, .sym σ_ov τ_ov]
  let env' : SymExecEnv sc.ctx := (env₂.insertVal σ_v τ_v a_v).insertVal σ_ov τ_ov a_ov
  let vals_symB' : SymValEnv sc.ctx :=
    { wit_e.vals_symB with sym := fun s τ => if s == σ_v || s == σ_ov then env'.vals s τ else wit_e.vals_symB s τ }
  obtain ⟨H_v, hres_v, a_hi_v, v_llbc_v, hbr_v, hnb_v, hnbx_v, _, _, Hown_v, hsc_v⟩ :=
    ers_inst_scalar_hi_of_rel sc ctx hwf (.Integer ity) a_v (.Int out_i)
      (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity)) hrel_v ci.γt
  obtain ⟨H_ov, hres_ov, a_hi_ov, v_llbc_ov, hbr_ov, hnb_ov, hnbx_ov, _, _, Hown_ov, hsc_ov⟩ :=
    ers_inst_scalar_hi_of_rel sc ctx hwf .Bool a_ov (.Bool ov) .Bool hrel_ov ci.γt
  rcases hdestTy with ⟨τ_dest, hmap_d, heq_d⟩
  obtain ⟨ts_d, rfl, hlen_d, hel_d⟩ := symTy_eqUpToRegions_tuple_right heq_d
  have hτ_d_eq : τ_tup = .tuple ts_d := by
    cases ts_d with | nil => cases hlen_d | cons d0 ds =>
      cases ds with | nil => cases hlen_d | cons d1 ds2 =>
        cases ds2 with | cons _ _ => cases hlen_d | nil =>
          have e0 := symTy_eqUpToRegions_scalar_right (hel_d 0 τ_v d0 rfl rfl)
          have e1 := symTy_eqUpToRegions_scalar_right (hel_d 1 τ_ov d1 rfl rfl)
          subst e0 e1; rfl
  obtain ⟨t_dest, hcomp_dest⟩ := hdestCompat (.tuple ts_d) hmap_d
  rw [← hτ_d_eq] at hcomp_dest
  obtain ⟨id_t, tyApps_t, cArgs_t, trArgs_t, rty_t, fieldApps, hcomp_tup, htr_t, hnc_t, hres_t,
      hty_t_eq, hsz_t, hwf_t, _, hna_tup_eq, hconc_tup_eq, ⟨t0, hf0, hc0⟩, ⟨t1, hf1, hc1⟩⟩ :=
    ers_inst_checkedTuple_strip_resolve hwf hOvTup ity tupTy hwith hcomp_dest
  let t_tup := TyApp.poly id_t tyApps_t cArgs_t trArgs_t
  obtain ⟨rty0, _, _, hres0, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hc0
  obtain ⟨rty1, _, _, hres1, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hc1
  obtain ⟨Hconc_v, _⟩ := hsc_v t0 rty0 hc0 hres0
  obtain ⟨Hconc_ov, _⟩ := hsc_ov t1 rty1 hc1 hres1
  let Γ' : SymValTypedEnv T GF Eff pc := (wit_e.Γ.insert σ_v H_v a_hi_v).insert σ_ov H_ov a_hi_ov
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω₂ v_tup) := by
    have hvwf : ValWF krate false v_tup := (ValWF.tuple_iff _).mpr fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact ValWF.sym σ_v τ_v
      · rcases List.mem_cons.mp hm with rfl | hm'; · exact ValWF.sym σ_ov τ_ov; · cases hm'
    have hnd : (symsInVal v_tup).Nodup := by simp [v_tup, symsInVal, collectInVal, hne]
    have hp := StateWFWithPending.push_copy (v := v_tup) (pending := []) hwf_Ω₂
      hvwf rfl rfl (fun _ _ => by simp [v_tup, SymVal.countSymBRegion]) hnd
      (fun σ hm => by
        simp [v_tup, symsInVal, collectInVal] at hm
        intro hc; have hc' : σ ∈ Ω₂.allSyms := by
          rw [mem_allSyms_iff_containsSym]
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, e, he, hs⟩
          · exact Or.inl ⟨x, w, hx, SymState.containsValSym_imp_containsSym hs⟩
          · exact Or.inr (Or.inl ⟨u, w, hu, SymState.containsValSym_imp_containsSym hs⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
              cases e <;> simp [AbsProjEntry.containsSym] at hs ⊢ <;> exact SymState.containsValSym_imp_containsSym hs⟩⟩)
        rcases hm with rfl | rfl; exact hnot_v_all hc'; exact hnot_ov_all hc')
      (fun _ hm => by simp [v_tup, shrBorrowsInVal, collectInVal] at hm)
    simpa [pushPendingAnons_cons, pushPendingAnons_nil] using hp
  have hΓ_agree : ∀ σ, σ ∈ Ω₂.allSyms → Γ'.get? σ = wit_e.Γ.get? σ := fun σ hmem => by
    have hne1 : σ ≠ σ_v := fun h => hnot_v_all (h ▸ hmem)
    have hne2 : σ ≠ σ_ov := fun h => hnot_ov_all (h ▸ hmem)
    dsimp only [Γ']; rw [SymValTypedEnv.get?_insert_ne _ hne2, SymValTypedEnv.get?_insert_ne _ hne1]
  have hΓ_sb_agree : ∀ σ₀ e₀ σ, wit_e.Γ_symB.get? σ₀ = some e₀ →
      (e₀.valSym.containsSym σ = true ∨ e₀.inner.containsPlainSym σ = true) →
      Γ'.get? σ = wit_e.Γ.get? σ := fun σ₀ e₀ σ hg hmem => by
    have h1 := hevac_sb σ₀ e₀ hg
    have hne_s : ∀ {s}, s ∈ [σ_v, σ_ov] → σ ≠ s := fun hm heq => by
      subst heq
      rcases hmem with hv | hi
      · rw [(h1 σ hm).1] at hv; cases hv
      · obtain ⟨τ₀, hcp⟩ := os_containsPlainSym_iff_ContainsPlainSymTy.mp hi
        exact (h1 σ hm).2 τ₀ hcp
    dsimp only [Γ']
    rw [SymValTypedEnv.get?_insert_ne _ (hne_s (.tail _ (.head _))),
        SymValTypedEnv.get?_insert_ne _ (hne_s (.head _))]
  have hvals_agree : SymEnvValsAgreeOn Ω₂ env₂ env' := by
    refine ⟨fun σ hm τ => ?_, fun _ _ _ => rfl, rfl⟩
    have hne1 : σ ≠ σ_v := fun h => hnot_v_all (h ▸ hm)
    have hne2 : σ ≠ σ_ov := fun h => hnot_ov_all (h ▸ hm)
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne2), SymValEnv.insert_ne _ _ _ _ (Or.inl hne1)]
  have hvals_sb_all : ∀ σ, σ ∈ Ω₂.allSyms → ∀ τ, vals_symB' σ τ = wit_e.vals_symB σ τ := fun σ hm τ => by
    have hne1 : σ ≠ σ_v := fun h => hnot_v_all (h ▸ hm)
    have hne2 : σ ≠ σ_ov := fun h => hnot_ov_all (h ▸ hm)
    change (if σ == σ_v || σ == σ_ov then env'.vals σ τ else wit_e.vals_symB σ τ) = wit_e.vals_symB σ τ
    simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
  have hvals_sb_symB : ∀ σ₀ e₀ σ, wit_e.Γ_symB.get? σ₀ = some e₀ →
      (e₀.valSym.containsSym σ = true ∨ e₀.inner.containsPlainSym σ = true) →
      ∀ τ, vals_symB' σ τ = wit_e.vals_symB σ τ := fun σ₀ e₀ σ hg hmem τ => by
    have h1 := hevac_sb σ₀ e₀ hg
    have hne_s : ∀ {s}, s ∈ [σ_v, σ_ov] → σ ≠ s := fun hm heq => by
      subst heq
      rcases hmem with hv | hi
      · rw [(h1 σ hm).1] at hv; cases hv
      · obtain ⟨τ₀, hcp⟩ := os_containsPlainSym_iff_ContainsPlainSymTy.mp hi
        exact (h1 σ hm).2 τ₀ hcp
    change (if σ == σ_v || σ == σ_ov then env'.vals σ τ else wit_e.vals_symB σ τ) = wit_e.vals_symB σ τ
    simp [beq_false_of_ne (hne_s (.head _)), beq_false_of_ne (hne_s (.tail _ (.head _)))]
  have hstat_agree : ∀ ℓ τ, env'.vals.stat ℓ τ = env₂.vals.stat ℓ τ := fun _ _ => rfl
  have hev_p12 : ∀ {w τ_w a_w}, (∀ s, w.containsSym s = true → s ∈ Ω₂.allSyms) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env₂.vals w τ_w a_w →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (pushPendingAnon Ω₂ v_tup) env'.vals w τ_w a_w :=
    fun hsub hev => ers_inst_evalSymVal_congr_anons_stat (· ∈ Ω₂.allSyms) (fun _ h => h)
      (by simp [pushPendingAnon]) (by simp [pushPendingAnon]) (fun _ => by simp [pushPendingAnon])
      (fun ℓ t ht hf => by rw [ers_inst_findLoanShr?_pushPendingAnon_eq hwf_Ω₂.partialWF.uniqueLoanDefs rfl ℓ]; exact hf)
      (fun ℓ sh sn _ hr => by
        cases sh with
        | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
        | anonHole u C =>
          have hne_u : u ≠ Ω₂.freshAnon := fun heq => by
            subst heq; have hfr := Ω₂.freshAnon_isFresh
            simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymHole.read?, hfr] at hr
          simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne_u] using hr)
      hvals_agree.1 (fun _ _ => rfl) hsub hev
  have hev_gh12_ev : ∀ {w τ_w a_w} {σ_b e_b}, wit_e.Γ_symB.get? σ_b = some e_b →
      (∀ s, w.containsSym s = true → e_b.valSym.containsSym s = true ∨ e_b.inner.containsPlainSym s = true) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₂.withGhostStaticLoans wit_e.extShrLoans) wit_e.vals_symB w τ_w a_w →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig ((pushPendingAnon Ω₂ v_tup).withGhostStaticLoans wit_e.extShrLoans) vals_symB' w τ_w a_w := by
    intro w τ_w a_w σ_b e_b hg hsub hev
    have hcomm : (pushPendingAnon Ω₂ v_tup).withGhostStaticLoans wit_e.extShrLoans =
        pushPendingAnon (Ω₂.withGhostStaticLoans wit_e.extShrLoans) v_tup := by
      simp [SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
    rw [hcomm]
    let Q := fun s => s ∈ (Ω₂.withGhostStaticLoans wit_e.extShrLoans).allSyms ∨
      e_b.valSym.containsSym s = true ∨ e_b.inner.containsPlainSym s = true
    exact ers_inst_evalSymVal_congr_anons_stat Q (fun _ h => Or.inl h)
      (by simp [pushPendingAnon]) (by simp [pushPendingAnon]) (fun _ => by simp [pushPendingAnon])
      (fun ℓ t ht hf => by
        rw [ers_inst_findLoanShr?_pushPendingAnon_eq
          (by simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using hwf_Ω₂.partialWF.uniqueLoanDefs) rfl ℓ]
        exact hf)
      (fun ℓ sh sn _ hr => by
        cases sh with
        | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
        | anonHole u C =>
          have hne_u : u ≠ (Ω₂.withGhostStaticLoans wit_e.extShrLoans).freshAnon := fun heq => by
            subst heq; have hfr := (Ω₂.withGhostStaticLoans wit_e.extShrLoans).freshAnon_isFresh
            simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymHole.read?, hfr] at hr
          simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne_u] using hr)
      (fun σ hQ τ => by
        rcases hQ with hmem | hc
        · exact hvals_sb_all σ (by simpa [SymState.withGhostStaticLoans_allSyms_eq] using hmem) τ
        · exact hvals_sb_symB σ_b e_b σ hg hc τ)
      (fun _ _ => rfl) (fun σ hs => Or.inr (hsub σ hs)) hev
  have hcoh_fn : StateWF krate sc.opaqueAdts sc.ext Ω₂ →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω₂ wit_e.Γ wit_e.Γ_symB wit_e.S wit_e.L env₂ wit_e.vals_symB wit_e.extShrLoans →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (pushPendingAnon Ω₂ v_tup) Γ' wit_e.Γ_symB wit_e.S wit_e.L env' vals_symB' wit_e.extShrLoans := by
    intro _ hcoh0
    have hbinds_eq : ∀ σ, σ ∈ Ω₂.allSyms → ∀ H a, Γ'.Binds σ H a ↔ wit_e.Γ.Binds σ H a := fun σ hm H a => by
      simp only [SymValTypedEnv.Binds, hΓ_agree σ hm]
    have hbinds_sb_eq : ∀ σ₀ e₀ σ, wit_e.Γ_symB.get? σ₀ = some e₀ →
        (e₀.valSym.containsSym σ = true ∨ e₀.inner.containsPlainSym σ = true) →
        ∀ H a, Γ'.Binds σ H a ↔ wit_e.Γ.Binds σ H a := fun σ₀ e₀ σ hg hc H a => by
      simp only [SymValTypedEnv.Binds, hΓ_sb_agree σ₀ e₀ σ hg hc]
    refine { staticSigValid := fun gid entry hg => by
                simpa [StaticGlobalSigValid, pushPendingAnon, SymState.getStaticLoan?] using hcoh0.staticSigValid gid entry hg
              staticLoansWf := by simpa [pushPendingAnon] using hcoh0.staticLoansWf
              symCoherent := fun σ τ' hc => ?_, symBCoherent := fun σ τ' hc => ?_
              symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs => ?_
              symBInnerCoherent := fun σ_b e hcB hg => ?_
              pinCoherent := fun ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin => ?_
              sglobCoherent := hcoh0.sglobCoherent
              shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => ?_
              resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => ?_ }
    · have hnew_or : (σ = σ_v ∧ τ' = τ_v) ∨ (σ = σ_ov ∧ τ' = τ_ov) ∨ SymStateContainsEnvSymTy Ω₂ σ τ' := by
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, hs⟩
        · exact Or.inr (Or.inr (Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hs⟩))
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            cases hs with | tuple hm hs' =>
              rcases List.mem_cons.mp hm with rfl | hm'
              · cases hs'; exact Or.inl ⟨rfl, rfl⟩
              · rcases List.mem_cons.mp hm' with rfl | hm''; · cases hs'; exact Or.inr (Or.inl ⟨rfl, rfl⟩); · cases hm''
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hs⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hs⟩)))
      rcases hnew_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc0
      · exact Or.inl ⟨H_v, hres_v, a_hi_v, a_v,
          (SymValTypedEnv.binds_insert_ne _ hne H_ov a_hi_ov).mpr (SymValTypedEnv.binds_insert_self _ σ H_v a_hi_v),
          by dsimp only [env', SymExecEnv.insertVal]; rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne), SymValEnv.insert_self],
          hbr_v⟩
      · exact Or.inl ⟨H_ov, hres_ov, a_hi_ov, a_ov,
          SymValTypedEnv.binds_insert_self _ σ H_ov a_hi_ov,
          by dsimp only [env', SymExecEnv.insertVal]; rw [SymValEnv.insert_self],
          hbr_ov⟩
      · have hσ : σ ∈ Ω₂.allSyms := (mem_allSyms_iff_containsSym Ω₂ σ).mpr (by
          rcases hc0 with ⟨x, w, hx, hw⟩ | ⟨u, w, hu, hw⟩ | ⟨A, hA, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, sn, hm, hw⟩⟩
          · exact Or.inl ⟨x, w, hx, symValContainsSymTy_containsSym hw⟩
          · exact Or.inr (Or.inl ⟨u, w, hu, symValContainsSymTy_containsSym hw⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymTy_containsSym hw⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymTy_containsSym hw⟩⟩))
        rcases hcoh0.symCoherent σ τ' hc0 with ⟨H₀, hr₀, ah₀, al₀, hb, hgv, hbr⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, h1, h2, h3, h4, hbr⟩
        · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, (hbinds_eq σ hσ H₀ ah₀).mpr hb, by rw [hvals_agree.1 σ hσ τ']; exact hgv, hbr⟩
        · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, (hbinds_eq σ hσ H₀ ah₀).mpr hb,
            by rw [hvals_agree.1 σ hσ (.slice el)]; exact h1,
            by rw [hvals_agree.1 σ hσ (.array el len)]; exact h2, h3, h4, hbr⟩
    · have hc0 : SymStateContainsEnvSymBTy Ω₂ σ τ' := by
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, hs⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hs⟩
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            cases hs with | tuple hm hs' =>
              rcases List.mem_cons.mp hm with rfl | hm'
              · cases hs'
              · rcases List.mem_cons.mp hm' with rfl | hm''; · cases hs'; · cases hm''
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hs⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hs⟩)
      have hσ : σ ∈ Ω₂.allSyms := (mem_allSyms_iff_containsSym Ω₂ σ).mpr (by
        rcases hc0 with ⟨x, w, hx, hw⟩ | ⟨u, w, hu, hw⟩ | ⟨A, hA, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, sn, hm, hw⟩⟩
        · exact Or.inl ⟨x, w, hx, symValContainsSymBTy_containsSym hw⟩
        · exact Or.inr (Or.inl ⟨u, w, hu, symValContainsSymBTy_containsSym hw⟩)
        · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
        · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩))
      rcases hcoh0.symBCoherent σ τ' hc0 with ⟨e, a_l1, heq, hg, heqo, hgv, hev⟩ | ⟨el, len, e, asl, aarr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev⟩
      · exact Or.inl ⟨e, a_l1, heq, hg, heqo, by rw [hvals_agree.1 σ hσ τ']; exact hgv,
          hev_gh12_ev hg (fun _ hs => Or.inl hs) hev⟩
      · exact Or.inr ⟨el, len, e, asl, aarr, heq, rfl, heqo, hg,
          by rw [hvals_agree.1 σ hσ (.slice el)]; exact hsl,
          by rw [hvals_agree.1 σ hσ (.array el len)]; exact harr, hlen, hca,
          hev_gh12_ev hg (fun _ hs => Or.inl hs) hev⟩
    · have hc0 : Ω₂.containsSymB σ_b := by
        rcases hcB with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; simp [v_tup, SymVal.containsSymB] at hb
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
      have hcs' : e.valSym.containsSym σ = true ∨ e.inner.containsPlainSym σ = true :=
        hcs.imp symValContainsSymTy_containsSym os_containsPlainSym_iff_ContainsPlainSymTy.mpr
      rcases hcoh0.symBPlainSymCoherent σ_b e σ τ₀ hc0 hg hcs with
        ⟨H₀, hr₀, ah₀, al₀, hb, hv, hbr⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, hsl, harr, hlen, hca, hbr⟩
      · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, (hbinds_sb_eq σ_b e σ hg hcs' H₀ ah₀).mpr hb,
          by rw [hvals_sb_symB σ_b e σ hg hcs' τ₀]; exact hv, hbr⟩
      · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, (hbinds_sb_eq σ_b e σ hg hcs' H₀ ah₀).mpr hb,
          by rw [hvals_sb_symB σ_b e σ hg hcs' (.slice el)]; exact hsl,
          by rw [hvals_sb_symB σ_b e σ hg hcs' (.array el len)]; exact harr, hlen, hca, hbr⟩
    · have hc0 : Ω₂.containsSymB σ_b := by
        rcases hcB with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; simp [v_tup, SymVal.containsSymB] at hb
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
      exact SymBInnerCoherent_congr (fun s => e.valSym.containsSym s = true ∨ e.inner.containsPlainSym s = true)
        (fun hsub hev => hev_gh12_ev hg hsub hev) e.inner e.valSym e.origTy (fun _ hs => Or.inr hs)
        (hcoh0.symBInnerCoherent σ_b e hc0 hg)
    · have hr0 : h.read? Ω₂ = some (.loanShr ℓ_root snap) := by
        cases h with
        | localHole x C => simpa [SymHole.read?, pushPendingAnon] using hr
        | anonHole u₀ C =>
          by_cases hu_eq : u₀ = Ω₂.freshAnon
          · subst hu_eq; simp only [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
            have hcon := (SymValCtx.extract?_eq_some_iff C v_tup (.loanShr ℓ_root snap)).mp hr ▸
              SymVal.containsLoanShr_plug_self C (.loanShr ℓ_root snap)
            have : v_tup.hasLoans = true := SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)
            cases this
          · simpa [SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr
      obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ := hcoh0.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr0⟩ hpin
      exact ⟨τ_s, hres, a_l1, hbr, hev_p12 (fun s hs => (os_symHole_read?_loanShr_syms_in_state hr0).1 s hs) hev⟩
    · have hc0 : _ := by
        rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            cases hb with | tuple hm hb' =>
              rcases List.mem_cons.mp hm with rfl | hm'
              · cases hb'
              · rcases List.mem_cons.mp hm' with rfl | hm''; · cases hb'; · cases hm''
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
      rcases hcoh0.shrLoanSnapEval ℓ ty_b τ hc0 heq hcar with ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | h2 | h3
      · have hf2 : findLoanShr? (pushPendingAnon Ω₂ v_tup) ℓ = some t_loan := by
          rw [ers_inst_findLoanShr?_pushPendingAnon_eq hwf_Ω₂.partialWF.uniqueLoanDefs rfl ℓ]; exact hf
        have hr2 : t_loan.read? (pushPendingAnon Ω₂ v_tup) = some (.loanShr ℓ snap) := by
          cases t_loan with
          | symHole sh =>
            cases sh with
            | localHole x C => simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon] using hr
            | anonHole u C =>
              have hne_u : u ≠ Ω₂.freshAnon := fun heq => by
                subst heq; have hfr := Ω₂.freshAnon_isFresh
                simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymReadTarget.read?, SymHole.read?, hfr] at hr
              simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne_u] using hr
          | absHole aid idx _ => simpa [SymReadTarget.read?, pushPendingAnon] using hr
          | staticLoan _ _ _ | global _ _ => cases ht
        exact Or.inl ⟨t_loan, snap, hf2, ht, hr2, a_snap,
          hev_p12 (fun s hs => os_symReadTarget_read?_loanShr_syms_in_state hr s hs) hev⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩)
    · have hc0 : _ := by
        rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            cases hb with | tuple hm hb' =>
              rcases List.mem_cons.mp hm with rfl | hm'
              · cases hb'
              · rcases List.mem_cons.mp hm' with rfl | hm''; · cases hb'; · cases hm''
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
      obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := hcoh0.resLoanSnapEval ℓ ty_b τ hc0 heq hcar
      have hf2 : findLoanShr? (pushPendingAnon Ω₂ v_tup) ℓ = some t_loan := by
        rw [ers_inst_findLoanShr?_pushPendingAnon_eq hwf_Ω₂.partialWF.uniqueLoanDefs rfl ℓ]; exact hf
      have hr2 : t_loan.read? (pushPendingAnon Ω₂ v_tup) = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          cases sh with
          | localHole x C => simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon] using hr
          | anonHole u C =>
            have hne_u : u ≠ Ω₂.freshAnon := fun heq => by
              subst heq; have hfr := Ω₂.freshAnon_isFresh
              simp only [SymState.AnonFresh, SymState.getAnon?] at hfr; simp [SymReadTarget.read?, SymHole.read?, hfr] at hr
            simpa [SymReadTarget.read?, SymHole.read?, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne_u] using hr
        | absHole aid idx _ => simpa [SymReadTarget.read?, pushPendingAnon] using hr
        | staticLoan _ _ _ | global _ _ => cases ht
      exact ⟨t_loan, snap, hf2, ht, hr2, a_snap,
        hev_p12 (fun s hs => os_symReadTarget_read?_loanShr_syms_in_state hr s hs) hev⟩
  have hsb_fn : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ wit_e.Γ wit_e.Γ_symB wit_e.vals_symB env₂ →
      SymBLeafCoherent sc.env sc.ctx sc.bridge (pushPendingAnon Ω₂ v_tup) Γ' wit_e.Γ_symB vals_symB' env' := by
    intro hsb0
    refine ⟨fun s hs τ => ?_, fun ℓ ty hs => hsb0.2.1 ℓ ty (by simpa [pushPendingAnon, SymState.getStaticLoan?] using hs),
      fun σ e hc hg => ?_⟩
    · have hs_or : s = σ_v ∨ s = σ_ov ∨ s ∈ Ω₂.allSyms := by
        rw [mem_allSyms_iff_containsSym] at hs
        rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u, w, hu, hcs⟩ | ⟨A, hA, hcs⟩
        · exact Or.inr (Or.inr ((mem_allSyms_iff_containsSym Ω₂ s).mpr (Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hcs⟩)))
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            simp [v_tup, SymVal.containsSym] at hcs
            rcases hcs with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ((mem_allSyms_iff_containsSym Ω₂ s).mpr (Or.inr (Or.inl ⟨u, w, by
              simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hcs⟩))))
        · exact Or.inr (Or.inr ((mem_allSyms_iff_containsSym Ω₂ s).mpr (Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hcs⟩))))
      rcases hs_or with rfl | rfl | hm
      · change (if s == s || s == σ_ov then env'.vals s τ else wit_e.vals_symB s τ) = env'.vals s τ; simp
      · change (if s == σ_v || s == s then env'.vals s τ else wit_e.vals_symB s τ) = env'.vals s τ; simp
      · rw [hvals_sb_all s hm τ, hvals_agree.1 s hm τ]; exact hsb0.1 s hm τ
    · have hc0 : Ω₂.containsSymB σ := by
        rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
        · exact Or.inl ⟨x, w, by simpa [pushPendingAnon] using hx, hb⟩
        · by_cases hu_eq : u = Ω₂.freshAnon
          · subst hu_eq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu; simp [v_tup, SymVal.containsSymB] at hb
          · exact Or.inr (Or.inl ⟨u, w, by simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu, hb⟩)
        · exact Or.inr (Or.inr ⟨A, by simpa [pushPendingAnon] using hA, hAb⟩)
      have h0 := hsb0.2.2 σ e hc0 hg
      refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
      · have hne1 : s ≠ σ_v := fun h => by subst h; have h1 := (hevac_sb σ e hg s (.head _)).1; rw [symValContainsSymTy_containsSym hs] at h1; cases h1
        have hne2 : s ≠ σ_ov := fun h => by subst h; have h1 := (hevac_sb σ e hg s (.tail _ (.head _))).1; rw [symValContainsSymTy_containsSym hs] at h1; cases h1
        rcases h0.1 s τ₀ hs with ⟨H₀, hr₀, ah₀, al₀, hb, hv, hbr⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, hsl, harr, hlen, hca, hbr⟩
        · refine Or.inl ⟨H₀, hr₀, ah₀, al₀, (SymValTypedEnv.binds_insert_ne _ hne2 _ _).mpr ((SymValTypedEnv.binds_insert_ne _ hne1 _ _).mpr hb), ?_, hbr⟩
          change (if s == σ_v || s == σ_ov then env'.vals s τ₀ else wit_e.vals_symB s τ₀) = some al₀
          simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hv]
        · refine Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, (SymValTypedEnv.binds_insert_ne _ hne2 _ _).mpr ((SymValTypedEnv.binds_insert_ne _ hne1 _ _).mpr hb), ?_, ?_, hlen, hca, hbr⟩
          · change (if s == σ_v || s == σ_ov then env'.vals s (.slice el) else wit_e.vals_symB s (.slice el)) = some asl
            simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hsl]
          · change (if s == σ_v || s == σ_ov then env'.vals s (.array el len) else wit_e.vals_symB s (.array el len)) = some aarr
            simp [beq_false_of_ne hne1, beq_false_of_ne hne2, harr]
      · have hne1 : s ≠ σ_v := fun h => by subst h; exact (hevac_sb σ e hg s (.head _)).2 τ₀ hs
        have hne2 : s ≠ σ_ov := fun h => by subst h; exact (hevac_sb σ e hg s (.tail _ (.head _))).2 τ₀ hs
        rcases h0.2 s τ₀ hs with ⟨H₀, hr₀, ah₀, al₀, hb, hv, hbr⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, hsl, harr, hlen, hca, hbr⟩
        · refine Or.inl ⟨H₀, hr₀, ah₀, al₀, (SymValTypedEnv.binds_insert_ne _ hne2 _ _).mpr ((SymValTypedEnv.binds_insert_ne _ hne1 _ _).mpr hb), ?_, hbr⟩
          change (if s == σ_v || s == σ_ov then env'.vals s τ₀ else wit_e.vals_symB s τ₀) = some al₀
          simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hv]
        · refine Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, (SymValTypedEnv.binds_insert_ne _ hne2 _ _).mpr ((SymValTypedEnv.binds_insert_ne _ hne1 _ _).mpr hb), ?_, ?_, hlen, hca, hbr⟩
          · change (if s == σ_v || s == σ_ov then env'.vals s (.slice el) else wit_e.vals_symB s (.slice el)) = some asl
            simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hsl]
          · change (if s == σ_v || s == σ_ov then env'.vals s (.array el len) else wit_e.vals_symB s (.array el len)) = some aarr
            simp [beq_false_of_ne hne1, beq_false_of_ne hne2, harr]
  let v_llbc_tup : LLBCVal := .tuple [v_llbc_v, v_llbc_ov]
  icases ers_inst_push_plain_bodyPending ci.γt ci.γf fr wit_e extHook (v_new := v_tup) (τ_new := τ_tup)
      (t_new := t_tup) (v_llbc := v_llbc_tup) (Γ' := Γ') vals_symB'
      rfl rfl rfl rfl hwf_next hΓ_agree hΓ_sb_agree hcoh_fn hsb_fn hvals_agree hstat_agree hstab $$ Hbody_e with
    ⟨%wit₃, %⟨_, hΓ₃, _, _, hτ₃, ht₃, hl₃, _⟩, Hbody₃⟩
  have hov₃ : ⊢@{IProp GF}
      OwnValLoanFrac sc.env wit₃.L wit₃.Γ wit₃.Γ_symB wit₃.S ci.γt (wit₃.F_anon Ω₂.freshAnon)
        v_tup τ_tup v_llbc_tup := by
    iintro _
    iapply (OwnValLoanFrac_tuple_iff sc.env wit₃.L wit₃.Γ wit₃.Γ_symB wit₃.S ci.γt (wit₃.F_anon Ω₂.freshAnon)
      [.sym σ_v τ_v, .sym σ_ov τ_ov] [τ_v, τ_ov] [v_llbc_v, v_llbc_ov]).mpr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    unfold OwnValLoanFracList
    have hb1 : wit₃.Γ.Binds σ_v H_v a_hi_v := hΓ₃ ▸
      (SymValTypedEnv.binds_insert_ne _ hne H_ov a_hi_ov).mpr (SymValTypedEnv.binds_insert_self _ σ_v H_v a_hi_v)
    have hb2 : wit₃.Γ.Binds σ_ov H_ov a_hi_ov := hΓ₃ ▸ SymValTypedEnv.binds_insert_self _ σ_ov H_ov a_hi_ov
    ihave #Ho1 := Hown_v $$ []; ihave #Ho2 := Hown_ov $$ []
    isplitr
    · iapply (OwnValLoanFrac_sym_iff sc.env wit₃.L wit₃.Γ wit₃.Γ_symB wit₃.S ci.γt
        ((wit₃.F_anon Ω₂.freshAnon).atIdx 0) σ_v τ_v τ_v v_llbc_v a_hi_v hb1 hres_v).mpr
      iexact Ho1
    · isplitr
      · iapply (OwnValLoanFrac_sym_iff sc.env wit₃.L wit₃.Γ wit₃.Γ_symB wit₃.S ci.γt
          (((wit₃.F_anon Ω₂.freshAnon).atIdx 1)) σ_ov τ_ov τ_ov v_llbc_ov a_hi_ov hb2 hres_ov).mpr
        iexact Ho2
      · itrivial
  have hconc₃ : ⊢@{IProp GF} concretizesApp ctx.κ t_tup v_llbc_tup (.Tuple [.Int out_i, .Bool ov]) 64 := by
    iintro _
    rw [hconc_tup_eq [v_llbc_v, v_llbc_ov] [.Int out_i, .Bool ov]]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · cases hf_eq : fieldApps with
      | nil => rw [hf_eq] at hf0; cases hf0
      | cons fa₀ rest =>
        cases rest with
        | nil => rw [hf_eq] at hf1; cases hf1
        | cons fa₁ rest2 =>
          have ht0 : fa₀ = t0 := by simpa [hf_eq] using hf0
          have ht1 : fa₁ = t1 := by simpa [hf_eq] using hf1
          have hr_len : rest2 = [] := by
            have := congrArg List.length hf_eq; simp only [List.length_cons] at this
            cases rest2 <;> simp_all
          subst hr_len ht0 ht1
          unfold concretizesList; ihave #Hc_v := Hconc_v $$ []; ihave #Hc_ov := Hconc_ov $$ []
          isplitr; · iexact Hc_v; isplitr; · iexact Hc_ov; itrivial
    · iexact Hvv_tup
  have hna₃ : ⊢@{IProp GF} (evalTyAppPreds ctx.κ t_tup).ownNoAddr ci.γt v_llbc_tup := by
    iintro _; rw [hna_tup_eq ci.γt [v_llbc_v, v_llbc_ov]]
    isplitr; · ipureintro; rfl
    cases hf_eq : fieldApps with
    | nil => rw [hf_eq] at hf0; cases hf0
    | cons fa₀ rest =>
      cases rest with
      | nil => rw [hf_eq] at hf1; cases hf1
      | cons fa₁ rest2 =>
        have ht0 : fa₀ = t0 := by simpa [hf_eq] using hf0
        have ht1 : fa₁ = t1 := by simpa [hf_eq] using hf1
        have hr_len : rest2 = [] := by
          have := congrArg List.length hf_eq; simp only [List.length_cons] at this
          cases rest2 <;> simp_all
        subst hr_len ht0 ht1
        unfold evalOwnNoAddrList; ihave #Hc_v := Hconc_v $$ []; ihave #Hc_ov := Hconc_ov $$ []
        isplitr; · iapply Hc_v.2; isplitr; · iapply Hc_ov.2; itrivial
  have hnoSafe : tupTy.hasNoSafePtrs = true := by
    obtain ⟨al_w, _, hw_ret⟩ := ers_integerTy_withOverflow_ret (T := T) h8 ity
    rw [hw_ret, Specr.ITree.pure.injEq] at hwith; subst hwith
    simp [Ty.hasNoSafePtrs, tyFieldListHasSafePtr, tyHasSafePtr]
  ihave Hov₃ := hov₃ $$ []; ihave #Hconc₃ := hconc₃ $$ []; ihave Hna₃ := hna₃ $$ []
  have hpend_emp : ⊢@{IProp GF}
      PendingRuntimeMatch sc ci TermPost wit_e.L wit_e.Γ wit_e.Γ_symB wit_e.S
        wit_e.anonTy? wit_e.anonApp? wit_e.F_anon wit_e.llbcAnon Ω₂ [] := by
    unfold PendingRuntimeMatch; iintro _; itrivial
  ihave Hpend₀ := hpend_emp $$ []
  rw [← hty_t_eq] at Hvv_tup hnoSafe hwf_t ⊢
  exact CharonSimInvPending_snoc_noSafePtrs hbase hNoUb wit_e wit₃ rfl
    (fun _ hu => False.elim (by cases hu))
    hτ₃ ht₃ hl₃
    hcomp_tup htr_t hnc_t hres_t hsz_t hwf_t hnoSafe rfl
    (by simp [v_llbc_tup]) (by simp [v_llbc_tup, LLBCVal.hasOuterLoan])
    (by simp [v_llbc_tup, LLBCVal.hasNoBot, hnb_v, hnb_ov])
    (by simp [v_llbc_tup, LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [v_llbc_tup, LLBCVal.hasNoOuterAdt]))
    (fun _ _ h => by cases h)
    $$ Hbody₃ Hpend₀ Hov₃ Hconc₃ Hna₃ Hvv_tup Hpool Hext


end ModeBScalarRepacks

end Aeneas.IrisWP
