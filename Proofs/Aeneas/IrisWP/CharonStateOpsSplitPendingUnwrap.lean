/-
  Phase-2 SplitPending `SymTyAppCompat` Place/Val Unwrapping & Sizedness Helpers
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingUnwrap`, Milestone `M50`).

  Companion module importing `CharonStateOpsSplitPendingSupply` and imported by
  `CharonStateOpsSplitPendingHooks` (keeping every `SplitPending*` module strictly `≤ 3,450` LoC
  with `0` `sorry` and `0` banned tokens):
  - `sp_unwrap_{box,refMut,refMut_borrowRes,refShr,structTuple,structAdt,enumAdt,array,plain_symB_to_arg}`,
  - `sp_compat_resolve?_sized`, `sp_isUnsizedTarget_false_of_{compat,layout}`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingSupply

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section SplitPendingUnwrapSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_unwrap_box_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (innerTy : SymTy)
    (hcomp : SymTyAppCompat sc.env τ t_sub) (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hτ : τ = .box innerTy) (p_sub : MrPlace) (p_heap : MrPlace) (iv : LLBCVal) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.box p_heap iv) ⊢@{IProp GF}
      ∃ (t_in : TyApp) (rty_out irty : ResolvedTy) (bid : AllocId) (sz : Size) (al : Align),
        ⌜SymTyAppCompat sc.env innerTy t_in ∧ TyApp.TraitRefsWf T pc.env.prog t_in ∧
          TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧
          TyApp.resolve? T pc sc.env.hκ.toInstCtx t_in false 64 = .ok irty ∧
          irty.ty.layout? T = some (.Sized sz al) ∧
          p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧ al.isAligned p_heap.ptr.thin_pointer.addr = true⌝ ∗
        live_place_pts T pc.env p_sub (.own 1) (.Ptr p_heap.ptr) rty_out.ty ∗
        stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p_heap iv := by
  revert htr hτ
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro htr hτ
    have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.box p_heap iv)).1.trans ?_
    refine (ih htr_a hτ).trans ?_
    iintro ⟨%t_in, %rty_out, %irty, %bid, %sz, %al, %hp, Hpts, Hstk, Hin⟩
    rw [hres_a] at hp; cases hp.2.2.1
    iexists t_in, rty, irty, bid, sz, al; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hres, hp.2.2.2⟩; iframe Hpts Hstk Hin
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm _ _ _ _ ih =>
    intro htr hτ
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm, ← evalTyAppPreds_ownPlace]
    refine (ih htr_mid hτ).trans ?_
    iintro ⟨%t_in, %rty_out, %irty, %bid, %sz, %al, %hp, Hpts, Hstk, Hin⟩
    rw [hrm] at hp; cases hp.2.2.1
    iexists t_in, rty, irty, bid, sz, al; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hres, hp.2.2.2⟩; iframe Hpts Hstk Hin
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro htr hτ; have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    refine (hfOwn γt p_sub (.box p_heap iv)).1.trans ((ih htr_b hτ).trans ?_)
    iintro ⟨%t_in, %rty_out, %irty, %bid, %sz, %al, %hp, Hpts, Hstk, Hin⟩
    rw [hres_b] at hp; cases hp.2.2.1
    iexists t_in, rty, irty, bid, sz, al; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hres, hp.2.2.2⟩
    rw [← heq_ty]; iframe Hpts Hstk Hin
  | @box i_t id tyApps cArgs trArgs rty rTys rTrs inner _ _ _ hres hrl htrs hgp _ hcomp_in =>
    intro htr hτ; injection hτ with h1; subst h1
    have htr_in : TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    obtain ⟨irty, hres_in⟩ := hcomp_in.resolve?_ok
    rw [evalTyAppPreds_poly_ownPlace_box sc.env.hκ.toInstCtx hres hrl htrs hgp]
    iintro ⟨%bid, %sz, %al, %⟨hp1, hp2, hp3, hp4, hp5, hlay⟩, Hpts, Hstk, Hin⟩
    rw [hres_in] at hlay
    iexists (.poly inner tyApps cArgs trArgs), rty, irty, bid, sz, al
    isplitr; · ipureintro; exact ⟨hcomp_in, htr_in, hres, hres_in, hlay, hp1, hp2, hp3, hp4, hp5⟩
    iframe Hpts Hstk Hin
  | @adtBox i_t id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt mConsts' rTraits' inner _ _
      hres hrl htrs hgp hadt hna hct hnone hbox ht0 _ hcomp_in =>
    intro htr hτ; injection hτ with h1; subst h1
    have htr_in : TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    obtain ⟨irty, hres_in⟩ := hcomp_in.resolve?_ok
    rw [evalTyAppPreds_poly_ownPlace_adtBox sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbox ht0]
    iintro ⟨%bid, %sz, %al, %⟨hp1, hp2, hp3, hp4, hp5, hlay⟩, Hpts, Hstk, Hin⟩
    rw [hres_in] at hlay
    iexists (.poly inner tyApps cArgs trArgs), rty, irty, bid, sz, al
    isplitr; · ipureintro; exact ⟨hcomp_in, htr_in, hres, hres_in, hlay, hp1, hp2, hp3, hp4, hp5⟩
    iframe Hpts Hstk Hin
  | hiResolved hleaf₀ heq₀ =>
    intro _ hτ; exfalso; rw [hτ] at heq₀; cases ‹SymTy› with | box _ => cases hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
  | patternSym _ _ | structTuple _ | structAdt _ | enumAdt _ | array _ | refMut _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro _ hτ; cases hτ

theorem sp_unwrap_refMut_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc) (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (ρ : RegionVar) (innerTy : SymTy)
    (hcomp : SymTyAppCompat sc.env τ t_sub) (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hτ : τ = .ref ρ innerTy .Mut) (p_sub : MrPlace) (ℓ' : LLBC.Loan) (v_in : LLBCVal) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.borrowMut ℓ' v_in) ⊢@{IProp GF}
      ∃ (t_in : TyApp) (rty_ref rty_in : ResolvedTy) (pt : PointeeInfo) (p_in : MrPlace),
        ⌜SymTyAppCompat sc.env innerTy t_in ∧ TyApp.TraitRefsWf T pc.env.prog t_in ∧
          TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_ref ∧
          TyApp.resolve? T pc sc.env.hκ.toInstCtx t_in false 64 = .ok rty_in ∧
          rty_ref.ty = .Ptr (.Ref .Mutable pt) ∧ rty_in.ty.layout? T = some pt.layout ∧
          (∀ (H_u : HiTyRel T GF Eff pc), sc.env.resolve? innerTy = some H_u →
            pt = H_u.semInterp.resolvedTy.pointee)⌝ ∗
        live_place_pts T pc.env p_sub (.own 1) (.Ptr p_in.ptr) rty_ref.ty ∗
        (ℓ' ↦addr p_in) ∗
        (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p_in v_in := by
  revert htr hτ
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro htr hτ; have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.borrowMut ℓ' v_in)).1.trans ?_
    refine (ih htr_a hτ).trans ?_
    iintro ⟨%t_in, %rty_ref, %rty_in, %pt, %p_in, %hp, Hpts, Haddr, Hin⟩
    rw [hres_a] at hp
    iexists t_in, rty, rty_in, pt, p_in; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hres, hp.2.2.2⟩; iframe Hpts Haddr Hin
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro htr hτ
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih htr_mid hτ).trans ?_
    iintro ⟨%t_in, %rty_ref, %rty_in, %pt, %p_in, %hp, Hpts, Haddr, Hin⟩
    rw [hrm'] at hp
    iexists t_in, rty, rty_in, pt, p_in; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hres, hp.2.2.2⟩; iframe Hpts Haddr Hin
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro htr hτ; have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    refine (hfOwn γt p_sub (.borrowMut ℓ' v_in)).1.trans ((ih htr_b hτ).trans ?_)
    iintro ⟨%t_in, %rty_ref, %rty_in, %pt, %p_in, %hp, Hpts, Haddr, Hin⟩
    rw [hres_b] at hp; cases hp.2.2.1
    iexists t_in, rty, rty_in, pt, p_in; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hres, hp.2.2.2.1, heq_ty.symm.trans hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    rw [← heq_ty]; iframe Hpts Haddr Hin
  | @refMut ρ₀ i₀ id tyApps cArgs trArgs rty rTys rTrs inner _ _ hres hrl htrs hgp _ hcomp_in =>
    intro htr hτ; injection hτ with _ h2 _; subst h2
    have htr_in : TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    obtain ⟨rty_in, hres_in⟩ := hcomp_in.resolve?_ok
    obtain ⟨pt, href, hlay⟩ := hstaticWf.hRefLayout id tyApps cArgs trArgs .Mutable inner rty rty_in hres hgp hres_in
    rw [evalTyAppPreds_poly_ownPlace_refMut sc.env.hκ.toInstCtx hres hrl htrs hgp]
    iintro ⟨%p_in, Hpts, Haddr, Hin⟩
    iexists (.poly inner tyApps cArgs trArgs), rty, rty_in, pt, p_in
    isplitr
    · ipureintro; refine ⟨hcomp_in, htr_in, hres, hres_in, href, hlay, fun H_u hru => ?_⟩
      have hpt2 := hstaticWf.hRefPointee id tyApps cArgs trArgs .Mutable inner rty innerTy H_u hres hgp hcomp_in hru
      rw [href] at hpt2; injection hpt2 with hpt3; cases hpt3; rfl
    iframe Hpts Haddr Hin
  | hiResolved hleaf₀ heq₀ =>
    intro _ hτ; exfalso; rw [hτ] at heq₀; cases ‹SymTy› with | ref _ _ _ => cases hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
  | patternSym _ _ | structTuple _ | structAdt _ | enumAdt _ | array _ | box _ | adtBox _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro _ hτ; cases hτ

private theorem sp_except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem sp_scalarResolved_bind_ty_eq (T' : Type) [Target T'] (ty : _root_.MiniRust.Ty) (inh : Bool := true)
    {f : ResolvedTy → ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T' | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      Pure.pure (f r) : Except String ResolvedTy) = .ok rty)
    (hf : ∀ r, (f r).ty = r.ty := by intro _; rfl) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := sp_except_bind_ok hr
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; rw [hf]
  cases hlay : ty.layout? T' with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr0
  | some _ => simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr0; subst hr0; rfl

theorem sp_unwrap_refMut_borrowRes_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (ρ : RegionVar) (innerTy : SymTy)
    (hcomp : SymTyAppCompat sc.env τ t_sub)
    (hτ : τ = .ref ρ innerTy .Mut) (p_sub : MrPlace) (ℓ_w : LLBC.Loan) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.borrowRes ℓ_w) ⊢@{IProp GF}
      ∃ (rty_ref : ResolvedTy) (pt : PointeeInfo) (p_wide : MrPlace),
        ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_ref ∧
          rty_ref.ty = .Ptr (.Ref .Mutable pt)⌝ ∗
        live_place_pts T pc.env p_sub (.own 1) (.Ptr p_wide.ptr) rty_ref.ty ∗
        (ℓ_w ↦addr p_wide) := by
  revert hτ
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro hτ
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.borrowRes ℓ_w)).1.trans ?_
    refine (ih hτ).trans ?_
    iintro ⟨%rty_r, %pt, %p_w, %hp, Hpts, Haddr⟩
    rw [hres_a] at hp; cases hp.1
    iexists rty, pt, p_w; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpts Haddr
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro hτ
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih hτ).trans ?_
    iintro ⟨%rty_r, %pt, %p_w, %hp, Hpts, Haddr⟩
    rw [hrm'] at hp; cases hp.1
    iexists rty, pt, p_w; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpts Haddr
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro hτ
    refine (hfOwn γt p_sub (.borrowRes ℓ_w)).1.trans ((ih hτ).trans ?_)
    iintro ⟨%rty_r, %pt, %p_w, %hp, Hpts, Haddr⟩
    rw [hres_b] at hp; cases hp.1
    iexists rty, pt, p_w; isplitr; · ipureintro; exact ⟨hres, heq_ty.symm.trans hp.2⟩; rw [← heq_ty]; iframe Hpts Haddr
  | @refMut ρ₀ i₀ id tyApps cArgs trArgs rty rTys rTrs inner _ _ hres hrl htrs hgp _ _ =>
    intro hτ; injection hτ with _ h2 _; subst h2
    obtain ⟨pt, href⟩ : ∃ pt, rty.ty = .Ptr (.Ref .Mutable pt) := by
      have hres' := hres; rw [TyApp.resolve?_polyWith pc sc.env.hκ.toInstCtx true id tyApps cArgs trArgs false 64, hrl] at hres'
      dsimp only [bind, Except.bind] at hres'; rw [htrs] at hres'
      unfold MiniRust.Poly.resolvePoly? at hres'; rw [hgp] at hres'; dsimp only [bind, Except.bind] at hres'
      split at hres'
      · cases hres'
      · rename_i rIn _; exact ⟨rIn.pointee, sp_scalarResolved_bind_ty_eq T (.Ptr (.Ref .Mutable rIn.pointee)) rIn.pointee.inhabited hres'⟩
    rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes sc.env.hκ.toInstCtx hres hrl htrs hgp γt p_sub ℓ_w]
    iintro ⟨%p_w, Hpts, Haddr⟩
    iexists rty, pt, p_w; isplitr; · ipureintro; exact ⟨hres, href⟩; iframe Hpts Haddr
  | hiResolved hleaf₀ heq₀ =>
    intro hτ; exfalso; rw [hτ] at heq₀; cases ‹SymTy› with | ref _ _ _ => cases hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
  | patternSym _ _ | structTuple _ | structAdt _ | enumAdt _ | array _ | box _ | adtBox _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro hτ; cases hτ

theorem sp_unwrap_refShr_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc) (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (ρ : RegionVar) (innerTy : SymTy) {H_s : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat sc.env τ t_sub) (hτ : τ = .ref ρ innerTy .Shared)
    (hres_in : sc.env.resolve? innerTy = some H_s)
    (p_sub : MrPlace) (v_sub : LLBCVal) (hne : v_sub ≠ .bot) (hno : v_sub.hasOuterLoan = false) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub ⊢@{IProp GF}
      ∃ (ℓ_shr : LLBC.Loan) (p_shr : MrPlace) (rty_out : ResolvedTy),
        ⌜v_sub = .borrowShr ℓ_shr ∧
          TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧
          rty_out.ty = .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee)⌝ ∗
        live_place_pts T pc.env p_sub (.own 1) (.Ptr p_shr.ptr) (.Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee)) ∗
        (ℓ_shr ↦addr p_shr) := by
  revert hτ
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro hτ
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub v_sub).1.trans ?_
    refine (ih hτ).trans ?_
    iintro ⟨%ℓ_s, %p_s, %rty_a, %⟨hv, hra, htya⟩, Hpts, Haddr⟩
    rw [hres_a] at hra; cases hra
    iexists ℓ_s, p_s, rty; isplitr; · ipureintro; exact ⟨hv, hres, htya⟩; iframe Hpts Haddr
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro hτ
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih hτ).trans ?_
    iintro ⟨%ℓ_s, %p_s, %rty_a, %⟨hv, hra, htya⟩, Hpts, Haddr⟩
    rw [hrm'] at hra; cases hra
    iexists ℓ_s, p_s, rty; isplitr; · ipureintro; exact ⟨hv, hres, htya⟩; iframe Hpts Haddr
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro hτ
    refine (hfOwn γt p_sub v_sub).1.trans ((ih hτ).trans ?_)
    iintro ⟨%ℓ_s, %p_s, %rty_a, %⟨hv, hra, htya⟩, Hpts, Haddr⟩
    rw [hres_b] at hra; cases hra
    iexists ℓ_s, p_s, rty; isplitr; · ipureintro; exact ⟨hv, hres, heq_ty.symm.trans htya⟩; iframe Hpts Haddr
  | @refShr ρ₀ i₀ id tyApps cArgs trArgs rty rTys rTrs inner _ _ hres hrl htrs hgp _ hcomp_in =>
    intro hτ; injection hτ with _ h2 _; subst h2
    have hpt := hstaticWf.hRefPointee id tyApps cArgs trArgs .Immutable inner rty i₀ H_s hres hgp hcomp_in hres_in
    rw [evalTyAppPreds_poly_ownPlace_refShr sc.env.hκ.toInstCtx hres hrl htrs hgp γt p_sub hne hno, hpt]
    iintro ⟨%ℓ_s, %p_s, %hv, Hpts, Haddr⟩
    iexists ℓ_s, p_s, rty; isplitr; · ipureintro; exact ⟨hv, hres, hpt⟩; iframe Hpts Haddr
  | hiResolved hleaf₀ heq₀ =>
    intro hτ; exfalso; rw [hτ] at heq₀; cases ‹SymTy› with | ref _ _ _ => cases hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
  | patternSym _ _ | structTuple _ | structAdt _ | enumAdt _ | array _ | box _ | adtBox _ | refMut _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro hτ; cases hτ

theorem sp_unwrap_structTuple_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (τs : List SymTy)
    (hcomp : SymTyAppCompat sc.env τ t_sub) (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hτ : τ = .tuple τs) (p_sub : MrPlace) (vs : List LLBCVal) (hlen : vs.length = τs.length) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.tuple vs) ⊢@{IProp GF}
      ∃ (rty_out : ResolvedTy) (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
        (fieldApps : List TyApp) (id : AllocId) (off : Offset),
        ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧
          rty_out.ty = .Tuple sizedFields head none ∧
          (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog ∧
          tupleFieldsAligned T p_sub sizedFields = true ∧
          vs.length = sizedFields.length ∧ fieldApps.length = τs.length ∧
          (∀ i τᵢ ti, τs[i]? = some τᵢ → fieldApps[i]? = some ti →
            SymTyAppCompat sc.env τᵢ ti ∧ TyApp.TraitRefsWf T pc.env.prog ti) ∧
          (∀ i ti off_i fty_i, fieldApps[i]? = some ti → sizedFields[i]? = some (off_i, fty_i) →
            ∃ rty_i subSz subAl, TyApp.resolve? T pc sc.env.hκ.toInstCtx ti false 64 = .ok rty_i ∧ rty_i.ty = fty_i ∧
              fty_i.layout? T = some (.Sized subSz subAl))⌝ ∗
        place_meta T p_sub (.Tuple sizedFields head none) id off ∗
        evalOwnPlaceFieldList sc.env.hκ.toInstCtx (evalTyAppPreds sc.env.hκ.toInstCtx) fieldApps p_sub sizedFields γt vs 64 ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs) := by
  revert htr hτ
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro htr hτ; have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.tuple vs)).1.trans ((ih htr_a hτ).trans ?_)
    iintro ⟨%rty_o, %sf, %hd, %fa, %id', %off, %hp, Hpm, Hfl, Hgaps⟩
    rw [hres_a] at hp; cases hp.1
    iexists rty, sf, hd, fa, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hfl Hgaps
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro htr hτ
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih htr_mid hτ).trans ?_
    iintro ⟨%rty_o, %sf, %hd, %fa, %id', %off, %hp, Hpm, Hfl, Hgaps⟩
    rw [hrm'] at hp; cases hp.1
    iexists rty, sf, hd, fa, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hfl Hgaps
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro htr hτ; have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    refine (hfOwn γt p_sub (.tuple vs)).1.trans ((ih htr_b hτ).trans ?_)
    iintro ⟨%rty_o, %sf, %hd, %fa, %id', %off, %hp, Hpm, Hfl, Hgaps⟩
    rw [hres_b] at hp; cases hp.1
    iexists rty, sf, hd, fa, id', off; isplitr; · ipureintro; exact ⟨hres, heq_ty.symm.trans hp.2.1, hp.2.2⟩; iframe Hpm Hfl Hgaps
  | @structTuple τs₀ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs'
      adt fields mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct
      hnone hnotBox hnotUC htup hnp hlen1 hlen2 hlay_fields hcompat_fields =>
    intro htr hτ; injection hτ with h1; subst h1
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_subTrs := TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt
    have hwf_t : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog :=
      htup ▸ (TyApp.resolve?_wf pc sc.env.hκ.toInstCtx htr hres).toCore.ty_wf
    have hlen_p : vs.length = sizedFields.length ∧ vs.length = fields.length := ⟨hlen.trans hlen1, hlen.trans hlen2⟩
    have hal : tupleFieldsAligned T p_sub sizedFields = true := by
      by_cases ha : tupleFieldsAligned T p_sub sizedFields = true; exact ha
      have hfal : tupleFieldsAligned T p_sub sizedFields = false := Bool.eq_false_iff.mpr ha
      exfalso; ihave %hf : False := by
        rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup,
          Bool.false_eq_true, ↓reduceIte, hlen_p.1, hlen_p.1.symm.trans hlen_p.2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
        iintro ⟨%mvs, _, Hpts, _⟩; icases live_place_pts_tuple_aligned pc.env p_sub (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hh
        ipureintro; have h2 := tupleFieldsAligned_of_nonPacked T p_sub sizedFields head (htup ▸ hnp) hh; rw [h2] at ha; exact ha rfl
      exact hf
    rw [evalTyAppPreds_poly_ownPlace_struct_aligned sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup γt p_sub vs hlen_p hal]
    iintro ⟨%id, %off, Hpm, Hfl, Hgaps⟩
    let fieldApps := fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
    iexists rty, sizedFields, head, fieldApps, id, off
    isplitr
    · ipureintro; refine ⟨hres, htup, hwf_t, hal, hlen_p.1, by simp [fieldApps, hlen2], fun i τᵢ ti hτi hti => ?_, fun i ti off_i fty_i hti hsi => ?_⟩
      · refine ⟨hcompat_fields i τᵢ ti hτi hti, ?_⟩
        have hm := List.mem_of_getElem? hti; simp only [fieldApps, List.mem_map] at hm
        rcases hm with ⟨fid, _, rfl⟩; exact (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, htr_subTrs⟩
      · obtain ⟨rty_i, subSz, subAl, hr, hty, hlay_i, _⟩ := hlay_fields i ti off_i fty_i hti hsi
        exact ⟨rty_i, subSz, subAl, hr, hty, hty ▸ hlay_i⟩
    · rw [htup]; iframe Hpm Hfl Hgaps
  | hiResolved hleaf₀ heq₀ =>
    intro _ hτ; exfalso; rw [hτ] at heq₀; cases ‹SymTy› with | tuple _ => cases hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
  | patternSym _ _ | structAdt _ | enumAdt _ | array _ | box _ | adtBox _ | refMut _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro _ hτ; cases hτ

theorem sp_unwrap_structAdt_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (id_s : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (fTys : List SymTy)
    (hcomp : SymTyAppCompat sc.env τ t_sub) (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hτ : τ = .adt id_s rs ts cs trs)
    (hstruct : structFieldSymTys? sc.env.krate id_s rs ts cs trs = some fTys)
    (hnop : id_s ∉ sc.opaqueAdts)
    (p_sub : MrPlace) (vs : List LLBCVal) (hlen : vs.length = fTys.length) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.tuple vs) ⊢@{IProp GF}
      ∃ (rty_out : ResolvedTy) (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
        (fieldApps : List TyApp) (id : AllocId) (off : Offset),
        ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧
          rty_out.ty = .Tuple sizedFields head none ∧
          (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog ∧
          tupleFieldsAligned T p_sub sizedFields = true ∧
          vs.length = sizedFields.length ∧ fieldApps.length = fTys.length ∧
          (∀ i τᵢ ti, fTys[i]? = some τᵢ → fieldApps[i]? = some ti →
            SymTyAppCompat sc.env τᵢ ti ∧ TyApp.TraitRefsWf T pc.env.prog ti) ∧
          (∀ i ti off_i fty_i, fieldApps[i]? = some ti → sizedFields[i]? = some (off_i, fty_i) →
            ∃ rty_i subSz subAl, TyApp.resolve? T pc sc.env.hκ.toInstCtx ti false 64 = .ok rty_i ∧ rty_i.ty = fty_i ∧
              fty_i.layout? T = some (.Sized subSz subAl))⌝ ∗
        place_meta T p_sub (.Tuple sizedFields head none) id off ∗
        evalOwnPlaceFieldList sc.env.hκ.toInstCtx (evalTyAppPreds sc.env.hκ.toInstCtx) fieldApps p_sub sizedFields γt vs 64 ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs) := by
  revert htr hτ hstruct
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro htr hτ hst; have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.tuple vs)).1.trans ((ih htr_a hτ hst).trans ?_)
    iintro ⟨%rty_o, %sf, %hd, %fa, %id', %off, %hp, Hpm, Hfl, Hgaps⟩
    rw [hres_a] at hp; cases hp.1
    iexists rty, sf, hd, fa, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hfl Hgaps
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro htr hτ hst
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih htr_mid hτ hst).trans ?_
    iintro ⟨%rty_o, %sf, %hd, %fa, %id', %off, %hp, Hpm, Hfl, Hgaps⟩
    rw [hrm'] at hp; cases hp.1
    iexists rty, sf, hd, fa, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hfl Hgaps
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro htr hτ hst; have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    refine (hfOwn γt p_sub (.tuple vs)).1.trans ((ih htr_b hτ hst).trans ?_)
    iintro ⟨%rty_o, %sf, %hd, %fa, %id', %off, %hp, Hpm, Hfl, Hgaps⟩
    rw [hres_b] at hp; cases hp.1
    iexists rty, sf, hd, fa, id', off; isplitr; · ipureintro; exact ⟨hres, heq_ty.symm.trans hp.2.1, hp.2.2⟩; iframe Hpm Hfl Hgaps
  | @structAdt id₀ rs₀ ts₀ cs₀ trs₀ fTys₀ id tyApps cArgs trArgs rty rTys rTrs declId tArgs
      cArgs' trArgs' adt fields mConsts' rTraits' sizedFields head hst₀ hres hrl htrs
      hgp hadt hkind hct hnone hnotBox hnotUC htup hnp hlen1 hlen2 _ hlay_fields hcompat_fields =>
    intro htr hτ hst; injection hτ with hid hrs hts hcs htrs'; subst hid hrs hts hcs htrs'
    rw [hst₀] at hst; injection hst with hf; subst hf
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_subTrs := TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt
    have hwf_t : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog :=
      htup ▸ (TyApp.resolve?_wf pc sc.env.hκ.toInstCtx htr hres).toCore.ty_wf
    have hlen_p : vs.length = sizedFields.length ∧ vs.length = fields.length := ⟨hlen.trans hlen1, hlen.trans hlen2⟩
    have hal : tupleFieldsAligned T p_sub sizedFields = true := by
      by_cases ha : tupleFieldsAligned T p_sub sizedFields = true; exact ha
      have hfal : tupleFieldsAligned T p_sub sizedFields = false := Bool.eq_false_iff.mpr ha
      exfalso; ihave %hf : False := by
        rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup,
          Bool.false_eq_true, ↓reduceIte, hlen_p.1, hlen_p.1.symm.trans hlen_p.2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
        iintro ⟨%mvs, _, Hpts, _⟩; icases live_place_pts_tuple_aligned pc.env p_sub (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hh
        ipureintro; have h2 := tupleFieldsAligned_of_nonPacked T p_sub sizedFields head (htup ▸ hnp) hh; rw [h2] at ha; exact ha rfl
      exact hf
    rw [evalTyAppPreds_poly_ownPlace_struct_aligned sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup γt p_sub vs hlen_p hal]
    iintro ⟨%id, %off, Hpm, Hfl, Hgaps⟩
    let fieldApps := fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
    iexists rty, sizedFields, head, fieldApps, id, off
    isplitr
    · ipureintro; refine ⟨hres, htup, hwf_t, hal, hlen_p.1, by simp [fieldApps, hlen2], fun i τᵢ ti hτi hti => ?_, fun i ti off_i fty_i hti hsi => ?_⟩
      · refine ⟨hcompat_fields i τᵢ ti hτi hti, ?_⟩
        have hm := List.mem_of_getElem? hti; simp only [fieldApps, List.mem_map] at hm
        rcases hm with ⟨fid, _, rfl⟩; exact (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, htr_subTrs⟩
      · obtain ⟨rty_i, subSz, subAl, hr, hty, hlay_i, _⟩ := hlay_fields i ti off_i fty_i hti hsi
        exact ⟨rty_i, subSz, subAl, hr, hty, hty ▸ hlay_i⟩
    · rw [htup]; iframe Hpm Hfl Hgaps
  | @enumAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_s _ =>
    intro _ hτ hst; injection hτ with hid hrs hts hcs htrs'; subst hid hrs hts hcs htrs'
    rw [hno_s] at hst; cases hst
  | @unsafeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_s =>
    intro _ hτ hst; injection hτ with hid hrs hts hcs htrs'; subst hid hrs hts hcs htrs'
    rw [hno_s] at hst; cases hst
  | hiResolved hleaf₀ heq₀ =>
    intro _ hτ hst
    have hl2 := hleaf₀.of_regionShapeEq (hτ ▸ heq₀)
    rcases hl2 with hmem | hnone
    · exact absurd hmem hnop
    · rw [hnone.1] at hst; cases hst
  | patternSym _ _ | structTuple _ | array _ | box _ | adtBox _ | refMut _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro _ hτ _; cases hτ

theorem sp_unwrap_enumAdt_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (id_s : TypeDeclId) (vid : VariantId) (disc : Int)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (vTys : List SymTy)
    (hcomp : SymTyAppCompat sc.env τ t_sub) (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hτ : τ = .adt id_s rs ts cs trs)
    (henum : enumVariantFieldSymTys? sc.env.krate id_s vid disc rs ts cs trs = some vTys)
    (hnop : id_s ∉ sc.opaqueAdts)
    (p_sub : MrPlace) (vs : List LLBCVal) (hlen : vs.length = vTys.length) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.variant disc vs) ⊢@{IProp GF}
      ∃ (rty_out : ResolvedTy) (vmap : SpecMap Int Variant) (dt : IntType) (disc_m : Discriminator)
        (size : Size) (align : Align) (var : Variant) (vSized : List (Offset × _root_.MiniRust.Ty))
        (vHead : TupleHeadLayout) (vFieldApps : List TyApp) (id : AllocId) (off : Offset),
        ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧
          rty_out.ty = .Enum vmap dt disc_m size align ∧
          (_root_.MiniRust.Ty.Enum vmap dt disc_m size align).Wf T pc.env.prog ∧
          vmap.get disc = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true ∧
          tupleFieldsAligned T p_sub vSized = true ∧
          vs.length = vSized.length ∧ vFieldApps.length = vTys.length ∧
          (∀ i τᵢ ti, vTys[i]? = some τᵢ → vFieldApps[i]? = some ti →
            SymTyAppCompat sc.env τᵢ ti ∧ TyApp.TraitRefsWf T pc.env.prog ti) ∧
          (∀ i ti off_i fty_i, vFieldApps[i]? = some ti → vSized[i]? = some (off_i, fty_i) →
            ∃ rty_i subSz subAl, TyApp.resolve? T pc sc.env.hκ.toInstCtx ti false 64 = .ok rty_i ∧ rty_i.ty = fty_i ∧
              fty_i.layout? T = some (.Sized subSz subAl))⌝ ∗
        place_meta T p_sub (.Enum vmap dt disc_m size align) id off ∗
        evalOwnPlaceFieldList sc.env.hκ.toInstCtx (evalTyAppPreds sc.env.hκ.toInstCtx) vFieldApps p_sub vSized γt vs 64 ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
        ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs) := by
  revert htr hτ henum
  induction hcomp with
  | @typeVar _ id₀ vid₀ tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro htr hτ hen; have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.variant disc vs)).1.trans ((ih htr_a hτ hen).trans ?_)
    iintro ⟨%rty_o, %vm, %dt, %dm, %sz, %al, %vr, %vsf, %vhd, %vfa, %id', %off, %hp, Hpm, Hfl, Htg, Hgaps⟩
    rw [hres_a] at hp; cases hp.1
    iexists rty, vm, dt, dm, sz, al, vr, vsf, vhd, vfa, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hfl Htg Hgaps
  | @adtAlias _ id₀ tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro htr hτ hen
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih htr_mid hτ hen).trans ?_
    iintro ⟨%rty_o, %vm, %dt, %dm, %sz, %al, %vr, %vsf, %vhd, %vfa, %id', %off, %hp, Hpm, Hfl, Htg, Hgaps⟩
    rw [hrm'] at hp; cases hp.1
    iexists rty, vm, dt, dm, sz, al, vr, vsf, vhd, vfa, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hfl Htg Hgaps
  | @patternPoly _ id₀ base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro htr hτ hen; have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    refine (hfOwn γt p_sub (.variant disc vs)).1.trans ((ih htr_b hτ hen).trans ?_)
    iintro ⟨%rty_o, %vm, %dt, %dm, %sz, %al, %vr, %vsf, %vhd, %vfa, %id', %off, %hp, Hpm, Hfl, Htg, Hgaps⟩
    rw [hres_b] at hp; cases hp.1
    iexists rty, vm, dt, dm, sz, al, vr, vsf, vhd, vfa, id', off; isplitr; · ipureintro; exact ⟨hres, heq_ty.symm.trans hp.2.1, hp.2.2⟩; iframe Hpm Hfl Htg Hgaps
  | @enumAdt id₀ rs₀ ts₀ cs₀ trs₀ id tyApps cArgs trArgs rty rTys rTrs declId tArgs
      cArgs' trArgs' adt variants mConsts' rTraits' vmap dt disc_m size align
      hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum_ty hnp _ hex_v hlay_v hcompat_v =>
    intro htr hτ hen; injection hτ with hid hrs hts hcs htrs'; subst hid hrs hts hcs htrs'
    obtain ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hlen1, hlen2⟩ := hex_v vid disc vTys hen
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_subTrs := TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt
    have hwf_e : (_root_.MiniRust.Ty.Enum vmap dt disc_m size align).Wf T pc.env.prog :=
      henum_ty ▸ (TyApp.resolve?_wf pc sc.env.hκ.toInstCtx htr hres).toCore.ty_wf
    have hlen_p : vs.length = vSized.length ∧ vs.length = vFields.length := ⟨hlen.trans hlen1, hlen.trans hlen2⟩
    iintro Hown
    icases (evalOwnPlace_enum_splittable_of_nonPacked sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC henum_ty hnp hvf hvm hvty γt p_sub vs hlen_p) $$ Hown with %⟨hdisj, hal⟩
    irevert Hown
    rw [evalTyAppPreds_poly_ownPlace_enum_aligned sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum_ty hvf hvm hvty γt p_sub vs hlen_p hdisj hal]
    iintro ⟨%id, %off, Hpm, Hfl, Htg, Hgaps⟩
    let vFieldApps := vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
    iexists rty, vmap, dt, disc_m, size, align, var, vSized, vHead, vFieldApps, id, off
    isplitr
    · ipureintro
      refine ⟨hres, henum_ty, hwf_e, hvm, hvty, hdisj, hal, hlen_p.1, by simp [vFieldApps, hlen2], fun i τᵢ ti hτi hti => ?_, fun i ti off_i fty_i hti hsi => ?_⟩
      · refine ⟨hcompat_v vid disc vTys vName vFields var vSized vHead hen hvf hvm hvty i τᵢ ti hτi hti, ?_⟩
        have hm := List.mem_of_getElem? hti; simp only [vFieldApps, List.mem_map] at hm
        rcases hm with ⟨fid, _, rfl⟩; exact (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, htr_subTrs⟩
      · obtain ⟨rty_i, subSz, subAl, hr, hty, hlay_i, _⟩ := hlay_v vid disc vTys vName vFields var vSized vHead hen hvf hvm hvty i ti off_i fty_i hti hsi
        exact ⟨rty_i, subSz, subAl, hr, hty, hty ▸ hlay_i⟩
    · rw [henum_ty]; iframe Hpm Hfl Htg Hgaps
  | @structAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_e =>
    intro _ hτ hen; injection hτ with hid hrs hts hcs htrs'; subst hid hrs hts hcs htrs'
    rw [hno_e vid disc] at hen; cases hen
  | @unsafeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_e =>
    intro _ hτ hen; injection hτ with hid hrs hts hcs htrs'; subst hid hrs hts hcs htrs'
    rw [hno_e vid disc] at hen; cases hen
  | hiResolved hleaf₀ heq₀ =>
    intro _ hτ hen
    have hl2 := hleaf₀.of_regionShapeEq (hτ ▸ heq₀)
    rcases hl2 with hmem | hnone
    · exact absurd hmem hnop
    · rw [hnone.2 vid disc] at hen; cases hen
  | patternSym _ _ | structTuple _ | array _ | box _ | adtBox _ | refMut _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro _ hτ _; cases hτ

theorem sp_unwrap_array_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (γt : LLBCThreadId)
    {τ : SymTy} {t_sub : TyApp} (elemTy : SymTy) (len : Nat)
    (hcomp : SymTyAppCompat sc.env τ t_sub) (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hτ : τ = .array elemTy len) (p_sub : MrPlace) (vs : List LLBCVal) (hlen : vs.length = len) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub (.array vs) ⊢@{IProp GF}
      ∃ (rty_out : ResolvedTy) (elemApp : TyApp) (mElem : _root_.MiniRust.Ty) (mCount : Int) (elemSz : Size) (elemAl : Align)
        (id : AllocId) (off : Offset),
        ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧
          rty_out.ty = .Array mElem mCount ∧
          SymTyAppCompat sc.env elemTy elemApp ∧ TyApp.TraitRefsWf T pc.env.prog elemApp ∧
          (_root_.MiniRust.Ty.Array mElem mCount).Wf T pc.env.prog ∧
          mElem.layout? T = some (.Sized elemSz elemAl) ∧ len = mCount.toNat ∧
          (∃ rty_el, TyApp.resolve? T pc sc.env.hκ.toInstCtx elemApp false 64 = .ok rty_el ∧ rty_el.ty = mElem)⌝ ∗
        place_meta T p_sub (.Array mElem mCount) id off ∗
        evalOwnPlaceArrayElems sc.env.hκ.toInstCtx (evalTyAppPreds sc.env.hκ.toInstCtx) elemApp p_sub elemSz 0 γt vs 64 := by
  revert htr hτ
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg hres_a hsz _ ih =>
    intro htr hτ; have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    refine (evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsz γt p_sub (.array vs)).1.trans ((ih htr_a hτ).trans ?_)
    iintro ⟨%rty_o, %ea, %me, %mc, %es, %eal, %id', %off, %hp, Hpm, Hel⟩
    rw [hres_a] at hp; cases hp.1
    iexists rty, ea, me, mc, es, eal, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hel
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hkind hct hrm' _ _ _ _ ih =>
    intro htr hτ
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc sc.env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc sc.env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hrm', ← evalTyAppPreds_ownPlace]
    refine (ih htr_mid hτ).trans ?_
    iintro ⟨%rty_o, %ea, %me, %mc, %es, %eal, %id', %off, %hp, Hpm, Hel⟩
    rw [hrm'] at hp; cases hp.1
    iexists rty, ea, me, mc, es, eal, id', off; isplitr; · ipureintro; exact ⟨hres, hp.2⟩; iframe Hpm Hel
  | @patternPoly _ id base _ tyApps cArgs trArgs rty rty_b rTys rTrs hres _ _ _ hres_b heq_ty hfOwn _ _ _ ih =>
    intro htr hτ; have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    refine (hfOwn γt p_sub (.array vs)).1.trans ((ih htr_b hτ).trans ?_)
    iintro ⟨%rty_o, %ea, %me, %mc, %es, %eal, %id', %off, %hp, Hpm, Hel⟩
    rw [hres_b] at hp; cases hp.1
    iexists rty, ea, me, mc, es, eal, id', off; isplitr; · ipureintro; exact ⟨hres, heq_ty.symm.trans hp.2.1, hp.2.2⟩; iframe Hpm Hel
  | @array el₀ l₀ id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount
      arrSz elemSz elemAl hres hrl htrs hgp harr _ hlay _ _ hres_el hmel hlen_eq hcomp_el =>
    intro htr hτ; injection hτ with h1 h2; subst h1 h2
    have htr_el : TyApp.TraitRefsWf T pc.env.prog (.poly elem tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    have hwf_a : (_root_.MiniRust.Ty.Array mElem mCount).Wf T pc.env.prog :=
      harr ▸ (TyApp.resolve?_wf pc sc.env.hκ.toInstCtx htr hres).toCore.ty_wf
    rw [evalTyAppPreds_poly_ownPlace_array sc.env.hκ.toInstCtx hres hrl htrs hgp harr hlay γt p_sub vs (hlen.trans hlen_eq)]
    iintro ⟨%id, %off, Hpm, Helems⟩
    iexists rty, (.poly elem tyApps cArgs trArgs), mElem, mCount, elemSz, elemAl, id, off
    isplitr; · ipureintro; exact ⟨hres, harr, hcomp_el, htr_el, hwf_a, hlay, hlen_eq, ⟨rty_el, hres_el, hmel⟩⟩
    rw [harr]; iframe Hpm Helems
  | hiResolved hleaf₀ heq₀ =>
    intro _ hτ; exfalso; rw [hτ] at heq₀; cases ‹SymTy› with | array _ _ => cases hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
  | patternSym _ _ | structTuple _ | structAdt _ | enumAdt _ | box _ | adtBox _ | refMut _ | refShr _ | rawPtr _ | fnPtr _ | never _ | slice _ =>
    intro _ hτ; cases hτ

theorem sp_unwrap_plain_symB_to_arg
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hstaticWf : SplitPendingStaticWf sc)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {v : SymVal} {τ : SymTy} {t_sub : TyApp} {H : HiTyRel T GF Eff pc}
    {a_l1 : sc.ctx.carrier τ} (hcomp : SymTyAppCompat sc.env τ t_sub)
    (hres : sc.env.resolve? τ = some H) (hsized : isUnsizedTarget sc.env τ = false)
    (hpl : v.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v = [])
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a_l1)
    (hSymCoh : ∀ s τ₀, symValContainsSymTy s τ₀ v → SpSymCoh sc wit.Γ wit.vals_symB s τ₀)
    (p_sub : MrPlace) (v_sub : LLBCVal) (F : BorShrFracMap) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v τ v_sub -∗
      ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty),
        ⌜ty_mr = H.semInterp.resolvedTy.ty⌝ ∗
        liveOwnedPointeePts pc p_sub mv ty_mr ∗
        OwnBorrowFreeArg sc.env sc.ctx sc.bridge γt τ a_l1 mv ty_mr := by
  let Ω_w : SymState :=
    { SymState.empty with
      anons := (Std.ExtTreeMap.empty : Std.ExtTreeMap LLBC.Unnamed SymVal compare).insert 0 v
      staticLoans := Ω.staticLoans }
  obtain ⟨hno_symB_cb, hno_symB, hno_shr, hno_res, hno_loan⟩ := oss_isPlain_no_symB_borrows hpl
  have han_only : ∀ u v', Ω_w.getAnon? u = some v' → v' = v := fun u v' hu => by
    dsimp only [Ω_w, SymState.getAnon?, SymState.empty] at hu
    rw [Std.ExtTreeMap.getElem?_insert] at hu; split at hu
    · simp only [Option.some.injEq] at hu; exact hu.symm
    · simp at hu
  let env_w : SymExecEnv sc.ctx := { env_exec with vals := wit.vals_symB }
  have coh_w : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω_w wit.Γ SymBValEnv.empty wit.S wit.L env_w :=
    { staticSigValid := hcoh.staticSigValid
      staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ₀ τ' hs => by
        rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hSymCoh σ₀ τ' hv
        · simp [Ω_w, SymState.empty] at hA
      symBCoherent := fun σ₀ τ' hb => by
        exfalso; rcases hb with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_symB σ₀ τ' hv
        · simp [Ω_w, SymState.empty] at hA
      symBPlainSymCoherent := fun _ _ _ _ _ hg' _ => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg'
      symBInnerCoherent := fun _ _ _ hg' => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg'
      pinCoherent := fun ℓ' snap _ _ _ _ ⟨h, hr⟩ _ => by
        exfalso; cases h with
        | localHole x _ => simp [SymHole.read?, Ω_w, SymState.getLocal?, SymState.empty] at hr
        | anonHole u C =>
          simp only [SymHole.read?] at hr
          cases hu : Ω_w.getAnon? u with | none => rw [hu] at hr; cases hr | some v' =>
            rw [hu] at hr; obtain rfl := han_only u v' hu
            have hc := containsLoan_plug C (.loanShr ℓ' snap) ℓ'
            rw [← SymValCtx.extract?_eq_some_iff.mp hr, hno_loan ℓ'] at hc; simp [SymVal.containsLoan] at hc
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b _ hs => by
        exfalso; rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_shr ℓ' ty_b hv
        · simp [Ω_w, SymState.empty] at hA
      resLoanSnapEval := fun ℓ' ty_b _ hr => by
        exfalso; rcases hr with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_res ℓ' ty_b hv }
  have heval_w : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_w env_w.vals v τ a_l1 :=
    oss_EvalSymVal_plain_irrel hpl hev
  have hSyms_w : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω_w σ₀ τ₀ := fun σ₀ τ₀ hs =>
    Or.inr (Or.inl ⟨0, v, by simp [Ω_w, SymState.getAnon?], hs⟩)
  iintro Hpl Hfrac
  ihave Hfr_emp : OwnValLoanFrac sc.env wit.L wit.Γ SymBValEnv.empty wit.S γt F v τ v_sub := by
    iapply (OwnValLoanFrac_congr_ctx (Γ_symB₁ := wit.Γ_symB) (Γ_symB₂ := SymBValEnv.empty) sc.env γt
      (fun _ _ => rfl) (fun _ _ => rfl) (fun σ₀ hs => by rw [hno_symB_cb σ₀] at hs; cases hs)
      (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).mp
    iexact Hfrac
  icases (OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hstaticWf.adtCoh
      sc.sglob sc.sglobSig Ω_w wit.Γ SymBValEnv.empty wit.S wit.L env_w γt coh_w
      hstaticWf.hEraseRes hstaticWf.hEraseCoh hstaticWf.hPatternTy hstaticWf.hTupResolves hstaticWf.hStructResolves
      hstaticWf.hEnumResolves heval_w hpl hnbd hSyms_w F v_sub hres) $$ Hfr_emp with ⟨%a_hi, %hrel, Hown⟩
  have hpoly := hstaticWf.hiEnvPoly τ t_sub H hcomp hres
  obtain ⟨rty, sz, al, hres_t, hlay_t⟩ := hcomp.sized_layout hsized
  obtain ⟨rty', hres_t', hty_eq, _⟩ := hpoly.1
  rw [hres_t] at hres_t'; cases hres_t'
  have hlay_H : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := by rwa [← hty_eq]
  have hsz_H : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hle := H.semInterp.tyWf.layout_eq; rw [hlay_H] at hle; cases hle; rfl
  have hnsl : ∀ el, H.semInterp.resolvedTy.ty ≠ .Slice el := fun el heq => by
    rw [heq, Ty.layout?.eq_def] at hlay_H; simp at hlay_H
  ihave Hsem := ((hpoly.2 hsz_H).1 γt p_sub v_sub).1 $$ Hpl
  have Hhi : H.ownHiPlace γt p_sub a_hi v_sub ⊣⊢@{IProp GF} H.semInterp.ownPlace γt p_sub v_sub ∗ H.ownRel γt a_hi v_sub := .rfl
  icases (hi_load_val_hiPlace H γt p_sub a_hi v_sub hsz_H) $$ (Hhi.mpr ⟨Hsem, Hown⟩) with ⟨%mv, Hpts, _, Hval⟩
  iexists mv, H.semInterp.resolvedTy.ty
  isplitr; · ipureintro; rfl
  isplitl [Hpts]
  · unfold liveOwnedPointeePts; cases htm : H.semInterp.resolvedTy.ty with | Slice el => exact absurd htm (hnsl el) | _ => iexact Hpts
  · unfold OwnBorrowFreeArg; simp only [hres]; iexists a_hi; isplitr; · ipureintro; exact ⟨rfl, hrel⟩; · iexact Hval

theorem sp_compat_resolve?_sized
    {sc : CharonStateCtx T GF Eff pc krate fd} :
    ∀ {τ : SymTy} {t_sub : TyApp}, SymTyAppCompat sc.env τ t_sub →
      (∀ e, ovsStripPatternsCore τ ≠ .slice e) →
      ∃ (rty : ResolvedTy) (sz : Size) (al : Align),
        TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al) := by
  intro τ t_sub hc hnsl
  induction hc with
  | typeVar hres _ _ _ _ hres_a _ _ ih =>
    obtain ⟨rty_a, sz, al, hra, hlay⟩ := ih hnsl; rw [hres_a] at hra; cases hra; exact ⟨_, sz, al, hres, hlay⟩
  | adtAlias hres _ _ _ _ _ _ hrm _ _ _ _ ih =>
    obtain ⟨rty_m, sz, al, hrm', hlay⟩ := ih hnsl; rw [hrm] at hrm'; cases hrm'; exact ⟨_, sz, al, hres, hlay⟩
  | patternPoly hres _ _ _ hres_b heq _ _ _ _ ih =>
    have hnsl' : ∀ e, ovsStripPatternsCore _ ≠ .slice e := fun e h => hnsl e (by simpa [ovsStripPatternsCore] using h)
    obtain ⟨rty_b, sz, al, hrb, hlay⟩ := ih hnsl'; rw [hres_b] at hrb; cases hrb; exact ⟨_, sz, al, hres, heq ▸ hlay⟩
  | patternSym hnsl' _ ih => exact ih hnsl'
  | structTuple hres _ _ _ _ _ _ _ _ _ htup _ _ _ _ _ =>
    exact ⟨_, _, _, hres, by rw [htup, Ty.layout?.eq_def]⟩
  | structAdt _ hres _ _ _ _ _ _ _ _ _ htup _ _ _ _ _ _ _ =>
    exact ⟨_, _, _, hres, by rw [htup, Ty.layout?.eq_def]⟩
  | enumAdt hres _ _ _ _ _ _ _ _ _ henum _ _ _ _ _ =>
    exact ⟨_, _, _, hres, by rw [henum, Ty.layout?.eq_def]⟩
  | array hres _ _ _ _ hlay _ _ _ _ _ _ _
  | refMut hres _ _ _ hlay _ | box hres _ _ _ hlay _ | adtBox hres _ _ _ _ _ _ _ _ _ hlay _
  | refShr hres _ _ _ hlay _ | rawPtr hres _ _ _ hlay | fnPtr hres _ _ _ hlay | never hres _ _ _ hlay
  | unsafeCell hres _ _ _ _ _ _ _ _ _ hlay =>
    exact ⟨_, _, _, hres, hlay⟩
  | @hiResolved _ _ _ H _ _ _ _ hsz hres hty_eq _ _ _ _ =>
    have hle := H.semInterp.tyWf.layout_eq
    cases hl : H.semInterp.resolvedTy.pointee.layout with
    | Sized sz al => exact ⟨_, sz, al, hres, by rw [hty_eq, hle, hl]⟩
    | _ => simp [hl, LayoutStrategy.isSized] at hsz
  | slice _ _ _ _ _ _ _ => exact False.elim (hnsl _ rfl)

theorem sp_isUnsizedTarget_false_of_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc)
    {τ : SymTy} {t_sub : TyApp} {H : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat sc.env τ t_sub) (hres : sc.env.resolve? τ = some H)
    (hnsl : ∀ e, ovsStripPatternsCore τ ≠ .slice e) :
    isUnsizedTarget sc.env τ = false := by
  obtain ⟨rty, sz, al, hrt, hlay⟩ := sp_compat_resolve?_sized hcomp hnsl
  obtain ⟨rty', hrt', hty_eq, _⟩ := (hstaticWf.hiEnvPoly τ t_sub H hcomp hres).1
  rw [hrt] at hrt'; cases hrt'
  have hl := H.semInterp.tyWf.layout_eq; rw [← hty_eq, hlay] at hl; cases hl
  simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hres]

theorem sp_isUnsizedTarget_false_of_layout
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc)
    {τ : SymTy} {t_sub : TyApp} {H : HiTyRel T GF Eff pc} {rty : ResolvedTy} {sz : Size} {al : Align}
    (hcomp : SymTyAppCompat sc.env τ t_sub) (hres : sc.env.resolve? τ = some H)
    (hrt : TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    isUnsizedTarget sc.env τ = false := by
  obtain ⟨rty', hrt', hty_eq, _⟩ := (hstaticWf.hiEnvPoly τ t_sub H hcomp hres).1
  rw [hrt] at hrt'; cases hrt'
  have hl := H.semInterp.tyWf.layout_eq; rw [← hty_eq, hlay] at hl; cases hl
  simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hres]

theorem sp_noBoxDeref_of_argOK (R : List RegionVar) :
    ∀ (v : SymVal) (τ : SymTy),
      (splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      boxDerefPtrPlacesInVal v = [] := by
  intro v; induction v using SymVal.ind with
  | boxDerefPtr _ _ | variant _ _ _ _ _ | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | borrowFake _ =>
    intro τ hok; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ hok; cases τ with
    | box i => simpa [boxDerefPtrPlacesInVal] using ih i (by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ w ih =>
    intro τ hok; cases τ with
    | ref _ i rk => cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      simpa [boxDerefPtrPlacesInVal] using ih i (by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2))
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ hok; obtain ⟨τs, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _
    obtain ⟨k, hkf, rfl⟩ := List.mem_iff_getElem.mp hf
    have hkt : k < τs.length := hlen ▸ hkf
    have hm : (⟨fs[k], hf⟩, τs[k]) ∈ fs.attach.zip τs := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hkf], by simp⟩
    exact ih fs[k] hf τs[k] (by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm))
  | array _ es ih =>
    intro τ hok; obtain ⟨el, _, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 _ es rfl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _
    exact ih f hf el (by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)))
  | slice _ es ih =>
    intro τ hok; obtain ⟨el, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 _ es rfl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _
    exact ih f hf el (by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)))
  | _ => intro _ _; simp [boxDerefPtrPlacesInVal]

theorem sp_nestedMutCount_eq_pin_count
    (krateEnv : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer nextIdx v τ).2 =
        (fun r => nextIdx r + spNestedMutCount r v τ) := by
  intro v; induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    intro τ _ ⟨_, hok⟩; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | symB _ _ | borrowShr _ _ | loanMut _ _ =>
    intro τ nextIdx ⟨_, hok⟩
    have hn := (sp_nestedInnerAddrPins_of_noBorrowMut (GF := GF) krateEnv L io placePin ℓ_outer _ τ nextIdx (by rw [spHasBorrowMut.eq_def])).2
    rw [hn]; funext r
    cases ‹SymVal› <;> cases τ <;> (rw [spNestedMutCount.eq_def]; try simp)
    all_goals (rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h)
  | box w ih =>
    intro τ nextIdx ⟨R, hok⟩
    cases τ with
    | box i_t =>
      rw [NestedInnerAddrPinsStep.eq_def]
      have hw := ih i_t nextIdx ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
      rw [hw]; funext r; rw [spNestedMutCount.eq_def]
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ_in w ih =>
    intro τ nextIdx ⟨R, hok⟩
    cases τ with
    | ref ρ i_t kd =>
      cases kd with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
        have hok_i : ∃ R', splitPendingArgOK R' w i_t = true ∨ splitPendingArgOKDag R' w i_t = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
        rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
        by_cases hbt : i_t.hasBorrows = true
        · simp only [hbt, ↓reduceIte, ih i_t _ hok_i]
          funext r; rw [spNestedMutCount.eq_def]; simp only [hbt, ↓reduceIte]
          split <;> simp <;> omega
        · simp only [Bool.eq_false_iff.mpr hbt, Bool.false_eq_true, ↓reduceIte]
          funext r; rw [spNestedMutCount.eq_def]; simp only [Bool.eq_false_iff.mpr hbt, Bool.false_eq_true, ↓reduceIte]
          split <;> simp
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ nextIdx ⟨R, hok⟩
    obtain ⟨τs, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    have hok_l : ∀ p ∈ fs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
      have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip τs := by
        clear hok ih; induction fs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
          rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
          obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
    have hlist : ∀ (gs : List SymVal) (us : List SymTy) (ni : RegionVar → Nat),
        (∀ g ∈ gs, ∀ t ni', (∃ R', splitPendingArgOK R' g t = true ∨ splitPendingArgOKDag R' g t = true) →
          (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni' g t).2 = fun r => ni' r + spNestedMutCount r g t) →
        gs.length = us.length → (∀ p ∈ gs.zip us, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
        (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer ni gs us).2 =
          fun r => ni r + ((gs.attach.zip us).map fun p => spNestedMutCount r p.1.1 p.2).sum := by
      intro gs; induction gs with
      | nil => intro us ni _ hl _; cases us <;> try simp at hl; simp [NestedInnerAddrPinsList]
      | cons g gs ihg =>
        intro us ni hih hl hso; cases us with | nil => simp at hl | cons u us =>
          rw [NestedInnerAddrPinsList.eq_def]; dsimp only
          have h1 := hih g (.head _) u ni ⟨R, hso _ (.head _)⟩
          have h2 := ihg us _ (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl) (fun q hq => hso q (.tail _ hq))
          rw [h2, h1]; funext r
          rw [List.attach_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]
          have hsum_eq : (List.map ((fun p : {x : SymVal // x ∈ g :: gs} × SymTy => spNestedMutCount r p.1.1 p.2) ∘
              fun q : {x : SymVal // x ∈ gs} × SymTy => (⟨q.1.1, List.mem_cons_of_mem g q.1.2⟩, q.2)) (gs.attach.zip us)).sum =
              ((gs.attach.zip us).map fun p => spNestedMutCount r p.1.1 p.2).sum := rfl
          rw [hsum_eq]; omega
    rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
    rw [hlist fs τs nextIdx ih hlen hok_l]; funext r; rw [spNestedMutCount.eq_def]
  | array _ es ih =>
    intro τ nextIdx ⟨R, hok⟩
    obtain ⟨el, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 _ es rfl
    have hok_l : ∀ f ∈ es, splitPendingArgOK R f el = true ∨ splitPendingArgOKDag R f el = true := fun f hf => by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
    have hlist : ∀ (gs : List SymVal) (ni : RegionVar → Nat),
        (∀ g ∈ gs, ∀ t ni', (∃ R', splitPendingArgOK R' g t = true ∨ splitPendingArgOKDag R' g t = true) →
          (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni' g t).2 = fun r => ni' r + spNestedMutCount r g t) →
        (∀ g ∈ gs, splitPendingArgOK R g el = true ∨ splitPendingArgOKDag R g el = true) →
        (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer ni gs (gs.map fun _ => el)).2 =
          fun r => ni r + (gs.attach.map fun p => spNestedMutCount r p.1 el).sum := by
      intro gs; induction gs with
      | nil => intro ni _ _; simp [NestedInnerAddrPinsList]
      | cons g gs ihg =>
        intro ni hih hso; simp only [List.map_cons]; rw [NestedInnerAddrPinsList.eq_def]; dsimp only
        have h1 := hih g (.head _) el ni ⟨R, hso g (.head _)⟩
        have h2 := ihg _ (fun z hz => hih z (.tail _ hz)) (fun z hz => hso z (.tail _ hz))
        rw [h2, h1]; funext r
        rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
        have hsum_eq : (List.map ((fun p : {x : SymVal // x ∈ g :: gs} => spNestedMutCount r p.1 el) ∘
            fun q : {x : SymVal // x ∈ gs} => ⟨q.1, List.mem_cons_of_mem g q.2⟩) gs.attach).sum =
            (gs.attach.map fun p => spNestedMutCount r p.1 el).sum := rfl
        rw [hsum_eq]; omega
    rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
    rw [hlist es nextIdx ih hok_l]; funext r; rw [spNestedMutCount.eq_def]
  | slice _ es ih =>
    intro τ nextIdx ⟨R, hok⟩
    obtain ⟨el, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 _ es rfl
    have hok_l : ∀ f ∈ es, splitPendingArgOK R f el = true ∨ splitPendingArgOKDag R f el = true := fun f hf => by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
    have hlist : ∀ (gs : List SymVal) (ni : RegionVar → Nat),
        (∀ g ∈ gs, ∀ t ni', (∃ R', splitPendingArgOK R' g t = true ∨ splitPendingArgOKDag R' g t = true) →
          (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni' g t).2 = fun r => ni' r + spNestedMutCount r g t) →
        (∀ g ∈ gs, splitPendingArgOK R g el = true ∨ splitPendingArgOKDag R g el = true) →
        (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer ni gs (gs.map fun _ => el)).2 =
          fun r => ni r + (gs.attach.map fun p => spNestedMutCount r p.1 el).sum := by
      intro gs; induction gs with
      | nil => intro ni _ _; simp [NestedInnerAddrPinsList]
      | cons g gs ihg =>
        intro ni hih hso; simp only [List.map_cons]; rw [NestedInnerAddrPinsList.eq_def]; dsimp only
        have h1 := hih g (.head _) el ni ⟨R, hso g (.head _)⟩
        have h2 := ihg _ (fun z hz => hih z (.tail _ hz)) (fun z hz => hso z (.tail _ hz))
        rw [h2, h1]; funext r
        rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
        have hsum_eq : (List.map ((fun p : {x : SymVal // x ∈ g :: gs} => spNestedMutCount r p.1 el) ∘
            fun q : {x : SymVal // x ∈ gs} => ⟨q.1, List.mem_cons_of_mem g q.2⟩) gs.attach).sum =
            (gs.attach.map fun p => spNestedMutCount r p.1 el).sum := rfl
        rw [hsum_eq]; omega
    rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
    rw [hlist es nextIdx ih hok_l]; funext r; rw [spNestedMutCount.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_ossIsSliceOrArray_false_of_symBSub (env : HiTypeEnv T GF Eff pc) :
    ∀ {v : SymVal} {τ : SymTy},
      SpSymBSubOk env v τ → τ.hasBorrows = true → ossIsSliceOrArray τ = false
  | v, .pattern b _, hsub, hbt => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hrec := sp_ossIsSliceOrArray_false_of_symBSub env hsub.2 (by simpa [SymTy.hasBorrows] using hbt)
    cases hst : ovsStripPatternsCore b <;> simp [ossIsSliceOrArray, ovsStripPatternsCore, hst] at hrec ⊢
    exact hrec
  | .slice _ _, .slice el, hsub, hbt => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hel : el.hasBorrows = false := Bool.eq_false_iff.mpr (by simpa using hsub.2.1)
    simp [SymTy.hasBorrows, hel] at hbt
  | _, .array el _, _, hbt => by
    have hbt_el : el.hasBorrows = true := by simpa [SymTy.hasBorrows] using hbt
    simp [ossIsSliceOrArray, ovsStripPatternsCore, hbt_el]
  | _, .box _, _, _ | _, .ref _ _ _, _, _ | _, .tuple _, _, _ | _, .adt _ _ _ _ _, _, _
  | _, .scalar _, _, _ | _, .rawPtr _ _, _, _ | _, .fnDef _ _, _, _ | _, .fnPtr _ _, _, _
  | _, .typeVar _, _, _ | _, .traitType _ _, _, _ | _, .never, _, _ => by
    simp [ossIsSliceOrArray, ovsStripPatternsCore]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_eqUpToRegionsTr_symm : ∀ {r₁ r₂ : SymTraitRef}, r₁.eqUpToRegions r₂ = true → r₂.eqUpToRegions r₁ = true := by
  intro r₁; induction r₁ using SymTraitRef.ind with
  | clause _ | selfId =>
    intro r₂ h; cases r₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢ <;>
      first | exact False.elim (Bool.false_ne_true h) | exact Eq.symm (beq_iff_eq.mp h) ▸ rfl | exact h
  | parentClause _ _ ih | itemClause _ _ _ ih =>
    intro r₂ h; cases r₂ <;> try (rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h)
    · rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨ih _ h.1, h.2.symm⟩
  | traitImpl _ _ _ _ _ _ ihr =>
    intro r₂ h; cases r₂ with
    | traitImpl _ _ ts₂ _ trs₂ =>
      rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨h.1.1.1.1.symm, h.1.1.1.2.symm⟩, ?_⟩, h.1.2.symm⟩, ?_⟩
      · obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
        exact SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl.symm, fun (y, x) hyx => sp_hooks_eqUpToRegions_symm (hz (x, y) (List.mem_zip_swap hyx))⟩
      · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
        exact SymTraitRef.eqUpToRegionsList_iff_zip.mpr ⟨hl.symm, fun (y, x) hyx => ihr x (List.of_mem_zip (List.mem_zip_swap hyx)).1 y (hz (x, y) (List.mem_zip_swap hyx))⟩
    | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
  | builtinOrAuto _ _ _ =>
    intro r₂ h; cases r₂ with
    | builtinOrAuto _ _ =>
      rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h.2
      refine ⟨h.1.symm, SymTraitRef.eqUpToRegionsAssoc_iff_zip.mpr ⟨hl.symm, fun (q, p) hqp => ?_⟩⟩
      have hq := hz (p, q) (List.mem_zip_swap hqp); simp only [Bool.and_eq_true, beq_iff_eq] at hq ⊢
      exact ⟨hq.1.symm, sp_hooks_eqUpToRegions_symm hq.2⟩
    | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h

mutual
  noncomputable def SpNestedUnsizedSlicePinsStep (L io : LLBC.Loan → LLBC.Loan)
      (U : LLBC.Loan → Option Nat) (sliceElemOf : SymTy → Option _root_.MiniRust.Ty)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
      (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF × (RegionVar → Nat) :=
    match τ with
    | .pattern τ_in _ => SpNestedUnsizedSlicePinsStep L io U sliceElemOf placePin ℓ_outer nextIdx v τ_in
    | .box τ_in =>
      match v with | .box w => SpNestedUnsizedSlicePinsStep L io U sliceElemOf placePin ℓ_outer nextIdx w τ_in | _ => (iprop(emp), nextIdx)
    | .ref r τ_in .Mut =>
      match v with
      | .borrowMut ℓ_in w_in =>
        let P_here : IProp GF :=
          match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
          | none =>
            match U (L ℓ_in), ovsStripPatternsCore τ_in with
            | some N, .slice _ =>
              iprop(∃ (p_wire : MrPlace) (ℓ_w : LLBC.Loan) (p_thin : MrPlace)
                  (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
                ((L ℓ_in) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wire) ∗ place_meta T p_thin arrMiniTy id off ∗
                ⌜p_thin.ptr.metadata = none ∧
                  p_wire.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                  p_wire.aligned = p_thin.aligned ∧
                  (∀ el, sliceElemOf τ_in = some el → arrMiniTy = .Array el (Int.ofNat N))⌝)
            | _, _ => iprop(emp)
          | some _ => iprop(emp)
        let next₁ : RegionVar → Nat := fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ
        if τ_in.hasBorrows then
          let (P_sub, next₂) := SpNestedUnsizedSlicePinsStep L io U sliceElemOf placePin ℓ_outer next₁ w_in τ_in
          (iprop(P_here ∗ P_sub), next₂)
        else (P_here, next₁)
      | _ => (iprop(emp), nextIdx)
    | .tuple τs =>
      match v with | .tuple vs => SpNestedUnsizedSlicePinsList L io U sliceElemOf placePin ℓ_outer nextIdx vs τs | _ => (iprop(emp), nextIdx)
    | .adt id rs ts cs trs =>
      match v with
      | .tuple vs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => SpNestedUnsizedSlicePinsList L io U sliceElemOf placePin ℓ_outer nextIdx vs fTys
        | none => (iprop(emp), nextIdx)
      | .variant tyId vid disc vs =>
        if tyId == id then
          match enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | some vTys => SpNestedUnsizedSlicePinsList L io U sliceElemOf placePin ℓ_outer nextIdx vs vTys
          | none => (iprop(emp), nextIdx)
        else (iprop(emp), nextIdx)
      | _ => (iprop(emp), nextIdx)
    | .array elemTy _ | .slice elemTy =>
      match v with
      | .array _ es | .slice _ es => SpNestedUnsizedSlicePinsList L io U sliceElemOf placePin ℓ_outer nextIdx es (es.map fun _ => elemTy)
      | _ => (iprop(emp), nextIdx)
    | _ => (iprop(emp), nextIdx)
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def SpNestedUnsizedSlicePinsList (L io : LLBC.Loan → LLBC.Loan)
      (U : LLBC.Loan → Option Nat) (sliceElemOf : SymTy → Option _root_.MiniRust.Ty)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      (RegionVar → Nat) → List SymVal → List SymTy → IProp GF × (RegionVar → Nat)
    | nextIdx, v :: vs, τ :: τs =>
      let (P_hd, next₁) := SpNestedUnsizedSlicePinsStep L io U sliceElemOf placePin ℓ_outer nextIdx v τ
      let (P_tl, next₂) := SpNestedUnsizedSlicePinsList L io U sliceElemOf placePin ℓ_outer next₁ vs τs
      (iprop(P_hd ∗ P_tl), next₂)
    | nextIdx, _, _ => (iprop(emp), nextIdx)
  termination_by _ vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

noncomputable def SpNestedUnsizedSlicePins (L io : LLBC.Loan → LLBC.Loan)
    (U : LLBC.Loan → Option Nat) (sliceElemOf : SymTy → Option _root_.MiniRust.Ty)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
    (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF :=
  (SpNestedUnsizedSlicePinsStep (T := T) (GF := GF) (krate := krate) L io U sliceElemOf placePin ℓ_outer nextIdx v τ).1

theorem sp_nestedInnerAddrPins_mono (krateEnv : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (ni : RegionVar → Nat) (r : RegionVar),
      ni r ≤ (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni v τ).2 r := by
  have hlist : ∀ (vs : List SymVal) (τs : List SymTy) (ni : RegionVar → Nat) (r : RegionVar),
      (∀ v ∈ vs, ∀ τ' ni', ni' r ≤ (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni' v τ').2 r) →
      ni r ≤ (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer ni vs τs).2 r := by
    intro vs; induction vs with
    | nil => intro τs ni r _; cases τs <;> simp [NestedInnerAddrPinsList]
    | cons v vs ihv =>
      intro τs ni r hih; cases τs with | nil => simp [NestedInnerAddrPinsList] | cons τ τs =>
        rw [NestedInnerAddrPinsList.eq_def]; dsimp only
        exact Nat.le_trans (hih v (.head _) τ ni) (ihv τs _ r fun z hz => hih z (.tail _ hz))
  intro v; induction v using SymVal.ind with
  | box w ih =>
    intro τ ni r; cases τ with | pattern b _ => rw [NestedInnerAddrPinsStep.eq_def]; exact (sp_nestedInnerAddrPins_mono krateEnv L io placePin ℓ_outer (.box w) b ni r)
      | box inner => rw [NestedInnerAddrPinsStep.eq_def]; exact ih inner ni r
      | _ => rw [NestedInnerAddrPinsStep.eq_def]; simp
  | borrowMut ℓ_in w ih =>
    intro τ ni r; cases τ with
    | pattern b _ => rw [NestedInnerAddrPinsStep.eq_def]; exact sp_nestedInnerAddrPins_mono krateEnv L io placePin ℓ_outer (.borrowMut ℓ_in w) b ni r
    | ref ρ inner rk => cases rk with | Shared => rw [NestedInnerAddrPinsStep.eq_def]; simp | Mut =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      have h1 : ni r ≤ (if ρ == r then ni r + 1 else ni r) := by split <;> omega
      split
      · exact Nat.le_trans h1 (ih inner _ r)
      · exact h1
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; simp
  | tuple vs ih =>
    intro τ ni r; cases τ with
    | pattern b _ => rw [NestedInnerAddrPinsStep.eq_def]; exact sp_nestedInnerAddrPins_mono krateEnv L io placePin ℓ_outer (.tuple vs) b ni r
    | tuple τs => rw [NestedInnerAddrPinsStep.eq_def]; exact hlist vs τs ni r fun z hz => ih z hz
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krateEnv id rs ts cs trs with | none => simp | some fTys => exact hlist vs fTys ni r fun z hz => ih z hz
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; simp
  | variant tyId vid disc vs ih =>
    intro τ ni r; cases τ with
    | pattern b _ => rw [NestedInnerAddrPinsStep.eq_def]; exact sp_nestedInnerAddrPins_mono krateEnv L io placePin ℓ_outer (.variant tyId vid disc vs) b ni r
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only; split
      · cases enumVariantFieldSymTys? krateEnv id vid disc rs ts cs trs with | none => simp | some vTys => exact hlist vs vTys ni r fun z hz => ih z hz
      · simp
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; simp
  | array et es ih | slice et es ih =>
    intro τ ni r; cases τ with
    | pattern b _ => rw [NestedInnerAddrPinsStep.eq_def]; exact sp_nestedInnerAddrPins_mono krateEnv L io placePin ℓ_outer _ b ni r
    | array el _ | slice el => rw [NestedInnerAddrPinsStep.eq_def]; exact hlist es (es.map fun _ => el) ni r fun z hz => ih z hz
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; simp
  | _ =>
    intro τ ni r; induction τ with
    | pattern b _ ih => rw [NestedInnerAddrPinsStep.eq_def]; exact ih
    | _ => simp [NestedInnerAddrPinsStep]
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_isPlain_of_noBorrows_symBSub (env : HiTypeEnv T GF Eff pc) :
    ∀ {v : SymVal} {τ : SymTy}, τ.hasBorrows = false → SpSymBSubOk env v τ → v.isPlain = true
  | v, .pattern b _, hnb, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    exact sph_isPlain_of_noBorrows_symBSub env (by simpa [SymTy.hasBorrows] using hnb) hsub.2
  | .bool _, _, _, _ | .int _ _, _, _, _ | .char _, _, _, _ | .fnDef _, _, _, _ | .sym _ _, _, _, _ => by
    simp [SymVal.isPlain]
  | .borrowShr _ _, .ref _ _ .Shared, hnb, _ | .borrowMut _ _, .ref _ _ .Mut, hnb, _ => by
    simp [SymTy.hasBorrows] at hnb
  | .box w, .box inner, hnb, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    simpa [SymVal.isPlain] using sph_isPlain_of_noBorrows_symBSub env (by simpa [SymTy.hasBorrows] using hnb) hsub.2
  | .tuple vs, .tuple ts, hnb, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hnb_l : ∀ t ∈ ts, t.hasBorrows = false := fun t ht => by
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb; exact hnb ⟨t, ht⟩
    have hrec : ∀ gs us, gs.length = us.length → (∀ u ∈ us, u.hasBorrows = false) → SpSymBSubOkList env gs us →
        ∀ g ∈ gs, g.isPlain = true := by
      intro gs; induction gs with | nil => intro _ _ _ _ _ hm; cases hm | cons g gs ihg =>
        intro us hl hu hs_l z hz; cases us with | nil => simp at hl | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l
          rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_isPlain_of_noBorrows_symBSub env (hu u (.head _)) hs_l.1
          · exact ihg us (Nat.succ.inj hl) (fun q hq => hu q (.tail _ hq)) hs_l.2 z htl
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec vs ts hsub.2.1 hnb_l hsub.2.2 f hf
  | .tuple vs, .adt id rs ts cs trs, hnb, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, fTys, hf, hlen, hsub_l⟩
    have hnb_l : ∀ t ∈ fTys, t.hasBorrows = false := fun t ht =>
      (hstatic_f := structFieldSymTys?_hasBorrows_false env.krate id rs ts cs trs hnb hf t ht)
    have hrec : ∀ gs us, gs.length = us.length → (∀ u ∈ us, u.hasBorrows = false) → SpSymBSubOkList env gs us →
        ∀ g ∈ gs, g.isPlain = true := by
      intro gs; induction gs with | nil => intro _ _ _ _ _ hm; cases hm | cons g gs ihg =>
        intro us hl hu hs_l z hz; cases us with | nil => simp at hl | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l
          rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_isPlain_of_noBorrows_symBSub env (hu u (.head _)) hs_l.1
          · exact ihg us (Nat.succ.inj hl) (fun q hq => hu q (.tail _ hq)) hs_l.2 z htl
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec vs fTys hlen hnb_l hsub_l f hf
  | .variant tyId vid disc vs, .adt tyId' rs ts cs trs, hnb, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, rfl, vTys, hv, hlen, hsub_l⟩
    have hnb_l : ∀ t ∈ vTys, t.hasBorrows = false := fun t ht =>
      enumVariantFieldSymTys?_hasBorrows_false env.krate tyId vid disc rs ts cs trs hnb hv t ht
    have hrec : ∀ gs us, gs.length = us.length → (∀ u ∈ us, u.hasBorrows = false) → SpSymBSubOkList env gs us →
        ∀ g ∈ gs, g.isPlain = true := by
      intro gs; induction gs with | nil => intro _ _ _ _ _ hm; cases hm | cons g gs ihg =>
        intro us hl hu hs_l z hz; cases us with | nil => simp at hl | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l
          rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_isPlain_of_noBorrows_symBSub env (hu u (.head _)) hs_l.1
          · exact ihg us (Nat.succ.inj hl) (fun q hq => hu q (.tail _ hq)) hs_l.2 z htl
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec vs vTys hlen hnb_l hsub_l f hf
  | .array _ es, .array el _, hnb, hsub | .slice _ es, .slice el, hnb, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hnb_el : el.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    have hrec : ∀ gs, SpSymBSubOkList env gs (List.replicate gs.length el) → ∀ g ∈ gs, g.isPlain = true := by
      intro gs; induction gs with | nil => intro _ _ hm; cases hm | cons g gs ihg =>
        intro hs_l z hz; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
        rcases List.mem_cons.mp hz with rfl | htl
        · exact sph_isPlain_of_noBorrows_symBSub env hnb_el hs_l.1
        · exact ihg hs_l.2 z htl
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec es hsub.2.2.2 f hf
  | _, _, _, hsub => by rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_noBorrowRes_of_symBSub (env : HiTypeEnv T GF Eff pc) :
    ∀ {v : SymVal} {τ : SymTy}, SpSymBSubOk env v τ → ∀ ℓ', v.containsBorrowRes ℓ' = false
  | v, .pattern b _, hsub, ℓ' => by rw [SpSymBSubOk.eq_def] at hsub; exact sph_noBorrowRes_of_symBSub env hsub.2 ℓ'
  | .bool _, _, _, _ | .int _ _, _, _, _ | .char _, _, _, _ | .fnDef _, _, _, _
  | .sym _ _, _, _, _ | .borrowShr _ _, _, _, _ => by simp [SymVal.containsBorrowRes]
  | .box w, .box inner, hsub, ℓ' => by
    rw [SpSymBSubOk.eq_def] at hsub; simpa [SymVal.containsBorrowRes] using sph_noBorrowRes_of_symBSub env hsub.2 ℓ'
  | .borrowMut _ w, .ref _ inner .Mut, hsub, ℓ' => by
    rw [SpSymBSubOk.eq_def] at hsub; simpa [SymVal.containsBorrowRes] using sph_noBorrowRes_of_symBSub env hsub.2 ℓ'
  | .tuple vs, .tuple ts, hsub, ℓ' => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hrec : ∀ gs us, SpSymBSubOkList env gs us → ∀ g ∈ gs, g.containsBorrowRes ℓ' = false := by
      intro gs; induction gs with | nil => intro _ _ hm; cases hm | cons g gs ihg =>
        intro us hs_l z hz; cases us with | nil => rw [SpSymBSubOkList.eq_def] at hs_l; exact False.elim hs_l | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l; rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_noBorrowRes_of_symBSub env hs_l.1 ℓ' | · exact ihg us hs_l.2 z htl
    simp only [SymVal.containsBorrowRes, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec vs ts hsub.2.2 f hf
  | .tuple vs, .adt id rs ts cs trs, hsub, ℓ' => by
    rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, fTys, _, _, hsub_l⟩
    have hrec : ∀ gs us, SpSymBSubOkList env gs us → ∀ g ∈ gs, g.containsBorrowRes ℓ' = false := by
      intro gs; induction gs with | nil => intro _ _ hm; cases hm | cons g gs ihg =>
        intro us hs_l z hz; cases us with | nil => rw [SpSymBSubOkList.eq_def] at hs_l; exact False.elim hs_l | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l; rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_noBorrowRes_of_symBSub env hs_l.1 ℓ' | · exact ihg us hs_l.2 z htl
    simp only [SymVal.containsBorrowRes, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec vs fTys hsub_l f hf
  | .variant tyId vid disc vs, .adt tyId' rs ts cs trs, hsub, ℓ' => by
    rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, _, vTys, _, _, hsub_l⟩
    have hrec : ∀ gs us, SpSymBSubOkList env gs us → ∀ g ∈ gs, g.containsBorrowRes ℓ' = false := by
      intro gs; induction gs with | nil => intro _ _ hm; cases hm | cons g gs ihg =>
        intro us hs_l z hz; cases us with | nil => rw [SpSymBSubOkList.eq_def] at hs_l; exact False.elim hs_l | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l; rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_noBorrowRes_of_symBSub env hs_l.1 ℓ' | · exact ihg us hs_l.2 z htl
    simp only [SymVal.containsBorrowRes, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec vs vTys hsub_l f hf
  | .array _ es, .array el _, hsub, ℓ' | .slice _ es, .slice el, hsub, ℓ' => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hrec : ∀ gs, SpSymBSubOkList env gs (List.replicate gs.length el) → ∀ g ∈ gs, g.containsBorrowRes ℓ' = false := by
      intro gs; induction gs with | nil => intro _ _ hm; cases hm | cons g gs ihg =>
        intro hs_l z hz; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
        rcases List.mem_cons.mp hz with rfl | htl
        · exact sph_noBorrowRes_of_symBSub env hs_l.1 ℓ' | · exact ihg hs_l.2 z htl
    simp only [SymVal.containsBorrowRes, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact hrec es hsub.2.2.2 f hf
  | _, _, hsub, _ => by rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_boxDeref_nil_of_symBSub (env : HiTypeEnv T GF Eff pc) :
    ∀ {v : SymVal} {τ : SymTy}, SpSymBSubOk env v τ → boxDerefPtrPlacesInVal v = []
  | v, .pattern b _, hsub => by rw [SpSymBSubOk.eq_def] at hsub; exact sph_boxDeref_nil_of_symBSub env hsub.2
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .sym _ _, _, _ | .borrowShr _ _, _, _ => by simp [boxDerefPtrPlacesInVal]
  | .box w, .box inner, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub; simpa [boxDerefPtrPlacesInVal] using sph_boxDeref_nil_of_symBSub env hsub.2
  | .borrowMut _ w, .ref _ inner .Mut, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub; simpa [boxDerefPtrPlacesInVal] using sph_boxDeref_nil_of_symBSub env hsub.2
  | .tuple vs, .tuple ts, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hrec : ∀ gs us, SpSymBSubOkList env gs us → ∀ g ∈ gs, boxDerefPtrPlacesInVal g = [] := by
      intro gs; induction gs with | nil => intro _ _ _ hm; cases hm | cons g gs ihg =>
        intro us hs_l z hz; cases us with | nil => rw [SpSymBSubOkList.eq_def] at hs_l; exact False.elim hs_l | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l; rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_boxDeref_nil_of_symBSub env hs_l.1 | · exact ihg us hs_l.2 z htl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _; exact hrec vs ts hsub.2.2 f hf
  | .tuple vs, .adt id rs ts cs trs, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, fTys, _, _, hsub_l⟩
    have hrec : ∀ gs us, SpSymBSubOkList env gs us → ∀ g ∈ gs, boxDerefPtrPlacesInVal g = [] := by
      intro gs; induction gs with | nil => intro _ _ _ hm; cases hm | cons g gs ihg =>
        intro us hs_l z hz; cases us with | nil => rw [SpSymBSubOkList.eq_def] at hs_l; exact False.elim hs_l | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l; rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_boxDeref_nil_of_symBSub env hs_l.1 | · exact ihg us hs_l.2 z htl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _; exact hrec vs fTys hsub_l f hf
  | .variant tyId vid disc vs, .adt tyId' rs ts cs trs, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, _, vTys, _, _, hsub_l⟩
    have hrec : ∀ gs us, SpSymBSubOkList env gs us → ∀ g ∈ gs, boxDerefPtrPlacesInVal g = [] := by
      intro gs; induction gs with | nil => intro _ _ _ hm; cases hm | cons g gs ihg =>
        intro us hs_l z hz; cases us with | nil => rw [SpSymBSubOkList.eq_def] at hs_l; exact False.elim hs_l | cons u us =>
          rw [SpSymBSubOkList.eq_def] at hs_l; rcases List.mem_cons.mp hz with rfl | htl
          · exact sph_boxDeref_nil_of_symBSub env hs_l.1 | · exact ihg us hs_l.2 z htl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _; exact hrec vs vTys hsub_l f hf
  | .array _ es, .array el _, hsub | .slice _ es, .slice el, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    have hrec : ∀ gs, SpSymBSubOkList env gs (List.replicate gs.length el) → ∀ g ∈ gs, boxDerefPtrPlacesInVal g = [] := by
      intro gs; induction gs with | nil => intro _ _ hm; cases hm | cons g gs ihg =>
        intro hs_l z hz; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
        rcases List.mem_cons.mp hz with rfl | htl
        · exact sph_boxDeref_nil_of_symBSub env hs_l.1 | · exact ihg hs_l.2 z htl
    rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _; exact hrec es hsub.2.2.2 f hf
  | _, _, hsub => by rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub
termination_by v τ => (sizeOf v, sizeOf τ)

theorem sph_slice_placeInboundsFor_of_array_bounds
    {H_u : HiTyRel T GF Eff pc} {p_thin p_wide : MrPlace} {N : Nat}
    {elemMiniTy : _root_.MiniRust.Ty} {elemSz : Size} {elemAl : Align}
    (hty : H_u.semInterp.resolvedTy.ty = .Slice elemMiniTy)
    (helay : elemMiniTy.layout? T = some (.Sized elemSz elemAl))
    (hsigned : SpecInt.inBounds (elemSz.bytes * Int.ofNat N) .Signed (Target.ptrSize T) = true)
    (hmeta : p_wide.ptr.metadata = some (.ElementCount (Int.ofNat N)))
    (hthin : p_wide.ptr.thin_pointer = p_thin.ptr.thin_pointer)
    (hal_el : elemAl.isAligned p_wide.ptr.thin_pointer.addr = true) :
    PlaceInboundsForTy T (.Array elemMiniTy (Int.ofNat N)) p_thin ⊢@{IProp GF}
      PlaceInboundsFor H_u p_wide := by
  have hlay_arr : (_root_.MiniRust.Ty.Array elemMiniTy (Int.ofNat N)).layout? T =
      some (.Sized ⟨N * elemSz.raw⟩ elemAl) := by
    rw [Ty.layout?.eq_def]; simp only [Int.ofNat_nonneg, ↓reduceIte, not_lt_of_ge, helay]
    have hm : Size.fromBytes (elemSz.bytes * Int.ofNat N) = some ⟨N * elemSz.raw⟩ := by
      simp [Size.fromBytes, Size.bytes, Int.mul_comm, Int.natCast_mul]
    rw [hm]
  have hlay_sl : H_u.semInterp.resolvedTy.ty.layout? T = some (.Slice elemSz elemAl) := by
    rw [hty, Ty.layout?.eq_def]; simp [helay]
  rw [PlaceInboundsFor_slice hlay_sl, SlicePlaceInbounds_of_len hmeta]
  unfold PlaceInboundsForTy; rw [hlay_arr]
  iintro ⟨%hsab, #Hinb⟩
  have hsab_w : SizedPlaceAddrBounds T p_wide ⟨N * elemSz.raw⟩ elemAl := by
    unfold SizedPlaceAddrBounds at hsab ⊢; rw [hthin]; exact hsab
  have hinb_w : live_place_inbounds T p_wide ⟨N * elemSz.raw⟩ := by
    unfold live_place_inbounds at Hinb ⊢; rw [hthin]; exact Hinb
  isplitr; · ipureintro; exact hal_el
  isplitr; · ipureintro; exact ⟨Int.natCast_nonneg N, hsab_w.to_slice_bounds hsigned⟩
  iexact hinb_w

end SplitPendingUnwrapSection

section SplitPendingUnwrapCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example {τ : SymTy} {t_sub : TyApp} (sc : CharonStateCtx T GF Eff pc krate fd)
    (h : SymTyAppCompat sc.env τ t_sub) (hnsl : ∀ e, ovsStripPatternsCore τ ≠ .slice e) :
    ∃ rty sz al, TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) :=
  sp_compat_resolve?_sized h hnsl

end SplitPendingUnwrapCanaries

end Aeneas.IrisWP
