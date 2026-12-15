/-
  Phase-2 `OwnState` Reference, `BoxDerefTransmute`, Unsizing, & Raw-Pointer Soundness
  (`Aeneas.IrisWP.EvalRvalSoundRef`, Milestone `M58` Part 2).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundRef`
  Imports: `Proofs.Aeneas.IrisWP.EvalRvalSoundCore`
  Handles `[P1-ERS-1]` (lockstep `evalPlace_pending_focus_p2` + `SymPlaceFocusRel`),
  `[P1-ERS-5]` (const-generic `mLen : PolyConst` unsizing), and `[P1-ERS-6]` (`boxDerefTransmute`
  destination typing).
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundCore
import Proofs.LLBC.AstWP
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section RefUnsizeAndRawPtrSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

private theorem ers_ref_pack2 {P₁ P₂ G : IProp GF}
    (h : iprop(P₁ ∗ P₂) ⊢@{IProp GF} G) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ G := by
  iintro H1 H2; iapply h; iframe H1 H2

private theorem ers_ref_pack3 {P₁ P₂ P₃ G : IProp GF}
    (h : iprop(P₁ ∗ P₂ ∗ P₃) ⊢@{IProp GF} G) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ P₃ -∗ G := by
  iintro H1 H2 H3; iapply h; iframe H1 H2 H3

private theorem ers_LPlaceWP_lupd1_r {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr} {Φ : MrPlace → _root_.MiniRust.Ty → IProp GF} :
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self pe
      (fun p ty => LUpd1 κ γt γf E F (Φ p ty)) ⊢@{IProp GF}
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self pe Φ := by
  iintro H
  iapply (LPlaceWP_lupd_r κ γt γf SpawnOblig TermPost tid) $$ [H] []
  · iexact H
  · iintro %p %ty Hlu; iexact Hlu

private theorem ers_ref_fupd_lupd1 {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} {P : IProp GF} :
    (|={E}=> LUpd1 κ γt γf E F P) ⊢@{IProp GF} LUpd1 κ γt γf E F P := by
  unfold LUpd1 LUpd; iintro H Hfr Hp; imod H; iapply H $$ Hfr Hp

theorem ers_resolvePolyTy_rawPtr_mk {bundle : PolyBundle} {monoEnv : MonoEnv}
    {mutbl : Mutability} {ptrTy pt_poly : PolyTyId} {pt_mr : PtrType}
    (hb : bundle.polyTypes[ptrTy]? = some (.RawPtr mutbl pt_poly))
    (hres : resolvePolyTy? T bundle monoEnv ptrTy = .ok (.Ptr pt_mr)) :
    ∃ mk, pt_mr = .Raw mk := by
  have hlt : ptrTy < bundle.polyTypes.size := by
    cases h : bundle.polyTypes[ptrTy]? with
    | none => rw [h] at hb; cases hb
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
  have hget : getPolyTy? bundle ptrTy = .ok (.RawPtr mutbl pt_poly) := by
    unfold getPolyTy?; simp only [hlt, ↓reduceDIte]; rw [(Array.getElem?_eq_some_iff.mp hb).2]; rfl
  have hr := hres
  unfold resolvePolyTy? at hr
  cases hr0 : resolvePoly? T bundle monoEnv ptrTy with
  | error _ => simp [hr0, Functor.map, Except.map] at hr
  | ok r0 =>
    simp only [hr0, Functor.map, Except.map, Except.ok.injEq] at hr
    unfold resolvePoly? at hr0
    rw [hget] at hr0
    dsimp only [bind, Except.bind] at hr0
    cases hmk : resolveMetaKind? T bundle monoEnv pt_poly 63 with
    | error _ => rw [hmk] at hr0; cases hr0
    | ok mk =>
      rw [hmk] at hr0
      dsimp only at hr0
      obtain ⟨r_sc, hr_sc, hr_tail⟩ := ers_except_bind_ok hr0
      obtain ⟨pKey, _, hr_ret⟩ := ers_except_bind_ok hr_tail
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr_ret
      have hty_sc : r_sc.ty = .Ptr (.Raw mk) :=
        ers_scalarResolved_bind_ty_eq T (.Ptr (.Raw mk)) true
          (f := id) (by simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using hr_sc)
      have hty0 : r0.ty = .Ptr (.Raw mk) := by rw [← hr_ret]; exact hty_sc
      rw [hty0] at hr
      cases hr
      exact ⟨mk, rfl⟩

private theorem ers_ref_lowers_inv {tcbKrate : TcbCrate} {bundle : PolyBundle} {ptrSize : Nat}
    {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {destTy : MiniRust.LLBC.Reg.Ty}
    {mRval : PolyValueExpr}
    (hrv : RvalueLowers tcbKrate ptrSize bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl bk).erase) destTy.erase mRval) :
    let mutbl : Mutability := match bk with
      | .Mut | .TwoPhaseMut | .UniqueImmutable => .Mutable
      | _ => .Immutable
    ∃ mTarget ptrTy pt_poly,
      mRval = .AddrOf mTarget ptrTy ∧
      PlaceLowers tcbKrate ptrSize bundle pl.erase mTarget ∧
      bundle.polyTypes[ptrTy]? = some (.Ref mutbl pt_poly) ∧
      TyLowers tcbKrate ptrSize bundle pl.ty.erase pt_poly := by
  intro mutbl
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, RvalueLowers, checkRvalueLowers] at hrv
  cases mRval with | AddrOf mTarget ptrTy => ?_ | _ => simp at hrv
  simp only [Bool.and_eq_true] at hrv
  obtain ⟨hpl, href⟩ := hrv
  cases hpt : bundle.polyTypes[ptrTy]? with
  | none => rw [hpt] at href; simp at href
  | some pty =>
    cases pty <;> rw [hpt] at href <;> simp at href
    rename_i m pt_poly
    obtain ⟨hm, hpl_ty⟩ := href
    subst hm
    exact ⟨mTarget, ptrTy, pt_poly, rfl, hpl, by cases bk <;> exact hpt, hpl_ty⟩

/-- Lockstep `LValWP` bridge for `.AddrOf target pt`: evaluates `LPlaceWP target` first (at pre-state),
    then checks deref and updates `CharonSimInv` in `LUpd1` using the runtime `p_sub` (`[P1-ERS-1]`). -/
theorem ers_lval_addrOf_lockstep {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {E F : CoPset} (self : Thread (BasicMem T))
    {init : List (StackFrame (BasicMem T))} {frame : StackFrame (BasicMem T)}
    (hstack : self.stack = init ++ [frame])
    (target : PlaceExpr) (pt : PtrType)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid E F F self target
      (fun p_sub _ => iprop(∃ D : IProp GF,
        ⌜(D ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
          langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; E {{ fun () => D }})⌝ ∗
        ptr_valid T pc.env p_sub.ptr pt ∗ D ∗
        (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗ LUpd1 κ γt γf E F (Φ (.Ptr p_sub.ptr) (.Ptr pt))))) -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.AddrOf target pt) Φ := by
  iintro Hpl
  iapply (ers_LValWP_lupd1_r κ γt γf SpawnOblig TermPost tid)
  unfold LValWP
  iintro Hframe Hpool
  iapply (iwp_evalValue_addrOf SpawnOblig TermPost tid (Ms := E) self pc.env target pt _
    iprop(LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid E F F self target
      (fun p_sub _ => iprop(∃ D : IProp GF,
        ⌜(D ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
          langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; E {{ fun () => D }})⌝ ∗
        ptr_valid T pc.env p_sub.ptr pt ∗ D ∗
        (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗ LUpd1 κ γt γf E F (Φ (.Ptr p_sub.ptr) (.Ptr pt))))) ∗
      LLBCFrame κ γt γf ∗ NaPool γt F) ?_)
  · iintro ⟨Hpl', Hf, Hp⟩
    irevert Hpl'; unfold LPlaceWP; iintro Hpl'
    ihave H1 := Hpl' $$ Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %D, %hDeref, #Hpv, HD, Hwand⟩
    rcases res with ⟨⟨p_sub, _ty'⟩, th1⟩
    dsimp only at hth; subst hth
    iexists init, frame, D
    isplitr
    · ipureintro; exact ⟨hstack, hDeref⟩
    isplitr
    · iexact Hpv
    isplitl [HD]
    · iexact HD
    iintro ⟨#Hpv', HD'⟩
    isplitr
    · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand
    iframe Hpv' HD'
  · iframe Hpl Hframe Hpool

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.refSharedAlloc` (`[P1-ERS-1]`). -/
theorem evalRefSharedAlloc_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h)
    (hphys : h.hasPhysicalPlace = true) (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v)
    (htyPl : (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) ∧
      noAliasedBoxDerefPtr Ω₁ sp = true ∧ (boxDerefPtrPlacesInVal v).isEmpty = true)
    (htym : semValMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hnotLoanShr : v.isLoanShr = false) (hnoLoans : v.hasLoans = false)
    (hnoBot : v.srHasNoBot = true) (hnoRes : v.hasResBorrow = false)
    (hnoIgn : v.hasIgnored = false) (hnoSymB : v.hasNoSymB = true)
    (hfresh : Ω₁.LoanFresh ℓ) (hwrite : h.write? Ω₁ (.loanShr ℓ v) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl .Shared).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ ty .Shared)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (sc.ctx.carrier_ref ρ ty .Shared).symm a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.borrowShr ℓ ty]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.borrowShr ℓ ty, .ref ρ ty .Shared, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le (τ_new := .ref ρ ty .Shared) hs₀
    (EvalRvalRange.refSharedAlloc valOf hexpr hbounds hres hphys hnotInShr hread htyPl htym
      hnotLoanShr hnoLoans hnoBot hnoRes hnoIgn hnoSymB hfresh hwrite hval)
  obtain ⟨mTarget, ptrTy, pt_poly, rfl, hpl_l, hb_pt, hpl_ty⟩ := ers_ref_lowers_inv hrv
  have ⟨htyPl', hbox_sp, hnoBoxPtr⟩ := htyPl
  have hsub_w :=
    ers_hole_write_allSyms_sub hwrite (fun σ hc =>
      ers_hole_read_syms_sub_allSyms hread σ (by simpa [SymVal.containsSym] using hc))
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  irevert Hsim Hwp Hk
  refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
  · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    iapply (ers_lval_addrOf_lockstep ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid _ rfl mmTarget pt_mr Φ)
    iapply (ers_LPlaceWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    cases hvo : valOf env₁ with
    | none =>
      iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym val" _
        (E := ⊤) (F := ci.entryMask) (P := _))
      iexact Hwp₁
    | some a_val =>
      have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val :=
        (hval env₁ a_val).mp hvo
      irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
      iapply (ers_ref_fupd_lupd1 ctx.κ ci.γt ci.γf)
      imod Hwp₁ with Hψ
      ihave Hfoc := hrwf.refSharedAlloc_focus_p2 fr Ω₁ Ω' env₁ pl sp p_sub subTy h v ty ρ ℓ a_val
        ptrTy pt_mr hstab hplWf hbounds hres hphys hnotInShr hread htyPl' hbox_sp hnoBoxPtr htym
        hnotLoanShr hnoLoans hnoBot hnoRes hnoIgn hnoSymB hfresh hwrite hev_a ⟨pt_poly, hb_pt, hpl_ty⟩ hres_pt
        $$ HsimF
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
      iintro ⟨%_pointee, %D, %⟨_, _, hDeref⟩, #Hpv, HD, Hclose⟩
      iexists D
      isplitr
      · ipureintro; exact hDeref
      isplitr
      · iexact Hpv
      isplitl [HD]
      · iexact HD
      iintro ⟨#Hpv', HD'⟩
      ihave Hcl := Hclose $$ [HD']
      · isplitr
        · iexact Hpv'
        · iexact HD'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
      iintro Hsim_out
      have hagr_tot : SymEnvValsAgreeSymOn Ω' env_exec (env₁.mintFreshLoan Ω₁.allLoans ℓ) :=
        SymEnvValsAgreeSymOn_mintFreshLoan_right
          (SymEnvValsAgreeSymOn_mono_state (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁) hsub_w) Ω₁.allLoans ℓ
      iapply Hk' $$ %(env₁.mintFreshLoan Ω₁.allLoans ℓ) %(cast (sc.ctx.carrier_ref ρ ty .Shared).symm a_val)
        %(.Ptr p_sub.ptr) %(.Ptr pt_mr) [] Hψ Hsim_out
      · ipureintro; exact ⟨hagr_tot, hs₁_out⟩
      · unfold val_valid; iexact Hpv'

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.refSharedReuse` (`[P1-ERS-1]`). -/
theorem evalRefSharedReuse_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal} {ty : SymTy} {ρ : RegionVar}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (ht : t.isHoleTarget = true) (hread : t.read? Ω₁ = some (.loanShr ℓ snap))
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
    (htym : valMatchesErasedTy krate sc.opaqueAdts snap ty = true)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals snap ty a)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl .Shared).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ ty .Shared)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (sc.ctx.carrier_ref ρ ty .Shared).symm a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.borrowShr ℓ ty]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowShr ℓ ty, .ref ρ ty .Shared, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le (τ_new := .ref ρ ty .Shared) hs₀
    (EvalRvalRange.refSharedReuse valOf hexpr hbounds hres ht hread htyPl htym hval)
  obtain ⟨mTarget, ptrTy, pt_poly, rfl, hpl_l, hb_pt, hpl_ty⟩ := ers_ref_lowers_inv hrv
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  irevert Hsim Hwp Hk
  refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
  · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    iapply (ers_lval_addrOf_lockstep ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid _ rfl mmTarget pt_mr Φ)
    iapply (ers_LPlaceWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    cases hvo : valOf env₁ with
    | none =>
      iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym val" _
        (E := ⊤) (F := ci.entryMask) (P := _))
      iexact Hwp₁
    | some a_val =>
      have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals snap ty a_val :=
        (hval env₁ a_val).mp hvo
      irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
      iapply (ers_ref_fupd_lupd1 ctx.κ ci.γt ci.γf)
      imod Hwp₁ with Hψ
      ihave Hfoc := hrwf.refSharedReuse_focus_p2 fr Ω₁ env₁ pl sp p_sub subTy t ℓ snap ty ρ a_val
        ptrTy pt_mr hstab hplWf hbounds hres ht hread htyPl htym hev_a ⟨pt_poly, hb_pt, hpl_ty⟩ hres_pt
        $$ HsimF
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
      iintro ⟨%_pointee, %D, %⟨_, _, hDeref⟩, #Hpv, HD, Hclose⟩
      iexists D
      isplitr
      · ipureintro; exact hDeref
      isplitr
      · iexact Hpv
      isplitl [HD]
      · iexact HD
      iintro ⟨#Hpv', HD'⟩
      ihave Hcl := Hclose $$ [HD']
      · isplitr
        · iexact Hpv'
        · iexact HD'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
      iintro Hsim_out
      have hagr_tot : SymEnvValsAgreeSymOn Ω₁ env_exec (env₁.mintFreshLoan Ω₁.allLoans ℓ) :=
        SymEnvValsAgreeSymOn_mintFreshLoan_right (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁) Ω₁.allLoans ℓ
      iapply Hk' $$ %(env₁.mintFreshLoan Ω₁.allLoans ℓ) %(cast (sc.ctx.carrier_ref ρ ty .Shared).symm a_val)
        %(.Ptr p_sub.ptr) %(.Ptr pt_mr) [] Hψ Hsim_out
      · ipureintro; exact ⟨hagr_tot, hs₁_out⟩
      · unfold val_valid; iexact Hpv'

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.refSharedStatic` (`[P1-ERS-1]`). -/
theorem evalRefSharedStatic_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {gid : GlobalDeclId} {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlaceRead Ω₁ sp (.global gid []))
    (hsglob : sc.sglobSig gid = some entry)
    (hstat : Ω₁.getStaticLoan? entry.loanId = some entry.symTy)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl .Shared).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref .erased entry.symTy .Shared)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            pure (env₁, cast (sc.ctx.carrier_ref .erased entry.symTy .Shared).symm entry.layer1)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.borrowShr entry.loanId entry.symTy]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowShr entry.loanId entry.symTy, .ref .erased entry.symTy .Shared, mv, ty_mr)]
          env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.refSharedStatic hexpr hbounds hres hsglob hstat)
  obtain ⟨mTarget, ptrTy, pt_poly, rfl, hpl_l, hb_pt, hpl_ty⟩ := ers_ref_lowers_inv hrv
  iintro Hsim Hwp Hk
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  irevert Hsim Hwp Hk
  refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
  · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    iapply (ers_lval_addrOf_lockstep ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid _ rfl mmTarget pt_mr Φ)
    iapply (ers_LPlaceWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
    iapply (ers_ref_fupd_lupd1 ctx.κ ci.γt ci.γf)
    imod Hwp₁ with Hψ
    ihave Hfoc := hrwf.refSharedStatic_focus_p2 fr Ω₁ env₁ pl sp p_sub subTy gid entry
      ptrTy pt_mr hstab hplWf hbounds hres hsglob hstat ⟨pt_poly, hb_pt, hpl_ty⟩ hres_pt $$ HsimF
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
    iintro ⟨%_pointee, %D, %⟨_, _, hDeref⟩, #Hpv, HD, Hclose⟩
    iexists D
    isplitr
    · ipureintro; exact hDeref
    isplitr
    · iexact Hpv
    isplitl [HD]
    · iexact HD
    iintro ⟨#Hpv', HD'⟩
    ihave Hcl := Hclose $$ [HD']
    · isplitr
      · iexact Hpv'
      · iexact HD'
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
    iintro Hsim_out
    iapply Hk' $$ %env₁ %(cast (sc.ctx.carrier_ref .erased entry.symTy .Shared).symm entry.layer1)
      %(.Ptr p_sub.ptr) %(.Ptr pt_mr) [] Hψ Hsim_out
    · ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁, hs₁_out⟩
    · unfold val_valid; iexact Hpv'

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.refMut` (`[P1-ERS-1]`). -/
theorem evalRefMut_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hs₀ : Ω.freshSym ≤ s₀)
    (hbk : bk = .Mut ∨ bk = .UniqueImmutable)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (hphys : h.hasPhysicalPlace = true) (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v)
    (htyPl : (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) ∧
      (boxDerefPtrPlacesInVal v).isEmpty = true)
    (htym : semValMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hnoLoans : v.hasLoans = false) (hnoBot : v.srHasNoBot = true)
    (hnoRes : v.hasResBorrow = false) (hnoIgn : v.hasIgnored = false)
    (hfresh : Ω₁.LoanFresh ℓ) (hwrite : h.write? Ω₁ (.loanMut ℓ ty) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl bk).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ ty .Mut)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (sc.ctx.carrier_ref ρ ty .Mut).symm a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.borrowMut ℓ v]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.borrowMut ℓ v, .ref ρ ty .Mut, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le (τ_new := .ref ρ ty .Mut) hs₀
    (EvalRvalRange.refMut valOf hbk hexpr hbounds hres hbox hphys hnotInShr hread htyPl htym
      hnoLoans hnoBot hnoRes hnoIgn hfresh hwrite hval)
  obtain ⟨mTarget, ptrTy, pt_poly, rfl, hpl_l, hb_pt, hpl_ty⟩ := ers_ref_lowers_inv hrv
  have ⟨htyPl', hnoBoxPtr⟩ := htyPl
  have hb_pt_mut : pc.bundle.polyTypes[ptrTy]? = some (.Ref .Mutable pt_poly) := by
    rcases hbk with rfl | rfl <;> exact hb_pt
  have hsub_w :=
    ers_hole_write_allSyms_sub hwrite (fun _ hc => by simp [SymVal.containsSym] at hc)
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  irevert Hsim Hwp Hk
  refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
  · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    iapply (ers_lval_addrOf_lockstep ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid _ rfl mmTarget pt_mr Φ)
    iapply (ers_LPlaceWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    cases hvo : valOf env₁ with
    | none =>
      iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym val" _
        (E := ⊤) (F := ci.entryMask) (P := _))
      iexact Hwp₁
    | some a_val =>
      have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val :=
        (hval env₁ a_val).mp hvo
      irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
      iapply (ers_ref_fupd_lupd1 ctx.κ ci.γt ci.γf)
      imod Hwp₁ with Hψ
      ihave Hfoc := hrwf.refMut_focus_p2 fr Ω₁ Ω' env₁ pl sp p_sub subTy h v ty ρ ℓ a_val
        ptrTy pt_mr hstab hplWf hbounds hres hbox hphys hnotInShr hread htyPl' hnoBoxPtr htym
        hnoLoans hnoBot hnoRes hnoIgn hfresh hwrite hev_a ⟨pt_poly, hb_pt_mut, hpl_ty⟩ hres_pt
        $$ HsimF
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
      iintro ⟨%_pointee, %D, %⟨_, _, hDeref⟩, #Hpv, HD, Hclose⟩
      iexists D
      isplitr
      · ipureintro; exact hDeref
      isplitr
      · iexact Hpv
      isplitl [HD]
      · iexact HD
      iintro ⟨#Hpv', HD'⟩
      ihave Hcl := Hclose $$ [HD']
      · isplitr
        · iexact Hpv'
        · iexact HD'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
      iintro Hsim_out
      have hagr_tot : SymEnvValsAgreeSymOn Ω' env_exec (env₁.mintFreshLoan Ω₁.allLoans ℓ) :=
        SymEnvValsAgreeSymOn_mintFreshLoan_right
          (SymEnvValsAgreeSymOn_mono_state (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁) hsub_w) Ω₁.allLoans ℓ
      iapply Hk' $$ %(env₁.mintFreshLoan Ω₁.allLoans ℓ) %(cast (sc.ctx.carrier_ref ρ ty .Mut).symm a_val)
        %(.Ptr p_sub.ptr) %(.Ptr pt_mr) [] Hψ Hsim_out
      · ipureintro; exact ⟨hagr_tot, hs₁_out⟩
      · unfold val_valid; iexact Hpv'

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.refTwoPhase` (`[P1-ERS-1]`). -/
theorem evalRefTwoPhase_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (hphys : h.hasPhysicalPlace = true) (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v)
    (htyPl : (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) ∧
      (boxDerefPtrPlacesInVal v).isEmpty = true)
    (htym : semValMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hnotLoanShr : v.isLoanShr = false) (hnoLoans : v.hasLoans = false)
    (hnoBot : v.srHasNoBot = true) (hnoRes : v.hasResBorrow = false) (hnoIgn : v.hasIgnored = false)
    (hfresh : Ω₁.LoanFresh ℓ) (hwrite : h.write? Ω₁ (.loanShr ℓ v) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl .TwoPhaseMut).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ ty .Mut)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (sc.ctx.carrier_ref ρ ty .Mut).symm a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.borrowRes ℓ ty]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.borrowRes ℓ ty, .ref ρ ty .Mut, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le (τ_new := .ref ρ ty .Mut) hs₀
    (EvalRvalRange.refTwoPhase valOf hexpr hbounds hres hbox hphys hnotInShr hread htyPl htym
      hnotLoanShr hnoLoans hnoBot hnoRes hnoIgn hfresh hwrite hval)
  obtain ⟨mTarget, ptrTy, pt_poly, rfl, hpl_l, hb_pt, hpl_ty⟩ := ers_ref_lowers_inv hrv
  have ⟨htyPl', hnoBoxPtr⟩ := htyPl
  have hsub_w :=
    ers_hole_write_allSyms_sub hwrite (fun σ hc =>
      ers_hole_read_syms_sub_allSyms hread σ (by simpa [SymVal.containsSym] using hc))
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  irevert Hsim Hwp Hk
  refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
  · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    iapply (ers_lval_addrOf_lockstep ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid _ rfl mmTarget pt_mr Φ)
    iapply (ers_LPlaceWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    cases hvo : valOf env₁ with
    | none =>
      iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym val" _
        (E := ⊤) (F := ci.entryMask) (P := _))
      iexact Hwp₁
    | some a_val =>
      have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val :=
        (hval env₁ a_val).mp hvo
      irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
      iapply (ers_ref_fupd_lupd1 ctx.κ ci.γt ci.γf)
      imod Hwp₁ with Hψ
      ihave Hfoc := hrwf.refTwoPhase_focus_p2 fr Ω₁ Ω' env₁ pl sp p_sub subTy h v ty ρ ℓ a_val
        ptrTy pt_mr hstab hplWf hbounds hres hbox hphys hnotInShr hread htyPl' hnoBoxPtr htym
        hnotLoanShr hnoLoans hnoBot hnoRes hnoIgn hfresh hwrite hev_a ⟨pt_poly, hb_pt, hpl_ty⟩ hres_pt
        $$ HsimF
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
      iintro ⟨%_pointee, %D, %⟨_, _, hDeref⟩, #Hpv, HD, Hclose⟩
      iexists D
      isplitr
      · ipureintro; exact hDeref
      isplitr
      · iexact Hpv
      isplitl [HD]
      · iexact HD
      iintro ⟨#Hpv', HD'⟩
      ihave Hcl := Hclose $$ [HD']
      · isplitr
        · iexact Hpv'
        · iexact HD'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
      iintro Hsim_out
      have hagr_tot : SymEnvValsAgreeSymOn Ω' env_exec (env₁.mintFreshLoan Ω₁.allLoans ℓ) :=
        SymEnvValsAgreeSymOn_mintFreshLoan_right
          (SymEnvValsAgreeSymOn_mono_state (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁) hsub_w) Ω₁.allLoans ℓ
      iapply Hk' $$ %(env₁.mintFreshLoan Ω₁.allLoans ℓ) %(cast (sc.ctx.carrier_ref ρ ty .Mut).symm a_val)
        %(.Ptr p_sub.ptr) %(.Ptr pt_mr) [] Hψ Hsim_out
      · ipureintro; exact ⟨hagr_tot, hs₁_out⟩
      · unfold val_valid; iexact Hpv'

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.refFake` (`[P1-ERS-1]`). -/
theorem evalRefFake_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v : SymVal} {ty : SymTy}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hs₀ : Ω.freshSym ≤ s₀)
    (hbk : bk = .Shallow ∨ bk = .Fake)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v ty)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
    (htym : semValMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hinit : v.srHasNoBot = true)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Ref pl bk).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref .erased ty .Shared)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁, cast (sc.ctx.carrier_ref .erased ty .Shared).symm a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.borrowFake ty]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowFake ty, .ref .erased ty .Shared, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.refFake valOf hbk hexpr hbounds hres hread htyPl htym hinit hval)
  obtain ⟨mTarget, ptrTy, pt_poly, rfl, hpl_l, hb_pt, hpl_ty⟩ := ers_ref_lowers_inv hrv
  have hb_pt_imm : pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) := by
    rcases hbk with rfl | rfl <;> exact hb_pt
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  irevert Hsim Hwp Hk
  refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
  · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    iapply (ers_lval_addrOf_lockstep ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid _ rfl mmTarget pt_mr Φ)
    iapply (ers_LPlaceWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    cases hvo : valOf env₁ with
    | none =>
      iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym val" _
        (E := ⊤) (F := ci.entryMask) (P := _))
      iexact Hwp₁
    | some a_val =>
      have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val :=
        (hval env₁ a_val).mp hvo
      irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
      iapply (ers_ref_fupd_lupd1 ctx.κ ci.γt ci.γf)
      imod Hwp₁ with Hψ
      ihave Hfoc := hrwf.refFake_focus_p2 fr Ω₁ env₁ pl sp p_sub subTy t v ty a_val
        ptrTy pt_mr hstab hplWf hbounds hres hread htyPl htym hinit hev_a ⟨pt_poly, hb_pt_imm, hpl_ty⟩ hres_pt
        $$ HsimF
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
      iintro ⟨%_pointee, %D, %⟨_, _, hDeref⟩, #Hpv, HD, Hclose⟩
      iexists D
      isplitr
      · ipureintro; exact hDeref
      isplitr
      · iexact Hpv
      isplitl [HD]
      · iexact HD
      iintro ⟨#Hpv', HD'⟩
      ihave Hcl := Hclose $$ [HD']
      · isplitr
        · iexact Hpv'
        · iexact HD'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
      iintro Hsim_out
      iapply Hk' $$ %env₁ %(cast (sc.ctx.carrier_ref .erased ty .Shared).symm a_val)
        %(.Ptr p_sub.ptr) %(.Ptr pt_mr) [] Hψ Hsim_out
      · ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁, hs₁_out⟩
      · unfold val_valid; iexact Hpv'

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.boxDerefTransmute` (`[P1-ERS-6]`). -/
theorem evalBoxDerefTransmute_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    {kind : CastKind} {op : MiniRust.LLBC.Reg.Operand}
    {boxPl : MiniRust.LLBC.Reg.Place} {boxSp : SymPlace} {innerTy : SymTy} {rk : RefKind}
    {h_box : SymHole} {inner : SymVal}
    (hs₀ : Ω.freshSym ≤ s₀) (hle : s₀ ≤ s₁)
    (hkind : kind = .Other "BoxDerefTransmute" ∨
      ∃ t, kind = .Transmute t ∧
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
          some (.rawPtr innerTy rk))
    (hext : extractBoxPlaceAndTy? krate sc.ctx.aliasFuel op = some (boxPl, boxSp, innerTy))
    (hbounds : PlaceBoundsOk Ω boxSp) (hres : ResolvePlace Ω boxSp h_box)
    (hbox : h_box.read? Ω = some (.box inner))
    (heq : sc.ctx.carrier (.rawPtr innerTy rk) = _root_.Aeneas.Std.Usize)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast kind) op) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast kind) op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.rawPtr innerTy rk))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.rawPtr innerTy rk)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (pure (env_exec, cast heq.symm (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := .Usize)))) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω env_exec env_out ∧
          (pushPendingAnons Ω [.boxDerefPtr boxSp innerTy]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω
          [(.boxDerefPtr boxSp innerTy, .rawPtr innerTy rk, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le (opaqueAdts := sc.opaqueAdts) (sglobSig := sc.sglobSig) hs₀
    (EvalRvalRange.boxDerefTransmute hle hkind hext hbounds hres hbox heq)
  have hunpack : ∃ tgt innerExpr, mRval = .UnOp (.Cast (.Transmute tgt)) innerExpr := by
    have hrv' : _ := hrv
    dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase,
      MiniRust.LLBC.Reg.CastKind.erase, RvalueLowers, checkRvalueLowers, checkCastLowers] at hrv'
    rcases hkind with rfl | ⟨t, rfl, _⟩
    · simp at hrv'
    · cases mRval with
      | UnOp u innerExpr =>
        cases u with
        | Cast c =>
          cases c with
          | Transmute tgt => exact ⟨tgt, innerExpr, rfl⟩
          | _ => simp at hrv'
        | _ => simp at hrv'
      | _ => simp at hrv'
  obtain ⟨tgt, innerExpr, rfl⟩ := hunpack
  obtain ⟨_mIn, targetTy, hres_t, _hv_in, _⟩ := ers_valueInst_transmute_inv hvi
  iintro Hsim Hwp Hk
  irevert Hwp; rw [wpWith_pure]; iintro Hwp
  iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  imod Hwp with Hψ; imodintro
  irevert Hsim Hψ Hk
  refine ers_ref_pack3 (lval_valueInst_unOp_cast_transmute ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi hres_t Φ _ ?_)
  · intro mInner hv_in'; iintro ⟨Hsim', Hψ', Hk'⟩
    have hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel boxPl = true := by
      have hop_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel op = true :=
        ((Bool.and_eq_true _ _).mp hrvWf).1
      cases op with
      | Copy srcPl =>
        rcases srcPl with ⟨kind_s, ty_s⟩
        cases kind_s with
        | Local _ | Global _ _ => simp [extractBoxPlaceAndTy?] at hext
        | Projection base elem =>
          cases elem with
          | Field variant fid =>
            cases fid with
            | succ _ => simp [extractBoxPlaceAndTy?] at hext
            | zero =>
              simp only [extractBoxPlaceAndTy?] at hext
              split at hext <;> try contradiction
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hext
              obtain ⟨_, _, hbp, _, _⟩ := hext
              have hsrc_wf : checkPlaceAstWf krate fd sc.ctx.aliasFuel ⟨.Projection base (.Field variant 0), ty_s⟩ = true := by
                simpa [checkOperandAstWf] using hop_wf
              rw [← hbp]
              exact ers_checkPlaceAstWf_unwrapBoxField0Place ⟨.Projection base (.Field variant 0), ty_s⟩ hsrc_wf
          | Deref | Index _ _ | Subslice _ _ _ | Offset _ _ | PtrMetadata =>
            simp [extractBoxPlaceAndTy?] at hext
      | Move _ | Const _ => simp [extractBoxPlaceAndTy?] at hext
    icases hrwf.boxDerefTransmute_focus_p2 fr Ω env_exec kind op boxPl boxSp innerTy rk h_box inner
      destTy tgt innerExpr targetTy mInner hstab hrvWf hkind hext hplWf hbounds hres hbox hrv hdestTy hres_t hv_in'
      $$ Hsim' with ⟨%old_ty, %v_in, %oldAl, %newAl, %sz, %bytes, %raw_val, %D, %htrans, #Hvv, Hwp_in, Hclose⟩
    subst hth
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hclose Hψ' Hk'] Hwp_in
    iintro %v' %ty' ⟨%⟨rfl, rfl⟩, HD⟩
    iexists oldAl, newAl, sz, bytes, raw_val, D
    isplitr
    · ipureintro; exact htrans
    isplitr
    · iexact Hvv
    isplitl [HD]
    · iexact HD
    iintro ⟨#Hvv', HD'⟩
    ihave Hsim_out := Hclose $$ [HD']
    · isplitr
      · iexact Hvv'
      · iexact HD'
    iapply Hk' $$ %env_exec %(cast heq.symm (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := .Usize)))
      %raw_val %targetTy [] Hψ' Hsim_out Hvv'
    ipureintro; exact ⟨SymEnvValsAgreeSymOn_refl Ω env_exec, hs₁_out⟩

private theorem ers_unsizeArray_common_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {target : MiniRust.LLBC.Reg.Ty} {umeta : UnsizingMetadata} {path : List Nat}
    {op : MiniRust.LLBC.Reg.Operand} {v_arr v_sl : SymVal}
    {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {rk : RefKind}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.array elemTy len) rk))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op
      v_arr (.ref ρ (.array elemTy len) rk) Ω₁ it_op)
    (hs₁_out : (pushPendingAnons Ω₁ [v_sl]).freshSym ≤ s₁)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast (.Unsize target umeta path)) op) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) rk))
    (hrepack : ∀ (env₁ : SymExecEnv sc.ctx) (mv_op : MrValue) (ty_op : _root_.MiniRust.Ty) (tgtPty : PolyTyId) (pt : PtrType),
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty →
      (IntType.usizeTy T).canRepresent (Int.ofNat len) = true →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt) →
      pt.metaKind = .ElementCount →
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(v_arr, .ref ρ (.array elemTy len) rk, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
          ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
            ty_op = .Ptr ptr_ty_in ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid
                (pc.env.checkPtrDerefLang
                  (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
          D ∗
          (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω₁
              [(v_sl, .ref ρ (.slice elemTy) rk,
                .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
              env₁ extHook))))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.slice elemTy) rk)) → IProp GF) :
    let h1 : sc.ctx.carrier (.ref ρ (.array elemTy len) rk) = List (sc.ctx.carrier elemTy) := by
      rw [sc.ctx.carrier_ref, sc.ctx.carrier_array]
    let h2 : sc.ctx.carrier (.ref ρ (.slice elemTy) rk) = List (sc.ctx.carrier elemTy) := by
      rw [sc.ctx.carrier_ref, sc.ctx.carrier_slice]
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a) ← it_op env_exec
            pure (env₁, cast (h1.trans h2.symm) a)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [v_sl]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(v_sl, .ref ρ (.slice elemTy) rk, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  intro h1 h2
  obtain ⟨tgtPty, usizeId, pt, mOp, mLen, mt, rfl, hty_tgt, hop_l, hres_pt, hmk_pt, hcan_len, ⟨_ps_us, husize⟩, hmLen⟩ :=
    hrwf.unsizeArray_lowers_inv hop hrvWf hdestTy hrv hvi
  have hconst_len : ∀ (mRight : ValueExpr),
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.Constant mLen usizeId) mRight →
      ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
          th mRight (fun rv rty => iprop(⌜rv = .Int (Int.ofNat len) ∧ rty = .Int mt⌝)) := by
    intro mRight hvR
    cases hvR with
    | constant _ _ mTy _ hres _ hc =>
      have hm : mTy = .Int mt := ers_resolvePolyTy_of_int husize hres
      subst hm
      rw [hmLen mRight hc]
      exact lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th (Int.ofNat len) (.Int mt)
    | _ =>
      cases hres' : resolvePolyTy? T pc.bundle ctx.κ.monoEnv usizeId with
      | error _ => simp_all
      | ok rty =>
        have hr := ers_resolvePolyTy_of_int husize hres'
        subst hr
        simp_all
  have runWide : ∀ (mmWide : ValueExpr)
      (hvi_w : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
        (.BinOp (.ConstructWidePointer tgtPty false) (.UnOp .GetThinPointer mOp)
          (.Constant mLen usizeId)) mmWide)
      (Φ_w : MrValue → _root_.MiniRust.Ty → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a) ← it_op env_exec; pure (env₁, cast (h1.trans h2.symm) a)) Ψ -∗
      (∀ env_out a_out widePtr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧ (pushPendingAnons Ω₁ [v_sl]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(v_sl, .ref ρ (.slice elemTy) rk, .Ptr widePtr, .Ptr pt)] env_out extHook -∗
        ptr_valid T pc.env widePtr pt -∗
        Φ_w (.Ptr widePtr) (.Ptr pt)) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmWide Φ_w := fun mmWide hvi_w Φ_w => by
    iintro Hsim Hwp Hk
    irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    irevert Hsim Hwp Hk
    refine ers_ref_pack3 (lval_valueInst_binOp_constructWidePointer_slice ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th hvi_w hres_pt hmk_pt _ _ ?_)
    · intro mLeft mRight hvL hvR; iintro ⟨Hsim', Hwp', Hk'⟩
      irevert Hsim' Hwp' Hk'
      refine ers_ref_pack3 (lval_valueInst_unOp_getThinPointer ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid th hvL _ _ ?_)
      · intro mmOp hv_op; iintro ⟨Hsim'', Hwp'', Hk''⟩
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim''
        iapply (ers_LValWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop
          (checkOperandAstWf_to_fd ((Bool.and_eq_true _ _).mp hrvWf).1) hop_l hv_op)
          $$ HsimP Hwp''
        iintro %env₁ %a₁ %mv_op %ty_op %⟨hagr₀₁, _, _⟩ Hcont Hsim₁ #_
        irevert Hsim₁; simp only [List.nil_append]; iintro Hsim₁
        ihave Hrep := hrepack env₁ mv_op ty_op tgtPty pt hty_tgt hcan_len hres_pt hmk_pt $$ Hsim₁
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hcont Hk''] Hrep
        iintro ⟨%thin_ptr, %ptr_ty_in, %D, %⟨hmv_op, hty_op, _hcan, hDeref⟩, #Hpv, HD, Hclose⟩
        iexists (ThinPointer.widen thin_ptr none), ptr_ty_in
        isplitr
        · ipureintro; exact ⟨hmv_op, hty_op⟩
        ihave Hlen := hconst_len mRight hvR
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
          $$ [Hcont Hk'' HD Hclose] Hlen
        iintro %rv %_ ⟨%hrv_eq, _⟩
        iexists thin_ptr, (Int.ofNat len), D
        isplitr
        · ipureintro; exact ⟨rfl, hrv_eq, hDeref⟩
        isplitr
        · iexact Hpv
        isplitl [HD]
        · iexact HD
        iintro ⟨#Hpv', HD'⟩
        ihave Hsim_out := Hclose $$ [HD']
        · isplitr
          · iexact Hpv'
          · iexact HD'
        irevert Hcont; rw [wpWith_pure]; iintro Hψ
        imod Hψ; imodintro
        iapply Hk'' $$ %env₁ %(cast (h1.trans h2.symm) a₁)
          %(ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) [] Hψ Hsim_out Hpv'
        ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁, hs₁_out⟩
  iintro Hsim Hwp Hk
  iapply (runWide mmRval hvi Φ) $$ Hsim Hwp
  iintro %env_out %a_out %widePtr %hp Hψ Hsim_out #Hpv
  iapply Hk $$ %env_out %a_out %(.Ptr widePtr) %(.Ptr pt) [] Hψ Hsim_out
  · ipureintro; exact hp
  · unfold val_valid; iexact Hpv

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.unsizeArrayShr`. -/
theorem evalUnsizeArrayShr_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {target : MiniRust.LLBC.Reg.Ty} {umeta : UnsizingMetadata} {path : List Nat}
    {op : MiniRust.LLBC.Reg.Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.array elemTy len) .Shared))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op
      (.borrowShr ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Shared) Ω₁ it_op)
    (hnoBor : elemTy.hasBorrows = false)
    (hshrArr : Ω₁.hasLoanShrArray ℓ len = true)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast (.Unsize target umeta path)) op) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Shared))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.slice elemTy) .Shared)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a) ← it_op env_exec
            have h1 : sc.ctx.carrier (.ref ρ (.array elemTy len) .Shared) = List (sc.ctx.carrier elemTy) := by
              rw [sc.ctx.carrier_ref, sc.ctx.carrier_array]
            have h2 : sc.ctx.carrier (.ref ρ (.slice elemTy) .Shared) = List (sc.ctx.carrier elemTy) := by
              rw [sc.ctx.carrier_ref, sc.ctx.carrier_slice]
            pure (env₁, cast (h1.trans h2.symm) a)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.borrowShr ℓ (.slice elemTy)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowShr ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Shared, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ :=
  ers_unsizeArray_common_sound hrwf hstab fr th hth env_exec hs₀ hop
    (evalRvalRange_freshSym_le (rv := .UnaryOp (.Cast (.Unsize target umeta path)) op) hs₀
      (EvalRvalRange.unsizeArrayShr hop hnoBor hshrArr)) hrvWf hrv hvi hdestTy
    (fun env₁ mv_op ty_op tgtPty pt hty_t hcan hres hmk =>
      hrwf.unsizeArrayShr_repack_p2 fr Ω₁ env₁ ℓ ρ elemTy len mv_op ty_op tgtPty pt
        hstab hnoBor hshrArr hty_t hdestTy hcan hres hmk)
    Φ Ψ

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.unsizeArrayMut`. -/
theorem evalUnsizeArrayMut_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {target : MiniRust.LLBC.Reg.Ty} {umeta : UnsizingMetadata} {path : List Nat}
    {op : MiniRust.LLBC.Reg.Operand} {ℓ : LLBC.Loan} {ρ : RegionVar}
    {elemTy : SymTy} {len : Nat} {es : List SymVal}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op
      (.borrowMut ℓ (.array elemTy es)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op)
    (hnoBor : elemTy.hasBorrows = false)
    (hloanArr : Ω₁.hasLoanMutArray ℓ len = true)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast (.Unsize target umeta path)) op) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Mut))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.slice elemTy) .Mut)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a) ← it_op env_exec
            have h1 : sc.ctx.carrier (.ref ρ (.array elemTy len) .Mut) = List (sc.ctx.carrier elemTy) := by
              rw [sc.ctx.carrier_ref, sc.ctx.carrier_array]
            have h2 : sc.ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (sc.ctx.carrier elemTy) := by
              rw [sc.ctx.carrier_ref, sc.ctx.carrier_slice]
            pure (env₁, cast (h1.trans h2.symm) a)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.borrowMut ℓ (.slice elemTy es)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowMut ℓ (.slice elemTy es), .ref ρ (.slice elemTy) .Mut, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ :=
  ers_unsizeArray_common_sound hrwf hstab fr th hth env_exec hs₀ hop
    (evalRvalRange_freshSym_le (rv := .UnaryOp (.Cast (.Unsize target umeta path)) op) hs₀
      (EvalRvalRange.unsizeArrayMut hop hnoBor hloanArr)) hrvWf hrv hvi hdestTy
    (fun env₁ mv_op ty_op tgtPty pt hty_t hcan hres hmk =>
      hrwf.unsizeArrayMut_repack_p2 fr Ω₁ env₁ ℓ ρ elemTy len es mv_op ty_op tgtPty pt
        hstab hunsizeStab hnoBor hloanArr hty_t hdestTy hcan hres hmk)
    Φ Ψ

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.unsizeArrayRes`. -/
theorem evalUnsizeArrayRes_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {target : MiniRust.LLBC.Reg.Ty} {umeta : UnsizingMetadata} {path : List Nat}
    {op : MiniRust.LLBC.Reg.Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op
      (.borrowRes ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op)
    (hnoBor : elemTy.hasBorrows = false)
    (hshrArr : Ω₁.hasLoanShrArray ℓ len = true)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast (.Unsize target umeta path)) op) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Mut))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.slice elemTy) .Mut)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a) ← it_op env_exec
            have h1 : sc.ctx.carrier (.ref ρ (.array elemTy len) .Mut) = List (sc.ctx.carrier elemTy) := by
              rw [sc.ctx.carrier_ref, sc.ctx.carrier_array]
            have h2 : sc.ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (sc.ctx.carrier elemTy) := by
              rw [sc.ctx.carrier_ref, sc.ctx.carrier_slice]
            pure (env₁, cast (h1.trans h2.symm) a)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.borrowRes ℓ (.slice elemTy)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowRes ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Mut, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ :=
  ers_unsizeArray_common_sound hrwf hstab fr th hth env_exec hs₀ hop
    (evalRvalRange_freshSym_le (rv := .UnaryOp (.Cast (.Unsize target umeta path)) op) hs₀
      (EvalRvalRange.unsizeArrayRes hop hnoBor hshrArr)) hrvWf hrv hvi hdestTy
    (fun env₁ mv_op ty_op tgtPty pt hty_t hcan hres hmk =>
      hrwf.unsizeArrayRes_repack_p2 fr Ω₁ env₁ ℓ ρ elemTy len mv_op ty_op tgtPty pt
        hstab hnoBor hshrArr hty_t hdestTy hcan hres hmk)
    Φ Ψ

/-- Soundness for custom-DST struct/slice wide-pointer unsizing (`ConstructWidePointer ...` with `.ElementCount` metadata). -/
theorem evalUnsizeStruct_sound
    {sem : SemCtx T GF pc}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) {extHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)) (Ω' : SymState) (env_out : SymExecEnv sc.ctx)
    {pty : PolyTyId} {fromUserMeta : Bool} {pt : PtrType}
    {left right : PolyValueExpr} {mmRval : ValueExpr}
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.BinOp (.ConstructWidePointer pty fromUserMeta) left right) mmRval)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv pty = .ok (.Ptr pt))
    (hmk : pt.metaKind = .ElementCount)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω' env_out extHook -∗
      (∀ mLeft mRight,
        ⌜ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv left mLeft ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv right mRight⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mLeft (fun lv _ =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              ⊤ ci.entryMask ci.entryMask th mRight (fun rv _ =>
                iprop(∃ thin_ptr count D,
                  ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
                    (D ⊢ WPi (embedLangStep ci.tid
                        (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt).run) @>
                      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
                  ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt ∗ D ∗
                  (CharonSimInv sc ci TermPost extPin fr Ω' env_out extHook -∗
                    val_valid T pc.env (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr pt) -∗
                    D -∗ Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr pt)))))) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  iintro Hsim Hstep
  irevert Hsim Hstep
  refine ers_ref_pack2 (lval_valueInst_binOp_constructWidePointer_slice ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th hvi hres hmk Φ _ ?_)
  · intro mLeft mRight hvL hvR; iintro ⟨Hsim', Hst⟩
    ihave Hwp := Hst $$ %mLeft %mRight []
    · ipureintro; exact ⟨hvL, hvR⟩
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hsim'] Hwp
    iintro %lv %_lty Hr
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hsim'] Hr
    iintro %rv %_rty ⟨%thin_ptr, %count, %D, %hp, #Hpv, HD, HΦ⟩
    iexists thin_ptr, count, D
    isplitr
    · ipureintro; exact hp
    isplitr
    · iexact Hpv
    isplitl [HD]
    · iexact HD
    iintro ⟨#Hpv', HD'⟩
    iapply HΦ $$ Hsim' [] HD'
    unfold val_valid; iexact Hpv'

/-- Soundness for vtable (`&T` / `Box<T>` / `*const T` → `dyn Trait`) wide-pointer unsizing. -/
theorem evalUnsizeDynTrait_sound
    {sem : SemCtx T GF pc}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) {extHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)) (Ω' : SymState) (env_out : SymExecEnv sc.ctx)
    {pty : PolyTyId} {fromUserMeta : Bool} {pt : PtrType} {traitName : TraitName}
    {left right : PolyValueExpr} {mmRval : ValueExpr}
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.BinOp (.ConstructWidePointer pty fromUserMeta) left right) mmRval)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv pty = .ok (.Ptr pt))
    (hmk : pt.metaKind = .VTablePointer traitName)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω' env_out extHook -∗
      (∀ mLeft mRight,
        ⌜ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv left mLeft ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv right mRight⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mLeft (fun lv _ =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              ⊤ ci.entryMask ci.entryMask th mRight (fun rv rty =>
                iprop(∃ thin_ptr vtPtr D,
                  ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
                    rv = .Ptr (ThinPointer.widen vtPtr none) ∧
                    (fromUserMeta = true →
                      rty = .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull ∧
                      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                      ∃ vt, (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧ vt.trait_name = traitName) ∧
                    (D ⊢ WPi (embedLangStep ci.tid
                        (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt).run) @>
                      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
                  ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt ∗ D ∗
                  (CharonSimInv sc ci TermPost extPin fr Ω' env_out extHook -∗
                    val_valid T pc.env (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr pt) -∗
                    D -∗ Φ (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr pt)))))) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  iintro Hsim Hstep
  irevert Hsim Hstep
  refine ers_ref_pack2 (lval_valueInst_binOp_constructWidePointer_vtable ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th hvi hres hmk Φ _ ?_)
  · intro mLeft mRight hvL hvR; iintro ⟨Hsim', Hst⟩
    ihave Hwp := Hst $$ %mLeft %mRight []
    · ipureintro; exact ⟨hvL, hvR⟩
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hsim'] Hwp
    iintro %lv %_lty Hr
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hsim'] Hr
    iintro %rv %_rty ⟨%thin_ptr, %vtPtr, %D, %hp, #Hpv, HD, HΦ⟩
    iexists thin_ptr, vtPtr, D
    isplitr
    · ipureintro; exact hp
    isplitr
    · iexact Hpv
    isplitl [HD]
    · iexact HD
    iintro ⟨#Hpv', HD'⟩
    iapply HΦ $$ Hsim' [] HD'
    unfold val_valid; iexact Hpv'

/-- Direct soundness for `&raw const pl` / `&raw mut pl` (`Rvalue.RawPtr pl rk`) via `M57`'s
    `evalPlace_sound`. -/
theorem evalRawPtr_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {rk : RefKind} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.RawPtr pl rk).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ (env₁ : SymExecEnv sc.ctx) (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty),
        ⌜SymEnvValsAgreeOn Ω₁ env_exec env₁⌝ -∗
        Ψ env₁ -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
        ∀ mk : PointerMetaKind,
          ⌜SpecInt.inBounds p_mr.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match mk, p_mr.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False)⌝ ∗
          (val_valid T pc.env (.Ptr p_mr.ptr) (.Ptr (.Raw mk)) -∗
            Φ (.Ptr p_mr.ptr) (.Ptr (.Raw mk)))) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, RvalueLowers, checkRvalueLowers] at hrv
  cases mRval with | AddrOf mTarget ptrTy => ?_ | _ => simp at hrv
  simp only [Bool.and_eq_true] at hrv; obtain ⟨hpl_l, hptr_ty⟩ := hrv
  cases hb_pt : pc.bundle.polyTypes[ptrTy]? with
  | none => rw [hb_pt] at hptr_ty; simp at hptr_ty
  | some pt_poly =>
    cases pt_poly with
    | RawPtr _ _ =>
      rw [hb_pt] at hptr_ty; simp at hptr_ty
      iintro Hsim Hwp Hk
      irevert Hsim Hwp Hk
      refine ers_ref_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid th hvi Φ _ ?_)
      · intro mmTarget pt_mr hpi hres; iintro ⟨Hsim', Hwp', Hk'⟩
        obtain ⟨mk, rfl⟩ := ers_resolvePolyTy_rawPtr_mk hb_pt hres
        irevert Hsim' Hwp' Hk'
        refine ers_ref_pack3 (lval_addrOf_raw ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
          _root_.MiniRust.Iris.NoErrPost ci.tid th mmTarget mk Φ _ ?_)
        iintro ⟨Hsim'', Hwp'', Hk''⟩
        iapply (evalPlace_sound hwf hstab fr th hth env_exec true hexpr hbnd hpl_ast hpl_l hpi _ Ψ) $$ Hsim'' Hwp''
        iintro %env₁ %p_mr %ty_mr %hagr Hψ Hsim₁
        ihave Hfin := Hk'' $$ %env₁ %p_mr %ty_mr [] Hψ Hsim₁
        · ipureintro; exact hagr
        have hne_stk : th.stack ≠ [] := by rw [hth]; simp
        icases Hfin $$ %mk with ⟨%hbounds_meta, HΦ⟩
        isplitr
        · ipureintro; exact ⟨hne_stk, hbounds_meta.1, hbounds_meta.2⟩
        iapply HΦ; unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
        isplitr
        · ipureintro; exact hbounds_meta.1
        isplitr
        · ipureintro; exact hbounds_meta.2
        itrivial
    | _ => rw [hb_pt] at hptr_ty; simp at hptr_ty

end RefUnsizeAndRawPtrSound

end Aeneas.IrisWP
