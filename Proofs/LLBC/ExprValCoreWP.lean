/-
  LLBC Expression & Statement Core Value-Level Weakest Preconditions (`LLBC/ExprValCoreWP.lean`).

  Wave 3B Part 1 (Core): LLBC-level symbolic execution over `locOwn` / `ownValPlace` /
  `shrPlace` / `loanShrAppTok` / `LLBCVal`:
  - Section 2: `Move`, `Copy`, & non-destructive `&mut T`/`Box<T>` pointer-peek `Load` rules
    (`lval_move_*`, `lval_copy_*`, `lval_load_borrowMut_*`, `lval_load_box_*`, primitive corollaries).
  - Section 3: Fresh-place borrowing & reversible `ptr_inbounds_alive` accessors
    (`ownPlace_ptr_inbounds_alive_acc`, `shrPlace_ptr_inbounds_alive_acc`,
    `lval_addrOf_shr_fresh*`, `lval_addrOf_reserved_fresh*`, `lval_addrOf_mut_fresh*`,
    `lval_addrOf_twoPhase_reserved_fresh*`).
  - Section 4: `Assign`, `Deinit`, & `GetDiscriminant` over `locOwn` and shared places
    (`lstmt_assign_loc_*`, `lstmt_deinit_loc_*`, `lval_getDiscriminant_loc*`,
    `lval_getDiscriminant_shr*`, `lval_getDiscriminant_loanShr*`).
-/
import Proofs.LLBC.ValCopy
import Proofs.LLBC.Reorg
import Proofs.LLBC.StmtWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 2: LLBC-Level `Move`, `Copy`, & Pointer-Peek `Load` Rules -/

section MoveAndCopy

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem except_bind_ok_val {α β : Type _} {ε : Type _}
    {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem resolve?_poly_parts
    (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty) :
    ∃ rTys rTrs,
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs := by
  have h := hres
  unfold TyApp.resolve? at h
  obtain ⟨rTys, hrl, h1⟩ := except_bind_ok_val h
  obtain ⟨rTrs, htrs, _⟩ := except_bind_ok_val h1
  exact ⟨rTys, rTrs, hrl, htrs⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `concretizesApp` for `&mut T` at `.borrowMut ℓ v_sub` from `(ℓ ↦addr p_sub)` and
    `val_valid`. -/
theorem concretizesApp_borrowMut (κ : InstCtx T GF pc sem)
    {refId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {rtyRef : ResolvedTy} {ℓ : Loan} {v_sub : LLBCVal} {p_sub : MrPlace}
    (hgp : getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner))
    (hres : TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef) :
    (ℓ ↦addr p_sub) -∗
    val_valid T pc.env (.Ptr p_sub.ptr) rtyRef.ty -∗
    concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowMut ℓ v_sub) (.Ptr p_sub.ptr) 64 := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  iintro #Haddr #Hval
  iexists p_sub
  isplitr; · ipureintro; rfl
  iframe Haddr Hval

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `ownNoAddr` for `&mut T` at `.borrowMut ℓ v_sub` from `(ℓ ↦addr p_sub)` and
    `loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_sub`. -/
theorem ownNoAddr_borrowMut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {refId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {rtyRef : ResolvedTy} (ℓ : Loan) (p_sub : MrPlace) (v_sub : LLBCVal)
    (hgp : getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner))
    (hres : TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef) :
    (ℓ ↦addr p_sub) -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_sub -∗
    (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowMut ℓ v_sub) := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  iintro #Haddr Htok
  icases loanMutAppTok_at_place κ γt $$ Haddr Htok with Hown
  iexists p_sub
  iframe Haddr
  rw [← evalTyAppPreds_ownPlace]
  iexact Hown

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `concretizesApp` for `Box<T>` at `.box p_box inner_v` from `val_valid`. -/
theorem concretizesApp_box (κ : InstCtx T GF pc sem)
    {boxId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {alloc? : Option PolyTyId} {rtyBox : ResolvedTy}
    {p_box : MrPlace} {inner_v : LLBCVal}
    (hgp : getPolyTy? pc.bundle boxId = .ok (.Box inner alloc?))
    (hres : TyApp.resolve? T pc κ (.poly boxId tyApps cArgs trArgs) false 64 = .ok rtyBox) :
    val_valid T pc.env (.Ptr p_box.ptr) rtyBox.ty -∗
    concretizesApp κ (.poly boxId tyApps cArgs trArgs) (.box p_box inner_v) (.Ptr p_box.ptr) 64 := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  iintro #Hval
  iexists p_box, inner_v
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexact Hval

/-- Generic core helper for `LValWP ... (.Load source)` focused on a hole inside a stack
    location `locOwn γf (.alloc id) pty v`, allowing a post-load transition to any hole value `u`
    (`v' := setHole v hole u`). Threads `(evalTyAppPreds κ t').ownNoAddr γt v_sub` and
    `NaPool γt F₂` through `checkValueDerefLang` so moves/copies of non-ZST `Box<T>` or `&mut T`
    can access heap/borrowed resources during deref validation. -/
private theorem lval_load_loc_hole_core
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            rty'.pointee.layout.isSized = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          D ∗
          (∀ (mv : MrValue),
            (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
            live_place_pts T pc.env p' (.own 1) mv rty'.ty -∗
            concretizesApp κ t' v_sub mv 64 -∗
            D -∗
              ∃ (u v' : LLBCVal),
                ⌜setHole v hole u = some v'⌝ ∗
                (evalTyAppPreds κ t').ownPlace γt p' u ∗
                (locOwn (GF := GF) γf (.alloc id) pty v' -∗ Φ mv rty'.ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env source).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(∃ dq mv D',
          ⌜ty'.Wf T pc.env.prog ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
          live_place_pts T pc.env p' dq mv ty' ∗ D' ∗
          (live_place_pts T pc.env p' dq mv ty' ∗ D' -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv ty'))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v, %ba, %sz₀, %al₀, %hole, %t', %rty', %v_sub, %D,
      ⟨%hty, %htr, %hres, %hwf, %hno, %hbot, %huc, %hsized, %hadt_v, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hstep⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    icases HasHolePlace_noCycleStubs κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub
      (tyAppNoCycleStubs_ofPoly κ pty) $$ Hhole with %hnc
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p' v_sub hno hbot huc hadt_v).mp $$ Hsub with
      ⟨%mv, Hpts, #Hc, Hna⟩
    imodintro
    let D' : IProp GF := iprop(
      (concretizesApp κ t' v_sub mv 64 ∗
        (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) ∗
      (∀ v', locCells κ γt (.alloc id) ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') ∗
      (∀ (mv : MrValue),
        (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
        live_place_pts T pc.env p' (.own 1) mv rty'.ty -∗
        concretizesApp κ t' v_sub mv 64 -∗
        D -∗
          ∃ (u v' : LLBCVal),
            ⌜setHole v hole u = some v'⌝ ∗
            (evalTyAppPreds κ t').ownPlace γt p' u ∗
            (locOwn (GF := GF) γf (.alloc id) pty v' -∗ Φ mv rty'.ty)))
    iexists (.own 1), mv, D'
    isplitr
    · ipureintro; refine ⟨hwf, ?_⟩
      iintro ⟨Hcd, Hrest⟩
      ihave Hw := hDeref mv $$ Hcd
      iapply wpi_wand $$ Hw
      iintro %u Hcd'; cases u; dsimp only [D']
      isplitl [Hcd']
      · iexact Hcd'
      · iexact Hrest
    isplitl [Hpts]; · iexact Hpts
    isplitl [HD Hna HcloseCell Hreframe Hp' Hstep]
    · dsimp only [D']
      isplitl [HD Hna Hp']
      · isplitr; · iexact Hc
        iframe Hna Hp' HD
      · iframe HcloseCell Hreframe Hstep
    iintro ⟨Hpts', ⟨⟨#Hc', Hna', Hp'', HD'⟩, HcloseCell', Hreframe', Hstep'⟩⟩
    isplitr; · ipureintro; rfl
    icases Hstep' $$ %mv Hna' Hpts' Hc' HD' with ⟨%u, %v', %hset, Hu, HΦ⟩
    ihave Hcell' := HcloseCell' $$ %u %v' %hset Hu
    imod Hreframe' $$ %v' Hcell' with ⟨Hf'', Hown'⟩
    imodintro
    iframe Hf'' Hp''
    iapply HΦ $$ Hown'
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source
    (fun (res : (MrValue × Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp)
  iframe HP Hframe Hpool

/-- LLBC-level **move** rule (`EvalValue .Load`) from a hole `hole` in stack slot
    `locOwn γf (.alloc id) pty v`, replacing `v_sub` at `hole` with `.bot`
    (`setHole v hole .bot = some v'`). -/
theorem lval_move_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            rty'.pointee.layout.isSized = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          D ∗
          (∀ (mv : MrValue) (v' : LLBCVal),
            ⌜setHole v hole .bot = some v'⌝ -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            concretizesApp κ t' v_sub mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
            D -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_load_loc_hole_core hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %hole, %t', %rty', %v_sub, %D,
    ⟨%hty, %htr, %hres, %hwf, %hno, %hbot, %huc, %hsized, %hadt_v, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hwand⟩
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub $$ Hhole with %hnd
  obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget .bot
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, D
  isplitr; · ipureintro; exact ⟨hty, htr, hres, hwf, hno, hbot, huc, hsized, hadt_v, hDeref⟩
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown HD
  iintro %mv Hna Hpts #Hc HD'
  iexists .bot, v'
  isplitr; · ipureintro; exact hset
  isplitl [Hpts]
  · iapply (evalTyAppPreds_ownPlace_bot κ hres γt p' hsized).mpr
    iapply live_place_pts_to_uninit
    iexact Hpts
  · iintro Hown'
    iapply Hwand $$ %mv %v' %hset Hown' Hc Hna HD'

/-- Root-place (`hole = []`) specialization of `lval_move_hole` requiring no `HasHolePlace`
    or `setHole` from the caller; transitions `locOwn γf (.alloc id) pty v` to
    `locOwn γf (.alloc id) pty .bot`. -/
theorem lval_move_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ rty D,
          ⌜p' = stackPlace id ba ∧
            ty' = rty.ty ∧
            κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.Wf T pc.env.prog ∧
            v.hasOuterLoan = false ∧
            v.hasNoBot = true ∧
            v.hasNoOuterUnsafeCell = true ∧
            rty.pointee.layout.isSized = true ∧
            (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) ∧
            (∀ mv, iprop(concretizesPoly κ pty v mv ∗
                ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesPoly κ pty v mv ∗
                  ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          D ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty .bot -∗
            concretizesPoly κ pty v mv -∗
            ownValNoAddr κ γt pty v -∗
            D -∗
            Φ mv rty.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_move_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %rty, %D,
    ⟨%hp, %hty, %hres, %hwf, %hno, %hbot, %huc, %hsized, %hadt_v, %hDeref⟩, #Hinfo, Hown, HD, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty, v, D
  isplitr
  · ipureintro
    refine ⟨hty, htr, hresApp, hwf, hno, hbot, huc, hsized, hadt_v, ?_⟩
    intro mv; simpa only [concretizesPoly, ownValNoAddr] using hDeref mv
  isplitr; · iexact Hinfo
  isplitr; · iapply HasHolePlace_nil
  iframe Hown HD
  iintro %mv %v' %hset Hown' #Hc Hna HD'
  simp only [setHole_nil, Option.some.injEq] at hset; subst hset
  iapply Hwand $$ Hown' [Hc] [Hna] HD'
  · unfold concretizesPoly; iexact Hc
  · unfold ownValNoAddr; iexact Hna

/-- `noSafePtrs` specialization of `lval_move_hole`: when `rty'.ty.hasNoSafePtrs = true`,
    no `D` or `checkValueDerefLang` side-condition is required. -/
theorem lval_move_noSafePtrs_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            rty'.ty.hasNoSafePtrs = true ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            rty'.pointee.layout.isSized = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (mv : MrValue) (v' : LLBCVal),
            ⌜setHole v hole .bot = some v'⌝ -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            concretizesApp κ t' v_sub mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_move_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %hole, %t', %rty', %v_sub,
    ⟨%hty, %htr, %hres, %hwf, %hnsp, %hno, %hbot, %huc, %hsized, %hadt_v⟩, #Hinfo, #Hhole, Hown, Hwand⟩
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hty, htr, hres, hwf, hno, hbot, huc, hsized, hadt_v, ?_⟩
    intro mv
    iintro ⟨#Hc, Hna, Hp2, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ t' hres $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty'.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1
    isplitr; · iexact Hc
    iframe Hna Hp2 H2
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown
  isplitr; · itrivial
  iintro %mv %v' %hset Hown' #Hc Hna _
  iapply Hwand $$ %mv %v' %hset Hown' Hc Hna

/-- Root-place (`hole = []`) `noSafePtrs` specialization of `lval_move_hole`. -/
theorem lval_move_noSafePtrs_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ rty,
          ⌜p' = stackPlace id ba ∧
            ty' = rty.ty ∧
            κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.Wf T pc.env.prog ∧
            rty.ty.hasNoSafePtrs = true ∧
            v.hasOuterLoan = false ∧
            v.hasNoBot = true ∧
            v.hasNoOuterUnsafeCell = true ∧
            rty.pointee.layout.isSized = true ∧
            (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty .bot -∗
            concretizesPoly κ pty v mv -∗
            ownValNoAddr κ γt pty v -∗
            Φ mv rty.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_move_root hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %rty,
    ⟨%hp, %hty, %hres, %hwf, %hnsp, %hno, %hbot, %huc, %hsized, %hadt_v⟩, #Hinfo, Hown, Hwand⟩
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, rty, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hp, hty, hres, hwf, hno, hbot, huc, hsized, hadt_v, ?_⟩
    intro mv
    unfold concretizesPoly ownValNoAddr
    iintro ⟨#Hc, Hna, Hp2, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ (TyApp.ofPoly κ pty) hresApp $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1
    isplitr; · iexact Hc
    iframe Hna Hp2 H2
  isplitr; · iexact Hinfo
  iframe Hown
  isplitr; · itrivial
  iintro %mv Hown' #Hc Hna _
  iapply Hwand $$ Hown' Hc Hna

/-- LLBC-level **copy** rule (`EvalValue .Load`) from an owned hole `hole` in stack slot
    `locOwn γf (.alloc id) pty v` given `IsCopyApp κ t'`, leaving `locOwn γf (.alloc id) pty v`
    completely unchanged. -/
theorem lval_copy_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            IsCopyApp κ t' ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            rty'.pointee.layout.isSized = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          D ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesApp κ t' v_sub mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
            D -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_load_loc_hole_core hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %hole, %t', %rty', %v_sub, %D,
    ⟨%hty, %htr, %hres, %hwf, %hCopy, %hno, %hbot, %huc, %hsized, %hadt_v, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hwand⟩
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub $$ Hhole with %hget
  icases HasHolePlace_noCycleStubs κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub
    (tyAppNoCycleStubs_ofPoly κ pty) $$ Hhole with %hnc
  have hset_id : setHole v hole v_sub = some v := setHole_getHole_id hget
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, D
  isplitr; · ipureintro; exact ⟨hty, htr, hres, hwf, hno, hbot, huc, hsized, hadt_v, hDeref⟩
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown HD
  iintro %mv Hna Hpts #Hc HD'
  icases hCopy γt v_sub $$ Hna with ⟨Hna1, Hna2⟩
  ihave HownSub := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p' v_sub hno hbot huc hadt_v).mpr $$
    [Hpts Hna1]
  · iexists mv; iframe Hpts Hc Hna1
  iexists v_sub, v
  isplitr; · ipureintro; exact hset_id
  isplitl [HownSub]; · iexact HownSub
  iintro Hown'
  iapply Hwand $$ Hown' Hc Hna2 HD'

/-- Root-place (`hole = []`) specialization of `lval_copy_hole`. -/
theorem lval_copy_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ rty D,
          ⌜p' = stackPlace id ba ∧
            ty' = rty.ty ∧
            κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.Wf T pc.env.prog ∧
            IsCopyPoly κ pty ∧
            v.hasOuterLoan = false ∧
            v.hasNoBot = true ∧
            v.hasNoOuterUnsafeCell = true ∧
            rty.pointee.layout.isSized = true ∧
            (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) ∧
            (∀ mv, iprop(concretizesPoly κ pty v mv ∗
                ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesPoly κ pty v mv ∗
                  ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          D ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesPoly κ pty v mv -∗
            ownValNoAddr κ γt pty v -∗
            D -∗
            Φ mv rty.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %rty, %D,
    ⟨%hp, %hty, %hres, %hwf, %hCopy, %hno, %hbot, %huc, %hsized, %hadt_v, %hDeref⟩, #Hinfo, Hown, HD, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty, v, D
  isplitr
  · ipureintro
    refine ⟨hty, htr, hresApp, hwf, hCopy, hno, hbot, huc, hsized, hadt_v, ?_⟩
    intro mv; simpa only [concretizesPoly, ownValNoAddr] using hDeref mv
  isplitr; · iexact Hinfo
  isplitr; · iapply HasHolePlace_nil
  iframe Hown HD
  iintro %mv Hown' #Hc Hna HD'
  iapply Hwand $$ Hown' [Hc] [Hna] HD'
  · unfold concretizesPoly; iexact Hc
  · unfold ownValNoAddr; iexact Hna

/-- `noSafePtrs` specialization of `lval_copy_hole`. -/
theorem lval_copy_noSafePtrs_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            rty'.ty.hasNoSafePtrs = true ∧
            IsCopyApp κ t' ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            rty'.pointee.layout.isSized = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesApp κ t' v_sub mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %hole, %t', %rty', %v_sub,
    ⟨%hty, %htr, %hres, %hwf, %hnsp, %hCopy, %hno, %hbot, %huc, %hsized, %hadt_v⟩, #Hinfo, #Hhole, Hown, Hwand⟩
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hty, htr, hres, hwf, hCopy, hno, hbot, huc, hsized, hadt_v, ?_⟩
    intro mv
    iintro ⟨#Hc, Hna, Hp2, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ t' hres $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty'.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1
    isplitr; · iexact Hc
    iframe Hna Hp2 H2
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown
  isplitr; · itrivial
  iintro %mv Hown' #Hc Hna _
  iapply Hwand $$ Hown' Hc Hna

/-- Root-place (`hole = []`) `noSafePtrs` specialization of `lval_copy_hole`. -/
theorem lval_copy_noSafePtrs_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ rty,
          ⌜p' = stackPlace id ba ∧
            ty' = rty.ty ∧
            κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.Wf T pc.env.prog ∧
            rty.ty.hasNoSafePtrs = true ∧
            IsCopyPoly κ pty ∧
            v.hasOuterLoan = false ∧
            v.hasNoBot = true ∧
            v.hasNoOuterUnsafeCell = true ∧
            rty.pointee.layout.isSized = true ∧
            (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesPoly κ pty v mv -∗
            ownValNoAddr κ γt pty v -∗
            Φ mv rty.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_root hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %rty,
    ⟨%hp, %hty, %hres, %hwf, %hnsp, %hCopy, %hno, %hbot, %huc, %hsized, %hadt_v⟩, #Hinfo, Hown, Hwand⟩
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, rty, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hp, hty, hres, hwf, hCopy, hno, hbot, huc, hsized, hadt_v, ?_⟩
    intro mv
    unfold concretizesPoly ownValNoAddr
    iintro ⟨#Hc, Hna, Hp2, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ (TyApp.ofPoly κ pty) hresApp $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1
    isplitr; · iexact Hc
    iframe Hna Hp2 H2
  isplitr; · iexact Hinfo
  iframe Hown
  isplitr; · itrivial
  iintro %mv Hown' #Hc Hna _
  iapply Hwand $$ Hown' Hc Hna

/-- LLBC-level **copy through a shared place** (`(evalTyAppPreds κ t').shrPlace γt q p' v_sh`),
    leaving `shrPlace` intact and yielding `concretizesApp ∗ ownNoAddr`. Threads
    `(evalTyAppPreds κ t').ownNoAddr γt v_sh` and `NaPool γt F₂` through `checkValueDerefLang`. -/
theorem lval_copy_shr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (q : Qp) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal) (D : IProp GF),
          ⌜ty' = rty'.ty ∧
            rty'.ty.Wf T pc.env.prog ∧
            IsShrCopyApp κ t' rty' ∧
            (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          (evalTyAppPreds κ t').shrPlace γt q p' v_sh ∗
          D ∗
          (∀ mv,
            (evalTyAppPreds κ t').shrPlace γt q p' v_sh -∗
            concretizesApp κ t' v_sh mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
            D -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env source).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(∃ dq mv D',
          ⌜ty'.Wf T pc.env.prog ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
          live_place_pts T pc.env p' dq mv ty' ∗ D' ∗
          (live_place_pts T pc.env p' dq mv ty' ∗ D' -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv ty'))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %q, %t', %rty', %v_sh, %D, ⟨%hty, %hwf, %hShr, %hDeref⟩, Hshr, HD, Hwand⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    icases hShr γt q p' v_sh $$ Hshr with ⟨%mv, Hpts, Hclose, #Hc, Hna⟩
    let D' : IProp GF := iprop(
      (concretizesApp κ t' v_sh mv 64 ∗
        (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) ∗
      (live_place_pts T pc.env p' (.own q) mv rty'.ty -∗ (evalTyAppPreds κ t').shrPlace γt q p' v_sh) ∗
      LLBCFrame κ γt γf ∗
      (∀ mv,
        (evalTyAppPreds κ t').shrPlace γt q p' v_sh -∗
        concretizesApp κ t' v_sh mv 64 -∗
        (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
        D -∗
        Φ mv rty'.ty))
    iexists (.own q), mv, D'
    isplitr
    · ipureintro; refine ⟨hwf, ?_⟩
      iintro ⟨Hcd, Hrest⟩
      ihave Hw := hDeref mv $$ Hcd
      iapply wpi_wand $$ Hw
      iintro %u Hcd'; cases u; dsimp only [D']
      isplitl [Hcd']
      · iexact Hcd'
      · iexact Hrest
    isplitl [Hpts]; · iexact Hpts
    isplitl [HD Hna Hp' Hclose Hf' Hwand]
    · dsimp only [D']
      isplitl [HD Hna Hp']
      · isplitr; · iexact Hc
        iframe Hna Hp' HD
      · iframe Hclose Hf' Hwand
    iintro ⟨Hpts', ⟨⟨#Hc', Hna', Hp'', HD'⟩, Hclose', Hf'', Hwand'⟩⟩
    imodintro
    isplitr; · ipureintro; rfl
    iframe Hf'' Hp''
    ihave Hshr' := Hclose' $$ Hpts'
    iapply Hwand' $$ Hshr' Hc' Hna' HD'
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source
    (fun (res : (MrValue × Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp)
  iframe HP Hframe Hpool

/-- `noSafePtrs` specialization of `lval_copy_shr` requiring no `D` or
    `checkValueDerefLang` side-condition. -/
theorem lval_copy_noSafePtrs_shr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (q : Qp) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal),
          ⌜ty' = rty'.ty ∧
            rty'.ty.Wf T pc.env.prog ∧
            rty'.ty.hasNoSafePtrs = true ∧
            IsShrCopyApp κ t' rty'⌝ ∗
          (evalTyAppPreds κ t').shrPlace γt q p' v_sh ∗
          (∀ mv,
            (evalTyAppPreds κ t').shrPlace γt q p' v_sh -∗
            concretizesApp κ t' v_sh mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_load_noSafePtrs_live κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%q, %t', %rty', %v_sh, ⟨%hty, %hwf, %hnsp, %hShr⟩, Hshr, Hwand⟩
  subst hty
  icases hShr γt q p' v_sh $$ Hshr with ⟨%mv, Hpts, Hclose, #Hc, Hna⟩
  iexists (.own q), mv
  isplitr; · ipureintro; exact ⟨hwf, hnsp⟩
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  ihave Hshr' := Hclose $$ Hpts'
  iapply Hwand $$ Hshr' Hc Hna

/-- LLBC-level **copy through `loanShrAppTok`** (`loanShrAppTok κ γt q ℓ t' v_sh` + `ℓ ↦addr p'`),
    leaving `loanShrAppTok` intact and yielding `concretizesApp ∗ ownNoAddr`. -/
theorem lval_copy_loanShr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (q : Qp) (ℓ : Loan) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal) (D : IProp GF),
          ⌜ty' = rty'.ty ∧
            rty'.ty.Wf T pc.env.prog ∧
            IsShrCopyApp κ t' rty' ∧
            (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
          (ℓ ↦addr p') ∗
          loanShrAppTok κ γt q ℓ t' v_sh ∗
          D ∗
          (∀ mv,
            loanShrAppTok κ γt q ℓ t' v_sh -∗
            concretizesApp κ t' v_sh mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
            D -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_shr κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%q, %ℓ, %t', %rty', %v_sh, %D, ⟨%hty, %hwf, %hShr, %hDeref⟩, #Haddr, Htok, HD, Hwand⟩
  unfold loanShrAppTok
  icases Htok with ⟨%p'', #Haddr'', Hshr⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr'' with %hp_eq
  subst hp_eq
  iexists q, t', rty', v_sh, D
  isplitr; · ipureintro; exact ⟨hty, hwf, hShr, hDeref⟩
  iframe Hshr HD
  iintro %mv Hshr' #Hc Hna HD'
  iapply Hwand $$ [Hshr'] Hc Hna HD'
  iexists p'; iframe Haddr Hshr'

/-- `noSafePtrs` specialization of `lval_copy_loanShr`. -/
theorem lval_copy_noSafePtrs_loanShr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (q : Qp) (ℓ : Loan) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal),
          ⌜ty' = rty'.ty ∧
            rty'.ty.Wf T pc.env.prog ∧
            rty'.ty.hasNoSafePtrs = true ∧
            IsShrCopyApp κ t' rty'⌝ ∗
          (ℓ ↦addr p') ∗
          loanShrAppTok κ γt q ℓ t' v_sh ∗
          (∀ mv,
            loanShrAppTok κ γt q ℓ t' v_sh -∗
            concretizesApp κ t' v_sh mv 64 -∗
            (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_noSafePtrs_shr κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%q, %ℓ, %t', %rty', %v_sh, ⟨%hty, %hwf, %hnsp, %hShr⟩, #Haddr, Htok, Hwand⟩
  unfold loanShrAppTok
  icases Htok with ⟨%p'', #Haddr'', Hshr⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr'' with %hp_eq
  subst hp_eq
  iexists q, t', rty', v_sh
  isplitr; · ipureintro; exact ⟨hty, hwf, hnsp, hShr⟩
  iframe Hshr
  iintro %mv Hshr' #Hc Hna
  iapply Hwand $$ [Hshr'] Hc Hna
  iexists p'; iframe Haddr Hshr'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem scalarResolved_sized_freeze (T : Type) [Target T] (ty : Ty) (inh : Bool)
    {r : ResolvedTy}
    (hsized_ty : ∀ lay, ty.layout? T = some lay → lay.isSized = true)
    (hr : (do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    r.pointee.layout.isSized = true ∧ r.pointee.freeze = true := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    exact ⟨hsized_ty lay hlay, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem isCopyPrimDef_sized_freeze (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {pty : PolyTyDef} {rty : ResolvedTy}
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hprim : isCopyPrimDef pty)
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty) :
    rty.pointee.layout.isSized = true ∧ rty.pointee.freeze = true := by
  unfold TyApp.resolve? at hres
  obtain ⟨rTys, _, h1⟩ := except_bind_ok_val hres
  obtain ⟨rTrs, _, h2⟩ := except_bind_ok_val h1
  unfold MiniRust.Poly.resolvePoly? at h2
  obtain ⟨pty', hgp', h3⟩ := except_bind_ok_val h2
  rw [hgp] at hgp'; cases hgp'
  have hint_sized : ∀ it lay, Ty.layout? T (.Int it) = some lay → lay.isSized = true := by
    intro it lay hlay
    unfold Ty.layout? at hlay
    cases hal : it.align? T with
    | none => simp [hal] at hlay
    | some al => simp [hal] at hlay; subst hlay; rfl
  have hptr_sized : ∀ pt lay, Ty.layout? T (.Ptr pt) = some lay → lay.isSized = true := by
    intro pt lay hlay
    unfold Ty.layout? at hlay
    split at hlay <;> simp only [Option.some.injEq] at hlay <;> subst hlay <;> rfl
  have hpat_ptr_sized : ∀ lay,
      Ty.layout? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) = some lay →
        lay.isSized = true := by
    intro lay hlay; exact hptr_sized _ lay hlay
  cases pty with
  | Int it _ =>
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T (.Int it) true (hint_sized it) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
  | Bool =>
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T .Bool true (fun lay hlay => by
      unfold Ty.layout? at hlay; simp at hlay; subst hlay; rfl) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
  | Char =>
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T IntType.charType true (fun lay hlay => by
      unfold IntType.charType Ty.layout? at hlay; exact hint_sized _ lay hlay) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
  | RawByte =>
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T rawByteTy true (fun lay hlay => by
      unfold rawByteTy Ty.layout? at hlay; simp at hlay; subst hlay; rfl) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
  | FnDef callee? =>
    dsimp only at h3
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T MiniRust.Poly.unitTy true (fun lay hlay => by
      unfold MiniRust.Poly.unitTy Ty.layout? at hlay; simp at hlay; subst hlay; rfl) hsr
    cases callee? <;> (
      obtain ⟨_, _, hret⟩ := except_bind_ok_val hrest
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0)
  | FnPtr _ _ output? _ =>
    dsimp only at h3
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    obtain ⟨_, _, hrest2⟩ := except_bind_ok_val hrest
    have h0 := scalarResolved_sized_freeze T (.Ptr .FnPtr) true (hptr_sized _) hsr
    cases output? <;> (
      obtain ⟨_, _, hret⟩ := except_bind_ok_val hrest2
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0)
  | RawPtr _ pointee =>
    dsimp only at h3
    obtain ⟨mk, _, h4⟩ := except_bind_ok_val h3
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h4
    obtain ⟨_, _, hret⟩ := except_bind_ok_val hrest
    have h0 := scalarResolved_sized_freeze T (.Ptr (.Raw mk)) true (hptr_sized _) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0
  | DynMetadata _ =>
    dsimp only at h3
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    obtain ⟨_, _, hret⟩ := except_bind_ok_val hrest
    have h0 := scalarResolved_sized_freeze T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true
      hpat_ptr_sized hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0
  | VTablePtr tid =>
    dsimp only at h3
    obtain ⟨r0, hsr, hret⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T (.Ptr (.VTablePtr ⟨mkName tid⟩)) true (hptr_sized _) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0
  | Never =>
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h3
    have h0 := scalarResolved_sized_freeze T neverTy false (fun lay hlay => by
      unfold neverTy Ty.layout? at hlay; simp at hlay; subst hlay; rfl) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
  | PtrMetadata pointee =>
    dsimp only at h3
    obtain ⟨mk, _, h4⟩ := except_bind_ok_val h3
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h4
    obtain ⟨_, _, hret⟩ := except_bind_ok_val hrest
    cases mk with
    | None =>
      have h0 := scalarResolved_sized_freeze T MiniRust.Poly.unitTy true (fun lay hlay => by
        unfold MiniRust.Poly.unitTy Ty.layout? at hlay; simp at hlay; subst hlay; rfl) hsr
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0
    | ElementCount =>
      have h0 := scalarResolved_sized_freeze T (.Int (IntType.usizeTy T)) true (hint_sized _) hsr
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0
    | VTablePointer _ =>
      have h0 := scalarResolved_sized_freeze T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true
        hpat_ptr_sized hsr
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret; subst hret; exact h0
  | Ref mutbl pointee =>
    dsimp only at h3
    obtain ⟨rPt, _, h4⟩ := except_bind_ok_val h3
    obtain ⟨r0, hsr, hrest⟩ := except_bind_ok_val h4
    have h0 := scalarResolved_sized_freeze T (.Ptr (.Ref mutbl rPt.pointee)) rPt.pointee.inhabited
      (hptr_sized _) hsr
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
  | _ => cases hprim

/-- Pure primitive & `&T` corollary of `lval_copy_hole`, discharging `IsCopyApp` and
    `isSized`/`freeze` automatically via `isCopyApp_prim` and `isCopyPrimDef_sized_freeze`
    (avoiding user-supplied `IsCopyApp` boilerplate). -/
theorem lval_copy_prim_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole tid' tyApps' cArgs' trArgs' pty' rty' v_sub D,
          ⌜ty' = rty'.ty ∧
            getPolyTy? pc.bundle tid' = .ok pty' ∧
            isCopyPrimDef pty' ∧
            TyApp.TraitRefsWf T pc.env.prog (.poly tid' tyApps' cArgs' trArgs') ∧
            TyApp.resolve? T pc κ (.poly tid' tyApps' cArgs' trArgs') false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            (∀ mv, iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sub mv 64 ∗
                (evalTyAppPreds κ (.poly tid' tyApps' cArgs' trArgs')).ownNoAddr γt v_sub ∗
                NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sub mv 64 ∗
                  (evalTyAppPreds κ (.poly tid' tyApps' cArgs' trArgs')).ownNoAddr γt v_sub ∗
                  NaPool γt F₂ ∗ D) }})⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
            (.poly tid' tyApps' cArgs' trArgs') p' v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          D ∗
          (∀ (mv : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sub mv 64 -∗
            (evalTyAppPreds κ (.poly tid' tyApps' cArgs' trArgs')).ownNoAddr γt v_sub -∗
            D -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %hole, %tid', %tyApps', %cArgs', %trArgs', %pty', %rty', %v_sub, %D,
    ⟨%hty, %hgp, %hprim, %htr, %hres, %hwf, %hno, %hbot, %huc, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hwand⟩
  obtain ⟨hsized, hfreeze⟩ := isCopyPrimDef_sized_freeze κ hgp hprim hres
  iexists id, pty, v, ba, sz₀, al₀, hole, (.poly tid' tyApps' cArgs' trArgs'), rty', v_sub, D
  isplitr; · ipureintro; exact ⟨hty, htr, hres, hwf, isCopyApp_prim κ hgp hprim, hno, hbot, huc, hsized, Or.inl hfreeze, hDeref⟩
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown HD Hwand

/-- Pure primitive & `&T` corollary of `lval_copy_loanShr` using `isShrCopyApp_prim` directly. -/
theorem lval_copy_prim_loanShr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (q : Qp) (ℓ : Loan) (tid' : PolyTyId) (tyApps' : List TyApp)
            (cArgs' : List Int) (trArgs' : List (TraitArg TyApp)) (pty' : PolyTyDef) (rty' : ResolvedTy)
            (v_sh : LLBCVal) (D : IProp GF),
          ⌜ty' = rty'.ty ∧
            getPolyTy? pc.bundle tid' = .ok pty' ∧
            isCopyPrimDef pty' ∧
            TyApp.resolve? T pc κ (.poly tid' tyApps' cArgs' trArgs') false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            (∀ mv, iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sh mv 64 ∗
                (evalTyAppPreds κ (.poly tid' tyApps' cArgs' trArgs')).ownNoAddr γt v_sh ∗
                NaPool γt F₂ ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sh mv 64 ∗
                  (evalTyAppPreds κ (.poly tid' tyApps' cArgs' trArgs')).ownNoAddr γt v_sh ∗
                  NaPool γt F₂ ∗ D) }})⌝ ∗
          (ℓ ↦addr p') ∗
          loanShrAppTok κ γt q ℓ (.poly tid' tyApps' cArgs' trArgs') v_sh ∗
          D ∗
          (∀ mv,
            loanShrAppTok κ γt q ℓ (.poly tid' tyApps' cArgs' trArgs') v_sh -∗
            concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sh mv 64 -∗
            (evalTyAppPreds κ (.poly tid' tyApps' cArgs' trArgs')).ownNoAddr γt v_sh -∗
            D -∗
            Φ mv rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_copy_loanShr κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%q, %ℓ, %tid', %tyApps', %cArgs', %trArgs', %pty', %rty', %v_sh, %D,
    ⟨%hty, %hgp, %hprim, %hres, %hwf, %hDeref⟩, #Haddr, Htok, HD, Hwand⟩
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  iexists q, ℓ, (.poly tid' tyApps' cArgs' trArgs'), rty', v_sh, D
  isplitr; · ipureintro; exact ⟨hty, hwf, isShrCopyApp_prim κ hres hrl htrs hgp hprim, hDeref⟩
  iframe Haddr Htok HD Hwand

/-- Non-destructive pointer-peek `.Load source` rule for `&mut T` (`.borrowMut ℓ v_in`) at a
    hole `hole` in `locOwn γf (.alloc id) pty v`. Opens `LLBCFrame` + `locCells_stack_hole_acc`
    and `evalTyAppPreds_poly_ownPlace_refMut`, checks out `ptr_inbounds_alive` from the inner
    `ownPlace` to discharge `checkValueDerefLang`, and restores `locOwn γf (.alloc id) pty v`
    unchanged (so `*r = *r + 1` and `swap<T>` can dereference `r` repeatedly). -/
theorem lval_load_borrowMut_hole
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole refId tyApps cArgs trArgs
            inner rty' pointee ℓ v_in,
          ⌜ty' = rty'.ty ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rty' ∧
            rty'.ty = .Ptr (.Ref .Mutable pointee) ∧
            rty'.ty.Wf T pc.env.prog⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
            (.poly refId tyApps cArgs trArgs) p' (.borrowMut ℓ v_in) ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ p_pointee : MrPlace,
            (ℓ ↦addr p_pointee) -∗
            (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_pointee v_in -∗
            ∃ pSize dq,
              ⌜pc.env.computeSize pointee.layout p_pointee.ptr.metadata = .ret pSize⌝ ∗
              ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_pointee v_in)) ∗
          (∀ p_pointee : MrPlace,
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            (ℓ ↦addr p_pointee) -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs)
              (.borrowMut ℓ v_in) (.Ptr p_pointee.ptr) 64 -∗
            Φ (.Ptr p_pointee.ptr) rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env source).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(∃ dq mv D',
          ⌜ty'.Wf T pc.env.prog ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
          live_place_pts T pc.env p' dq mv ty' ∗ D' ∗
          (live_place_pts T pc.env p' dq mv ty' ∗ D' -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv ty'))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v, %ba, %sz₀, %al₀, %hole, %refId, %tyApps, %cArgs,
      %trArgs, %inner, %rty', %pointee, %ℓ, %v_in,
      ⟨%hty, %hgp, %hres, %hrty, %hwf⟩, #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
      (.poly refId tyApps cArgs trArgs) p' (.borrowMut ℓ v_in) $$ Hhole with %hget
    have hset_id : setHole v hole (.borrowMut ℓ v_in) = some v := setHole_getHole_id hget
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p' ℓ v_in]
    icases Hsub with ⟨%p_pointee, Hpts, #Haddr, Hown_in⟩
    icases live_place_pts_extract_valid pc.env p' (.own 1) (.Ptr p_pointee.ptr) rty'.ty $$ Hpts with
      ⟨Hpts, #Hval⟩
    icases Hacc $$ %p_pointee Haddr Hown_in with ⟨%pSize, %dq, %hpsz, Hpi, Hback⟩
    ihave #Hc := concretizesApp_borrowMut κ hgp hres $$ Haddr Hval
    imodintro
    let D' : IProp GF := iprop(
      ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq ∗
      (ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq -∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_pointee v_in) ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownPlace γt p' u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) ∗
      (∀ v', locCells κ γt (.alloc id) ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') ∗
      NaPool γt F₂ ∗
      (∀ p_pointee : MrPlace,
        locOwn (GF := GF) γf (.alloc id) pty v -∗
        (ℓ ↦addr p_pointee) -∗
        concretizesApp κ (.poly refId tyApps cArgs trArgs)
          (.borrowMut ℓ v_in) (.Ptr p_pointee.ptr) 64 -∗
        Φ (.Ptr p_pointee.ptr) rty'.ty))
    iexists (.own 1), (.Ptr p_pointee.ptr), D'
    isplitr
    · ipureintro; refine ⟨hwf, ?_⟩
      iintro ⟨Hpi0, Hrest⟩
      have Hchk_wp : ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq ⊢
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_pointee.ptr) rty'.ty).run) @>
            langH T SpawnOblig NoErrPost; ⊤
            {{ fun () => ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq }} := by
        rw [hrty]
        exact iwp_checkValueDerefLang_ptr SpawnOblig NoErrPost tid (Ms := ⊤) pc.env
          p_pointee.ptr (.Ref .Mutable pointee)
          (ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq)
          (fun () => ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq)
          (iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := ⊤) pc.env
            p_pointee.ptr (.Ref .Mutable pointee) pointee pSize dq rfl hpsz)
      ihave Hchk := Hchk_wp $$ Hpi0
      iapply wpi_wand $$ Hchk
      iintro %u Hpi1; cases u; dsimp only [D']
      isplitl [Hpi1]; · iexact Hpi1
      iexact Hrest
    isplitl [Hpts]; · iexact Hpts
    isplitl [Hpi Hback HcloseCell Hreframe Hp' Hwand]
    · dsimp only [D']; iframe Hpi Hback HcloseCell Hreframe Hp' Hwand
    iintro ⟨Hpts', ⟨Hpi', Hback', HcloseCell', Hreframe', Hp'', Hwand'⟩⟩
    isplitr; · ipureintro; rfl
    ihave Hown_in' := Hback' $$ Hpi'
    have Hsub' : iprop(live_place_pts T pc.env p' (.own 1) (.Ptr p_pointee.ptr) rty'.ty ∗
        (ℓ ↦addr p_pointee) ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_pointee v_in) ⊢@{IProp GF}
        (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownPlace γt p' (.borrowMut ℓ v_in) := by
      rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p' ℓ v_in]
      iintro ⟨Hp1, #Ha, Ho⟩; iexists p_pointee; iframe Hp1 Ha Ho
    ihave Hpacked := Hsub' $$ [Hpts' Hown_in']
    · iframe Hpts' Haddr Hown_in'
    ihave Hcell' := HcloseCell' $$ %(.borrowMut ℓ v_in) %v %hset_id Hpacked
    imod Hreframe' $$ %v Hcell' with ⟨Hf'', Hown'⟩
    imodintro
    iframe Hf'' Hp''
    iapply Hwand' $$ %p_pointee Hown' Haddr Hc
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source
    (fun (res : (MrValue × Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp)
  iframe HP Hframe Hpool

/-- Root-place (`hole = []`) specialization of `lval_load_borrowMut_hole`. -/
theorem lval_load_borrowMut_root
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ inner rty' pointee ℓ v_in,
          ⌜p' = stackPlace id ba ∧
            ty' = rty'.ty ∧
            getPolyTy? pc.bundle pty = .ok (.Ref .Mutable inner) ∧
            κ.resolvePoly? pty false 64 = .ok rty' ∧
            rty'.ty = .Ptr (.Ref .Mutable pointee) ∧
            rty'.ty.Wf T pc.env.prog ∧
            v = .borrowMut ℓ v_in⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ p_pointee : MrPlace,
            (ℓ ↦addr p_pointee) -∗
            ownValPlace κ γt p_pointee inner v_in -∗
            ∃ pSize dq,
              ⌜pc.env.computeSize pointee.layout p_pointee.ptr.metadata = .ret pSize⌝ ∗
              ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq -∗
                ownValPlace κ γt p_pointee inner v_in)) ∗
          (∀ p_pointee : MrPlace,
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            (ℓ ↦addr p_pointee) -∗
            concretizesPoly κ pty v (.Ptr p_pointee.ptr) -∗
            Φ (.Ptr p_pointee.ptr) rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_load_borrowMut_hole κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %inner, %rty', %pointee, %ℓ, %v_in,
    ⟨%hp, %hty, %hgp, %hres, %hrty, %hwf, %hv⟩, #Hinfo, Hown, Hacc, Hwand⟩
  subst hp hv
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty' := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  have hof_pty : TyApp.ofPoly κ pty =
      .poly pty ((List.range κ.tyArgs.length).map .base) κ.constArgs
        ((List.range κ.traitArgs.length).map .clause) := rfl
  have hof_in : TyApp.ofPoly κ inner =
      .poly inner ((List.range κ.tyArgs.length).map .base) κ.constArgs
        ((List.range κ.traitArgs.length).map .clause) := rfl
  iexists id, pty, (.borrowMut ℓ v_in), ba, sz₀, al₀, ([] : ValHole), pty,
    ((List.range κ.tyArgs.length).map .base), κ.constArgs,
    ((List.range κ.traitArgs.length).map .clause), inner, rty', pointee, ℓ, v_in
  isplitr; · ipureintro; exact ⟨hty, hgp, hresApp, hrty, hwf⟩
  isplitr; · iexact Hinfo
  isplitr; · rw [← hof_pty]; iapply HasHolePlace_nil
  iframe Hown
  isplitl [Hacc]
  · irevert Hacc; unfold ownValPlace; rw [hof_in]; iintro Hacc
    iexact Hacc
  · iintro %p_pointee Hown' #Haddr #Hc
    iapply Hwand $$ %p_pointee Hown' Haddr [Hc]
    unfold concretizesPoly; rw [hof_pty]; iexact Hc

/-- Non-destructive pointer-peek `.Load source` rule for `Box<T>` (`.box p_box inner_v`) at a
    hole `hole` in `locOwn γf (.alloc id) pty v`. Opens `LLBCFrame` + `locCells_stack_hole_acc`
    and `evalTyAppPreds_poly_ownPlace_box`, derives `live_place_inbounds` from `stackSlotTok`,
    checks out `ptr_inbounds_alive` from the inner `ownPlace` to discharge `checkValueDerefLang`,
    and restores `locOwn γf (.alloc id) pty v` unchanged. -/
theorem lval_load_box_hole
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole boxId tyApps cArgs trArgs
            inner alloc? rty' pointee p_box inner_v,
          ⌜ty' = rty'.ty ∧
            getPolyTy? pc.bundle boxId = .ok (.Box inner alloc?) ∧
            TyApp.resolve? T pc κ (.poly boxId tyApps cArgs trArgs) false 64 = .ok rty' ∧
            rty'.ty = .Ptr (.Box pointee) ∧
            rty'.ty.Wf T pc.env.prog⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
            (.poly boxId tyApps cArgs trArgs) p' (.box p_box inner_v) ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (sz : Size) (al : Align),
            ⌜(match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (.Sized sz al)
              | .error _ => False) ∧ p_box.ptr.metadata = none⌝ -∗
            live_place_inbounds T p_box sz -∗
            (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_box inner_v -∗
            ∃ pSize dq,
              ⌜pc.env.computeSize pointee.layout p_box.ptr.metadata = .ret pSize⌝ ∗
              ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_box inner_v)) ∗
          (locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesApp κ (.poly boxId tyApps cArgs trArgs)
              (.box p_box inner_v) (.Ptr p_box.ptr) 64 -∗
            Φ (.Ptr p_box.ptr) rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env source).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(∃ dq mv D',
          ⌜ty'.Wf T pc.env.prog ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
          live_place_pts T pc.env p' dq mv ty' ∗ D' ∗
          (live_place_pts T pc.env p' dq mv ty' ∗ D' -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv ty'))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v, %ba, %sz₀, %al₀, %hole, %boxId, %tyApps, %cArgs,
      %trArgs, %inner, %alloc?, %rty', %pointee, %p_box, %inner_v,
      ⟨%hty, %hgp, %hres, %hrty, %hwf⟩, #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
      (.poly boxId tyApps cArgs trArgs) p' (.box p_box inner_v) $$ Hhole with %hget
    have hset_id : setHole v hole (.box p_box inner_v) = some v := setHole_getHole_id hget
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p' p_box inner_v]
    icases Hsub with ⟨%bid, %sz, %al,
      ⟨%hprov, %hmeta, %hal_p, %hpos, %hal_ok, %hlay_inner⟩, Hpts, Hstok, Hown_in⟩
    icases live_place_pts_extract_valid pc.env p' (.own 1) (.Ptr p_box.ptr) rty'.ty $$ Hpts with
      ⟨Hpts, #Hval⟩
    ihave #Hc := concretizesApp_box κ hgp hres $$ Hval
    icases stackSlotTok_to_live_place_inbounds bid .Heap p_box.ptr.thin_pointer.addr sz al $$ Hstok with
      ⟨Hstok', #Hinb_raw⟩
    have hp_box_eq : ({ ptr := ({ addr := p_box.ptr.thin_pointer.addr, provenance := some (bid, ()) } :
        MrThinPtr).widen none, aligned := true } : MrPlace) = p_box := by
      rcases p_box with ⟨⟨⟨addr, prov⟩, md⟩, b⟩
      dsimp only at hprov hmeta hal_p
      subst hprov hmeta hal_p
      rfl
    have h_inb_ent : live_place_inbounds (T := T) (GF := GF)
        { ptr := ({ addr := p_box.ptr.thin_pointer.addr, provenance := some (bid, ()) } :
            MrThinPtr).widen none, aligned := true } sz ⊢@{IProp GF}
        live_place_inbounds T p_box sz := by
      rw [hp_box_eq]
    icases Hacc $$ %sz %al %⟨hlay_inner, hmeta⟩ [Hinb_raw] Hown_in with ⟨%pSize, %dq, %hpsz, Hpi, Hback⟩
    · iapply h_inb_ent; iexact Hinb_raw
    imodintro
    let D' : IProp GF := iprop(
      ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq ∗
      (ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq -∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_box inner_v) ∗
      stackSlotTok T bid .Heap p_box.ptr.thin_pointer.addr sz al ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ (.poly boxId tyApps cArgs trArgs)).ownPlace γt p' u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) ∗
      (∀ v', locCells κ γt (.alloc id) ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') ∗
      NaPool γt F₂ ∗
      (locOwn (GF := GF) γf (.alloc id) pty v -∗
        concretizesApp κ (.poly boxId tyApps cArgs trArgs)
          (.box p_box inner_v) (.Ptr p_box.ptr) 64 -∗
        Φ (.Ptr p_box.ptr) rty'.ty))
    iexists (.own 1), (.Ptr p_box.ptr), D'
    isplitr
    · ipureintro; refine ⟨hwf, ?_⟩
      iintro ⟨Hpi0, Hrest⟩
      have Hchk_wp : ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq ⊢
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_box.ptr) rty'.ty).run) @>
            langH T SpawnOblig NoErrPost; ⊤
            {{ fun () => ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq }} := by
        rw [hrty]
        exact iwp_checkValueDerefLang_ptr SpawnOblig NoErrPost tid (Ms := ⊤) pc.env
          p_box.ptr (.Box pointee)
          (ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq)
          (fun () => ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq)
          (iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := ⊤) pc.env
            p_box.ptr (.Box pointee) pointee pSize dq rfl hpsz)
      ihave Hchk := Hchk_wp $$ Hpi0
      iapply wpi_wand $$ Hchk
      iintro %u Hpi1; cases u; dsimp only [D']
      isplitl [Hpi1]; · iexact Hpi1
      iexact Hrest
    isplitl [Hpts]; · iexact Hpts
    isplitl [Hpi Hback Hstok' HcloseCell Hreframe Hp' Hwand]
    · dsimp only [D']; iframe Hpi Hback Hstok' HcloseCell Hreframe Hp' Hwand
    iintro ⟨Hpts', ⟨Hpi', Hback', Hstok'', HcloseCell', Hreframe', Hp'', Hwand'⟩⟩
    isplitr; · ipureintro; rfl
    ihave Hown_in' := Hback' $$ Hpi'
    have Hsub' : iprop(live_place_pts T pc.env p' (.own 1) (.Ptr p_box.ptr) rty'.ty ∗
        stackSlotTok T bid .Heap p_box.ptr.thin_pointer.addr sz al ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_box inner_v) ⊢@{IProp GF}
        (evalTyAppPreds κ (.poly boxId tyApps cArgs trArgs)).ownPlace γt p' (.box p_box inner_v) := by
      rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p' p_box inner_v]
      iintro ⟨Hp1, Hs, Ho⟩
      iexists bid, sz, al
      isplitr; · ipureintro; exact ⟨hprov, hmeta, hal_p, hpos, hal_ok, hlay_inner⟩
      iframe Hp1 Hs Ho
    ihave Hpacked := Hsub' $$ [Hpts' Hstok'' Hown_in']
    · iframe Hpts' Hstok'' Hown_in'
    ihave Hcell' := HcloseCell' $$ %(.box p_box inner_v) %v %hset_id Hpacked
    imod Hreframe' $$ %v Hcell' with ⟨Hf'', Hown'⟩
    imodintro
    iframe Hf'' Hp''
    iapply Hwand' $$ Hown' Hc
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source
    (fun (res : (MrValue × Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp)
  iframe HP Hframe Hpool

/-- Root-place (`hole = []`) specialization of `lval_load_box_hole`. -/
theorem lval_load_box_root
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ inner alloc? rty' pointee p_box inner_v,
          ⌜p' = stackPlace id ba ∧
            ty' = rty'.ty ∧
            getPolyTy? pc.bundle pty = .ok (.Box inner alloc?) ∧
            κ.resolvePoly? pty false 64 = .ok rty' ∧
            rty'.ty = .Ptr (.Box pointee) ∧
            rty'.ty.Wf T pc.env.prog ∧
            v = .box p_box inner_v⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (sz : Size) (al : Align),
            ⌜(match κ.resolvePoly? inner false 64 with
              | .ok irty => irty.ty.layout? T = some (.Sized sz al)
              | .error _ => False) ∧ p_box.ptr.metadata = none⌝ -∗
            live_place_inbounds T p_box sz -∗
            ownValPlace κ γt p_box inner inner_v -∗
            ∃ pSize dq,
              ⌜pc.env.computeSize pointee.layout p_box.ptr.metadata = .ret pSize⌝ ∗
              ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq -∗
                ownValPlace κ γt p_box inner inner_v)) ∗
          (locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesPoly κ pty v (.Ptr p_box.ptr) -∗
            Φ (.Ptr p_box.ptr) rty'.ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_load_box_hole κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %inner, %alloc?, %rty', %pointee, %p_box, %inner_v,
    ⟨%hp, %hty, %hgp, %hres, %hrty, %hwf, %hv⟩, #Hinfo, Hown, Hacc, Hwand⟩
  subst hp hv
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty' := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  have hof_pty : TyApp.ofPoly κ pty =
      .poly pty ((List.range κ.tyArgs.length).map .base) κ.constArgs
        ((List.range κ.traitArgs.length).map .clause) := rfl
  have hof_in : TyApp.ofPoly κ inner =
      .poly inner ((List.range κ.tyArgs.length).map .base) κ.constArgs
        ((List.range κ.traitArgs.length).map .clause) := rfl
  have hres_inner_eq : TyApp.resolve? T pc κ (.poly inner ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 =
      κ.resolvePoly? inner false 64 := by
    rw [← hof_in]
    exact TyApp.resolve?_ofPoly pc κ inner false 64
  iexists id, pty, (.box p_box inner_v), ba, sz₀, al₀, ([] : ValHole), pty,
    ((List.range κ.tyArgs.length).map .base), κ.constArgs,
    ((List.range κ.traitArgs.length).map .clause), inner, alloc?, rty', pointee, p_box, inner_v
  isplitr; · ipureintro; exact ⟨hty, hgp, hresApp, hrty, hwf⟩
  isplitr; · iexact Hinfo
  isplitr; · rw [← hof_pty]; iapply HasHolePlace_nil
  iframe Hown
  isplitl [Hacc]
  · irevert Hacc; unfold ownValPlace; rw [hof_in, hres_inner_eq]; iintro Hacc
    iexact Hacc
  · iintro Hown' #Hc
    iapply Hwand $$ Hown' [Hc]
    unfold concretizesPoly; rw [hof_pty]; iexact Hc

end MoveAndCopy

/-! ## Section 3: LLBC-Level Fresh-Place Borrowing (`&T`, Active `&mut T`, Reserved `&mut T`) -/

section FreshBorrow

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem list_ne_nil_append_singleton {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ init x, l = init ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨init, x, heq⟩ := list_ne_nil_append_singleton (b :: rest) (by simp)
    exact ⟨a :: init, x, by simp [heq]⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ptr_valid_of_safe_facts (p : MrPlace) (pt : PtrType) (pointee : PointeeInfo)
    (pSize : Size) (pAlign : Align)
    (hsafe : pt.safePointee = some pointee)
    (hinb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hmeta : match pt.metaKind, p.ptr.metadata with
      | .None, none => True
      | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
      | .VTablePointer trait_name, some (.VTablePointer vptr) =>
        SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
      | _, _ => False)
    (hpsz : pc.env.computeSize pointee.layout p.ptr.metadata = .ret pSize)
    (hpal : pc.env.computeAlign pointee.layout p.ptr.metadata = .ret pAlign)
    (hsz_inb : SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (hal_ok : pAlign.isAligned p.ptr.thin_pointer.addr = true)
    (hinh : pointee.inhabited = true) :
    ⊢@{IProp GF} val_valid T pc.env (.Ptr p.ptr) (.Ptr pt) := by
  unfold val_valid ptr_valid
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; exact hmeta
  rw [hsafe]
  iexists pSize, pAlign
  ipureintro; exact ⟨hpsz, hpal, hsz_inb, hnz, hal_ok, hinh⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `concretizesApp` for `&T` at `.borrowShr ℓ` from `(ℓ ↦addr p_sub)` and `val_valid`. -/
theorem concretizesApp_borrowShr (κ : InstCtx T GF pc sem)
    {refId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {rtyRef : ResolvedTy} {ℓ : Loan} {p_sub : MrPlace}
    (hgp : getPolyTy? pc.bundle refId = .ok (.Ref .Immutable inner))
    (hres : TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef) :
    (ℓ ↦addr p_sub) -∗
    val_valid T pc.env (.Ptr p_sub.ptr) rtyRef.ty -∗
    concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  iintro #Haddr #Hval
  iexists ℓ, p_sub
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Haddr Hval

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `ownNoAddr` for `&T` at `.borrowShr ℓ`. -/
theorem ownNoAddr_borrowShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {refId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {rtyRef : ResolvedTy} (ℓ : Loan)
    (hgp : getPolyTy? pc.bundle refId = .ok (.Ref .Immutable inner))
    (hres : TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef) :
    ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  iexists ℓ; ipureintro; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `concretizesApp` for `&mut T` at `.borrowRes ℓ` from `(ℓ ↦addr p_sub)` and `val_valid`. -/
theorem concretizesApp_borrowRes (κ : InstCtx T GF pc sem)
    {refId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {rtyRef : ResolvedTy} {ℓ : Loan} {p_sub : MrPlace}
    (hgp : getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner))
    (hres : TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef) :
    (ℓ ↦addr p_sub) -∗
    val_valid T pc.env (.Ptr p_sub.ptr) rtyRef.ty -∗
    concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  iintro #Haddr #Hval
  iexists p_sub
  isplitr; · ipureintro; rfl
  iframe Haddr Hval

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `ownNoAddr` for `&mut T` at `.borrowRes ℓ`. -/
theorem ownNoAddr_borrowRes (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {refId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {rtyRef : ResolvedTy} (ℓ : Loan)
    (hgp : getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner))
    (hres : TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef) :
    ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) := by
  obtain ⟨rTys, rTrs, hrl, htrs⟩ := resolve?_poly_parts κ hres
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith, ↓reduceIte]
  rw [hres, hrl, htrs, hgp]; dsimp only
  itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Reversible `ptr_inbounds_alive` checkout/restore accessor from
    `(evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub` and persistent `live_place_inbounds T p_sub sz`
    for any sized type (works uniformly for both `sz = 0` ZSTs and `sz > 0` non-ZSTs). -/
theorem ownPlace_ptr_inbounds_alive_acc
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) {t_sub : TyApp} {rty_sub : ResolvedTy} {sz : Size} {al : Align}
    (htr : TyApp.TraitRefsWf T pc.env.prog t_sub)
    (hnc : TyAppNoCycleStubs t_sub)
    (hres : TyApp.resolve? T pc κ t_sub false 64 = .ok rty_sub)
    (hlay : rty_sub.ty.layout? T = some (.Sized sz al))
    (γt : LLBCThreadId) (p_sub : MrPlace) (v_sub : LLBCVal)
    (hno : v_sub.hasOuterLoan = false) (hbot : v_sub.hasNoBot = true)
    (huc : v_sub.hasNoOuterUnsafeCell = true)
    (hadt_v : rty_sub.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) :
    live_place_inbounds T p_sub sz -∗
    (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
      ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer sz.bytes dq ∗
        (ptr_inbounds_alive T p_sub.ptr.thin_pointer sz.bytes dq -∗
          (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub) := by
  have hsized : rty_sub.pointee.layout.isSized = true := by
    have hlay_pt := (TyApp.resolve?_wf pc κ htr hres).layout_eq
    rw [hlay] at hlay_pt
    injection hlay_pt with hlay_eq
    rw [← hlay_eq]
    rfl
  iintro #Hinb Hown
  icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p_sub v_sub
    hno hbot huc hadt_v).mp $$ Hown with ⟨%mv, Hpts, #Hc, Hna⟩
  icases ptr_inbounds_alive_of_live_place_pts_sized pc.env p_sub (.own 1) mv rty_sub.ty sz al hlay $$
    [Hpts] with ⟨%dq, Hpi, HclosePts⟩
  · iframe Hpts Hinb
  iexists dq
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  ihave Hpts' := HclosePts $$ Hpi'
  iapply (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p_sub v_sub
    hno hbot huc hadt_v).mpr
  iexists mv
  iframe Hpts' Hc Hna

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Symmetric reversible `ptr_inbounds_alive` checkout/restore accessor from
    `(evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh` and persistent `live_place_inbounds T p_sub sz`
    given `IsShrCopyApp κ t_sub rty_sub`. -/
theorem shrPlace_ptr_inbounds_alive_acc
    (κ : InstCtx T GF pc sem) {t_sub : TyApp} {rty_sub : ResolvedTy} {sz : Size} {al : Align}
    (hShr : IsShrCopyApp κ t_sub rty_sub)
    (hlay : rty_sub.ty.layout? T = some (.Sized sz al))
    (γt : LLBCThreadId) (q : Qp) (p_sub : MrPlace) (v_sh : LLBCVal) :
    live_place_inbounds T p_sub sz -∗
    (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
      ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer sz.bytes dq ∗
        (ptr_inbounds_alive T p_sub.ptr.thin_pointer sz.bytes dq -∗
          (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh) := by
  iintro #Hinb Hshr
  icases hShr γt q p_sub v_sh $$ Hshr with ⟨%mv, Hpts, HcloseShr, _, _⟩
  icases ptr_inbounds_alive_of_live_place_pts_sized pc.env p_sub (.own q) mv rty_sub.ty sz al hlay $$
    [Hpts] with ⟨%dq, Hpi, HclosePts⟩
  · iframe Hpts Hinb
  iexists dq
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  ihave Hpts' := HclosePts $$ Hpi'
  iapply HcloseShr $$ Hpts'

/-- Flagship LLBC fresh shared-borrow creation (`&target` with cofinite loan avoidance):
    checks out `ptr_inbounds_alive` reversibly from `ownPlace` via `LLBCFrame.loc_acc` +
    `locCells_stack_hole_acc` to discharge `checkPtrDerefLang`, restores `ownPlace` and
    `locOwn`, and then reorganizes `locOwn` at hole `hole` from `v_sub` (with
    `hasNoLoans = true`, `hasNoBot = true`, `ShareableApp κ t_sub`, `shareStepsApp κ t_sub v_sub 64 = 0`)
    to `.loanShr ℓ v_sh` (`ℓ ∉ L`, `ShareRel v_sub v_sh`), returning `loanShrAppTok κ γt 1 ℓ t_sub v_sh`,
    `concretizesApp`, and `ownNoAddr` for `&T` at `.borrowShr ℓ`. -/
theorem lval_addrOf_shr_fresh_cofinite
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo) (L : List Loan)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            ShareableApp κ t_sub ∧
            v_sub.hasNoLoans = true ∧
            v_sub.hasNoBot = true ∧
            shareStepsApp κ t_sub v_sub 64 = 0 ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Immutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Immutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env target).run) @>
        langH T SpawnOblig NoErrPost; E
        {{ fun ((p_sub, _), th1) => iprop(∃ init frame D',
          ⌜th1.stack = init ++ [frame] ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p_sub.ptr (.Ref .Immutable pointee)).run) @>
              langH T SpawnOblig NoErrPost; E {{ fun () => D' }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr (.Ref .Immutable pointee) ∗ D' ∗
          (ptr_valid T pc.env p_sub.ptr (.Ref .Immutable pointee) ∗ D' -∗
            iprop(|={E}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee))))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
      %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
      ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh,
        %hShare, %hno, %hbot, %hz, %hgp, %hres, %hrty⟩,
      #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
    rcases res with ⟨⟨p_sub, _⟩, th1⟩; dsimp only at hth; subst hth
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_sub p_sub v_sub $$ Hhole with %hget
    have hset_id : setHole v_loc hole v_sub = some v_loc := setHole_getHole_id hget
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    icases Hacc $$ Hsub with ⟨%dq, Hpi, Hback⟩
    obtain ⟨init, frame, hstack⟩ := list_ne_nil_append_singleton th1.stack hne
    ihave #Hval := ptr_valid_of_safe_facts p_sub (.Ref .Immutable pointee) pointee pSize pAlign rfl
      hinb hmeta hpsz hpal hsz_inb hnz hal_ok hinh
    let D' : IProp GF := iprop(
      ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
      (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
        (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub) ∗
      (∀ u v_new, ⌜setHole v_loc hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t_sub).ownPlace γt p_sub u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) ∗
      (∀ v', locCells κ γt (.alloc id) ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') ∗
      NaPool γt F₂ ∗
      (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
        (ℓ ↦addr p_sub) -∗
        locOwn (GF := GF) γf (.alloc id) pty v' -∗
        loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
        concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
        (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
        Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee))))
    imodintro
    iexists init, frame, D'
    isplitr
    · ipureintro; refine ⟨hstack, ?_⟩
      iintro ⟨Hpi0, Hrest⟩
      ihave Hchk := iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := E) pc.env
        p_sub.ptr (.Ref .Immutable pointee) pointee pSize dq rfl hpsz $$ Hpi0
      iapply wpi_wand $$ Hchk
      iintro %u Hpi1; cases u; dsimp only [D']
      iframe Hpi1 Hrest
    isplitr
    · have h_vv_ent : val_valid (T := T) (GF := GF) pc.env (.Ptr p_sub.ptr)
          (.Ptr (.Ref .Immutable pointee)) ⊢@{IProp GF}
          ptr_valid T pc.env p_sub.ptr (.Ref .Immutable pointee) := by
        unfold val_valid; exact .rfl
      iapply h_vv_ent; iexact Hval
    isplitl [Hpi Hback HcloseCell Hreframe Hp' Hwand]
    · dsimp only [D']; iframe Hpi Hback HcloseCell Hreframe Hp' Hwand
    iintro ⟨#Hval', Hpi', Hback', HcloseCell', Hreframe', Hp'', Hwand'⟩
    ihave Hsub' := Hback' $$ Hpi'
    ihave Hcell' := HcloseCell' $$ %v_sub %v_loc %hset_id Hsub'
    imod Hreframe' $$ %v_loc Hcell' with ⟨Hf'', Hown'⟩
    have hreorg := reorg_create_shr_loan_cofinite κ hShareWf γt γf (E := E) (F := F₂)
      (id := id) (pty := pty) (v := v_loc) (baseAddr := ba) (sz₀ := sz₀) (al₀ := al₀)
      (hole := hole) (p' := p_sub) L hShare hno hbot hz
    unfold LUpd1 LUpd at hreorg
    imod hreorg $$ Hinfo Hhole Hown' Hf'' Hp'' with ⟨Hf''', Hp''', %ℓ, %v_sh, %v', %hmetaLoan, #Haddr, Hown'', Htok⟩
    have h_vv_rty : ptr_valid (T := T) (GF := GF) pc.env p_sub.ptr (.Ref .Immutable pointee) ⊢@{IProp GF}
        val_valid T pc.env (.Ptr p_sub.ptr) rtyRef.ty := by
      rw [hrty]; unfold val_valid; exact .rfl
    ihave #Hc := concretizesApp_borrowShr κ hgp hres $$ Haddr []
    · iapply h_vv_rty; iexact Hval'
    ihave Hna := ownNoAddr_borrowShr κ γt ℓ hgp hres
    imodintro
    isplitr; · ipureintro; rfl
    iframe Hf''' Hp'''
    iapply Hwand' $$ %ℓ %v_sh %v' %hmetaLoan Haddr Hown'' Htok Hc Hna
  ihave Haddr_wp := iwp_evalValue_addrOf SpawnOblig TermPost tid (Ms := E) self pc.env target
    (.Ref .Immutable pointee)
    (fun (res : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T)) =>
      iprop(|={E}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp $$ [HP Hframe Hpool]
  · iframe HP Hframe Hpool
  iapply wpi_wand $$ Haddr_wp
  iintro %res Hfupd
  rcases res with ⟨⟨mv, mty⟩, th1⟩
  iexact Hfupd

/-- Unconstrained fresh-loan variant of `lval_addrOf_shr_fresh_cofinite` using
    `κ.ShareStepsZero`. -/
theorem lval_addrOf_shr_fresh
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz0 : κ.ShareStepsZero) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            ShareableApp κ t_sub ∧
            v_sub.hasNoLoans = true ∧
            v_sub.hasNoBot = true ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Immutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Immutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_shr_fresh_cofinite hShareWf κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh,
      %hShare, %hno, %hbot, %hgp, %hres, %hrty⟩,
    #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  have hz := shareStepsApp_eq_zero_of_shareStepsZero κ hz0 t_sub v_sub 64
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign
  isplitr [Hown Hacc Hwand]
  · ipureintro; exact ⟨hne, hinb, hmeta, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh,
      hShare, hno, hbot, hz, hgp, hres, hrty⟩
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_sh %v' ⟨_, %hrel, %hset⟩ Haddr Hown' Htok Hc Hna
  iapply Hwand $$ %ℓ %v_sh %v' %⟨hrel, hset⟩ Haddr Hown' Htok Hc Hna

/-- Split-permission variant of `lval_addrOf_shr_fresh_cofinite` returning two fractional
    `loanShrAppTok` tokens `q₁ + q₂ = 1`. -/
theorem lval_addrOf_shr_fresh_split_cofinite
    (hSemWf : SemCtxPredsWf sem) (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (L : List Loan) (q₁ q₂ : Qp) (hq : q₁ + q₂ = 1)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            ShareableApp κ t_sub ∧
            v_sub.hasNoLoans = true ∧
            v_sub.hasNoBot = true ∧
            shareStepsApp κ t_sub v_sub 64 = 0 ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Immutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Immutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt q₁ ℓ t_sub v_sh -∗
            loanShrAppTok κ γt q₂ ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_shr_fresh_cofinite hShareWf κ γt γf SpawnOblig TermPost tid self target pointee L Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    %hpure, #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign
  isplitr [Hown Hacc Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_sh %v' %hmeta #Haddr Hown' Htok Hc Hna
  irevert Htok; rw [← hq]; iintro Htok
  icases (loanShrAppTok_split κ hSemWf γt q₁ q₂ ℓ t_sub v_sh).mp $$ Htok with ⟨Hq1, Hq2⟩
  iapply Hwand $$ %ℓ %v_sh %v' %hmeta Haddr Hown' Hq1 Hq2 Hc Hna

/-- LLBC fresh mutable-loan creation (`&mut target` with cofinite loan avoidance, yielding
    `.borrowRes ℓ` at `&mut T` + `loanMutAppTok κ γt ℓ t_sub v_sub`): creates `.loanMut ℓ`
    (`ℓ ∉ L`) at `hole` in `locOwn`, returns `(ℓ ↦addr p_sub)` and `loanMutAppTok κ γt ℓ t_sub v_sub`,
    and produces `concretizesApp` & `ownNoAddr` for `&mut T` at `.borrowRes ℓ`. -/
theorem lval_addrOf_reserved_fresh_cofinite
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo) (L : List Loan)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜ℓ ∉ L ∧ setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_mut_borrow_cofinite κ γt γf SpawnOblig TermPost tid self target pointee L Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh, %hgp, %hres, %hrty⟩,
    #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub, pSize, pAlign
  isplitr [Hown Hacc Hwand]
  · ipureintro; exact ⟨hne, hinb, hmeta, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh⟩
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_loan %hmetaLoan #Haddr Hown' Htok
  ihave #Hval := ptr_valid_of_safe_facts p_sub (.Ref .Mutable pointee) pointee pSize pAlign rfl
    hinb hmeta hpsz hpal hsz_inb hnz hal_ok hinh
  ihave #Hc := concretizesApp_borrowRes κ hgp hres $$ Haddr []
  · rw [hrty]; iexact Hval
  ihave Hna := ownNoAddr_borrowRes κ γt ℓ hgp hres
  iapply Hwand $$ %ℓ %v_loan %hmetaLoan Haddr Hown' Htok Hc Hna

/-- Unconstrained fresh-loan variant of `lval_addrOf_reserved_fresh_cofinite`. -/
theorem lval_addrOf_reserved_fresh
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_reserved_fresh_cofinite κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    %hpure, #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign
  isplitr [Hown Hacc Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_loan ⟨_, %hset⟩ Haddr Hown' Htok Hc Hna
  iapply Hwand $$ %ℓ %v_loan %hset Haddr Hown' Htok Hc Hna

/-- Direct **active** `&mut` borrow creation (`&mut target` with cofinite loan avoidance):
    creates `.loanMut ℓ` (`ℓ ∉ L`) at `hole` in `locOwn`, and wraps `loanMutAppTok` directly
    into `(evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowMut ℓ v_sub)`
    together with `concretizesApp ... (.borrowMut ℓ v_sub) (.Ptr p_sub.ptr) 64`. -/
theorem lval_addrOf_mut_fresh_cofinite
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo) (L : List Loan)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
            (.poly inner tyApps cArgs trArgs) p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜ℓ ∉ L ∧ setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs)
              (.borrowMut ℓ v_sub) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt
              (.borrowMut ℓ v_sub) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_mut_borrow_cofinite κ γt γf SpawnOblig TermPost tid self target pointee L Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh, %hgp, %hres, %hrty⟩,
    #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, (.poly inner tyApps cArgs trArgs), v_sub, pSize, pAlign
  isplitr [Hown Hacc Hwand]
  · ipureintro; exact ⟨hne, hinb, hmeta, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh⟩
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_loan %hmetaLoan #Haddr Hown' Htok
  ihave #Hval := ptr_valid_of_safe_facts p_sub (.Ref .Mutable pointee) pointee pSize pAlign rfl
    hinb hmeta hpsz hpal hsz_inb hnz hal_ok hinh
  ihave #Hc := concretizesApp_borrowMut (v_sub := v_sub) κ hgp hres $$ Haddr []
  · rw [hrty]; iexact Hval
  ihave Hna := ownNoAddr_borrowMut κ γt ℓ p_sub v_sub hgp hres $$ Haddr Htok
  iapply Hwand $$ %ℓ %v_loan %hmetaLoan Haddr Hown' Hc Hna

/-- Unconstrained fresh-loan variant of `lval_addrOf_mut_fresh_cofinite`. -/
theorem lval_addrOf_mut_fresh
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
            (.poly inner tyApps cArgs trArgs) p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs)
              (.borrowMut ℓ v_sub) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt
              (.borrowMut ℓ v_sub) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_mut_fresh_cofinite κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    %hpure, #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign
  isplitr [Hown Hacc Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_loan ⟨_, %hset⟩ Haddr Hown' Hc Hna
  iapply Hwand $$ %ℓ %v_loan %hset Haddr Hown' Hc Hna

/-- True Rust **two-phase reserved mutable borrow** creation (`&mut target` with cofinite loan
    avoidance): creates a shared loan `.loanShr ℓ v_sh` (`ℓ ∉ L`, `ShareRel v_sub v_sh`) at `hole`
    in `locOwn` via `reorg_create_shr_loan_cofinite`, returning `loanShrAppTok κ γt 1 ℓ t_sub v_sh`
    (so the lender can still be shared-read during the reservation phase) together with
    `concretizesApp` and `ownNoAddr` for `&mut T` at `.borrowRes ℓ` (ready for
    `Reorg.reorg_activateReserved`!). -/
theorem lval_addrOf_twoPhase_reserved_fresh_cofinite
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo) (L : List Loan)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            ShareableApp κ t_sub ∧
            v_sub.hasNoLoans = true ∧
            v_sub.hasNoBot = true ∧
            shareStepsApp κ t_sub v_sub 64 = 0 ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env target).run) @>
        langH T SpawnOblig NoErrPost; E
        {{ fun ((p_sub, _), th1) => iprop(∃ init frame D',
          ⌜th1.stack = init ++ [frame] ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p_sub.ptr (.Ref .Mutable pointee)).run) @>
              langH T SpawnOblig NoErrPost; E {{ fun () => D' }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr (.Ref .Mutable pointee) ∗ D' ∗
          (ptr_valid T pc.env p_sub.ptr (.Ref .Mutable pointee) ∗ D' -∗
            iprop(|={E}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee))))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
      %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
      ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh,
        %hShare, %hno, %hbot, %hz, %hgp, %hres, %hrty⟩,
      #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
    rcases res with ⟨⟨p_sub, _⟩, th1⟩; dsimp only at hth; subst hth
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_sub p_sub v_sub $$ Hhole with %hget
    have hset_id : setHole v_loc hole v_sub = some v_loc := setHole_getHole_id hget
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    icases Hacc $$ Hsub with ⟨%dq, Hpi, Hback⟩
    obtain ⟨init, frame, hstack⟩ := list_ne_nil_append_singleton th1.stack hne
    ihave #Hval := ptr_valid_of_safe_facts p_sub (.Ref .Mutable pointee) pointee pSize pAlign rfl
      hinb hmeta hpsz hpal hsz_inb hnz hal_ok hinh
    let D' : IProp GF := iprop(
      ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
      (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
        (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub) ∗
      (∀ u v_new, ⌜setHole v_loc hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t_sub).ownPlace γt p_sub u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) ∗
      (∀ v', locCells κ γt (.alloc id) ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') ∗
      NaPool γt F₂ ∗
      (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
        (ℓ ↦addr p_sub) -∗
        locOwn (GF := GF) γf (.alloc id) pty v' -∗
        loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
        concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
        (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
        Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee))))
    imodintro
    iexists init, frame, D'
    isplitr
    · ipureintro; refine ⟨hstack, ?_⟩
      iintro ⟨Hpi0, Hrest⟩
      ihave Hchk := iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := E) pc.env
        p_sub.ptr (.Ref .Mutable pointee) pointee pSize dq rfl hpsz $$ Hpi0
      iapply wpi_wand $$ Hchk
      iintro %u Hpi1; cases u; dsimp only [D']
      iframe Hpi1 Hrest
    isplitr
    · have h_vv_ent : val_valid (T := T) (GF := GF) pc.env (.Ptr p_sub.ptr)
          (.Ptr (.Ref .Mutable pointee)) ⊢@{IProp GF}
          ptr_valid T pc.env p_sub.ptr (.Ref .Mutable pointee) := by
        unfold val_valid; exact .rfl
      iapply h_vv_ent; iexact Hval
    isplitl [Hpi Hback HcloseCell Hreframe Hp' Hwand]
    · dsimp only [D']; iframe Hpi Hback HcloseCell Hreframe Hp' Hwand
    iintro ⟨#Hval', Hpi', Hback', HcloseCell', Hreframe', Hp'', Hwand'⟩
    ihave Hsub' := Hback' $$ Hpi'
    ihave Hcell' := HcloseCell' $$ %v_sub %v_loc %hset_id Hsub'
    imod Hreframe' $$ %v_loc Hcell' with ⟨Hf'', Hown'⟩
    have hreorg := reorg_create_shr_loan_cofinite κ hShareWf γt γf (E := E) (F := F₂)
      (id := id) (pty := pty) (v := v_loc) (baseAddr := ba) (sz₀ := sz₀) (al₀ := al₀)
      (hole := hole) (p' := p_sub) L hShare hno hbot hz
    unfold LUpd1 LUpd at hreorg
    imod hreorg $$ Hinfo Hhole Hown' Hf'' Hp'' with ⟨Hf''', Hp''', %ℓ, %v_sh, %v', %hmetaLoan, #Haddr, Hown'', Htok⟩
    have h_vv_rty : ptr_valid (T := T) (GF := GF) pc.env p_sub.ptr (.Ref .Mutable pointee) ⊢@{IProp GF}
        val_valid T pc.env (.Ptr p_sub.ptr) rtyRef.ty := by
      rw [hrty]; unfold val_valid; exact .rfl
    ihave #Hc := concretizesApp_borrowRes κ hgp hres $$ Haddr []
    · iapply h_vv_rty; iexact Hval'
    ihave Hna := ownNoAddr_borrowRes κ γt ℓ hgp hres
    imodintro
    isplitr; · ipureintro; rfl
    iframe Hf''' Hp'''
    iapply Hwand' $$ %ℓ %v_sh %v' %hmetaLoan Haddr Hown'' Htok Hc Hna
  ihave Haddr_wp := iwp_evalValue_addrOf SpawnOblig TermPost tid (Ms := E) self pc.env target
    (.Ref .Mutable pointee)
    (fun (res : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T)) =>
      iprop(|={E}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp $$ [HP Hframe Hpool]
  · iframe HP Hframe Hpool
  iapply wpi_wand $$ Haddr_wp
  iintro %res Hfupd
  rcases res with ⟨⟨mv, mty⟩, th1⟩
  iexact Hfupd

/-- Unconstrained fresh-loan variant of `lval_addrOf_twoPhase_reserved_fresh_cofinite`. -/
theorem lval_addrOf_twoPhase_reserved_fresh
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz0 : κ.ShareStepsZero) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true ∧
            ShareableApp κ t_sub ∧
            v_sub.hasNoLoans = true ∧
            v_sub.hasNoBot = true ∧
            getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
            TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
            rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
            ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_twoPhase_reserved_fresh_cofinite hShareWf κ γt γf SpawnOblig TermPost tid
    self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh,
      %hShare, %hno, %hbot, %hgp, %hres, %hrty⟩,
    #Hinfo, #Hhole, Hown, Hacc, Hwand⟩
  have hz := shareStepsApp_eq_zero_of_shareStepsZero κ hz0 t_sub v_sub 64
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign
  isplitr [Hown Hacc Hwand]
  · ipureintro; exact ⟨hne, hinb, hmeta, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh,
      hShare, hno, hbot, hz, hgp, hres, hrty⟩
  isplitr [Hown Hacc Hwand]; · iexact Hinfo
  isplitr [Hown Hacc Hwand]; · iexact Hhole
  iframe Hown Hacc
  iintro %ℓ %v_sh %v' ⟨_, %hrel, %hset⟩ Haddr Hown' Htok Hc Hna
  iapply Hwand $$ %ℓ %v_sh %v' %⟨hrel, hset⟩ Haddr Hown' Htok Hc Hna

end FreshBorrow

/-! ## Section 4: LLBC-Level `Assign`, `Deinit`, & `GetDiscriminant` over `locOwn` / `shrPlace` -/

section StmtAndDiscriminant

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownPlace_to_uninit
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {t : TyApp} {rty : ResolvedTy} {p : MrPlace} {v_old : LLBCVal}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (hold : v_old = .bot ∨
      (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
        (rty.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true))) :
    (evalTyAppPreds κ t).ownPlace γt p v_old ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  rcases hold with rfl | ⟨hno, hbot, huc, hadt_v⟩
  · exact (evalTyAppPreds_ownPlace_bot κ hres γt p hsized).mp
  · iintro Hown
    icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p v_old hno hbot huc hadt_v).mp $$
      Hown with ⟨%mv, Hpts, _, _⟩
    iapply live_place_pts_to_uninit
    iexact Hpts

/-- Uninitialized (`v_old = .bot`) LLBC-level assignment `dst = src` updating a hole in
    `locOwn γf (.alloc id) pty v_loc` to an initialized value `v_new`. Requires
    `v_new.hasOuterLoan = false`, `v_new.hasNoBot = true`, `v_new.hasNoOuterUnsafeCell = true`,
    `rty_dst.pointee.layout.isSized = true`, and `rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true`
    (matching `evalTyAppPreds_ownPlace_iff_ownVal`). -/
theorem lstmt_assign_loc_uninit_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self dst
        (fun p_dst ty_dst =>
          LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self src
            (fun mv_src ty_src => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_dst rty_dst v_new,
              ⌜ty_dst = rty_dst.ty ∧
                ty_dst = ty_src ∧
                Target.WidePtrWf T ∧
                TyApp.TraitRefsWf T pc.env.prog t_dst ∧
                TyApp.resolve? T pc κ t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf T pc.env.prog ∧
                v_new.hasOuterLoan = false ∧
                v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true ∧
                rty_dst.pointee.layout.isSized = true ∧
                (rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)⌝ ∗
              alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
              HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_dst p_dst .bot ∗
              locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
              concretizesApp κ t_dst v_new mv_src 64 ∗
              (evalTyAppPreds κ t_dst).ownNoAddr γt v_new ∗
              (∀ v_loc' : LLBCVal,
                ⌜setHole v_loc hole v_new = some v_loc'⌝ -∗
                locOwn (GF := GF) γf (.alloc id) pty v_loc' -∗
                Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self (.Assign dst src) Φ := by
  unfold LStmtWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hwp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env dst).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p_dst, ty_dst), th1) =>
          WPi (embedLangStep tid (th1.evalValueLang pc.env src).run) @>
            langH T SpawnOblig NoErrPost; ⊤
            {{ fun ((mv_src, ty_src), th2) =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts_uninit T pc.env p_dst (.own 1) ty_dst ∗
                val_valid T pc.env mv_src ty_dst ∗
                (live_place_pts T pc.env p_dst (.own 1) mv_src ty_dst -∗
                  iprop(|={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ th2))) }} }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    have hstep' := hstep; unfold LPlaceWP at hstep'
    ihave Hpl := hstep' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res1 ⟨%hth1, Hf1, Hp1, Hval⟩
    rcases res1 with ⟨⟨p_dst, ty_dst⟩, th1⟩; dsimp only at hth1; subst hth1
    iapply wpi_fupd
    unfold LValWP
    ihave Hv := Hval $$ Hf1 Hp1
    iapply wpi_wand $$ Hv
    iintro %res2 ⟨%hth2, Hf2, Hp2, %id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_dst, %rty_dst, %v_new,
      ⟨%hdst, %hteq, %hwide, %htr, %hres, %hwf, %hno, %hbot, %huc, %hsized, %hadt_new⟩,
      #Hinfo, #Hhole, Hown, #Hc, Hna, Hwand⟩
    rcases res2 with ⟨⟨mv_src, ty_src⟩, th2⟩; dsimp only at hth2; subst hth2 hdst
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst .bot $$ Hhole with %hget
    icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst .bot $$ Hhole with %hnd
    icases HasHolePlace_noCycleStubs κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst .bot (tyAppNoCycleStubs_ofPoly κ pty) $$ Hhole with %hnc
    obtain ⟨v_loc', hset⟩ := setHole_some_of_getHole hnd hget v_new
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf2 with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hbot, HcloseCell⟩
    ihave Huninit := (evalTyAppPreds_ownPlace_bot κ hres γt p_dst hsized).mp $$ Hbot
    ihave #Hvalid := concretizesApp_valid hFuel κ t_dst hres $$ Hc
    imodintro
    isplitr; · ipureintro; exact ⟨hteq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitr; · iexact Hvalid
    iintro Hpts
    ihave HownNew := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p_dst v_new
      hno hbot huc hadt_new).mpr $$ [Hpts Hna]
    · iexists mv_src; iframe Hpts Hc Hna
    ihave Hcell' := HcloseCell $$ %v_new %v_loc' %hset HownNew
    imod Hreframe $$ %v_loc' Hcell' with ⟨Hf3, Hown'⟩
    imodintro
    iframe Hf3 Hp2
    iapply Hwand $$ %v_loc' %hset Hown'
  iapply (iwp_evalStatement_assign_uninit_live SpawnOblig TermPost tid self pc.env dst src
    (fun th2 => iprop(|={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ th2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hwp)
  iframe HP Hframe Hpool

/-- General LLBC-level assignment `dst = src` updating a hole `hole` in stack slot
    `locOwn γf (.alloc id) pty v_loc` from `v_old` (either `.bot` or a loan-free initialized
    value) to `v_new`. Both initialized `v_old` and `v_new` require `hasNoOuterUnsafeCell = true`
    and `rty_dst.pointee.freeze = true ∨ hasNoOuterAdt = true` (matching
    `evalTyAppPreds_ownPlace_iff_ownVal`). -/
theorem lstmt_assign_loc_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self dst
        (fun p_dst ty_dst =>
          LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self src
            (fun mv_src ty_src => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_dst rty_dst v_old v_new,
              ⌜ty_dst = rty_dst.ty ∧
                ty_dst = ty_src ∧
                Target.WidePtrWf T ∧
                TyApp.TraitRefsWf T pc.env.prog t_dst ∧
                TyApp.resolve? T pc κ t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf T pc.env.prog ∧
                (v_old = .bot ∨
                  (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
                    (rty_dst.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true))) ∧
                v_new.hasOuterLoan = false ∧
                v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true ∧
                rty_dst.pointee.layout.isSized = true ∧
                (rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)⌝ ∗
              alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
              HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_dst p_dst v_old ∗
              locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
              concretizesApp κ t_dst v_new mv_src 64 ∗
              (evalTyAppPreds κ t_dst).ownNoAddr γt v_new ∗
              (∀ v_loc' : LLBCVal,
                ⌜setHole v_loc hole v_new = some v_loc'⌝ -∗
                locOwn (GF := GF) γf (.alloc id) pty v_loc' -∗
                Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self (.Assign dst src) Φ := by
  unfold LStmtWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hwp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env dst).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p_dst, ty_dst), th1) =>
          WPi (embedLangStep tid (th1.evalValueLang pc.env src).run) @>
            langH T SpawnOblig NoErrPost; ⊤
            {{ fun ((mv_src, ty_src), th2) =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts_uninit T pc.env p_dst (.own 1) ty_dst ∗
                val_valid T pc.env mv_src ty_dst ∗
                (live_place_pts T pc.env p_dst (.own 1) mv_src ty_dst -∗
                  iprop(|={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ th2))) }} }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    have hstep' := hstep; unfold LPlaceWP at hstep'
    ihave Hpl := hstep' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res1 ⟨%hth1, Hf1, Hp1, Hval⟩
    rcases res1 with ⟨⟨p_dst, ty_dst⟩, th1⟩; dsimp only at hth1; subst hth1
    iapply wpi_fupd
    unfold LValWP
    ihave Hv := Hval $$ Hf1 Hp1
    iapply wpi_wand $$ Hv
    iintro %res2 ⟨%hth2, Hf2, Hp2, %id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_dst, %rty_dst, %v_old, %v_new,
      ⟨%hdst, %hteq, %hwide, %htr, %hres, %hwf, %hold, %hno, %hbot, %huc, %hsized, %hadt_new⟩,
      #Hinfo, #Hhole, Hown, #Hc, Hna, Hwand⟩
    rcases res2 with ⟨⟨mv_src, ty_src⟩, th2⟩; dsimp only at hth2; subst hth2 hdst
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst v_old $$ Hhole with %hget
    icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst v_old $$ Hhole with %hnd
    icases HasHolePlace_noCycleStubs κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst v_old (tyAppNoCycleStubs_ofPoly κ pty) $$ Hhole with %hnc
    obtain ⟨v_loc', hset⟩ := setHole_some_of_getHole hnd hget v_new
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf2 with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hold, HcloseCell⟩
    ihave Huninit := ownPlace_to_uninit hFuel hSemWf κ γt htr hnc hres hsized hold $$ Hold
    ihave #Hvalid := concretizesApp_valid hFuel κ t_dst hres $$ Hc
    imodintro
    isplitr; · ipureintro; exact ⟨hteq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitr; · iexact Hvalid
    iintro Hpts
    ihave HownNew := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p_dst v_new
      hno hbot huc hadt_new).mpr $$ [Hpts Hna]
    · iexists mv_src; iframe Hpts Hc Hna
    ihave Hcell' := HcloseCell $$ %v_new %v_loc' %hset HownNew
    imod Hreframe $$ %v_loc' Hcell' with ⟨Hf3, Hown'⟩
    imodintro
    iframe Hf3 Hp2
    iapply Hwand $$ %v_loc' %hset Hown'
  iapply (iwp_evalStatement_assign_uninit_live SpawnOblig TermPost tid self pc.env dst src
    (fun th2 => iprop(|={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ th2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hwp)
  iframe HP Hframe Hpool

/-- Root-place (`hole = []`) specialization of `lstmt_assign_loc_hole`. -/
theorem lstmt_assign_loc_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self dst
        (fun p_dst ty_dst =>
          LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self src
            (fun mv_src ty_src => iprop(∃ id pty ba sz₀ al₀ rty_dst v_old v_new,
              ⌜p_dst = stackPlace id ba ∧
                ty_dst = rty_dst.ty ∧
                ty_dst = ty_src ∧
                Target.WidePtrWf T ∧
                κ.resolvePoly? pty false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf T pc.env.prog ∧
                (v_old = .bot ∨
                  (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
                    (rty_dst.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true))) ∧
                v_new.hasOuterLoan = false ∧
                v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true ∧
                rty_dst.pointee.layout.isSized = true ∧
                (rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)⌝ ∗
              alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
              locOwn (GF := GF) γf (.alloc id) pty v_old ∗
              concretizesPoly κ pty v_new mv_src ∗
              ownValNoAddr κ γt pty v_new ∗
              (locOwn (GF := GF) γf (.alloc id) pty v_new -∗ Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self (.Assign dst src) Φ := by
  refine lstmt_assign_loc_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self dst src Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_dst %ty_dst Hsrc
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hsrc
  iintro %mv_src %ty_src ⟨%id, %pty, %ba, %sz₀, %al₀, %rty_dst, %v_old, %v_new,
    ⟨%hp, %hdst, %hteq, %hwide, %hres, %hwf, %hold, %hno, %hbot, %huc, %hsized, %hadt_new⟩,
    #Hinfo, Hown, #Hc, Hna, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty_dst := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v_old, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty_dst, v_old, v_new
  isplitr
  · ipureintro; exact ⟨hdst, hteq, hwide, htr, hresApp, hwf, hold, hno, hbot, huc, hsized, hadt_new⟩
  isplitr; · iexact Hinfo
  isplitr; · iapply HasHolePlace_nil
  iframe Hown
  have h_c_eq : concretizesPoly κ pty v_new mv_src =
      concretizesApp κ (TyApp.ofPoly κ pty) v_new mv_src 64 := rfl
  have h_na_eq : ownValNoAddr κ γt pty v_new =
      (evalTyAppPreds κ (TyApp.ofPoly κ pty)).ownNoAddr γt v_new := rfl
  isplitr; · rw [← h_c_eq]; iexact Hc
  isplitl [Hna]; · rw [← h_na_eq]; iexact Hna
  iintro %v_loc' %hset Hown'
  simp only [setHole_nil, Option.some.injEq] at hset; subst hset
  iapply Hwand $$ Hown'

/-- LLBC-level `Deinit` on a stack hole `hole` in `locOwn γf (.alloc id) pty v_loc`,
    updating `v_old` (either `.bot` or loan-free initialized) to `.bot`. When `v_old ≠ .bot`,
    requires `v_old.hasNoOuterUnsafeCell = true` and `rty'.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true`
    (matching `evalTyAppPreds_ownPlace_iff_ownVal`). -/
theorem lstmt_deinit_loc_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self place
        (fun p' ty' => iprop(∃ id pty v_loc ba sz₀ al₀ hole t' rty' v_old,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.pointee.layout.isSized = true ∧
            (v_old = .bot ∨
              (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
                (rty'.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true)))⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t' p' v_old ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          (∀ v_loc' : LLBCVal,
            ⌜setHole v_loc hole .bot = some v_loc'⌝ -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc' -∗
            Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Deinit place) Φ := by
  unfold LStmtWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hwp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env place).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p', ty'), th1) =>
          iprop(live_place_pts_uninit T pc.env p' (.own 1) ty' ∗
            (live_place_pts_uninit T pc.env p' (.own 1) ty' -∗
              iprop(|={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ th1))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t', %rty', %v_old,
      ⟨%hty, %htr, %hres, %hsized, %hold⟩, #Hinfo, #Hhole, Hown, Hwand⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t' p' v_old $$ Hhole with %hget
    icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t' p' v_old $$ Hhole with %hnd
    icases HasHolePlace_noCycleStubs κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t' p' v_old (tyAppNoCycleStubs_ofPoly κ pty) $$ Hhole with %hnc
    obtain ⟨v_loc', hset⟩ := setHole_some_of_getHole hnd hget .bot
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hold, HcloseCell⟩
    ihave Huninit := ownPlace_to_uninit hFuel hSemWf κ γt htr hnc hres hsized hold $$ Hold
    imodintro
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave Hbot := (evalTyAppPreds_ownPlace_bot κ hres γt p' hsized).mpr $$ Huninit'
    ihave Hcell' := HcloseCell $$ %.bot %v_loc' %hset Hbot
    imod Hreframe $$ %v_loc' Hcell' with ⟨Hf'', Hown'⟩
    imodintro
    iframe Hf'' Hp'
    iapply Hwand $$ %v_loc' %hset Hown'
  iapply (iwp_evalStatement_deinit_uninit_live SpawnOblig TermPost tid self pc.env place
    (fun th1 => iprop(|={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ th1))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hwp)
  iframe HP Hframe Hpool

/-- Root-place (`hole = []`) specialization of `lstmt_deinit_loc_hole`. -/
theorem lstmt_deinit_loc_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self place
        (fun p' ty' => iprop(∃ id pty ba sz₀ al₀ rty v_old,
          ⌜p' = stackPlace id ba ∧
            ty' = rty.ty ∧
            κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.pointee.layout.isSized = true ∧
            (v_old = .bot ∨
              (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
                (rty.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true)))⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v_old ∗
          (locOwn (GF := GF) γf (.alloc id) pty .bot -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Deinit place) Φ := by
  refine lstmt_deinit_loc_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self place Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %ba, %sz₀, %al₀, %rty, %v_old, ⟨%hp, %hty, %hres, %hsized, %hold⟩,
    #Hinfo, Hown, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v_old, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty, v_old
  isplitr; · ipureintro; exact ⟨hty, htr, hresApp, hsized, hold⟩
  isplitr; · iexact Hinfo
  isplitr; · iapply HasHolePlace_nil
  iframe Hown
  iintro %v_loc' %hset Hown'
  simp only [setHole_nil, Option.some.injEq] at hset; subst hset
  iapply Hwand $$ Hown'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem val_valid_enum_variant
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (mv : MrValue) :
    val_valid T pc.env mv (.Enum variants discr_ty disc size align) ⊢@{IProp GF}
      ∃ (d : Int) (data : MrValue), ⌜mv = .Variant d data⌝ := by
  cases mv with
  | Variant d data => iintro _; iexists d, data; ipureintro; rfl
  | Bool _ | Int _ | Ptr _ | Tuple _ | Union _ =>
    unfold val_valid; iintro %hf; cases hf

/-- LLBC-level `GetDiscriminant` reading from a hole `hole` in `locOwn γf (.alloc id) pty v_loc`,
    leaving `locOwn γf (.alloc id) pty v_loc` unchanged and returning the discriminant `(.Int d)`
    together with `concretizesApp κ t_sub v_sub (.Variant d data) 64`. Requires
    `v_sub.hasNoOuterUnsafeCell = true` and `rty_sub.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true`
    (matching `evalTyAppPreds_ownPlace_iff_ownVal`). -/
theorem lval_getDiscriminant_loc
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p_sub ty_sub => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub rty_sub v_sub
            variants discr_ty disc size align,
          ⌜ty_sub = rty_sub.ty ∧
            rty_sub.ty = .Enum variants discr_ty disc size align ∧
            TyApp.TraitRefsWf T pc.env.prog t_sub ∧
            TyApp.resolve? T pc κ t_sub false 64 = .ok rty_sub ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            (rty_sub.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          live_place_inbounds T p_sub size ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          (∀ (d : Int) (data : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v_loc -∗
            concretizesApp κ t_sub v_sub (.Variant d data) 64 -∗
            Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hwp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env placeExpr).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align dq d data,
          ⌜ty = .Enum variants discr_ty disc size align ∧
            ty.Wf T pc.env.prog ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_pts T pc.env p dq (.Variant d data) ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p dq (.Variant d data) ty -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ (.Int d) (.Int discr_ty)))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    iapply wpi_fupd
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %rty_sub, %v_sub,
      %variants, %discr_ty, %disc, %size, %align,
      ⟨%hty, %henum, %htr, %hres, %hwf, %hsz_inb, %haddr_inb, %hend_inb, %hno, %hbot, %huc, %hadt_v⟩,
      #Hinfo, #Hinb, #Hhole, Hown, Hwand⟩
    rcases res with ⟨⟨p_sub, ty_sub⟩, th1⟩; dsimp only at hth hty; subst hth hty
    have hsized : rty_sub.pointee.layout.isSized = true := by
      have hlay := (TyApp.resolve?_wf pc κ htr hres).layout_eq
      rw [henum] at hlay
      unfold Ty.layout? at hlay
      simp only [Option.some.injEq] at hlay
      rw [← hlay]; rfl
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_sub p_sub v_sub $$ Hhole with %hget
    icases HasHolePlace_noCycleStubs κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_sub p_sub v_sub (tyAppNoCycleStubs_ofPoly κ pty) $$ Hhole with %hnc
    have hset_id : setHole v_loc hole v_sub = some v_loc := setHole_getHole_id hget
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p_sub v_sub hno hbot huc hadt_v).mp $$ Hsub with
      ⟨%mv, Hpts, #Hc, Hna⟩
    ihave #Hval := concretizesApp_valid hFuel κ t_sub hres $$ Hc
    icases (val_valid_enum_variant variants discr_ty disc size align mv) $$ [Hval] with
      ⟨%d, %data, %hmv⟩
    · rw [← henum]; iexact Hval
    subst hmv
    imodintro
    iexists variants, discr_ty, disc, size, align, (.own 1), d, data
    isplitr
    · ipureintro; exact ⟨henum, hwf, hsz_inb, haddr_inb, hend_inb⟩
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb
    iintro Hpts'
    isplitr; · ipureintro; rfl
    ihave Hsub' := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p_sub v_sub hno hbot huc hadt_v).mpr $$
      [Hpts' Hna]
    · iexists (.Variant d data)
      isplitl [Hpts']; · iexact Hpts'
      isplitr; · iexact Hc
      · iexact Hna
    ihave Hcell' := HcloseCell $$ %v_sub %v_loc %hset_id Hsub'
    imod Hreframe $$ %v_loc Hcell' with ⟨Hf'', Hown'⟩
    imodintro
    iframe Hf'' Hp'
    iapply Hwand $$ %d %data Hown' Hc
  iapply (iwp_evalValue_getDiscriminant_live SpawnOblig TermPost tid self pc.env placeExpr
    (fun (res : (MrValue × Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hwp)
  iframe HP Hframe Hpool

/-- Root-place (`hole = []`) specialization of `lval_getDiscriminant_loc` building
    `live_place_inbounds` directly from `alloc_info` whenever `size.bytesNat ≤ sz₀.bytesNat`. -/
theorem lval_getDiscriminant_loc_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p_sub ty_sub => iprop(∃ id pty v ba sz₀ al₀ rty_sub
            variants discr_ty disc size align,
          ⌜p_sub = stackPlace id ba ∧
            ty_sub = rty_sub.ty ∧
            rty_sub.ty = .Enum variants discr_ty disc size align ∧
            κ.resolvePoly? pty false 64 = .ok rty_sub ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            size.bytesNat ≤ sz₀.bytesNat ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds ba .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (ba + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            v.hasOuterLoan = false ∧
            v.hasNoBot = true ∧
            v.hasNoOuterUnsafeCell = true ∧
            (rty_sub.pointee.freeze = true ∨ v.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          live_place_inbounds T p_sub size ∗
          locOwn (GF := GF) γf (.alloc id) pty v ∗
          (∀ (d : Int) (data : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v -∗
            concretizesPoly κ pty v (.Variant d data) -∗
            Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  refine lval_getDiscriminant_loc hFuel hSemWf κ γt γf SpawnOblig TermPost tid self placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %ty_sub ⟨%id, %pty, %v, %ba, %sz₀, %al₀, %rty_sub,
    %variants, %discr_ty, %disc, %size, %align,
    ⟨%hp, %hty, %henum, %hres, %hwf, %hle, %hsz_inb, %haddr_inb, %hend_inb, %hno, %hbot, %huc, %hadt_v⟩,
    #Hinfo, _, Hown, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty_sub := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  ihave #Hinb₀ := live_place_inbounds_of_whole_alloc (T := T) (GF := GF) id .Stack ba sz₀ al₀ $$ Hinfo
  have hfit : Size.ZERO.raw + size.raw ≤ sz₀.raw := by
    simpa only [Size.bytesNat, Size.ZERO, Nat.zero_add] using hle
  ihave #Hinb := live_place_inbounds_offset (T := T) (GF := GF)
    ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩ sz₀ Size.ZERO size hfit $$ Hinb₀
  have hpo : placeOffset ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩ Size.ZERO = stackPlace id ba :=
    placeOffset_zero ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩ rfl
  iexists id, pty, v, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty_sub, v,
    variants, discr_ty, disc, size, align
  isplitr
  · ipureintro; exact ⟨hty, henum, htr, hresApp, hwf, hsz_inb, haddr_inb, hend_inb, hno, hbot, huc, hadt_v⟩
  isplitr; · iexact Hinfo
  isplitr; · rw [← hpo]; iexact Hinb
  isplitr; · iapply HasHolePlace_nil
  iframe Hown
  iintro %d %data Hown' #Hc
  iapply Hwand $$ %d %data Hown' [Hc]
  unfold concretizesPoly; iexact Hc

/-- General accessor-based `GetDiscriminant` rule over a shared place
    `(evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh`, allowing `match &opt { ... }` even when
    enum payloads are non-`Copy` (e.g. `Option<Box<T>>` or `Option<&mut T>`). -/
theorem lval_getDiscriminant_shr_acc
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p_sub ty_sub => iprop(∃ (q : Qp) (t_sub : TyApp) (rty_sub : ResolvedTy) (v_sh : LLBCVal)
            (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator)
            (size : Size) (align : Align),
          ⌜ty_sub = rty_sub.ty ∧
            rty_sub.ty = .Enum variants discr_ty disc size align ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_inbounds T p_sub size ∗
          (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
          ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
            ∃ (dq : DFrac) (mv : MrValue),
              live_place_pts T pc.env p_sub dq mv rty_sub.ty ∗
              (∀ (d : Int) (data : MrValue),
                ⌜mv = .Variant d data⌝ -∗
                live_place_pts T pc.env p_sub dq (.Variant d data) rty_sub.ty -∗
                (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
                ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
                  Φ (.Int d) (.Int discr_ty))))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  refine lval_getDiscriminant_live κ γt γf SpawnOblig TermPost tid self placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %ty_sub ⟨%q, %t_sub, %rty_sub, %v_sh, %variants, %discr_ty, %disc, %size, %align,
    ⟨%hty, %henum, %hwf, %hsz_inb, %haddr_inb, %hend_inb⟩, #Hinb, Hshr, Hacc⟩
  subst hty
  icases Hacc $$ Hshr with ⟨%dq, %mv, Hpts, Hclose⟩
  icases live_place_pts_extract_valid pc.env p_sub dq mv rty_sub.ty $$ Hpts with ⟨Hpts, #Hval⟩
  icases (val_valid_enum_variant variants discr_ty disc size align mv) $$ [Hval] with
    ⟨%d, %data, %hmv⟩
  · rw [← henum]; iexact Hval
  subst hmv
  iexists variants, discr_ty, disc, size, align, dq, d, data
  isplitr; · ipureintro; exact ⟨henum, hwf, hsz_inb, haddr_inb, hend_inb⟩
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Hinb
  iintro Hpts'
  icases Hclose $$ %d %data [] Hpts' with ⟨Hshr', Hwand⟩
  · ipureintro; rfl
  iapply Hwand $$ Hshr'

/-- General accessor-based `GetDiscriminant` rule through a shared loan token
    `(ℓ ↦addr p_sub) ∗ loanShrAppTok κ γt q ℓ t_sub v_sh`. -/
theorem lval_getDiscriminant_loanShr_acc
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p_sub ty_sub => iprop(∃ (q : Qp) (ℓ : Loan) (t_sub : TyApp) (rty_sub : ResolvedTy)
            (v_sh : LLBCVal) (variants : SpecMap Int Variant) (discr_ty : IntType)
            (disc : Discriminator) (size : Size) (align : Align),
          ⌜ty_sub = rty_sub.ty ∧
            rty_sub.ty = .Enum variants discr_ty disc size align ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          (ℓ ↦addr p_sub) ∗
          live_place_inbounds T p_sub size ∗
          loanShrAppTok κ γt q ℓ t_sub v_sh ∗
          ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
            ∃ (dq : DFrac) (mv : MrValue),
              live_place_pts T pc.env p_sub dq mv rty_sub.ty ∗
              (∀ (d : Int) (data : MrValue),
                ⌜mv = .Variant d data⌝ -∗
                live_place_pts T pc.env p_sub dq (.Variant d data) rty_sub.ty -∗
                (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
                (loanShrAppTok κ γt q ℓ t_sub v_sh -∗
                  Φ (.Int d) (.Int discr_ty))))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  refine lval_getDiscriminant_shr_acc κ γt γf SpawnOblig TermPost tid self placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %ty_sub ⟨%q, %ℓ, %t_sub, %rty_sub, %v_sh, %variants, %discr_ty, %disc, %size, %align,
    %hpure, #Haddr, #Hinb, Htok, Hacc⟩
  unfold loanShrAppTok
  icases Htok with ⟨%p'', #Haddr'', Hshr⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr'' with %hp_eq
  subst hp_eq
  iexists q, t_sub, rty_sub, v_sh, variants, discr_ty, disc, size, align
  isplitr; · ipureintro; exact hpure
  isplitr; · iexact Hinb
  iframe Hshr
  iintro Hshr'
  icases Hacc $$ Hshr' with ⟨%dq, %mv, Hpts, Hclose⟩
  iexists dq, mv
  isplitl [Hpts]; · iexact Hpts
  iintro %d %data %hmv Hpts'
  icases Hclose $$ %d %data %hmv Hpts' with ⟨Hshr'', Hwand⟩
  isplitl [Hshr'']; · iexact Hshr''
  iintro Hshr'''
  iapply Hwand $$ [Hshr''']
  iexists p_sub; iframe Haddr Hshr'''

/-- `IsShrCopyApp` `GetDiscriminant` rule over a shared place
    `(evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh`, returning `concretizesApp` and `ownNoAddr`. -/
theorem lval_getDiscriminant_shr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p_sub ty_sub => iprop(∃ (q : Qp) (t_sub : TyApp) (rty_sub : ResolvedTy) (v_sh : LLBCVal)
            (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator)
            (size : Size) (align : Align),
          ⌜ty_sub = rty_sub.ty ∧
            rty_sub.ty = .Enum variants discr_ty disc size align ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            IsShrCopyApp κ t_sub rty_sub ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_inbounds T p_sub size ∗
          (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
          (∀ (d : Int) (data : MrValue),
            (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
            concretizesApp κ t_sub v_sh (.Variant d data) 64 -∗
            (evalTyAppPreds κ t_sub).ownNoAddr γt v_sh -∗
            Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  refine lval_getDiscriminant_shr_acc κ γt γf SpawnOblig TermPost tid self placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %ty_sub ⟨%q, %t_sub, %rty_sub, %v_sh, %variants, %discr_ty, %disc, %size, %align,
    ⟨%hty, %henum, %hwf, %hShr, %hsz_inb, %haddr_inb, %hend_inb⟩, #Hinb, Hshr, Hwand⟩
  iexists q, t_sub, rty_sub, v_sh, variants, discr_ty, disc, size, align
  isplitr; · ipureintro; exact ⟨hty, henum, hwf, hsz_inb, haddr_inb, hend_inb⟩
  isplitr; · iexact Hinb
  iframe Hshr
  iintro Hshr'
  icases hShr γt q p_sub v_sh $$ Hshr' with ⟨%mv, Hpts, Hclose, #Hc, Hna⟩
  iexists (.own q), mv
  isplitl [Hpts]; · iexact Hpts
  iintro %d %data %hmv Hpts'
  subst hmv
  isplitl [Hpts' Hclose]; · iapply Hclose $$ Hpts'
  iintro Hshr''
  iapply Hwand $$ %d %data Hshr'' Hc Hna

/-- `IsShrCopyApp` `GetDiscriminant` rule through a shared loan token
    `(ℓ ↦addr p_sub) ∗ loanShrAppTok κ γt q ℓ t_sub v_sh`, returning `loanShrAppTok`,
    `concretizesApp`, and `ownNoAddr`. -/
theorem lval_getDiscriminant_loanShr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p_sub ty_sub => iprop(∃ (q : Qp) (ℓ : Loan) (t_sub : TyApp) (rty_sub : ResolvedTy)
            (v_sh : LLBCVal) (variants : SpecMap Int Variant) (discr_ty : IntType)
            (disc : Discriminator) (size : Size) (align : Align),
          ⌜ty_sub = rty_sub.ty ∧
            rty_sub.ty = .Enum variants discr_ty disc size align ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            IsShrCopyApp κ t_sub rty_sub ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          (ℓ ↦addr p_sub) ∗
          live_place_inbounds T p_sub size ∗
          loanShrAppTok κ γt q ℓ t_sub v_sh ∗
          (∀ (d : Int) (data : MrValue),
            loanShrAppTok κ γt q ℓ t_sub v_sh -∗
            concretizesApp κ t_sub v_sh (.Variant d data) 64 -∗
            (evalTyAppPreds κ t_sub).ownNoAddr γt v_sh -∗
            Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  refine lval_getDiscriminant_loanShr_acc κ γt γf SpawnOblig TermPost tid self placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %ty_sub ⟨%q, %ℓ, %t_sub, %rty_sub, %v_sh, %variants, %discr_ty, %disc, %size, %align,
    ⟨%hty, %henum, %hwf, %hShr, %hsz_inb, %haddr_inb, %hend_inb⟩, #Haddr, #Hinb, Htok, Hwand⟩
  iexists q, ℓ, t_sub, rty_sub, v_sh, variants, discr_ty, disc, size, align
  isplitr; · ipureintro; exact ⟨hty, henum, hwf, hsz_inb, haddr_inb, hend_inb⟩
  isplitr; · iexact Haddr
  isplitr; · iexact Hinb
  iframe Htok
  iintro Hshr
  icases hShr γt q p_sub v_sh $$ Hshr with ⟨%mv, Hpts, Hclose, #Hc, Hna⟩
  iexists (.own q), mv
  isplitl [Hpts]; · iexact Hpts
  iintro %d %data %hmv Hpts'
  subst hmv
  isplitl [Hpts' Hclose]; · iapply Hclose $$ Hpts'
  iintro Htok'
  iapply Hwand $$ %d %data Htok' Hc Hna

end StmtAndDiscriminant

end LLBC
