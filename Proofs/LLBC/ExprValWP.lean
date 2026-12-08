/-
  LLBC Expression & Statement Value-Level Weakest Preconditions (`LLBC/ExprValWP.lean`).

  Wave 3B Part 1: LLBC-level symbolic execution over `locOwn` / `ownValPlace` / `shrPlace` /
  `loanShrAppTok` / `LLBCVal`:
  - Section 2: `Move` & `Copy` rules (`lval_move_*`, `lval_copy_*`, primitive corollaries).
  - Section 3: Fresh-place borrowing (`lval_addrOf_shr_fresh*`, `lval_addrOf_reserved_fresh*`).
  - Section 4: `Assign`, `Deinit`, & `GetDiscriminant` over `locOwn`.
  - Section 5: Polymorphic `ConstInst` & `ValueInst` wrappers.
-/
import Proofs.LLBC.ValCopy
import Proofs.LLBC.Reorg
import Proofs.LLBC.StmtWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC.IrisExt

/-! ## Section 2: LLBC-Level `Move` & `Copy` Rules (`LValWP` over `locOwn`, `shrPlace`, `loanShrAppTok`) -/

section MoveAndCopy

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Generic core helper for `LValWP ... (.Load source)` focused on a hole inside a stack
    location `locOwn γf (.alloc id) pty v`, allowing a post-load transition to any hole value `u`
    (`v' := setHole v hole u`). -/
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
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗ D) }})⌝ ∗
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
      ⟨%hty, %htr, %hres, %hwf, %hno, %hbot, %huc, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hstep⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p' v_sub hno hbot huc).mp $$ Hsub with
      ⟨%mv, Hpts, #Hc, Hna⟩
    imodintro
    let D' : IProp GF := iprop(
      (concretizesApp κ t' v_sub mv 64 ∗ D) ∗
      (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) ∗
      (∀ v', locCells κ γt (.alloc id) ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') ∗
      NaPool γt F₂ ∗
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
      isplitl [HD]
      · isplitr
        · iexact Hc
        · iexact HD
      · iframe Hna HcloseCell Hreframe Hp' Hstep
    iintro ⟨Hpts', ⟨⟨#Hc', HD'⟩, Hna', HcloseCell', Hreframe', Hp'', Hstep'⟩⟩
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
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗ D) }})⌝ ∗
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
    ⟨%hty, %htr, %hres, %hwf, %hno, %hbot, %huc, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hwand⟩
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub $$ Hhole with %hnd
  obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget .bot
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, D
  isplitr; · ipureintro; exact ⟨hty, htr, hres, hwf, hno, hbot, huc, hDeref⟩
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown HD
  iintro %mv Hna Hpts #Hc HD'
  iexists .bot, v'
  isplitr; · ipureintro; exact hset
  isplitl [Hpts]
  · iapply (evalTyAppPreds_ownPlace_bot κ hres γt p').mpr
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
            (∀ mv, iprop(concretizesPoly κ pty v mv ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesPoly κ pty v mv ∗ D) }})⌝ ∗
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
    ⟨%hp, %hty, %hres, %hwf, %hno, %hbot, %huc, %hDeref⟩, #Hinfo, Hown, HD, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty, v, D
  isplitr
  · ipureintro
    refine ⟨hty, htr, hresApp, hwf, hno, hbot, huc, ?_⟩
    intro mv; simpa only [concretizesPoly] using hDeref mv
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
            v_sub.hasNoOuterUnsafeCell = true⌝ ∗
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
    ⟨%hty, %htr, %hres, %hwf, %hnsp, %hno, %hbot, %huc⟩, #Hinfo, #Hhole, Hown, Hwand⟩
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hty, htr, hres, hwf, hno, hbot, huc, ?_⟩
    intro mv
    iintro ⟨#Hc, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ t' hres $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty'.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1; isplitl []
    · iexact Hc
    · iexact H2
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
            v.hasNoOuterUnsafeCell = true⌝ ∗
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
    ⟨%hp, %hty, %hres, %hwf, %hnsp, %hno, %hbot, %huc⟩, #Hinfo, Hown, Hwand⟩
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, rty, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hp, hty, hres, hwf, hno, hbot, huc, ?_⟩
    intro mv
    unfold concretizesPoly
    iintro ⟨#Hc, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ (TyApp.ofPoly κ pty) hresApp $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1; isplitl []
    · iexact Hc
    · iexact H2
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
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗ D) }})⌝ ∗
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
    ⟨%hty, %htr, %hres, %hwf, %hCopy, %hno, %hbot, %huc, %hDeref⟩, #Hinfo, #Hhole, Hown, HD, Hwand⟩
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub $$ Hhole with %hget
  have hset_id : setHole v hole v_sub = some v := setHole_getHole_id hget
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, D
  isplitr; · ipureintro; exact ⟨hty, htr, hres, hwf, hno, hbot, huc, hDeref⟩
  isplitr; · iexact Hinfo
  isplitr; · iexact Hhole
  iframe Hown HD
  iintro %mv Hna Hpts #Hc HD'
  icases hCopy γt v_sub $$ Hna with ⟨Hna1, Hna2⟩
  ihave HownSub := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p' v_sub hno hbot huc).mpr $$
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
            (∀ mv, iprop(concretizesPoly κ pty v mv ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesPoly κ pty v mv ∗ D) }})⌝ ∗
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
    ⟨%hp, %hty, %hres, %hwf, %hCopy, %hno, %hbot, %huc, %hDeref⟩, #Hinfo, Hown, HD, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty, v, D
  isplitr
  · ipureintro
    refine ⟨hty, htr, hresApp, hwf, hCopy, hno, hbot, huc, ?_⟩
    intro mv; simpa only [concretizesPoly] using hDeref mv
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
            v_sub.hasNoOuterUnsafeCell = true⌝ ∗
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
    ⟨%hty, %htr, %hres, %hwf, %hnsp, %hCopy, %hno, %hbot, %huc⟩, #Hinfo, #Hhole, Hown, Hwand⟩
  iexists id, pty, v, ba, sz₀, al₀, hole, t', rty', v_sub, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hty, htr, hres, hwf, hCopy, hno, hbot, huc, ?_⟩
    intro mv
    iintro ⟨#Hc, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ t' hres $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty'.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1; isplitl []
    · iexact Hc
    · iexact H2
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
            v.hasNoOuterUnsafeCell = true⌝ ∗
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
    ⟨%hp, %hty, %hres, %hwf, %hnsp, %hCopy, %hno, %hbot, %huc⟩, #Hinfo, Hown, Hwand⟩
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v, ba, sz₀, al₀, rty, iprop(emp)
  isplitr
  · ipureintro
    refine ⟨hp, hty, hres, hwf, hCopy, hno, hbot, huc, ?_⟩
    intro mv
    unfold concretizesPoly
    iintro ⟨#Hc, H1⟩
    ihave #Hval := concretizesApp_valid hFuel κ (TyApp.ofPoly κ pty) hresApp $$ Hc
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) pc.env mv rty.ty hnsp $$ Hval
    iapply wpi_wand $$ Hcd
    iintro %u H2; cases u; iclear H1; isplitl []
    · iexact Hc
    · iexact H2
  isplitr; · iexact Hinfo
  iframe Hown
  isplitr; · itrivial
  iintro %mv Hown' #Hc Hna _
  iapply Hwand $$ Hown' Hc Hna

/-- LLBC-level **copy through a shared place** (`(evalTyAppPreds κ t').shrPlace γt q p' v_sh`),
    leaving `shrPlace` intact and yielding `concretizesApp ∗ ownNoAddr`. -/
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
            (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗ D) }})⌝ ∗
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
  refine lval_load_live κ γt γf SpawnOblig TermPost tid self source Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%q, %t', %rty', %v_sh, %D, ⟨%hty, %hwf, %hShr, %hDeref⟩, Hshr, HD, Hwand⟩
  subst hty
  icases hShr γt q p' v_sh $$ Hshr with ⟨%mv, Hpts, Hclose, #Hc, Hna⟩
  let D' : IProp GF := iprop(
    (concretizesApp κ t' v_sh mv 64 ∗ D) ∗
    (live_place_pts T pc.env p' (.own q) mv rty'.ty -∗ (evalTyAppPreds κ t').shrPlace γt q p' v_sh) ∗
    (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗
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
  isplitl [HD Hclose Hna Hwand]
  · dsimp only [D']
    isplitl [HD]
    · isplitr
      · iexact Hc
      · iexact HD
    · iframe Hclose Hna Hwand
  · iintro ⟨Hpts', ⟨⟨#Hc', HD'⟩, Hclose', Hna', Hwand'⟩⟩
    ihave Hshr' := Hclose' $$ Hpts'
    iapply Hwand' $$ Hshr' Hc' Hna' HD'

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
            (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗ D) }})⌝ ∗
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

/-- Pure primitive & `&T` corollary of `lval_copy_hole` using `isCopyApp_prim` directly
    (zero `BundleFuelStable`/`CopyApp` boilerplate for primitive types). -/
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
            (∀ mv, iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sub mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sub mv 64 ∗ D) }})⌝ ∗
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
  iexists id, pty, v, ba, sz₀, al₀, hole, (.poly tid' tyApps' cArgs' trArgs'), rty', v_sub, D
  isplitr; · ipureintro; exact ⟨hty, htr, hres, hwf, isCopyApp_prim κ hgp hprim, hno, hbot, huc, hDeref⟩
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
            (∀ mv, iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sh mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ (.poly tid' tyApps' cArgs' trArgs') v_sh mv 64 ∗ D) }})⌝ ∗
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

end MoveAndCopy

/-! ## Section 3: LLBC-Level Fresh-Place Borrowing (`&T` and Reserved `&mut T`) -/

section FreshBorrow

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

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
  unfold concretizesApp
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
  rw [evalTyAppPreds_ownNoAddr]; unfold evalOwnNoAddr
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
  unfold concretizesApp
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
  rw [evalTyAppPreds_ownNoAddr]; unfold evalOwnNoAddr
  rw [hres, hrl, htrs, hgp]; dsimp only
  itrivial

/-- Flagship LLBC fresh shared-borrow creation (`&target` with cofinite loan avoidance):
    reorganizes `locOwn` at hole `hole` from `v_sub` (with `hasNoLoans = true`, `hasNoBot = true`,
    `ShareableApp κ t_sub`) to `.loanShr ℓ v_sh` (`ℓ ∉ L`, `ShareRel v_sub v_sh`), returns
    `loanShrAppTok κ γt 1 ℓ t_sub v_sh`, and produces `concretizesApp` & `ownNoAddr` for `&T`
    at `.borrowShr ℓ`. -/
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
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_safe κ γt γf SpawnOblig TermPost tid self target (.Ref .Immutable pointee) pointee rfl Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_lupd_r κ γt γf SpawnOblig NoErrPost tid) $$ H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign, %dq,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh,
      %hShare, %hno, %hbot, %hgp, %hres, %hrty⟩,
    #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  ihave Hreorg := reorg_create_shr_loan_cofinite κ hShareWf γt γf (E := E) (F := F₂) L
    hShare hno hbot $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [Hpi Hwand] Hreorg
  iintro ⟨%ℓ, %v_sh, %v', %hmetaLoan, #Haddr, Hown', Htok⟩
  ihave #Hval := ptr_valid_of_safe_facts p_sub (.Ref .Immutable pointee) pointee pSize pAlign rfl
    hinb hmeta hpsz hpal hsz_inb hnz hal_ok hinh
  ihave #Hc := concretizesApp_borrowShr κ hgp hres $$ Haddr []
  · rw [hrty]; iexact Hval
  ihave Hna := ownNoAddr_borrowShr κ γt ℓ hgp hres
  iexists pSize, pAlign, dq
  isplitr [Hown' Htok Hna Hpi Hwand]
  · ipureintro; exact ⟨hne, hinb, hmeta, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hwand $$ %ℓ %v_sh %v' %hmetaLoan Haddr Hown' Htok Hc Hna Hpi'

/-- Unconstrained fresh-loan variant of `lval_addrOf_shr_fresh_cofinite`. -/
theorem lval_addrOf_shr_fresh
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_shr_fresh_cofinite hShareWf κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign, %dq,
    %hpure, #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign, dq
  isplitr [Hown Hpi Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hpi Hwand]; · iexact Hinfo
  isplitr [Hown Hpi Hwand]; · iexact Hhole
  iframe Hown Hpi
  iintro %ℓ %v_sh %v' ⟨_, %hrel, %hset⟩ Haddr Hown' Htok Hc Hna Hpi'
  iapply Hwand $$ %ℓ %v_sh %v' %⟨hrel, hset⟩ Haddr Hown' Htok Hc Hna Hpi'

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
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt q₁ ℓ t_sub v_sh -∗
            loanShrAppTok κ γt q₂ ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_shr_fresh_cofinite hShareWf κ γt γf SpawnOblig TermPost tid self target pointee L Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign, %dq,
    %hpure, #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign, dq
  isplitr [Hown Hpi Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hpi Hwand]; · iexact Hinfo
  isplitr [Hown Hpi Hwand]; · iexact Hhole
  iframe Hown Hpi
  iintro %ℓ %v_sh %v' %hmeta #Haddr Hown' Htok Hc Hna Hpi'
  irevert Htok; rw [← hq]; iintro Htok
  icases (loanShrAppTok_split κ hSemWf γt q₁ q₂ ℓ t_sub v_sh).mp $$ Htok with ⟨Hq1, Hq2⟩
  iapply Hwand $$ %ℓ %v_sh %v' %hmeta Haddr Hown' Hq1 Hq2 Hc Hna Hpi'

/-- LLBC fresh reserved mutable-borrow creation (`&mut target` with cofinite loan avoidance):
    creates `.loanMut ℓ` (`ℓ ∉ L`) at `hole` in `locOwn`, returns `(ℓ ↦addr p_sub)` and
    `loanMutAppTok κ γt ℓ t_sub v_sub`, and produces `concretizesApp` & `ownNoAddr` for `&mut T`
    at `.borrowRes ℓ`. -/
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
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜ℓ ∉ L ∧ setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_mut_borrow_cofinite κ γt γf SpawnOblig TermPost tid self target pointee L Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign, %dq,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh, %hgp, %hres, %hrty⟩,
    #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub, pSize, pAlign, dq
  isplitr [Hown Hpi Hwand]
  · ipureintro; exact ⟨hne, hinb, hmeta, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh⟩
  isplitr [Hown Hpi Hwand]; · iexact Hinfo
  isplitr [Hown Hpi Hwand]; · iexact Hhole
  iframe Hown Hpi
  iintro %ℓ %v_loan %hmetaLoan #Haddr Hown' Htok Hpi'
  ihave #Hval := ptr_valid_of_safe_facts p_sub (.Ref .Mutable pointee) pointee pSize pAlign rfl
    hinb hmeta hpsz hpal hsz_inb hnz hal_ok hinh
  ihave #Hc := concretizesApp_borrowRes κ hgp hres $$ Haddr []
  · rw [hrty]; iexact Hval
  ihave Hna := ownNoAddr_borrowRes κ γt ℓ hgp hres
  iapply Hwand $$ %ℓ %v_loan %hmetaLoan Haddr Hown' Htok Hc Hna Hpi'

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
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_reserved_fresh_cofinite κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub,
    %refId, %tyApps, %cArgs, %trArgs, %inner, %rtyRef, %pSize, %pAlign, %dq,
    %hpure, #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub,
    refId, tyApps, cArgs, trArgs, inner, rtyRef, pSize, pAlign, dq
  isplitr [Hown Hpi Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hpi Hwand]; · iexact Hinfo
  isplitr [Hown Hpi Hwand]; · iexact Hhole
  iframe Hown Hpi
  iintro %ℓ %v_loan ⟨_, %hset⟩ Haddr Hown' Htok Hc Hna Hpi'
  iapply Hwand $$ %ℓ %v_loan %hset Haddr Hown' Htok Hc Hna Hpi'

end FreshBorrow

/-! ## Section 4: LLBC-Level `Assign`, `Deinit`, & `GetDiscriminant` over `locOwn` -/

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
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hold : v_old = .bot ∨
      (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true)) :
    (evalTyAppPreds κ t).ownPlace γt p v_old ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  rcases hold with rfl | ⟨hno, hbot, huc⟩
  · exact (evalTyAppPreds_ownPlace_bot κ hres γt p).mp
  · iintro Hown
    icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p v_old hno hbot huc).mp $$
      Hown with ⟨%mv, Hpts, _, _⟩
    iapply live_place_pts_to_uninit
    iexact Hpts

/-- Uninitialized (`v_old = .bot`) LLBC-level assignment `dst = src` updating a hole in
    `locOwn γf (.alloc id) pty v_loc` without requiring `BundleFuelStable` or `SemCtxOwnValWf`. -/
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
                v_new.hasNoOuterUnsafeCell = true⌝ ∗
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
      ⟨%hdst, %hteq, %hwide, %htr, %hres, %hwf, %hno, %hbot, %huc⟩,
      #Hinfo, #Hhole, Hown, #Hc, Hna, Hwand⟩
    rcases res2 with ⟨⟨mv_src, ty_src⟩, th2⟩; dsimp only at hth2; subst hth2 hdst
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst .bot $$ Hhole with %hget
    icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst .bot $$ Hhole with %hnd
    obtain ⟨v_loc', hset⟩ := setHole_some_of_getHole hnd hget v_new
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf2 with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hbot, HcloseCell⟩
    ihave Huninit := (evalTyAppPreds_ownPlace_bot κ hres γt p_dst).mp $$ Hbot
    ihave #Hvalid := concretizesApp_valid hFuel κ t_dst hres $$ Hc
    imodintro
    isplitr; · ipureintro; exact ⟨hteq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitr; · iexact Hvalid
    iintro Hpts
    ihave HownNew := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p_dst v_new
      hno hbot huc).mpr $$ [Hpts Hna]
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
    value) to `v_new`. -/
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
                  (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true)) ∧
                v_new.hasOuterLoan = false ∧
                v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true⌝ ∗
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
      ⟨%hdst, %hteq, %hwide, %htr, %hres, %hwf, %hold, %hno, %hbot, %huc⟩,
      #Hinfo, #Hhole, Hown, #Hc, Hna, Hwand⟩
    rcases res2 with ⟨⟨mv_src, ty_src⟩, th2⟩; dsimp only at hth2; subst hth2 hdst
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst v_old $$ Hhole with %hget
    icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_dst p_dst v_old $$ Hhole with %hnd
    obtain ⟨v_loc', hset⟩ := setHole_some_of_getHole hnd hget v_new
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf2 with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hold, HcloseCell⟩
    ihave Huninit := ownPlace_to_uninit hFuel hSemWf κ γt htr hres hold $$ Hold
    ihave #Hvalid := concretizesApp_valid hFuel κ t_dst hres $$ Hc
    imodintro
    isplitr; · ipureintro; exact ⟨hteq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitr; · iexact Hvalid
    iintro Hpts
    ihave HownNew := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p_dst v_new
      hno hbot huc).mpr $$ [Hpts Hna]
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
                  (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true)) ∧
                v_new.hasOuterLoan = false ∧
                v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true⌝ ∗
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
    ⟨%hp, %hdst, %hteq, %hwide, %hres, %hwf, %hold, %hno, %hbot, %huc⟩,
    #Hinfo, Hown, #Hc, Hna, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty_dst := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v_old, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty_dst, v_old, v_new
  isplitr
  · ipureintro; exact ⟨hdst, hteq, hwide, htr, hresApp, hwf, hold, hno, hbot, huc⟩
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
    updating `v_old` (either `.bot` or loan-free initialized) to `.bot`. -/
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
            (v_old = .bot ∨
              (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true))⌝ ∗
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
      ⟨%hty, %htr, %hres, %hold⟩, #Hinfo, #Hhole, Hown, Hwand⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty; subst hth hty
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t' p' v_old $$ Hhole with %hget
    icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t' p' v_old $$ Hhole with %hnd
    obtain ⟨v_loc', hset⟩ := setHole_some_of_getHole hnd hget .bot
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hold, HcloseCell⟩
    ihave Huninit := ownPlace_to_uninit hFuel hSemWf κ γt htr hres hold $$ Hold
    imodintro
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave Hbot := (evalTyAppPreds_ownPlace_bot κ hres γt p').mpr $$ Huninit'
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
            (v_old = .bot ∨
              (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true))⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          locOwn (GF := GF) γf (.alloc id) pty v_old ∗
          (locOwn (GF := GF) γf (.alloc id) pty .bot -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Deinit place) Φ := by
  refine lstmt_deinit_loc_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self place Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p' %ty' ⟨%id, %pty, %ba, %sz₀, %al₀, %rty, %v_old, ⟨%hp, %hty, %hres, %hold⟩,
    #Hinfo, Hown, Hwand⟩
  subst hp
  have htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly κ pty) :=
    TyApp.traitRefsWf_ofPoly κ pty
  have hresApp : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .ok rty := by
    rw [TyApp.resolve?_ofPoly pc κ pty false 64]; exact hres
  iexists id, pty, v_old, ba, sz₀, al₀, ([] : ValHole), (TyApp.ofPoly κ pty), rty, v_old
  isplitr; · ipureintro; exact ⟨hty, htr, hresApp, hold⟩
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
    together with `concretizesApp κ t_sub v_sub (.Variant d data) 64`. -/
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
            v_sub.hasNoOuterUnsafeCell = true⌝ ∗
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
      ⟨%hty, %henum, %htr, %hres, %hwf, %hsz_inb, %haddr_inb, %hend_inb, %hno, %hbot, %huc⟩,
      #Hinfo, #Hinb, #Hhole, Hown, Hwand⟩
    rcases res with ⟨⟨p_sub, ty_sub⟩, th1⟩; dsimp only at hth hty; subst hth hty
    icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
      t_sub p_sub v_sub $$ Hhole with %hget
    have hset_id : setHole v_loc hole v_sub = some v_loc := setHole_getHole_id hget
    imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v_loc $$ Hown Hf' with ⟨Hcell, Hreframe⟩
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hsub, HcloseCell⟩
    icases (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p_sub v_sub hno hbot huc).mp $$ Hsub with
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
    ihave Hsub' := (evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hres γt p_sub v_sub hno hbot huc).mpr $$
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
            v.hasNoOuterUnsafeCell = true⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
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
    ⟨%hp, %hty, %henum, %hres, %hwf, %hle, %hsz_inb, %haddr_inb, %hend_inb, %hno, %hbot, %huc⟩,
    #Hinfo, Hown, Hwand⟩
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
  · ipureintro; exact ⟨hty, henum, htr, hresApp, hwf, hsz_inb, haddr_inb, hend_inb, hno, hbot, huc⟩
  isplitr; · iexact Hinfo
  isplitr; · rw [← hpo]; iexact Hinb
  isplitr; · iapply HasHolePlace_nil
  iframe Hown
  iintro %d %data Hown' #Hc
  iapply Hwand $$ %d %data Hown' [Hc]
  unfold concretizesPoly; iexact Hc

end StmtAndDiscriminant

/-! ## Section 5: Polymorphic `ConstInst`, `ValueInst`, & `ValueListInst` Wrappers -/

section PolyConstAndValueWrappers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### 5.1 `ConstInst` Wrappers -/

theorem lval_constInst_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {b : Bool} {ty : Ty} {mvExpr : ValueExpr}
    (hinst : mvExpr = .Constant (.Bool b) .Bool)
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.Bool b) ty mvExpr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Bool b ∧ mty = .Bool⌝)) := by
  subst hinst
  exact lval_const_bool κ γt γf SpawnOblig TermPost tid self b .Bool

theorem lval_constInst_intPlain (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {v : Int} {it : IntType} {ty : Ty} {mvExpr : ValueExpr}
    (hnp : ∀ t p, ty ≠ .PatternedPrim t p)
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.Int v it) ty (.Constant (.Int v) ty))
    (hinst : mvExpr = .Constant (.Int v) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int v ∧ mty = ty⌝)) := by
  let _ := hnp; subst hinst
  exact lval_const_int κ γt γf SpawnOblig TermPost tid self v ty

theorem lval_constInst_intPatterned (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {v : Int} {it innerTy : IntType} {niches : SpecList (Int × Int)} {al : Align}
    {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.Int v it)
      (.PatternedPrim (.Int innerTy) (.PatternedInt niches))
      (.UnOp (.Cast (.Transmute (.PatternedPrim (.Int innerTy) (.PatternedInt niches))))
        (.Constant (.Int v) (.Int innerTy))))
    (hinst : mvExpr =
      .UnOp (.Cast (.Transmute (.PatternedPrim (.Int innerTy) (.PatternedInt niches))))
        (.Constant (.Int v) (.Int innerTy)))
    (hal : innerTy.align T = .ret al)
    (hrep : innerTy.canRepresent v = true)
    (hniche : niches.any (fun (s, e) => s ≤ v && v < e) = false) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty =>
          iprop(⌜mv = .Int v ∧ mty = .PatternedPrim (.Int innerTy) (.PatternedInt niches)⌝)) := by
  subst hinst
  refine lval_cast_transmute_int_to_patterned κ γt γf SpawnOblig TermPost tid self innerTy niches
    (.Constant (.Int v) (.Int innerTy)) _ _ ?_
  iintro _
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mv mty => iprop(⌜mv = .Int v ∧ mty = .Int innerTy⌝)))
  · iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists v, al
    isplitr; · ipureintro; exact ⟨hmv, hmty, hal, hrep, hniche⟩
    ipureintro; exact ⟨rfl, rfl⟩
  · iapply (lval_const_int κ γt γf SpawnOblig NoErrPost tid self v (.Int innerTy))
    itrivial

theorem lval_constInst_varBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {vid : Nat} {n : Int} {mvExpr : ValueExpr}
    (hget : env.constArgs[vid]? = some n)
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.Var 0 vid) .Bool
      (.Constant (.Bool (n != 0)) .Bool))
    (hinst : mvExpr = .Constant (.Bool (n != 0)) .Bool) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Bool (n != 0) ∧ mty = .Bool⌝)) := by
  let _ := hget; subst hinst
  exact lval_const_bool κ γt γf SpawnOblig TermPost tid self (n != 0) .Bool

theorem lval_constInst_varNonBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {vid : Nat} {n : Int} {ty : Ty} {mvExpr : ValueExpr}
    (hne : ty ≠ .Bool) (hnp : ∀ t p, ty ≠ .PatternedPrim t p) (hget : env.constArgs[vid]? = some n)
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.Var 0 vid) ty (.Constant (.Int n) ty))
    (hinst : mvExpr = .Constant (.Int n) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int n ∧ mty = ty⌝)) := by
  let _ := hne; let _ := hnp; let _ := hget; subst hinst
  exact lval_const_int κ γt γf SpawnOblig TermPost tid self n ty

theorem lval_constInst_varPatterned (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {vid : Nat} {n : Int} {innerTy : IntType} {niches : SpecList (Int × Int)} {al : Align}
    {mvExpr : ValueExpr}
    (hget : env.constArgs[vid]? = some n)
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.Var 0 vid)
      (.PatternedPrim (.Int innerTy) (.PatternedInt niches))
      (.UnOp (.Cast (.Transmute (.PatternedPrim (.Int innerTy) (.PatternedInt niches))))
        (.Constant (.Int n) (.Int innerTy))))
    (hinst : mvExpr =
      .UnOp (.Cast (.Transmute (.PatternedPrim (.Int innerTy) (.PatternedInt niches))))
        (.Constant (.Int n) (.Int innerTy)))
    (hal : innerTy.align T = .ret al)
    (hrep : innerTy.canRepresent n = true)
    (hniche : niches.any (fun (s, e) => s ≤ n && n < e) = false) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty =>
          iprop(⌜mv = .Int n ∧ mty = .PatternedPrim (.Int innerTy) (.PatternedInt niches)⌝)) := by
  let _ := hget; subst hinst
  refine lval_cast_transmute_int_to_patterned κ γt γf SpawnOblig TermPost tid self innerTy niches
    (.Constant (.Int n) (.Int innerTy)) _ _ ?_
  iintro _
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mv mty => iprop(⌜mv = .Int n ∧ mty = .Int innerTy⌝)))
  · iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists n, al
    isplitr; · ipureintro; exact ⟨hmv, hmty, hal, hrep, hniche⟩
    ipureintro; exact ⟨rfl, rfl⟩
  · iapply (lval_const_int κ γt γf SpawnOblig NoErrPost tid self n (.Int innerTy))
    itrivial

theorem lval_constInst_sizeOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {pty : PolyTyId} {sz : Int} {ty : Ty} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.SizeOf pty) ty (.Constant (.Int sz) ty))
    (hinst : mvExpr = .Constant (.Int sz) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int sz ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_int κ γt γf SpawnOblig TermPost tid self sz ty

theorem lval_constInst_alignOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {pty : PolyTyId} {al : Int} {ty : Ty} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.AlignOf pty) ty (.Constant (.Int al) ty))
    (hinst : mvExpr = .Constant (.Int al) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int al ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_int κ γt γf SpawnOblig TermPost tid self al ty

theorem lval_constInst_offsetOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {adtTy : PolyTyId} {vIdx? : Option Nat} {fIdx : Nat} {off : Int} {ty : Ty} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.OffsetOf adtTy vIdx? fIdx) ty
      (.Constant (.Int off) ty))
    (hinst : mvExpr = .Constant (.Int off) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int off ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_int κ γt γf SpawnOblig TermPost tid self off ty

theorem lval_constInst_fnPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {funId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {ty : Ty} {fnName : FnName} {fnPtr : MrThinPtr} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.FnPtr funId tArgs cArgs trArgs) ty
      (.Constant (.FnPointer fnName) ty))
    (hinst : mvExpr = .Constant (.FnPointer fnName) ty)
    (hptr : pc.env.fn_ptrs.get fnName = some fnPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Ptr (fnPtr.widen none) ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_fnPointer κ γt γf SpawnOblig TermPost tid self fnName ty fnPtr hptr

theorem lval_constInst_traitFnPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {tr mid : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {ty : Ty} {fnName : FnName} {fnPtr : MrThinPtr} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.TraitFnPtr tr mid tArgs cArgs trArgs) ty
      (.Constant (.FnPointer fnName) ty))
    (hinst : mvExpr = .Constant (.FnPointer fnName) ty)
    (hptr : pc.env.fn_ptrs.get fnName = some fnPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Ptr (fnPtr.widen none) ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_fnPointer κ γt γf SpawnOblig TermPost tid self fnName ty fnPtr hptr

theorem lval_constInst_ptrNoProv (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {addr : Int} {ty : Ty} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.PtrNoProvenance addr) ty
      (.Constant (.PointerWithoutProvenance addr) ty))
    (hinst : mvExpr = .Constant (.PointerWithoutProvenance addr) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty =>
          let ptr : MrThinPtr := { addr := addr, provenance := none }
          iprop(⌜mv = .Ptr (ptr.widen none) ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_ptrWithoutProvenance κ γt γf SpawnOblig TermPost tid self addr ty

theorem lval_constInst_globalRef (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {ty : Ty} {gName : GlobalName} {mvExpr : ValueExpr}
    {basePtr : ThinPointer (BasicProvenance Unit)} {tyLay : LayoutStrategy} {tyAlign : Align}
    {dq : DFrac} {v_g : MrValue} {D : IProp GF}
    (hmk : ty.metaKind = .None)
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.GlobalRef declId tArgs cArgs) ty
      (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
        (.Ptr (.Raw .None))) ty)))
    (hinst : mvExpr =
      .Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
        (.Ptr (.Raw .None))) ty))
    (hptr : pc.env.global_ptrs.get gName = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : ty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v_g ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    live_place_pts T pc.env resPlace dq v_g ty -∗
    D -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self mvExpr
      (fun mv mty => iprop(⌜mv = v_g ∧ mty = ty⌝ ∗
        live_place_pts T pc.env resPlace dq v_g ty ∗ D)) := by
  intro resPlace
  subst hinst
  iintro Hpts HD
  iapply (lval_load_live κ γt γf SpawnOblig TermPost tid self _ _
    iprop(live_place_pts T pc.env resPlace dq v_g ty ∗ D) ?_)
  · iintro ⟨Hpts', HD'⟩
    rw [← hmk]
    have hpl : (emp : IProp GF) ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F F self
          (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
            (.Ptr (.Raw ty.metaKind))) ty)
          (fun p mty => iprop(⌜p = resPlace ∧ mty = ty⌝)) :=
      lplace_global κ γt γf SpawnOblig NoErrPost tid self gName ty basePtr tyLay tyAlign hptr hinb hlay hal
    iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F₁ := F) (F₂ := F)
      (Φ := fun p mty => iprop(⌜p = resPlace ∧ mty = ty⌝))) $$ [Hpts' HD'] []
    · iintro %p %mty ⟨%hp, %hmty⟩
      subst hp hmty
      iexists dq, v_g, D
      isplitr; · ipureintro; exact ⟨hwf, hDeref⟩
      isplitl [Hpts']; · iexact Hpts'
      isplitl [HD']; · iexact HD'
      iintro ⟨Hpts'', HD''⟩; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hpts'' HD''
    · iapply hpl; itrivial
  · iframe Hpts HD

theorem lval_constInst_vtablePtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {globalId tid' : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {vtEnv : MonoEnv} {ty : Ty} {vtName : VTableName} {vt : VTable} {vtPtr : MrThinPtr}
    {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.VTablePtr globalId tid' tArgs cArgs trArgs)
      ty (.Constant (.VTablePointer vtName) ty))
    (hinst : mvExpr = .Constant (.VTablePointer vtName) ty)
    (hptr : pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  let _ := vt; let _ := vtEnv
  subst hinst; exact lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hptr

theorem lval_constInst_traitVtablePtrImpl (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {trId tid' implId : Nat} {vtEnv : MonoEnv} {ty : Ty}
    {vtGid : Nat} {vtName : VTableName} {vt : VTable} {vtPtr : MrThinPtr} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.TraitVTablePtr trId tid') ty
      (.Constant (.VTablePointer vtName) ty))
    (hinst : mvExpr = .Constant (.VTablePointer vtName) ty)
    (hptr : pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  let _ := implId; let _ := vtEnv; let _ := vtGid; let _ := vt
  subst hinst; exact lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hptr

theorem lval_constInst_traitVtablePtrSynth (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {trId tid' implId : Nat} {vtEnv : MonoEnv} {ty : Ty}
    {vtName : VTableName} {vt : VTable} {vtPtr : MrThinPtr} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.TraitVTablePtr trId tid') ty
      (.Constant (.VTablePointer vtName) ty))
    (hinst : mvExpr = .Constant (.VTablePointer vtName) ty)
    (hptr : pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  let _ := implId; let _ := vtEnv; let _ := vt
  subst hinst; exact lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hptr

theorem lval_constInst_traitConstEvalBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {trId cid : Nat} {n : Int} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.TraitConst trId cid) .Bool
      (.Constant (.Bool (n != 0)) .Bool))
    (hinst : mvExpr = .Constant (.Bool (n != 0)) .Bool) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Bool (n != 0) ∧ mty = .Bool⌝)) := by
  subst hinst; exact lval_const_bool κ γt γf SpawnOblig TermPost tid self (n != 0) .Bool

theorem lval_constInst_traitConstEvalNonBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {trId cid : Nat} {ty : Ty} {n : Int} {mvExpr : ValueExpr}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.TraitConst trId cid) ty (.Constant (.Int n) ty))
    (hinst : mvExpr = .Constant (.Int n) ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int n ∧ mty = ty⌝)) := by
  subst hinst; exact lval_const_int κ γt γf SpawnOblig TermPost tid self n ty

theorem lval_constInst_traitConstGlobal (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {trId cid : Nat} {ty : Ty} {grefId : Nat} {gName : GlobalName} {mvExpr : ValueExpr}
    {basePtr : ThinPointer (BasicProvenance Unit)} {tyLay : LayoutStrategy} {tyAlign : Align}
    {dq : DFrac} {v_g : MrValue} {D : IProp GF}
    (_hc : ConstInst T pc.bundle pc.env.prog tbl env (.TraitConst trId cid) ty
      (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
        (.Ptr (.Raw ty.metaKind))) ty)))
    (hinst : mvExpr =
      .Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
        (.Ptr (.Raw ty.metaKind))) ty))
    (hptr : pc.env.global_ptrs.get gName = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : ty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v_g ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    live_place_pts T pc.env resPlace dq v_g ty -∗
    D -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self mvExpr
      (fun mv mty => iprop(⌜mv = v_g ∧ mty = ty⌝ ∗
        live_place_pts T pc.env resPlace dq v_g ty ∗ D)) := by
  let _ := grefId
  intro resPlace
  subst hinst
  iintro Hpts HD
  iapply (lval_load_live κ γt γf SpawnOblig TermPost tid self _ _
    iprop(live_place_pts T pc.env resPlace dq v_g ty ∗ D) ?_)
  · iintro ⟨Hpts', HD'⟩
    have hpl : (emp : IProp GF) ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F F self
          (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
            (.Ptr (.Raw ty.metaKind))) ty)
          (fun p mty => iprop(⌜p = resPlace ∧ mty = ty⌝)) :=
      lplace_global κ γt γf SpawnOblig NoErrPost tid self gName ty basePtr tyLay tyAlign hptr hinb hlay hal
    iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F₁ := F) (F₂ := F)
      (Φ := fun p mty => iprop(⌜p = resPlace ∧ mty = ty⌝))) $$ [Hpts' HD'] []
    · iintro %p %mty ⟨%hp, %hmty⟩
      subst hp hmty
      iexists dq, v_g, D
      isplitr; · ipureintro; exact ⟨hwf, hDeref⟩
      isplitl [Hpts']; · iexact Hpts'
      isplitl [HD']; · iexact HD'
      iintro ⟨Hpts'', HD''⟩; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hpts'' HD''
    · iapply hpl; itrivial
  · iframe Hpts HD

/-! ### 5.2 `ValueInst` & `ValueListInst` Wrappers -/

theorem lval_valueInst_constantEnumInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {disc : Int} {it : IntType} {pty : PolyTyId}
    {variants : SpecMap Int Variant} {dt : IntType} {d : Discriminator} {sz : Size} {al : Align}
    {var : Variant} {mvExpr : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Constant (.Int disc it) pty)
      (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al)))
    (hinst : mvExpr = .Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Variant disc (.Tuple []) ∧ mty = .Enum variants dt d sz al⌝)) := by
  subst hinst
  refine lval_variant κ γt γf SpawnOblig TermPost tid self disc (.Tuple [] var.ty)
    (.Enum variants dt d sz al) _ _ ?_
  refine lval_tuple κ γt γf SpawnOblig NoErrPost tid self [] var.ty _ _ ?_
  iintro _
  iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mvs => iprop(⌜mvs = []⌝)))
  · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
  · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
    itrivial

theorem lval_valueInst_constantEnumVar (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {vid : Nat} {disc : Int} {pty : PolyTyId}
    {variants : SpecMap Int Variant} {dt : IntType} {d : Discriminator} {sz : Size} {al : Align}
    {var : Variant} {mvExpr : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Constant (.Var 0 vid) pty)
      (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al)))
    (hinst : mvExpr = .Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Variant disc (.Tuple []) ∧ mty = .Enum variants dt d sz al⌝)) := by
  subst hinst
  refine lval_variant κ γt γf SpawnOblig TermPost tid self disc (.Tuple [] var.ty)
    (.Enum variants dt d sz al) _ _ ?_
  refine lval_tuple κ γt γf SpawnOblig NoErrPost tid self [] var.ty _ _ ?_
  iintro _
  iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mvs => iprop(⌜mvs = []⌝)))
  · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
  · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
    itrivial

theorem lval_valueInst_constantUnitInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {v : Int} {it : IntType} {pty : PolyTyId} {hl : TupleHeadLayout} {ut : Option Ty}
    {mvExpr : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Constant (.Int v it) pty)
      (.Tuple [] (.Tuple [] hl ut)))
    (hinst : mvExpr = .Tuple [] (.Tuple [] hl ut)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = .Tuple [] hl ut⌝)) := by
  subst hinst
  refine lval_tuple κ γt γf SpawnOblig TermPost tid self [] (.Tuple [] hl ut) _ _ ?_
  iintro _
  iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mvs => iprop(⌜mvs = []⌝)))
  · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
  · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
    itrivial

theorem lval_valueInst_constantUnitVar (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {depth vid : Nat} {pty : PolyTyId} {hl : TupleHeadLayout} {ut : Option Ty}
    {mvExpr : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Constant (.Var depth vid) pty)
      (.Tuple [] (.Tuple [] hl ut)))
    (hinst : mvExpr = .Tuple [] (.Tuple [] hl ut)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = .Tuple [] hl ut⌝)) := by
  subst hinst
  refine lval_tuple κ γt γf SpawnOblig TermPost tid self [] (.Tuple [] hl ut) _ _ ?_
  iintro _
  iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mvs => iprop(⌜mvs = []⌝)))
  · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
  · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
    itrivial

theorem lval_valueInst_tuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {elems : List PolyValueExpr} {pty : PolyTyId} {mElems : List ValueExpr} {mTy : Ty}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Tuple elems pty) (.Tuple mElems mTy))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hvals : P ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mElems
        (fun vals => Φ (.Tuple vals) mTy)) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Tuple mElems mTy) Φ :=
  lval_tuple κ γt γf SpawnOblig TermPost tid self mElems mTy Φ P hvals

private theorem lvalList_replicate_pure (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (mVal : ValueExpr) (resVal : MrValue)
    (hval : (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal (fun mv _ => iprop(⌜mv = resVal⌝))) :
    ∀ k : Nat, (emp : IProp GF) ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig NoErrPost tid E F F self (List.replicate k mVal)
        (fun vals => iprop(⌜vals = List.replicate k resVal⌝))
  | 0 => LValListWP_nil κ γt γf SpawnOblig NoErrPost tid self
  | k + 1 => by
    simp only [List.replicate_succ]
    refine LValListWP_cons κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F) (F₃ := F)
      self mVal (List.replicate k mVal) _ _ ?_
    iintro _
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mv _ => iprop(⌜mv = resVal⌝)))
    · iintro %mv %_ %hmv
      subst mv
      iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
        (Φ := fun mvs => iprop(⌜mvs = List.replicate k resVal⌝)))
      · iintro %mvs %hmvs
        subst mvs; ipureintro; rfl
      · iapply (lvalList_replicate_pure κ γt γf SpawnOblig tid self mVal resVal hval k)
        itrivial
    · iapply hval
      itrivial

theorem lval_valueInst_repeat_pure (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {val : PolyValueExpr} {count : PolyConst} {pty : PolyTyId}
    {mVal : ValueExpr} {n : Int} {mTy : Ty} {resVal : MrValue}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Repeat val count pty)
      (.Tuple (List.replicate n.toNat mVal) mTy))
    (hval : (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal (fun mv _ => iprop(⌜mv = resVal⌝))) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Tuple (List.replicate n.toNat mVal) mTy)
        (fun mv mty => iprop(⌜mv = .Tuple (List.replicate n.toNat resVal) ∧ mty = mTy⌝)) := by
  refine lval_tuple κ γt γf SpawnOblig TermPost tid self (List.replicate n.toNat mVal) mTy _ _ ?_
  iintro _
  iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
    (Φ := fun mvs => iprop(⌜mvs = List.replicate n.toNat resVal⌝)))
  · iintro %vals %hvals; subst hvals; ipureintro; exact ⟨rfl, rfl⟩
  · iapply (lvalList_replicate_pure κ γt γf SpawnOblig tid (E := E) (F := F) self mVal resVal hval n.toNat)
    itrivial

theorem lval_valueInst_variantTuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {adtId variantIdx : Nat} {elems : List PolyValueExpr} {enumTy pty : PolyTyId}
    {mEnumTy variantTy : Ty} {disc : Int} {mElems : List ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env
      (.Variant adtId variantIdx (.Tuple elems pty) enumTy)
      (.Variant disc (.Tuple mElems variantTy) mEnumTy))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hvals : P ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mElems
        (fun vals => Φ (.Variant disc (.Tuple vals)) mEnumTy)) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.Variant disc (.Tuple mElems variantTy) mEnumTy) Φ := by
  refine lval_variant κ γt γf SpawnOblig TermPost tid self disc (.Tuple mElems variantTy) mEnumTy Φ P ?_
  exact lval_tuple κ γt γf SpawnOblig NoErrPost tid self mElems variantTy (fun v _ => Φ (.Variant disc v) mEnumTy) P hvals

theorem lval_valueInst_variantOther (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {adtId variantIdx : Nat} {data : PolyValueExpr} {enumTy : PolyTyId}
    {mEnumTy : Ty} {disc : Int} {mData : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Variant adtId variantIdx data enumTy)
      (.Variant disc mData mEnumTy))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hdata : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mData
        (fun v _ => Φ (.Variant disc v) mEnumTy)) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Variant disc mData mEnumTy) Φ :=
  lval_variant κ γt γf SpawnOblig TermPost tid self disc mData mEnumTy Φ P hdata

theorem lval_valueInst_union (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (hwide : Target.WidePtrWf T)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {field : Nat} {expr : PolyValueExpr} {unionTy : PolyTyId} {mExpr : ValueExpr}
    {fields : List (Offset × Ty)} {chunks : List (Offset × Size)} {size : Size} {align : Align}
    {offset : Offset} {expr_ty : Ty}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Union field expr unionTy)
      (.Union (Int.ofNat field) mExpr (.Union fields chunks size align)))
    (hwf : (Ty.Union fields chunks size align).Wf T pc.env.prog)
    (hfget : fields[field]? = some (offset, expr_ty))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hexpr : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mExpr
        (fun v _ => iprop(
          val_valid T pc.env v expr_ty ∗
          (∀ (enc data1 : List ByteVal),
            ⌜expr_ty.encode T v = .ret enc ∧
              data1 = (List.replicate size.bytesNat .Uninit).take offset.bytesNat ++ enc ++
                (List.replicate size.bytesNat .Uninit).drop (offset.bytesNat + enc.length)⌝ -∗
            (let chunkData := chunks.map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat
             iprop(val_valid T pc.env (.Union chunkData) (.Union fields chunks size align) -∗
               Φ (.Union chunkData) (.Union fields chunks size align))))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.Union (Int.ofNat field) mExpr (.Union fields chunks size align)) Φ := by
  have hge : (0 : Int) ≤ Int.ofNat field := Int.natCast_nonneg field
  have hfget' : fields[(Int.ofNat field).toNat]? = some (offset, expr_ty) := by
    simpa only [Int.ofNat_eq_natCast, Int.toNat_natCast] using hfget
  exact lval_union κ γt γf hwide SpawnOblig TermPost tid self (Int.ofNat field) mExpr fields chunks
    size align offset expr_ty hwf hge hfget' Φ P hexpr

theorem lval_valueInst_getDiscriminant_loc
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {place : PolyPlaceExpr} {mPlace : PlaceExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.GetDiscriminant place) (.GetDiscriminant mPlace))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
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
            v_sub.hasNoOuterUnsafeCell = true⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          live_place_inbounds T p_sub size ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          (∀ (d : Int) (data : MrValue),
            locOwn (GF := GF) γf (.alloc id) pty v_loc -∗
            concretizesApp κ t_sub v_sub (.Variant d data) 64 -∗
            Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant mPlace) Φ :=
  lval_getDiscriminant_loc hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P hplace

theorem lval_valueInst_load_move_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {place : PolyPlaceExpr} {mPlace : PlaceExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Load place) (.Load mPlace))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗ D) }})⌝ ∗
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
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load mPlace) Φ :=
  lval_move_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P hplace

theorem lval_valueInst_load_copy_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {place : PolyPlaceExpr} {mPlace : PlaceExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Load place) (.Load mPlace))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            IsCopyApp κ t' ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗ D) }})⌝ ∗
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
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load mPlace) Φ :=
  lval_copy_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P hplace

theorem lval_valueInst_load_copy_loanShr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {place : PolyPlaceExpr} {mPlace : PlaceExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.Load place) (.Load mPlace))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
        (fun p' ty' => iprop(∃ (q : Qp) (ℓ : Loan) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal) (D : IProp GF),
          ⌜ty' = rty'.ty ∧
            rty'.ty.Wf T pc.env.prog ∧
            IsShrCopyApp κ t' rty' ∧
            (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗ D) }})⌝ ∗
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
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load mPlace) Φ :=
  lval_copy_loanShr κ γt γf SpawnOblig TermPost tid self mPlace Φ P hplace

theorem lval_valueInst_addrOf_shr_fresh
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {target : PolyPlaceExpr} {ptrTy : PolyTyId} {mTarget : PlaceExpr} {pointee : PointeeInfo}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.AddrOf target ptrTy)
      (.AddrOf mTarget (.Ref .Immutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v' -∗
            loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf mTarget (.Ref .Immutable pointee)) Φ :=
  lval_addrOf_shr_fresh hShareWf κ γt γf SpawnOblig TermPost tid self mTarget pointee Φ P hplace

theorem lval_valueInst_addrOf_reserved_fresh
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {target : PolyPlaceExpr} {ptrTy : PolyTyId} {mTarget : PlaceExpr} {pointee : PointeeInfo}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.AddrOf target ptrTy)
      (.AddrOf mTarget (.Ref .Mutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
            refId tyApps cArgs trArgs inner rtyRef pSize pAlign dq,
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
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
            (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf mTarget (.Ref .Mutable pointee)) Φ :=
  lval_addrOf_reserved_fresh κ γt γf SpawnOblig TermPost tid self mTarget pointee Φ P hplace

theorem lval_valueInst_sizeOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {pty : PolyTyId} {sz : Int} {mvExpr : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.SizeOf pty)
      (.Constant (.Int sz) (.Int (IntType.usizeTy T))))
    (hinst : mvExpr = .Constant (.Int sz) (.Int (IntType.usizeTy T))) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int sz ∧ mty = .Int (IntType.usizeTy T)⌝)) := by
  subst hinst; exact lval_const_int κ γt γf SpawnOblig TermPost tid self sz (.Int (IntType.usizeTy T))

theorem lval_valueInst_alignOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv} {pty : PolyTyId} {al : Int} {mvExpr : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.AlignOf pty)
      (.Constant (.Int al) (.Int (IntType.usizeTy T))))
    (hinst : mvExpr = .Constant (.Int al) (.Int (IntType.usizeTy T))) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int al ∧ mty = .Int (IntType.usizeTy T)⌝)) := by
  subst hinst; exact lval_const_int κ γt γf SpawnOblig TermPost tid self al (.Int (IntType.usizeTy T))

/-! ### 5.3 Polymorphic Unary & Binary Operations (`lowerUnOpExpr?` / `lowerBinOpExpr?`) -/

theorem lval_valueInst_unOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {iop : IntUnOp} {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v ty => iprop(∃ i out int_ty ret_ty,
          ⌜v = .Int i ∧ ty = .Int int_ty ∧
            ret_ty = (match iop with | .CountOnes => ⟨.Unsigned, Size.fromBytesConst 4⟩ | _ => int_ty) ∧
            GlobalEnv.evalIntUnOp iop i int_ty = .ret (.ok out) ∧
            ret_ty.canRepresent out = true⌝ ∗
          Φ (.Int out) (.Int ret_ty))))
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp (.Int iop) operand) res)
    (hres : res = .UnOp (.Int iop) mOperand) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_unOp_int κ γt γf SpawnOblig TermPost tid self iop mOperand Φ P hop

theorem lval_valueInst_unOp_boolNot (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp .BoolNot operand) res)
    (hres : res = .BinOp (.Rel .Eq) mOperand (.Constant (.Bool false) .Bool))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v ty => iprop(∃ b : Bool, ⌜v = .Bool b ∧ ty = .Bool⌝ ∗ Φ (.Bool (!b)) .Bool))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  refine lval_binOp_rel_bool κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self .Eq
    mOperand (.Constant (.Bool false) .Bool) Φ P ?_
  iintro HP
  ihave H1 := hop $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty ⟨%b, ⟨%hlv, %hlty⟩, HΦ⟩
  have hfalse : (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₂ self (.Constant (.Bool false) .Bool)
        (fun mv mty => iprop(⌜mv = .Bool false ∧ mty = .Bool⌝)) :=
    lval_const_bool κ γt γf SpawnOblig NoErrPost tid self false .Bool
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F₂) (F₂ := F₂)
    (Φ := fun mv mty => iprop(⌜mv = .Bool false ∧ mty = .Bool⌝))) $$ [HΦ] []
  · iintro %rv %rty ⟨%hrv, %hrty⟩
    iexists b, false
    isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv⟩
    irevert HΦ
    cases b <;> dsimp only
    · rw [show (!false) = true from rfl,
        show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Eq .eq) = (.Bool true, .Bool) from rfl]
      iintro H; iexact H
    · rw [show (!true) = false from rfl,
        show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Eq .gt) = (.Bool false, .Bool) from rfl]
      iintro H; iexact H
  · iapply hfalse; itrivial

theorem lval_valueInst_unOp_cast_intToInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {it : IntType} {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp (.Cast (.IntToInt it)) operand) res)
    (hres : res = .UnOp (.Cast (.IntToInt it)) mOperand)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v _ => iprop(∃ i, ⌜v = .Int i⌝ ∗ Φ (.Int (it.bringInBounds i)) (.Int it)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_cast_intToInt κ γt γf SpawnOblig TermPost tid self it mOperand Φ P hop

theorem lval_valueInst_unOp_cast_transmute (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {pty : PolyTyId} {targetTy : Ty} {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp (.Cast (.Transmute pty)) operand) res)
    (hres : res = .UnOp (.Cast (.Transmute targetTy)) mOperand)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val D,
          ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
            targetTy.layout T = .ret (.Sized sz newAl) ∧
            old_ty.encode T v = .ret bytes ∧
            OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
              langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
          val_valid T pc.env raw_val targetTy ∗ D ∗
          (val_valid T pc.env raw_val targetTy ∗ D -∗ Φ raw_val targetTy)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_cast_transmute κ γt γf SpawnOblig TermPost tid self targetTy mOperand Φ P hop

theorem lval_valueInst_unOp_getThinPointer (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp .GetThinPointer operand) res)
    (hres : res = .UnOp .GetThinPointer mOperand)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v ty => iprop(∃ ptr ptr_ty,
          ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty⌝ ∗
          Φ (.Ptr { ptr with metadata := none }) (.Ptr (.Raw .None))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_getThinPointer κ γt γf SpawnOblig TermPost tid self mOperand Φ P hop

theorem lval_valueInst_unOp_getMetadata (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp .GetMetadata operand) res)
    (hres : res = .UnOp .GetMetadata mOperand)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v ty => iprop(∃ ptr ptr_ty count,
          ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
            ptr_ty.metaKind = .ElementCount ∧
            ptr.metadata = some (.ElementCount count) ∧
            (IntType.usizeTy T).canRepresent count = true⌝ ∗
          Φ (.Int count) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_getMetadata κ γt γf SpawnOblig TermPost tid self mOperand Φ P hop

theorem lval_valueInst_unOp_computeSize_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {pty : PolyTyId} {ty : Ty} {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp (.ComputeSize pty) operand) res)
    (hres : res = .UnOp (.ComputeSize ty) mOperand)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v _ => iprop(∃ sz al,
          ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
          Φ (.Int sz.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_computeSize_sized κ γt γf SpawnOblig TermPost tid self ty mOperand Φ P hop

theorem lval_valueInst_unOp_computeAlign_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {pty : PolyTyId} {ty : Ty} {operand : PolyValueExpr} {mOperand res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.UnOp (.ComputeAlign pty) operand) res)
    (hres : res = .UnOp (.ComputeAlign ty) mOperand)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun v _ => iprop(∃ sz al,
          ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
          Φ (.Int al.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  subst hres
  exact lval_computeAlign_sized κ γt γf SpawnOblig TermPost tid self ty mOperand Φ P hop

theorem lval_valueInst_binOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {iop : IntBinOp} {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.Int iop) left right) res)
    (hres : res = .BinOp (.Int iop) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ l r out int_ty,
              ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                GlobalEnv.evalIntBinOp iop l r int_ty = .ret (.ok out)⌝ ∗
              Φ (.Int (int_ty.bringInBounds out)) (.Int int_ty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_binOp_int κ γt γf SpawnOblig TermPost tid self iop mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_intWithOverflow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {iop : IntBinOpWithOverflow} {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ l r int_ty ty,
              ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                int_ty.withOverflow T = .ret ty⌝ ∗
              let raw := match iop with | .Add => l + r | .Sub => l - r | .Mul => l * r
              let overflow := !int_ty.canRepresent raw
              let out := int_ty.bringInBounds raw
              Φ (.Tuple [.Int out, .Bool overflow]) ty))))
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.IntWithOverflow iop) left right) res)
    (hres : res = .BinOp (.IntWithOverflow iop) mLeft mRight) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_binOp_intWithOverflow κ γt γf SpawnOblig TermPost tid self iop mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_rel (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {rop : RelOp} {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.Rel rop) left right) res)
    (hres : res = .BinOp (.Rel rop) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ ord,
              ⌜(∃ int_ty l r, lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r ∧ ord = compare l r) ∨
               (∃ l r, lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r ∧
                 ord = (match l, r with
                   | false, false | true, true => .eq
                   | false, true => .lt
                   | true, false => .gt)) ∨
               (∃ ptr_ty l r, lty = .Ptr ptr_ty ∧ lv = .Ptr l ∧ rv = .Ptr r ∧
                 GlobalEnv.comparePtr l r = .ret ord)⌝ ∗
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rop ord).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rop ord).2)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_binOp_rel κ γt γf SpawnOblig TermPost tid self rop mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_boolXor (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp .BoolXor left right) res)
    (hres : res = .BinOp (.Rel .Ne) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ l r : Bool,
              ⌜lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r⌝ ∗
              Φ (.Bool (l != r)) .Bool)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  refine lval_binOp_rel_bool κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self .Ne mLeft mRight Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  iexists l, r
  isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv⟩
  irevert HΦ
  cases l <;> cases r <;> dsimp only
  · rw [show (false != false) = false from rfl,
      show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .eq) = (.Bool false, .Bool) from rfl]
    iintro H; iexact H
  · rw [show (false != true) = true from rfl,
      show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .lt) = (.Bool true, .Bool) from rfl]
    iintro H; iexact H
  · rw [show (true != false) = true from rfl,
      show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .gt) = (.Bool true, .Bool) from rfl]
    iintro H; iexact H
  · rw [show (true != true) = false from rfl,
      show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .eq) = (.Bool false, .Bool) from rfl]
    iintro H; iexact H

private theorem evalIntBinOp_bitAnd_bool (l r : Bool) :
    GlobalEnv.evalIntBinOp .BitAnd (if l then 1 else 0) (if r then 1 else 0) u8IntTy =
      .ret (.ok (if l && r then 1 else 0)) := by
  cases l <;> cases r <;> rfl

private theorem evalIntBinOp_bitOr_bool (l r : Bool) :
    GlobalEnv.evalIntBinOp .BitOr (if l then 1 else 0) (if r then 1 else 0) u8IntTy =
      .ret (.ok (if l || r then 1 else 0)) := by
  cases l <;> cases r <;> rfl

theorem lval_valueInst_binOp_boolBitAnd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp .BoolBitAnd left right) res)
    (hres : res =
      .UnOp (.Cast (.Transmute .Bool))
        (.BinOp (.Int .BitAnd)
          (.UnOp (.Cast (.Transmute (.Int u8IntTy))) mLeft)
          (.UnOp (.Cast (.Transmute (.Int u8IntTy))) mRight)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty => iprop(∃ l : Bool,
          ⌜lv = .Bool l ∧ lty = .Bool⌝ ∗
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv rty => iprop(∃ r : Bool,
              ⌜rv = .Bool r ∧ rty = .Bool⌝ ∗
              Φ (.Bool (l && r)) .Bool))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  refine lval_cast_transmute_u8_to_bool κ γt γf SpawnOblig TermPost tid self _ Φ P ?_
  refine lval_binOp_int κ γt γf SpawnOblig NoErrPost tid (F₂ := F₂) self .BitAnd _ _ _ P ?_
  refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mLeft _ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty ⟨%l, %hl, Hright⟩
  iexists l; isplitr [Hright]; · ipureintro; exact hl
  refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mRight _ _ ?_
  iintro Hright'
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright'
  iintro %rv %rty ⟨%r, %hr, HΦ⟩
  iexists r; isplitr [HΦ]; · ipureintro; exact hr
  iexists (if l then 1 else 0), (if r then 1 else 0), (if l && r then 1 else 0), u8IntTy
  isplitr [HΦ]
  · ipureintro; exact ⟨rfl, rfl, rfl, evalIntBinOp_bitAnd_bool l r⟩
  iexists (l && r)
  isplitr [HΦ]
  · ipureintro; constructor
    · cases l <;> cases r <;> rfl
    · rfl
  · iexact HΦ

theorem lval_valueInst_binOp_boolBitOr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp .BoolBitOr left right) res)
    (hres : res =
      .UnOp (.Cast (.Transmute .Bool))
        (.BinOp (.Int .BitOr)
          (.UnOp (.Cast (.Transmute (.Int u8IntTy))) mLeft)
          (.UnOp (.Cast (.Transmute (.Int u8IntTy))) mRight)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty => iprop(∃ l : Bool,
          ⌜lv = .Bool l ∧ lty = .Bool⌝ ∗
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv rty => iprop(∃ r : Bool,
              ⌜rv = .Bool r ∧ rty = .Bool⌝ ∗
              Φ (.Bool (l || r)) .Bool))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  refine lval_cast_transmute_u8_to_bool κ γt γf SpawnOblig TermPost tid self _ Φ P ?_
  refine lval_binOp_int κ γt γf SpawnOblig NoErrPost tid (F₂ := F₂) self .BitOr _ _ _ P ?_
  refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mLeft _ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty ⟨%l, %hl, Hright⟩
  iexists l; isplitr [Hright]; · ipureintro; exact hl
  refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mRight _ _ ?_
  iintro Hright'
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright'
  iintro %rv %rty ⟨%r, %hr, HΦ⟩
  iexists r; isplitr [HΦ]; · ipureintro; exact hr
  iexists (if l then 1 else 0), (if r then 1 else 0), (if l || r then 1 else 0), u8IntTy
  isplitr [HΦ]
  · ipureintro; exact ⟨rfl, rfl, rfl, evalIntBinOp_bitOr_bool l r⟩
  iexists (l || r)
  isplitr [HΦ]
  · ipureintro; constructor
    · cases l <;> cases r <;> rfl
    · rfl
  · iexact HΦ

theorem lval_valueInst_binOp_ptrOffset_inbounds (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.PtrOffset true) left right) res)
    (hres : res = .BinOp (.PtrOffset true) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ ptr off dq,
              ⌜lv = .Ptr (ptr.widen none) ∧ rv = .Int off ∧
                SpecInt.inBounds off .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (ptr.addr + off) .Unsigned (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T ptr off dq ∗
              (ptr_inbounds_alive T ptr off dq -∗
                Φ (.Ptr (({ addr := ptr.addr + off, provenance := ptr.provenance } :
                  MrThinPtr).widen none)) lty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_ptrOffset_inbounds κ γt γf SpawnOblig TermPost tid self mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_ptrOffset_wrapping (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.PtrOffset false) left right) res)
    (hres : res = .BinOp (.PtrOffset false) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ ptr off,
              ⌜lv = .Ptr (ThinPointer.widen ptr none) ∧ rv = .Int off⌝ ∗
              Φ (.Ptr (ThinPointer.widen (ThinPointer.wrappingOffset T ptr off) none)) lty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_ptrOffset_wrapping κ γt γf SpawnOblig TermPost tid self mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_ptrOffsetFrom_inbounds (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {nonneg : Bool} {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.PtrOffsetFrom true nonneg) left right) res)
    (hres : res = .BinOp (.PtrOffsetFrom true nonneg) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ leftPtr rightPtr dq,
              ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                (nonneg = true → 0 ≤ ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) ∧
                (ThinPointer.addr leftPtr = ThinPointer.addr rightPtr ∨
                  ThinPointer.provenance leftPtr = ThinPointer.provenance rightPtr)⌝ ∗
              ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq ∗
              (ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq -∗
                Φ (.Int (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr))
                  (.Int { signed := .Signed, size := Target.ptrSize T })))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_ptrOffsetFrom_inbounds κ γt γf SpawnOblig TermPost tid self nonneg mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_ptrOffsetFrom_wrapping (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {nonneg : Bool} {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.PtrOffsetFrom false nonneg) left right) res)
    (hres : res = .BinOp (.PtrOffsetFrom false nonneg) mLeft mRight)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ leftPtr rightPtr,
              ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                (nonneg = true →
                  0 ≤ SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                    .Signed (Target.ptrSize T))⌝ ∗
              let distance := SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                .Signed (Target.ptrSize T)
              Φ (.Int distance) (.Int { signed := .Signed, size := Target.ptrSize T }))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_ptrOffsetFrom_wrapping κ γt γf SpawnOblig TermPost tid self nonneg mLeft mRight Φ P hstep

theorem lval_valueInst_binOp_constructWidePointer_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {pty : PolyTyId} {pt : PtrType} {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.ConstructWidePointer pty) left right) res)
    (hres : res = .BinOp (.ConstructWidePointer pt) mLeft mRight)
    (hmk : pt.metaKind = .ElementCount)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ thin_ptr count D,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
                (D ⊢ WPi (embedLangStep tid
                    (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt).run) @>
                  langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
              ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt ∗ D ∗
              (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt ∗ D -∗
                Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr pt)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_constructWidePointer_slice κ γt γf SpawnOblig TermPost tid self pt mLeft mRight hmk Φ P hstep

theorem lval_valueInst_binOp_constructWidePointer_vtable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {env : MonoEnv}
    {pty : PolyTyId} {pt : PtrType} {traitName : TraitName}
    {left right : PolyValueExpr} {mLeft mRight res : ValueExpr}
    (_hv : ValueInst T pc.bundle pc.env.prog tbl env (.BinOp (.ConstructWidePointer pty) left right) res)
    (hres : res = .BinOp (.ConstructWidePointer pt) mLeft mRight)
    (hmk : pt.metaKind = .VTablePointer traitName)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
            (fun rv _ => iprop(∃ thin_ptr vtPtr D,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
                rv = .Ptr (ThinPointer.widen vtPtr none) ∧
                (D ⊢ WPi (embedLangStep tid
                    (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt).run) @>
                  langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
              ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt ∗ D ∗
              (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt ∗ D -∗
                Φ (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr pt)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  subst hres
  exact lval_constructWidePointer_vtable κ γt γf SpawnOblig TermPost tid self pt traitName mLeft mRight hmk Φ P hstep

end PolyConstAndValueWrappers

end LLBC
