/-
  Share/Unshare-Independent LLBC Reorganization Rules (`LLBC/ReorgMut.lean`).

  Implements Part 1 of Wave 2 (`Reorg`):
  - Section 1: Hole Helpers, Two-Hole Focusing & `locCells` Accessors
  - Section 2: Primitive Value-Level Reorgs (`ownValPlace`, `shrValPlace`,
      `loanMutAppTok`, `loanShrAppTok`)
  - Section 3: `LLBCFrame` + Two-Mask `LUpd` Reorganization Rules (stack slots,
      detached `loanMutTok`/`loanMutAppTok` reorgs, and `.anon` slot rules)
-/
import Proofs.LLBC.ValOwnHoles
import Proofs.LLBC.Frame

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst

/-! ## Section 1: Hole Helpers, Two-Hole Focusing & `locCells` Accessors -/

section HoleAndFrameHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Root-level `HasHolePlace` witness at empty hole `[]`. -/
theorem HasHolePlace_nil (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) :
    ⊢@{IProp GF} HasHolePlace κ t p v [] t p v :=
  HasPureHolePlace.to_HasHolePlace ⟨HasHoleTrace.nil t p v, rfl⟩

private theorem setHole_tuple_cons_aux {fs : List LLBCVal} {s : ValStep} {rest : ValHole}
    {u v' : LLBCVal} (hset : setHole (.tuple fs) (s :: rest) u = some v') :
    ∃ j fj fj', s = .field j ∧ fs[j]? = some fj ∧
      setHole fj rest u = some fj' ∧ v' = .tuple (fs.set j fj') := by
  cases s with
  | field j =>
    simp only [setHole, listGet?] at hset
    cases hg : fs[j]? with
    | none => simp [hg] at hset
    | some fj =>
      simp only [hg] at hset
      cases hs : setHole fj rest u with
      | none => simp [hs] at hset
      | some fj' =>
        have hlt : j < fs.length := (List.getElem?_eq_some_iff.mp hg).1
        simp only [hs, listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
        exact ⟨j, fj, fj', rfl, hg, hs, hset.symm⟩
  | downcast _ | index _ | borrowMut | loanShr | box => simp [setHole] at hset

private theorem setHole_array_cons_aux {es : List LLBCVal} {s : ValStep} {rest : ValHole}
    {u v' : LLBCVal} (hset : setHole (.array es) (s :: rest) u = some v') :
    ∃ j ej ej', s = .index j ∧ es[j]? = some ej ∧
      setHole ej rest u = some ej' ∧ v' = .array (es.set j ej') := by
  cases s with
  | index j =>
    simp only [setHole, listGet?] at hset
    cases hg : es[j]? with
    | none => simp [hg] at hset
    | some ej =>
      simp only [hg] at hset
      cases hs : setHole ej rest u with
      | none => simp [hs] at hset
      | some ej' =>
        have hlt : j < es.length := (List.getElem?_eq_some_iff.mp hg).1
        simp only [hs, listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
        exact ⟨j, ej, ej', rfl, hg, hs, hset.symm⟩
  | field _ | downcast _ | borrowMut | loanShr | box => simp [setHole] at hset

private theorem getLast?_cons_ne_downcast (s : ValStep) (rest : ValHole)
    (hs : ∀ d : Int, s ≠ .downcast d)
    (hrest : ∀ d : Int, rest.getLast? ≠ some (.downcast d)) :
    ∀ d : Int, (s :: rest).getLast? ≠ some (.downcast d) := by
  intro d
  cases rest with
  | nil => simpa using hs d
  | cons s' r' => simpa [List.getLast?_cons_cons] using hrest d

/-- Any `HasHoleTrace` path never ends with a bare `.downcast d` step. -/
theorem HasHoleTrace_no_last_downcast {κ : InstCtx T GF pc sem}
    {addrs : List (Loan × MrPlace)} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (ht : HasHoleTrace κ addrs t p v hole t' p' v') :
    ∀ d : Int, hole.getLast? ≠ some (.downcast d) := by
  induction ht with
  | nil => intro d; simp
  | typeVar _ _ _ _ _ _ _ _ ih => exact ih
  | adtAlias _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact getLast?_cons_ne_downcast _ _ (fun _ h => by cases h) ih
  | enumField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro d
    rw [List.getLast?_cons_cons]
    exact getLast?_cons_ne_downcast _ _ (fun _ h => by cases h) ih d
  | index _ _ _ _ _ _ _ _ _ ih =>
    exact getLast?_cons_ne_downcast _ _ (fun _ h => by cases h) ih
  | borrowMut _ _ _ _ _ ih =>
    exact getLast?_cons_ne_downcast _ _ (fun _ h => by cases h) ih
  | box _ _ _ _ _ ih =>
    exact getLast?_cons_ne_downcast _ _ (fun _ h => by cases h) ih
  | adtBox _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact getLast?_cons_ne_downcast _ _ (fun _ h => by cases h) ih

/-- Any `HasHolePlace` path never ends with a bare `.downcast d` step. -/
theorem HasHolePlace_no_last_downcast (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (hole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) :
    HasHolePlace κ t p v hole t' p' v' ⊢@{IProp GF}
      ⌜∀ d : Int, hole.getLast? ≠ some (.downcast d)⌝ := by
  unfold HasHolePlace
  iintro ⟨%addrs, %htrace, _⟩
  ipureintro
  exact HasHoleTrace_no_last_downcast htrace

/-- Transport a `HasHoleTrace` across an update at a disjoint hole `h2`. -/
theorem HasHoleTrace_setHole_disjoint {κ : InstCtx T GF pc sem}
    {addrs : List (Loan × MrPlace)} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {h1 h2 : ValHole} {t1 : TyApp} {p1 : MrPlace} {v1 u2 v' : LLBCVal}
    (ht1 : HasHoleTrace κ addrs t p v h1 t1 p1 v1)
    (hdisj : ValHole.Disjoint h1 h2)
    (hset : setHole v h2 u2 = some v') :
    HasHoleTrace κ addrs t p v' h1 t1 p1 v1 := by
  induction ht1 generalizing h2 v' with
  | nil => cases hdisj
  | typeVar h1 h2_rl h3_tr h4 h5 h6 h7 _ ih =>
    exact .typeVar h1 h2_rl h3_tr h4 h5 h6 h7 (ih hdisj hset)
  | adtAlias h1 h2_rl h3_tr h4 h5 h6 h7 h8 h9 h10 _ ih =>
    exact .adtAlias h1 h2_rl h3_tr h4 h5 h6 h7 h8 h9 h10 (ih hdisj hset)
  | @field addrs id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
      mConsts' rTraits' sizedFields head p vs i ti off fty vi rest t1 p1 v1
      hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1 hlen2 hal hti hsfi hvi
      ht_rest ih =>
    cases h2 with
    | nil => cases hdisj
    | cons s2 rest2 =>
      obtain ⟨j, fj, fj', rfl, hgj, hsfj, rfl⟩ := setHole_tuple_cons_aux hset
      have hlen1' : (vs.set j fj').length = sizedFields.length := by simpa using hlen1
      have hlen2' : (vs.set j fj').length = fields.length := by simpa using hlen2
      cases hdisj with
      | diff hne =>
        have hij : i ≠ j := fun h => hne (congrArg ValStep.field h)
        have hvi' : (vs.set j fj')[i]? = some vi := by
          rw [List.getElem?_set_ne hij.symm]; exact hvi
        exact .field hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1' hlen2' hal
          hti hsfi hvi' ht_rest
      | cons hdisj_rest =>
        rw [hvi] at hgj; cases hgj
        have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
        have hvi' : (vs.set i fj')[i]? = some fj' := by
          simp [List.getElem?_set_self hlt]
        exact .field hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1' hlen2' hal
          hti hsfi hvi' (ih hdisj_rest hsfj)
  | @enumField addrs id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt variants
      mConsts' rTraits' vmap dt disc size align d vName vFields var vSized vHead p vs i ti
      off fty vi rest t1 p1 v1
      hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm hvty hlen1 hlen2 hdisj_iv
      hal hti hsfi hvi ht_rest ih =>
    cases h2 with
    | nil => cases hdisj
    | cons s2 rest2 =>
      cases s2 with
      | downcast d2 =>
        have hd : d = d2 := by
          cases hdisj with
          | diff hne =>
            simp only [setHole] at hset
            by_cases hbeq : (d2 == d) = true
            · exact absurd (beq_iff_eq.mp hbeq).symm (fun h => hne (congrArg ValStep.downcast h))
            · simp [hbeq] at hset
          | cons _ => rfl
        subst hd
        cases hdisj with
        | diff hne => exact absurd rfl hne
        | cons hdisj2 =>
          cases rest2 with
          | nil => cases hdisj2
          | cons s2' rest2' =>
            simp only [setHole, beq_self_eq_true, ↓reduceIte] at hset
            cases hs_tup : setHole (.tuple vs) (s2' :: rest2') u2 with
            | none => simp [hs_tup] at hset
            | some res =>
              cases res with
              | tuple fs' =>
                simp only [hs_tup, Option.some.injEq] at hset
                subst hset
                obtain ⟨j, fj, fj', rfl, hgj, hsfj, hfs'⟩ := setHole_tuple_cons_aux hs_tup
                cases hfs'
                have hlen1' : (vs.set j fj').length = vSized.length := by simpa using hlen1
                have hlen2' : (vs.set j fj').length = vFields.length := by simpa using hlen2
                cases hdisj2 with
                | diff hne =>
                  have hij : i ≠ j := fun h => hne (congrArg ValStep.field h)
                  have hvi' : (vs.set j fj')[i]? = some vi := by
                    rw [List.getElem?_set_ne hij.symm]; exact hvi
                  exact .enumField hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf
                    hvm hvty hlen1' hlen2' hdisj_iv hal hti hsfi hvi' ht_rest
                | cons hdisj_rest =>
                  rw [hvi] at hgj; cases hgj
                  have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
                  have hvi' : (vs.set i fj')[i]? = some fj' := by
                    simp [List.getElem?_set_self hlt]
                  exact .enumField hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf
                    hvm hvty hlen1' hlen2' hdisj_iv hal hti hsfi hvi' (ih hdisj_rest hsfj)
              | _ => simp [hs_tup] at hset
      | field _ | index _ | borrowMut | loanShr | box => simp [setHole] at hset
  | @index addrs id tyApps cArgs trArgs rty rTys rTrs elem count mElem mCount elemSz elemAl
      p vs i vi rest t1 p1 v1
      hres hrl htrs hgp harr hlay hlen hvi ht_rest ih =>
    cases h2 with
    | nil => cases hdisj
    | cons s2 rest2 =>
      obtain ⟨j, ej, ej', rfl, hgj, hsej, rfl⟩ := setHole_array_cons_aux hset
      have hlen' : (vs.set j ej').length = mCount.toNat := by simpa using hlen
      cases hdisj with
      | diff hne =>
        have hij : i ≠ j := fun h => hne (congrArg ValStep.index h)
        have hvi' : (vs.set j ej')[i]? = some vi := by
          rw [List.getElem?_set_ne hij.symm]; exact hvi
        exact .index hres hrl htrs hgp harr hlay hlen' hvi' ht_rest
      | cons hdisj_rest =>
        rw [hvi] at hgj; cases hgj
        have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
        have hvi' : (vs.set i ej')[i]? = some ej' := by
          simp [List.getElem?_set_self hlt]
        exact .index hres hrl htrs hgp harr hlay hlen' hvi' (ih hdisj_rest hsej)
  | @borrowMut addrs id tyApps cArgs trArgs rty rTys rTrs inner p p_mid ℓ v_in rest t1 p1 v1
      hres hrl htrs hgp ht_rest ih =>
    cases h2 with
    | nil => cases hdisj
    | cons s2 rest2 =>
      cases s2 with
      | borrowMut =>
        simp only [setHole, Option.map_eq_some_iff] at hset
        rcases hset with ⟨v_in', hs_in, rfl⟩
        cases hdisj with
        | diff hne => exact absurd rfl hne
        | cons hdisj_rest =>
          exact .borrowMut hres hrl htrs hgp (ih hdisj_rest hs_in)
      | field _ | downcast _ | index _ | loanShr | box => simp [setHole] at hset
  | @box addrs id tyApps cArgs trArgs rty rTys rTrs inner alloc p p_box inner_v rest t1 p1 v1
      hres hrl htrs hgp _ ih =>
    cases h2 with
    | nil => cases hdisj
    | cons s2 rest2 =>
      cases s2 with
      | box =>
        simp only [setHole, Option.map_eq_some_iff] at hset
        rcases hset with ⟨inner_v', hs_in, rfl⟩
        cases hdisj with
        | diff hne => exact absurd rfl hne
        | cons hdisj_rest =>
          exact .box hres hrl htrs hgp (ih hdisj_rest hs_in)
      | field _ | downcast _ | index _ | borrowMut | loanShr => simp [setHole] at hset
  | @adtBox addrs id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt
      mConsts' rTraits' inner p p_box inner_v rest t1 p1 v1
      hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 _ ih =>
    cases h2 with
    | nil => cases hdisj
    | cons s2 rest2 =>
      cases s2 with
      | box =>
        simp only [setHole, Option.map_eq_some_iff] at hset
        rcases hset with ⟨inner_v', hs_in, rfl⟩
        cases hdisj with
        | diff hne => exact absurd rfl hne
        | cons hdisj_rest =>
          exact .adtBox hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 (ih hdisj_rest hs_in)
      | field _ | downcast _ | index _ | borrowMut | loanShr => simp [setHole] at hset

/-- Transport a `HasHolePlace` witness across an update at a disjoint hole `h2`. -/
theorem HasHolePlace_setHole_disjoint (κ : InstCtx T GF pc sem)
    {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {h1 h2 : ValHole} {t1 : TyApp} {p1 : MrPlace} {v1 u2 v' : LLBCVal}
    (hdisj : ValHole.Disjoint h1 h2)
    (hset : setHole v h2 u2 = some v') :
    HasHolePlace κ t p v h1 t1 p1 v1 -∗
    HasHolePlace κ t p v' h1 t1 p1 v1 := by
  unfold HasHolePlace
  iintro ⟨%addrs, %ht, #Haddrs⟩
  iexists addrs
  isplitr
  · ipureintro; exact HasHoleTrace_setHole_disjoint ht hdisj hset
  · iexact Haddrs

/-- Sequential two-hole focusing on `(evalTyAppPreds κ t).ownPlace`:
    focuses `h1` to update `v1 ↦ u1` (producing `v_mid`), then focuses `h2` on `v_mid` to update
    `v2 ↦ u2` (producing `v'`). -/
theorem ownValPlace_two_hole_seq_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v_mid : LLBCVal}
    {h1 h2 : ValHole} {t1 t2 : TyApp} {p1 p2 : MrPlace} {v1 u1 v2 : LLBCVal} :
    HasHolePlace κ t p v h1 t1 p1 v1 -∗
    HasHolePlace κ t p v_mid h2 t2 p2 v2 -∗
    ⌜setHole v h1 u1 = some v_mid⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t1).ownPlace γt p1 v1 ∗
      ((evalTyAppPreds κ t1).ownPlace γt p1 u1 -∗
        (evalTyAppPreds κ t2).ownPlace γt p2 v2 ∗
        (∀ u2 v_new, ⌜setHole v_mid h2 u2 = some v_new⌝ -∗
          (evalTyAppPreds κ t2).ownPlace γt p2 u2 -∗
          (evalTyAppPreds κ t).ownPlace γt p v_new)) := by
  iintro #Hh1 #Hh2 %hset1 Hown
  icases ownValPlace_hole_acc κ $$ Hh1 Hown with ⟨Hv1, Hclose1⟩
  iframe Hv1
  iintro Hu1
  ihave Hmid := Hclose1 $$ %u1 %v_mid %hset1 Hu1
  iapply ownValPlace_hole_acc κ $$ Hh2 Hmid

/-- Disjoint two-hole focusing on `(evalTyAppPreds κ t).ownPlace` when both `HasHolePlace`
    witnesses refer to the initial value `v`. -/
theorem ownValPlace_two_hole_disjoint_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v_mid : LLBCVal}
    {h1 h2 : ValHole} {t1 t2 : TyApp} {p1 p2 : MrPlace} {v1 u1 v2 : LLBCVal}
    (hdisj : ValHole.Disjoint h1 h2) :
    HasHolePlace κ t p v h1 t1 p1 v1 -∗
    HasHolePlace κ t p v h2 t2 p2 v2 -∗
    ⌜setHole v h1 u1 = some v_mid⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t1).ownPlace γt p1 v1 ∗
      ((evalTyAppPreds κ t1).ownPlace γt p1 u1 -∗
        (evalTyAppPreds κ t2).ownPlace γt p2 v2 ∗
        (∀ u2 v_new, ⌜setHole v_mid h2 u2 = some v_new⌝ -∗
          (evalTyAppPreds κ t2).ownPlace γt p2 u2 -∗
          (evalTyAppPreds κ t).ownPlace γt p v_new)) := by
  iintro #Hh1 #Hh2 %hset1 Hown
  ihave #Hh2' := HasHolePlace_setHole_disjoint κ hdisj.symm hset1 $$ Hh2
  iapply ownValPlace_two_hole_seq_acc κ $$ Hh1 Hh2' %hset1 Hown

/-- Focus `HasHolePlace` inside a stack cell `locCells κ γt (.alloc id) ⟨pty, v⟩`. -/
theorem locCells_stack_hole_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v' -∗
    locCells κ γt (.alloc id) ⟨pty, v⟩ -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        locCells κ γt (.alloc id) ⟨pty, v_new⟩) := by
  unfold locCells
  iintro #Hinfo #Hhole ⟨%ba, %sz, %al, %rty, %hmeta, Htok, Hval⟩
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok', #Hinfo'⟩
  icases alloc_info_agree (T := T) id .Stack .Stack ba baseAddr sz sz₀ al al₀ $$
    Hinfo' Hinfo with ⟨_, %hba, _, _⟩
  subst hba
  icases ownPolyPlace_hole_acc κ $$ Hhole [Hval] with ⟨Htarget, Hclose⟩
  · iexact Hval
  iframe Htarget
  iintro %u %v_new %hset Hu
  iexists ba, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok'
  iapply Hclose $$ %u %v_new %hset Hu

/-- Focus two disjoint holes inside a stack cell `locCells κ γt (.alloc id) ⟨pty, v⟩`. -/
theorem locCells_stack_two_hole_disjoint_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {id : AllocId} {pty : PolyTyId} {v v_mid : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {h1 h2 : ValHole} {t1 t2 : TyApp} {p1 p2 : MrPlace} {v1 u1 v2 : LLBCVal}
    (hdisj : ValHole.Disjoint h1 h2) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v h1 t1 p1 v1 -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v h2 t2 p2 v2 -∗
    ⌜setHole v h1 u1 = some v_mid⌝ -∗
    locCells κ γt (.alloc id) ⟨pty, v⟩ -∗
      (evalTyAppPreds κ t1).ownPlace γt p1 v1 ∗
      ((evalTyAppPreds κ t1).ownPlace γt p1 u1 -∗
        (evalTyAppPreds κ t2).ownPlace γt p2 v2 ∗
        (∀ u2 v_new, ⌜setHole v_mid h2 u2 = some v_new⌝ -∗
          (evalTyAppPreds κ t2).ownPlace γt p2 u2 -∗
          locCells κ γt (.alloc id) ⟨pty, v_new⟩)) := by
  unfold locCells
  dsimp only
  iintro #Hinfo #Hh1 #Hh2 %hset1 ⟨%ba, %sz, %al, %rty, %hmeta, Htok, Hval⟩
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok', #Hinfo'⟩
  icases alloc_info_agree (T := T) id .Stack .Stack ba baseAddr sz sz₀ al al₀ $$
    Hinfo' Hinfo with ⟨_, %hba, _, _⟩
  subst hba
  icases ownValPlace_two_hole_disjoint_acc κ (γt := γt) hdisj $$ Hh1 Hh2 %hset1 [Hval] with
    ⟨Hv1, Hcont⟩
  · iunfold ownValPlace at Hval; iexact Hval
  iframe Hv1
  iintro Hu1
  icases Hcont $$ Hu1 with ⟨Hv2, Hclose2⟩
  iframe Hv2
  iintro %u2 %v_new %hset2 Hu2
  iexists ba, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok'
  unfold ownValPlace
  iapply Hclose2 $$ %u2 %v_new %hset2 Hu2

/-! ### Uniform Outer-Loan Helpers -/

private theorem except_bind_ok_reorg {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem resolve?_polyWith_parts (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {allowPo : Bool} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) allowPo 64 = .ok rty) :
    ∃ (rTys : List ResolvedTy) (rTrs : List ResolvedTraitRef) (pty : PolyTyDef),
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok pty := by
  rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs allowPo 64] at hres
  obtain ⟨rTys, hrl, hrest⟩ := except_bind_ok_reorg hres
  obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_reorg hrest
  unfold MiniRust.Poly.resolvePoly? at hpoly
  dsimp only at hpoly
  obtain ⟨pty, hgp, _⟩ := except_bind_ok_reorg hpoly
  exact ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩

private theorem evalOwnPlacePoly_loanMut_to_addr (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanMut ℓ) 64 ⊢@{IProp GF}
      ℓ ↦addr p := by
  unfold evalOwnPlacePoly
  cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 <;>
  cases TyApp.resolveList? T pc κ tyApps true 64 <;>
  cases TyApp.resolveTraitArgs? T pc κ trArgs <;>
  cases getPolyTy? pc.bundle id <;>
  try (iintro %h; cases h)
  exact BIBase.Entails.rfl

theorem evalTyAppPreds_ownPlace_loanMut_to_addr (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ) ⊢@{IProp GF} ℓ ↦addr p := by
  rw [evalTyAppPreds_ownPlace]
  cases t with
  | base i =>
    unfold evalOwnPlace
    cases κ.tyArgs[i]? with
    | none => iintro %h; cases h
    | some I => exact (I.ownPlace_loanMut γt p ℓ).mp
  | assoc c a =>
    unfold evalOwnPlace
    cases κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => iintro %h; cases h
    | some I => exact (I.ownPlace_loanMut γt p ℓ).mp
  | polyNoTrees id tyApps cArgs trArgs =>
    rw [evalOwnPlace_polyNoTrees]
    exact evalOwnPlacePoly_loanMut_to_addr κ false id tyApps cArgs trArgs γt p ℓ
  | poly id tyApps cArgs trArgs =>
    rw [evalOwnPlace_poly]
    exact evalOwnPlacePoly_loanMut_to_addr κ true id tyApps cArgs trArgs γt p ℓ

private theorem evalOwnPlacePoly_loanShr_to_addr (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace)
    (ℓ : Loan) (snap : LLBCVal) :
    evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanShr ℓ snap) 64 ⊢@{IProp GF}
      ℓ ↦addr p := by
  unfold evalOwnPlacePoly
  cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 <;>
  cases TyApp.resolveList? T pc κ tyApps true 64 <;>
  cases TyApp.resolveTraitArgs? T pc κ trArgs <;>
  cases getPolyTy? pc.bundle id <;>
  try (iintro %h; cases h)
  exact BIBase.Entails.rfl

theorem evalTyAppPreds_ownPlace_loanShr_to_addr (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap) ⊢@{IProp GF} ℓ ↦addr p := by
  rw [evalTyAppPreds_ownPlace]
  cases t with
  | base i =>
    unfold evalOwnPlace
    cases κ.tyArgs[i]? with
    | none => iintro %h; cases h
    | some I => exact (I.ownPlace_loanShr γt p ℓ snap).mp
  | assoc c a =>
    unfold evalOwnPlace
    cases κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => iintro %h; cases h
    | some I => exact (I.ownPlace_loanShr γt p ℓ snap).mp
  | polyNoTrees id tyApps cArgs trArgs =>
    rw [evalOwnPlace_polyNoTrees]
    exact evalOwnPlacePoly_loanShr_to_addr κ false id tyApps cArgs trArgs γt p ℓ snap
  | poly id tyApps cArgs trArgs =>
    rw [evalOwnPlace_poly]
    exact evalOwnPlacePoly_loanShr_to_addr κ true id tyApps cArgs trArgs γt p ℓ snap

private theorem evalOwnPlacePoly_loanShr_swap (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace)
    (ℓ : Loan) (snap snap' : LLBCVal) :
    evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanShr ℓ snap) 64 ⊢@{IProp GF}
      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanShr ℓ snap') 64 := by
  unfold evalOwnPlacePoly
  cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 <;>
  cases TyApp.resolveList? T pc κ tyApps true 64 <;>
  cases TyApp.resolveTraitArgs? T pc κ trArgs <;>
  cases getPolyTy? pc.bundle id <;>
  exact BIBase.Entails.rfl

theorem evalTyAppPreds_ownPlace_loanShr_swap (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap snap' : LLBCVal) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap) ⊢@{IProp GF}
      (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap') := by
  rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
  cases t with
  | base i =>
    unfold evalOwnPlace
    cases κ.tyArgs[i]? with
    | none => exact BIBase.Entails.rfl
    | some I =>
      iintro H
      iapply (I.ownPlace_loanShr γt p ℓ snap').mpr
      iapply (I.ownPlace_loanShr γt p ℓ snap).mp
      iexact H
  | assoc c a =>
    unfold evalOwnPlace
    cases κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => exact BIBase.Entails.rfl
    | some I =>
      iintro H
      iapply (I.ownPlace_loanShr γt p ℓ snap').mpr
      iapply (I.ownPlace_loanShr γt p ℓ snap).mp
      iexact H
  | polyNoTrees id tyApps cArgs trArgs =>
    rw [evalOwnPlace_polyNoTrees, evalOwnPlace_polyNoTrees]
    exact evalOwnPlacePoly_loanShr_swap κ false id tyApps cArgs trArgs γt p ℓ snap snap'
  | poly id tyApps cArgs trArgs =>
    rw [evalOwnPlace_poly, evalOwnPlace_poly]
    exact evalOwnPlacePoly_loanShr_swap κ true id tyApps cArgs trArgs γt p ℓ snap snap'

private theorem evalOwnPlacePoly_loanShr_to_loanMut (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace)
    (ℓ : Loan) (snap : LLBCVal) :
    evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanShr ℓ snap) 64 ⊢@{IProp GF}
      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanMut ℓ) 64 := by
  unfold evalOwnPlacePoly
  cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 <;>
  cases TyApp.resolveList? T pc κ tyApps true 64 <;>
  cases TyApp.resolveTraitArgs? T pc κ trArgs <;>
  cases getPolyTy? pc.bundle id <;>
  exact BIBase.Entails.rfl

theorem evalTyAppPreds_ownPlace_loanShr_to_loanMut (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap) ⊢@{IProp GF}
      (evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ) := by
  rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
  cases t with
  | base i =>
    unfold evalOwnPlace
    cases κ.tyArgs[i]? with
    | none => exact BIBase.Entails.rfl
    | some I =>
      iintro H
      iapply (I.ownPlace_loanMut γt p ℓ).mpr
      iapply (I.ownPlace_loanShr γt p ℓ snap).mp
      iexact H
  | assoc c a =>
    unfold evalOwnPlace
    cases κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => exact BIBase.Entails.rfl
    | some I =>
      iintro H
      iapply (I.ownPlace_loanMut γt p ℓ).mpr
      iapply (I.ownPlace_loanShr γt p ℓ snap).mp
      iexact H
  | polyNoTrees id tyApps cArgs trArgs =>
    rw [evalOwnPlace_polyNoTrees, evalOwnPlace_polyNoTrees]
    exact evalOwnPlacePoly_loanShr_to_loanMut κ false id tyApps cArgs trArgs γt p ℓ snap
  | poly id tyApps cArgs trArgs =>
    rw [evalOwnPlace_poly, evalOwnPlace_poly]
    exact evalOwnPlacePoly_loanShr_to_loanMut κ true id tyApps cArgs trArgs γt p ℓ snap

private theorem evalOwnPlacePoly_fork_loanMut (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace)
    (v : LLBCVal) (ℓ : Loan) :
    (ℓ ↦addr p) -∗
    evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p v 64 -∗
      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanMut ℓ) 64 ∗
      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p v 64 := by
  iintro #Haddr Hown
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
  | error _ =>
    have hfalse : evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p v 64 =
        iprop(⌜False⌝) := by
      unfold evalOwnPlacePoly; simp only [hres]
    rw [hfalse]
    icases Hown with %hf; cases hf
  | ok rty =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ hres
    have hloan : evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p
        (.loanMut ℓ) 64 = iprop(ℓ ↦addr p) := by
      unfold evalOwnPlacePoly; simp only [hres, hrl, htrs, hgp]
    rw [hloan]
    isplitr [Hown]
    · iexact Haddr
    · iexact Hown

/-- Given any valid `(evalTyAppPreds κ t).ownPlace γt p v` and `ℓ ↦addr p`, produce
    `(evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ)` while retaining `(evalTyAppPreds κ t).ownPlace γt p v`. -/
theorem evalTyAppPreds_ownPlace_fork_loanMut (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (ℓ : Loan) :
    (ℓ ↦addr p) -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ) ∗
      (evalTyAppPreds κ t).ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace (v := .loanMut ℓ), evalTyAppPreds_ownPlace (v := v)]
  cases t with
  | base i =>
    unfold evalOwnPlace
    cases κ.tyArgs[i]? with
    | none => iintro _ %h; cases h
    | some I =>
      iintro #Haddr Hown
      isplitr [Hown]
      · iapply (I.ownPlace_loanMut γt p ℓ).mpr; iexact Haddr
      · iexact Hown
  | assoc c a =>
    unfold evalOwnPlace
    cases κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => iintro _ %h; cases h
    | some I =>
      iintro #Haddr Hown
      isplitr [Hown]
      · iapply (I.ownPlace_loanMut γt p ℓ).mpr; iexact Haddr
      · iexact Hown
  | polyNoTrees id tyApps cArgs trArgs =>
    rw [evalOwnPlace_polyNoTrees (v := .loanMut ℓ), evalOwnPlace_polyNoTrees (v := v)]
    exact evalOwnPlacePoly_fork_loanMut κ false id tyApps cArgs trArgs γt p v ℓ
  | poly id tyApps cArgs trArgs =>
    rw [evalOwnPlace_poly (v := .loanMut ℓ), evalOwnPlace_poly (v := v)]
    exact evalOwnPlacePoly_fork_loanMut κ true id tyApps cArgs trArgs γt p v ℓ

end HoleAndFrameHelpers

/-! ## Section 2: Primitive Value-Level Reorgs (`ownValPlace`, `shrValPlace`) -/

section PrimitiveReorgs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- End a mutable loan `.loanMut ℓ` at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`
    using a detached `loanMutAppTok κ γt ℓ t' v_ret`. -/
theorem ownValPlace_endMutBorrow_from_mut (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {v_ret : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v hole v_ret = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown Htok
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hloan, Hclose⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanMut_to_addr κ t' γt p' ℓ $$ Hloan
  ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
  iapply Hclose $$ %v_ret %v' %hset Hret

private theorem evalTyAppPreds_polyWith_ownPlace_bot (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
    {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p .bot =
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyWith]; unfold evalOwnPlacePoly
  simp only [hres, hrl, htrs, hgp]

private theorem evalTyAppPreds_polyWith_ownPlace_refMut (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
    {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p
        (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' v_in) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyWith]; unfold evalOwnPlacePoly
  simp only [hres, hrl, htrs, hgp, evalTyAppPreds_ownPlace]

private theorem evalTyAppPreds_polyWith_ownPlace_refMut_borrowRes (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
    {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p (.borrowRes ℓ) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyWith]; unfold evalOwnPlacePoly
  simp only [hres, hrl, htrs, hgp]

private theorem evalTyAppPreds_polyWith_ownPlace_refShr (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
    {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p (.borrowShr ℓ) =
      iprop(∃ (ℓ' : Loan) (p' : MrPlace),
        ⌜LLBCVal.borrowShr ℓ = .borrowShr ℓ'⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ' ↦addr p')) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyWith]; unfold evalOwnPlacePoly
  simp only [hres, hrl, htrs, hgp]

private theorem evalTyAppPreds_poly_refMut_to_bot_and_tok (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p' : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p'
        (.borrowMut ℓ v_in) ⊢@{IProp GF}
      (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p' .bot ∗
      loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in := by
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
  | error _ =>
    rw [evalTyAppPreds_ownPlace]
    have hf : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p'
        (.borrowMut ℓ v_in) 64 = iprop(⌜False⌝) := by
      rw [evalOwnPlace_polyWith]; unfold evalOwnPlacePoly; simp only [hres]
    rw [hf]; iintro %h; cases h
  | ok rty =>
    obtain ⟨rTys, rTrs, _, hrl, htrs, _⟩ := resolve?_polyWith_parts κ hres
    rw [evalTyAppPreds_polyWith_ownPlace_refMut κ hres hrl htrs hgp γt p' ℓ v_in,
        evalTyAppPreds_polyWith_ownPlace_bot κ hres hrl htrs hgp γt p']
    iintro ⟨%p_tgt, Hpts, #Haddr, Hin⟩
    isplitl [Hpts]
    · iapply live_place_pts_to_uninit pc.env p' (.own 1) (.Ptr p_tgt.ptr) rty.ty $$ Hpts
    · iapply loanMutAppTok_of_place κ γt $$ Haddr Hin

/-- Detach a `.borrowMut ℓ v_in` at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`,
    replacing it with `.bot` and extracting `loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in`. -/
theorem ownValPlace_detachMutBorrow (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal} {hole : ValHole}
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan} {v_in : LLBCVal}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner)) :
    HasHolePlace κ t p v hole (TyApp.polyWith nst id tyApps cArgs trArgs) p'
      (.borrowMut ℓ v_in) -∗
    ⌜setHole v hole .bot = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' ∗
      loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in := by
  iintro #Hhole %hset Hown
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hbm, Hclose⟩
  icases evalTyAppPreds_poly_refMut_to_bot_and_tok κ hgp γt p' ℓ v_in $$ Hbm with ⟨Hbot, Htok⟩
  isplitr [Htok]
  · iapply Hclose $$ %.bot %v' %hset Hbot
  · iexact Htok

/-- Create a fresh mutable borrow `.loanMut ℓ` (`ℓ ∉ L`) at `hole` inside
    `(evalTyAppPreds κ t).ownPlace γt p v`, returning `(ℓ ↦addr p')`, updated root ownership,
    and the detached `loanMutAppTok κ γt ℓ t' v'`. -/
theorem ownValPlace_createMutBorrow_cofinite (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    HasHolePlace κ t p v hole t' p' v' -∗
    (evalTyAppPreds κ t).ownPlace γt p v ==∗
      ∃ (ℓ : Loan) (v_loan : LLBCVal),
        ⌜ℓ ∉ L ∧ setHole v hole (.loanMut ℓ) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t).ownPlace γt p v_loan ∗
        loanMutAppTok κ γt ℓ t' v' := by
  iintro #Hhole Hown
  icases HasHolePlace_getHole κ t p v hole t' p' v' $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t p v hole t' p' v' $$ Hhole with %hnd
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hv', Hclose⟩
  imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ, %hnot, #Haddr⟩
  obtain ⟨v_loan, hset⟩ := setHole_some_of_getHole hnd hget (.loanMut ℓ)
  icases evalTyAppPreds_ownPlace_fork_loanMut κ t' γt p' v' ℓ $$ Haddr Hv' with ⟨Hloan, Hv''⟩
  imodintro
  iexists ℓ, v_loan
  isplitr; · ipureintro; exact ⟨hnot, hset⟩
  isplitr; · iexact Haddr
  isplitl [Hclose Hloan]
  · iapply Hclose $$ %(.loanMut ℓ) %v_loan %hset Hloan
  · iapply loanMutAppTok_of_place κ γt $$ Haddr Hv''

/-- Unconstrained fresh-loan variant of `ownValPlace_createMutBorrow_cofinite`. -/
theorem ownValPlace_createMutBorrow (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasHolePlace κ t p v hole t' p' v' -∗
    (evalTyAppPreds κ t).ownPlace γt p v ==∗
      ∃ (ℓ : Loan) (v_loan : LLBCVal),
        ⌜setHole v hole (.loanMut ℓ) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t).ownPlace γt p v_loan ∗
        loanMutAppTok κ γt ℓ t' v' := by
  iintro #Hhole Hown
  imod ownValPlace_createMutBorrow_cofinite κ ([] : List Loan) $$ Hhole Hown with
    ⟨%ℓ, %v_loan, ⟨_, %hset⟩, #Haddr, Hout, Htok⟩
  imodintro
  iexists ℓ, v_loan
  isplitr; · ipureintro; exact hset
  iframe Haddr Hout Htok

private theorem evalTyAppPreds_poly_refImm_to_bot (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (p' : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p'
        (.borrowShr ℓ) ⊢@{IProp GF}
      (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p' .bot := by
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
  | error _ =>
    rw [evalTyAppPreds_ownPlace]
    have hf : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p'
        (.borrowShr ℓ) 64 = iprop(⌜False⌝) := by
      rw [evalOwnPlace_polyWith]; unfold evalOwnPlacePoly; simp only [hres]
    rw [hf]; iintro %h; cases h
  | ok rty =>
    obtain ⟨rTys, rTrs, _, hrl, htrs, _⟩ := resolve?_polyWith_parts κ hres
    rw [evalTyAppPreds_polyWith_ownPlace_refShr κ hres hrl htrs hgp γt p' ℓ,
        evalTyAppPreds_polyWith_ownPlace_bot κ hres hrl htrs hgp γt p']
    iintro ⟨%ℓ', %p_tgt, _, Hpts, _⟩
    iapply live_place_pts_to_uninit pc.env p' (.own 1) (.Ptr p_tgt.ptr) rty.ty $$ Hpts

private theorem evalTyAppPreds_poly_refMut_borrowRes_to_bot (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p' : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p'
        (.borrowRes ℓ) ⊢@{IProp GF}
      (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p' .bot := by
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
  | error _ =>
    rw [evalTyAppPreds_ownPlace]
    have hf : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p'
        (.borrowRes ℓ) 64 = iprop(⌜False⌝) := by
      rw [evalOwnPlace_polyWith]; unfold evalOwnPlacePoly; simp only [hres]
    rw [hf]; iintro %h; cases h
  | ok rty =>
    obtain ⟨rTys, rTrs, _, hrl, htrs, _⟩ := resolve?_polyWith_parts κ hres
    rw [evalTyAppPreds_polyWith_ownPlace_refMut_borrowRes κ hres hrl htrs hgp γt p' ℓ,
        evalTyAppPreds_polyWith_ownPlace_bot κ hres hrl htrs hgp γt p']
    iintro ⟨%p_tgt, Hpts, _⟩
    iapply live_place_pts_to_uninit pc.env p' (.own 1) (.Ptr p_tgt.ptr) rty.ty $$ Hpts

/-- End a shared borrow `.borrowShr ℓ` at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`,
    replacing it with `.bot`. -/
theorem ownValPlace_endSharedBorrow (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal} {hole : ValHole}
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner)) :
    HasHolePlace κ t p v hole (TyApp.polyWith nst id tyApps cArgs trArgs) p' (.borrowShr ℓ) -∗
    ⌜setHole v hole .bot = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hb, Hclose⟩
  ihave Hbot := evalTyAppPreds_poly_refImm_to_bot κ hgp γt p' ℓ $$ Hb
  iapply Hclose $$ %.bot %v' %hset Hbot

/-- End a reserved borrow `.borrowRes ℓ` at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`,
    replacing it with `.bot`. -/
theorem ownValPlace_endReservedBorrow (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal} {hole : ValHole}
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner)) :
    HasHolePlace κ t p v hole (TyApp.polyWith nst id tyApps cArgs trArgs) p' (.borrowRes ℓ) -∗
    ⌜setHole v hole .bot = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hb, Hclose⟩
  ihave Hbot := evalTyAppPreds_poly_refMut_borrowRes_to_bot κ hgp γt p' ℓ $$ Hb
  iapply Hclose $$ %.bot %v' %hset Hbot

/-- End a shared loan `.loanShr ℓ snap` at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`
    using a full mutable token `loanMutAppTok κ γt ℓ t' v_ret`. -/
theorem ownValPlace_endSharedLoan_mut (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_ret : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole v_ret = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown Htok
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hloan, Hclose⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanShr_to_addr κ t' γt p' ℓ snap $$ Hloan
  ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
  iapply Hclose $$ %v_ret %v' %hset Hret

/-- Convert a shared loan `.loanShr ℓ snap` at `hole` into a mutable loan `.loanMut ℓ` in 0 steps. -/
theorem ownValPlace_loanShr_to_loanMut (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole (.loanMut ℓ) = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hshr, Hclose⟩
  ihave Hmut := evalTyAppPreds_ownPlace_loanShr_to_loanMut κ t' γt p' ℓ snap $$ Hshr
  iapply Hclose $$ %(.loanMut ℓ) %v' %hset Hmut

/-- Alias for `ownValPlace_loanShr_to_loanMut` in two-phase borrow activation. -/
theorem ownValPlace_activateReserved_to_loanMut (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole (.loanMut ℓ) = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' :=
  ownValPlace_loanShr_to_loanMut κ

/-- Activate a reserved borrow `.borrowRes ℓ` at `&mut inner` in place into an active mutable
    borrow `.borrowMut ℓ v_ret` at the exact same `&mut inner` type, consuming
    `loanMutAppTok κ γt ℓ (.poly inner ...) v_ret`. -/
theorem ownValPlace_borrowRes_to_borrowMut (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p_b : MrPlace) (ℓ : Loan) (v_ret : LLBCVal) :
    (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p_b
        (.borrowRes ℓ) -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret -∗
      (evalTyAppPreds κ (TyApp.polyWith nst id tyApps cArgs trArgs)).ownPlace γt p_b
        (.borrowMut ℓ v_ret) := by
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
  | error _ =>
    rw [evalTyAppPreds_ownPlace]
    have hf : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p_b
        (.borrowRes ℓ) 64 = iprop(⌜False⌝) := by
      rw [evalOwnPlace_polyWith]; unfold evalOwnPlacePoly; simp only [hres]
    rw [hf]; iintro %h; cases h
  | ok rty =>
    obtain ⟨rTys, rTrs, _, hrl, htrs, _⟩ := resolve?_polyWith_parts κ hres
    rw [evalTyAppPreds_polyWith_ownPlace_refMut_borrowRes κ hres hrl htrs hgp γt p_b ℓ,
        evalTyAppPreds_polyWith_ownPlace_refMut κ hres hrl htrs hgp γt p_b ℓ v_ret]
    iintro ⟨%p', Hpts, #Haddr⟩ Htok
    ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
    iexists p'
    iframe Hpts Haddr Hret

/-- Activate a reserved borrow `.borrowRes ℓ` at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`
    in place into `.borrowMut ℓ v_ret` at the exact same root type `t`, consuming
    `loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret`. -/
theorem ownValPlace_activateReserved_borrow (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal} {hole : ValHole}
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p_b : MrPlace}
    {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner)) :
    HasHolePlace κ t p v hole (TyApp.polyWith nst id tyApps cArgs trArgs) p_b (.borrowRes ℓ) -∗
    ⌜setHole v hole (.borrowMut ℓ v_ret) = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown Htok
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hres, Hclose⟩
  ihave Hbm := ownValPlace_borrowRes_to_borrowMut κ hgp γt p_b ℓ v_ret $$ Hres Htok
  iapply Hclose $$ %(.borrowMut ℓ v_ret) %v' %hset Hbm

/-- Extract the persistent address token `ℓ ↦addr p'` from a `.loanShr ℓ snap` at `hole`
    without modifying `(evalTyAppPreds κ t).ownPlace γt p v`. -/
theorem ownValPlace_loanShr_addr (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v ∗ (ℓ ↦addr p') := by
  iintro #Hhole Hown
  icases HasHolePlace_getHole κ t p v hole t' p' (.loanShr ℓ snap) $$ Hhole with %hget
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hshr, Hclose⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanShr_to_addr κ t' γt p' ℓ snap $$ Hshr
  isplitl [Hclose Hshr]
  · iapply Hclose $$ %(.loanShr ℓ snap) %v %(setHole_getHole_id hget) Hshr
  · iexact Haddr

/-- Update the ghost snapshot inside `.loanShr ℓ snap` at `hole` to any `snap'` in 0 steps. -/
theorem ownValPlace_ghost_update_inside_loanShr (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap snap' : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole (.loanShr ℓ snap') = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hshr, Hclose⟩
  ihave Hshr' := evalTyAppPreds_ownPlace_loanShr_swap κ t' γt p' ℓ snap snap' $$ Hshr
  iapply Hclose $$ %(.loanShr ℓ snap') %v' %hset Hshr'

/-- Cofinite shared sub-borrow: focus `hole` inside a shared loan `loanShrAppTok κ γt q ℓ t v`,
    allocate a fresh loan `ℓ' ∉ L`, and yield `loanShrAppTok κ γt q ℓ' t' v'` together with
    a wand restoring `loanShrAppTok κ γt q ℓ t v`. -/
theorem shrValPlace_subborrow_shr_cofinite (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt q ℓ t v ==∗
      ∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
        loanShrAppTok κ γt q ℓ' t' v' ∗
        (loanShrAppTok κ γt q ℓ' t' v' -∗ loanShrAppTok κ γt q ℓ t v) := by
  iintro #Hp #Hhole Htok
  ihave Hshr := loanShrAppTok_at_place κ γt $$ Hp Htok
  icases shrValPlace_hole_acc κ $$ Hhole Hshr with ⟨Hsub, Hclose⟩
  imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ', %hnot, #Hp'⟩
  imodintro
  iexists ℓ'
  isplitr; · ipureintro; exact hnot
  isplitr; · iexact Hp'
  isplitl [Hsub]
  · iapply loanShrAppTok_of_place κ γt $$ Hp' Hsub
  · iintro Htok'
    ihave Hsub' := loanShrAppTok_at_place κ γt $$ Hp' Htok'
    ihave Hshr' := Hclose $$ Hsub'
    iapply loanShrAppTok_of_place κ γt $$ Hp Hshr'

/-- Unconstrained fresh-loan variant of `shrValPlace_subborrow_shr_cofinite`. -/
theorem shrValPlace_subborrow_shr (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt q ℓ t v ==∗
      ∃ ℓ' : Loan, (ℓ' ↦addr p') ∗
        loanShrAppTok κ γt q ℓ' t' v' ∗
        (loanShrAppTok κ γt q ℓ' t' v' -∗ loanShrAppTok κ γt q ℓ t v) := by
  iintro #Hp #Hhole Htok
  imod shrValPlace_subborrow_shr_cofinite κ ([] : List Loan) $$ Hp Hhole Htok with
    ⟨%ℓ', _, #Hp', Hsub, Hwand⟩
  imodintro
  iexists ℓ'
  iframe Hp' Hsub Hwand

/-- Fractional split variant of `shrValPlace_subborrow_shr_cofinite`: splits `(q₁ + q₂)` at `ℓ`
    into `q₁` kept at `ℓ` and `q₂` sub-borrowed at fresh `ℓ' ∉ L`, preserving the closing wand
    restoring `loanShrAppTok κ γt q₂ ℓ t v`. -/
theorem shrValPlace_subborrow_shr_split_cofinite
    (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q₁ q₂ : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan)
    (hfrac : Fractional (PROP := IProp GF) (fun q => (evalTyAppPreds κ t).shrPlace γt q p v)) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt (q₁ + q₂) ℓ t v ==∗
      ∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
        loanShrAppTok κ γt q₁ ℓ t v ∗
        loanShrAppTok κ γt q₂ ℓ' t' v' ∗
        (loanShrAppTok κ γt q₂ ℓ' t' v' -∗ loanShrAppTok κ γt q₂ ℓ t v) := by
  iintro #Hp #Hhole Htok
  ihave Hshr := loanShrAppTok_at_place κ γt $$ Hp Htok
  icases (hfrac.fractional q₁ q₂).mp $$ Hshr with ⟨Hshr1, Hshr2⟩
  ihave Htok1 := loanShrAppTok_of_place κ γt $$ Hp Hshr1
  ihave Htok2 := loanShrAppTok_of_place κ γt $$ Hp Hshr2
  imod shrValPlace_subborrow_shr_cofinite κ L $$ Hp Hhole Htok2 with
    ⟨%ℓ', %hnot, #Hp', Hsub, Hwand⟩
  imodintro
  iexists ℓ'
  isplitr; · ipureintro; exact hnot
  iframe Hp' Htok1 Hsub Hwand

end PrimitiveReorgs

/-! ## Section 3: `LLBCFrame` + Two-Mask `LUpd` Reorganization Rules -/

section FrameReorgs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### Stack-Slot Rules (`.alloc id`) -/

/-- End a mutable loan `.loanMut ℓ` at `hole` in stack slot `.alloc id` using a detached
    `loanMutAppTok κ γt ℓ t' v_ret`. -/
theorem reorg_endMutBorrow_from_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {v_ret : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v hole v_ret = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown Htok
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hloan, Hclose⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanMut_to_addr κ t' γt p' ℓ $$ Hloan
  ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
  iapply Hclose $$ %v_ret %v' %hset Hret

/-- Root-only variant of `reorg_endMutBorrow_from_mut` requiring no `alloc_info` witness. -/
theorem reorg_endMutBorrow_from_mut_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} {v_ret : LLBCVal} :
    locOwn (GF := GF) γf (.alloc id) pty (.loanMut ℓ) -∗
    loanMutAppTok κ γt ℓ (TyApp.ofPoly κ pty) v_ret -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v_ret) := by
  iintro Hown Htok
  iapply (lupd_loc_update κ γt γf (.alloc id) pty (.loanMut ℓ) v_ret) $$ Hown
  unfold locCells
  dsimp only
  iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok_s, Hval⟩
  iunfold ownValPlace at Hval
  ihave #Haddr := evalTyAppPreds_ownPlace_loanMut_to_addr κ (TyApp.ofPoly κ pty) γt
    (stackPlace id ba) ℓ $$ Hval
  ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
  iexists ba, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok_s
  unfold ownValPlace
  iexact Hret

/-- Root-only variant of `reorg_detachMutBorrow` requiring no `alloc_info` witness. -/
theorem reorg_detachMutBorrow_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty_ref inner : PolyTyId} {ℓ : Loan} {v_in : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty_ref = .ok (.Ref .Mutable inner)) :
    locOwn (GF := GF) γf (.alloc id) pty_ref (.borrowMut ℓ v_in) -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id) pty_ref .bot ∗
          loanMutTok κ γt ℓ inner v_in)) := by
  iintro Hown
  iapply (lupd_loc_acc_fixed κ γt γf (.alloc id) pty_ref (.borrowMut ℓ v_in) .bot) $$ Hown
  unfold locCells ownValPlace TyApp.ofPoly
  dsimp only
  iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok_s, Hval⟩ Hpool
  have hbm := evalTyAppPreds_poly_refMut_to_bot_and_tok κ (nst := true)
    (tyApps := (List.range κ.tyArgs.length).map .base) (cArgs := κ.constArgs)
    (trArgs := (List.range κ.traitArgs.length).map .clause) hgp γt (stackPlace id ba) ℓ v_in
  simp only [TyApp.polyWith_true] at hbm
  icases hbm $$ Hval with ⟨Hbot, Htok⟩
  imodintro
  isplitl [Htok_s Hbot]
  · iexists ba, sz, al, rty
    isplitr; · ipureintro; exact hmeta
    iframe Htok_s
    iexact Hbot
  · iframe Hpool
    rw [loanMutTok_eq_app]
    unfold TyApp.ofPoly
    iexact Htok

/-- Root-only variant of `reorg_endMutBorrow` requiring no `alloc_info` or `HasHolePlace`
    witnesses. -/
theorem reorg_endMutBorrow_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {inner pty_ref : PolyTyId} {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty_ref = .ok (.Ref .Mutable inner)) :
    locOwn (GF := GF) γf (.alloc id₁) inner (.loanMut ℓ) -∗
    locOwn (GF := GF) γf (.alloc id₂) pty_ref (.borrowMut ℓ v_ret) -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id₁) inner v_ret ∗
          locOwn (GF := GF) γf (.alloc id₂) pty_ref .bot)) := by
  iintro Hown1 Hown2
  ihave Hdet := reorg_detachMutBorrow_root κ γt γf (E := E) (F := F) hgp $$ Hown2
  iapply (LUpd_bind κ γt γf) $$ Hdet
  rw [loanMutTok_eq_app]
  iintro ⟨Hbot, Htok⟩
  ihave Hend := reorg_endMutBorrow_from_mut_root κ γt γf (E := E) (F := F) $$ Hown1 Htok
  iapply (LUpd_mono κ γt γf) $$ [Hbot] Hend
  iintro Hown1'
  iframe Hown1' Hbot

/-- Detach `.borrowMut ℓ v_in` at `hole` in stack slot `.alloc id`, replacing it with `.bot`
    and returning `loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in`. -/
theorem reorg_detachMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align} {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan} {v_in : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p' (.borrowMut ℓ v_in) -∗
    ⌜setHole v hole .bot = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id) pty v' ∗
          loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in)) := by
  iintro #Hinfo #Hhole %hset Hown
  iapply (lupd_loc_acc_fixed κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell Hpool
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hbm, Hclose⟩
  icases evalTyAppPreds_poly_refMut_to_bot_and_tok κ hgp γt p' ℓ v_in $$ Hbm with ⟨Hbot, Htok⟩
  ihave Hcell' := Hclose $$ %.bot %v' %hset Hbot
  imodintro
  iframe Hcell' Hpool Htok

/-- End a mutable borrow linking two stack slots `.alloc id₁` (holding `.loanMut ℓ` at `h₁`)
    and `.alloc id₂` (holding `.borrowMut ℓ v_ret` at `h₂`). -/
theorem reorg_endMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ : PolyTyId} {v₁ v₁' v₂ v₂' : LLBCVal}
    {ba₁ ba₂ : Address} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {h₁ h₂ : ValHole} {p₁ p₂ : MrPlace}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ -∗
    alloc_info (T := T) id₂ .Stack ba₂ sz₂ al₂ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₁) (stackPlace id₁ ba₁) v₁ h₁
      (.poly inner tyApps cArgs trArgs) p₁ (.loanMut ℓ) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p₂ (.borrowMut ℓ v_ret) -∗
    ⌜setHole v₁ h₁ v_ret = some v₁'⌝ -∗
    ⌜setHole v₂ h₂ .bot = some v₂'⌝ -∗
    locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁ -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂ -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁' ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂')) := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 %hs2 Hown1 Hown2
  ihave Hupd := lupd_loc_acc2 κ γt γf (E₁ := E) (E₂ := E) (F₁ := F) (F₂ := F)
    (.alloc id₁) (.alloc id₂) pty₁ pty₂ v₁ v₂
    (Q := fun w₁ w₂ => iprop(⌜w₁ = v₁' ∧ w₂ = v₂'⌝)) $$ Hown1 Hown2 [Hi1 Hi2 Hh1 Hh2]
  · iintro Hc1 Hc2 Hpool
    icases locCells_stack_hole_acc κ γt $$ Hi2 Hh2 Hc2 with ⟨Hbm, Hclose2⟩
    icases evalTyAppPreds_poly_refMut_to_bot_and_tok κ hgp γt p₂ ℓ v_ret $$ Hbm with ⟨Hbot, Htok⟩
    ihave Hc2' := Hclose2 $$ %.bot %v₂' %hs2 Hbot
    icases locCells_stack_hole_acc κ γt $$ Hi1 Hh1 Hc1 with ⟨Hloan, Hclose1⟩
    ihave #Haddr := evalTyAppPreds_ownPlace_loanMut_to_addr κ (.poly inner tyApps cArgs trArgs)
      γt p₁ ℓ $$ Hloan
    ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
    ihave Hc1' := Hclose1 $$ %v_ret %v₁' %hs1 Hret
    imodintro
    iexists v₁', v₂'
    iframe Hc1' Hc2' Hpool
    ipureintro; exact ⟨rfl, rfl⟩
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%w₁, %w₂, H1, H2, %heq1, %heq2⟩
  subst heq1; subst heq2
  iframe H1 H2

/-- End a mutable borrow where both `.loanMut ℓ` (at `h₁`) and `.borrowMut ℓ v_ret` (at `h₂`)
    reside in disjoint holes of the same stack slot `.alloc id`. -/
theorem reorg_endMutBorrow_same (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v_mid v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {h₁ h₂ : ValHole} {p₁ p₂ : MrPlace}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {v_ret : LLBCVal}
    (hdisj : ValHole.Disjoint h₁ h₂)
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v h₁
      (.poly inner tyApps cArgs trArgs) p₁ (.loanMut ℓ) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v h₂
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p₂ (.borrowMut ℓ v_ret) -∗
    ⌜setHole v h₂ .bot = some v_mid⌝ -∗
    ⌜setHole v_mid h₁ v_ret = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hh1 #Hh2 %hs2 %hs1 Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_two_hole_disjoint_acc κ γt hdisj.symm $$ Hinfo Hh2 Hh1 %hs2 Hcell with
    ⟨Hbm, Hcont⟩
  icases evalTyAppPreds_poly_refMut_to_bot_and_tok κ hgp γt p₂ ℓ v_ret $$ Hbm with ⟨Hbot, Htok⟩
  icases Hcont $$ Hbot with ⟨Hloan, Hclose1⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanMut_to_addr κ (.poly inner tyApps cArgs trArgs)
    γt p₁ ℓ $$ Hloan
  ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
  iapply Hclose1 $$ %v_ret %v' %hs1 Hret

/-- Create a fresh mutable borrow `.loanMut ℓ` (`ℓ ∉ L`) at `hole` in stack slot `.alloc id`,
    returning `(ℓ ↦addr p')`, updated `locOwn`, and detached `loanMutAppTok κ γt ℓ t' v'`. -/
theorem reorg_createMutBorrow_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v' -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (v_loan : LLBCVal),
          ⌜ℓ ∉ L ∧ setHole v hole (.loanMut ℓ) = some v_loan⌝ ∗
          (ℓ ↦addr p') ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loan ∗
          loanMutAppTok κ γt ℓ t' v')) := by
  iintro #Hinfo #Hhole Hown
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v' $$
    Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v
    hole t' p' v' $$ Hhole with %hnd
  ihave Hupd := lupd_loc_acc κ γt γf (E₁ := E) (E₂ := E) (F₁ := F) (F₂ := F)
    (.alloc id) pty v
    (Q := fun v_loan => iprop(∃ ℓ : Loan,
      ⌜ℓ ∉ L ∧ setHole v hole (.loanMut ℓ) = some v_loan⌝ ∗
      (ℓ ↦addr p') ∗ loanMutAppTok κ γt ℓ t' v')) $$ Hown [Hinfo Hhole]
  · iintro Hcell Hpool
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hv', Hclose⟩
    imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ, %hnot, #Haddr⟩
    obtain ⟨v_loan, hset⟩ := setHole_some_of_getHole hnd hget (.loanMut ℓ)
    icases evalTyAppPreds_ownPlace_fork_loanMut κ t' γt p' v' ℓ $$ Haddr Hv' with ⟨Hloan, Hv''⟩
    ihave Hcell' := Hclose $$ %(.loanMut ℓ) %v_loan %hset Hloan
    ihave Htok := loanMutAppTok_of_place κ γt $$ Haddr Hv''
    imodintro
    iexists v_loan
    iframe Hcell' Hpool
    iexists ℓ
    isplitr; · ipureintro; exact ⟨hnot, hset⟩
    iframe Haddr Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_loan, Hown', %ℓ, ⟨%hnot, %hset⟩, #Haddr, Htok⟩
  iexists ℓ, v_loan
  isplitr; · ipureintro; exact ⟨hnot, hset⟩
  iframe Haddr Hown' Htok

/-- Unconstrained fresh-loan variant of `reorg_createMutBorrow_cofinite`. -/
theorem reorg_createMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v' -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (v_loan : LLBCVal),
          ⌜setHole v hole (.loanMut ℓ) = some v_loan⌝ ∗
          (ℓ ↦addr p') ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loan ∗
          loanMutAppTok κ γt ℓ t' v')) := by
  iintro #Hinfo #Hhole Hown
  ihave Hupd := reorg_createMutBorrow_cofinite κ γt γf ([] : List Loan) $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%ℓ, %v_loan, ⟨_, %hset⟩, #Haddr, Hown', Htok⟩
  iexists ℓ, v_loan
  isplitr; · ipureintro; exact hset
  iframe Haddr Hown' Htok

/-- Root-only variant of `reorg_createMutBorrow` requiring no `alloc_info` witness. -/
theorem reorg_createMutBorrow_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal} :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (p : MrPlace),
          (ℓ ↦addr p) ∗
          locOwn (GF := GF) γf (.alloc id) pty (.loanMut ℓ) ∗
          loanMutTok κ γt ℓ pty v)) := by
  iintro Hown
  ihave Hinfo_upd := lupd_loc_stack_info κ γt γf (E := E) (F := F) id pty v $$ Hown
  iapply (LUpd_bind κ γt γf) $$ Hinfo_upd
  iintro ⟨Hown', %ba, %sz, %al, %rty, _, #Hinfo⟩
  ihave Hcr := reorg_createMutBorrow κ γt γf (E := E) (F := F)
    (hole := []) (t' := TyApp.ofPoly κ pty) (p' := stackPlace id ba) (v' := v) $$
    Hinfo [] Hown'
  · iapply HasHolePlace_nil
  iapply (LUpd_mono κ γt γf) $$ [] Hcr
  iintro ⟨%ℓ, %v_loan, %hset, #Haddr, Hown'', Htok⟩
  simp only [setHole_nil, Option.some.injEq] at hset
  subst hset
  iexists ℓ, (stackPlace id ba)
  rw [loanMutTok_eq_app]
  iframe Haddr Hown'' Htok

/-- End a shared borrow `.borrowShr ℓ` at `hole` in stack slot `.alloc id`, replacing it with `.bot`. -/
theorem reorg_endSharedBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align} {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Immutable inner)) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p' (.borrowShr ℓ) -∗
    ⌜setHole v hole .bot = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hb, Hclose⟩
  ihave Hbot := evalTyAppPreds_poly_refImm_to_bot κ hgp γt p' ℓ $$ Hb
  iapply Hclose $$ %.bot %v' %hset Hbot

/-- End a reserved borrow `.borrowRes ℓ` at `hole` in stack slot `.alloc id`, replacing it with `.bot`. -/
theorem reorg_endReservedBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align} {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p' (.borrowRes ℓ) -∗
    ⌜setHole v hole .bot = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hb, Hclose⟩
  ihave Hbot := evalTyAppPreds_poly_refMut_borrowRes_to_bot κ hgp γt p' ℓ $$ Hb
  iapply Hclose $$ %.bot %v' %hset Hbot

/-- End a shared loan `.loanShr ℓ snap` at `hole` in stack slot `.alloc id` using a full
    mutable token `loanMutAppTok κ γt ℓ t' v_ret`. -/
theorem reorg_endSharedLoan_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_ret : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole v_ret = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown Htok
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hshr, Hclose⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanShr_to_addr κ t' γt p' ℓ snap $$ Hshr
  ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Htok
  iapply Hclose $$ %v_ret %v' %hset Hret

/-- Convert a shared loan `.loanShr ℓ snap` at `hole` in stack slot `.alloc id` into
    `.loanMut ℓ` in 0 steps. -/
theorem reorg_loanShr_to_loanMut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole (.loanMut ℓ) = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hshr, Hclose⟩
  ihave Hmut := evalTyAppPreds_ownPlace_loanShr_to_loanMut κ t' γt p' ℓ snap $$ Hshr
  iapply Hclose $$ %(.loanMut ℓ) %v' %hset Hmut

/-- Activate a reserved borrow `.borrowRes ℓ` at `hole_b` in stack slot `.alloc id_b`
    in place into `.borrowMut ℓ v_ret`, consuming `loanMutAppTok κ γt ℓ (.poly inner ...) v_ret`. -/
theorem reorg_activateReserved_from_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id_b : AllocId} {pty_b : PolyTyId} {v_b v_b' : LLBCVal}
    {ba_b : Address} {sz_b : Size} {al_b : Align} {hole_b : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p_b : MrPlace}
    {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id_b .Stack ba_b sz_b al_b -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_b) (stackPlace id_b ba_b) v_b hole_b
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) -∗
    ⌜setHole v_b hole_b (.borrowMut ℓ v_ret) = some v_b'⌝ -∗
    locOwn (GF := GF) γf (.alloc id_b) pty_b v_b -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id_b) pty_b v_b') := by
  iintro #Hinfo #Hhole %hset Hown Htok
  iapply (lupd_loc_update κ γt γf (.alloc id_b) pty_b v_b v_b') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hres, Hclose⟩
  ihave Hbm := ownValPlace_borrowRes_to_borrowMut κ hgp γt p_b ℓ v_ret $$ Hres Htok
  iapply Hclose $$ %(.borrowMut ℓ v_ret) %v_b' %hset Hbm

/-- Two-slot reserved-borrow activation (after unsharing to `loanMutAppTok`): turns `.loanShr ℓ snap`
    at `h₁` in `.alloc id₁` into `.loanMut ℓ` and activates `.borrowRes ℓ` at `h₂` in `.alloc id₂`
    in place into `.borrowMut ℓ v_ret`, consuming `loanMutAppTok κ γt ℓ (.poly inner ...) v_ret`. -/
theorem reorg_activateReserved_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ : PolyTyId} {v₁ v₁' v₂ v₂' : LLBCVal}
    {ba₁ ba₂ : Address} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {h₁ h₂ : ValHole} {t₁ : TyApp} {p₁ p₂ : MrPlace}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {snap v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ -∗
    alloc_info (T := T) id₂ .Stack ba₂ sz₂ al₂ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₁) (stackPlace id₁ ba₁) v₁ h₁ t₁ p₁ (.loanShr ℓ snap) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) -∗
    ⌜setHole v₁ h₁ (.loanMut ℓ) = some v₁'⌝ -∗
    ⌜setHole v₂ h₂ (.borrowMut ℓ v_ret) = some v₂'⌝ -∗
    locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁ -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂ -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁' ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂')) := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 %hs2 Hown1 Hown2 Htok
  ihave H1 := reorg_loanShr_to_loanMut κ γt γf (E := E) (F := F) $$ Hi1 Hh1 %hs1 Hown1
  iapply (LUpd_bind κ γt γf) $$ H1
  iintro Hown1'
  ihave H2 := reorg_activateReserved_from_mut κ γt γf (E := E) (F := F) hgp $$
    Hi2 Hh2 %hs2 Hown2 Htok
  iapply (LUpd_mono κ γt γf) $$ [Hown1'] H2
  iintro Hown2'
  iframe Hown1' Hown2'

/-- Same-slot reserved-borrow activation over disjoint holes `hole_l, hole_b` in `.alloc id`:
    turns `.loanShr ℓ snap` at `hole_l` into `.loanMut ℓ` and activates `.borrowRes ℓ` at
    `hole_b` in place into `.borrowMut ℓ v_ret`, consuming `loanMutAppTok`. -/
theorem reorg_activateReserved_same_from_mut (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v_mid v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole_l hole_b : ValHole} {t_l : TyApp} {p_l p_b : MrPlace}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {snap v_ret : LLBCVal}
    (hdisj : ValHole.Disjoint hole_l hole_b)
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_l t_l p_l
      (.loanShr ℓ snap) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) -∗
    ⌜setHole v hole_l (.loanMut ℓ) = some v_mid⌝ -∗
    ⌜setHole v_mid hole_b (.borrowMut ℓ v_ret) = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhl #Hhb %hsl %hsb Hown Htok
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_two_hole_disjoint_acc κ γt hdisj $$ Hinfo Hhl Hhb %hsl Hcell with
    ⟨Hshr, Hcont⟩
  ihave Hmut := evalTyAppPreds_ownPlace_loanShr_to_loanMut κ t_l γt p_l ℓ snap $$ Hshr
  icases Hcont $$ Hmut with ⟨Hres, Hclose2⟩
  ihave Hbm := ownValPlace_borrowRes_to_borrowMut κ hgp γt p_b ℓ v_ret $$ Hres Htok
  iapply Hclose2 $$ %(.borrowMut ℓ v_ret) %v' %hsb Hbm

/-- Extract persistent `ℓ ↦addr p'` from `.loanShr ℓ snap` at `hole` in stack slot `.alloc id`
    without modifying `locOwn`. -/
theorem reorg_loanShr_addr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (iprop(locOwn (GF := GF) γf (.alloc id) pty v ∗ (ℓ ↦addr p'))) := by
  iintro #Hinfo #Hhole Hown
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p'
    (.loanShr ℓ snap) $$ Hhole with %hget
  iapply (lupd_loc_acc_fixed κ γt γf (.alloc id) pty v v) $$ Hown
  iintro Hcell Hpool
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hshr, Hclose⟩
  ihave #Haddr := evalTyAppPreds_ownPlace_loanShr_to_addr κ t' γt p' ℓ snap $$ Hshr
  ihave Hcell' := Hclose $$ %(.loanShr ℓ snap) %v %(setHole_getHole_id hget) Hshr
  imodintro
  iframe Hcell' Hpool Haddr

/-- Update the ghost snapshot inside `.loanShr ℓ snap` at `hole` in stack slot `.alloc id`
    to any `snap'`. -/
theorem ghost_update_inside_loanShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap snap' : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v hole (.loanShr ℓ snap') = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hshr, Hclose⟩
  ihave Hshr' := evalTyAppPreds_ownPlace_loanShr_swap κ t' γt p' ℓ snap snap' $$ Hshr
  iapply Hclose $$ %(.loanShr ℓ snap') %v' %hset Hshr'

/-! ### Shared Sub-borrow Rules in `LUpd` -/

/-- Cofinite shared sub-borrow lifted into `LUpd1`. -/
theorem reorg_subborrow_shr_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt q ℓ t v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
          loanShrAppTok κ γt q ℓ' t' v' ∗
          (loanShrAppTok κ γt q ℓ' t' v' -∗ loanShrAppTok κ γt q ℓ t v))) := by
  iintro #Hp #Hhole Htok
  iapply LUpd_bupd
  iapply shrValPlace_subborrow_shr_cofinite κ L $$ Hp Hhole Htok

/-- Unconstrained fresh-loan shared sub-borrow lifted into `LUpd1`. -/
theorem reorg_subborrow_shr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt q ℓ t v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ' : Loan, (ℓ' ↦addr p') ∗
          loanShrAppTok κ γt q ℓ' t' v' ∗
          (loanShrAppTok κ γt q ℓ' t' v' -∗ loanShrAppTok κ γt q ℓ t v))) := by
  iintro #Hp #Hhole Htok
  iapply LUpd_bupd
  iapply shrValPlace_subborrow_shr κ $$ Hp Hhole Htok

/-- Fractional split shared sub-borrow lifted into `LUpd1`, preserving the closing wand
    restoring `loanShrAppTok κ γt q₂ ℓ t v`. -/
theorem reorg_subborrow_shr_split_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q₁ q₂ : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan)
    (hfrac : Fractional (PROP := IProp GF) (fun q => (evalTyAppPreds κ t).shrPlace γt q p v)) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt (q₁ + q₂) ℓ t v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
          loanShrAppTok κ γt q₁ ℓ t v ∗
          loanShrAppTok κ γt q₂ ℓ' t' v' ∗
          (loanShrAppTok κ γt q₂ ℓ' t' v' -∗ loanShrAppTok κ γt q₂ ℓ t v))) := by
  iintro #Hp #Hhole Htok
  iapply LUpd_bupd
  iapply shrValPlace_subborrow_shr_split_cofinite κ L hfrac $$ Hp Hhole Htok

/-! ### Detached `loanMutAppTok` & `loanMutTok` Reorgs -/

/-- Focus `HasHolePlace` inside a detached `loanMutAppTok κ γt ℓ_root t_root v_root`. -/
theorem loanMutAppTok_hole_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' v' -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v_root hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        loanMutAppTok κ γt ℓ_root t_root v_new) := by
  iintro #Hroot #Hhole Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hv', Hclose⟩
  iframe Hv'
  iintro %u %v_new %hset Hu
  iapply loanMutAppTok_of_place κ γt $$ Hroot
  iapply Hclose $$ %u %v_new %hset Hu

/-- Focus `HasHolePlace` inside a detached polymorphic `loanMutTok κ γt ℓ_root pty_root v_root`. -/
theorem loanMutTok_hole_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' v' -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v_root hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        loanMutTok κ γt ℓ_root pty_root v_new) :=
  loanMutAppTok_hole_acc κ γt

/-- End `.loanMut ℓ` inside a detached `loanMutAppTok` using `loanMutAppTok κ γt ℓ t' v_ret`. -/
theorem loanMutAppTok_endMutBorrow_from_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {v_ret : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v_root hole v_ret = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok1 Htok2
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok1
  ihave Hown' := ownValPlace_endMutBorrow_from_mut κ $$ Hhole %hset Hown Htok2
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- End `.loanMut ℓ` inside a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_endMutBorrow_from_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {v_ret : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v_root hole v_ret = some v_root'⌝ -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      loanMutTok κ γt ℓ_root pty_root v_root' :=
  loanMutAppTok_endMutBorrow_from_mut κ γt

/-- Detach `.borrowMut ℓ v_in` at `hole` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_detachMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan} {v_in : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p'
      (.borrowMut ℓ v_in) -∗
    ⌜setHole v_root hole .bot = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' ∗
      loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in := by
  iintro #Hroot #Hhole %hset Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  icases ownValPlace_detachMutBorrow κ hgp $$ Hhole %hset Hown with ⟨Hown', Hsub⟩
  isplitr [Hsub]
  · iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'
  · iexact Hsub

/-- Detach `.borrowMut ℓ v_in` at `hole` inside a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_detachMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root v_root' : LLBCVal}
    {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan} {v_in : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole
      (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p' (.borrowMut ℓ v_in) -∗
    ⌜setHole v_root hole .bot = some v_root'⌝ -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
      loanMutTok κ γt ℓ_root pty_root v_root' ∗
      loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_in :=
  loanMutAppTok_detachMutBorrow κ γt hgp

/-- Reborrow (cofinite) at `hole` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_createMutBorrow_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' v' -∗
    loanMutAppTok κ γt ℓ_root t_root v_root ==∗
      ∃ (ℓ : Loan) (v_loan : LLBCVal),
        ⌜ℓ ∉ L ∧ setHole v_root hole (.loanMut ℓ) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        loanMutAppTok κ γt ℓ_root t_root v_loan ∗
        loanMutAppTok κ γt ℓ t' v' := by
  iintro #Hroot #Hhole Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  imod ownValPlace_createMutBorrow_cofinite κ L $$ Hhole Hown with
    ⟨%ℓ, %v_loan, %hmeta, #Haddr, Hown', Hsub⟩
  imodintro
  iexists ℓ, v_loan
  isplitr; · ipureintro; exact hmeta
  isplitr; · iexact Haddr
  isplitr [Hsub]
  · iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'
  · iexact Hsub

/-- Unconstrained fresh-loan reborrow inside a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_createMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' v' -∗
    loanMutTok κ γt ℓ_root pty_root v_root ==∗
      ∃ (ℓ : Loan) (v_loan : LLBCVal),
        ⌜setHole v_root hole (.loanMut ℓ) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        loanMutTok κ γt ℓ_root pty_root v_loan ∗
        loanMutAppTok κ γt ℓ t' v' := by
  iintro #Hroot #Hhole Htok
  simp only [loanMutTok_eq_app] at *
  imod loanMutAppTok_createMutBorrow_cofinite κ γt ([] : List Loan) $$ Hroot Hhole Htok with
    ⟨%ℓ, %v_loan, ⟨_, %hset⟩, #Haddr, Htok', Hsub⟩
  imodintro
  iexists ℓ, v_loan
  isplitr; · ipureintro; exact hset
  iframe Haddr Htok' Hsub

/-- End `.borrowShr ℓ` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_endSharedBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Immutable inner)) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p'
      (.borrowShr ℓ) -∗
    ⌜setHole v_root hole .bot = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  ihave Hown' := ownValPlace_endSharedBorrow κ hgp $$ Hhole %hset Hown
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- End `.borrowRes ℓ` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_endReservedBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p'
      (.borrowRes ℓ) -∗
    ⌜setHole v_root hole .bot = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  ihave Hown' := ownValPlace_endReservedBorrow κ hgp $$ Hhole %hset Hown
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- Activate `.borrowRes ℓ` in place into `.borrowMut ℓ v_ret` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_activateReserved_borrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p_b : MrPlace} {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p_b
      (.borrowRes ℓ) -∗
    ⌜setHole v_root hole (.borrowMut ℓ v_ret) = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok1 Htok2
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok1
  ihave Hown' := ownValPlace_activateReserved_borrow κ hgp $$ Hhole %hset Hown Htok2
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- End `.loanShr ℓ snap` inside a detached `loanMutAppTok` using `loanMutAppTok κ γt ℓ t' v_ret`. -/
theorem loanMutAppTok_endSharedLoan_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_ret : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v_root hole v_ret = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok1 Htok2
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok1
  ihave Hown' := ownValPlace_endSharedLoan_mut κ $$ Hhole %hset Hown Htok2
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- End `.loanShr ℓ snap` inside a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_endSharedLoan_mut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_ret : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v_root hole v_ret = some v_root'⌝ -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    loanMutAppTok κ γt ℓ t' v_ret -∗
      loanMutTok κ γt ℓ_root pty_root v_root' :=
  loanMutAppTok_endSharedLoan_mut κ γt

/-- Convert `.loanShr ℓ snap` to `.loanMut ℓ` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_loanShr_to_loanMut (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v_root hole (.loanMut ℓ) = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  ihave Hown' := ownValPlace_loanShr_to_loanMut κ $$ Hhole %hset Hown
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- Extract `ℓ ↦addr p'` from `.loanShr ℓ snap` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_loanShr_addr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root ∗ (ℓ ↦addr p') := by
  iintro #Hroot #Hhole Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  icases ownValPlace_loanShr_addr κ $$ Hhole Hown with ⟨Hown', #Haddr⟩
  isplitl [Hown']
  · iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'
  · iexact Haddr

/-- Update the ghost snapshot inside `.loanShr ℓ snap` in a detached `loanMutAppTok`. -/
theorem loanMutAppTok_ghost_update_inside_loanShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap snap' : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v_root hole (.loanShr ℓ snap') = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  ihave Hown' := ownValPlace_ghost_update_inside_loanShr κ $$ Hhole %hset Hown
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

/-- Update the ghost snapshot inside `.loanShr ℓ snap` in a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_ghost_update_inside_loanShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap snap' : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    ⌜setHole v_root hole (.loanShr ℓ snap') = some v_root'⌝ -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
      loanMutTok κ γt ℓ_root pty_root v_root' :=
  loanMutAppTok_ghost_update_inside_loanShr κ γt

/-- Transitivity / reborrow-collapse for detached `loanMutAppTok` at the same place & type:
    collapses `ℓ₀ ↦mut (.loanMut ℓ₁)` and `ℓ₁ ↦mut v_ret` directly into `ℓ₀ ↦mut v_ret` with no
    `ℓ₀ ↦addr p_root`, `HasHolePlace_nil`, or `setHole_nil` boilerplate. -/
theorem loanMutAppTok_trans (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ₀ ℓ₁ : Loan} {t : TyApp} {v_ret : LLBCVal} :
    loanMutAppTok κ γt ℓ₀ t (.loanMut ℓ₁) -∗
    loanMutAppTok κ γt ℓ₁ t v_ret -∗
      loanMutAppTok κ γt ℓ₀ t v_ret := by
  iintro H0 H1
  icases loanMutAppTok_addr κ γt ℓ₀ t (.loanMut ℓ₁) $$ H0 with ⟨%p, #Hp0, H0'⟩
  ihave Hloan := loanMutAppTok_at_place κ γt $$ Hp0 H0'
  ihave #Hp1 := evalTyAppPreds_ownPlace_loanMut_to_addr κ t γt p ℓ₁ $$ Hloan
  ihave Hret := loanMutAppTok_at_place κ γt $$ Hp1 H1
  iapply loanMutAppTok_of_place κ γt $$ Hp0 Hret

/-- Root-only end-borrow alias for `loanMutAppTok_trans`. -/
theorem loanMutAppTok_endMutBorrow_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ₀ ℓ₁ : Loan} {t : TyApp} {v_ret : LLBCVal} :
    loanMutAppTok κ γt ℓ₀ t (.loanMut ℓ₁) -∗
    loanMutAppTok κ γt ℓ₁ t v_ret -∗
      loanMutAppTok κ γt ℓ₀ t v_ret :=
  loanMutAppTok_trans κ γt

/-- Polymorphic wand variant of `loanMutAppTok_trans` for collapsing a reborrow `ℓ_inner`
    into an outer loan `ℓ_outer` at any return value `v_ret`. -/
theorem loanMutAppTok_reborrow_collapse (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_outer ℓ_inner : Loan} {t : TyApp} :
    loanMutAppTok κ γt ℓ_outer t (.loanMut ℓ_inner) -∗
      ∀ v_ret : LLBCVal, loanMutAppTok κ γt ℓ_inner t v_ret -∗
        loanMutAppTok κ γt ℓ_outer t v_ret := by
  iintro H0 %v_ret H1
  iapply loanMutAppTok_trans κ γt $$ H0 H1

/-- Cofinite mutable sub-borrow on a detached `loanMutAppTok` with a restoring wand:
    allocates `ℓ₁ ∉ L` at `hole_in`, returning `loanMutAppTok κ γt ℓ₁ t_sub v_sub` together with
    a wand plugging any `v_sub'` back into `hole_in` to restore `loanMutAppTok κ γt ℓ₀ t_outer`. -/
theorem loanMutAppTok_reborrow_wand_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ₀ : Loan} {p_root : MrPlace} {t_outer : TyApp} {v : LLBCVal}
    {hole_in : ValHole} {t_sub : TyApp} {p_sub : MrPlace} {v_sub : LLBCVal} (L : List Loan) :
    (ℓ₀ ↦addr p_root) -∗
    HasHolePlace κ t_outer p_root v hole_in t_sub p_sub v_sub -∗
    loanMutAppTok κ γt ℓ₀ t_outer v ==∗
      ∃ ℓ₁ : Loan, ⌜ℓ₁ ∉ L⌝ ∗ (ℓ₁ ↦addr p_sub) ∗
        loanMutAppTok κ γt ℓ₁ t_sub v_sub ∗
        (∀ v_sub' v_out, ⌜setHole v hole_in v_sub' = some v_out⌝ -∗
          loanMutAppTok κ γt ℓ₁ t_sub v_sub' -∗
          loanMutAppTok κ γt ℓ₀ t_outer v_out) := by
  iintro #Hroot #Hhole Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hsub, Hclose⟩
  imod loanAddrTok_alloc_cofinite (GF := GF) L p_sub with ⟨%ℓ₁, %hnot, #Haddr1⟩
  imodintro
  iexists ℓ₁
  isplitr; · ipureintro; exact hnot
  isplitr; · iexact Haddr1
  isplitl [Hsub]
  · iapply loanMutAppTok_of_place κ γt $$ Haddr1 Hsub
  · iintro %v_sub' %v_out %hset Htok1'
    ihave Hsub' := loanMutAppTok_at_place κ γt $$ Haddr1 Htok1'
    ihave Hout := Hclose $$ %v_sub' %v_out %hset Hsub'
    iapply loanMutAppTok_of_place κ γt $$ Hroot Hout

/-- Atomic two-slot reborrow + outer-borrow collapse for `p = &mut (*p).f` / `p = &mut *p`:
    detaches `.borrowMut ℓ₀ v` from `.alloc id_p`, creates a fresh mutable sub-borrow `ℓ₁ ∉ L`
    at subhole `hole_in` inside `(TyApp.ofPoly κ inner, p_outer, v)`, and collapses `ℓ₀` back
    into `hole_x` of `.alloc id_x`. -/
theorem reorg_reborrow_mut_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id_x id_p : AllocId} {pty_x pty_p inner : PolyTyId} {v_x v : LLBCVal}
    {ba_x : Address} {sz_x : Size} {al_x : Align}
    {hole_x hole_in : ValHole} {p_outer p_sub : MrPlace} {t_sub : TyApp} {v_sub : LLBCVal}
    {ℓ₀ : Loan} (L : List Loan)
    (hgp : getPolyTy? pc.bundle pty_p = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id_x .Stack ba_x sz_x al_x -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_x) (stackPlace id_x ba_x) v_x hole_x
      (TyApp.ofPoly κ inner) p_outer (.loanMut ℓ₀) -∗
    HasHolePlace κ (TyApp.ofPoly κ inner) p_outer v hole_in t_sub p_sub v_sub -∗
    locOwn (GF := GF) γf (.alloc id_x) pty_x v_x -∗
    locOwn (GF := GF) γf (.alloc id_p) pty_p (.borrowMut ℓ₀ v) -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ₁ : Loan) (v_in_loan v_x' : LLBCVal),
          ⌜ℓ₁ ∉ L ∧ setHole v hole_in (.loanMut ℓ₁) = some v_in_loan ∧
            setHole v_x hole_x v_in_loan = some v_x'⌝ ∗
          (ℓ₁ ↦addr p_sub) ∗
          locOwn (GF := GF) γf (.alloc id_x) pty_x v_x' ∗
          locOwn (GF := GF) γf (.alloc id_p) pty_p .bot ∗
          loanMutAppTok κ γt ℓ₁ t_sub v_sub)) := by
  iintro #Hinfo_x #Hhole_x #Hhole_in Hown_x Hown_p
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty_x) (stackPlace id_x ba_x) v_x hole_x
    (TyApp.ofPoly κ inner) p_outer (.loanMut ℓ₀) $$ Hhole_x with %hget_x
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty_x) (stackPlace id_x ba_x) v_x hole_x
    (TyApp.ofPoly κ inner) p_outer (.loanMut ℓ₀) $$ Hhole_x with %hnd_x
  ihave Hdet := reorg_detachMutBorrow_root κ γt γf (E := E) (F := F) hgp $$ Hown_p
  iapply (LUpd_bind κ γt γf) $$ Hdet
  rw [loanMutTok_eq_app]
  iintro ⟨Hbot_p, Htok0⟩
  ihave Hupd := lupd_loc_acc κ γt γf (E₁ := E) (E₂ := E) (F₁ := F) (F₂ := F)
    (.alloc id_x) pty_x v_x
    (Q := fun v_x' => iprop(∃ (ℓ₁ : Loan) (v_in_loan : LLBCVal),
      ⌜ℓ₁ ∉ L ∧ setHole v hole_in (.loanMut ℓ₁) = some v_in_loan ∧
        setHole v_x hole_x v_in_loan = some v_x'⌝ ∗
      (ℓ₁ ↦addr p_sub) ∗ loanMutAppTok κ γt ℓ₁ t_sub v_sub)) $$ Hown_x
    [Hinfo_x Hhole_x Hhole_in Htok0]
  · iintro Hcell_x Hpool
    icases locCells_stack_hole_acc κ γt $$ Hinfo_x Hhole_x Hcell_x with ⟨Hloan0, Hclose_x⟩
    ihave #Haddr0 := evalTyAppPreds_ownPlace_loanMut_to_addr κ (TyApp.ofPoly κ inner)
      γt p_outer ℓ₀ $$ Hloan0
    imod loanMutAppTok_createMutBorrow_cofinite κ γt L $$ Haddr0 Hhole_in Htok0 with
      ⟨%ℓ₁, %v_in_loan, ⟨%hnot, %hset_in⟩, #Haddr1, Htok0', Htok1⟩
    obtain ⟨v_x', hset_x⟩ := setHole_some_of_getHole hnd_x hget_x v_in_loan
    ihave Hown_in := loanMutAppTok_at_place κ γt $$ Haddr0 Htok0'
    ihave Hcell_x' := Hclose_x $$ %v_in_loan %v_x' %hset_x Hown_in
    imodintro
    iexists v_x'
    iframe Hcell_x' Hpool
    iexists ℓ₁, v_in_loan
    isplitr; · ipureintro; exact ⟨hnot, hset_in, hset_x⟩
    iframe Haddr1 Htok1
  iapply (LUpd_mono κ γt γf) $$ [Hbot_p] Hupd
  iintro ⟨%v_x', Hown_x', %ℓ₁, %v_in_loan, ⟨%hnot, %hset_in, %hset_x⟩, #Haddr1, Htok1⟩
  iexists ℓ₁, v_in_loan, v_x'
  isplitr; · ipureintro; exact ⟨hnot, hset_in, hset_x⟩
  iframe Haddr1 Hown_x' Hbot_p Htok1

/-- Root specialization (`hole_x = []`, `hole_in = []`) of `reorg_reborrow_mut_cofinite` for
    `p = &mut *p` on root slot `.alloc id_x`: requires no `alloc_info`, `HasHolePlace`, or
    `setHole` witnesses and directly yields `locOwn γf (.alloc id_x) inner (.loanMut ℓ₁)`. -/
theorem reorg_reborrow_mut_root_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id_x id_p : AllocId} {inner pty_p : PolyTyId} {ℓ₀ : Loan} {v : LLBCVal}
    (L : List Loan)
    (hgp : getPolyTy? pc.bundle pty_p = .ok (.Ref .Mutable inner)) :
    locOwn (GF := GF) γf (.alloc id_x) inner (.loanMut ℓ₀) -∗
    locOwn (GF := GF) γf (.alloc id_p) pty_p (.borrowMut ℓ₀ v) -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ₁ : Loan) (p_x : MrPlace),
          ⌜ℓ₁ ∉ L⌝ ∗
          (ℓ₁ ↦addr p_x) ∗
          locOwn (GF := GF) γf (.alloc id_x) inner (.loanMut ℓ₁) ∗
          locOwn (GF := GF) γf (.alloc id_p) pty_p .bot ∗
          loanMutTok κ γt ℓ₁ inner v)) := by
  iintro Hown_x Hown_p
  ihave Hinfo_upd := lupd_loc_stack_info κ γt γf (E := E) (F := F) id_x inner (.loanMut ℓ₀) $$ Hown_x
  iapply (LUpd_bind κ γt γf) $$ Hinfo_upd
  iintro ⟨Hown_x', %ba_x, %sz_x, %al_x, %rty_x, _, #Hinfo_x⟩
  ihave Hreb := reorg_reborrow_mut_cofinite κ γt γf (E := E) (F := F)
    (hole_x := []) (hole_in := []) (p_outer := stackPlace id_x ba_x)
    (p_sub := stackPlace id_x ba_x) (t_sub := TyApp.ofPoly κ inner) (v_sub := v) L hgp $$
    Hinfo_x [] [] Hown_x' Hown_p
  · iapply HasHolePlace_nil
  · iapply HasHolePlace_nil
  iapply (LUpd_mono κ γt γf) $$ [] Hreb
  iintro ⟨%ℓ₁, %v_in_loan, %v_x', ⟨%hnot, %hset_in, %hset_x⟩, #Haddr1, Hown_x'', Hbot_p, Htok1⟩
  simp only [setHole_nil, Option.some.injEq] at hset_in hset_x
  subst hset_in; subst hset_x
  iexists ℓ₁, (stackPlace id_x ba_x)
  isplitr; · ipureintro; exact hnot
  rw [loanMutTok_eq_app]
  iframe Haddr1 Hown_x'' Hbot_p Htok1

/-- Mutable dual of `reorg_subborrow_shr_cofinite` for parameter reborrows: detaches
    `locOwn γf (.alloc id_p) pty_p (.borrowMut ℓ₀ v)` and sub-borrows at `hole_in`, returning
    `ℓ₁ ∉ L`, `.alloc id_p` set to `.bot`, `loanMutAppTok κ γt ℓ₁ t_sub v_sub`, and a closing
    wand restoring `loanMutAppTok κ γt ℓ₀ (TyApp.ofPoly κ inner) v_out`. -/
theorem reorg_reborrow_mut_wand_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id_p : AllocId} {pty_p inner : PolyTyId}
    {ℓ₀ : Loan} {p_root : MrPlace} {v : LLBCVal}
    {hole_in : ValHole} {t_sub : TyApp} {p_sub : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hgp : getPolyTy? pc.bundle pty_p = .ok (.Ref .Mutable inner)) :
    (ℓ₀ ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ inner) p_root v hole_in t_sub p_sub v_sub -∗
    locOwn (GF := GF) γf (.alloc id_p) pty_p (.borrowMut ℓ₀ v) -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ₁ : Loan, ⌜ℓ₁ ∉ L⌝ ∗ (ℓ₁ ↦addr p_sub) ∗
          locOwn (GF := GF) γf (.alloc id_p) pty_p .bot ∗
          loanMutAppTok κ γt ℓ₁ t_sub v_sub ∗
          (∀ v_sub' v_out, ⌜setHole v hole_in v_sub' = some v_out⌝ -∗
            loanMutAppTok κ γt ℓ₁ t_sub v_sub' -∗
            loanMutAppTok κ γt ℓ₀ (TyApp.ofPoly κ inner) v_out))) := by
  iintro #Hroot #Hhole Hown
  ihave Hdet := reorg_detachMutBorrow_root κ γt γf (E := E) (F := F) hgp $$ Hown
  iapply (LUpd_bind κ γt γf) $$ Hdet
  rw [loanMutTok_eq_app]
  iintro ⟨Hbot, Htok⟩
  ihave Hreb0 := loanMutAppTok_reborrow_wand_cofinite κ γt L $$ Hroot Hhole Htok
  ihave Hreb := LUpd_bupd (κ := κ) (γt := γt) (γf := γf) (E := E) (F := F) $$ Hreb0
  iapply (LUpd_mono κ γt γf) $$ [Hbot] Hreb
  iintro ⟨%ℓ₁, %hnot, #Haddr1, Htok1, Hwand⟩
  iexists ℓ₁
  isplitr; · ipureintro; exact hnot
  iframe Haddr1 Hbot Htok1 Hwand

/-! ### Anonymous Ghost Slot Rules (`.anon u`) -/

/-- Detach a root `.borrowMut ℓ v_in` from an anonymous ghost slot `.anon u`, setting
    `.anon u` to `.bot` and returning `loanMutTok κ γt ℓ inner v_in`. -/
theorem reorg_anon_detachMutBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {u : Unnamed} {pty inner : PolyTyId} {ℓ : Loan} {v_in : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty = .ok (.Ref .Mutable inner)) :
    locOwn (GF := GF) γf (.anon u) pty (.borrowMut ℓ v_in) -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.anon u) pty .bot ∗ loanMutTok κ γt ℓ inner v_in)) := by
  iintro Hown
  iapply (lupd_loc_acc_fixed κ γt γf (E₁ := E) (E₂ := E) (F₁ := F) (F₂ := F)
    (.anon u) pty (.borrowMut ℓ v_in) .bot) $$ Hown
  simp only [locCells_anon, ownValNoAddrOpt]
  iintro Hna Hpool
  cases hres : κ.resolvePoly? pty false 64 with
  | error e =>
    have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ pty) false 64 = .error e :=
      (TyApp.resolve?_ofPoly pc κ pty false 64).trans hres
    have hf : ownValNoAddr κ γt pty (.borrowMut ℓ v_in) = iprop(⌜False⌝) := by
      unfold ownValNoAddr
      rw [evalTyAppPreds_ownNoAddr]
      change evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.ofPoly κ pty) γt (.borrowMut ℓ v_in) 64 =
        iprop(⌜False⌝)
      unfold TyApp.ofPoly at h1 ⊢
      rw [evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true, h1]
    rw [hf]
    icases Hna with %h; cases h
  | ok rty =>
    rw [ownValNoAddr_refMut κ hres hgp γt ℓ v_in]
    icases Hna with ⟨%p', #Haddr, Hin⟩
    imodintro
    isplitr; · itrivial
    iframe Hpool
    iapply loanMutTok_of_place κ γt $$ Haddr Hin

/-- Clear a root `.borrowShr ℓ` in anonymous ghost slot `.anon u` to `.bot`. -/
theorem reorg_anon_endSharedBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {u : Unnamed} {pty : PolyTyId} {ℓ : Loan} :
    locOwn (GF := GF) γf (.anon u) pty (.borrowShr ℓ) -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.anon u) pty .bot) := by
  iintro Hown
  iapply (lupd_loc_update κ γt γf (.anon u) pty (.borrowShr ℓ) .bot) $$ Hown
  iintro _
  simp only [locCells_anon, ownValNoAddrOpt_bot]
  itrivial

/-- Clear a root `.borrowRes ℓ` in anonymous ghost slot `.anon u` to `.bot`. -/
theorem reorg_anon_endReservedBorrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {u : Unnamed} {pty : PolyTyId} {ℓ : Loan} :
    locOwn (GF := GF) γf (.anon u) pty (.borrowRes ℓ) -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.anon u) pty .bot) := by
  iintro Hown
  iapply (lupd_loc_update κ γt γf (.anon u) pty (.borrowRes ℓ) .bot) $$ Hown
  iintro _
  simp only [locCells_anon, ownValNoAddrOpt_bot]
  itrivial

/-- End a mutable borrow where `.loanMut ℓ` is at `hole` in stack slot `.alloc id` and
    `.borrowMut ℓ v_ret` is at root of anonymous ghost slot `.anon u`. -/
theorem reorg_endMutBorrow_anon (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {u : Unnamed} {pty pty_ref inner : PolyTyId}
    {v v' : LLBCVal} {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {p' : MrPlace} {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty_ref = .ok (.Ref .Mutable inner)) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole
      (TyApp.ofPoly κ inner) p' (.loanMut ℓ) -∗
    ⌜setHole v hole v_ret = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    locOwn (GF := GF) γf (.anon u) pty_ref (.borrowMut ℓ v_ret) -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id) pty v' ∗
          locOwn (GF := GF) γf (.anon u) pty_ref .bot)) := by
  iintro #Hinfo #Hhole %hset Hstack Hanon
  ihave Hdet := reorg_anon_detachMutBorrow κ γt γf (E := E) (F := F) hgp $$ Hanon
  iapply (LUpd_bind κ γt γf) $$ Hdet
  rw [loanMutTok_eq_app]
  iintro ⟨Hanon_bot, Htok⟩
  ihave Hend := reorg_endMutBorrow_from_mut κ γt γf (E := E) (F := F) $$
    Hinfo Hhole %hset Hstack Htok
  iapply (LUpd_mono κ γt γf) $$ [Hanon_bot] Hend
  iintro Hstack'
  iframe Hstack' Hanon_bot

end FrameReorgs

end LLBC
