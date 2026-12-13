/-
  Leaf `endAbs` (`M51`), Partial `BackTree` Post-Stripping & Multi-Child Partition,
  and DAG `endAbsDag` Firing & Routing (`Aeneas.IrisWP.OwnStateAbs`, Milestone `M47b`).

  Builds on `Proofs.Aeneas.IrisWP.OwnStateBackDag`:
  - **Section 1**: Leaf `endAbs` (`childIds = []` or `!outSyms.any (·.2.2.hasBorrows)`) whole-DAG
      firing (`InterpAbsDag_endAbs_fire`, including `ReleaseAbsEntriesSyms` ancestor `.projLoans` /
      `.symProj` cancellation updates).
  - **Section 2**: Partial `BackTree` post-stripping (`BackTree.stripFiredPosts`), multi-child
      partition (`BackTree.partitionForChild`, `BackTree_partition_single`,
      `BackTree_partition_multiChild`), and Stage-2 per-child `.seq (.preWrap copyProjToLoanInner ...)`
      routing (`BackTree_seq_preWrap_child`, `execEndAbsBackScoped`).
  - **Section 3**: Whole-DAG `endAbsDag` (`childIds ≠ []`) partial firing, child `.projLoans` deposit,
      and peer-bypass-preserving `InterpAbsDag_endAbsDag_fire` (`M52`).
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsPartition

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Leaf `endAbs` (`InterpAbsDag_endAbs_fire`, `M51`) -/

section LeafEndAbsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absInKeysOfEntry_eq_nil_of_isActiveLoan_false {e : AbsProjEntry}
    (h : e.isActiveLoan = false) :
    absInKeysOfEntry e = [] := by
  cases e with
  | loanMut _ _ | projLoans _ _ _ => simp [AbsProjEntry.isActiveLoan] at h
  | symProj _ _ _ il =>
    cases il
    · rfl
    · simp [AbsProjEntry.isActiveLoan] at h
  | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absInKeys_eq_nil_of_hasNoLoans {A : RegionAbs} (h : A.hasNoLoans = true) :
    absInKeys A = [] := by
  rw [RegionAbs.hasNoLoans_iff] at h
  suffices aux : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.isActiveLoan = false) →
      es.flatMap absInKeysOfEntry = [] from aux A.entries h
  intro es; induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro hes
    simp only [List.flatMap_cons, absInKeysOfEntry_eq_nil_of_isActiveLoan_false (hes e (.head _)),
      List.nil_append]
    exact ih fun g hg => hes g (.tail _ hg)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absInKeys_eq_nil_of_canEndNow {A : RegionAbs} (h : A.canEndNow = true) :
    absInKeys A = [] :=
  absInKeys_eq_nil_of_hasNoLoans ((RegionAbs.canEndNow_iff A).mp h).2.1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bindReleasedMutSyms?_eq_self_of_noLoanInner {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ {outSyms : List (LLBC.Loan × SymId × SymTy)} {m m' : SlotValMap ctx} {Γ Γ' : SymValEnv ctx},
      (∀ p ∈ outSyms, p.2.2.hasBorrows = true →
        ∀ r ∈ p.2.2.allRegions.eraseDups.filter (· != .erased),
          ∀ ty_r, p.2.2.giveBackSlotTy? [r] = some ty_r → m (.loanInner p.1 r) = none) →
      bindReleasedMutSyms? ctx m Γ outSyms = some (m', Γ') →
      m' = m
  | [], m, m', Γ, Γ', _, hb => by
    simp only [bindReleasedMutSyms?, Option.some.injEq, Prod.mk.injEq] at hb
    exact hb.1.symm
  | (ℓ, σ, ty) :: rest, m, m', Γ, Γ', hno, hb => by
    simp only [bindReleasedMutSyms?] at hb
    cases hg : m.getTyped? (.loan ℓ) ty with
    | none => rw [hg] at hb; cases hb
    | some a =>
      rw [hg] at hb; dsimp only at hb
      cases hbor : ty.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hb
        exact bindReleasedMutSyms?_eq_self_of_noLoanInner ctx
          (fun p hp => hno p (.tail _ hp)) hb
      · simp only [hbor, ↓reduceIte] at hb
        have hno_hd := hno (ℓ, σ, ty) (.head _) hbor
        have hm1 : (ty.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc r =>
            match ty.giveBackSlotTy? [r] with
            | some ty_r =>
              match m.getTyped? (.loanInner ℓ r) ty_r with
              | some a_r => acc.insert (.proj σ r) ty_r a_r
              | none => acc
            | none => acc) m = m := by
          suffices aux : ∀ (rs : List RegionVar) (acc : SlotValMap ctx),
              (∀ r ∈ rs, ∀ ty_r, ty.giveBackSlotTy? [r] = some ty_r → m (.loanInner ℓ r) = none) →
              acc = m →
              (rs.foldl (fun acc₂ r =>
                match ty.giveBackSlotTy? [r] with
                | some ty_r =>
                  match m.getTyped? (.loanInner ℓ r) ty_r with
                  | some a_r => acc₂.insert (.proj σ r) ty_r a_r
                  | none => acc₂
                | none => acc₂) acc) = m from aux _ m hno_hd rfl
          intro rs; induction rs with
          | nil => intro acc _ h; exact h
          | cons r rs ihr =>
            intro acc hnr hacc; simp only [List.foldl_cons]
            refine ihr _ (fun r' hr' => hnr r' (.tail _ hr')) ?_
            cases hgb : ty.giveBackSlotTy? [r] with
            | none => exact hacc
            | some ty_r =>
              have hm0 := hnr r (.head _) ty_r hgb
              have hget0 : m.getTyped? (.loanInner ℓ r) ty_r = none := by
                unfold SlotValMap.getTyped?; rw [hm0]
              simp only [hget0, hacc]
        exact bindReleasedMutSyms?_eq_self_of_noLoanInner ctx
          (fun p hp => hno p (.tail _ hp))
          ((congrArg (fun x => bindReleasedMutSyms? ctx x (Γ.insert σ ty a) rest) hm1).symm.trans hb)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem releaseAbsEntriesSyms_noChildren_preserves {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω_mid : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms Ω_mid)
    (hno : ∀ C ∈ Ω₀.abs, aid ∉ C.parents) :
    (∀ p ∈ outSyms, p.2.2.hasBorrows = true → ∀ r ∈ p.2.2.allRegions, r = .erased) ∧
    (∀ C ∈ Ω_mid.abs, aid ∉ C.parents) := by
  induction hrel with
  | nil _ => exact ⟨(fun _ h => by cases h), hno⟩
  | borrowShr _ _ ih => exact ih (by simpa using hno)
  | @borrowMut Ω_cur _ ℓ _ ty _ _ u σ _ _ _ _ _ hcover _ ih =>
    have hno1 : ∀ C ∈ (Ω_cur.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).abs, aid ∉ C.parents := by
      simpa using hno
    have hdep : ∀ abs : List RegionAbs, (∀ C ∈ abs, aid ∉ C.parents) →
        depositChildProjLoans aid σ ty abs = abs := fun abs habs => by
      unfold depositChildProjLoans
      refine list_map_eq_self _ abs fun C hC => ?_
      simp [List.contains_eq_mem, habs C hC]
    have hno_next : ∀ C ∈ (let Ω₁ := Ω_cur.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
        if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁).abs,
        aid ∉ C.parents := by
      dsimp only
      split
      · rw [hdep _ hno1]; exact hno1
      · exact hno1
    have ih' := ih hno_next
    refine ⟨(fun p hp hbor r hr => ?_), ih'.2⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · have hc := hcover hbor
      simp only [childProjLoansCover, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc r hr with rfl | hcnt
      · rfl
      · have hpos : 0 < Ω_cur.abs.countP (fun A_c => A_c.parents.contains aid && A_c.regions.contains r) := by
          omega
        obtain ⟨C, hC, hCp⟩ := List.countP_pos_iff.mp hpos
        simp only [Bool.and_eq_true, List.contains_eq_mem] at hCp
        exact absurd (decide_eq_true_eq.mp hCp.1) (hno C hC)
    · exact ih'.1 p htl hbor r hr
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
    refine ih fun C hC => ?_
    simp only [SymState.updateAbsEntries, List.mem_map] at hC
    rcases hC with ⟨B, hB, rfl⟩
    split <;> exact hno B hB

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem absInKeys_remove_mid_perm (pre : List AbsProjEntry) (e : AbsProjEntry)
    (suf : List AbsProjEntry) :
    ∀ q, (absInKeys { id := 0, entries := pre ++ suf } ++ absInKeysOfEntry e).count q =
      (absInKeys { id := 0, entries := pre ++ [e] ++ suf }).count q := fun q => by
  simp only [absInKeys, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.count_append]
  omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem absOutKeys_remove_projLoan_eq (pre : List AbsProjEntry) (e : AbsProjEntry)
    (suf : List AbsProjEntry) (ho : absOutKeysOfEntry e = []) :
    absOutKeys { id := 0, entries := pre ++ suf } =
      absOutKeys { id := 0, entries := pre ++ [e] ++ suf } := by
  simp only [absOutKeys, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    ho, List.append_nil]

private theorem interpAbsEntriesF_drop_projLoan_or_symProj
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry)
    (he : (∃ σ ty R, e = .projLoans σ ty R) ∨ (∃ σ ty R, e = .symProj σ ty R true))
    (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ suf) (fs.take pre.length ++ fs.drop (pre.length + 1)) := by
  have h1 : pre ++ [e] ++ suf = pre ++ (e :: suf) := by simp [List.append_assoc]
  rw [h1]
  iintro Hent
  icases (InterpAbsEntriesF_append_split env L Γ Γ_symB S γt pre (e :: suf) fs) $$ Hent with
    ⟨%f_pre, %fs_rest, %⟨hfs, hlp, _⟩, Hpre, Hrest⟩
  cases fs_rest with
  | nil =>
    irevert Hrest; unfold InterpAbsEntriesF
    iintro ⟨%hl, _⟩
    simp at hl
  | cons f f_suf =>
    icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e suf f f_suf).mp $$ Hrest with ⟨He, Hsuf⟩
    have htake : fs.take pre.length = f_pre := by
      rw [hfs, hlp]; exact List.take_left
    have hdrop : fs.drop (pre.length + 1) = f_suf := by
      rw [hfs, hlp]
      clear hfs hlp
      induction f_pre with
      | nil => simp
      | cons _ tl ih => simp
    rw [htake, hdrop]
    have hemp : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF} emp := by
      rcases he with ⟨σ, ty, R, rfl⟩ | ⟨σ, ty, R, rfl⟩ <;>
        (unfold InterpAbsEntryF; iintro _; itrivial)
    ihave _ := hemp $$ He
    iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf f_pre f_suf hlp).mpr
    iframe Hpre Hsuf

section AncDrop

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symState_findAbs?_mem_unique {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    A ∈ Ω.abs ∧ A.id = aid ∧ (∀ B ∈ Ω.abs, B.id = aid → B = A) := by
  have hmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hid : (A.id == aid) = true := List.find?_some (p := fun B : RegionAbs => B.id == aid) hA
  refine ⟨hmem, beq_iff_eq.mp hid, fun B hB hBid => ?_⟩
  refine Classical.byContradiction fun hne => ?_
  have hlen : 2 ≤ Ω.abs.countP (fun C => C.id == aid) := by
    suffices aux : ∀ l : List RegionAbs, A ∈ l → B ∈ l → 2 ≤ l.countP (fun C => C.id == aid) from
      aux Ω.abs hmem hB
    intro l hAl hBl; induction l with
    | nil => cases hBl
    | cons C Cs ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hBl with rfl | hBs
      · have hA_tl : A ∈ Cs := (List.mem_cons.mp hAl).resolve_left (Ne.symm hne)
        have hpos : 0 < Cs.countP (fun D => D.id == aid) :=
          List.countP_pos_iff.mpr ⟨A, hA_tl, hid⟩
        simp only [beq_iff_eq.mpr hBid, ↓reduceIte]; omega
      · rcases List.mem_cons.mp hAl with rfl | hAs
        · have hpos : 0 < Cs.countP (fun D => D.id == aid) :=
            List.countP_pos_iff.mpr ⟨B, hBs, beq_iff_eq.mpr hBid⟩
          simp only [hid, ↓reduceIte]; omega
        · have := ih hAs hBs; omega
  have hle : Ω.abs.countP (fun C => C.id == aid) ≤ 1 := huniq
  omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updateAbs_const_eq_updateAbsEntries {Ω : SymState} {ancId : AbsId} {A_anc : RegionAbs}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (es' : List AbsProjEntry) :
    Ω.updateAbs ancId (fun _ => { A_anc with entries := es' }) = Ω.updateAbsEntries ancId es' := by
  obtain ⟨_, _, huniqB⟩ := symState_findAbs?_mem_unique hanc huniq
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [SymState.updateAbs, SymState.updateAbsEntries, SymState.mk.injEq, true_and]
  suffices aux : ∀ l : List RegionAbs, (∀ B ∈ l, B.id = ancId → B = A_anc) →
      l.map (fun A => if A.id == ancId then { A_anc with entries := es' } else A) =
      l.map (fun A => if A.id == ancId then { A with entries := es' } else A) from aux abs huniqB
  intro l; induction l with
  | nil => intro _; rfl
  | cons B Bs ih =>
    intro hl
    simp only [List.map_cons]
    have ih' := ih fun C hC hCid => hl C (.tail _ hC) hCid
    by_cases hB : B.id = ancId
    · have hBeq := hl B (.head _) hB
      subst hBeq
      simp only [beq_iff_eq.mpr hB, ↓reduceIte]
      exact congrArg (_ :: ·) ih'
    · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (B :: ·) ih'

/-- Extract the pure invariants from `InterpAbsDag` while preserving `InterpAbsDag` intact. -/
theorem InterpAbsDag_extract_pure
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      ⌜SlotMapAllFired env_exec.slots firedKeysAll ∧
        SlotMapDisjoint env_exec.slots unfiredReservedKeys ∧
        (∀ k ∈ allUnfiredReservedKeys absMeta Ω.abs, k ∈ unfiredReservedKeys) ∧
        (∀ A ∈ Ω.abs, ∀ b ∈ (absMeta A.id).bypassReqs,
          (∀ k ∈ b.1, k ∈ firedKeysAll) ∨ (∃ B ∈ Ω.abs, b ∈ (absMeta B.id).ownedBypasses))⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys Ω env_exec := by
  unfold InterpAbsDag
  iintro ⟨%hp, Hwire, Hlist⟩
  isplitr; · ipureintro; exact hp
  isplitr; · ipureintro; exact hp
  iframe Hwire Hlist

/-- Remove a cancelled `.projLoans` or `.symProj` entry from an ancestor abstraction `ancId` inside
    `InterpAbsDag`, moving its `absInKeysOfEntry` pairs into `(absMeta ancId).wireIn` and dropping its
    fraction entry from `F_abs ancId` (`isDirect = true` or `false`). -/
theorem InterpAbsDag_drop_anc_projEntry
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry} {e : AbsProjEntry}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hentries : A_anc.entries = pre ++ [e] ++ suf)
    (he : (∃ σ ty R, e = .projLoans σ ty R) ∨ (∃ σ ty R, e = .symProj σ ty R true)) :
    let fs' := (F_abs ancId).take pre.length ++ (F_abs ancId).drop (pre.length + 1)
    let mt' : AbsDagMeta := { absMeta ancId with wireIn := absInKeysOfEntry e ++ (absMeta ancId).wireIn }
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes
        (fun id => if id == ancId then fs' else F_abs id)
        (fun id => if id == ancId then mt' else absMeta id)
        firedKeysAll unfiredReservedKeys wireKeys
        (Ω.updateAbsEntries ancId (pre ++ suf)) env_exec := by
  intro fs' mt'
  have ho : absOutKeysOfEntry e = [] := by
    rcases he with ⟨σ, ty, R, rfl⟩ | ⟨σ, ty, R, rfl⟩ <;> rfl
  obtain ⟨hmem_anc, hid_anc, _⟩ := symState_findAbs?_mem_unique hanc huniq
  refine (InterpAbsDag_extract_pure env ctx bridge MSpecs).trans ?_
  iintro ⟨%⟨_hall, hdisj, hcov, hbyp⟩, Hdag⟩
  icases (InterpAbsDag_focus_abs env ctx bridge MSpecs hanc huniq) $$ Hdag with ⟨Hspec, Hclose⟩
  icases (InterpAbsBackSpec_entries_len_eq env ctx bridge L Γ Γ_symB S γt slotRes MSpecs) $$ Hspec with
    ⟨%hlen_orig, Hspec⟩
  have hlen' : ({ A_anc with entries := pre ++ suf }.entries).length = fs'.length := by
    rw [hentries, List.length_append, List.length_append, List.length_singleton] at hlen_orig
    dsimp only [fs']
    simp only [List.length_append, List.length_take, List.length_drop, ← hlen_orig]
    omega
  have hin_cnt : ∀ q,
      (absInKeys { A_anc with entries := pre ++ suf } ++ mt'.wireIn).count q =
      (absInKeys A_anc ++ (absMeta ancId).wireIn).count q := fun q => by
    dsimp only [mt', absInKeys]
    rw [hentries]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append]
    omega
  have hout_cnt : ∀ q,
      (absOutKeys { A_anc with entries := pre ++ suf } ++ mt'.wireOut).count q =
      (absOutKeys A_anc ++ (absMeta ancId).wireOut).count q := fun q => by
    dsimp only [mt', absOutKeys]
    rw [hentries]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, ho,
      List.append_nil, List.count_append]
  have hEnt : InterpAbsEntriesF env L Γ Γ_symB S γt A_anc.entries (F_abs ancId) ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt { A_anc with entries := pre ++ suf }.entries fs' := by
    rw [hentries]; exact interpAbsEntriesF_drop_projLoan_or_symProj env L Γ Γ_symB S γt pre e suf he _
  ihave Hspec' := InterpAbsBackSpec_retarget_inOut env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    hlen' hin_cnt hout_cnt hEnt $$ Hspec
  rw [← updateAbs_const_eq_updateAbsEntries hanc huniq (pre ++ suf)]
  have hins_eq : env_exec.insertBack ancId (env_exec.backs ancId) = env_exec := by
    cases env_exec
    simp only [SymExecEnv.insertBack, SymExecEnv.mk.injEq, _root_.true_and]
    funext id
    by_cases h : id == ancId
    · have heq := beq_iff_eq.mp h; subst heq; simp
    · simp [h]
  conv => rhs; rw [← hins_eq]
  iapply Hclose $$ %{ A_anc with entries := pre ++ suf } %fs' %mt' %(env_exec.backs ancId)
    %unfiredReservedKeys [] Hspec'
  · ipureintro
    refine ⟨hid_anc, hdisj, (fun k hk => hcov k (List.mem_flatMap.mpr ⟨A_anc, hmem_anc, hid_anc.symm ▸ hk⟩)),
      (fun k hk => ?_), (fun b hb => Or.inr hb), (fun b hb => ?_)⟩
    · simp only [allUnfiredReservedKeys, SymState.removeAbs, List.mem_flatMap, List.mem_filter,
        bne_iff_ne] at hk
      rcases hk with ⟨B, ⟨hB, _⟩, hkB⟩
      exact hcov k (List.mem_flatMap.mpr ⟨B, hB, hkB⟩)
    · rcases hbyp A_anc hmem_anc b (hid_anc.symm ▸ hb) with hf | ⟨C, hC, hco⟩
      · exact Or.inl hf
      · by_cases hCA : C.id = ancId
        · rw [hCA] at hco; exact Or.inr (Or.inl hco)
        · exact Or.inr (Or.inr ⟨C, by simp [SymState.removeAbs, List.mem_filter, hC, hCA], hco⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem depositChildProjLoans_eq_self_of_all_erased
    (aid : AbsId) (σ : SymId) (ty : SymTy)
    (her : ∀ r ∈ ty.allRegions, r = .erased) :
    ∀ abs : List RegionAbs, depositChildProjLoans aid σ ty abs = abs := by
  intro abs; unfold depositChildProjLoans
  refine list_map_eq_self _ abs fun A_c _ => ?_
  split
  · have hemp : childProjRegs ty A_c = [] := by
      unfold childProjRegs
      suffices hfil : A_c.regions.filter (fun ρ => ρ != .erased && ty.containsRegion ρ) = [] by
        rw [hfil]; rfl
      refine List.filter_eq_nil_iff.mpr fun ρ _ hc => ?_
      simp only [Bool.and_eq_true, bne_iff_ne, SymTy.containsRegion_iff_mem_allRegions] at hc
      exact hc.1 (her ρ hc.2)
    simp [hemp]
  · rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symState_rel_noDeposits_abs_preserve {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω_mid : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    (_hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms Ω_mid)
    (hnoBor : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → ∀ r ∈ p.2.2.allRegions, r = .erased) :
    ∀ ℓ σ ty, (ℓ, σ, ty) ∈ outSyms → ty.hasBorrows = true → ∀ abs, depositChildProjLoans aid σ ty abs = abs :=
  fun _ σ ty hm hbor => depositChildProjLoans_eq_self_of_all_erased aid σ ty (hnoBor _ hm hbor)

/-- Thread `InterpAbsDag` across `ReleaseAbsEntriesSyms` when no child `.projLoans` are deposited
    (`childIds = []` or `!outSyms.any (·.2.2.hasBorrows)`), updating ancestor `.projLoans`/`.symProj`
    removals cleanly. -/
theorem InterpAbsDag_release_anc_of_rel_noDeposits
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {env_exec : SymExecEnv ctx} {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω_mid : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {F_abs : AbsId → List AbsEntryFrac} {absMeta : AbsId → AbsDagMeta}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms Ω_mid)
    (hno : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → ∀ r ∈ p.2.2.allRegions, r = .erased) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω₀ env_exec ⊢@{IProp GF}
      ∃ (F_abs' : AbsId → List AbsEntryFrac) (absMeta' : AbsId → AbsDagMeta),
        ⌜∀ id, (absMeta' id).isDirect = (absMeta id).isDirect ∧
          (absMeta' id).firedSet = (absMeta id).firedSet ∧
          (absMeta' id).guardKeys = (absMeta id).guardKeys ∧
          (absMeta' id).cancelKeys = (absMeta id).cancelKeys ∧
          (absMeta' id).writtenKeys = (absMeta id).writtenKeys ∧
          (absMeta' id).wireOut = (absMeta id).wireOut ∧
          (absMeta' id).bypassReqs = (absMeta id).bypassReqs ∧
          (absMeta' id).ownedBypasses = (absMeta id).ownedBypasses⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs' absMeta'
          firedKeysAll unfiredReservedKeys wireKeys Ω_mid env_exec := by
  induction hrel generalizing F_abs absMeta with
  | nil _ =>
    iintro Hdag
    iexists F_abs, absMeta
    isplitr; · ipureintro; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · iexact Hdag
  | @borrowShr Ω_cur _ ℓ ty _ _ u _ _ ih =>
    have ih' := ih (F_abs := F_abs) (absMeta := absMeta) hno
    iintro Hdag
    have heq_abs : (Ω_cur.setAnon u (.borrowShr ℓ ty)).abs = Ω_cur.abs := rfl
    have hdag1 : InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys Ω_cur env_exec ⊢@{IProp GF}
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
          firedKeysAll unfiredReservedKeys wireKeys (Ω_cur.setAnon u (.borrowShr ℓ ty)) env_exec := by
      unfold InterpAbsDag allUnfiredReservedKeys; rw [heq_abs]
    iapply ih'; iapply hdag1; iexact Hdag
  | @borrowMut Ω_cur _ ℓ _ ty _ out_tl u σ _ _ _ _ _ _ _ ih =>
    have hno_tl : ∀ p ∈ out_tl, p.2.2.hasBorrows = true → ∀ r ∈ p.2.2.allRegions, r = .erased :=
      fun p hp => hno p (.tail _ hp)
    have ih' := ih (F_abs := F_abs) (absMeta := absMeta) hno_tl
    iintro Hdag
    let Ω₁ := Ω_cur.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
    let Ω₂ := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    have heq_abs : Ω₂.abs = Ω_cur.abs := by
      dsimp only [Ω₂, Ω₁]
      split
      · rename_i hbor
        exact depositChildProjLoans_eq_self_of_all_erased aid σ ty (hno _ (.head _) hbor) _
      · rfl
    have hdag2 : InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys Ω_cur env_exec ⊢@{IProp GF}
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
          firedKeysAll unfiredReservedKeys wireKeys Ω₂ env_exec := by
      unfold InterpAbsDag allUnfiredReservedKeys; rw [heq_abs]
    iapply ih'; iapply hdag2; iexact Hdag
  | @projBorrows _ _ σ _ ty' _ R' _ _ ancId A_anc pre suf hanc huniq hentries _ _ _ _ ih =>
    let F₁ := fun id => if id == ancId then (F_abs ancId).take pre.length ++ (F_abs ancId).drop (pre.length + 1) else F_abs id
    let mt₁ : AbsDagMeta := { absMeta ancId with wireIn := absInKeysOfEntry (.projLoans σ ty' R') ++ (absMeta ancId).wireIn }
    let meta₁ := fun id => if id == ancId then mt₁ else absMeta id
    have ih' := ih (F_abs := F₁) (absMeta := meta₁) hno
    iintro Hdag
    ihave H1 := InterpAbsDag_drop_anc_projEntry env ctx bridge MSpecs hanc huniq hentries
      (Or.inl ⟨σ, ty', R', rfl⟩) $$ Hdag
    icases ih' $$ H1 with ⟨%F', %meta', %hp, Hfinal⟩
    iexists F', meta'
    isplitr
    · ipureintro; intro id
      have hpid := hp id
      by_cases hid : id = ancId
      · subst hid; simpa only [meta₁, mt₁, beq_self_eq_true, ↓reduceIte] using hpid
      · simp only [meta₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hpid; exact hpid
    · iexact Hfinal
  | @symProjBorrow _ _ σ _ ty' _ R' _ _ ancId A_anc pre suf hanc huniq hentries _ _ _ _ ih =>
    let F₁ := fun id => if id == ancId then (F_abs ancId).take pre.length ++ (F_abs ancId).drop (pre.length + 1) else F_abs id
    let mt₁ : AbsDagMeta := { absMeta ancId with wireIn := absInKeysOfEntry (.symProj σ ty' R' true) ++ (absMeta ancId).wireIn }
    let meta₁ := fun id => if id == ancId then mt₁ else absMeta id
    have ih' := ih (F_abs := F₁) (absMeta := meta₁) hno
    iintro Hdag
    ihave H1 := InterpAbsDag_drop_anc_projEntry env ctx bridge MSpecs hanc huniq hentries
      (Or.inr ⟨σ, ty', R', rfl⟩) $$ Hdag
    icases ih' $$ H1 with ⟨%F', %meta', %hp, Hfinal⟩
    iexists F', meta'
    isplitr
    · ipureintro; intro id
      have hpid := hp id
      by_cases hid : id = ancId
      · subst hid; simpa only [meta₁, mt₁, beq_self_eq_true, ↓reduceIte] using hpid
      · simp only [meta₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hpid; exact hpid
    · iexact Hfinal

/-- Leaf `endAbs` whole-DAG firing (`endAbsFlat` and leaf `endAbsDag` when
    `childIds.isEmpty || !outSyms.any (·.2.2.hasBorrows)`), consuming
    `wpWith (MSpecs γt) ⊤ TermPost' (execEndAbsBack ctx aid outSyms childIds env_exec) Ψ`
    via `InterpAbsBackSpec_fire` and `InterpAbsOutEntries_to_bindReleasedMutSyms?`. -/
theorem InterpAbsDag_endAbs_fire
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys wireKeys_rem : List (BackSlotKey × SymTy)}
    {Ω Ω_mid : SymState} {env_exec : SymExecEnv ctx}
    {allowNested : Bool} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} (childIds : List AbsId)
    (unfiredReservedKeys' : List BackSlotKey)
    (TermPost' : TerminationInfo → IProp GF) (Ψ : SymExecEnv ctx → IProp GF)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) A.entries outSyms Ω_mid)
    (hchild_or : (childIds.isEmpty = true ∧ ∀ C ∈ (Ω.removeAbs aid).abs, aid ∉ C.parents) ∨
      outSyms.any (fun p => p.2.2.hasBorrows) = false)
    (hnd_out : (outSyms.map (fun p => p.2.1)).Nodup)
    (hwire_in : removeSlotKeys? (absMeta aid).wireIn wireKeys = some wireKeys_rem)
    (hres'_sub : ∀ k ∈ unfiredReservedKeys', k ∈ unfiredReservedKeys)
    (hres'_cov : ∀ k ∈ allUnfiredReservedKeys absMeta (Ω.removeAbs aid).abs, k ∈ unfiredReservedKeys')
    (hres'_nw : ∀ k ∈ unfiredReservedKeys', k ∉ (absMeta aid).writtenKeys) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
      (execEndAbsBack ctx aid outSyms childIds env_exec) Ψ -∗
    |={⊤}=> ∃ (env_exec' : SymExecEnv ctx) (m_out : SlotValMap ctx)
        (F_abs' : AbsId → List AbsEntryFrac) (absMeta' : AbsId → AbsDagMeta),
      ⌜SlotMapExtends env_exec.slots m_out ∧
        SlotMapAllFired m_out ((absMeta aid).firedSet ++ firedKeysAll) ∧
        SlotMapDisjoint m_out unfiredReservedKeys' ∧
        env_exec'.slots = m_out ∧
        (∀ B ∈ Ω_mid.abs, env_exec'.backs B.id = env_exec.backs B.id) ∧
        (∀ id, (absMeta' id).isDirect = (absMeta id).isDirect ∧
          (absMeta' id).firedSet = (absMeta id).firedSet ∧
          (absMeta' id).guardKeys = (absMeta id).guardKeys ∧
          (absMeta' id).cancelKeys = (absMeta id).cancelKeys ∧
          (absMeta' id).writtenKeys = (absMeta id).writtenKeys ∧
          (absMeta' id).wireOut = (absMeta id).wireOut ∧
          (absMeta' id).bypassReqs = (absMeta id).bypassReqs ∧
          (absMeta' id).ownedBypasses = (absMeta id).ownedBypasses) ∧
        ∃ Γ', bindReleasedMutSyms? ctx m_out env_exec.vals outSyms = some (m_out, Γ') ∧
          env_exec' = { (env_exec.removeBack aid) with vals := Γ', slots := m_out }⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs' absMeta'
        ((absMeta aid).firedSet ++ firedKeysAll) unfiredReservedKeys'
        (wireKeys_rem ++ A.entries.flatMap absProjOutKeysOfEntry ++ (absMeta aid).wireOut)
        (Ω_mid.removeParentAll aid) env_exec' ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs aid) ∗
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜env_exec'.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes (.loan p.1) p.2.2 a_l1) ∗
      Ψ env_exec' := by
  have hno_erased : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → ∀ r ∈ p.2.2.allRegions, r = .erased := by
    rcases hchild_or with ⟨_, hno_p⟩ | hnb
    · exact (releaseAbsEntriesSyms_noChildren_preserves hrel hno_p).1
    · intro p hp hbor
      have : outSyms.any (fun q => q.2.2.hasBorrows) = true :=
        List.any_eq_true.mpr ⟨p, hp, hbor⟩
      rw [this] at hnb; cases hnb
  have hchild_bool : (childIds.isEmpty || !outSyms.any (fun p => p.2.2.hasBorrows)) = true := by
    rcases hchild_or with ⟨hc, _⟩ | hnb
    · simp [hc]
    · simp [hnb]
  have hnoIn : absInKeys A = [] := absInKeys_eq_nil_of_canEndNow hcanEnd
  have hmem_A : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hid_A : A.id = aid := beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.id == aid) hA)
  iintro Hdag Hpool Hwp
  icases (InterpAbsDag_bypassReqs_ready env ctx bridge MSpecs) $$ Hdag with ⟨%hbyp_all, Hdag⟩
  icases (InterpAbsDag_focus_for_remove_fired env ctx bridge MSpecs hA huniq) $$ Hdag with
    ⟨%⟨hall, hdisj, hcov, _hown_sub⟩, Hwire, Hspec, Hclose⟩
  have hdisj_c : SlotMapDisjoint env_exec.slots (absMeta aid).cancelKeys := fun k hk =>
    hdisj k (hcov k (List.mem_flatMap.mpr ⟨A, hmem_A, List.mem_append_right _ (hid_A ▸ hk)⟩))
  have hF_disj : SlotMapDisjoint env_exec.slots unfiredReservedKeys' := fun k hk =>
    hdisj k (hres'_sub k hk)
  have hbyp_aid : ∀ b ∈ (absMeta aid).bypassReqs, BypassReady env_exec.slots b.1 b.2 :=
    fun b hb => hbyp_all A hmem_A b (hid_A ▸ hb)
  icases (WireSlotBag_removeSlotKeys?_iff env ctx bridge L γt slotRes env_exec.slots hwire_in).1 $$ Hwire with
    ⟨HwireIn, HwireRem⟩
  have Hin_emp : ⊢@{IProp GF} InterpAbsInEntries env ctx bridge L γt slotRes env_exec.slots A.entries := by
    have hbag : ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes (absInKeys A) env_exec.slots := by
      rw [hnoIn, WireSlotBag_nil]; itrivial
    exact hbag.trans (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes env_exec.slots A.entries).2
  ihave Hin := Hin_emp
  irevert Hwp
  dsimp only [execEndAbsBack]
  rw [_root_.Aeneas.ITree.wpWith_bind_eq]
  iintro Hwp
  ihave Hfire := InterpAbsBackSpec_fire env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      env_exec.slots TermPost' unfiredReservedKeys' _ hdisj_c hF_disj hres'_nw hbyp_aid
      $$ Hspec Hpool Hin HwireIn Hwp
  imod Hfire with
    ⟨%m_out, %⟨hext, hfired_aid, hcaf, hF_out, _hidem⟩, Hpool', HentA, HoutA, HwireOut, Hwp'⟩
  icases (InterpAbsOutEntries_to_bindReleasedMutSyms? env_exec.vals hrel hnd_out (F_abs aid)) $$ HoutA with
    ⟨%m'', %Γ', %⟨hbind, hpres_l, hpres_li, hpres_cw, hpres_p, hpres_Γ⟩, HmutList, HprojOut⟩
  have hm''_eq : m'' = m_out :=
    bindReleasedMutSyms?_eq_self_of_noLoanInner ctx (fun p hp hbor r hr => by
      simp only [List.mem_filter, bne_iff_ne] at hr
      exact absurd (hno_erased p hp hbor r (List.mem_eraseDups.mp hr.1)) hr.2) hbind
  rw [hm''_eq] at hbind
  irevert Hwp'
  rw [hbind]
  dsimp only
  simp only [hchild_bool, ↓reduceIte, _root_.Aeneas.ITree.wpWith_pure]
  iintro Hwp'
  imod Hwp' with HΨ
  let env_exec' : SymExecEnv ctx := { (env_exec.removeBack aid) with vals := Γ', slots := m_out }
  have hbacks_rem : ∀ B ∈ (Ω.removeAbs aid).abs, env_exec'.backs B.id = env_exec.backs B.id := by
    intro B hB
    have hne : B.id ≠ aid := (List.mem_filter.mp hB).2 |> bne_iff_ne.mp
    dsimp only [env_exec', SymExecEnv.removeBack]
    simp [beq_false_of_ne hne]
  have hguard_pres : ∀ B ∈ (Ω.removeAbs aid).abs, ∀ k ∈ (absMeta B.id).guardKeys,
      env_exec.slots k = none → env_exec'.slots k = none := by
    intro B hB k hk _
    exact hF_out k (hres'_cov k (List.mem_flatMap.mpr ⟨B, hB, List.mem_append_left _ hk⟩))
  have hall' : SlotMapAllFired env_exec'.slots ((absMeta aid).firedSet ++ firedKeysAll) :=
    SlotMapAllFired.append_iff.mpr ⟨hfired_aid, hext.allFired hall⟩
  have hwire'_eq : wireKeys_rem ++ A.entries.flatMap absProjOutKeysOfEntry ++ (absMeta aid).wireOut =
      wireKeys_rem ++ (A.entries.flatMap absProjOutKeysOfEntry ++ (absMeta aid).wireOut) := by
    simp [List.append_assoc]
  ihave HwireRem' := WireSlotBag_extends wireKeys_rem hext $$ HwireRem
  ihave Hwire_proj_out := (WireSlotBag_append env ctx bridge L γt slotRes
      (A.entries.flatMap absProjOutKeysOfEntry) (absMeta aid).wireOut m_out).mpr $$ [HprojOut HwireOut]
  · iframe HprojOut HwireOut
  ihave Hwire_all_tmp := (WireSlotBag_append env ctx bridge L γt slotRes
      wireKeys_rem (A.entries.flatMap absProjOutKeysOfEntry ++ (absMeta aid).wireOut) m_out).mpr $$
      [HwireRem' Hwire_proj_out]
  · iframe HwireRem' Hwire_proj_out
  irevert Hwire_all_tmp; rw [← hwire'_eq]; iintro Hwire_all
  ihave Hdag_rem := Hclose $$ %((absMeta aid).firedSet ++ firedKeysAll) %unfiredReservedKeys'
    %(wireKeys_rem ++ A.entries.flatMap absProjOutKeysOfEntry ++ (absMeta aid).wireOut) %env_exec'
    [] Hwire_all
  · ipureintro
    refine ⟨hall', hF_out, hres'_cov, (fun _ => List.mem_append_right _),
      (fun _ => List.mem_append_left _), hext, hguard_pres, hbacks_rem⟩
  icases (InterpAbsDag_release_anc_of_rel_noDeposits env ctx bridge MSpecs hrel hno_erased) $$ Hdag_rem with
    ⟨%F_abs', %absMeta', %hmeta_eq, Hdag_mid⟩
  ihave Hdag_final := InterpAbsDag_removeParentAll env ctx bridge MSpecs aid $$ Hdag_mid
  have hbacks_mid : ∀ B ∈ Ω_mid.abs, env_exec'.backs B.id = env_exec.backs B.id := by
    suffices aux : ∀ {allowNested' : Bool} {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
        {outS : List (LLBC.Loan × SymId × SymTy)},
        ReleaseAbsEntriesSyms allowNested' aid Ω₀ es outS Ω₁ →
        (∀ p ∈ outS, p.2.2.hasBorrows = true → ∀ r ∈ p.2.2.allRegions, r = .erased) →
        (∀ B ∈ Ω₀.abs, B.id ≠ aid) →
        ∀ B ∈ Ω₁.abs, B.id ≠ aid by
      intro B hB
      have hne := aux hrel hno_erased (fun C hC => bne_iff_ne.mp (List.mem_filter.mp hC).2) B hB
      dsimp only [env_exec', SymExecEnv.removeBack]; simp [beq_false_of_ne hne]
    intro allowNested' Ω₀ Ω₁ es outS hr
    induction hr with
    | nil _ => intro _ hne; exact hne
    | borrowShr _ _ ih => intro hn hne; exact ih hn hne
    | borrowMut _ _ _ _ _ _ _ ih =>
      intro hn hne B hB; refine ih (fun p hp => hn p (.tail _ hp)) ?_ B hB
      intro C hC; dsimp only at hC
      split at hC
      · rename_i hbor
        rw [depositChildProjLoans_eq_self_of_all_erased aid _ _ (hn _ (.head _) hbor)] at hC
        exact hne C hC
      · exact hne C hC
    | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
      intro hn hne B hB; refine ih hn ?_ B hB
      intro C hC
      simp only [SymState.updateAbsEntries, List.mem_map] at hC
      rcases hC with ⟨D, hD, rfl⟩
      split <;> exact hne D hD
  imodintro
  iexists env_exec', m_out, F_abs', absMeta'
  isplitr
  · ipureintro
    refine ⟨hext, hall', hF_out, rfl, hbacks_mid, hmeta_eq, Γ', hbind, rfl⟩
  iframe Hdag_final Hpool' HentA HmutList HΨ

end AncDrop

end LeafEndAbsSection

/-! ## Section 2B: Stage-2 Per-Child `.preWrap` Routing & `execEndAbsBackScoped` -/

section Stage2RoutingSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
/-- Structural invariance of `slotRes` when transferring a projected `.proj σ r` value into `.loanInner ℓ r`
    at `endAbsDag` Stage 2 (mirroring `SlotResEraseInvar`). -/
def SlotResProjToLoanInnerInvar {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) : Prop :=
  ∀ (σ : SymId) (ℓ : LLBC.Loan) (r : RegionVar) (τ : SymTy) (a : ctx.carrier τ),
    slotRes (.proj σ r) τ a ⊢@{IProp GF} slotRes (.loanInner ℓ r) τ a

theorem SlotResEntry_proj_to_loanInner {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (hinv : SlotResProjToLoanInnerInvar slotRes)
    (σ : SymId) (ℓ : LLBC.Loan) (r : RegionVar) (τ : SymTy) (m : SlotValMap ctx) :
    SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ m ⊢@{IProp GF}
      ∃ a : ctx.carrier τ,
        ⌜m.getTyped? (.proj σ r) τ = some a⌝ ∗
        SlotResEntry env ctx bridge L γt slotRes (.loanInner ℓ r) τ (m.insert (.loanInner ℓ r) τ a) := by
  unfold SlotResEntry LoanMutSlotPayload
  iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
  iexists a
  isplitr
  · ipureintro; exact hg
  · iexists a
    isplitr
    · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self m (.loanInner ℓ r) τ a, hrel⟩
    · iapply (hinv σ ℓ r τ a); iexact Hpay

section RoutePureHelpers

variable {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)

def routeInKey (p : LLBC.Loan × SymId × RegionVar × SymTy) : BackSlotKey × SymTy :=
  (.proj p.2.1 p.2.2.1, p.2.2.2)

def routeOldKey (p : LLBC.Loan × SymId × RegionVar × SymTy) : BackSlotKey × SymTy :=
  (.loanInner p.1 p.2.2.1, p.2.2.2)

def copyRoutePairStep (m : SlotValMap ctx)
    (p : LLBC.Loan × SymId × RegionVar × SymTy) : SlotValMap ctx :=
  match m.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2 with
  | some a_r => m.insert (.loanInner p.1 p.2.2.1) p.2.2.2 a_r
  | none => m

def copyRoutePairFn (p : LLBC.Loan × SymId × RegionVar × SymTy)
    (m : SlotValMap ctx) : _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
  pure (copyRoutePairStep ctx m p)

theorem copyRoutePairStep_comm {p₁ p₂ : LLBC.Loan × SymId × RegionVar × SymTy}
    (hne : (BackSlotKey.loanInner p₁.1 p₁.2.2.1) ≠ .loanInner p₂.1 p₂.2.2.1)
    (m : SlotValMap ctx) :
    copyRoutePairStep ctx (copyRoutePairStep ctx m p₁) p₂ =
      copyRoutePairStep ctx (copyRoutePairStep ctx m p₂) p₁ := by
  have hg1 : ∀ m' : SlotValMap ctx, ∀ (ℓ' : LLBC.Loan) (r' : RegionVar) (τ' : SymTy) (a' : ctx.carrier τ'),
      (m'.insert (.loanInner ℓ' r') τ' a').getTyped? (.proj p₁.2.1 p₁.2.2.1) p₁.2.2.2 =
      m'.getTyped? (.proj p₁.2.1 p₁.2.2.1) p₁.2.2.2 := fun m' ℓ' r' τ' a' => by
    apply SlotValMap.getTyped?_insert_ne; intro hc; cases hc
  have hg2 : ∀ m' : SlotValMap ctx, ∀ (ℓ' : LLBC.Loan) (r' : RegionVar) (τ' : SymTy) (a' : ctx.carrier τ'),
      (m'.insert (.loanInner ℓ' r') τ' a').getTyped? (.proj p₂.2.1 p₂.2.2.1) p₂.2.2.2 =
      m'.getTyped? (.proj p₂.2.1 p₂.2.2.1) p₂.2.2.2 := fun m' ℓ' r' τ' a' => by
    apply SlotValMap.getTyped?_insert_ne; intro hc; cases hc
  unfold copyRoutePairStep
  cases h1 : m.getTyped? (.proj p₁.2.1 p₁.2.2.1) p₁.2.2.2 with
  | none =>
    cases h2 : m.getTyped? (.proj p₂.2.1 p₂.2.2.1) p₂.2.2.2 with
    | none => simp [h1]
    | some a₂ => simp [h1, hg1]
  | some a₁ =>
    cases h2 : m.getTyped? (.proj p₂.2.1 p₂.2.2.1) p₂.2.2.2 with
    | none => simp [h1, h2, hg2]
    | some a₂ =>
      simp only [hg1, hg2, h1, h2]
      funext k
      by_cases hk1 : k = .loanInner p₁.1 p₁.2.2.1
      · subst hk1
        simp [SlotValMap.insert, beq_false_of_ne hne]
      · by_cases hk2 : k = .loanInner p₂.1 p₂.2.2.1
        · subst hk2; simp [SlotValMap.insert, beq_false_of_ne hk1]
        · simp [SlotValMap.insert, beq_false_of_ne hk1, beq_false_of_ne hk2]

theorem copyRoutePairsStep_perm :
    ∀ {ps₁ ps₂ : List (LLBC.Loan × SymId × RegionVar × SymTy)},
      ps₁.Perm ps₂ →
      (ps₁.map (fun p => BackSlotKey.loanInner p.1 p.2.2.1)).Nodup →
      ∀ m : SlotValMap ctx,
        ps₁.foldl (copyRoutePairStep ctx) m = ps₂.foldl (copyRoutePairStep ctx) m
  | _, _, .nil, _, _ => rfl
  | x :: _, _ :: _, .cons _ h, hnd, m => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact copyRoutePairsStep_perm h hnd.2 (copyRoutePairStep ctx m x)
  | x :: y :: _, _ :: _ :: _, .swap _ _ _, hnd, m => by
    rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd
    have hne : (BackSlotKey.loanInner y.1 y.2.2.1) ≠ .loanInner x.1 x.2.2.1 :=
      fun heq => hnd.1 (List.mem_cons.mpr (Or.inl heq.symm))
    simp only [List.foldl_cons]
    rw [copyRoutePairStep_comm ctx hne.symm m]
  | _, _, .trans h1 h2, hnd, m =>
    (copyRoutePairsStep_perm h1 hnd m).trans
      (copyRoutePairsStep_perm h2 ((h1.map _).nodup_iff.mp hnd) m)

/-- Guarded batch route-copy: writes `(.loanInner ℓ r) ↦ a_r` for every `(ℓ, σ, r, ty_r) ∈ ps`
    whenever all source `(.proj σ r, ty_r)` keys are populated in `m`, and acts as pure identity
    (`pure m`) whenever any source key is missing. -/
def copyRoutePairsChecked (ps : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (m : SlotValMap ctx) : _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
  if hasKeysBool m (ps.map routeInKey) then
    pure (ps.foldl (copyRoutePairStep ctx) m)
  else
    pure m

theorem copyRoutePairsChecked_eq_foldl_singleton (p : LLBC.Loan × SymId × RegionVar × SymTy)
    (m : SlotValMap ctx) :
    copyRoutePairsChecked ctx [p] m = pure (copyRoutePairStep ctx m p) := by
  unfold copyRoutePairsChecked copyRoutePairStep
  simp only [List.map_cons, List.map_nil]
  by_cases hh : hasKeysBool m [routeInKey p] = true
  · simp [hh]
  · have hhf : hasKeysBool m [routeInKey p] = false := Bool.eq_false_iff.mpr hh
    have hnot : ¬ SlotMapHasKeys m [routeInKey p] := by
      intro hs; exact hh ((hasKeysBool_eq_true_iff m [routeInKey p]).mpr hs)
    cases hg : m.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2 with
    | none => simp [hhf]
    | some a =>
      exfalso; apply hnot; intro q hq; simp at hq; subst hq
      exact Option.isSome_iff_exists.mpr ⟨a, hg⟩

end RoutePureHelpers

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def childRoutePairs (aid : AbsId) (outSyms : List (LLBC.Loan × SymId × SymTy))
    (A_c : RegionAbs) : List (LLBC.Loan × SymId × RegionVar × SymTy) :=
  if A_c.parents.contains aid then
    outSyms.flatMap fun (ℓ, σ, ty) =>
      if ty.hasBorrows then
        (childProjRegs ty A_c).filterMap fun r =>
          (ty.giveBackSlotTy? [r]).map fun ty_r => (ℓ, σ, r, ty_r)
      else []
  else []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def allRoutePairs (outSyms : List (LLBC.Loan × SymId × SymTy)) :
    List (LLBC.Loan × SymId × RegionVar × SymTy) :=
  outSyms.flatMap fun (ℓ, σ, ty) =>
    if ty.hasBorrows then
      (ty.allRegions.eraseDups.filter (· != .erased)).filterMap fun r =>
        (ty.giveBackSlotTy? [r]).map fun ty_r => (ℓ, σ, r, ty_r)
    else []

/-- Scoped multi-child backward-closure wiring for `endAbsDag`, using `copyRoutePairsChecked`
    scoped strictly to each surviving child's `childRoutePairs aid outSyms A_c`. -/
def execEndAbsBackScoped {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (aid : AbsId) (abs : List RegionAbs)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (childIds : List AbsId := [])
    (env : SymExecEnv ctx) : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx) := do
  let oldOuterBack := env.backs aid
  let m' ← oldOuterBack env.slots
  match bindReleasedMutSyms? ctx m' env.vals outSyms with
  | none => _root_.Aeneas.ITree.ub "missing abs backward output for loan"
  | some (m'', Γ') =>
    let env₁ := { (env.removeBack aid) with vals := Γ', slots := m'' }
    if childIds.isEmpty || !outSyms.any (fun (_, _, ty) => ty.hasBorrows) then
      pure env₁
    else
      pure (childIds.foldl (fun eAcc cid =>
        let oldChildBack := eAcc.backs cid
        let pairs := match abs.find? (fun A_c => A_c.id == cid) with
          | some A_c => childRoutePairs aid outSyms A_c
          | none => []
        eAcc.insertBack cid fun m_child => do
          let m_inner ← copyRoutePairsChecked ctx pairs m_child
          let m_routed ← oldOuterBack m_inner
          oldChildBack m_routed) env₁)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_flatMap_gen {α β γ : Type} (f : α → γ → α) (g : β → List γ) :
    ∀ (xs : List β) (acc : α),
      (xs.flatMap g).foldl f acc = xs.foldl (fun a b => (g b).foldl f a) acc
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    exact foldl_flatMap_gen f g xs ((g x).foldl f acc)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_filterMap_gen {α β γ : Type} (f : α → γ → α) (g : β → Option γ) :
    ∀ (xs : List β) (acc : α),
      (xs.filterMap g).foldl f acc =
      xs.foldl (fun a b => match g b with | some c => f a c | none => a) acc
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.filterMap_cons, List.foldl_cons]
    cases g x <;> simp [foldl_filterMap_gen f g xs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem nodup_count_le_one_loc {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ z : α, xs.count z ≤ 1
  | [], _, _ => by simp
  | x :: xs, hnd, z => by
    rw [List.nodup_cons] at hnd
    have ih := nodup_count_le_one_loc hnd.2 z
    by_cases hzx : x = z
    · subst hzx; simp [List.count_eq_zero.mpr hnd.1]
    · simp only [List.count_cons, beq_false_of_ne hzx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem nodup_perm_of_mem_iff {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], ys, _, _, hmem => by
    cases ys with
    | nil => exact .nil
    | cons y _ => exact absurd ((hmem y).mpr (.head _)) (List.not_mem_nil)
  | x :: xs, ys, hndx, hndy, hmem => by
    rw [List.nodup_cons] at hndx
    have hxy : x ∈ ys := (hmem x).mp (.head _)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.mem_iff_append.mp hxy
    have hnd_rem : (ys₁ ++ ys₂).Nodup := by
      have hperm : (x :: (ys₁ ++ ys₂)).Perm (ys₁ ++ x :: ys₂) := List.perm_middle.symm
      have hnd' := hperm.nodup_iff.mpr hndy
      exact (List.nodup_cons.mp hnd').2
    have hmem_rem : ∀ z, z ∈ xs ↔ z ∈ ys₁ ++ ys₂ := fun z => by
      have hz := hmem z
      simp only [List.mem_cons, List.mem_append] at hz ⊢
      constructor
      · intro hzx
        have hne : z ≠ x := fun heq => hndx.1 (heq ▸ hzx)
        rcases hz.mp (Or.inr hzx) with h1 | (rfl | h2)
        · exact Or.inl h1
        · exact absurd rfl hne
        · exact Or.inr h2
      · intro hzy
        have hne : z ≠ x := fun heq => by
          subst heq
          have hdup : (ys₁ ++ z :: ys₂).count z ≥ 2 := by
            simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte]
            rcases hzy with h1 | h2
            · have := List.count_pos_iff.mpr h1; omega
            · have := List.count_pos_iff.mpr h2; omega
          have := nodup_count_le_one_loc hndy z
          omega
        rcases hz.mpr (hzy.imp id (fun h => Or.inr h)) with rfl | htl
        · exact absurd rfl hne
        · exact htl
    exact ((nodup_perm_of_mem_iff hndx.2 hnd_rem hmem_rem).cons x).trans List.perm_middle.symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem execEndAbsBackScoped_eq_execEndAbsBack_of_flat {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (aid : AbsId) (abs : List RegionAbs)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (childIds : List AbsId)
    (hflat : (childIds.isEmpty || !outSyms.any (fun (_, _, ty) => ty.hasBorrows)) = true)
    (env : SymExecEnv ctx) :
    execEndAbsBackScoped ctx aid abs outSyms childIds env =
      execEndAbsBack ctx aid outSyms childIds env := by
  simp only [execEndAbsBackScoped, execEndAbsBack, hflat, ↓reduceIte]; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem execEndAbsBackScoped_eq_execEndAbsBack_singleton {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (aid cid : AbsId) (abs : List RegionAbs)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (A_c : RegionAbs)
    (hfind : abs.find? (fun B => B.id == cid) = some A_c)
    (hpar : aid ∈ A_c.parents)
    (huniq_par : ∀ B ∈ abs, aid ∈ B.parents → B = A_c)
    (hcov : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → childProjLoansCover aid p.2.2 abs = true)
    (hsingle : ∃ p, childRoutePairs aid outSyms A_c = [p])
    (hnd_loans : (outSyms.map Prod.fst).Nodup)
    (env : SymExecEnv ctx) :
    execEndAbsBackScoped ctx aid abs outSyms [cid] env =
      execEndAbsBack ctx aid outSyms [cid] env := by
  unfold execEndAbsBackScoped execEndAbsBack
  dsimp only
  split
  · rfl
  · rename_i hnot_flat
    congr 1; funext m'
    cases hbind : bindReleasedMutSyms? ctx m' env.vals outSyms with
    | none => rfl
    | some p =>
      rcases p with ⟨m'', Γ'⟩
      simp only [List.foldl_cons, List.foldl_nil, hfind]
      congr 1; congr 1; funext m_child
      obtain ⟨pair₀, hpair₀⟩ := hsingle
      rw [hpair₀, copyRoutePairsChecked_eq_foldl_singleton, pure_bind]
      congr 1; apply congrArg (env.backs aid)
      have hperm_pairs : [pair₀].Perm (allRoutePairs outSyms) := by
        rw [← hpair₀]
        unfold childRoutePairs allRoutePairs
        simp only [List.contains_iff_mem.mpr hpar, ↓reduceIte]
        clear hnot_flat hbind m' m'' Γ' m_child env hpair₀
        induction outSyms with
        | nil => exact .nil
        | cons x xs ih =>
          rcases x with ⟨ℓ, σ, ty⟩
          simp only [List.flatMap_cons]
          have ih' := ih (fun q hq => hcov q (.tail _ hq)) (List.nodup_cons.mp hnd_loans).2
          by_cases hbor : ty.hasBorrows = true
          · simp only [hbor, ↓reduceIte]
            have hperm_reg : (childProjRegs ty A_c).Perm (ty.allRegions.eraseDups.filter (· != .erased)) := by
              refine nodup_perm_of_mem_iff ?_ ?_ fun r => ?_
              · unfold childProjRegs; exact nodup_eraseDups_local _
              · exact (nodup_eraseDups_local _).filter _
              · simp only [childProjRegs, List.mem_eraseDups, List.mem_filter, Bool.and_eq_true,
                  bne_iff_ne, SymTy.containsRegion_iff_mem_allRegions]
                constructor
                · rintro ⟨_, hne, hmem⟩; exact ⟨hmem, hne⟩
                · rintro ⟨hmem, hne⟩
                  have hcp := List.all_eq_true.mp (hcov (ℓ, σ, ty) (.head _) hbor) r hmem
                  simp only [Bool.or_eq_true, beq_iff_eq] at hcp
                  rcases hcp with rfl | hcnt
                  · exact absurd rfl hne
                  · have hpos : 0 < abs.countP (fun A_c => A_c.parents.contains aid && A_c.regions.contains r) := by
                      rw [hcnt]; exact Nat.zero_lt_succ 0
                    obtain ⟨B, hB, hBp⟩ := List.countP_pos_iff.mp hpos
                    simp only [Bool.and_eq_true, List.contains_iff_mem] at hBp
                    obtain rfl := huniq_par B hB hBp.1
                    exact ⟨hBp.2, hne, hmem⟩
            have hpm : ((childProjRegs ty A_c).filterMap fun r =>
                (ty.giveBackSlotTy? [r]).map fun ty_r => (ℓ, σ, r, ty_r)).Perm
              ((ty.allRegions.eraseDups.filter (· != .erased)).filterMap fun r =>
                (ty.giveBackSlotTy? [r]).map fun ty_r => (ℓ, σ, r, ty_r)) :=
              hperm_reg.filterMap _
            exact hpm.append ih'
          · have hbf : ty.hasBorrows = false := Bool.eq_false_iff.mpr hbor
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact ih'
      have hnd_child : ((childRoutePairs aid outSyms A_c).map fun p => BackSlotKey.loanInner p.1 p.2.2.1).Nodup := by
        rw [hpair₀]; simp
      have hfold_all :
          (allRoutePairs outSyms).foldl (copyRoutePairStep ctx) m_child =
          outSyms.foldl (fun acc (ℓ, σ, ty) =>
            if ty.hasBorrows then
              (ty.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc₂ r =>
                match ty.giveBackSlotTy? [r] with
                | some ty_r =>
                  match acc₂.getTyped? (.proj σ r) ty_r with
                  | some a_r => acc₂.insert (.loanInner ℓ r) ty_r a_r
                  | none => acc₂
                | none => acc₂) acc
            else acc) m_child := by
        rw [allRoutePairs, foldl_flatMap_gen]
        congr 1; funext acc p; rcases p with ⟨ℓ, σ, ty⟩
        by_cases hbor : ty.hasBorrows = true
        · simp only [hbor, ↓reduceIte, foldl_filterMap_gen]
          congr 1; funext acc₂ r
          cases ty.giveBackSlotTy? [r]
          · rfl
          · rename_i val_r
            dsimp only [Option.map, copyRoutePairStep]
            cases acc₂.getTyped? (.proj σ r) val_r <;> rfl
        · have hbf : ty.hasBorrows = false := Bool.eq_false_iff.mpr hbor
          simp [hbf]
      have hnd_pair : ([pair₀].map fun p => BackSlotKey.loanInner p.1 p.2.2.1).Nodup := by simp
      refine Eq.trans ?_ hfold_all
      exact copyRoutePairsStep_perm ctx hperm_pairs hnd_pair m_child

section WrapPrePairsSection

variable {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
noncomputable def dummyRouteLeaf {ctx : PolyTyCtx Eff krate fd}
    (p : LLBC.Loan × SymId × RegionVar × SymTy) : BackLeaf ctx GF where
  fn := Pure.pure
  firedSet := []
  internalKeys := []
  inKeys := [routeOldKey p]
  outKeys := []
  held := iprop(emp)
  post := iprop(emp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
noncomputable def wrapDummies {ctx : PolyTyCtx Eff krate fd}
    (unused : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (t₀ : BackTree ctx GF) : BackTree ctx GF :=
  unused.foldr (fun p acc => .seq (.leaf (dummyRouteLeaf p)) acc) t₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def wrapDummiesNeed (unused : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (n₀ : BackKeyTree) : BackKeyTree :=
  unused.foldr (fun p acc => .seq (.leaf [routeOldKey p]) acc) n₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def wrapDummiesOut (unused : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (o₀ : BackKeyTree) : BackKeyTree :=
  unused.foldr (fun _ acc => .seq (.leaf []) acc) o₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem wrapDummies_props {ctx : PolyTyCtx Eff krate fd}
    (unused : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (n₀ o₀ : BackKeyTree) (t₀ : BackTree ctx GF) :
    (∀ m, (wrapDummies unused t₀).fn m = t₀.fn m) ∧
    (wrapDummies unused t₀).firedSet = t₀.firedSet ∧
    (wrapDummies unused t₀).internalKeys = t₀.internalKeys ∧
    (wrapDummies unused t₀).writtenKeys = t₀.writtenKeys ∧
    (wrapDummies unused t₀).guardKeys = t₀.guardKeys ∧
    (wrapDummies unused t₀).allOutKeys = t₀.allOutKeys ∧
    (wrapDummies unused t₀).bypassReqs = t₀.bypassReqs ∧
    (∀ q, (wrapDummiesNeed unused n₀).flatten.count q =
      (unused.map routeOldKey).count q + n₀.flatten.count q) ∧
    (∀ q, (wrapDummiesOut unused o₀).flatten.count q = o₀.flatten.count q) ∧
    (∀ b ∈ t₀.ownedBypasses, b ∈ (wrapDummies unused t₀).ownedBypasses) ∧
    (∀ b ∈ t₀.rawOwnedBypasses, b ∈ (wrapDummies unused t₀).rawOwnedBypasses) ∧
    (∀ b ∈ (wrapDummies unused t₀).rawOwnedBypasses,
      b ∈ t₀.rawOwnedBypasses ∨ ∃ p ∈ unused, b = ([], [routeOldKey p])) ∧
    ((wrapDummies unused t₀).allPost ⊣⊢@{IProp GF} t₀.allPost) := by
  induction unused with
  | nil =>
    exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun _ => by simp [wrapDummiesNeed]), (fun _ => rfl),
      fun _ h => h, fun _ h => h, fun _ h => Or.inl h, .rfl⟩
  | cons p ps ih =>
    obtain ⟨hfn, hf, hi, hw, hg, hao, hbr, hn, ho, hown, hraw, hraw_sub, hpost⟩ := ih
    have hcw : wrapDummies (p :: ps) t₀ = .seq (.leaf (dummyRouteLeaf p)) (wrapDummies ps t₀) := rfl
    have hcn : wrapDummiesNeed (p :: ps) n₀ = .seq (.leaf [routeOldKey p]) (wrapDummiesNeed ps n₀) := rfl
    have hco : wrapDummiesOut (p :: ps) o₀ = .seq (.leaf []) (wrapDummiesOut ps o₀) := rfl
    have hfilt_nil : ∀ {α : Type} (xs : List α) (f : α → List BackSlotKey),
        xs.filter (fun x => (f x).all (![].contains ·)) = xs := fun xs f =>
      List.filter_eq_self.mpr fun _ _ => List.all_eq_true.mpr fun _ _ => rfl
    rw [hcw, hcn, hco]
    refine ⟨(fun m => by simp only [BackTree.fn, dummyRouteLeaf, pure_bind]; exact hfn m),
      (by simpa [BackTree.firedSet, dummyRouteLeaf] using hf),
      (by simpa [BackTree.internalKeys, dummyRouteLeaf] using hi),
      (by simpa [BackTree.writtenKeys, BackLeaf.writtenKeys, dummyRouteLeaf] using hw),
      (by simpa [BackTree.guardKeys, dummyRouteLeaf] using hg),
      (by simpa [BackTree.allOutKeys, dummyRouteLeaf] using hao),
      (by
        dsimp only [BackTree.bypassReqs, dummyRouteLeaf]
        rw [List.filter_nil, List.nil_append]
        have hfb : List.filter (fun (b : List BackSlotKey × List (BackSlotKey × SymTy)) =>
            !([] : List (List BackSlotKey × List (BackSlotKey × SymTy))).contains b)
            (wrapDummies ps t₀).bypassReqs = (wrapDummies ps t₀).bypassReqs :=
          List.filter_eq_self.mpr fun _ _ => rfl
        change List.filter (fun (b : List BackSlotKey × List (BackSlotKey × SymTy)) =>
            !([] : List (List BackSlotKey × List (BackSlotKey × SymTy))).contains b)
            (wrapDummies ps t₀).bypassReqs = t₀.bypassReqs
        rw [hfb]; exact hbr),
      (fun q => by
        simp only [BackKeyTree.flatten, List.map_cons, List.count_cons, List.count_append, List.count_nil]
        have := hn q; omega),
      (fun q => by simp only [BackKeyTree.flatten, List.nil_append]; exact ho q),
      (fun b hb => by
        dsimp only [BackTree.ownedBypasses, BackTree.writtenKeys, BackLeaf.writtenKeys, dummyRouteLeaf]
        rw [List.filter_nil, List.nil_append, List.mem_filter]
        exact ⟨hown b hb, List.all_eq_true.mpr fun _ _ => rfl⟩),
      (fun b hb => by
        dsimp only [BackTree.rawOwnedBypasses, BackTree.writtenKeys, BackLeaf.writtenKeys, dummyRouteLeaf]
        rw [List.mem_append]
        exact Or.inr (List.mem_filter.mpr ⟨hraw b hb, List.all_eq_true.mpr fun _ _ => rfl⟩)),
      (fun b hb => by
        dsimp only [BackTree.rawOwnedBypasses, dummyRouteLeaf] at hb
        rcases List.mem_append.mp hb with h1 | h2
        · rcases List.mem_filter.mp h1 with ⟨h1', _⟩
          rw [List.mem_singleton] at h1'; exact Or.inr ⟨p, .head _, h1'⟩
        · rcases List.mem_filter.mp h2 with ⟨h2', _⟩
          rcases hraw_sub b h2' with h1 | ⟨q, hq, hqe⟩
          · exact Or.inl h1
          · exact Or.inr ⟨q, .tail _ hq, hqe⟩),
      (by simp only [BackTree.allPost, dummyRouteLeaf]; exact BI.emp_sep.trans hpost)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem wrapDummies_usedLoans {ctx : PolyTyCtx Eff krate fd}
    (unused : List (LLBC.Loan × SymId × RegionVar × SymTy)) (t₀ : BackTree ctx GF) :
    (wrapDummies unused t₀).usedLoans = t₀.usedLoans := by
  induction unused with
  | nil => rfl
  | cons p ps ih =>
    have hcw : wrapDummies (p :: ps) t₀ = .seq (.leaf (dummyRouteLeaf p)) (wrapDummies ps t₀) := rfl
    rw [hcw]
    simp only [BackTree.usedLoans, dummyRouteLeaf, List.map_nil, List.append_nil, List.nil_append,
      routeOldKey, List.map_cons, List.filterMap_cons, List.filterMap_nil, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem backTreePlan_count_le_need {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → ∀ q, remSelf.count q ≤ nt.flatten.count q
  | .leaf _, _, _, _, .leaf _ _ _, _ => by simp
  | .bypass _ _ _ _, _, _, _, .bypass _ _ _ _ _ _, _ => by simp
  | .preWrap _ _ preOldIn _ _ _, remSelf, _, _, .preWrapFalse _ _ _ _ _ hp hnot _ hle hcnt, q => by
    by_cases hq_old : q ∈ preOldIn
    · simp [List.count_eq_zero.mpr (hnot q hq_old)]
    · have ih := backTreePlan_count_le_need hp q
      have h1 := hcnt q
      have h2 := List.count_eq_zero.mpr hq_old
      simp only [BackKeyTree.flatten] at ih ⊢; omega
  | .preWrap _ _ _ _ _ _, _, _, _, .preWrapTrue _ _ _ _ _ hp, q => by
    simpa [BackKeyTree.flatten] using backTreePlan_count_le_need hp q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapFalse _ _ _ _ _ hp _ _ _, q => by
    simpa [BackKeyTree.flatten] using backTreePlan_count_le_need hp q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapTrue _ _ _ _ _ hp, q => by
    simpa [BackKeyTree.flatten] using backTreePlan_count_le_need hp q
  | .scopedPreWrap _ _ _, remSelf, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt, q => by
    by_cases hrem : remSelf.count q = 0
    · simp [hrem]
    · have hq_mem : q ∈ remSelf := List.count_pos_iff.mp (Nat.pos_of_ne_zero hrem)
      have h0 : (cs_rem.map fun c => (c.1, c.2.2)).count q = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc, hce⟩
        exact (hcs c hc).2.2 (hce ▸ hq_mem)
      have ih := backTreePlan_count_le_need hp q
      have h1 := hcnt q
      simp only [BackKeyTree.flatten] at ih ⊢; omega
  | .compose _ _, _, _, _, .compose_rlr _ _ hrem _ _ hn1 hn2 _ _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q
    simp only [BackKeyTree.flatten, List.count_append]; omega
  | .seq _ _, _, _, _, .seq _ _ hrem _ _ hn1 hn2 _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q
    simp only [BackKeyTree.flatten, List.count_append]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem firedSet_sub_writtenKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.firedSet → k ∈ t.writtenKeys
  | .leaf _, _, hk => List.mem_append_left _ (List.mem_append_right _ hk)
  | .compose t₁ t₂, _, hk => by
    simp only [BackTree.firedSet, List.mem_append] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hk.imp (firedSet_sub_writtenKeys t₁) (firedSet_sub_writtenKeys t₂)
  | .seq t₁ t₂, _, hk => by
    simp only [BackTree.firedSet, List.mem_append] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hk.imp (firedSet_sub_writtenKeys t₁) (firedSet_sub_writtenKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk => by
    simp only [BackTree.firedSet, List.mem_append] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hk with h1 | h2
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inr (firedSet_sub_writtenKeys t h2)
  | .postWrap t _ _ _ _ _, _, hk =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (firedSet_sub_writtenKeys t hk))))
  | .scopedPreWrap _ _ t, _, hk => firedSet_sub_writtenKeys t hk
  | .bypass _ _ _ _, _, hk => by cases hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan_wrapDummies {ctx : PolyTyCtx Eff krate fd}
    (unused : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (n₀ o₀ : BackKeyTree) (t₀ : BackTree ctx GF) (remSelf₀ : List (BackSlotKey × SymTy))
    (hplan₀ : BackTreePlan t₀ remSelf₀ n₀ o₀)
    (hrem_nd : ∀ p ∈ unused, routeOldKey p ∉ remSelf₀) :
    BackTreePlan (wrapDummies unused t₀) remSelf₀ (wrapDummiesNeed unused n₀) (wrapDummiesOut unused o₀) := by
  induction unused with
  | nil => exact hplan₀
  | cons p ps ih =>
    have ih' := ih (fun p' hp' => hrem_nd p' (.tail _ hp'))
    have hcw : wrapDummies (p :: ps) t₀ = .seq (.leaf (dummyRouteLeaf p)) (wrapDummies ps t₀) := rfl
    have hcn : wrapDummiesNeed (p :: ps) n₀ = .seq (.leaf [routeOldKey p]) (wrapDummiesNeed ps n₀) := rfl
    have hco : wrapDummiesOut (p :: ps) o₀ = .seq (.leaf []) (wrapDummiesOut ps o₀) := rfl
    rw [hcw, hcn, hco]
    refine .seq (t₁ := .leaf (dummyRouteLeaf p)) (t₂ := wrapDummies ps t₀)
      (remSelf := remSelf₀) (s₁ := []) (edge₂ := []) (s₂ := remSelf₀)
      (nt₁ := .leaf [routeOldKey p]) (nt₂ := wrapDummiesNeed ps n₀)
      (ot₁ := .leaf []) (ot₂ := wrapDummiesOut ps o₀)
      (.leaf (dummyRouteLeaf p) (.leaf [routeOldKey p]) (.leaf [])) ih'
      (fun q => by simp) (fun q => by simp)
      (fun q => ih'.count_le_out q)
      (fun q => by simp)
      (fun q => by
        have h1 := backTreePlan_count_le_need ih' q
        simp only [List.count_nil, Nat.zero_add]; exact h1)
      (fun _ h => by cases h)
      (fun q hq hm => by
        simp only [BackKeyTree.flatten, List.mem_singleton] at hm
        subst hm
        simp only [List.append_nil] at hq
        exact hrem_nd p (.head _) hq)
      (fun _ h => by cases h)

variable (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private theorem BackTreeRun_wrapDummies
    (unused : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (n₀ o₀ : BackKeyTree) (t₀ : BackTree ctx GF) (m : SlotValMap ctx) (d₀ : Bool)
    (hnd_ao : ∀ p ∈ unused, ∀ q ∈ t₀.allOutKeys, (routeOldKey p).1 ≠ q.1) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t₀ n₀ o₀ d₀ ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m
        (wrapDummies unused t₀) (wrapDummiesNeed unused n₀) (wrapDummiesOut unused o₀) (d₀ && unused.isEmpty) := by
  induction unused with
  | nil =>
    simp only [wrapDummies, wrapDummiesNeed, wrapDummiesOut, List.foldr_nil, List.isEmpty_nil, Bool.and_true]
    exact .rfl
  | cons p ps ih =>
    have hnd_ps : ∀ p' ∈ ps, ∀ q ∈ t₀.allOutKeys, (routeOldKey p').1 ≠ q.1 :=
      fun p' hp' => hnd_ao p' (.tail _ hp')
    obtain ⟨_, hf, hi, hw, hg, hao, hbr, _, _, _, _, _, _⟩ := wrapDummies_props ps n₀ o₀ t₀
    have hcw : wrapDummies (p :: ps) t₀ = .seq (.leaf (dummyRouteLeaf p)) (wrapDummies ps t₀) := rfl
    have hcn : wrapDummiesNeed (p :: ps) n₀ = .seq (.leaf [routeOldKey p]) (wrapDummiesNeed ps n₀) := rfl
    have hco : wrapDummiesOut (p :: ps) o₀ = .seq (.leaf []) (wrapDummiesOut ps o₀) := rfl
    rw [hcw, hcn, hco, List.isEmpty_cons, Bool.and_false]
    iintro Ht₀
    ihave Htl := ih hnd_ps $$ Ht₀
    iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m
      (.leaf (dummyRouteLeaf p)) (wrapDummies ps t₀)
      (.seq (.leaf [routeOldKey p]) (wrapDummiesNeed ps n₀))
      (.seq (.leaf []) (wrapDummiesOut ps o₀)) false)
    iexists (.leaf [routeOldKey p]), (wrapDummiesNeed ps n₀), (.leaf []), (wrapDummiesOut ps o₀), false,
      (d₀ && ps.isEmpty)
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, rfl, (fun _ _ hc => by cases hc), (fun _ h => by cases h),
        (fun _ _ => Or.inr fun _ _ hc => by cases hc),
        (fun _ h => by cases h),
        (fun q hq q' hq' => by
          simp only [BackKeyTree.flatten, List.mem_singleton] at hq; subst hq
          rw [hao] at hq'
          exact hnd_ao p (.head _) q' hq'),
        (fun _ h => by cases h)⟩
    isplitr [Htl]
    · iapply (BackTreeRun_leaf_false_mpr env ctx bridge L γt slotRes MSpecs m (dummyRouteLeaf p)
        (.leaf [routeOldKey p]) (.leaf []))
      isplitr
      · ipureintro; exact ⟨rfl, rfl, SlotMapDisjoint.nil m⟩
      · isplitl []; · simp [dummyRouteLeaf]; itrivial
        unfold LeafReadySpec
        isplitr
        · ipureintro
          exact ⟨(fun _ _ _ => rfl), (fun _ _ => rfl)⟩
        · iintro %m_in %TermPost' %F %Ψ_leaf %⟨_, hFd, _, _⟩ _ Hpool Hin Hwp
          dsimp only [dummyRouteLeaf] at *
          irevert Hwp
          rw [_root_.Aeneas.ITree.wpWith_pure]
          iintro Hwp
          imod Hwp with HΨ
          imodintro; iexists m_in
          isplitr; · ipureintro; exact ⟨SlotMapExtends.refl m_in, SlotMapAllFired.nil m_in, hFd⟩
          iframe Hpool HΨ
          rw [WireSlotBag_nil]
          itrivial
    · iexact Htl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem foldl_copyRoutePairStep_extends {ps : List (LLBC.Loan × SymId × RegionVar × SymTy)}
    {m₀ : SlotValMap ctx}
    (hdisj : SlotMapDisjoint m₀ (ps.map fun p => BackSlotKey.loanInner p.1 p.2.2.1)) :
    SlotMapExtends m₀ (ps.foldl (copyRoutePairStep ctx) m₀) := by
  suffices aux : ∀ (qs : List (LLBC.Loan × SymId × RegionVar × SymTy)) (m : SlotValMap ctx),
      SlotMapExtends m₀ m →
      SlotMapDisjoint m₀ (qs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) →
      SlotMapExtends m₀ (qs.foldl (copyRoutePairStep ctx) m) from
    aux ps m₀ (SlotMapExtends.refl m₀) hdisj
  intro qs; induction qs with
  | nil => intro m hex _; exact hex
  | cons q qs ih =>
    intro m hex hd
    rw [List.map_cons, SlotMapDisjoint.cons] at hd
    simp only [List.foldl_cons]
    refine ih _ (fun k v hk => ?_) hd.2
    unfold copyRoutePairStep
    cases hg : m.getTyped? (.proj q.2.1 q.2.2.1) q.2.2.2 with
    | none => exact hex k v hk
    | some a =>
      have hne : k ≠ .loanInner q.1 q.2.2.1 := fun heq => by subst heq; rw [hd.1] at hk; cases hk
      simp [SlotValMap.insert, beq_false_of_ne hne, hex k v hk]

private theorem foldl_copyRoutePairStep_getTyped {ps : List (LLBC.Loan × SymId × RegionVar × SymTy)}
    (hnd : (ps.map fun p => BackSlotKey.loanInner p.1 p.2.2.1).Nodup)
    (m₀ : SlotValMap ctx) (hhas : SlotMapHasKeys m₀ (ps.map routeInKey)) :
    (∀ p ∈ ps, ∃ a_r : ctx.carrier p.2.2.2,
      m₀.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2 = some a_r ∧
      (ps.foldl (copyRoutePairStep ctx) m₀) (.loanInner p.1 p.2.2.1) = some ⟨p.2.2.2, a_r⟩) ∧
    (∀ k, k ∉ (ps.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) →
      (ps.foldl (copyRoutePairStep ctx) m₀) k = m₀ k) := by
  induction ps generalizing m₀ with
  | nil => exact ⟨(fun _ h => False.elim (by cases h)), fun _ _ => rfl⟩
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hq_has : (m₀.getTyped? (.proj q.2.1 q.2.2.1) q.2.2.2).isSome = true :=
      hhas (routeInKey q) (by simp)
    obtain ⟨a_q, ha_q⟩ := Option.isSome_iff_exists.mp hq_has
    have hm1_step : copyRoutePairStep ctx m₀ q = m₀.insert (.loanInner q.1 q.2.2.1) q.2.2.2 a_q := by
      simp [copyRoutePairStep, ha_q]
    have hhas_qs : SlotMapHasKeys (copyRoutePairStep ctx m₀ q) (qs.map routeInKey) := fun r hr => by
      rw [hm1_step]
      rw [List.mem_map] at hr; rcases hr with ⟨p, hp, rfl⟩
      have hp_has : (m₀.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2).isSome = true :=
        hhas (routeInKey p) (List.mem_map.mpr ⟨p, .tail _ hp, rfl⟩)
      obtain ⟨a_p, ha_p⟩ := Option.isSome_iff_exists.mp hp_has
      have hne : (BackSlotKey.proj p.2.1 p.2.2.1) ≠ .loanInner q.1 q.2.2.1 := fun h => by cases h
      exact Option.isSome_iff_exists.mpr ⟨a_p, by
        dsimp only [routeInKey]
        rw [SlotValMap.getTyped?_insert_ne _ hne]; exact ha_p⟩
    obtain ⟨ih_get, ih_pres⟩ := ih hnd.2 (copyRoutePairStep ctx m₀ q) hhas_qs
    simp only [List.foldl_cons]
    refine ⟨fun p hp => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hps
      · refine ⟨a_q, ha_q, ?_⟩
        rw [ih_pres (.loanInner p.1 p.2.2.1) hnd.1, hm1_step]
        simp [SlotValMap.insert]
      · obtain ⟨a_p, ha_p1, ha_p2⟩ := ih_get p hps
        have hne : (BackSlotKey.proj p.2.1 p.2.2.1) ≠ .loanInner q.1 q.2.2.1 := fun h => by cases h
        rw [hm1_step, SlotValMap.getTyped?_insert_ne _ hne] at ha_p1
        exact ⟨a_p, ha_p1, ha_p2⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [ih_pres k hk.2, hm1_step]
      simp [SlotValMap.insert, beq_false_of_ne hk.1]

private theorem foldl_copyRoutePairStep_idem_of_extends {ps : List (LLBC.Loan × SymId × RegionVar × SymTy)}
    (m₀ m_ext : SlotValMap ctx)
    (hext0 : SlotMapExtends m₀ m_ext)
    (hext : SlotMapExtends (ps.foldl (copyRoutePairStep ctx) m₀) m_ext)
    (hget : ∀ p ∈ ps, ∃ a_r : ctx.carrier p.2.2.2,
      m₀.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2 = some a_r ∧
      (ps.foldl (copyRoutePairStep ctx) m₀) (.loanInner p.1 p.2.2.1) = some ⟨p.2.2.2, a_r⟩) :
    PureRelayEq (copyRoutePairsChecked ctx ps m_ext) m_ext := by
  unfold PureRelayEq copyRoutePairsChecked
  split
  · apply congrArg Pure.pure
    suffices aux : ∀ qs : List (LLBC.Loan × SymId × RegionVar × SymTy),
        (∀ p ∈ qs, ∃ a_r : ctx.carrier p.2.2.2,
          m_ext.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2 = some a_r ∧
          m_ext (.loanInner p.1 p.2.2.1) = some ⟨p.2.2.2, a_r⟩) →
        qs.foldl (copyRoutePairStep ctx) m_ext = m_ext by
      refine aux ps fun p hp => ?_
      obtain ⟨a_r, ha1, ha2⟩ := hget p hp
      exact ⟨a_r, hext0.getTyped?_eq ha1, hext _ _ ha2⟩
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      obtain ⟨a_q, ha_in, ha_li⟩ := hqs q (.head _)
      simp only [List.foldl_cons, copyRoutePairStep, ha_in]
      rw [SlotValMap.insert_eq_self m_ext (.loanInner q.1 q.2.2.1) q.2.2.2 a_q ha_li]
      exact ih fun p hp => hqs p (.tail _ hp)
  · rfl

private theorem WireSlotBag_copyRoutePairsChecked
    (hinv : SlotResProjToLoanInnerInvar slotRes)
    (ps : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (hnd : (ps.map fun p => BackSlotKey.loanInner p.1 p.2.2.1).Nodup)
    (m₀ m' : SlotValMap ctx)
    (hpre : PureRelayEq (copyRoutePairsChecked ctx ps m₀) m')
    (hhas : SlotMapHasKeys m₀ (ps.map routeInKey)) :
    WireSlotBag env ctx bridge L γt slotRes (ps.map routeInKey) m₀ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes (ps.map routeOldKey) m' := by
  have hm'_eq : m' = ps.foldl (copyRoutePairStep ctx) m₀ := by
    have hkb := (hasKeysBool_eq_true_iff m₀ (ps.map routeInKey)).mpr hhas
    unfold PureRelayEq copyRoutePairsChecked at hpre
    simp only [hkb, ↓reduceIte] at hpre
    have hpre_inj : m' = ps.foldl (copyRoutePairStep ctx) m₀ := by
      have hobs := congrArg _root_.ITree.ITree.unfold hpre
      change (_root_.ITree.ITree.ret (ps.foldl (copyRoutePairStep ctx) m₀)).unfold =
        (_root_.ITree.ITree.ret m').unfold at hobs
      rw [_root_.ITree.unfold_ret, _root_.ITree.unfold_ret] at hobs
      cases hobs; rfl
    exact hpre_inj
  subst hm'_eq
  obtain ⟨hget_all, _⟩ := foldl_copyRoutePairStep_getTyped ctx hnd m₀ hhas
  suffices aux : ∀ qs : List (LLBC.Loan × SymId × RegionVar × SymTy),
      (∀ p ∈ qs, ∃ a_r : ctx.carrier p.2.2.2,
        m₀.getTyped? (.proj p.2.1 p.2.2.1) p.2.2.2 = some a_r ∧
        (ps.foldl (copyRoutePairStep ctx) m₀) (.loanInner p.1 p.2.2.1) = some ⟨p.2.2.2, a_r⟩) →
      WireSlotBag env ctx bridge L γt slotRes (qs.map routeInKey) m₀ ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (qs.map routeOldKey) (ps.foldl (copyRoutePairStep ctx) m₀) from
    aux ps hget_all
  intro qs; induction qs with
  | nil => simp [WireSlotBag_nil]
  | cons q qs ih =>
    intro hqs
    obtain ⟨a_q, ha_in, ha_li⟩ := hqs q (.head _)
    have ha_out : (ps.foldl (copyRoutePairStep ctx) m₀).getTyped? (.loanInner q.1 q.2.2.1) q.2.2.2 = some a_q := by
      unfold SlotValMap.getTyped?; simp [ha_li]
    simp only [List.map_cons]
    refine (WireSlotBag_cons env ctx bridge L γt slotRes (routeInKey q) (qs.map routeInKey) m₀).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes (routeOldKey q) (qs.map routeOldKey) _).2
    refine BI.sep_mono ?_ (ih fun p hp => hqs p (.tail _ hp))
    unfold SlotResEntry LoanMutSlotPayload routeInKey routeOldKey
    iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
    have ha_eq : a = a_q := by rw [hg] at ha_in; cases ha_in; rfl
    subst ha_eq
    iexists a
    isplitr; · ipureintro; exact ⟨ha_out, hrel⟩
    iapply (hinv q.2.1 q.1 q.2.2.1 q.2.2.2 a); iexact Hpay

private theorem interpAbsEntriesF_projLoans_replicate
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) :
    ∀ es : List AbsProjEntry, (∀ e ∈ es, ∃ σ ty R, e = .projLoans σ ty R) →
      ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt es (List.replicate es.length .none)
  | [], _ => by
    unfold InterpAbsEntriesF
    isplitr; · ipureintro; rfl
    simp only [List.length_nil, List.replicate_zero, List.zip_nil_left]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es, h => by
    obtain ⟨σ, ty, R, rfl⟩ := h e (.head _)
    have hrest := interpAbsEntriesF_projLoans_replicate Γ Γ_symB S es (fun e' he' => h e' (.tail _ he'))
    have hcons : ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt [AbsProjEntry.projLoans σ ty R] [.none] := by
      unfold InterpAbsEntriesF
      isplitr; · ipureintro; rfl
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
      unfold InterpAbsEntryF InterpAbsEntry
      isplitr; · ipureintro; rfl
      itrivial
    have happ := (InterpAbsEntriesF_append env L Γ Γ_symB S γt [AbsProjEntry.projLoans σ ty R] es
      [.none] (List.replicate es.length .none) (by simp)).2
    simp only [List.cons_append, List.nil_append] at happ
    dsimp only [List.length_cons, List.replicate_succ]
    iapply happ
    isplitl []; · iapply hcons
    · iapply hrest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem removeSlotKeys?_append_left_ext :
    ∀ {ks xs ys ext : List (BackSlotKey × SymTy)},
      removeSlotKeys? ks xs = some ext →
      removeSlotKeys? ks (xs ++ ys) = some (ext ++ ys)
  | [], xs, ys, ext, h => by simp at h; subst h; rfl
  | k :: ks, xs, ys, ext, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨mid, hm1, hm2⟩
    exact ⟨mid ++ ys, removeSlotKey?_append_left k hm1 ys, removeSlotKeys?_append_left_ext hm2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem removeSlotKey?_append_right_of_disj (x : BackSlotKey × SymTy) :
    ∀ (xs ys rem : List (BackSlotKey × SymTy)),
      x ∉ xs →
      removeSlotKey? x ys = some rem →
      removeSlotKey? x (xs ++ ys) = some (xs ++ rem)
  | [], ys, rem, _, h => h
  | z :: zs, ys, rem, hnot, h => by
    have hne : x ≠ z := fun heq => hnot (heq ▸ .head _)
    simp only [List.cons_append, removeSlotKey?, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
      Option.map_eq_some_iff]
    exact ⟨zs ++ rem, removeSlotKey?_append_right_of_disj x zs ys rem (fun hm => hnot (.tail _ hm)) h, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem removeSlotKeys?_append_right_ext :
    ∀ {ks xs ys ext : List (BackSlotKey × SymTy)},
      (∀ p ∈ ks, p ∉ xs) →
      removeSlotKeys? ks ys = some ext →
      removeSlotKeys? ks (xs ++ ys) = some (xs ++ ext)
  | [], xs, ys, ext, _, h => by simp at h; subst h; rfl
  | k :: ks, xs, ys, ext, hnot, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨mid, hm1, hm2⟩
    exact ⟨xs ++ mid, removeSlotKey?_append_right_of_disj k xs ys mid (hnot k (.head _)) hm1,
      removeSlotKeys?_append_right_ext (fun p hp => hnot p (.tail _ hp)) hm2⟩

private theorem list_filter_map_count_split {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : α → Bool) (f : α → β) :
    ∀ (xs : List α) (q : β),
      ((xs.filter P).map f).count q + ((xs.filter (fun x => !P x)).map f).count q =
      (xs.map f).count q
  | [], _ => rfl
  | x :: xs, q => by
    have ih := list_filter_map_count_split P f xs q
    simp only [List.filter_cons, List.map_cons]
    by_cases hpx : P x = true
    · simp only [hpx, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.count_cons]
      omega
    · have hpf : P x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.count_cons]
      omega

/-- Wrap a Stage-2 subtree `t₀` (`BackTreeRun ... t₀ n₀ o₀ d₀`, `BackTreePlan t₀ remSelf₀ n₀ o₀`)
    in `wrapDummies` for unused `pairs` inside a single `.preWrap (copyRoutePairsChecked ctx pairs)`
    and sequence it before child `C`'s `InterpAbsBackSpec`, returning updated `InterpAbsBackSpec` on
    `{ C with entries := C.entries ++ depEntries }` (`fs_c ++ replicate depEntries.length .none`). -/
theorem BackTree_seq_preWrap_child
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (hinv : SlotResProjToLoanInnerInvar slotRes)
    {m : SlotValMap ctx} {t₀ : BackTree ctx GF} {n₀ o₀ : BackKeyTree} {d₀ : Bool}
    {remSelf₀ remNeed₀ ext_outer : List (BackSlotKey × SymTy)}
    (pairs : List (LLBC.Loan × SymId × RegionVar × SymTy))
    (depEntries : List AbsProjEntry)
    {isDirect_c : Bool} {mt_c : AbsDagMeta}
    {C : RegionAbs} {fs_c : List AbsEntryFrac}
    {back_c : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hnd_li : (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1).Nodup)
    (hdisj_li : SlotMapDisjoint m (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1))
    (hli_ni0 : ∀ p ∈ pairs, (BackSlotKey.loanInner p.1 p.2.2.1) ∉ t₀.internalKeys ++ t₀.guardKeys ++ t₀.writtenKeys)
    (hproj_nw0 : ∀ p ∈ pairs, (BackSlotKey.proj p.2.1 p.2.2.1) ∉ t₀.writtenKeys)
    (hao_disj : ∀ p ∈ pairs, ∀ q ∈ t₀.allOutKeys,
      (BackSlotKey.loanInner p.1 p.2.2.1) ≠ q.1 ∧ (BackSlotKey.proj p.2.1 p.2.2.1) ≠ q.1)
    (hbp_disj : ∀ p ∈ pairs, ∀ k ∈ t₀.bypassGuardKeys, k ≠ .loanInner p.1 p.2.2.1)
    (hrem_disj_p : ∀ p ∈ pairs, ∀ q ∈ remSelf₀, q.1 ≠ .loanInner p.1 p.2.2.1 ∧ q.1 ≠ .proj p.2.1 p.2.2.1)
    (hproj_not_n0 : ∀ p ∈ pairs, routeInKey p ∉ n₀.flatten)
    (hrem_cnt : ∀ q, remNeed₀.count q =
      remSelf₀.count q + ((pairs.filter fun p => n₀.flatten.contains (routeOldKey p)).map routeOldKey).count q)
    (hext_outer : removeSlotKeys? remNeed₀ n₀.flatten = some ext_outer)
    (hplan₀ : BackTreePlan t₀ remSelf₀ n₀ o₀)
    (hdep_in : ∀ q, (depEntries.flatMap absInKeysOfEntry).count q = (pairs.map routeInKey).count q)
    (hdep_out : depEntries.flatMap absOutKeysOfEntry = [])
    (hdep_pl : ∀ e ∈ depEntries, ∃ σ ty R, e = .projLoans σ ty R)
    (hg_co : ∀ (t_c : BackTree ctx GF),
      t_c.fn = back_c → t_c.firedSet = mt_c.firedSet →
      (∀ k ∈ t_c.writtenKeys, k ∈ mt_c.writtenKeys) →
      (∀ k ∈ t_c.guardKeys, (m k).isSome = true ∨ k ∈ mt_c.guardKeys) →
      ∀ k ∈ t_c.guardKeys, k ∉ (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.writtenKeys)
    (hg_oc : ∀ k ∈ (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.guardKeys ++
        t₀.rawOwnedBypasses.flatMap (fun b => b.1 ++ b.2.map Prod.fst), k ∉ mt_c.writtenKeys)
    (hbp_co : ∀ b ∈ mt_c.bypassReqs,
      b ∈ (BackTree.preWrap (copyRoutePairsChecked ctx pairs) (pairs.map routeInKey) (pairs.map routeOldKey)
            (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) []
            (wrapDummies (pairs.filter fun p => !n₀.flatten.contains (routeOldKey p)) t₀)).ownedBypasses ∨
      ∀ k ∈ b.1 ++ b.2.map Prod.fst, k ∉ (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.writtenKeys)
    (hbp_oc : ∀ b ∈ t₀.bypassReqs, b ∈ mt_c.ownedBypasses ∨
      ∀ k ∈ b.1 ++ b.2.map Prod.fst, k ∉ mt_c.writtenKeys)
    (hseq_n_ao : ∀ q ∈ mt_c.writtenKeys,
      ∀ p ∈ ext_outer ++ remSelf₀ ++ pairs.map routeInKey, p.1 ≠ q)
    (hseq_allOut_w : ∀ (t_c : BackTree ctx GF),
      (∀ k ∈ t_c.writtenKeys, k ∈ mt_c.writtenKeys) →
      ∀ q ∈ t_c.allOutKeys, q.1 ∈ mt_c.writtenKeys)
    (hseq_int_ao : ∀ k ∈ (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.internalKeys,
      k ∉ mt_c.writtenKeys)
    (hplan_seq_nc : ∀ (need_c unemOut_c : BackKeyTree) (cancel_c extIn_c : List (BackSlotKey × SymTy)),
      removeSlotKeys? cancel_c need_c.flatten = some extIn_c →
      (∀ p ∈ remSelf₀, p ∉ need_c.flatten) ∧
      (∀ p ∈ cancel_c, p ∉ ext_outer ++ remSelf₀ ++ pairs.map routeInKey) ∧
      (∀ p ∈ o₀.flatten, p ∉ unemOut_c.flatten))
    (hcancel_nd_disj : ∀ k ∈ remSelf₀.map Prod.fst, k ∉ mt_c.cancelKeys)
    (hcancel_ni_c : ∀ k ∈ remSelf₀.map Prod.fst, k ∉ mt_c.writtenKeys)
    (hcancel_c_ni0 : ∀ k ∈ mt_c.cancelKeys,
      k ∉ (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.internalKeys ++ t₀.firedSet)
    (hcancel_out_disj : ∀ p ∈ remSelf₀, ∀ k ∈ mt_c.writtenKeys, p.1 ≠ k)
    (hcancel_c_out0 : ∀ p ∈ mt_c.cancelKeys, ∀ q ∈ t₀.allOutKeys, p ≠ q.1)
    (hused_t0 : ∀ ℓ ∈ t₀.usedLoans,
      (∃ p ∈ ext_outer ++ remSelf₀, p.1 = .loan ℓ) ∨
      (.loan ℓ) ∈ t₀.writtenKeys ∨ (m (.loan ℓ)).isSome = true)
    (hrem_nd : (remSelf₀.map Prod.fst).Nodup)
    (hrem_ni0 : ∀ k ∈ remSelf₀.map Prod.fst, k ∉ t₀.internalKeys ++ t₀.firedSet)
    (hrem_out0 : ∀ p ∈ remSelf₀, ∀ q ∈ t₀.allOutKeys, p.1 = q.1 → p = q)
    (wireOut_ow : List (BackSlotKey × SymTy))
    (hwout_ow_cnt : ∀ q, remSelf₀.count q + wireOut_ow.count q = o₀.flatten.count q) :
    let unused := pairs.filter fun p => !n₀.flatten.contains (routeOldKey p)
    let t_d := wrapDummies unused t₀
    let t_w := BackTree.preWrap (copyRoutePairsChecked ctx pairs) (pairs.map routeInKey) (pairs.map routeOldKey)
      (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) [] t_d
    let guardKeys' := (t_w.guardKeys.filter fun k => (m k).isNone) ++ mt_c.guardKeys
    let writtenKeys' := (pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.writtenKeys ++ mt_c.writtenKeys
    let bypassReqs' := (t₀.bypassReqs.filter fun b => !mt_c.ownedBypasses.contains b) ++
      (mt_c.bypassReqs.filter fun b => !t_w.ownedBypasses.contains b)
    let ownedBypasses' := (t_w.ownedBypasses.filter fun b => (b.1 ++ b.2.map Prod.fst).all (!mt_c.writtenKeys.contains ·)) ++
      (mt_c.ownedBypasses.filter fun b =>
        (b.1 ++ b.2.map Prod.fst).all (!((pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1) ++ t₀.writtenKeys).contains ·))
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t₀ n₀ o₀ d₀ -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect_c mt_c.firedSet mt_c.guardKeys mt_c.cancelKeys mt_c.writtenKeys
      mt_c.wireIn mt_c.wireOut mt_c.bypassReqs mt_c.ownedBypasses m C fs_c back_c -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect_c (t_w.firedSet ++ mt_c.firedSet) guardKeys'
      (remSelf₀.map Prod.fst ++ mt_c.cancelKeys) writtenKeys'
      (ext_outer ++ mt_c.wireIn) (wireOut_ow ++ mt_c.wireOut) bypassReqs' ownedBypasses' m
      { C with entries := C.entries ++ depEntries } (fs_c ++ List.replicate depEntries.length .none)
      (fun m_c => do let m_r ← t_w.fn m_c; back_c m_r) := by
  intro unused t_d t_w guardKeys' writtenKeys' bypassReqs' ownedBypasses'
  let used := pairs.filter fun p => n₀.flatten.contains (routeOldKey p)
  let n_d := wrapDummiesNeed unused n₀
  let o_d := wrapDummiesOut unused o₀
  let preNewIn := pairs.map routeInKey
  let preOldIn := pairs.map routeOldKey
  let preFired := pairs.map fun p => BackSlotKey.loanInner p.1 p.2.2.1
  have hnd_old_fst : (preOldIn.map Prod.fst).Nodup := by
    have hcomp : preOldIn.map Prod.fst = preFired := by
      simp [preOldIn, preFired, routeOldKey, List.map_map, Function.comp_def]
    rw [hcomp]; exact hnd_li
  obtain ⟨hd_fn, hd_f, hd_i, hd_w, hd_g, hd_ao, hd_br, hd_n, hd_o, hd_own, hd_raw, hd_raw_sub, hd_post⟩ :=
    wrapDummies_props unused n₀ o₀ t₀
  have hnd_ao_un : ∀ p ∈ unused, ∀ q ∈ t₀.allOutKeys, (routeOldKey p).1 ≠ q.1 := fun p hp q hq =>
    (hao_disj p (List.mem_filter.mp hp).1 q hq).1
  have hrem_un : ∀ p ∈ unused, routeOldKey p ∉ remSelf₀ := fun p hp hc =>
    (hrem_disj_p p (List.mem_filter.mp hp).1 (routeOldKey p) hc).1 rfl
  have hplan_d : BackTreePlan t_d remSelf₀ n_d o_d :=
    BackTreePlan_wrapDummies unused n₀ o₀ t₀ remSelf₀ hplan₀ hrem_un
  have h_preOld_le : ∀ q, preOldIn.count q ≤ n_d.flatten.count q := fun q => by
    have hn0_cnt := removeSlotKeys?_count hext_outer q
    have hrc := hrem_cnt q
    have hdc := hd_n q
    have hfc := list_filter_map_count_split (fun p => n₀.flatten.contains (routeOldKey p)) routeOldKey pairs q
    have h_un_eq : (pairs.filter fun p => !n₀.flatten.contains (routeOldKey p)) = unused := rfl
    rw [h_un_eq] at hfc
    dsimp only [preOldIn, n_d] at *; omega
  obtain ⟨rem_d, hrem_d⟩ := removeSlotKeys?_of_count_le preOldIn n_d.flatten h_preOld_le
  have hrem_d_cnt : ∀ q, rem_d.count q = remSelf₀.count q + ext_outer.count q := fun q => by
    have h1 := removeSlotKeys?_count hrem_d q
    have h2 := removeSlotKeys?_count hext_outer q
    have h3 := hrem_cnt q
    have h4 := hd_n q
    have h5 := list_filter_map_count_split (fun p => n₀.flatten.contains (routeOldKey p)) routeOldKey pairs q
    have h_un_eq : (pairs.filter fun p => !n₀.flatten.contains (routeOldKey p)) = unused := rfl
    rw [h_un_eq] at h5
    dsimp only [preOldIn, n_d] at h1 h4; omega
  let n_ext : BackKeyTree := .leaf (rem_d ++ preNewIn)
  let n_w : BackKeyTree := .preWrap false n_ext n_d
  let o_w : BackKeyTree := .preWrap false o_d o_d
  have hn_ext_cnt : ∀ q, n_ext.flatten.count q + preOldIn.count q = n_d.flatten.count q + preNewIn.count q := fun q => by
    have h1 := removeSlotKeys?_count hrem_d q
    simp only [n_ext, BackKeyTree.flatten, List.count_append]
    omega
  have hplan_w : BackTreePlan t_w remSelf₀ n_w o_w :=
    .preWrapFalse (copyRoutePairsChecked ctx pairs) preNewIn preOldIn preFired [] hplan_d
      (fun p hp hc => by
        rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        exact (hrem_disj_p x hx (routeOldKey x) hc).1 rfl)
      (fun p hp hc => by
        rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        exact (hrem_disj_p x hx (routeInKey x) hc).2 rfl)
      h_preOld_le hn_ext_cnt
  iintro Houter Hspec_c
  irevert Hspec_c; unfold InterpAbsBackSpec; iintro Hspec_c
  icases Hspec_c with ⟨%t_c, %need_c, %unemOut_c, %done_c, %cancel_c, %extIn_c,
    %⟨hfn_c, hfs_c, hgk_c, hck_c, htw_c, hbr_c, hob_c, hused_c, hlen_c, hrm_c, hext_cnt_c, hplan_c,
      hni_c, hnd_c, hco_c, hcnt_c⟩,
    Hent_c, Hrun_c, Hpost_c⟩
  have h_unused_run := BackTreeRun_wrapDummies env ctx bridge L γt slotRes MSpecs unused n₀ o₀ t₀ m d₀ hnd_ao_un
  ihave Hd_run := h_unused_run $$ Houter
  have h_w_run : ⊢@{IProp GF}
      (BackTreeRun env ctx bridge L γt slotRes MSpecs m t_d n_d o_d (d₀ && unused.isEmpty) -∗
       BackTreeRun env ctx bridge L γt slotRes MSpecs m t_w n_w o_w false) := by
    iintro Hd
    iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
      (copyRoutePairsChecked ctx pairs) preNewIn preOldIn preFired [] t_d n_w o_w)
    iexists false, n_ext, n_d, o_d, (d₀ && unused.isEmpty)
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, (fun p hp => ?_), hnd_old_fst, (fun k hk hc => ?_),
        (fun p hp q hq => ?_), (fun p hp hw => ?_), (fun p hp hw => ?_), (fun k hk hw => ?_),
        (fun k hk hc => ?_), (fun _ => ⟨hdisj_li, (fun p hp => ?_), h_preOld_le, hn_ext_cnt⟩),
        (fun hc => by cases hc), (fun m₀ hnot => ?_), (fun m₀ F hF1 hF2 hF3 hhas => ?_)⟩
      · rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      · have hk' : k ∈ preFired := by
          simpa [preOldIn, preFired, routeOldKey, List.map_map, Function.comp_def] using hk
        rw [List.mem_map] at hk'; rcases hk' with ⟨x, hx, rfl⟩
        rw [List.mem_append, hd_i, hd_g] at hc
        have hli := hli_ni0 x hx
        simp only [List.mem_append, not_or] at hli
        rcases hc with hc1 | hc2
        · exact hli.1.1 hc1
        · exact hli.1.2 hc2
      · rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        rw [hd_ao] at hq; exact (hao_disj x hx q hq).1
      · rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        rw [hd_w] at hw
        have hli := hli_ni0 x hx
        simp only [List.mem_append, not_or] at hli
        exact hli.2 hw
      · rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        rw [hd_w] at hw; exact hproj_nw0 x hx hw
      · rw [List.mem_map] at hk; rcases hk with ⟨x, hx, rfl⟩
        rw [hd_w] at hw
        have hli := hli_ni0 x hx
        simp only [List.mem_append, not_or] at hli
        exact hli.2 hw
      · simp only [List.mem_append, List.mem_nil_iff, _root_.false_or] at hc
        have hc' : k ∈ t₀.bypassGuardKeys := by
          dsimp only [t_d] at hk
          simpa only [BackTree.bypassGuardKeys, hd_br] using hk
        rcases hc with h1 | h2
        · rw [List.mem_map] at h1; rcases h1 with ⟨x, hx, hxe⟩; exact hbp_disj x hx k hc' hxe.symm
        · have h2' : k ∈ preFired := by
            simpa [preOldIn, preFired, routeOldKey, List.map_map, Function.comp_def] using h2
          rw [List.mem_map] at h2'; rcases h2' with ⟨x, hx, hxe⟩; exact hbp_disj x hx k hc' hxe.symm
      · rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩
        have hx_n0 : n₀.flatten.count (routeInKey x) = 0 := List.count_eq_zero.mpr (hproj_not_n0 x hx)
        have hx_un : (unused.map routeOldKey).count (routeInKey x) = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨y, _, hy⟩; cases hy
        have hdn := hd_n (routeInKey x)
        have h0 : n_d.flatten.count (routeInKey x) = 0 := by dsimp only [n_d]; omega
        rw [h0]
        exact Nat.zero_le _
      · unfold PureRelayEq copyRoutePairsChecked
        have hhf : hasKeysBool m₀ (pairs.map routeInKey) = false := Bool.eq_false_iff.mpr fun h =>
          hnot ((hasKeysBool_eq_true_iff m₀ preNewIn).mp h)
        simp [hhf]
      · let m' := pairs.foldl (copyRoutePairStep ctx) m₀
        have hk_b : hasKeysBool m₀ (pairs.map routeInKey) = true := (hasKeysBool_eq_true_iff m₀ preNewIn).mpr hhas
        have hpre_eq : PureRelayEq (copyRoutePairsChecked ctx pairs m₀) m' := by
          simp [PureRelayEq, copyRoutePairsChecked, hk_b, m']
        have hext_m' : SlotMapExtends m₀ m' := foldl_copyRoutePairStep_extends ctx hF1
        obtain ⟨hget, hpres⟩ := foldl_copyRoutePairStep_getTyped ctx hnd_li m₀ hhas
        have hfired_m' : SlotMapAllFired m' preFired := fun k hk => by
          rw [List.mem_map] at hk; rcases hk with ⟨x, hx, rfl⟩
          obtain ⟨a_x, _, hx_eq⟩ := hget x hx
          simp [m', hx_eq]
        have hdisj_F : SlotMapDisjoint m' F := fun k hk => by
          have hnot_li : k ∉ preFired := fun hc =>
            hF3 k hk (List.mem_append_left _ (List.mem_append_right _ hc))
          dsimp only [m']
          rw [hpres k hnot_li, hF2 k hk]
        have hsame_g : ∀ k ∈ t_d.guardKeys, (m' k).isSome = (m₀ k).isSome := fun k hk => by
          rw [hd_g] at hk
          have hnot_li : k ∉ preFired := fun hc => by
            rw [List.mem_map] at hc; rcases hc with ⟨x, hx, rfl⟩
            exact hli_ni0 x hx (List.mem_append_left _ (List.mem_append_right _ hk))
          dsimp only [m']
          rw [hpres k hnot_li]
        refine ⟨m', hpre_eq, hext_m', hfired_m', hdisj_F, hsame_g, fun m_ext hx_ext =>
          foldl_copyRoutePairStep_idem_of_extends ctx m₀ m_ext (hext_m'.trans hx_ext) hx_ext hget⟩
    · isplitl []
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iintro %m₀ %m' %⟨hpre, _, hhas⟩ Hbag
        iapply (WireSlotBag_copyRoutePairsChecked env ctx bridge L γt slotRes hinv pairs hnd_li m₀ m' hpre hhas)
        iexact Hbag
      · iexact Hd
  ihave Hw_run := h_w_run $$ Hd_run
  have hrem_cnt_le : ∀ q, remSelf₀.count q ≤ rem_d.count q := fun q => by
    have := hrem_d_cnt q; omega
  obtain ⟨rem_rem, hrem_rem⟩ := removeSlotKeys?_of_count_le remSelf₀ rem_d hrem_cnt_le
  have hnw_ext : removeSlotKeys? remSelf₀ n_w.flatten = some (rem_rem ++ preNewIn) := by
    simpa only [n_w, n_ext, BackKeyTree.flatten] using removeSlotKeys?_append_left_ext hrem_rem (ys := preNewIn)
  have hrem_rem_cnt : ∀ q, rem_rem.count q = ext_outer.count q := fun q => by
    have h1 := removeSlotKeys?_count hrem_rem q
    have h2 := hrem_d_cnt q
    omega
  obtain ⟨hrem_disj_nc, hcc_disj_nw, hwo_disj_oc⟩ := hplan_seq_nc need_c unemOut_c cancel_c extIn_c hrm_c
  have hcc_not_nw : ∀ p ∈ cancel_c, p ∉ n_w.flatten := fun p hp hc => by
    have h1 : 0 < n_w.flatten.count p := List.count_pos_iff.mpr hc
    have h2 := removeSlotKeys?_count hnw_ext p
    have h3 := hrem_rem_cnt p
    have h4 : ext_outer.count p = 0 := List.count_eq_zero.mpr fun hm =>
      hcc_disj_nw p hp (List.mem_append_left _ (List.mem_append_left _ hm))
    have h5 : remSelf₀.count p = 0 := List.count_eq_zero.mpr fun hm =>
      hcc_disj_nw p hp (List.mem_append_left _ (List.mem_append_right _ hm))
    have h6 : preNewIn.count p = 0 := List.count_eq_zero.mpr fun hm =>
      hcc_disj_nw p hp (List.mem_append_right _ hm)
    simp only [List.count_append] at h2; omega
  have hcc_not_rem_all : ∀ p ∈ cancel_c, p ∉ rem_rem ++ preNewIn := fun p hp hc => by
    have h1 : 0 < (rem_rem ++ preNewIn).count p := List.count_pos_iff.mpr hc
    have h2 := removeSlotKeys?_count hnw_ext p
    exact hcc_not_nw p hp (List.count_pos_iff.mp (by omega))
  have hnw_ext_all : removeSlotKeys? (remSelf₀ ++ cancel_c) (n_w.flatten ++ need_c.flatten) =
      some ((rem_rem ++ preNewIn) ++ extIn_c) := by
    rw [removeSlotKeys?_append, removeSlotKeys?_append_left_ext hnw_ext, Option.bind_some]
    exact removeSlotKeys?_append_right_ext hcc_not_rem_all hrm_c
  have hn_w_ao_c : ∀ p ∈ n_w.flatten, ∀ q ∈ t_c.allOutKeys, p.1 ≠ q.1 := fun p hp q hq => by
    have hcnt := removeSlotKeys?_count hnw_ext p
    have hpos : 0 < n_w.flatten.count p := List.count_pos_iff.mpr hp
    have hrr := hrem_rem_cnt p
    have hmem : p ∈ ext_outer ++ remSelf₀ ++ preNewIn := by
      simp only [List.count_append] at hcnt
      by_cases h1 : p ∈ ext_outer; · exact List.mem_append_left _ (List.mem_append_left _ h1)
      by_cases h2 : p ∈ remSelf₀; · exact List.mem_append_left _ (List.mem_append_right _ h2)
      by_cases h3 : p ∈ preNewIn; · exact List.mem_append_right _ h3
      have c1 := List.count_eq_zero.mpr h1
      have c2 := List.count_eq_zero.mpr h2
      have c3 := List.count_eq_zero.mpr h3
      omega
    exact hseq_n_ao q.1 (hseq_allOut_w t_c htw_c q hq) p hmem
  have ho_w_disj_oc : ∀ p ∈ o_w.flatten, p ∉ unemOut_c.flatten := fun p hp => by
    have hpos : 0 < o_w.flatten.count p := List.count_pos_iff.mpr hp
    have hco := hd_o p
    have hp0 : p ∈ o₀.flatten := List.count_pos_iff.mp (by
      rw [← hco]; simpa [o_w, o_d, BackKeyTree.flatten] using hpos)
    exact hwo_disj_oc p hp0
  have htw_seq_plan : BackTreePlan (.seq t_w t_c) (remSelf₀ ++ cancel_c) (.seq n_w need_c) (.seq o_w unemOut_c) := by
    refine .seq (t₁ := t_w) (t₂ := t_c) (remSelf := remSelf₀ ++ cancel_c)
      (s₁ := remSelf₀) (edge₂ := []) (s₂ := cancel_c) (nt₁ := n_w) (nt₂ := need_c)
      (ot₁ := o_w) (ot₂ := unemOut_c) hplan_w hplan_c (fun q => by simp [List.count_append])
      (fun q => by
        have h1 := hplan_w.count_le_out q
        simp only [List.count_nil, Nat.zero_add]; exact h1)
      (fun q => hplan_c.count_le_out q)
      (fun q => by
        have h1 := removeSlotKeys?_count hnw_ext q
        omega)
      (fun q => by
        have h1 := removeSlotKeys?_count hrm_c q
        simp only [List.count_nil, Nat.zero_add]; omega)
      hrem_disj_nc
      (fun p hp => hcc_not_nw p (by simpa using hp))
      ho_w_disj_oc
  have htw_w_sub : ∀ k ∈ t_w.writtenKeys, k ∈ preFired ++ t₀.writtenKeys := fun k hk => by
    dsimp only [t_w, t_d, BackTree.writtenKeys] at hk
    rw [hd_w] at hk
    rcases List.mem_append.mp hk with hk1 | h4
    · rcases List.mem_append.mp hk1 with hk2 | h3
      · rcases List.mem_append.mp hk2 with h1 | h2
        · cases h1
        · exact List.mem_append_left _ h2
      · exact List.mem_append_left _ (by
          simpa [preOldIn, preFired, routeOldKey, List.map_map, Function.comp_def] using h3)
    · exact List.mem_append_right _ h4
  have htw_int_sub : ∀ x ∈ t_w.internalKeys, x ∈ preFired ++ t₀.internalKeys := fun x hx => by
    dsimp only [t_w, t_d] at hx
    simp only [BackTree.internalKeys, List.nil_append, hd_i, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact List.mem_append_left _ (by
        simpa [preOldIn, preFired, routeOldKey, List.map_map, Function.comp_def] using hx1)
    · exact List.mem_append_right _ hx2
  have htw_g_sub : ∀ k ∈ t_w.guardKeys,
      k ∈ preFired ++ t₀.guardKeys ++ t₀.rawOwnedBypasses.flatMap (fun b => b.1 ++ b.2.map Prod.fst) := fun k hk => by
    dsimp only [t_w, t_d] at hk
    simp only [BackTree.guardKeys, hd_g, List.mem_append, List.mem_flatMap, List.mem_filter] at hk
    rcases hk with (h1 | h2) | ⟨b, ⟨hb, _⟩, hkb⟩
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · exact List.mem_append_left _ (List.mem_append_right _ h2)
    · rcases hd_raw_sub b hb with hbr | ⟨q, hq, hqe⟩
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbr, List.mem_append.mpr hkb⟩)
      · rw [hqe] at hkb
        rcases hkb with h1 | h2
        · cases h1
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
          rw [h2]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩))
  have h_seq_prop :
      (∀ k ∈ t_c.guardKeys, k ∉ t_w.writtenKeys) ∧
      (∀ k ∈ t_w.guardKeys, k ∉ t_c.writtenKeys) ∧
      (∀ b ∈ t_c.bypassReqs, b ∈ t_w.ownedBypasses ∨ ∀ k ∈ b.1 ++ b.2.map Prod.fst, k ∉ t_w.writtenKeys) ∧
      (∀ b ∈ t_w.bypassReqs, b ∈ t_c.ownedBypasses ∨ ∀ k ∈ b.1 ++ b.2.map Prod.fst, k ∉ t_c.writtenKeys) ∧
      (∀ p ∈ n_w.flatten, ∀ q ∈ t_c.allOutKeys, p.1 ≠ q.1) ∧
      (∀ k ∈ t_w.internalKeys, k ∉ t_c.allOutKeys.map Prod.fst) := by
    refine ⟨(fun k hk hw => ?_), (fun k hk hw => hg_oc k (htw_g_sub k hk) (htw_c k hw)),
      (fun b hb => ?_), (fun b hb => ?_), hn_w_ao_c, (fun k hk hc => ?_)⟩
    · have hgc := hg_co t_c hfn_c hfs_c htw_c hgk_c k hk
      rcases List.mem_append.mp (htw_w_sub k hw) with h1 | h2
      · exact hgc (List.mem_append_left _ h1)
      · exact hgc (List.mem_append_right _ h2)
    · rcases hbp_co b (hbr_c b hb) with hown | hdisj
      · exact Or.inl hown
      · refine Or.inr fun k hk hw => hdisj k hk ?_
        rcases List.mem_append.mp (htw_w_sub k hw) with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ h2
    · have hbr0 : b ∈ t₀.bypassReqs := by
        dsimp only [t_w, t_d] at hb
        simpa [BackTree.bypassReqs, hd_br] using hb
      rcases hbp_oc b hbr0 with hown | hdisj
      · exact Or.inl (hob_c b hown)
      · exact Or.inr fun k hk hw => hdisj k hk (htw_c k hw)
    · rw [List.mem_map] at hc; rcases hc with ⟨q, hq, rfl⟩
      exact hseq_int_ao q.1 (htw_int_sub q.1 hk) (hseq_allOut_w t_c htw_c q hq)
  iexists (.seq t_w t_c), (.seq n_w need_c), (.seq o_w unemOut_c), false,
    (remSelf₀ ++ cancel_c), ((rem_rem ++ preNewIn) ++ extIn_c)
  isplitr
  · ipureintro
    refine ⟨?_, ?_, (fun k hk => ?_), ?_, (fun k hk => ?_), (fun b hb => ?_), (fun b hb => ?_),
      (fun ℓ hℓ => ?_), (by simp [hlen_c]), hnw_ext_all, (fun q => ?_), htw_seq_plan,
      (fun k hk hc => ?_), ?_, (fun p hp q hq heq => ?_), (fun q => ?_)⟩
    · funext m_c
      simp only [BackTree.fn, t_w, t_d, hd_fn, hfn_c]
    · simp only [BackTree.firedSet, t_w, t_d, hd_f, hfs_c]
    · simp only [BackTree.guardKeys, List.mem_append] at hk
      rcases hk with hkw | hkc
      · cases hm : m k with
        | some _ => exact Or.inl rfl
        | none =>
          exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hkw, by simp [hm]⟩))
      · exact (hgk_c k hkc).imp id (List.mem_append_right _)
    · rw [List.map_append, hck_c]
    · simp only [BackTree.writtenKeys, List.mem_append] at hk
      rcases hk with hkw | hkc
      · exact List.mem_append_left _ (htw_w_sub k hkw)
      · exact List.mem_append_right _ (htw_c k hkc)
    · simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hb
      rcases hb with ⟨hbw, hn_c⟩ | ⟨hbc, hn_w⟩
      · have hbr0 : b ∈ t₀.bypassReqs := by
          dsimp only [t_w, t_d] at hbw
          simpa [BackTree.bypassReqs, hd_br] using hbw
        refine List.mem_append_left _ (List.mem_filter.mpr ⟨hbr0, ?_⟩)
        exact (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun hm =>
          Bool.eq_false_iff.mp hn_c (List.contains_iff_mem.mpr (hob_c b (List.contains_iff_mem.mp hm))))
      · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hbr_c b hbc, ?_⟩)
        exact (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun hm => Bool.eq_false_iff.mp hn_w hm)
    · simp only [ownedBypasses', BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
      rcases hb with ⟨hbw, hf⟩ | ⟨hbc, hf⟩
      · refine Or.inl ⟨hbw, List.all_eq_true.mpr fun k hk => ?_⟩
        exact (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun hm =>
          Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp (List.all_eq_true.mp hf k hk))
            (List.contains_iff_mem.mpr (htw_c k (List.contains_iff_mem.mp hm))))
      · refine Or.inr ⟨hob_c b hbc, List.all_eq_true.mpr fun k hk => ?_⟩
        exact (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun hm =>
          Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp (List.all_eq_true.mp hf k hk))
            (List.contains_iff_mem.mpr (by
              rcases List.mem_append.mp (htw_w_sub k (List.contains_iff_mem.mp hm)) with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ h2)))
    · simp only [BackTree.usedLoans] at hℓ
      rcases List.mem_append.mp hℓ with hℓ_w | hℓ_c
      · have hℓ_0 : ℓ ∈ t₀.usedLoans := by
          dsimp only [t_w, t_d] at hℓ_w
          simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap] at hℓ_w
          rcases hℓ_w with ⟨k, hk, hkl⟩ | hℓ_d
          · exfalso
            simp only [List.mem_nil_iff, _root_.false_or, List.mem_map,
              List.map_map, Function.comp_def, routeInKey, routeOldKey] at hk
            rcases hk with (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩ <;> cases hkl
          · rwa [wrapDummies_usedLoans unused t₀] at hℓ_d
        rcases hused_t0 ℓ hℓ_0 with ⟨p, hp, hpl⟩ | hw | hm
        · rcases List.mem_append.mp hp with hp_ext | hp_rem
          · refine Or.inl ⟨p, List.mem_append_left _ ?_, hpl⟩
            dsimp only [n_w, n_ext, BackKeyTree.flatten]
            rw [List.mem_append]
            exact Or.inl (List.count_pos_iff.mp (by
              have := hrem_d_cnt p; have := List.count_pos_iff.mpr hp_ext; omega))
          · refine Or.inl ⟨p, List.mem_append_left _ ?_, hpl⟩
            dsimp only [n_w, n_ext, BackKeyTree.flatten]
            rw [List.mem_append]
            exact Or.inl (List.count_pos_iff.mp (by
              have := hrem_d_cnt p; have := List.count_pos_iff.mpr hp_rem; omega))
        · exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_append_right _ hw)))
        · exact Or.inr (Or.inr hm)
      · rcases hused_c ℓ hℓ_c with ⟨p, hp, hpl⟩ | hw | hm
        · exact Or.inl ⟨p, List.mem_append_right _ hp, hpl⟩
        · exact Or.inr (Or.inl (List.mem_append_right _ hw))
        · exact Or.inr (Or.inr hm)
    · have hc1 := hext_cnt_c q
      have hc2 := hrem_rem_cnt q
      have hc3 := hdep_in q
      dsimp only [preNewIn]
      simp only [absInKeys, List.flatMap_append, List.count_append] at hc1 ⊢
      omega
    · have htw_f_sub : t_w.firedSet = preFired ++ t₀.firedSet := by
        dsimp only [t_w, t_d]; simp [BackTree.firedSet, hd_f, preFired]
      rw [List.map_append, hck_c] at hk
      simp only [BackTree.internalKeys, BackTree.firedSet, List.mem_append] at hc
      rcases List.mem_append.mp hk with hk1 | hk2
      · rcases hc with (hci1 | hci2) | (hcf1 | hcf2)
        · rcases List.mem_append.mp (htw_int_sub k hci1) with hli | hti
          · rw [List.mem_map] at hli; rcases hli with ⟨x, hx, hxe⟩
            rw [List.mem_map] at hk1; rcases hk1 with ⟨y, hy, rfl⟩
            exact (hrem_disj_p x hx y hy).1 hxe.symm
          · exact hrem_ni0 k hk1 (List.mem_append_left _ hti)
        · exact hcancel_ni_c k hk1 (htw_c k (BackTree.internalKeys_sub_writtenKeys ctx t_c hci2))
        · rw [htw_f_sub, List.mem_append] at hcf1
          rcases hcf1 with hli | htf
          · rw [List.mem_map] at hli; rcases hli with ⟨x, hx, hxe⟩
            rw [List.mem_map] at hk1; rcases hk1 with ⟨y, hy, rfl⟩
            exact (hrem_disj_p x hx y hy).1 hxe.symm
          · exact hrem_ni0 k hk1 (List.mem_append_right _ htf)
        · exact hcancel_ni_c k hk1 (htw_c k (firedSet_sub_writtenKeys t_c hcf2))
      · rcases hc with (hci1 | hci2) | (hcf1 | hcf2)
        · exact hcancel_c_ni0 k hk2 (List.mem_append_left _ (htw_int_sub k hci1))
        · exact hni_c k (hck_c ▸ hk2) (List.mem_append_left _ hci2)
        · rw [htw_f_sub, List.mem_append] at hcf1
          rcases hcf1 with hli | htf
          · exact hcancel_c_ni0 k hk2 (List.mem_append_left _ (List.mem_append_left _ hli))
          · exact hcancel_c_ni0 k hk2 (List.mem_append_right _ htf)
        · exact hni_c k (hck_c ▸ hk2) (List.mem_append_right _ hcf2)
    · rw [List.map_append]
      exact List.nodup_append.mpr ⟨hrem_nd, hnd_c, fun a ha b hb heq => hcancel_nd_disj a ha (heq ▸ hck_c ▸ hb)⟩
    · simp only [List.mem_append, BackTree.allOutKeys] at hp hq
      have htw_ao : t_w.allOutKeys = t₀.allOutKeys := by
        dsimp only [t_w, t_d]; simp [BackTree.allOutKeys, hd_ao]
      rw [htw_ao] at hq
      rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
      · exact hrem_out0 p hp1 q hq1 heq
      · exact absurd heq (hcancel_out_disj p hp1 q.1 (hseq_allOut_w t_c htw_c q hq2))
      · exact absurd heq (hcancel_c_out0 p.1 (hck_c ▸ List.mem_map.mpr ⟨p, hp2, rfl⟩) q hq1)
      · exact hco_c p hp2 q hq2 heq
    · have hc1 := hcnt_c q
      have ho_w_eq : o_w.flatten.count q = o₀.flatten.count q := by
        simpa [o_w, BackKeyTree.flatten] using hd_o q
      have hwo := hwout_ow_cnt q
      simp only [absOutKeys, List.flatMap_append, hdep_out, List.append_nil,
        BackKeyTree.flatten, List.count_append] at hc1 ⊢
      omega
  · have hdep_ent := interpAbsEntriesF_projLoans_replicate env L γt Γ Γ_symB S depEntries hdep_pl
    cases isDirect_c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl []; · itrivial
      isplitl [Hw_run Hrun_c]
      · iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m t_w t_c
          (.seq n_w need_c) (.seq o_w unemOut_c) false)
        iexists n_w, need_c, o_w, unemOut_c, false, done_c
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, h_seq_prop⟩
        iframe Hw_run Hrun_c
      · dsimp only [BackTree.allPost]
        iintro ⟨_, Hpost_tc⟩
        ihave Hent_c' := Hpost_c $$ Hpost_tc
        ihave Hent_dep := hdep_ent
        iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt C.entries depEntries
          fs_c (List.replicate depEntries.length .none) hlen_c).mpr
        iframe Hent_c' Hent_dep
    · simp only [↓reduceIte]
      isplitl [Hent_c]
      · ihave Hent_dep := hdep_ent
        iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt C.entries depEntries
          fs_c (List.replicate depEntries.length .none) hlen_c).mpr
        iframe Hent_c Hent_dep
      isplitl [Hw_run Hrun_c]
      · iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m t_w t_c
          (.seq n_w need_c) (.seq o_w unemOut_c) false)
        iexists n_w, need_c, o_w, unemOut_c, false, done_c
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, h_seq_prop⟩
        iframe Hw_run Hrun_c
      · iintro _; itrivial

end WrapPrePairsSection

end Stage2RoutingSection

end Aeneas.IrisWP
