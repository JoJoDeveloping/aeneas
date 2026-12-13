/-
  Compositional Backward-Closure Execution State (`BackTreeRun`, `InterpBackTreeInit`,
  `BackTreeRun_extends`, `BackTreeRun_done_allFired_idem`, and `BackTreePlan_mono`)
  (`Aeneas.IrisWP.OwnStateBackTreeRun`).
-/
import Proofs.Aeneas.IrisWP.OwnStateBackTreeCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section InterpAbsBackAndDag

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

section BackTreeSemantics

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

theorem WireSlotBag_removeSlotKey?_iff
    (m : SlotValMap ctx) (x : BackSlotKey × SymTy) :
    ∀ {pool rem : List (BackSlotKey × SymTy)},
      removeSlotKey? x pool = some rem →
      WireSlotBag env ctx bridge L γt slotRes pool m ⊣⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes x.1 x.2 m ∗
          WireSlotBag env ctx bridge L γt slotRes rem m
  | [], _, h => by simp [removeSlotKey?] at h
  | y :: ys, rem, h => by
    simp only [removeSlotKey?] at h
    split at h
    · rename_i heq; cases h
      simp only [beq_iff_eq] at heq; subst heq
      exact WireSlotBag_cons env ctx bridge L γt slotRes x ys m
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      refine (WireSlotBag_cons env ctx bridge L γt slotRes y ys m).trans ?_
      refine (BI.sep_congr .rfl (WireSlotBag_removeSlotKey?_iff m x htl)).trans ?_
      refine BI.sep_left_comm.trans ?_
      exact BI.sep_congr .rfl (WireSlotBag_cons env ctx bridge L γt slotRes y tl m).symm

theorem WireSlotBag_removeSlotKeys?_iff (m : SlotValMap ctx) :
    ∀ {sub pool rem : List (BackSlotKey × SymTy)},
      removeSlotKeys? sub pool = some rem →
      WireSlotBag env ctx bridge L γt slotRes pool m ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes sub m ∗
          WireSlotBag env ctx bridge L γt slotRes rem m
  | [], pool, rem, h => by
    simp only [removeSlotKeys?, Option.some.injEq] at h; subst h
    simp only [WireSlotBag_nil]
    exact BI.emp_sep.symm
  | x :: xs, pool, rem, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, h1, h2⟩
    refine (WireSlotBag_removeSlotKey?_iff env ctx bridge L γt slotRes m x h1).trans ?_
    refine (BI.sep_congr .rfl (WireSlotBag_removeSlotKeys?_iff m h2)).trans ?_
    refine BI.sep_assoc.symm.trans ?_
    exact BI.sep_congr (WireSlotBag_cons env ctx bridge L γt slotRes x xs m).symm .rfl

theorem WireSlotBag_of_count_eq (m : SlotValMap ctx) :
    ∀ xs ys : List (BackSlotKey × SymTy),
      (∀ p, xs.count p = ys.count p) →
      WireSlotBag env ctx bridge L γt slotRes xs m ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes ys m
  | [], ys, hcnt => by
    have hnil : ys = [] := by
      cases ys with
      | nil => rfl
      | cons y _ =>
        have h := hcnt y
        simp only [List.count_nil, List.count_cons, beq_self_eq_true, ↓reduceIte] at h
        omega
    subst hnil; exact .rfl
  | x :: xs, ys, hcnt => by
    have hx_pos : 0 < ys.count x := by
      rw [← hcnt x]; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
    obtain ⟨ys', hrm⟩ := removeSlotKey?_exists_of_mem (List.count_pos_iff.mp hx_pos)
    have hcnt' : ∀ p, xs.count p = ys'.count p := fun p => by
      have h1 := hcnt p
      have h2 := removeSlotKey?_count hrm p
      simp only [List.count_cons] at h1
      by_cases hxp : x = p
      · subst hxp; simp at h1 h2; omega
      · have hne : (x == p) = false := beq_false_of_ne hxp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2; omega
    refine (WireSlotBag_cons env ctx bridge L γt slotRes x xs m).trans ?_
    refine (BI.sep_congr .rfl (WireSlotBag_of_count_eq m xs ys' hcnt')).trans ?_
    exact (WireSlotBag_removeSlotKey?_iff env ctx bridge L γt slotRes m x hrm).symm

/-- Move keys in `rem` that are already populated in `m` (hence present in `avail`) into
    `need`'s active bag, preserving `removeSlotKeys?`, `List.count`, and unrelated `avail`. -/
theorem WireSlotBag_transferReady (m : SlotValMap ctx) :
    ∀ (rem need ext₀ avail : List (BackSlotKey × SymTy)),
      (∀ p ∈ rem, m p.1 = none ∨ p ∈ avail) →
      (rem.map Prod.fst).Nodup →
      removeSlotKeys? rem need = some ext₀ →
      WireSlotBag env ctx bridge L γt slotRes ext₀ m ∗
        WireSlotBag env ctx bridge L γt slotRes avail m ⊢@{IProp GF}
        ∃ rem' ext' avail' : List (BackSlotKey × SymTy),
          ⌜(∀ p ∈ rem', p ∈ rem ∧ m p.1 = none) ∧
            (∀ p ∈ rem, m p.1 = none → p ∈ rem') ∧
            (rem'.map Prod.fst).Nodup ∧
            removeSlotKeys? rem' need = some ext' ∧
            (∀ q ∈ avail', q ∈ avail) ∧
            (∀ q ∈ avail, q.1 ∉ rem.map Prod.fst → q ∈ avail') ∧
            (∀ q, rem'.count q ≤ rem.count q ∧
              avail'.count q + (rem.count q - rem'.count q) = avail.count q)⌝ ∗
          WireSlotBag env ctx bridge L γt slotRes ext' m ∗
          WireSlotBag env ctx bridge L γt slotRes avail' m
  | [], need, ext₀, avail, _, _, hrem => by
    simp only [removeSlotKeys?, Option.some.injEq] at hrem; subst hrem
    iintro ⟨Hext, Hav⟩
    iexists [], need, avail
    isplitr
    · ipureintro; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), .nil, rfl,
        (fun _ h => h), (fun _ h _ => h), (fun q => ⟨Nat.le_refl _, by simp⟩)⟩
    · iframe Hext Hav
  | p :: rs, need, ext₀, avail, hmem, hnd, hrem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at hrem
    rcases hrem with ⟨mid, h1, h2⟩
    by_cases hp : m p.1 = none
    · have hih := WireSlotBag_transferReady m rs mid ext₀ avail
        (fun q hq => hmem q (.tail _ hq)) hnd.2 h2
      refine hih.trans ?_
      iintro ⟨%rem', %ext', %avail', %⟨hsub, hnone, hndr, hrm, hqa, hq_keep, hcnt⟩, Hext, Hav⟩
      iexists (p :: rem'), ext', avail'
      isplitr
      · ipureintro
        refine ⟨(fun q hq => ?_), (fun q hq hqm => ?_), List.nodup_cons.mpr ⟨fun hc => ?_, hndr⟩,
          by simp only [removeSlotKeys?, h1, Option.bind_some, hrm], hqa,
          (fun q hq hnot => hq_keep q hq fun hc => hnot (by simp [hc])),
          (fun q => ?_)⟩
        · rcases List.mem_cons.mp hq with rfl | htl
          · exact ⟨.head _, hp⟩
          · exact ⟨.tail _ (hsub q htl).1, (hsub q htl).2⟩
        · rcases List.mem_cons.mp hq with rfl | htl
          · exact .head _
          · exact .tail _ (hnone q htl hqm)
        · simp only [List.mem_map] at hc
          rcases hc with ⟨q, hq, hqe⟩
          exact hnd.1 (List.mem_map.mpr ⟨q, (hsub q hq).1, hqe⟩)
        · have ⟨hcle, hceq⟩ := hcnt q
          simp only [List.count_cons]; omega
      · iframe Hext Hav
    · have hp_av : p ∈ avail := by
        rcases hmem p (.head _) with hno | hin
        · exact absurd hno hp
        · exact hin
      obtain ⟨avail₁, hav1⟩ := removeSlotKey?_exists_of_mem hp_av
      have hav_pres : ∀ q ∈ avail, q ≠ p → q ∈ avail₁ := by
        intro q hq hne
        clear h1 h2 hmem hp hp_av
        induction avail generalizing avail₁ with
        | nil => cases hq
        | cons y ys ihy =>
          simp only [removeSlotKey?] at hav1
          split at hav1
          · rename_i heq; cases hav1
            simp only [beq_iff_eq] at heq; subst heq
            rcases List.mem_cons.mp hq with rfl | hys
            · exact absurd rfl hne
            · exact hys
          · simp only [Option.map_eq_some_iff] at hav1
            rcases hav1 with ⟨tl, htl, rfl⟩
            rcases List.mem_cons.mp hq with rfl | hys
            · exact .head _
            · exact .tail _ (ihy tl htl hys)
      have hih_mem : ∀ q ∈ rs, m q.1 = none ∨ q ∈ avail₁ := fun q hq => by
        rcases hmem q (.tail _ hq) with hno | hin
        · exact Or.inl hno
        · exact Or.inr (hav_pres q hin fun heq => hnd.1 (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst heq⟩))
      iintro ⟨Hext0, Hav⟩
      icases (WireSlotBag_removeSlotKey?_iff env ctx bridge L γt slotRes m p hav1).1 $$ Hav with ⟨Hp, Hav1⟩
      have hih := WireSlotBag_transferReady m rs mid ext₀ avail₁ hih_mem hnd.2 h2
      icases hih $$ [Hext0 Hav1] with ⟨%rem', %ext', %avail', %⟨hsub, hnone, hndr, hrm, hqa, hq_keep, hcnt⟩, Hext', Hav'⟩
      · iframe Hext0 Hav1
      obtain ⟨ext_full, hext_rm, hext_p⟩ := removeSlotKey?_removeSlotKeys?_comm p h1 hrm
      iexists rem', ext_full, avail'
      isplitr
      · ipureintro
        refine ⟨(fun q hq => ⟨.tail _ (hsub q hq).1, (hsub q hq).2⟩),
          (fun q hq hqm => by
            rcases List.mem_cons.mp hq with rfl | htl
            · exact absurd hqm hp
            · exact hnone q htl hqm),
          hndr, hext_rm, (fun q hq => (removeSlotKey?_mem hav1).2 q (hqa q hq)),
          (fun q hq hnot => ?_), (fun q => ?_)⟩
        · rw [List.map_cons, List.mem_cons] at hnot
          have hne : q ≠ p := fun hc => hnot (Or.inl (congrArg Prod.fst hc))
          exact hq_keep q (hav_pres q hq hne) (fun hc => hnot (Or.inr hc))
        · have ⟨hcle, hceq⟩ := hcnt q
          have hc_av := removeSlotKey?_count hav1 q
          have hnot_p : rem'.count p = 0 := List.count_eq_zero.mpr fun hpm =>
            hnd.1 (List.mem_map.mpr ⟨p, (hsub p hpm).1, rfl⟩)
          simp only [List.count_cons]
          by_cases hqp : p = q
          · subst hqp; simp at hcle hceq hc_av hnot_p ⊢; omega
          · have hne1 : (p == q) = false := beq_false_of_ne hqp
            simp only [hne1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc_av ⊢; omega
      · isplitl [Hp Hext']
        · iapply (WireSlotBag_removeSlotKey?_iff env ctx bridge L γt slotRes m p hext_p).mpr
          iframe Hp Hext'
        · iexact Hav'

theorem WireSlotBag_removeSlotKeys?_combine (m : SlotValMap ctx)
    {c₁ n₁ e₁ c₂ n₂ e₂ : List (BackSlotKey × SymTy)}
    (h1 : removeSlotKeys? c₁ n₁ = some e₁)
    (h2 : removeSlotKeys? c₂ n₂ = some e₂) :
    ∃ ext_tot : List (BackSlotKey × SymTy),
      removeSlotKeys? (c₁ ++ c₂) (n₁ ++ n₂) = some ext_tot ∧
      (WireSlotBag env ctx bridge L γt slotRes ext_tot m ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (e₁ ++ e₂) m) := by
  have hc_le : ∀ p, (c₁ ++ c₂).count p ≤ (n₁ ++ n₂).count p := fun p => by
    have := removeSlotKeys?_count h1 p; have := removeSlotKeys?_count h2 p
    simp only [List.count_append]; omega
  obtain ⟨ext_tot, hext_rm⟩ := removeSlotKeys?_of_count_le (c₁ ++ c₂) (n₁ ++ n₂) hc_le
  have hcnt : ∀ p, ext_tot.count p = (e₁ ++ e₂).count p := fun p => by
    have := removeSlotKeys?_count hext_rm p
    have := removeSlotKeys?_count h1 p; have := removeSlotKeys?_count h2 p
    simp only [List.count_append] at *; omega
  exact ⟨ext_tot, hext_rm, WireSlotBag_of_count_eq env ctx bridge L γt slotRes m ext_tot (e₁ ++ e₂) hcnt⟩

theorem WireSlotBag_extends_except (keys : List (BackSlotKey × SymTy)) {K : List BackSlotKey}
    {m₁ m₂ : SlotValMap ctx} (hdisj : ∀ p ∈ keys, p.1 ∉ K)
    (hext : SlotMapExtendsExcept K m₁ m₂) :
    WireSlotBag env ctx bridge L γt slotRes keys m₁ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes keys m₂ := by
  induction keys with
  | nil => simp [WireSlotBag_nil]
  | cons p ps ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ps m₁).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes p ps m₂).2
    refine BI.sep_mono ?_ (ih fun q hq => hdisj q (.tail _ hq))
    unfold SlotResEntry
    iintro ⟨%a, %⟨hget, hrel⟩, Hpay⟩
    iexists a; isplitr
    · ipureintro; exact ⟨SlotValMap.getTyped?_of_eq_on (hext p.1 (hdisj p (.head _))) hget, hrel⟩
    · iexact Hpay

/-- Persistent pure axioms + linear consuming-polarity firing wand for a single unfired `BackLeaf`. -/
noncomputable def LeafReadySpec (u : BackLeaf ctx GF) : IProp GF :=
  iprop(
    ⌜(∀ m, SlotMapDisjoint m u.firedSet → ¬ SlotMapHasKeys m u.inKeys → PureRelayEq (u.fn m) m) ∧
      (∀ m, SlotMapAllFired m u.firedSet → PureRelayEq (u.fn m) m)⌝ ∗
    (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF)
       (F : List BackSlotKey) (Ψ_leaf : SlotValMap ctx → IProp GF),
      ⌜SlotMapDisjoint m_in u.firedSet ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ u.writtenKeys) ∧ SlotMapHasKeys m_in u.inKeys⌝ -∗
      u.held -∗
      NaPool γt (↑unsyncN) -∗
      WireSlotBag env ctx bridge L γt slotRes u.inKeys m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (u.fn m_in) Ψ_leaf -∗
      |={⊤}=> ∃ m_out : SlotValMap ctx,
        ⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out u.firedSet ∧
          SlotMapDisjoint m_out F⌝ ∗
        NaPool γt (↑unsyncN) ∗
        u.post ∗
        WireSlotBag env ctx bridge L γt slotRes u.outKeys m_out ∗
        Ψ_leaf m_out))

/-- Post-firing idempotency predicate and post-resource for an already-fired `BackLeaf`. -/
noncomputable def LeafFiredState {ctx : PolyTyCtx Eff krate fd}
    (u : BackLeaf ctx GF) (m : SlotValMap ctx) : IProp GF :=
  iprop(⌜SlotMapAllFired m u.firedSet ∧ ∀ m₀, SlotMapAllFired m₀ u.firedSet → PureRelayEq (u.fn m₀) m₀⌝ ∗ u.post)

/-- Idempotency condition for an already-executed `postWrap` layer (`postConv = true` or `done = true`):
    - If `postOverwrite = []` (`mutBorrowNested` etc.): `post` uses `insertIfAbsent` on `postNewOut`,
      so `SlotMapAllFired m (postNewOut.map Prod.fst)` suffices (preserved by `SlotMapExtendsOn`).
    - If `postOverwrite ≠ []` (`splitProjAdt` `.projBorrows`): `postOldOut ≠ []` and `SlotMapOverwritten m postOldOut`
      witness that every `p ∈ postOldOut` is overwritten with an incompatible type (preserved by `SlotMapExtendsOn`
      and implying `¬ SlotMapHasKeys m_ext postOldOut`). -/
def PostDoneIdem {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite : List BackSlotKey) : Prop :=
  (postOverwrite = [] ∧
    SlotMapAllFired m (postNewOut.map Prod.fst) ∧
    ∀ m_ext, SlotMapAllFired m_ext (postNewOut.map Prod.fst) → PureRelayEq (post m_ext) m_ext) ∨
  (postOverwrite ≠ [] ∧ postOldOut ≠ [] ∧ SlotMapOverwritten m postOldOut ∧
    ∀ m_ext, ¬ SlotMapHasKeys m_ext postOldOut → PureRelayEq (post m_ext) m_ext)

theorem PostDoneIdem.idem_of_extendsOn {ctx : PolyTyCtx Eff krate fd}
    {m m_ext : SlotValMap ctx}
    {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {postOldOut postNewOut : List (BackSlotKey × SymTy)} {postOverwrite : List BackSlotKey}
    (hguard : SlotMapExtendsOn
      (postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else [])) m m_ext)
    (hidem : PostDoneIdem m post postOldOut postNewOut postOverwrite) :
    PureRelayEq (post m_ext) m_ext := by
  rcases hidem with ⟨hemp, hfired, hfn⟩ | ⟨_, hne, hov, hfn⟩
  · have hsub : ∀ k ∈ postNewOut.map Prod.fst,
        k ∈ postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) :=
      fun k hk => List.mem_append_right _ (by simp [hemp, hk])
    exact hfn m_ext (hguard.allFired hsub hfired)
  · have hsub : ∀ k ∈ postOldOut.map Prod.fst,
        k ∈ postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) :=
      fun k hk => List.mem_append_left _ hk
    exact hfn m_ext ((hov.of_extendsOn (hguard.mono hsub)).not_hasKeys hne)

theorem PostDoneIdem.idem {ctx : PolyTyCtx Eff krate fd}
    {m m_ext : SlotValMap ctx}
    {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {postOldOut postNewOut : List (BackSlotKey × SymTy)} {postOverwrite : List BackSlotKey}
    (hext : SlotMapExtends m m_ext)
    (hidem : PostDoneIdem m post postOldOut postNewOut postOverwrite) :
    PureRelayEq (post m_ext) m_ext :=
  hidem.idem_of_extendsOn hext.to_on

theorem PostDoneIdem.of_extends_except {ctx : PolyTyCtx Eff krate fd}
    {over : List BackSlotKey} {m₁ m₂ : SlotValMap ctx}
    {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {postOldOut postNewOut : List (BackSlotKey × SymTy)} {postOverwrite : List BackSlotKey}
    (hext : SlotMapExtendsExcept over m₁ m₂)
    (hsame : ∀ k ∈ postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []),
      (m₂ k).isSome = (m₁ k).isSome)
    (hno_ov : postOverwrite ≠ [] → ∀ p ∈ postOldOut, p.1 ∈ over →
      (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p)
    (h : PostDoneIdem m₁ post postOldOut postNewOut postOverwrite) :
    PostDoneIdem m₂ post postOldOut postNewOut postOverwrite := by
  rcases h with ⟨hemp, hfired, hfn⟩ | ⟨hne_ov, hne_old, hov, hfn⟩
  · refine Or.inl ⟨hemp, SlotMapAllFired.of_eq_on (fun k hk => hsame k ?_) hfired, hfn⟩
    exact List.mem_append_right _ (by simp [hemp, hk])
  · refine Or.inr ⟨hne_ov, hne_old, (fun p hp => ?_), hfn⟩
    by_cases hmem : p.1 ∈ over
    · exact hno_ov hne_ov p hp hmem
    · obtain ⟨his, hno⟩ := hov p hp
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
      have hv2 : m₂ p.1 = some v := hext p.1 hmem v hv
      refine ⟨by simp [hv2], fun hhas => hno ?_⟩
      unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
      rwa [hv2, ← hv] at hhas

/-- True iff every unconverted (`preConv = false`) `.preWrap` node in `(t, need)` has
    `preNewIn ≠ []`. -/
def BackTree.NoEmptyUnconvPre {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackKeyTree → Prop
  | .compose t₁ t₂, .compose n₁ n₂ => t₁.NoEmptyUnconvPre n₁ ∧ t₂.NoEmptyUnconvPre n₂
  | .seq t₁ t₂, .seq n₁ n₂ => t₁.NoEmptyUnconvPre n₁ ∧ t₂.NoEmptyUnconvPre n₂
  | .preWrap _ pNew _ _ _ t₀, .preWrap preConv _ n_t =>
    (preConv = false → pNew ≠ []) ∧ t₀.NoEmptyUnconvPre n_t
  | .postWrap t₀ _ _ _ _ _, .postWrap _ _ n_t => t₀.NoEmptyUnconvPre n_t
  | .scopedPreWrap _ _ t₀, .scopedPreWrap _ n_t => t₀.NoEmptyUnconvPre n_t
  | _, _ => True

/-- Need-, unemitted-output-, and done-tracked execution state of `t : BackTree` at `m`. -/
noncomputable def BackTreeRun (m : SlotValMap ctx) :
    BackTree ctx GF → BackKeyTree → BackKeyTree → Bool → IProp GF
  | .leaf u, need, unemOut, false =>
    iprop(⌜need = .leaf u.inKeys ∧ unemOut = .leaf u.outKeys ∧ SlotMapDisjoint m u.firedSet⌝ ∗
      u.held ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u)
  | .leaf u, need, unemOut, true =>
    iprop(⌜need.flatten = [] ∧ unemOut.flatten = []⌝ ∗ LeafFiredState u m)
  | .compose t₁ t₂, need, unemOut, done =>
    iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree) (d₁ d₂ : Bool),
      ⌜need = .compose n₁ n₂ ∧ unemOut = .compose o₁ o₂ ∧ done = (d₁ && d₂) ∧
        (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys)⌝ ∗
      BackTreeRun m t₁ n₁ o₁ d₁ ∗ BackTreeRun m t₂ n₂ o₂ d₂)
  | .seq t₁ t₂, need, unemOut, done =>
    iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree) (d₁ d₂ : Bool),
      ⌜need = .seq n₁ n₂ ∧ unemOut = .seq o₁ o₂ ∧ done = (d₁ && d₂) ∧
        (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ p ∈ n₁.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1) ∧
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst)⌝ ∗
      BackTreeRun m t₁ n₁ o₁ d₁ ∗ BackTreeRun m t₂ n₂ o₂ d₂)
  | .preWrap pre preNewIn preOldIn preFired preInternal t, need, unemOut, false =>
    iprop(
      ∃ (preConv : Bool) (n_ext n_t o_t : BackKeyTree) (d_t : Bool),
        ⌜need = .preWrap preConv n_ext n_t ∧ unemOut = .preWrap false o_t o_t ∧
          (∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
          (preNewIn ≠ [] → preOldIn ≠ []) ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
          (preOldIn.map Prod.fst).Nodup ∧
          (∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys) ∧
          (∀ p ∈ preOldIn, ∀ q ∈ t.allOutKeys, p.1 ≠ q.1) ∧
          (∀ p ∈ preOldIn, p.1 ∉ t.writtenKeys) ∧
          (∀ p ∈ preNewIn, p.1 ∉ t.writtenKeys) ∧
          (∀ k ∈ preFired, k ∉ t.writtenKeys) ∧
          (preConv = false →
            SlotMapDisjoint m preFired ∧
            (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
            (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
            (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
            (∀ b ∈ t.bypassReqs, b.DoneAt m ∨
              ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
          (preConv = true →
            n_t = n_ext ∧ SlotMapAllFired m preFired ∧
            (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
            (∀ b ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses,
              BypassReady m b)) ∧
          (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
          (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
            (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
            SlotMapHasKeys m₀ preNewIn →
            ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
              SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
              (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
              (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))⌝ ∗
        (if preConv then iprop(emp) else
          □ iprop(∀ (m₀ m' : SlotValMap ctx),
            ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
              SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
            WireSlotBag env ctx bridge L γt slotRes preOldIn m')) ∗
        BackTreeRun m t n_t o_t d_t)
  | .preWrap pre _ _ preFired _ t, need, unemOut, true =>
    iprop(∃ n_t o_t : BackKeyTree,
      ⌜need.flatten = [] ∧ (∀ n_e n_i, need ≠ .preWrap false n_e n_i) ∧
        (∀ n_e n_i, need = .preWrap true n_e n_i → n_i = n_t) ∧
        unemOut.flatten = [] ∧ SlotMapAllFired m preFired ∧
        ∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext⌝ ∗
      BackTreeRun m t n_t o_t true)
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal, need, unemOut, false =>
    iprop(
      ∃ (postConv : Bool) (n_t o_ext o_t : BackKeyTree) (d_t : Bool),
        ⌜need = .postWrap false n_t n_t ∧ unemOut = .postWrap postConv o_ext o_t ∧
          postOldOut.length ≤ 1 ∧
          (postNewOut ≠ [] → postOldOut ≠ []) ∧
          (postOldOut.map Prod.fst).Nodup ∧
          (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
          (∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys) ∧
          (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
          (∀ p ∈ postNewOut, p.1 ∉ t.internalKeys ∧ (p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst) ∧
            (postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys)) ∧
          (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
          (∀ p ∈ postOldOut, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
          (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t.allOutKeys.count p ≤ 1) ∧
          (∀ q, postOldOut.count q ≤ t.allOutKeys.count q) ∧
          (∀ q ∈ postNewOut, t.allOutKeys.count q ≤ postOldOut.count q) ∧
          (∀ p ∈ t.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
            ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
          (postConv = false →
            SlotMapDisjoint m (postOldOut.map Prod.fst) ∧
            SlotMapDisjoint m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
            (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
            (∀ q, o_t.flatten.count q ≤ t.allOutKeys.count q) ∧
            (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
            (∀ b ∈ t.bypassReqs, b.DoneAt m ∨
              ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
          (postConv = true →
            o_ext = o_t ∧ (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q) ∧
            PostDoneIdem m post postOldOut postNewOut postOverwrite) ∧
          (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
          (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
          (∀ m₁ F, SlotMapDisjoint m₁ F →
            SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
            (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
            SlotMapHasKeys m₁ postOldOut →
            ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
              SlotMapDisjoint m₂ F ∧
              (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
              PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
              (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
                ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))⌝ ∗
        (if postConv then iprop(emp) else
          □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
            ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
              SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
              SlotMapHasKeys m₁ postOldOut⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
            WireSlotBag env ctx bridge L γt slotRes postNewOut m₂)) ∗
        BackTreeRun m t n_t o_t d_t)
  | .postWrap t post postOldOut postNewOut postOverwrite _, need, unemOut, true =>
    iprop(∃ n_t o_t : BackKeyTree,
      ⌜need.flatten = [] ∧ (∀ c n_e n_i, need = .postWrap c n_e n_i → n_i = n_t) ∧
        unemOut.flatten = [] ∧
        PostDoneIdem m post postOldOut postNewOut postOverwrite⌝ ∗
      BackTreeRun m t n_t o_t true)
  | .scopedPreWrap wrapFn coercions t, need, unemOut, false =>
    iprop(
      ∃ (n_ext n_t o_t : BackKeyTree) (d_t : Bool)
        (cs_rem : List (BackSlotKey × SymTy × SymTy))
        (preOf : SlotValMap ctx → SlotValMap ctx)
        (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
        ⌜need = .scopedPreWrap n_ext n_t ∧ unemOut = .scopedPreWrap o_t o_t ∧
          (coercions.map Prod.fst).Nodup ∧
          (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
          (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
          (∀ c ∈ coercions, ∀ q ∈ t.allOutKeys, c.1 ≠ q.1) ∧
          (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
          (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten) ∧
          (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem) ∧
          (cs_rem.map Prod.fst).Nodup ∧
          (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
          (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
          (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
                n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) ∧
          (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
          (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
          (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
          (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
            (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
            (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
        □ (∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
            ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
        □ (∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
            ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧
              (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) ∗
        BackTreeRun m t n_t o_t d_t)
  | .scopedPreWrap wrapFn coercions t, need, unemOut, true =>
    iprop(∃ (n_t o_t : BackKeyTree)
        (preOf : SlotValMap ctx → SlotValMap ctx)
        (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
      ⌜need.flatten = [] ∧ (∀ n_e n_i, need = .scopedPreWrap n_e n_i → n_i = n_t) ∧
        unemOut.flatten = [] ∧
        (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
        (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
        (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
        (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
        (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
        (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
          (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
          (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
      BackTreeRun m t n_t o_t true)
  | .bypass fn sig _, need, unemOut, _ =>
    iprop(⌜need = .leaf [] ∧ unemOut = .leaf [] ∧
      (∀ m₀, sig.IdleAt m₀ → PureRelayEq (fn m₀) m₀) ∧
      (∀ m₀, sig.DoneAt m₀ → PureRelayEq (fn m₀) m₀)⌝)

/-- Initial unfired state of `t : BackTree` matching `need : BackKeyTree`. -/
noncomputable def InterpBackTreeInit :
    BackTree ctx GF → BackKeyTree → IProp GF
  | .leaf u, need => iprop(⌜need = .leaf u.inKeys⌝ ∗ u.held ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u)
  | .compose t₁ t₂, need =>
    iprop(∃ n₁ n₂ : BackKeyTree,
      ⌜need = .compose n₁ n₂ ∧
        (∀ k ∈ t₂.guardKeys, k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, k ∉ t₂.writtenKeys)⌝ ∗
      InterpBackTreeInit t₁ n₁ ∗ InterpBackTreeInit t₂ n₂)
  | .seq t₁ t₂, need =>
    iprop(∃ n₁ n₂ : BackKeyTree,
      ⌜need = .seq n₁ n₂ ∧
        (∀ k ∈ t₂.guardKeys, k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, k ∉ t₂.writtenKeys) ∧
        (∀ p ∈ n₁.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1) ∧
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst)⌝ ∗
      InterpBackTreeInit t₁ n₁ ∗ InterpBackTreeInit t₂ n₂)
  | .preWrap pre preNewIn preOldIn preFired preInternal t, need =>
    iprop(
      ∃ n_ext n_t : BackKeyTree,
        ⌜need = .preWrap false n_ext n_t ∧
          (∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
          (preNewIn ≠ [] → preOldIn ≠ []) ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
          (preOldIn.map Prod.fst).Nodup ∧
          (∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys) ∧
          (∀ p ∈ preOldIn, ∀ q ∈ t.allOutKeys, p.1 ≠ q.1) ∧
          (∀ p ∈ preOldIn, p.1 ∉ t.writtenKeys) ∧
          (∀ p ∈ preNewIn, p.1 ∉ t.writtenKeys) ∧
          (∀ k ∈ preFired, k ∉ t.writtenKeys) ∧
          (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
          (∀ k ∈ t.bypassGuardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) ∧
          (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
          (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
          (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
          (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
            (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
            SlotMapHasKeys m₀ preNewIn →
            ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
              SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
              (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
              (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))⌝ ∗
        □ (∀ (m₀ m' : SlotValMap ctx),
            ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
              SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
            WireSlotBag env ctx bridge L γt slotRes preOldIn m') ∗
        InterpBackTreeInit t n_t)
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal, need =>
    iprop(
      ∃ n_t : BackKeyTree,
        ⌜need = .postWrap false n_t n_t ∧
          postOldOut.length ≤ 1 ∧
          (postNewOut ≠ [] → postOldOut ≠ []) ∧
          (postOldOut.map Prod.fst).Nodup ∧
          (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
          (∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys) ∧
          (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
          (∀ p ∈ postNewOut, p.1 ∉ t.internalKeys ∧ (p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst) ∧
            (postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys)) ∧
          (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
          (∀ p ∈ postOldOut, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
          (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t.allOutKeys.count p ≤ 1) ∧
          (∀ k ∈ t.bypassGuardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) ∧
          (∀ q, postOldOut.count q ≤ t.allOutKeys.count q) ∧
          (∀ q ∈ postNewOut, t.allOutKeys.count q ≤ postOldOut.count q) ∧
          (∀ p ∈ t.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
            ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
          (∀ q, ((removeSlotKeys? postOldOut t.allOutKeys).getD t.allOutKeys ++ postNewOut).count q +
              postOldOut.count q = t.allOutKeys.count q + postNewOut.count q) ∧
          (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
          (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
          (∀ m₁ F, SlotMapDisjoint m₁ F →
            SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
            (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
            SlotMapHasKeys m₁ postOldOut →
            ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
              SlotMapDisjoint m₂ F ∧
              (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
              PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
              (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
                ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))⌝ ∗
        □ (∀ (m₁ m₂ : SlotValMap ctx),
            ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
              SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
              SlotMapHasKeys m₁ postOldOut⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
            WireSlotBag env ctx bridge L γt slotRes postNewOut m₂) ∗
        InterpBackTreeInit t n_t)
  | .scopedPreWrap wrapFn coercions t, need =>
    iprop(
      ∃ (n_ext n_t : BackKeyTree)
        (preOf : SlotValMap ctx → SlotValMap ctx)
        (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
        ⌜need = .scopedPreWrap n_ext n_t ∧
          (coercions.map Prod.fst).Nodup ∧
          (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
          (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
          (∀ c ∈ coercions, ∀ q ∈ t.allOutKeys, c.1 ≠ q.1) ∧
          (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
          (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten) ∧
          (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
          (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
          (∀ q, n_ext.flatten.count q + (coercions.map fun c => (c.1, c.2.2)).count q =
                n_t.flatten.count q + (coercions.map fun c => (c.1, c.2.1)).count q) ∧
          (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
          (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
          (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
          (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
            (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
            (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
        □ (∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
            ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
        □ (∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
            ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧
              (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) ∗
        InterpBackTreeInit t n_t)
  | .bypass fn sig _, need =>
    iprop(⌜need = .leaf [] ∧
      (∀ m₀, sig.IdleAt m₀ → PureRelayEq (fn m₀) m₀) ∧
      (∀ m₀, sig.DoneAt m₀ → PureRelayEq (fn m₀) m₀)⌝)

theorem InterpBackTreeInit_to_run (t : BackTree ctx GF) (need : BackKeyTree)
    (m : SlotValMap ctx) (hdisj : SlotMapDisjoint m t.guardKeys) :
    InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need t.allOutKeyTree false := by
  induction t generalizing need with
  | leaf u =>
    unfold InterpBackTreeInit BackTreeRun BackTree.allOutKeyTree
    iintro ⟨%hn, Hheld, Hspec⟩
    isplitr; · ipureintro; exact ⟨hn, rfl, hdisj⟩
    iframe Hheld Hspec
  | compose t₁ t₂ ih₁ ih₂ =>
    rw [BackTree.guardKeys, SlotMapDisjoint.append_iff] at hdisj
    unfold InterpBackTreeInit BackTreeRun BackTree.allOutKeyTree
    iintro ⟨%n₁, %n₂, %⟨hn, hd12, hd21, hbp12, hbp21⟩, H1, H2⟩
    iexists n₁, n₂, t₁.allOutKeyTree, t₂.allOutKeyTree, false, false
    isplitr
    · ipureintro
      exact ⟨hn, rfl, rfl, (fun k hk _ => hd12 k hk), (fun k hk _ => hd21 k hk),
        (fun b hb => Or.inr ((hbp12 b hb).imp id fun h => h.imp id fun hk k hkb _ => hk k hkb)),
        (fun b hb => Or.inr ((hbp21 b hb).imp id fun h => h.imp id fun hk k hkb _ => hk k hkb))⟩
    isplitl [H1]
    · iapply (ih₁ n₁ hdisj.1); iexact H1
    · iapply (ih₂ n₂ hdisj.2); iexact H2
  | seq t₁ t₂ ih₁ ih₂ =>
    rw [BackTree.guardKeys, SlotMapDisjoint.append_iff] at hdisj
    unfold InterpBackTreeInit BackTreeRun BackTree.allOutKeyTree
    iintro ⟨%n₁, %n₂, %⟨hn, hd12, hd21, hbp12, hbp21, hn1o2, hi1o2⟩, H1, H2⟩
    iexists n₁, n₂, t₁.allOutKeyTree, t₂.allOutKeyTree, false, false
    isplitr
    · ipureintro
      exact ⟨hn, rfl, rfl, (fun k hk _ => hd12 k hk), (fun k hk _ => hd21 k hk),
        (fun b hb => Or.inr ((hbp12 b hb).imp id fun h => h.imp id fun hk k hkb _ => hk k hkb)),
        (fun b hb => Or.inr ((hbp21 b hb).imp id fun h => h.imp id fun hk k hkb _ => hk k hkb)),
        hn1o2, hi1o2⟩
    isplitl [H1]
    · iapply (ih₁ n₁ hdisj.1); iexact H1
    · iapply (ih₂ n₂ hdisj.2); iexact H2
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    rw [BackTree.guardKeys, SlotMapDisjoint.append_iff, SlotMapDisjoint.append_iff] at hdisj
    unfold InterpBackTreeInit BackTreeRun BackTree.allOutKeyTree
    iintro ⟨%n_ext, %n_t, %⟨hn, h1, hne_in, hne, h2, h3, h4, h4w1, h4w2, h4wf, h5, hbp, h6, h7, h8, h9⟩, #Hconv, Ht⟩
    iexists false, n_ext, n_t, t.allOutKeyTree, false
    isplitr
    · ipureintro
      exact ⟨hn, rfl, h1, hne_in, hne, h2, h3, h4, h4w1, h4w2, h4wf,
        (fun _ => ⟨hdisj.1.1, h5, h6, h7,
          fun b hb => Or.inr fun k hk => hbp k (List.mem_flatMap.mpr ⟨b, hb, hk⟩)⟩),
        (fun hc => by cases hc), h8, h9⟩
    isplitl []; · simp only [Bool.false_eq_true, ↓reduceIte]; imodintro; iexact Hconv
    iapply (ih n_t hdisj.1.2); iexact Ht
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    rw [BackTree.guardKeys, SlotMapDisjoint.append_iff, SlotMapDisjoint.append_iff] at hdisj
    unfold InterpBackTreeInit BackTree.allOutKeyTree
    iintro ⟨%n_t, %⟨hn, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, hbp, h3, h3n, hno_coll, h4, h5, h5d, h6⟩, #Hconv, Ht⟩
    conv => rhs; unfold BackTreeRun
    iexists false, n_t, (.leaf ((removeSlotKeys? postOldOut t.allOutKeys).getD t.allOutKeys ++ postNewOut)),
      t.allOutKeyTree, false
    isplitr
    · ipureintro
      refine ⟨hn, rfl, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, h3, h3n, hno_coll,
        (fun _ => ⟨hdisj.1.2, hdisj.2, ?_, ?_, ?_,
          fun b hb => Or.inr fun k hk => hbp k (List.mem_flatMap.mpr ⟨b, hb, hk⟩)⟩),
        (fun hc => by cases hc), h5, h5d, h6⟩
      · simpa [BackTree.allOutKeyTree_flatten] using h3
      · intro q; simp [BackTree.allOutKeyTree_flatten]
      · simpa [BackKeyTree.flatten, BackTree.allOutKeyTree_flatten] using h4
    isplitl []; · simp only [Bool.false_eq_true, ↓reduceIte]; imodintro; iexact Hconv
    iapply (ih n_t hdisj.1.1); iexact Ht
  | scopedPreWrap wrapFn coercions t ih =>
    unfold InterpBackTreeInit BackTree.allOutKeyTree
    iintro ⟨%n_ext, %n_t, %preOf, %restoreOf, %⟨hn, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
    conv => rhs; unfold BackTreeRun
    iexists n_ext, n_t, t.allOutKeyTree, false, coercions, preOf, restoreOf
    isplitr; · ipureintro; exact ⟨hn, rfl, h1, h1ne, h2, h3, hbp, (fun c hc => ⟨hc, h3a c hc⟩), (fun c hc _ => hc), h1, h3b, h3c, h4, h5, h6, h7, h8⟩
    isplitl []; · imodintro; iexact Hf
    isplitl []; · imodintro; iexact Hb
    iapply (ih n_t hdisj); iexact Ht
  | bypass fn sig _ =>
    unfold InterpBackTreeInit BackTreeRun BackTree.allOutKeyTree
    iintro %⟨hn, hp1, hp2⟩
    ipureintro; exact ⟨hn, rfl, hp1, hp2⟩

theorem BackTreeRun_extends_except (t : BackTree ctx GF) {over : List BackSlotKey}
    {m₁ m₂ : SlotValMap ctx}
    (hext : SlotMapExtendsExcept over m₁ m₂)
    (hnone : ∀ k, m₂ k = none → m₁ k = none)
    (hsame : ∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (_hno_gin : ∀ k ∈ t.guardInKeys, k ∉ over)
    (hno_postOld : ∀ p ∈ t.postOldOutPairs, p.1 ∈ over →
      (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p)
    (hbp_pres : ∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ over ∨ (m₂ k).isSome = (m₁ k).isSome)
    (hbp_over : ∀ b ∈ t.bypassReqs, ∀ p ∈ b.overOldPairs, p.1 ∈ over →
      (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m₁ t need unemOut done ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m₂ t need unemOut done := by
  have hdisj_of_same : ∀ {ks}, (∀ k ∈ ks, (m₂ k).isSome = (m₁ k).isSome) →
      SlotMapDisjoint m₁ ks → SlotMapDisjoint m₂ ks := by
    intro ks hs hd k hk
    have hsk := hs k hk
    rw [hd k hk] at hsk
    cases hm : m₂ k <;> simp [hm] at hsk ⊢
  induction t generalizing need unemOut done with
  | leaf u =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%⟨hn, hu, hd⟩, Hheld, Hspec⟩
      isplitr; · ipureintro; exact ⟨hn, hu, hdisj_of_same hsame hd⟩
      iframe Hheld Hspec
    · unfold BackTreeRun LeafFiredState
      iintro ⟨%hn, %⟨hall, hidem⟩, Hpost⟩
      isplitr; · ipureintro; exact hn
      isplitr; · ipureintro; exact ⟨SlotMapAllFired.of_eq_on hsame hall, hidem⟩
      iexact Hpost
  | compose t₁ t₂ ih₁ ih₂ =>
    have hs1 : ∀ k ∈ t₁.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_left _ hk)
    have hs2 : ∀ k ∈ t₂.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_right _ hk)
    have hg1 : ∀ k ∈ t₁.guardInKeys, k ∉ over := fun k hk => _hno_gin k (List.mem_append_left _ hk)
    have hg2 : ∀ k ∈ t₂.guardInKeys, k ∉ over := fun k hk => _hno_gin k (List.mem_append_right _ hk)
    have hp1 : ∀ p ∈ t₁.postOldOutPairs, p.1 ∈ over → (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p :=
      fun p hp => hno_postOld p (List.mem_append_left _ hp)
    have hp2 : ∀ p ∈ t₂.postOldOutPairs, p.1 ∈ over → (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p :=
      fun p hp => hno_postOld p (List.mem_append_right _ hp)
    have hbp1 : ∀ b ∈ t₁.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ over ∨ (m₂ k).isSome = (m₁ k).isSome :=
      fun b hb k hk => by
        by_cases hown : b ∈ t₂.ownedBypasses
        · exact Or.inr (hs2 k (t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hown, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩)))
        · exact hbp_pres b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) k hk
    have hbp2 : ∀ b ∈ t₂.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ over ∨ (m₂ k).isSome = (m₁ k).isSome :=
      fun b hb k hk => by
        by_cases hown : b ∈ t₁.ownedBypasses
        · exact Or.inr (hs1 k (t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hown, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩)))
        · exact hbp_pres b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) k hk
    have hbpo1 : ∀ b ∈ t₁.bypassReqs, ∀ p ∈ b.overOldPairs, p.1 ∈ over →
        (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p := fun b hb p hp hov => by
      by_cases hown : b ∈ t₂.ownedBypasses
      · exact hp2 p ((t₂.ownedBypasses_done_sub hown).2 p hp) hov
      · exact hbp_over b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) p hp hov
    have hbpo2 : ∀ b ∈ t₂.bypassReqs, ∀ p ∈ b.overOldPairs, p.1 ∈ over →
        (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p := fun b hb p hp hov => by
      by_cases hown : b ∈ t₁.ownedBypasses
      · exact hp1 p ((t₁.ownedBypasses_done_sub hown).2 p hp) hov
      · exact hbp_over b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) p hp hov
    have hdone_bp1 : ∀ b ∈ t₁.bypassReqs, b.DoneAt m₁ → b.DoneAt m₂ := fun b hb ⟨hf, ho⟩ =>
      ⟨fun k hk => by
        rcases hbp1 b hb k (List.mem_append_left _ hk) with hnot | heq
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf k hk); simp [hext k hnot v hv]
        · rw [heq]; exact hf k hk,
       fun p hp => by
        by_cases hmem : p.1 ∈ over
        · exact hbpo1 b hb p hp hmem
        · obtain ⟨his, hno⟩ := ho p hp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
          have hv2 := hext p.1 hmem v hv
          refine ⟨by simp [hv2], fun hhas => hno ?_⟩
          unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
          rwa [hv2, ← hv] at hhas⟩
    have hdone_bp2 : ∀ b ∈ t₂.bypassReqs, b.DoneAt m₁ → b.DoneAt m₂ := fun b hb ⟨hf, ho⟩ =>
      ⟨fun k hk => by
        rcases hbp2 b hb k (List.mem_append_left _ hk) with hnot | heq
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf k hk); simp [hext k hnot v hv]
        · rw [heq]; exact hf k hk,
       fun p hp => by
        by_cases hmem : p.1 ∈ over
        · exact hbpo2 b hb p hp hmem
        · obtain ⟨his, hno⟩ := ho p hp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
          have hv2 := hext p.1 hmem v hv
          refine ⟨by simp [hv2], fun hhas => hno ?_⟩
          unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
          rwa [hv2, ← hv] at hhas⟩
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn, ho, hd, h12g, h21g, h12b, h21b⟩, H1, H2⟩
    iexists n₁, n₂, o₁, o₂, d₁, d₂; isplitr
    · ipureintro
      refine ⟨hn, ho, hd, (fun k hk hm => h12g k hk ?_), (fun k hk hm => h21g k hk ?_),
        (fun b hb => (h12b b hb).imp (hdone_bp2 b hb)
          (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (hnone k hm))))),
        (fun b hb => (h21b b hb).imp (hdone_bp1 b hb)
          (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (hnone k hm)))))⟩
      · have hsk := hs2 k hk; rw [hm] at hsk; cases hm1 : m₁ k <;> simp [hm1] at hsk ⊢
      · have hsk := hs1 k hk; rw [hm] at hsk; cases hm1 : m₁ k <;> simp [hm1] at hsk ⊢
    isplitl [H1]
    · iapply (ih₁ hs1 hg1 hp1 hbp1 hbpo1 n₁ o₁ d₁); iexact H1
    · iapply (ih₂ hs2 hg2 hp2 hbp2 hbpo2 n₂ o₂ d₂); iexact H2
  | seq t₁ t₂ ih₁ ih₂ =>
    have hs1 : ∀ k ∈ t₁.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_left _ hk)
    have hs2 : ∀ k ∈ t₂.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_right _ hk)
    have hg1 : ∀ k ∈ t₁.guardInKeys, k ∉ over := fun k hk => _hno_gin k (List.mem_append_left _ hk)
    have hg2 : ∀ k ∈ t₂.guardInKeys, k ∉ over := fun k hk => _hno_gin k (List.mem_append_right _ hk)
    have hp1 : ∀ p ∈ t₁.postOldOutPairs, p.1 ∈ over → (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p :=
      fun p hp => hno_postOld p (List.mem_append_left _ hp)
    have hp2 : ∀ p ∈ t₂.postOldOutPairs, p.1 ∈ over → (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p :=
      fun p hp => hno_postOld p (List.mem_append_right _ hp)
    have hbp1 : ∀ b ∈ t₁.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ over ∨ (m₂ k).isSome = (m₁ k).isSome :=
      fun b hb k hk => by
        by_cases hown : b ∈ t₂.ownedBypasses
        · exact Or.inr (hs2 k (t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hown, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩)))
        · exact hbp_pres b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) k hk
    have hbp2 : ∀ b ∈ t₂.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ over ∨ (m₂ k).isSome = (m₁ k).isSome :=
      fun b hb k hk => by
        by_cases hown : b ∈ t₁.ownedBypasses
        · exact Or.inr (hs1 k (t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hown, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩)))
        · exact hbp_pres b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) k hk
    have hbpo1 : ∀ b ∈ t₁.bypassReqs, ∀ p ∈ b.overOldPairs, p.1 ∈ over →
        (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p := fun b hb p hp hov => by
      by_cases hown : b ∈ t₂.ownedBypasses
      · exact hp2 p ((t₂.ownedBypasses_done_sub hown).2 p hp) hov
      · exact hbp_over b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) p hp hov
    have hbpo2 : ∀ b ∈ t₂.bypassReqs, ∀ p ∈ b.overOldPairs, p.1 ∈ over →
        (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p := fun b hb p hp hov => by
      by_cases hown : b ∈ t₁.ownedBypasses
      · exact hp1 p ((t₁.ownedBypasses_done_sub hown).2 p hp) hov
      · exact hbp_over b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hown]⟩)) p hp hov
    have hdone_bp1 : ∀ b ∈ t₁.bypassReqs, b.DoneAt m₁ → b.DoneAt m₂ := fun b hb ⟨hf, ho⟩ =>
      ⟨fun k hk => by
        rcases hbp1 b hb k (List.mem_append_left _ hk) with hnot | heq
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf k hk); simp [hext k hnot v hv]
        · rw [heq]; exact hf k hk,
       fun p hp => by
        by_cases hmem : p.1 ∈ over
        · exact hbpo1 b hb p hp hmem
        · obtain ⟨his, hno⟩ := ho p hp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
          have hv2 := hext p.1 hmem v hv
          refine ⟨by simp [hv2], fun hhas => hno ?_⟩
          unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
          rwa [hv2, ← hv] at hhas⟩
    have hdone_bp2 : ∀ b ∈ t₂.bypassReqs, b.DoneAt m₁ → b.DoneAt m₂ := fun b hb ⟨hf, ho⟩ =>
      ⟨fun k hk => by
        rcases hbp2 b hb k (List.mem_append_left _ hk) with hnot | heq
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf k hk); simp [hext k hnot v hv]
        · rw [heq]; exact hf k hk,
       fun p hp => by
        by_cases hmem : p.1 ∈ over
        · exact hbpo2 b hb p hp hmem
        · obtain ⟨his, hno⟩ := ho p hp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
          have hv2 := hext p.1 hmem v hv
          refine ⟨by simp [hv2], fun hhas => hno ?_⟩
          unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
          rwa [hv2, ← hv] at hhas⟩
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn, ho, hd, h12g, h21g, h12b, h21b, hn1o2, hi1o2⟩, H1, H2⟩
    iexists n₁, n₂, o₁, o₂, d₁, d₂; isplitr
    · ipureintro
      refine ⟨hn, ho, hd, (fun k hk hm => h12g k hk ?_), (fun k hk hm => h21g k hk ?_),
        (fun b hb => (h12b b hb).imp (hdone_bp2 b hb)
          (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (hnone k hm))))),
        (fun b hb => (h21b b hb).imp (hdone_bp1 b hb)
          (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (hnone k hm))))),
        hn1o2, hi1o2⟩
      · have hsk := hs2 k hk; rw [hm] at hsk; cases hm1 : m₁ k <;> simp [hm1] at hsk ⊢
      · have hsk := hs1 k hk; rw [hm] at hsk; cases hm1 : m₁ k <;> simp [hm1] at hsk ⊢
    isplitl [H1]
    · iapply (ih₁ hs1 hg1 hp1 hbp1 hbpo1 n₁ o₁ d₁); iexact H1
    · iapply (ih₂ hs2 hg2 hp2 hbp2 hbpo2 n₂ o₂ d₂); iexact H2
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    have hs_pre : ∀ k ∈ preFired, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_left _ (List.mem_append_left _ hk))
    have hs_t : ∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_left _ (List.mem_append_right _ hk))
    have hg_t : ∀ k ∈ t.guardInKeys, k ∉ over := fun k hk => _hno_gin k (List.mem_append_left _ hk)
    have hdone_bp : ∀ b ∈ t.bypassReqs, b.DoneAt m₁ → b.DoneAt m₂ := fun b hb ⟨hf, ho⟩ =>
      ⟨fun k hk => by
        rcases hbp_pres b hb k (List.mem_append_left _ hk) with hnot | heq
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf k hk); simp [hext k hnot v hv]
        · rw [heq]; exact hf k hk,
       fun p hp => by
        by_cases hmem : p.1 ∈ over
        · exact hbp_over b hb p hp hmem
        · obtain ⟨his, hno⟩ := ho p hp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
          have hv2 := hext p.1 hmem v hv
          refine ⟨by simp [hv2], fun hhas => hno ?_⟩
          unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
          rwa [hv2, ← hv] at hhas⟩
    cases done
    · unfold BackTreeRun
      iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨hn, ho, h1, hne_in, hne, h2, h3, h4, h4w1, h4w2, h4wf, hf, ht, hno, hok⟩,
        Hconv, Ht⟩
      iexists preConv, n_ext, n_t, o_t, d_t
      isplitr
      · ipureintro
        exact ⟨hn, ho, h1, hne_in, hne, h2, h3, h4, h4w1, h4w2, h4wf,
          (fun hc => let ⟨hd, h5, ha, hb, hbp⟩ := hf hc
                     ⟨hdisj_of_same hs_pre hd, h5, ha, hb,
                       fun b hb_mem => (hbp b hb_mem).imp (hdone_bp b hb_mem) id⟩),
          (fun hc => let ⟨ha, hb, hid, hown⟩ := ht hc
                     ⟨ha, SlotMapAllFired.of_eq_on hs_pre hb, hid,
                       fun b hb_mem => BypassReady.of_extends_except_pair_guard
                         (fun k hk => hsame k ((BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypassKeys_sub_guardKeys
                           (List.mem_flatMap.mpr ⟨b, hb_mem, hk⟩)))
                         (fun p hp his hno => by
                           have hp_post := ((BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses_done_sub hb_mem).2 p hp
                           by_cases hmem : p.1 ∈ over
                           · exact hno_postOld p hp_post hmem
                           · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
                             have hv2 := hext p.1 hmem v hv
                             refine ⟨by simp [hv2], fun hhas => hno ?_⟩
                             unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
                             rwa [hv2, ← hv] at hhas)
                         (hown b hb_mem)⟩),
          hno, hok⟩
      isplitl [Hconv]; · iexact Hconv
      iapply (ih hs_t hg_t hno_postOld hbp_pres hbp_over n_t o_t d_t); iexact Ht
    · unfold BackTreeRun
      iintro ⟨%n_t, %o_t, %⟨hn, hne_need, hni_eq, ho, hall, hidem⟩, Ht⟩
      iexists n_t, o_t
      isplitr; · ipureintro; exact ⟨hn, hne_need, hni_eq, ho, SlotMapAllFired.of_eq_on hs_pre hall, hidem⟩
      · iapply (ih hs_t hg_t hno_postOld hbp_pres hbp_over n_t o_t true); iexact Ht
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    have hs_t : ∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_left _ (List.mem_append_left _ hk))
    have hs_old : ∀ k ∈ postOldOut.map Prod.fst, (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_left _ (List.mem_append_right _ hk))
    have hs_new : ∀ k ∈ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []),
        (m₂ k).isSome = (m₁ k).isSome := fun k hk =>
      hsame k (List.mem_append_right _ hk)
    have hs_wrap : ∀ k ∈ postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []),
        (m₂ k).isSome = (m₁ k).isSome := fun k hk => by
      rcases List.mem_append.mp hk with h1 | h2
      · exact hs_old k h1
      · exact hs_new k h2
    have hp_t : ∀ p ∈ t.postOldOutPairs, p.1 ∈ over → (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p :=
      fun p hp => hno_postOld p (List.mem_append_left _ hp)
    have hno_ov : postOverwrite ≠ [] → ∀ p ∈ postOldOut, p.1 ∈ over →
        (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p := fun hne p hp => by
      have hne_b : postOverwrite.isEmpty = false := by
        cases postOverwrite with | nil => exact absurd rfl hne | cons _ _ => rfl
      exact hno_postOld p (List.mem_append_right _ (by simp [hne_b, hp]))
    have hdone_bp : ∀ b ∈ t.bypassReqs, b.DoneAt m₁ → b.DoneAt m₂ := fun b hb ⟨hf, ho⟩ =>
      ⟨fun k hk => by
        rcases hbp_pres b hb k (List.mem_append_left _ hk) with hnot | heq
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf k hk); simp [hext k hnot v hv]
        · rw [heq]; exact hf k hk,
       fun p hp => by
        by_cases hmem : p.1 ∈ over
        · exact hbp_over b hb p hp hmem
        · obtain ⟨his, hno⟩ := ho p hp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
          have hv2 := hext p.1 hmem v hv
          refine ⟨by simp [hv2], fun hhas => hno ?_⟩
          unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
          rwa [hv2, ← hv] at hhas⟩
    cases done
    · unfold BackTreeRun
      iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %⟨hn, ho, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, h2ao, h2no, hno_coll, hf, ht, hno, hno_done, hok⟩,
        Hconv, Ht⟩
      iexists postConv, n_t, o_ext, o_t, d_t
      isplitr
      · ipureintro
        exact ⟨hn, ho, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, h2ao, h2no, hno_coll,
          (fun hc => let ⟨hd1, hd2, ha, hb, hc', hbp⟩ := hf hc
                     ⟨hdisj_of_same hs_old hd1, hdisj_of_same hs_new hd2, ha, hb, hc',
                       fun b hb_mem => (hbp b hb_mem).imp (hdone_bp b hb_mem) id⟩),
          (fun hc => let ⟨ha, hb, hid⟩ := ht hc
                     ⟨ha, hb, hid.of_extends_except hext hs_wrap hno_ov⟩),
          hno, hno_done, hok⟩
      isplitl [Hconv]; · iexact Hconv
      iapply (ih hs_t _hno_gin hp_t hbp_pres hbp_over n_t o_t d_t); iexact Ht
    · unfold BackTreeRun
      iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hidem⟩, Ht⟩
      iexists n_t, o_t
      isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hidem.of_extends_except hext hs_wrap hno_ov⟩
      · iapply (ih hs_t _hno_gin hp_t hbp_pres hbp_over n_t o_t true); iexact Ht
  | scopedPreWrap wrapFn coercions t ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf, %hp, #Hf, #Hb, Ht⟩
      iexists n_ext, n_t, o_t, d_t, cs_rem, preOf, restoreOf
      isplitr; · ipureintro; exact hp
      isplitl []; · imodintro; iexact Hf
      isplitl []; · imodintro; iexact Hb
      iapply (ih hsame _hno_gin hno_postOld hbp_pres hbp_over n_t o_t d_t); iexact Ht
    · unfold BackTreeRun
      iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %hp, Ht⟩
      iexists n_t, o_t, preOf, restoreOf
      isplitr; · ipureintro; exact hp
      · iapply (ih hsame _hno_gin hno_postOld hbp_pres hbp_over n_t o_t true); iexact Ht
  | bypass fn sig _ =>
    cases done <;> exact .rfl

theorem BackTreeRun_extends (t : BackTree ctx GF) {m₁ m₂ : SlotValMap ctx}
    (hext : SlotMapExtends m₁ m₂)
    (hsame : ∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m₁ t need unemOut done ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m₂ t need unemOut done :=
  BackTreeRun_extends_except env ctx bridge L γt slotRes MSpecs t (over := [])
    hext.to_except
    (fun k hk => by cases hm : m₁ k with | none => rfl | some v => rw [hext k v hm] at hk; cases hk)
    hsame (fun _ _ hc => by cases hc)
    (fun _ _ hc => by cases hc) (fun _ _ _ _ => Or.inl fun hc => by cases hc)
    (fun _ _ _ _ hc => by cases hc) need unemOut done

theorem BackTreeRun_done_allFired_idem (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
      ⌜need.flatten = [] ∧ unemOut.flatten = [] ∧
        SlotMapAllFired m t.doneFiredKeys ∧ SlotMapOverwritten m t.postOldOutPairs ∧
        ∀ m_ext, SlotMapExtendsOn t.guardKeys m m_ext →
          (∀ b ∈ t.bypassReqs, BypassReady m_ext b) →
          PureRelayEq (t.fn m_ext) m_ext⌝ ∗ t.allPost := by
  induction t generalizing m need unemOut with
  | leaf u =>
    unfold BackTreeRun LeafFiredState
    simp only [BackTree.allPost]
    iintro ⟨%⟨hn, ho⟩, %⟨hall, hidem⟩, Hpost⟩
    isplitr
    · ipureintro; exact ⟨hn, ho, hall, (fun _ hp => by cases hp),
        fun m_ext hx _ => hidem m_ext (hx.allFired (fun _ hk => hk) hall)⟩
    · iexact Hpost
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, _⟩, H1, H2⟩
    have hd12 : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hd12 with ⟨rfl, rfl⟩
    icases (ih₁ m n₁ o₁) $$ H1 with ⟨%h1, Hp1⟩
    icases (ih₂ m n₂ o₂) $$ H2 with ⟨%h2, Hp2⟩
    isplitr
    · ipureintro
      refine ⟨by simp [BackKeyTree.flatten, h1.1, h2.1],
        by simp [BackKeyTree.flatten, h1.2.1, h2.2.1],
        (show SlotMapAllFired m (t₁.compose t₂).doneFiredKeys from
          SlotMapAllFired.append_iff.mpr ⟨h1.2.2.1, h2.2.2.1⟩),
        (show SlotMapOverwritten m (t₁.compose t₂).postOldOutPairs from
          fun p hp => (List.mem_append.mp hp).elim (h1.2.2.2.1 p) (h2.2.2.2.1 p)),
        fun m_ext hx hbp => ?_⟩
      have hx₁ : SlotMapExtendsOn t₁.guardKeys m m_ext := hx.mono fun _ => List.mem_append_left _
      have hx₂ : SlotMapExtendsOn t₂.guardKeys m m_ext := hx.mono fun _ => List.mem_append_right _
      have hbp1 := fun b hb => if hmem : b ∈ t₂.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₂.mono fun k hk => t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h2.2.2.1 k ((t₂.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h2.2.2.2.1 p ((t₂.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      have hbp2 := fun b hb => if hmem : b ∈ t₁.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₁.mono fun k hk => t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h1.2.2.1 k ((t₁.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h1.2.2.2.1 p ((t₁.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      show (do let m₁ ← t₁.fn m_ext; let m₂ ← t₂.fn m₁; t₁.fn m₂) = pure m_ext
      rw [h1.2.2.2.2 m_ext hx₁ hbp1, LawfulMonad.pure_bind,
          h2.2.2.2.2 m_ext hx₂ hbp2, LawfulMonad.pure_bind, h1.2.2.2.2 m_ext hx₁ hbp1]
    · iframe Hp1 Hp2
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, _⟩, H1, H2⟩
    have hd12 : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hd12 with ⟨rfl, rfl⟩
    icases (ih₁ m n₁ o₁) $$ H1 with ⟨%h1, Hp1⟩
    icases (ih₂ m n₂ o₂) $$ H2 with ⟨%h2, Hp2⟩
    isplitr
    · ipureintro
      refine ⟨by simp [BackKeyTree.flatten, h1.1, h2.1],
        by simp [BackKeyTree.flatten, h1.2.1, h2.2.1],
        (show SlotMapAllFired m (t₁.seq t₂).doneFiredKeys from
          SlotMapAllFired.append_iff.mpr ⟨h1.2.2.1, h2.2.2.1⟩),
        (show SlotMapOverwritten m (t₁.seq t₂).postOldOutPairs from
          fun p hp => (List.mem_append.mp hp).elim (h1.2.2.2.1 p) (h2.2.2.2.1 p)),
        fun m_ext hx hbp => ?_⟩
      have hx₁ : SlotMapExtendsOn t₁.guardKeys m m_ext := hx.mono fun _ => List.mem_append_left _
      have hx₂ : SlotMapExtendsOn t₂.guardKeys m m_ext := hx.mono fun _ => List.mem_append_right _
      have hbp1 := fun b hb => if hmem : b ∈ t₂.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₂.mono fun k hk => t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h2.2.2.1 k ((t₂.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h2.2.2.2.1 p ((t₂.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      have hbp2 := fun b hb => if hmem : b ∈ t₁.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₁.mono fun k hk => t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h1.2.2.1 k ((t₁.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h1.2.2.2.1 p ((t₁.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      show (do let m₁ ← t₁.fn m_ext; t₂.fn m₁) = pure m_ext
      rw [h1.2.2.2.2 m_ext hx₁ hbp1, LawfulMonad.pure_bind, h2.2.2.2.2 m_ext hx₂ hbp2]
    · iframe Hp1 Hp2
  | preWrap pre _ _ preFired _ t ih =>
    unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n_t, %o_t, %⟨hn, _, _, ho, hall_pre, hidem_pre⟩, Ht⟩
    icases (ih m n_t o_t) $$ Ht with ⟨%⟨_, _, hall_t, hov_t, hidem_t⟩, Hpost⟩
    isplitr
    · ipureintro
      refine ⟨hn, ho, SlotMapAllFired.append_iff.mpr ⟨hall_pre, hall_t⟩, hov_t, fun m_ext hx hbp => ?_⟩
      have hx_pre : SlotMapAllFired m_ext preFired :=
        hx.allFired (fun k hk => List.mem_append_left _ (List.mem_append_left _ hk)) hall_pre
      have hx_t : SlotMapExtendsOn t.guardKeys m m_ext :=
        hx.mono fun k hk => List.mem_append_left _ (List.mem_append_right _ hk)
      show (do let m₁ ← pre m_ext; t.fn m₁) = pure m_ext
      rw [hidem_pre m_ext hx_pre, LawfulMonad.pure_bind, hidem_t m_ext hx_t hbp]
    · iexact Hpost
  | postWrap t post postOldOut postNewOut postOverwrite _ ih =>
    unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n_t, %o_t, %⟨hn, _, ho, hidem_post⟩, Ht⟩
    icases (ih m n_t o_t) $$ Ht with ⟨%⟨_, _, hall_t, hov_t, hidem_t⟩, Hpost⟩
    have hdone_wrap : SlotMapAllFired m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
        SlotMapOverwritten m (if postOverwrite.isEmpty then [] else postOldOut) := by
      rcases hidem_post with ⟨hemp, hfired, _⟩ | ⟨hne, _, hov, _⟩
      · exact ⟨by simpa [hemp] using hfired, fun _ hp => by simp [hemp] at hp⟩
      · have hnef : postOverwrite.isEmpty = false := by
          cases postOverwrite with | nil => exact absurd rfl hne | cons _ _ => rfl
        exact ⟨fun _ hk => by simp [hnef] at hk, fun p hp => by simp [hnef] at hp; exact hov p hp⟩
    isplitr
    · ipureintro
      refine ⟨hn, ho, SlotMapAllFired.append_iff.mpr ⟨hall_t, hdone_wrap.1⟩,
        (fun p hp => (List.mem_append.mp hp).elim (hov_t p) (hdone_wrap.2 p)),
        fun m_ext hx hbp => ?_⟩
      have hx_t : SlotMapExtendsOn t.guardKeys m m_ext :=
        hx.mono fun k hk => List.mem_append_left _ (List.mem_append_left _ hk)
      have hx_p : SlotMapExtendsOn
          (postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []))
          m m_ext := hx.mono fun k hk => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_right _ h1)
        · exact List.mem_append_right _ h2
      show (do let m₁ ← t.fn m_ext; post m₁) = pure m_ext
      rw [hidem_t m_ext hx_t hbp, LawfulMonad.pure_bind, hidem_post.idem_of_extendsOn hx_p]
    · iexact Hpost
  | scopedPreWrap wrapFn coercions t ih =>
    unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, _, ho, hc_ni, hbp_g, hwrap, hpre_out, hpre_none, hres⟩, Ht⟩
    icases (ih m n_t o_t) $$ Ht with ⟨%⟨_, _, hall_t, hov_t, hidem_t⟩, Hpost⟩
    isplitr
    · ipureintro
      refine ⟨hn, ho, hall_t, hov_t, fun m_ext hx hbp => ?_⟩
      have hx_pre : SlotMapExtendsOn t.guardKeys m (preOf m_ext) := fun k hk v hm => by
        have hnot : k ∉ coercions.map Prod.fst := fun hmem => by
          rw [List.mem_map] at hmem; rcases hmem with ⟨c, hc, rfl⟩
          exact hc_ni c hc (List.mem_append_right _ hk)
        rw [hpre_out m_ext k hnot]
        exact hx k hk v hm
      have hbp_pre : ∀ b ∈ t.bypassReqs, BypassReady (preOf m_ext) b := fun b hb =>
        (BypassReady.congr_of_done_and_none
          (fun k hk => hpre_out m_ext k (hbp_g b hb k hk))
          (fun p _ => by
            by_cases hp : p.1 ∈ coercions.map Prod.fst
            · rw [List.mem_map] at hp; rcases hp with ⟨c, hc, hce⟩
              rw [← hce]; exact hpre_none m_ext c hc
            · simp [hpre_out m_ext p.1 hp])).mpr (hbp b hb)
      have hid := hidem_t (preOf m_ext) hx_pre hbp_pre
      have hres_eq := hres m_ext (preOf m_ext) (SlotMapExtends.refl _) (fun _ _ => rfl)
      have hfull : restoreOf m_ext (preOf m_ext) = m_ext := funext fun k => by
        by_cases hk : k ∈ coercions.map Prod.fst
        · rw [List.mem_map] at hk; rcases hk with ⟨c, hc, rfl⟩; exact hres_eq.2 c hc
        · rw [hres_eq.1 k hk, hpre_out m_ext k hk]
      show PureRelayEq (wrapFn m_ext) m_ext
      rw [hwrap m_ext, hid, LawfulMonad.pure_bind, hfull]
      rfl
    · iexact Hpost
  | bypass fn sig _ =>
    unfold BackTreeRun
    simp only [BackTree.allPost, BackTree.doneFiredKeys, BackTree.postOldOutPairs]
    iintro %⟨hn, ho, hidle, hdone⟩
    isplitr
    · ipureintro
      refine ⟨by rw [hn]; rfl, by rw [ho]; rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        fun m_ext _ hbp => ?_⟩
      rcases hbp sig (.head _) with hd | hi
      · exact hdone m_ext hd
      · exact hidle m_ext hi
    · itrivial

theorem count_filter_eq {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) (q : α), (l.filter p).count q = if p q then l.count q else 0
  | [], _ => by simp
  | a :: t, q => by
    simp only [List.filter_cons]
    have ih := count_filter_eq p t q
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.count_cons]
      by_cases haq : a = q
      · subst haq; simp [hpa, ih]
      · simp [beq_false_of_ne haq, ih]
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.count_cons]
      by_cases haq : a = q
      · subst haq; simp [hpa, ih]
      · simp [beq_false_of_ne haq, ih]

theorem nodup_count_le_one {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (q : α) :
    l.count q ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.count_cons]
    by_cases hqa : a = q
    · subst hqa
      have hc : t.count a = 0 := List.count_eq_zero.mpr hnd.1
      simp [hc]
    · have hne : (a == q) = false := beq_false_of_ne hqa
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hnd.2

theorem splitDisjSub (a b w : List (BackSlotKey × SymTy))
    (hle : ∀ q, w.count q ≤ a.count q + b.count q)
    (h1 : ∀ q, a.count q + b.count q ≤ 1) :
    let w₁ := w.filter (a.contains ·)
    let w₂ := w.filter (!a.contains ·)
    (∀ q, w.count q = w₁.count q + w₂.count q) ∧
    (∀ q, w₁.count q ≤ a.count q) ∧
    (∀ q, w₂.count q ≤ b.count q) ∧
    (∀ p ∈ w₁, p ∈ w) ∧ (∀ p ∈ w₂, p ∈ w) := by
  intro w₁ w₂
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_,
    fun p hp => (List.mem_filter.mp hp).1, fun p hp => (List.mem_filter.mp hp).1⟩
  · simp only [w₁, w₂, count_filter_eq]
    cases (a.contains q) <;> simp
  · simp only [w₁, count_filter_eq]
    have hq := hle q; have h1q := h1 q
    by_cases ha : a.contains q = true
    · have hap : q ∈ a := List.contains_iff_mem.mp ha
      have hpos : 0 < a.count q := List.count_pos_iff.mpr hap
      simp only [ha, ↓reduceIte]; omega
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [w₂, count_filter_eq]
    have hq := hle q; have h1q := h1 q
    by_cases ha : a.contains q = true
    · have hap : q ∈ a := List.contains_iff_mem.mp ha
      have hpos : 0 < a.count q := List.count_pos_iff.mpr hap
      have hb : b.count q = 0 := by omega
      simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb]; omega
    · simp only [ha, Bool.not_false, ↓reduceIte]
      have ha0 : a.count q = 0 := List.count_eq_zero.mpr (fun hm => ha (List.contains_iff_mem.mpr hm))
      omega

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut.mono_remSelf {t : BackTree ctx GF}
    {r r' : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (h1 : ∀ q, r.count q ≤ 1) (hle : ∀ q, r'.count q ≤ r.count q)
    (h : BackTreeUnblockedOut t r nt ot blocked readyOut) :
    BackTreeUnblockedOut t r' nt ot blocked readyOut := by
  induction h generalizing r' with
  | nil => exact .nil
  | empty_blocked => exact .empty_blocked
  | mono_ready hs _ ih => exact .mono_ready hs (ih h1 hle)
  | append _ _ ih1 ih2 => exact .append (ih1 h1 hle) (ih2 h1 hle)
  | leaf hd => exact .leaf hd
  | preWrapFalse hd _ ih => exact .preWrapFalse hd (ih h1 hle)
  | preWrapTrue _ ih => exact .preWrapTrue (ih h1 hle)
  | postWrapFalse hd hs _ ih => exact .postWrapFalse hd hs (ih h1 hle)
  | postWrapFalse_conv hs _ ih => exact .postWrapFalse_conv hs (ih h1 hle)
  | postWrapTrue _ ih => exact .postWrapTrue (ih h1 hle)
  | scopedPreWrap _ ih => exact .scopedPreWrap (ih h1 hle)
  | @compose_left _ _ _ s₁ e₁ s₂ e₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1 hs2 hni2 hni1 ho12 _ ih =>
    have h_se : ∀ q, (s₁ ++ e₁).count q + (s₂ ++ e₂).count q ≤ 1 := fun q => by
      have := h1 q; have := hrem q; simp only [List.count_append]; omega
    have hsp := splitDisjSub (s₁ ++ e₁) (s₂ ++ e₂) r'
      (fun q => by have := hle q; have := hrem q; simp only [List.count_append] at *; omega) h_se
    let c₁' := r'.filter ((s₁ ++ e₁).contains ·)
    let c₂' := r'.filter (!(s₁ ++ e₁).contains ·)
    have hc1_1 : ∀ q, s₁.count q + e₁.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by have := hc1_1 q; omega
    have hsp1 := splitDisjSub s₁ e₁ c₁'
      (fun q => by have := hsp.2.1 q; simp only [List.count_append] at *; omega) hc1_1
    let s₁' := c₁'.filter (s₁.contains ·)
    let e₁' := c₁'.filter (!s₁.contains ·)
    have hc2_1 : ∀ q, s₂.count q + e₂.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hsp2 := splitDisjSub s₂ e₂ c₂'
      (fun q => by have := hsp.2.2.1 q; simp only [List.count_append] at *; omega) hc2_1
    let s₂' := c₂'.filter (s₂.contains ·)
    let e₂' := c₂'.filter (!s₂.contains ·)
    have hme1 : ∀ p ∈ e₁', p ∈ e₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.2.1 p))
    have hms1 : ∀ p ∈ s₁', p ∈ s₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.1 p))
    have hms2 : ∀ p ∈ s₂', p ∈ s₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.1 p))
    have hme2 : ∀ p ∈ e₂', p ∈ e₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.2.1 p))
    refine .compose_left (s₁ := s₁') (edge₁ := e₁') (s₂ := s₂') (edge₂ := e₂')
      (fun q => by have := hsp.1 q; have := hsp1.1 q; have := hsp2.1 q
                   dsimp only [c₁', c₂', s₁', e₁', s₂', e₂'] at *; omega)
      (fun q => by have := hsp2.2.2.1 q; have := hsp1.2.1 q; have := hs1 q
                   dsimp only [e₂', s₁'] at *; omega)
      (fun q => by have := hsp1.2.2.1 q; have := hsp2.2.1 q; have := hs2 q
                   dsimp only [e₁', s₂'] at *; omega)
      (fun p hp => by rcases List.mem_append.mp hp with h | h
                      · exact hni2 p (List.mem_append_left _ (hms1 p h))
                      · exact hni2 p (List.mem_append_right _ (hme1 p h)))
      (fun p hp => by rcases List.mem_append.mp hp with h | h
                      · exact hni1 p (List.mem_append_left _ (hms2 p h))
                      · exact hni1 p (List.mem_append_right _ (hme2 p h)))
      ho12 ((ih hs1_1 hsp1.2.1).mono_blocked fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (hme1 p h)
        · exact List.mem_append_right _ h)
  | @compose_right _ _ _ s₁ e₁ s₂ e₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 =>
    have h_se : ∀ q, (s₁ ++ e₁).count q + (s₂ ++ e₂).count q ≤ 1 := fun q => by
      have := h1 q; have := hrem q; simp only [List.count_append]; omega
    have hsp := splitDisjSub (s₁ ++ e₁) (s₂ ++ e₂) r'
      (fun q => by have := hle q; have := hrem q; simp only [List.count_append] at *; omega) h_se
    let c₁' := r'.filter ((s₁ ++ e₁).contains ·)
    let c₂' := r'.filter (!(s₁ ++ e₁).contains ·)
    have hc1_1 : ∀ q, s₁.count q + e₁.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by have := hc1_1 q; omega
    have hsp1 := splitDisjSub s₁ e₁ c₁'
      (fun q => by have := hsp.2.1 q; simp only [List.count_append] at *; omega) hc1_1
    let s₁' := c₁'.filter (s₁.contains ·)
    let e₁' := c₁'.filter (!s₁.contains ·)
    have hc2_1 : ∀ q, s₂.count q + e₂.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs2_1 : ∀ q, s₂.count q ≤ 1 := fun q => by have := hc2_1 q; omega
    have hsp2 := splitDisjSub s₂ e₂ c₂'
      (fun q => by have := hsp.2.2.1 q; simp only [List.count_append] at *; omega) hc2_1
    let s₂' := c₂'.filter (s₂.contains ·)
    let e₂' := c₂'.filter (!s₂.contains ·)
    have hme1 : ∀ p ∈ e₁', p ∈ e₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.2.1 p))
    have hms1 : ∀ p ∈ s₁', p ∈ s₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.1 p))
    have hms2 : ∀ p ∈ s₂', p ∈ s₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.1 p))
    have hme2 : ∀ p ∈ e₂', p ∈ e₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.2.1 p))
    refine .compose_right (s₁ := s₁') (edge₁ := e₁') (s₂ := s₂') (edge₂ := e₂')
      (fun q => by have := hsp.1 q; have := hsp1.1 q; have := hsp2.1 q
                   dsimp only [c₁', c₂', s₁', e₁', s₂', e₂'] at *; omega)
      (fun q => by have := hsp2.2.2.1 q; have := hsp1.2.1 q; have := hs1 q
                   dsimp only [e₂', s₁'] at *; omega)
      (fun q => by have := hsp1.2.2.1 q; have := hsp2.2.1 q; have := hs2 q
                   dsimp only [e₁', s₂'] at *; omega)
      (fun p hp => by rcases List.mem_append.mp hp with h | h
                      · exact hni2 p (List.mem_append_left _ (hms1 p h))
                      · exact hni2 p (List.mem_append_right _ (hme1 p h)))
      (fun p hp => by rcases List.mem_append.mp hp with h | h
                      · exact hni1 p (List.mem_append_left _ (hms2 p h))
                      · exact hni1 p (List.mem_append_right _ (hme2 p h)))
      ho12
      (((ih1 hs1_1 hsp1.2.1).mono_ready hme2).mono_blocked fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (hme1 p h)
        · exact List.mem_append_right _ h)
      (ih2 hs2_1 hsp2.2.1)
  | @seq_left _ _ _ s₁ e₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1 hs2 hni2 hni1 ho12 _ ih =>
    have h_se : ∀ q, s₁.count q + (e₂ ++ s₂).count q ≤ 1 := fun q => by
      have := h1 q; have := hrem q; simp only [List.count_append]; omega
    have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by have := h_se q; omega
    have hsp1 := splitDisjSub s₁ (e₂ ++ s₂) r'
      (fun q => by have := hle q; have := hrem q; simp only [List.count_append] at *; omega) h_se
    let s₁' := r'.filter (s₁.contains ·)
    let rest := r'.filter (!s₁.contains ·)
    have he2s2_1 : ∀ q, e₂.count q + s₂.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hsp2 := splitDisjSub e₂ s₂ rest
      (fun q => by have := hsp1.2.2.1 q; simp only [List.count_append] at *; omega) he2s2_1
    let e₂' := rest.filter (e₂.contains ·)
    let s₂' := rest.filter (!e₂.contains ·)
    refine .seq_left (s₁ := s₁') (edge₂ := e₂') (s₂ := s₂')
      (fun q => by have := hsp1.1 q; have := hsp2.1 q; dsimp only [s₁', rest, e₂', s₂'] at *; omega)
      (fun q => by have := hsp2.2.1 q; have := hsp1.2.1 q; have := hs1 q; dsimp only [e₂', s₁'] at *; omega)
      (fun q => Nat.le_trans (hsp2.2.2.1 q) (hs2 q))
      (fun p hp => hni2 p (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.1 p))))
      (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact hni1 p (List.mem_append_left _ (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (hsp2.2.2.1 p))))
        · exact hni1 p (List.mem_append_right _ (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (hsp2.2.1 p)))))
      ho12 (ih hs1_1 hsp1.2.1)
  | @seq_right _ _ _ s₁ e₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 =>
    have h_se : ∀ q, s₁.count q + (e₂ ++ s₂).count q ≤ 1 := fun q => by
      have := h1 q; have := hrem q; simp only [List.count_append]; omega
    have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by have := h_se q; omega
    have hsp1 := splitDisjSub s₁ (e₂ ++ s₂) r'
      (fun q => by have := hle q; have := hrem q; simp only [List.count_append] at *; omega) h_se
    let s₁' := r'.filter (s₁.contains ·)
    let rest := r'.filter (!s₁.contains ·)
    have he2s2_1 : ∀ q, e₂.count q + s₂.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs2_1 : ∀ q, s₂.count q ≤ 1 := fun q => by have := he2s2_1 q; omega
    have hsp2 := splitDisjSub e₂ s₂ rest
      (fun q => by have := hsp1.2.2.1 q; simp only [List.count_append] at *; omega) he2s2_1
    let e₂' := rest.filter (e₂.contains ·)
    let s₂' := rest.filter (!e₂.contains ·)
    have hme2 : ∀ p ∈ e₂', p ∈ e₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.1 p))
    refine .seq_right (s₁ := s₁') (edge₂ := e₂') (s₂ := s₂')
      (fun q => by have := hsp1.1 q; have := hsp2.1 q; dsimp only [s₁', rest, e₂', s₂'] at *; omega)
      (fun q => by have := hsp2.2.1 q; have := hsp1.2.1 q; have := hs1 q; dsimp only [e₂', s₁'] at *; omega)
      (fun q => Nat.le_trans (hsp2.2.2.1 q) (hs2 q))
      (fun p hp => hni2 p (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.1 p))))
      (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact hni1 p (List.mem_append_left _ (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (hsp2.2.2.1 p))))
        · exact hni1 p (List.mem_append_right _ (hme2 p h)))
      ho12 ((ih1 hs1_1 hsp1.2.1).mono_ready hme2) (ih2 hs2_1 hsp2.2.2.1)

omit [LLBCBaseGS GF] in
theorem BackTreePlan_mono {t : BackTree ctx GF}
    {rem rem' : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    (hp : BackTreePlan t rem nt ot) (h1 : ∀ q, rem.count q ≤ 1)
    (hle : ∀ q, rem'.count q ≤ rem.count q) :
    BackTreePlan t rem' nt ot := by
  induction hp generalizing rem' with
  | leaf u nt ot =>
    have hnil : rem' = [] := by
      cases rem' with | nil => rfl | cons p _ => have := hle p; simp at this
    subst hnil; exact .leaf u nt ot
  | bypass fn sig ik nt ot =>
    have hnil : rem' = [] := by
      cases rem' with | nil => rfl | cons p _ => have := hle p; simp at this
    subst hnil; exact .bypass fn sig ik nt ot
  | preWrapFalse pre pNew pOld pFired pInt _ hno hnn hle_cnt heq_cnt ih =>
    refine .preWrapFalse pre pNew pOld pFired pInt (ih h1 hle)
      (fun p hp hm => hno p hp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle p))))
      (fun p hp hm => hnn p hp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle p))))
      hle_cnt heq_cnt
  | preWrapTrue pre pNew pOld pFired pInt _ ih =>
    exact .preWrapTrue pre pNew pOld pFired pInt (ih h1 hle)
  | postWrapFalse post pOld pNew pOver pInt _ hno hle_cnt heq_cnt ih =>
    refine .postWrapFalse post pOld pNew pOver pInt (ih h1 hle)
      (fun p hp hm => hno p hp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle p))))
      hle_cnt heq_cnt
  | postWrapTrue post pOld pNew pOver pInt _ ih =>
    exact .postWrapTrue post pOld pNew pOver pInt (ih h1 hle)
  | scopedPreWrap wrapFn coercions cs_rem _ hc hcnt ih =>
    refine .scopedPreWrap wrapFn coercions cs_rem (ih h1 hle)
      (fun c hcm => ⟨(hc c hcm).1,
        (fun hm => (hc c hcm).2.1 (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle _)))),
        (fun hm => (hc c hcm).2.2 (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle _))))⟩)
      hcnt
  | @compose_rlr _ _ _ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu ih1 ih2 =>
    have h_se : ∀ q, (s₁ ++ edge₁).count q + (s₂ ++ edge₂).count q ≤ 1 := fun q => by
      have := h1 q; have := hrem q; simp only [List.count_append]; omega
    have hsp := splitDisjSub (s₁ ++ edge₁) (s₂ ++ edge₂) rem'
      (fun q => by have := hle q; have := hrem q; simp only [List.count_append] at *; omega) h_se
    let c₁' := rem'.filter ((s₁ ++ edge₁).contains ·)
    let c₂' := rem'.filter (!(s₁ ++ edge₁).contains ·)
    have hc1_1 : ∀ q, s₁.count q + edge₁.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by have := hc1_1 q; omega
    have hsp1 := splitDisjSub s₁ edge₁ c₁'
      (fun q => by have := hsp.2.1 q; simp only [List.count_append] at *; omega) hc1_1
    let s₁' := c₁'.filter (s₁.contains ·)
    let edge₁' := c₁'.filter (!s₁.contains ·)
    have hc2_1 : ∀ q, s₂.count q + edge₂.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs2_1 : ∀ q, s₂.count q ≤ 1 := fun q => by have := hc2_1 q; omega
    have hsp2 := splitDisjSub s₂ edge₂ c₂'
      (fun q => by have := hsp.2.2.1 q; simp only [List.count_append] at *; omega) hc2_1
    let s₂' := c₂'.filter (s₂.contains ·)
    let edge₂' := c₂'.filter (!s₂.contains ·)
    have hms1' : ∀ p ∈ s₁', p ∈ s₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.1 p))
    have hmed1' : ∀ p ∈ edge₁', p ∈ edge₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.2.1 p))
    have hms2' : ∀ p ∈ s₂', p ∈ s₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.1 p))
    have hmed2' : ∀ p ∈ edge₂', p ∈ edge₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.2.1 p))
    refine .compose_rlr (edge₁ := edge₁') (edge₂ := edge₂') (nt₁ := nt₁) (nt₂ := nt₂)
      (ot₁ := ot₁) (ot₂ := ot₂) (ih1 hs1_1 hsp1.2.1) (ih2 hs2_1 hsp2.2.1)
      (fun q => by have := hsp.1 q; have := hsp1.1 q; have := hsp2.1 q
                   dsimp only [c₁', c₂', s₁', edge₁', s₂', edge₂'] at *; omega)
      (fun q => by have := hsp2.2.2.1 q; have := hsp1.2.1 q; have := hs1 q
                   dsimp only [edge₂', s₁'] at *; omega)
      (fun q => by have := hsp1.2.2.1 q; have := hsp2.2.1 q; have := hs2 q
                   dsimp only [edge₁', s₂'] at *; omega)
      (fun q => by have := hsp1.2.1 q; have := hsp1.2.2.1 q; have := hn1 q
                   dsimp only [s₁', edge₁'] at *; omega)
      (fun q => by have := hsp2.2.1 q; have := hsp2.2.2.1 q; have := hn2 q
                   dsimp only [s₂', edge₂'] at *; omega)
      (fun p hp => by rcases List.mem_append.mp hp with hp1 | hp2
                      · exact hni2 p (List.mem_append_left _ (hms1' p hp1))
                      · exact hni2 p (List.mem_append_right _ (hmed1' p hp2)))
      (fun p hp => by rcases List.mem_append.mp hp with hp1 | hp2
                      · exact hni1 p (List.mem_append_left _ (hms2' p hp1))
                      · exact hni1 p (List.mem_append_right _ (hmed2' p hp2)))
      ho12 (((BackTreeUnblockedOut.mono_remSelf (ctx := ctx) hs1_1 hsp1.2.1 hu).mono_blocked hmed1').mono_ready hmed2')
  | @seq _ _ _ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 ih1 ih2 =>
    have h_se : ∀ q, s₁.count q + (edge₂ ++ s₂).count q ≤ 1 := fun q => by
      have := h1 q; have := hrem q; simp only [List.count_append]; omega
    have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by have := h_se q; omega
    have hsp1 := splitDisjSub s₁ (edge₂ ++ s₂) rem'
      (fun q => by have := hle q; have := hrem q; simp only [List.count_append] at *; omega) h_se
    let s₁' := rem'.filter (s₁.contains ·)
    let rest := rem'.filter (!s₁.contains ·)
    have hes2_1 : ∀ q, edge₂.count q + s₂.count q ≤ 1 := fun q => by
      have := h_se q; simp only [List.count_append] at this; omega
    have hs2_1 : ∀ q, s₂.count q ≤ 1 := fun q => by have := hes2_1 q; omega
    have hsp2 := splitDisjSub edge₂ s₂ rest
      (fun q => by have := hsp1.2.2.1 q; simp only [List.count_append] at *; omega) hes2_1
    let edge₂' := rest.filter (edge₂.contains ·)
    let s₂' := rest.filter (!edge₂.contains ·)
    have hms1' : ∀ p ∈ s₁', p ∈ s₁ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp1.2.1 p))
    have hmed' : ∀ p ∈ edge₂', p ∈ edge₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.1 p))
    have hms2' : ∀ p ∈ s₂', p ∈ s₂ := fun p hp =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hsp2.2.2.1 p))
    refine .seq (edge₂ := edge₂') (nt₁ := nt₁) (nt₂ := nt₂) (ot₁ := ot₁) (ot₂ := ot₂)
      (ih1 hs1_1 hsp1.2.1) (ih2 hs2_1 hsp2.2.2.1)
      (fun q => by have := hsp1.1 q; have := hsp2.1 q; dsimp only [s₁', rest, edge₂', s₂'] at *; omega)
      (fun q => by have := hsp2.2.1 q; have := hsp1.2.1 q; have := hs1 q; dsimp only [edge₂', s₁'] at *; omega)
      (fun q => Nat.le_trans (hsp2.2.2.1 q) (hs2 q))
      (fun q => Nat.le_trans (hsp1.2.1 q) (hn1 q))
      (fun q => by have := hsp2.2.1 q; have := hsp2.2.2.1 q; have := hn2 q; dsimp only [edge₂', s₂'] at *; omega)
      (fun p hp => hni2 p (hms1' p hp))
      (fun p hp => by rcases List.mem_append.mp hp with hp2 | hped
                      · exact hni1 p (List.mem_append_left _ (hms2' p hp2))
                      · exact hni1 p (List.mem_append_right _ (hmed' p hped)))
      ho12

theorem removeSlotKey?_mem_of_not_mem {p r : BackSlotKey × SymTy} :
    ∀ {xs mid : List (BackSlotKey × SymTy)},
      removeSlotKey? r xs = some mid → p ∈ xs → p ≠ r → p ∈ mid
  | [], _, h, _, _ => by simp [removeSlotKey?] at h
  | z :: zs, mid, h, hp, hne => by
    simp only [removeSlotKey?] at h
    split at h
    · rename_i heq; cases h; simp only [beq_iff_eq] at heq; subst heq
      rcases List.mem_cons.mp hp with rfl | hzs
      · exact absurd rfl hne
      · exact hzs
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      rcases List.mem_cons.mp hp with rfl | hzs
      · exact .head _
      · exact .tail _ (removeSlotKey?_mem_of_not_mem htl hzs hne)

theorem removeSlotKeys?_mem_of_not_mem {p : BackSlotKey × SymTy} :
    ∀ (rem need ext : List (BackSlotKey × SymTy)),
      removeSlotKeys? rem need = some ext → p ∈ need → p ∉ rem → p ∈ ext
  | [], need, ext, h, hp, _ => by simp at h; subst h; exact hp
  | r :: rs, need, ext, h, hp, hnot => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, hm1, hm2⟩
    have hne : p ≠ r := fun hc => hnot (hc ▸ .head _)
    exact removeSlotKeys?_mem_of_not_mem rs mid ext hm2
      (removeSlotKey?_mem_of_not_mem hm1 hp hne) (fun hm => hnot (.tail _ hm))

theorem LeafReadySpec_unfold (u : BackLeaf ctx GF) :
    LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
      iprop(⌜(∀ m, SlotMapDisjoint m u.firedSet → ¬ SlotMapHasKeys m u.inKeys → PureRelayEq (u.fn m) m) ∧
        (∀ m, SlotMapAllFired m u.firedSet → PureRelayEq (u.fn m) m)⌝ ∗
      (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF)
         (F : List BackSlotKey) (Ψ_leaf : SlotValMap ctx → IProp GF),
        ⌜SlotMapDisjoint m_in u.firedSet ∧ SlotMapDisjoint m_in F ∧
          (∀ k ∈ F, k ∉ u.writtenKeys) ∧ SlotMapHasKeys m_in u.inKeys⌝ -∗
        u.held -∗
        NaPool γt (↑unsyncN) -∗
        WireSlotBag env ctx bridge L γt slotRes u.inKeys m_in -∗
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (u.fn m_in) Ψ_leaf -∗
        |={⊤}=> ∃ m_out : SlotValMap ctx,
          ⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out u.firedSet ∧
            SlotMapDisjoint m_out F⌝ ∗
          NaPool γt (↑unsyncN) ∗
          u.post ∗
          WireSlotBag env ctx bridge L γt slotRes u.outKeys m_out ∗
          Ψ_leaf m_out)) := by
  unfold LeafReadySpec; exact .rfl

theorem BackTreeRun_leaf_false (m : SlotValMap ctx) (u : BackLeaf ctx GF)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.leaf u) need unemOut false ⊢@{IProp GF}
      iprop(⌜need = .leaf u.inKeys ∧ unemOut = .leaf u.outKeys ∧ SlotMapDisjoint m u.firedSet⌝ ∗
        u.held ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u) := by
  unfold BackTreeRun; exact .rfl

theorem BackTreeRun_compose (m : SlotValMap ctx) (t₁ t₂ : BackTree ctx GF)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.compose t₁ t₂) need unemOut done ⊢@{IProp GF}
      iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree) (d₁ d₂ : Bool),
        ⌜need = .compose n₁ n₂ ∧ unemOut = .compose o₁ o₂ ∧ done = (d₁ && d₂) ∧
          (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
          (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys)⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₁ n₁ o₁ d₁ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₂ n₂ o₂ d₂) := by
  conv => lhs; unfold BackTreeRun

theorem BackTreeRun_seq (m : SlotValMap ctx) (t₁ t₂ : BackTree ctx GF)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.seq t₁ t₂) need unemOut done ⊢@{IProp GF}
      iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree) (d₁ d₂ : Bool),
        ⌜need = .seq n₁ n₂ ∧ unemOut = .seq o₁ o₂ ∧ done = (d₁ && d₂) ∧
          (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
          (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
          (∀ p ∈ n₁.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1) ∧
          (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst)⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₁ n₁ o₁ d₁ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₂ n₂ o₂ d₂) := by
  conv => lhs; unfold BackTreeRun

theorem BackTreeRun_preWrap_false (m : SlotValMap ctx)
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy))
    (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
        (.preWrap pre preNewIn preOldIn preFired preInternal t) need unemOut false ⊢@{IProp GF}
      iprop(∃ (preConv : Bool) (n_ext n_t o_t : BackKeyTree) (d_t : Bool),
        ⌜need = .preWrap preConv n_ext n_t ∧ unemOut = .preWrap false o_t o_t ∧
          (∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
          (preNewIn ≠ [] → preOldIn ≠ []) ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
          (preOldIn.map Prod.fst).Nodup ∧
          (∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys) ∧
          (∀ p ∈ preOldIn, ∀ q ∈ t.allOutKeys, p.1 ≠ q.1) ∧
          (∀ p ∈ preOldIn, p.1 ∉ t.writtenKeys) ∧
          (∀ p ∈ preNewIn, p.1 ∉ t.writtenKeys) ∧
          (∀ k ∈ preFired, k ∉ t.writtenKeys) ∧
          (preConv = false →
            SlotMapDisjoint m preFired ∧
            (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
            (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
            (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
            (∀ b ∈ t.bypassReqs, b.DoneAt m ∨
              ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
          (preConv = true →
            n_t = n_ext ∧ SlotMapAllFired m preFired ∧
            (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
            (∀ b ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses,
              BypassReady m b)) ∧
          (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
          (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
            (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
            SlotMapHasKeys m₀ preNewIn →
            ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
              SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
              (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
              (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))⌝ ∗
        (if preConv then iprop(emp) else
          □ iprop(∀ (m₀ m' : SlotValMap ctx),
            ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
              SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
            WireSlotBag env ctx bridge L γt slotRes preOldIn m')) ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t) := by
  conv => lhs; unfold BackTreeRun

theorem BackTreeRun_preWrap_false_mpr (m : SlotValMap ctx)
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy))
    (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    iprop(∃ (preConv : Bool) (n_ext n_t o_t : BackKeyTree) (d_t : Bool),
      ⌜need = .preWrap preConv n_ext n_t ∧ unemOut = .preWrap false o_t o_t ∧
        (∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
        (preNewIn ≠ [] → preOldIn ≠ []) ∧
        (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
        (preOldIn.map Prod.fst).Nodup ∧
        (∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys) ∧
        (∀ p ∈ preOldIn, ∀ q ∈ t.allOutKeys, p.1 ≠ q.1) ∧
        (∀ p ∈ preOldIn, p.1 ∉ t.writtenKeys) ∧
        (∀ p ∈ preNewIn, p.1 ∉ t.writtenKeys) ∧
        (∀ k ∈ preFired, k ∉ t.writtenKeys) ∧
        (preConv = false →
          SlotMapDisjoint m preFired ∧
          (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
          (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
          (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
          (∀ b ∈ t.bypassReqs, b.DoneAt m ∨
            ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
        (preConv = true →
          n_t = n_ext ∧ SlotMapAllFired m preFired ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
          (∀ b ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses,
            BypassReady m b)) ∧
        (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
        (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
          (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
          SlotMapHasKeys m₀ preNewIn →
          ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
            SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
            (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
            (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))⌝ ∗
      (if preConv then iprop(emp) else
        □ iprop(∀ (m₀ m' : SlotValMap ctx),
          ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
            SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
          WireSlotBag env ctx bridge L γt slotRes preOldIn m')) ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.preWrap pre preNewIn preOldIn preFired preInternal t) need unemOut false := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_preWrap_true_mpr (m : SlotValMap ctx)
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy))
    (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    iprop(∃ n_t o_t : BackKeyTree,
      ⌜need.flatten = [] ∧ (∀ n_e n_i, need ≠ .preWrap false n_e n_i) ∧
        (∀ n_e n_i, need = .preWrap true n_e n_i → n_i = n_t) ∧
        unemOut.flatten = [] ∧ SlotMapAllFired m preFired ∧
        ∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t true) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.preWrap pre preNewIn preOldIn preFired preInternal t) need unemOut true := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_postWrap_false (m : SlotValMap ctx)
    (t : BackTree ctx GF)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy))
    (postOverwrite postInternal : List BackSlotKey)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
        (.postWrap t post postOldOut postNewOut postOverwrite postInternal) need unemOut false ⊢@{IProp GF}
      iprop(∃ (postConv : Bool) (n_t o_ext o_t : BackKeyTree) (d_t : Bool),
        ⌜need = .postWrap false n_t n_t ∧ unemOut = .postWrap postConv o_ext o_t ∧
          postOldOut.length ≤ 1 ∧
          (postNewOut ≠ [] → postOldOut ≠ []) ∧
          (postOldOut.map Prod.fst).Nodup ∧
          (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
          (∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys) ∧
          (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
          (∀ p ∈ postNewOut, p.1 ∉ t.internalKeys ∧ (p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst) ∧
            (postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys)) ∧
          (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
          (∀ p ∈ postOldOut, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
          (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t.allOutKeys.count p ≤ 1) ∧
          (∀ q, postOldOut.count q ≤ t.allOutKeys.count q) ∧
          (∀ q ∈ postNewOut, t.allOutKeys.count q ≤ postOldOut.count q) ∧
          (∀ p ∈ t.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
            ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
          (postConv = false →
            SlotMapDisjoint m (postOldOut.map Prod.fst) ∧
            SlotMapDisjoint m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
            (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
            (∀ q, o_t.flatten.count q ≤ t.allOutKeys.count q) ∧
            (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
            (∀ b ∈ t.bypassReqs, b.DoneAt m ∨
              ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
          (postConv = true →
            o_ext = o_t ∧ (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q) ∧
            PostDoneIdem m post postOldOut postNewOut postOverwrite) ∧
          (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
          (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
          (∀ m₁ F, SlotMapDisjoint m₁ F →
            SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
            (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
            SlotMapHasKeys m₁ postOldOut →
            ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
              SlotMapDisjoint m₂ F ∧
              (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
              PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
              (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
                ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))⌝ ∗
        (if postConv then iprop(emp) else
          □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
            ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
              SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
              SlotMapHasKeys m₁ postOldOut⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
            WireSlotBag env ctx bridge L γt slotRes postNewOut m₂)) ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t) := by
  conv => lhs; unfold BackTreeRun

theorem BackTreeRun_postWrap_false_mpr (m : SlotValMap ctx)
    (t : BackTree ctx GF)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy))
    (postOverwrite postInternal : List BackSlotKey)
    (need unemOut : BackKeyTree) :
    iprop(∃ (postConv : Bool) (n_t o_ext o_t : BackKeyTree) (d_t : Bool),
      ⌜need = .postWrap false n_t n_t ∧ unemOut = .postWrap postConv o_ext o_t ∧
        postOldOut.length ≤ 1 ∧
        (postNewOut ≠ [] → postOldOut ≠ []) ∧
        (postOldOut.map Prod.fst).Nodup ∧
        (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
        (∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys) ∧
        (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
        (∀ p ∈ postNewOut, p.1 ∉ t.internalKeys ∧ (p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst) ∧
          (postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys)) ∧
        (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
        (∀ p ∈ postOldOut, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
        (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t.allOutKeys.count p ≤ 1) ∧
        (∀ q, postOldOut.count q ≤ t.allOutKeys.count q) ∧
        (∀ q ∈ postNewOut, t.allOutKeys.count q ≤ postOldOut.count q) ∧
        (∀ p ∈ t.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
          ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
        (postConv = false →
          SlotMapDisjoint m (postOldOut.map Prod.fst) ∧
          SlotMapDisjoint m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
          (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
          (∀ q, o_t.flatten.count q ≤ t.allOutKeys.count q) ∧
          (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
          (∀ b ∈ t.bypassReqs, b.DoneAt m ∨
            ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
        (postConv = true →
          o_ext = o_t ∧ (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q) ∧
          PostDoneIdem m post postOldOut postNewOut postOverwrite) ∧
        (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
        (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
        (∀ m₁ F, SlotMapDisjoint m₁ F →
          SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
          (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
          SlotMapHasKeys m₁ postOldOut →
          ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
            SlotMapDisjoint m₂ F ∧
            (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
            PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
            (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
              ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))⌝ ∗
      (if postConv then iprop(emp) else
        □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
          ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
            SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
            SlotMapHasKeys m₁ postOldOut⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
          WireSlotBag env ctx bridge L γt slotRes postNewOut m₂)) ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.postWrap t post postOldOut postNewOut postOverwrite postInternal) need unemOut false := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_postWrap_true_mpr (m : SlotValMap ctx)
    (t : BackTree ctx GF)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy))
    (postOverwrite postInternal : List BackSlotKey)
    (need unemOut : BackKeyTree) :
    iprop(∃ n_t o_t : BackKeyTree,
      ⌜need.flatten = [] ∧ (∀ c n_e n_i, need = .postWrap c n_e n_i → n_i = n_t) ∧
        unemOut.flatten = [] ∧
        PostDoneIdem m post postOldOut postNewOut postOverwrite⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t true) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.postWrap t post postOldOut postNewOut postOverwrite postInternal) need unemOut true := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_scopedPreWrap_false (m : SlotValMap ctx)
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions : List (BackSlotKey × SymTy × SymTy))
    (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
        (.scopedPreWrap wrapFn coercions t) need unemOut false ⊢@{IProp GF}
      iprop(∃ (n_ext n_t o_t : BackKeyTree) (d_t : Bool)
          (cs_rem : List (BackSlotKey × SymTy × SymTy))
          (preOf : SlotValMap ctx → SlotValMap ctx)
          (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
        ⌜need = .scopedPreWrap n_ext n_t ∧ unemOut = .scopedPreWrap o_t o_t ∧
          (coercions.map Prod.fst).Nodup ∧
          (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
          (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
          (∀ c ∈ coercions, ∀ q ∈ t.allOutKeys, c.1 ≠ q.1) ∧
          (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
          (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten) ∧
          (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem) ∧
          (cs_rem.map Prod.fst).Nodup ∧
          (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
          (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
          (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
                n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) ∧
          (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
          (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
          (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
          (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
            (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
            (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
        □ (∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
            ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
        □ (∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
            ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧
              (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
            WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t) := by
  conv => lhs; unfold BackTreeRun

theorem BackTreeRun_scopedPreWrap_false_mpr (m : SlotValMap ctx)
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions : List (BackSlotKey × SymTy × SymTy))
    (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    iprop(∃ (n_ext n_t o_t : BackKeyTree) (d_t : Bool)
        (cs_rem : List (BackSlotKey × SymTy × SymTy))
        (preOf : SlotValMap ctx → SlotValMap ctx)
        (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
      ⌜need = .scopedPreWrap n_ext n_t ∧ unemOut = .scopedPreWrap o_t o_t ∧
        (coercions.map Prod.fst).Nodup ∧
        (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
        (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
        (∀ c ∈ coercions, ∀ q ∈ t.allOutKeys, c.1 ≠ q.1) ∧
        (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
        (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten) ∧
        (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem) ∧
        (cs_rem.map Prod.fst).Nodup ∧
        (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
        (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
        (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
              n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) ∧
        (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
        (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
        (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
        (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
          (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
          (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
      □ (∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
          ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
      □ (∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
          ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧
            (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.scopedPreWrap wrapFn coercions t) need unemOut false := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_scopedPreWrap_true_mpr (m : SlotValMap ctx)
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions : List (BackSlotKey × SymTy × SymTy))
    (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    iprop(∃ (n_t o_t : BackKeyTree)
        (preOf : SlotValMap ctx → SlotValMap ctx)
        (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
      ⌜need.flatten = [] ∧ (∀ n_e n_i, need = .scopedPreWrap n_e n_i → n_i = n_t) ∧
        unemOut.flatten = [] ∧
        (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
        (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
        (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
        (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
        (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
        (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
          (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
          (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t true) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.scopedPreWrap wrapFn coercions t) need unemOut true := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_leaf_false_mpr (m : SlotValMap ctx) (u : BackLeaf ctx GF)
    (need unemOut : BackKeyTree) :
    iprop(⌜need = .leaf u.inKeys ∧ unemOut = .leaf u.outKeys ∧ SlotMapDisjoint m u.firedSet⌝ ∗
        u.held ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u) ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m (.leaf u) need unemOut false := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_leaf_true_mpr (m : SlotValMap ctx) (u : BackLeaf ctx GF)
    (need unemOut : BackKeyTree) :
    iprop(⌜need.flatten = [] ∧ unemOut.flatten = []⌝ ∗ LeafFiredState u m) ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m (.leaf u) need unemOut true := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_compose_mpr (m : SlotValMap ctx) (t₁ t₂ : BackTree ctx GF)
    (need unemOut : BackKeyTree) (done : Bool) :
    iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree) (d₁ d₂ : Bool),
        ⌜need = .compose n₁ n₂ ∧ unemOut = .compose o₁ o₂ ∧ done = (d₁ && d₂) ∧
          (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
          (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys)⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₁ n₁ o₁ d₁ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₂ n₂ o₂ d₂) ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m (.compose t₁ t₂) need unemOut done := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_seq_mpr (m : SlotValMap ctx) (t₁ t₂ : BackTree ctx GF)
    (need unemOut : BackKeyTree) (done : Bool) :
    iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree) (d₁ d₂ : Bool),
        ⌜need = .seq n₁ n₂ ∧ unemOut = .seq o₁ o₂ ∧ done = (d₁ && d₂) ∧
          (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
          (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
          (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
            ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
          (∀ p ∈ n₁.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1) ∧
          (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst)⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₁ n₁ o₁ d₁ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t₂ n₂ o₂ d₂) ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m (.seq t₁ t₂) need unemOut done := by
  conv => rhs; unfold BackTreeRun

theorem BackTreeRun_bypass (m : SlotValMap ctx)
    (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (sig : BypassSig) (internalKeys : List BackSlotKey)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
        (.bypass fn sig internalKeys) need unemOut done ⊢@{IProp GF}
      iprop(⌜need = .leaf [] ∧ unemOut = .leaf [] ∧
        (∀ m₀, sig.IdleAt m₀ → PureRelayEq (fn m₀) m₀) ∧
        (∀ m₀, sig.DoneAt m₀ → PureRelayEq (fn m₀) m₀)⌝) := by
  cases done <;> (conv => lhs; unfold BackTreeRun)

theorem BackTreeRun_bypass_mpr (m : SlotValMap ctx)
    (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (sig : BypassSig) (internalKeys : List BackSlotKey)
    (need unemOut : BackKeyTree) (done : Bool) :
    iprop(⌜need = .leaf [] ∧ unemOut = .leaf [] ∧
      (∀ m₀, sig.IdleAt m₀ → PureRelayEq (fn m₀) m₀) ∧
      (∀ m₀, sig.DoneAt m₀ → PureRelayEq (fn m₀) m₀)⌝) ⊢@{IProp GF}
    BackTreeRun env ctx bridge L γt slotRes MSpecs m
      (.bypass fn sig internalKeys) need unemOut done := by
  cases done <;> (conv => rhs; unfold BackTreeRun)

theorem BackTreeRun_done_idem_self (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
      ⌜need.flatten = [] ∧ unemOut.flatten = [] ∧
        SlotMapAllFired m t.doneFiredKeys ∧ SlotMapOverwritten m t.postOldOutPairs ∧
        ∀ m_ext, SlotMapExtendsOn t.guardKeys m m_ext →
          (∀ b ∈ t.bypassReqs, BypassReady m_ext b) →
          PureRelayEq (t.fn m_ext) m_ext⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true := by
  induction t generalizing m need unemOut with
  | leaf u =>
    unfold BackTreeRun LeafFiredState
    iintro ⟨%⟨hn, ho⟩, %⟨hall, hidem⟩, Hpost⟩
    isplitr
    · ipureintro; exact ⟨hn, ho, hall, (fun _ hp => by cases hp),
        fun m_ext hx _ => hidem m_ext (hx.allFired (fun _ hk => hk) hall)⟩
    · isplitr; · ipureintro; exact ⟨hn, ho⟩
      isplitr; · ipureintro; exact ⟨hall, hidem⟩
      iexact Hpost
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hd12, hd21⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ m n₁ o₁) $$ H1 with ⟨%h1, H1'⟩
    icases (ih₂ m n₂ o₂) $$ H2 with ⟨%h2, H2'⟩
    isplitr
    · ipureintro
      refine ⟨by simp [BackKeyTree.flatten, h1.1, h2.1],
        by simp [BackKeyTree.flatten, h1.2.1, h2.2.1],
        (show SlotMapAllFired m (t₁.compose t₂).doneFiredKeys from
          SlotMapAllFired.append_iff.mpr ⟨h1.2.2.1, h2.2.2.1⟩),
        (show SlotMapOverwritten m (t₁.compose t₂).postOldOutPairs from
          fun p hp => (List.mem_append.mp hp).elim (h1.2.2.2.1 p) (h2.2.2.2.1 p)),
        fun m_ext hx hbp => ?_⟩
      have hx₁ : SlotMapExtendsOn t₁.guardKeys m m_ext := hx.mono fun _ => List.mem_append_left _
      have hx₂ : SlotMapExtendsOn t₂.guardKeys m m_ext := hx.mono fun _ => List.mem_append_right _
      have hbp1 := fun b hb => if hmem : b ∈ t₂.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₂.mono fun k hk => t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h2.2.2.1 k ((t₂.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h2.2.2.2.1 p ((t₂.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      have hbp2 := fun b hb => if hmem : b ∈ t₁.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₁.mono fun k hk => t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h1.2.2.1 k ((t₁.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h1.2.2.2.1 p ((t₁.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      show (do let m₁ ← t₁.fn m_ext; let m₂ ← t₂.fn m₁; t₁.fn m₂) = pure m_ext
      rw [h1.2.2.2.2 m_ext hx₁ hbp1, LawfulMonad.pure_bind,
          h2.2.2.2.2 m_ext hx₂ hbp2, LawfulMonad.pure_bind, h1.2.2.2.2 m_ext hx₁ hbp1]
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hd12, hd21⟩
      iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hd12, hd21, hn1o2, hi1o2⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ m n₁ o₁) $$ H1 with ⟨%h1, H1'⟩
    icases (ih₂ m n₂ o₂) $$ H2 with ⟨%h2, H2'⟩
    isplitr
    · ipureintro
      refine ⟨by simp [BackKeyTree.flatten, h1.1, h2.1],
        by simp [BackKeyTree.flatten, h1.2.1, h2.2.1],
        (show SlotMapAllFired m (t₁.seq t₂).doneFiredKeys from
          SlotMapAllFired.append_iff.mpr ⟨h1.2.2.1, h2.2.2.1⟩),
        (show SlotMapOverwritten m (t₁.seq t₂).postOldOutPairs from
          fun p hp => (List.mem_append.mp hp).elim (h1.2.2.2.1 p) (h2.2.2.2.1 p)),
        fun m_ext hx hbp => ?_⟩
      have hx₁ : SlotMapExtendsOn t₁.guardKeys m m_ext := hx.mono fun _ => List.mem_append_left _
      have hx₂ : SlotMapExtendsOn t₂.guardKeys m m_ext := hx.mono fun _ => List.mem_append_right _
      have hbp1 := fun b hb => if hmem : b ∈ t₂.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₂.mono fun k hk => t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h2.2.2.1 k ((t₂.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h2.2.2.2.1 p ((t₂.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      have hbp2 := fun b hb => if hmem : b ∈ t₁.ownedBypasses
        then Or.inl (BypassSig.doneAt_of_extendsOn
          (hx₁.mono fun k hk => t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
            ⟨b, hmem, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk⟩))
          ⟨fun k hk => h1.2.2.1 k ((t₁.ownedBypasses_done_sub hmem).1 k hk),
           fun p hp => h1.2.2.2.1 p ((t₁.ownedBypasses_done_sub hmem).2 p hp)⟩)
        else hbp b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      show (do let m₁ ← t₁.fn m_ext; t₂.fn m₁) = pure m_ext
      rw [h1.2.2.2.2 m_ext hx₁ hbp1, LawfulMonad.pure_bind, h2.2.2.2.2 m_ext hx₂ hbp2]
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hd12, hd21, hn1o2, hi1o2⟩
      iframe H1' H2'
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hne_need, hni_eq, ho, hall_pre, hidem_pre⟩, Ht⟩
    icases (ih m n_t o_t) $$ Ht with ⟨%⟨_, _, hall_t, hov_t, hidem_t⟩, Ht'⟩
    isplitr
    · ipureintro
      refine ⟨hn, ho, SlotMapAllFired.append_iff.mpr ⟨hall_pre, hall_t⟩, hov_t, fun m_ext hx hbp => ?_⟩
      have hx_pre : SlotMapAllFired m_ext preFired :=
        hx.allFired (fun k hk => List.mem_append_left _ (List.mem_append_left _ hk)) hall_pre
      have hx_t : SlotMapExtendsOn t.guardKeys m m_ext :=
        hx.mono fun k hk => List.mem_append_left _ (List.mem_append_right _ hk)
      show (do let m₁ ← pre m_ext; t.fn m₁) = pure m_ext
      rw [hidem_pre m_ext hx_pre, LawfulMonad.pure_bind, hidem_t m_ext hx_t hbp]
    · iexists n_t, o_t
      isplitr; · ipureintro; exact ⟨hn, hne_need, hni_eq, ho, hall_pre, hidem_pre⟩
      iexact Ht'
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hidem_post⟩, Ht⟩
    icases (ih m n_t o_t) $$ Ht with ⟨%⟨_, _, hall_t, hov_t, hidem_t⟩, Ht'⟩
    have hdone_wrap : SlotMapAllFired m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
        SlotMapOverwritten m (if postOverwrite.isEmpty then [] else postOldOut) := by
      rcases hidem_post with ⟨hemp, hfired, _⟩ | ⟨hne, _, hov, _⟩
      · exact ⟨by simpa [hemp] using hfired, fun _ hp => by simp [hemp] at hp⟩
      · have hnef : postOverwrite.isEmpty = false := by
          cases postOverwrite with | nil => exact absurd rfl hne | cons _ _ => rfl
        exact ⟨fun _ hk => by simp [hnef] at hk, fun p hp => by simp [hnef] at hp; exact hov p hp⟩
    isplitr
    · ipureintro
      refine ⟨hn, ho, SlotMapAllFired.append_iff.mpr ⟨hall_t, hdone_wrap.1⟩,
        (fun p hp => (List.mem_append.mp hp).elim (hov_t p) (hdone_wrap.2 p)),
        fun m_ext hx hbp => ?_⟩
      have hx_t : SlotMapExtendsOn t.guardKeys m m_ext :=
        hx.mono fun k hk => List.mem_append_left _ (List.mem_append_left _ hk)
      have hx_p : SlotMapExtendsOn
          (postOldOut.map Prod.fst ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []))
          m m_ext := hx.mono fun k hk => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_right _ h1)
        · exact List.mem_append_right _ h2
      show (do let m₁ ← t.fn m_ext; post m₁) = pure m_ext
      rw [hidem_t m_ext hx_t hbp, LawfulMonad.pure_bind, hidem_post.idem_of_extendsOn hx_p]
    · iexists n_t, o_t
      isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hidem_post⟩
      iexact Ht'
  | scopedPreWrap wrapFn coercions t ih =>
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, hc_ni, hbp_g, hwrap, hpre_out, hpre_none, hres⟩, Ht⟩
    icases (ih m n_t o_t) $$ Ht with ⟨%⟨_, _, hall_t, hov_t, hidem_t⟩, Ht'⟩
    isplitr
    · ipureintro
      refine ⟨hn, ho, hall_t, hov_t, fun m_ext hx hbp => ?_⟩
      have hx_pre : SlotMapExtendsOn t.guardKeys m (preOf m_ext) := fun k hk v hm => by
        have hnot : k ∉ coercions.map Prod.fst := fun hmem => by
          rw [List.mem_map] at hmem; rcases hmem with ⟨c, hc, rfl⟩
          exact hc_ni c hc (List.mem_append_right _ hk)
        rw [hpre_out m_ext k hnot]
        exact hx k hk v hm
      have hbp_pre : ∀ b ∈ t.bypassReqs, BypassReady (preOf m_ext) b := fun b hb =>
        (BypassReady.congr_of_done_and_none
          (fun k hk => hpre_out m_ext k (hbp_g b hb k hk))
          (fun p _ => by
            by_cases hp : p.1 ∈ coercions.map Prod.fst
            · rw [List.mem_map] at hp; rcases hp with ⟨c, hc, hce⟩
              rw [← hce]; exact hpre_none m_ext c hc
            · simp [hpre_out m_ext p.1 hp])).mpr (hbp b hb)
      have hid := hidem_t (preOf m_ext) hx_pre hbp_pre
      have hres_eq := hres m_ext (preOf m_ext) (SlotMapExtends.refl _) (fun _ _ => rfl)
      have hfull : restoreOf m_ext (preOf m_ext) = m_ext := funext fun k => by
        by_cases hk : k ∈ coercions.map Prod.fst
        · rw [List.mem_map] at hk; rcases hk with ⟨c, hc, rfl⟩; exact hres_eq.2 c hc
        · rw [hres_eq.1 k hk, hpre_out m_ext k hk]
      show PureRelayEq (wrapFn m_ext) m_ext
      rw [hwrap m_ext, hid, LawfulMonad.pure_bind, hfull]
      rfl
    · iexists n_t, o_t, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hc_ni, hbp_g, hwrap, hpre_out, hpre_none, hres⟩
      iexact Ht'
  | bypass fn sig _ =>
    unfold BackTreeRun
    iintro %⟨hn, ho, hidle, hdone⟩
    isplitr
    · ipureintro
      refine ⟨by rw [hn]; rfl, by rw [ho]; rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        fun m_ext _ hbp => ?_⟩
      rcases hbp sig (.head _) with hd | hi
      · exact hdone m_ext hd
      · exact hidle m_ext hi
    · ipureintro; exact ⟨hn, ho, hidle, hdone⟩

theorem BackTreeRun_done_noEmptyUnconvPre (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
      ⌜t.NoEmptyUnconvPre need⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true := by
  induction t generalizing need unemOut with
  | leaf _ =>
    iintro Hrun; isplitr; · ipureintro; trivial
    · iexact Hrun
  | bypass _ _ _ =>
    iintro Hrun; isplitr; · ipureintro; trivial
    · iexact Hrun
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ n₁ o₁) $$ H1 with ⟨%hp1, H1'⟩
    icases (ih₂ n₂ o₂) $$ H2 with ⟨%hp2, H2'⟩
    isplitr; · ipureintro; exact ⟨hp1, hp2⟩
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
      · iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ n₁ o₁) $$ H1 with ⟨%hp1, H1'⟩
    icases (ih₂ n₂ o₂) $$ H2 with ⟨%hp2, H2'⟩
    isplitr; · ipureintro; exact ⟨hp1, hp2⟩
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
      · iframe H1' H2'
  | preWrap pre pNew pOld preFired pInt t ih =>
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hne_need, hni_eq, ho, hall, hidem⟩, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨%hpt, Ht'⟩
    isplitr
    · ipureintro
      cases need with
      | preWrap c n_e n_i =>
        cases c
        · exact absurd rfl (hne_need n_e n_i)
        · rw [hni_eq n_e n_i rfl]; exact ⟨(fun hc => by cases hc), hpt⟩
      | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ => trivial
    · iexists n_t, o_t
      isplitr; · ipureintro; exact ⟨hn, hne_need, hni_eq, ho, hall, hidem⟩
      · iexact Ht'
  | postWrap t post pOld pNew pOver pInt ih =>
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hidem⟩, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨%hpt, Ht'⟩
    isplitr
    · ipureintro
      cases need with
      | postWrap c n_e n_i => rw [hni_eq c n_e n_i rfl]; exact hpt
      | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ => trivial
    · iexists n_t, o_t
      isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hidem⟩
      · iexact Ht'
  | scopedPreWrap wrapFn coercions t ih =>
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, hp⟩, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨%hpt, Ht'⟩
    isplitr
    · ipureintro
      cases need with
      | scopedPreWrap n_e n_i => rw [hni_eq n_e n_i rfl]; exact hpt
      | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ => trivial
    · iexists n_t, o_t, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hp⟩
      · iexact Ht'

theorem BackTreeRun_rawOwned_fired_or_disj (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ⌜∀ b ∈ t.rawOwnedBypasses, b.DoneAt m ∨ SlotMapDisjoint m b.doneKeys⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done := by
  induction t generalizing need unemOut done with
  | leaf u =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%⟨hn, ho, hd⟩, Hheld, Hspec⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.rawOwnedBypasses, List.mem_singleton] at hb; subst hb
        exact Or.inr (by simpa [BypassSig.doneKeys] using hd)
      · isplitr; · ipureintro; exact ⟨hn, ho, hd⟩
        iframe Hheld Hspec
    · unfold BackTreeRun LeafFiredState
      iintro ⟨%hn, %⟨hall, hidem⟩, Hpost⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.rawOwnedBypasses, List.mem_singleton] at hb; subst hb
        exact Or.inl ⟨hall, fun _ hp => by cases hp⟩
      · isplitr; · ipureintro; exact hn
        isplitr; · ipureintro; exact ⟨hall, hidem⟩
        iexact Hpost
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %hd, H1, H2⟩
    icases (ih₁ n₁ o₁ d₁) $$ H1 with ⟨%hr1, H1'⟩
    icases (ih₂ n₂ o₂ d₂) $$ H2 with ⟨%hr2, H2'⟩
    isplitr
    · ipureintro; intro b hb
      simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
      exact hb.elim (fun h => hr1 b h.1) (fun h => hr2 b h.1)
    · iexists n₁, n₂, o₁, o₂, d₁, d₂
      isplitr; · ipureintro; exact hd
      iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %hd, H1, H2⟩
    icases (ih₁ n₁ o₁ d₁) $$ H1 with ⟨%hr1, H1'⟩
    icases (ih₂ n₂ o₂ d₂) $$ H2 with ⟨%hr2, H2'⟩
    isplitr
    · ipureintro; intro b hb
      simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
      exact hb.elim (fun h => hr1 b h.1) (fun h => hr2 b h.1)
    · iexists n₁, n₂, o₁, o₂, d₁, d₂
      isplitr; · ipureintro; exact hd
      iframe H1' H2'
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨hn, ho, h1, hne_in, hne, h2, h3, h4, h4w1, h4w2, h4wf, hf, ht, hno, hok⟩,
        Hconv, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%hr, Ht'⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb
        rcases hb with rfl | ⟨hb_t, _⟩
        · cases preConv
          · exact Or.inr (by simpa [BypassSig.doneKeys, preWrapBypassSig] using (hf rfl).1)
          · exact Or.inl ⟨(ht rfl).2.1, fun _ hp => by cases hp⟩
        · exact hr b hb_t
      · iexists preConv, n_ext, n_t, o_t, d_t
        isplitr; · ipureintro; exact ⟨hn, ho, h1, hne_in, hne, h2, h3, h4, h4w1, h4w2, h4wf, hf, ht, hno, hok⟩
        iframe Hconv Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.preWrap pre preNewIn preOldIn preFired preInternal t) m need unemOut) $$ Hrun with
        ⟨%⟨_, _, hall, hov, _⟩, Hrun'⟩
      isplitr
      · ipureintro; intro b hb
        have hsub := (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).rawOwnedBypasses_done_sub
          (List.mem_append_left _ hb)
        exact Or.inl ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩
      · iexact Hrun'
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %hp, Hconv, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%hr, Ht'⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
        exact hr b hb.1
      · iexists postConv, n_t, o_ext, o_t, d_t
        isplitr; · ipureintro; exact hp
        iframe Hconv Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.postWrap t post postOldOut postNewOut postOverwrite postInternal) m need unemOut) $$ Hrun with
        ⟨%⟨_, _, hall, hov, _⟩, Hrun'⟩
      isplitr
      · ipureintro; intro b hb
        have hsub := (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).rawOwnedBypasses_done_sub
          (List.mem_append_left _ hb)
        exact Or.inl ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩
      · iexact Hrun'
  | scopedPreWrap wrapFn coercions t ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf, %hp, #Hf, #Hb, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%hr, Ht'⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
        exact hr b hb.1
      · iexists n_ext, n_t, o_t, d_t, cs_rem, preOf, restoreOf
        isplitr; · ipureintro; exact hp
        isplitl []; · imodintro; iexact Hf
        isplitl []; · imodintro; iexact Hb
        iexact Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.scopedPreWrap wrapFn coercions t) m need unemOut) $$ Hrun with
        ⟨%⟨_, _, hall, hov, _⟩, Hrun'⟩
      isplitr
      · ipureintro; intro b hb
        have hsub := (BackTree.scopedPreWrap wrapFn coercions t).rawOwnedBypasses_done_sub
          (List.mem_append_left _ hb)
        exact Or.inl ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩
      · iexact Hrun'
  | bypass _ _ _ =>
    iintro Hrun
    isplitr; · ipureintro; intro _ h; cases h
    · iexact Hrun

/-- Any `BackTreeRun` keeps `unemOut` bounded by `t.allOutKeys` in multiset count. -/
theorem BackTreeRun_unemOut_count_le_allOutKeys :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool),
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
        ⌜∀ q, unemOut.flatten.count q ≤ t.allOutKeys.count q⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done
  | t, m, need, unemOut, done => by
    cases hd_eq : done
    · subst hd_eq
      cases t with
      | leaf u =>
        refine (BackTreeRun_leaf_false env ctx bridge L γt slotRes MSpecs m u need unemOut).trans ?_
        iintro ⟨%⟨hn, ho, hdisj⟩, Hh, Hs⟩
        isplitr; · ipureintro; intro q; subst ho; exact Nat.le_refl _
        iapply (BackTreeRun_leaf_false_mpr env ctx bridge L γt slotRes MSpecs m u need unemOut)
        isplitr; · ipureintro; exact ⟨hn, ho, hdisj⟩
        iframe Hh Hs
      | bypass fn sig ik =>
        refine (BackTreeRun_bypass env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut false).trans ?_
        iintro %⟨hn, ho, hp1, hp2⟩
        isplitr; · ipureintro; intro q; subst ho; simp [BackKeyTree.flatten, BackTree.allOutKeys]
        iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut false)
        ipureintro; exact ⟨hn, ho, hp1, hp2⟩
      | compose t₁ t₂ =>
        conv => lhs; unfold BackTreeRun
        iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
        icases (BackTreeRun_unemOut_count_le_allOutKeys t₁ m n₁ o₁ d₁) $$ H1 with ⟨%hl1, H1'⟩
        icases (BackTreeRun_unemOut_count_le_allOutKeys t₂ m n₂ o₂ d₂) $$ H2 with ⟨%hl2, H2'⟩
        isplitr
        · ipureintro; intro q; simp only [BackKeyTree.flatten, BackTree.allOutKeys, List.count_append]
          have := hl1 q; have := hl2 q; omega
        · iapply (BackTreeRun_compose_mpr env ctx bridge L γt slotRes MSpecs m t₁ t₂ (.compose n₁ n₂) (.compose o₁ o₂) false)
          iexists n₁, n₂, o₁, o₂, d₁, d₂
          isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
          iframe H1' H2'
      | seq t₁ t₂ =>
        conv => lhs; unfold BackTreeRun
        iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
        icases (BackTreeRun_unemOut_count_le_allOutKeys t₁ m n₁ o₁ d₁) $$ H1 with ⟨%hl1, H1'⟩
        icases (BackTreeRun_unemOut_count_le_allOutKeys t₂ m n₂ o₂ d₂) $$ H2 with ⟨%hl2, H2'⟩
        isplitr
        · ipureintro; intro q; simp only [BackKeyTree.flatten, BackTree.allOutKeys, List.count_append]
          have := hl1 q; have := hl2 q; omega
        · iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m t₁ t₂ (.seq n₁ n₂) (.seq o₁ o₂) false)
          iexists n₁, n₂, o₁, o₂, d₁, d₂
          isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
          iframe H1' H2'
      | preWrap pre pNew pOld pF pInt t₀ =>
        refine (BackTreeRun_preWrap_false env ctx bridge L γt slotRes MSpecs m pre pNew pOld pF pInt t₀ need unemOut).trans ?_
        iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨hn, ho, hp⟩, Hconv, Ht⟩
        icases (BackTreeRun_unemOut_count_le_allOutKeys t₀ m n_t o_t d_t) $$ Ht with ⟨%hl, Ht'⟩
        isplitr; · ipureintro; intro q; subst ho; exact hl q
        · iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m pre pNew pOld pF pInt t₀ need unemOut)
          iexists preConv, n_ext, n_t, o_t, d_t
          isplitr; · ipureintro; exact ⟨hn, ho, hp⟩
          iframe Hconv Ht'
      | postWrap t₀ post pOld pNew pOver pInt =>
        refine (BackTreeRun_postWrap_false env ctx bridge L γt slotRes MSpecs m t₀ post pOld pNew pOver pInt need unemOut).trans ?_
        iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %⟨hn, ho, hlen, hne, hnd, hov, h1, h2, h3, h4, h5, h6,
            h_o_le, h_n_le, hno_coll, hf, ht, hno, hno_done, hok⟩, Hconv, Ht⟩
        isplitr
        · ipureintro; intro q; subst ho
          simp only [BackKeyTree.flatten, BackTree.allOutKeys]
          obtain ⟨rem, hrm⟩ := removeSlotKeys?_of_count_le pOld t₀.allOutKeys h_o_le
          have hrm_c := removeSlotKeys?_count hrm q
          rw [hrm, Option.getD_some, List.count_append]
          cases postConv
          · have hf' := hf rfl
            have hc1 := hf'.2.2.2.1 q; have hc2 := hf'.2.2.2.2.1 q
            omega
          · have ht' := ht rfl
            rw [ht'.1]
            have hc1 := ht'.2.1 q
            have h0 : pNew.count q = 0 ∨ 0 < pNew.count q := Nat.eq_zero_or_pos _
            rcases h0 with h0 | hpos
            · omega
            · have hq_n := List.count_pos_iff.mp hpos
              have := h_n_le q hq_n
              omega
        · iapply (BackTreeRun_postWrap_false_mpr env ctx bridge L γt slotRes MSpecs m t₀ post pOld pNew pOver pInt need unemOut)
          iexists postConv, n_t, o_ext, o_t, d_t
          isplitr
          · ipureintro
            exact ⟨hn, ho, hlen, hne, hnd, hov, h1, h2, h3, h4, h5, h6,
              h_o_le, h_n_le, hno_coll, hf, ht, hno, hno_done, hok⟩
          iframe Hconv Ht
      | scopedPreWrap wrapFn cs t₀ =>
        refine (BackTreeRun_scopedPreWrap_false env ctx bridge L γt slotRes MSpecs m wrapFn cs t₀ need unemOut).trans ?_
        iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf, %⟨hn, ho, hp⟩, #Hf, #Hb, Ht⟩
        icases (BackTreeRun_unemOut_count_le_allOutKeys t₀ m n_t o_t d_t) $$ Ht with ⟨%hl, Ht'⟩
        isplitr; · ipureintro; intro q; subst ho; exact hl q
        · iapply (BackTreeRun_scopedPreWrap_false_mpr env ctx bridge L γt slotRes MSpecs m wrapFn cs t₀ need unemOut)
          iexists n_ext, n_t, o_t, d_t, cs_rem, preOf, restoreOf
          isplitr; · ipureintro; exact ⟨hn, ho, hp⟩
          isplitl []; · imodintro; iexact Hf
          isplitl []; · imodintro; iexact Hb
          iexact Ht'
    · subst hd_eq
      iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs t m need unemOut) $$ Hrun with
        ⟨%⟨_, ho, _⟩, Hrun'⟩
      isplitr; · ipureintro; intro q; rw [ho, List.count_nil]; exact Nat.zero_le _
      · iexact Hrun'

theorem BackTreeRun_ownedBypasses_ready (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ⌜∀ b ∈ t.ownedBypasses, BypassReady m b⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done := by
  induction t generalizing need unemOut done with
  | leaf _ =>
    iintro Hrun
    isplitr; · ipureintro; intro _ h; cases h
    · iexact Hrun
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %hd, H1, H2⟩
    icases (ih₁ n₁ o₁ d₁) $$ H1 with ⟨%ho1, H1'⟩
    icases (ih₂ n₂ o₂ d₂) $$ H2 with ⟨%ho2, H2'⟩
    isplitr
    · ipureintro; intro b hb
      simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
      exact hb.elim (fun h => ho1 b h.1) (fun h => ho2 b h.1)
    · iexists n₁, n₂, o₁, o₂, d₁, d₂
      isplitr; · ipureintro; exact hd
      iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %hd, H1, H2⟩
    icases (ih₁ n₁ o₁ d₁) $$ H1 with ⟨%ho1, H1'⟩
    icases (ih₂ n₂ o₂ d₂) $$ H2 with ⟨%ho2, H2'⟩
    isplitr
    · ipureintro; intro b hb
      simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
      exact hb.elim (fun h => ho1 b h.1) (fun h => ho2 b h.1)
    · iexists n₁, n₂, o₁, o₂, d₁, d₂
      isplitr; · ipureintro; exact hd
      iframe H1' H2'
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t,
        %⟨hn, ho, h_inF, hne_in, hne, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf, hf, ht, hno, hok⟩,
        Hconv, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%ho_t, Ht'⟩
      icases (BackTreeRun_rawOwned_fired_or_disj env ctx bridge L γt slotRes MSpecs t m n_t o_t d_t) $$ Ht' with
        ⟨%hraw, Ht''⟩
      isplitr
      · ipureintro
        cases preConv
        · intro b hb
          simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter, Bool.and_eq_true] at hb
          rcases hb with ⟨hb_t, _⟩ | ⟨hb_r, ⟨_, _⟩, hany⟩
          · exact ho_t b hb_t
          · rcases hraw b hb_r with hdone | hdisj
            · exact Or.inl hdone
            · rw [List.any_eq_true] at hany
              rcases hany with ⟨p, hp_mem, hp_old⟩
              rw [List.contains_iff_mem, List.mem_map] at hp_old
              rcases hp_old with ⟨q, hq_old, hqp⟩
              exact Or.inr ⟨hdisj, p, hp_mem, (hf rfl).1 p.1 (hqp ▸ h_inF q hq_old)⟩
        · exact (ht rfl).2.2.2
      · iexists preConv, n_ext, n_t, o_t, d_t
        isplitr; · ipureintro; exact ⟨hn, ho, h_inF, hne_in, hne, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf, hf, ht, hno, hok⟩
        iframe Hconv Ht''
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.preWrap pre preNewIn preOldIn preFired preInternal t) m need unemOut) $$ Hrun with
        ⟨%⟨_, _, hall, hov, _⟩, Hrun'⟩
      isplitr
      · ipureintro; intro b hb
        have hsub := (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses_done_sub hb
        exact Or.inl ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩
      · iexact Hrun'
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t,
        %⟨hn, ho, hlen, hne, hnd, hov, h1, h2, h2n, h2ni, h2n2, h2o, h2ao, h2no, hno_coll, hf, ht, hno, hno_done, hok⟩,
        Hconv, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%ho_t, Ht'⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.ownedBypasses, List.mem_cons, List.mem_filter] at hb
        rcases hb with rfl | ⟨hb_t, _⟩
        · cases postConv
          · obtain ⟨hd_old, hd_new, _⟩ := hf rfl
            by_cases hold_nil : postOldOut = []
            · subst hold_nil
              have hov_nil : postOverwrite = [] := by
                cases postOverwrite with
                | nil => rfl
                | cons x _ => exact absurd (hov x (.head _)) (by simp)
              have hnew_nil : postNewOut = [] := by
                cases postNewOut with
                | nil => rfl
                | cons _ _ => exact absurd (hne (by simp)) (by simp)
              exact Or.inl (BypassSig.doneAt_of_empty
                (by simp [postWrapBypassSig, hov_nil, hnew_nil])
                (by simp [postWrapBypassSig, hov_nil]))
            · refine Or.inr (BypassSig.idleAt_of_disj
                (by simpa [postWrapBypassSig] using hold_nil)
                ?_
                (by simpa [postWrapBypassSig] using hd_old))
              simp only [BypassSig.doneKeys, postWrapBypassSig, SlotMapDisjoint.append_iff]
              by_cases hove : postOverwrite.isEmpty = true
              · simpa [hove] using hd_new
              · have hovef : postOverwrite.isEmpty = false := Bool.eq_false_iff.mpr hove
                simpa [hovef] using hd_old
          · obtain ⟨_, _, hidem⟩ := ht rfl
            rcases hidem with ⟨hemp, hfired, _⟩ | ⟨hne_ov, _, hov_m, _⟩
            · exact Or.inl ⟨by simpa [postWrapBypassSig, hemp] using hfired,
                fun _ hp => by simp [postWrapBypassSig, hemp] at hp⟩
            · have hovef : postOverwrite.isEmpty = false := by
                cases postOverwrite with | nil => exact absurd rfl hne_ov | cons _ _ => rfl
              exact Or.inl ⟨fun _ hk => by simp [postWrapBypassSig, hovef] at hk,
                fun p hp => by simp [postWrapBypassSig, hovef] at hp; exact hov_m p hp⟩
        · exact ho_t b hb_t
      · iexists postConv, n_t, o_ext, o_t, d_t
        isplitr
        · ipureintro
          exact ⟨hn, ho, hlen, hne, hnd, hov, h1, h2, h2n, h2ni, h2n2, h2o, h2ao, h2no, hno_coll, hf, ht, hno, hno_done, hok⟩
        iframe Hconv Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.postWrap t post postOldOut postNewOut postOverwrite postInternal) m need unemOut) $$ Hrun with
        ⟨%⟨_, _, hall, hov, _⟩, Hrun'⟩
      isplitr
      · ipureintro; intro b hb
        have hsub := (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).ownedBypasses_done_sub hb
        exact Or.inl ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩
      · iexact Hrun'
  | scopedPreWrap wrapFn coercions t ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf, %hp, #Hf, #Hb, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%ho_t, Ht'⟩
      isplitr
      · ipureintro; intro b hb
        simp only [BackTree.ownedBypasses, List.mem_filter] at hb
        exact ho_t b hb.1
      · iexists n_ext, n_t, o_t, d_t, cs_rem, preOf, restoreOf
        isplitr; · ipureintro; exact hp
        isplitl []; · imodintro; iexact Hf
        isplitl []; · imodintro; iexact Hb
        iexact Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.scopedPreWrap wrapFn coercions t) m need unemOut) $$ Hrun with
        ⟨%⟨_, _, hall, hov, _⟩, Hrun'⟩
      isplitr
      · ipureintro; intro b hb
        have hsub := (BackTree.scopedPreWrap wrapFn coercions t).ownedBypasses_done_sub hb
        exact Or.inl ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩
      · iexact Hrun'
  | bypass _ _ _ =>
    iintro Hrun
    isplitr; · ipureintro; intro _ h; cases h
    · iexact Hrun

omit [LLBCBaseGS GF] in
def BackTree.UnfiredHasRem {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (remPairs : List (BackSlotKey × SymTy))
    (t : BackTree ctx GF) (need ot : BackKeyTree) : Prop :=
  (ot.flatten = [] ∧ SlotMapAllFired m t.doneFiredKeys) ∨
  match t, need, ot with
  | .leaf u, _, _ => ∃ p ∈ u.inKeys, p ∈ remPairs
  | .compose t₁ t₂, .compose n₁ n₂, .compose o₁ o₂ =>
    t₁.UnfiredHasRem m remPairs n₁ o₁ ∧ t₂.UnfiredHasRem m remPairs n₂ o₂
  | .seq t₁ t₂, .seq n₁ n₂, .seq o₁ o₂ =>
    t₁.UnfiredHasRem m remPairs n₁ o₁ ∧ t₂.UnfiredHasRem m remPairs n₂ o₂
  | .preWrap _ pNew pOld _ _ t₀, .preWrap preConv _ n_t, .preWrap _ _ o_t =>
    (preConv = false → ∃ p ∈ pNew, p ∈ remPairs) ∧
      t₀.UnfiredHasRem m (if preConv then remPairs else pOld ++ remPairs) n_t o_t
  | .postWrap t₀ _ _ _ _ _, .postWrap _ _ n_t, .postWrap _ _ o_t =>
    t₀.UnfiredHasRem m remPairs n_t o_t
  | .scopedPreWrap _ cs t₀, .scopedPreWrap n_ext n_t, .scopedPreWrap _ o_t =>
    t₀.UnfiredHasRem m ((remPairs.filter (n_ext.flatten.contains ·)).map (fwdCoerce cs)) n_t o_t
  | .bypass _ _ _, _, _ => True
  | _, _, _ => False

omit [LLBCBaseGS GF] in
theorem BackTree.UnfiredHasRem.of_done {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {r : List (BackSlotKey × SymTy)}
    {t : BackTree ctx GF} {need ot : BackKeyTree}
    (ho : ot.flatten = []) (hall : SlotMapAllFired m t.doneFiredKeys) :
    t.UnfiredHasRem m r need ot := by
  unfold BackTree.UnfiredHasRem; exact Or.inl ⟨ho, hall⟩

omit [LLBCBaseGS GF] in
theorem BackTree.UnfiredHasRem.mono {ctx : PolyTyCtx Eff krate fd}
    {m₁ m₂ : SlotValMap ctx} {r₁ r₂ : List (BackSlotKey × SymTy)}
    {t : BackTree ctx GF} {need ot : BackKeyTree}
    (hm : ∀ k, (m₁ k).isSome = true → (m₂ k).isSome = true)
    (hr : ∀ p ∈ r₁, p ∈ r₂) (h : t.UnfiredHasRem m₁ r₁ need ot) :
    t.UnfiredHasRem m₂ r₂ need ot := by
  induction t generalizing r₁ r₂ need ot with
  | leaf u =>
    unfold BackTree.UnfiredHasRem at h ⊢
    rcases h with ⟨ho, hd⟩ | ⟨p, hp, hpr⟩
    · exact Or.inl ⟨ho, fun k hk => hm k (hd k hk)⟩
    · exact Or.inr ⟨p, hp, hr p hpr⟩
  | bypass _ _ _ => unfold BackTree.UnfiredHasRem; exact Or.inr trivial
  | compose t₁ t₂ ih₁ ih₂ | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTree.UnfiredHasRem at h ⊢
    rcases h with ⟨ho, hd⟩ | h
    · exact Or.inl ⟨ho, fun k hk => hm k (hd k hk)⟩
    · cases need <;> cases ot <;> try exact False.elim h
      exact Or.inr ⟨ih₁ hr h.1, ih₂ hr h.2⟩
  | preWrap _ pNew pOld _ _ t₀ ih =>
    unfold BackTree.UnfiredHasRem at h ⊢
    rcases h with ⟨ho, hd⟩ | h
    · exact Or.inl ⟨ho, fun k hk => hm k (hd k hk)⟩
    · cases need <;> cases ot <;> try exact False.elim h
      rename_i preConv _ _ _ _ _
      refine Or.inr ⟨fun hc => let ⟨p, hp, hpr⟩ := h.1 hc; ⟨p, hp, hr p hpr⟩, ih (fun p hp => ?_) h.2⟩
      cases preConv <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hp ⊢
      · exact hp.imp id (hr p)
      · exact hr p hp
  | postWrap t₀ _ _ _ _ _ ih =>
    unfold BackTree.UnfiredHasRem at h ⊢
    rcases h with ⟨ho, hd⟩ | h
    · exact Or.inl ⟨ho, fun k hk => hm k (hd k hk)⟩
    · cases need <;> cases ot <;> try exact False.elim h
      exact Or.inr (ih hr h)
  | scopedPreWrap _ cs t₀ ih =>
    unfold BackTree.UnfiredHasRem at h ⊢
    rcases h with ⟨ho, hd⟩ | h
    · exact Or.inl ⟨ho, fun k hk => hm k (hd k hk)⟩
    · cases need <;> cases ot <;> try exact False.elim h
      refine Or.inr (ih (fun q hq => ?_) h)
      rw [List.mem_map] at hq ⊢; rcases hq with ⟨p, hp, rfl⟩
      rw [List.mem_filter] at hp; exact ⟨p, List.mem_filter.mpr ⟨hr p hp.1, hp.2⟩, rfl⟩

theorem BackTreeRun_unfiredHasRem_restrict_or_done (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ⌜(done = true → unemOut.flatten = []) ∧
        (∀ r₁ r₂, (∀ p ∈ r₁, p ∈ need.flatten → p ∈ r₂) →
          t.UnfiredHasRem m r₁ need unemOut → t.UnfiredHasRem m r₂ need unemOut)⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done := by
  induction t generalizing m need unemOut done with
  | leaf u =>
    cases done
    · unfold BackTreeRun; iintro ⟨%⟨rfl, huo, hd⟩, Hheld, Hspec⟩
      isplitr
      · ipureintro
        refine ⟨(fun hc => by cases hc), fun r₁ r₂ hsub hunf => ?_⟩
        unfold BackTree.UnfiredHasRem at hunf ⊢
        exact hunf.imp id fun ⟨p, hp, hpr⟩ => ⟨p, hp, hsub p hpr hp⟩
      · isplitr; · ipureintro; exact ⟨rfl, huo, hd⟩
        · iframe Hheld Hspec
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs (.leaf u) m need unemOut) $$ Hrun with
        ⟨%⟨_, ho_nil, hall, _⟩, Hrun'⟩
      isplitr
      · ipureintro; exact ⟨(fun _ => ho_nil), fun _ _ _ _ => BackTree.UnfiredHasRem.of_done ho_nil hall⟩
      · iexact Hrun'
  | bypass fn sig ik =>
    iintro Hrun
    icases (BackTreeRun_bypass env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut done) $$ Hrun with
      %⟨rfl, rfl, hp1, hp2⟩
    isplitr
    · ipureintro; exact ⟨(fun _ => rfl), fun _ _ _ _ => by unfold BackTree.UnfiredHasRem; exact Or.inr trivial⟩
    · iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m fn sig ik (.leaf []) (.leaf []) done)
      ipureintro; exact ⟨rfl, rfl, hp1, hp2⟩
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hdt, hp⟩, H1, H2⟩
    icases (ih₁ m n₁ o₁ d₁) $$ H1 with ⟨%⟨hd1, hr1⟩, H1'⟩
    icases (ih₂ m n₂ o₂ d₂) $$ H2 with ⟨%⟨hd2, hr2⟩, H2'⟩
    isplitr
    · ipureintro
      refine ⟨(fun hdone => ?_), (fun r₁ r₂ hsub hunf => ?_)⟩
      · have hd12 : d₁ = true ∧ d₂ = true := Bool.and_eq_true _ _ |>.mp (by rw [← hdt, hdone])
        simp only [BackKeyTree.flatten, hd1 hd12.1, hd2 hd12.2, List.append_nil]
      · unfold BackTree.UnfiredHasRem at hunf ⊢
        exact hunf.imp id fun ⟨h1, h2⟩ =>
          ⟨hr1 r₁ r₂ (fun p hp hn => hsub p hp (by simp [BackKeyTree.flatten, hn])) h1,
           hr2 r₁ r₂ (fun p hp hn => hsub p hp (by simp [BackKeyTree.flatten, hn])) h2⟩
    · iexists n₁, n₂, o₁, o₂, d₁, d₂; isplitr; · ipureintro; exact ⟨rfl, rfl, hdt, hp⟩
      · iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hdt, hp⟩, H1, H2⟩
    icases (ih₁ m n₁ o₁ d₁) $$ H1 with ⟨%⟨hd1, hr1⟩, H1'⟩
    icases (ih₂ m n₂ o₂ d₂) $$ H2 with ⟨%⟨hd2, hr2⟩, H2'⟩
    isplitr
    · ipureintro
      refine ⟨(fun hdone => ?_), (fun r₁ r₂ hsub hunf => ?_)⟩
      · have hd12 : d₁ = true ∧ d₂ = true := Bool.and_eq_true _ _ |>.mp (by rw [← hdt, hdone])
        simp only [BackKeyTree.flatten, hd1 hd12.1, hd2 hd12.2, List.append_nil]
      · unfold BackTree.UnfiredHasRem at hunf ⊢
        exact hunf.imp id fun ⟨h1, h2⟩ =>
          ⟨hr1 r₁ r₂ (fun p hp hn => hsub p hp (by simp [BackKeyTree.flatten, hn])) h1,
           hr2 r₁ r₂ (fun p hp hn => hsub p hp (by simp [BackKeyTree.flatten, hn])) h2⟩
    · iexists n₁, n₂, o₁, o₂, d₁, d₂; isplitr; · ipureintro; exact ⟨rfl, rfl, hdt, hp⟩
      · iframe H1' H2'
  | preWrap pre pNew pOld pF pInt t₀ ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨rfl, rfl, h1, hne, hid, hnd, hni, hno, hwo, hwn, hwf,
        hf, ht, hno_pre, hok⟩, Hconv, Ht⟩
      icases (ih m n_t o_t d_t) $$ Ht with ⟨%⟨_, hrt⟩, Ht'⟩
      isplitr
      · ipureintro
        refine ⟨(fun hc => by cases hc), (fun r₁ r₂ hsub hunf => ?_)⟩
        unfold BackTree.UnfiredHasRem at hunf ⊢
        rcases hunf with ⟨ho, hall⟩ | hunf; · exact Or.inl ⟨ho, hall⟩
        refine Or.inr ?_
        cases preConv
        · obtain ⟨_, hnew_le, hcnt_old, hcnt_n, _⟩ := hf rfl
          refine ⟨fun _ => let ⟨p, hp, hpr⟩ := hunf.1 rfl
              ⟨p, hp, hsub p hpr (List.count_pos_iff.mp (by
                have := hcnt_n p; have := hnew_le p hp; have := hcnt_old p; have := List.count_pos_iff.mpr hp
                simp only [BackKeyTree.flatten]; omega))⟩, ?_⟩
          refine hrt (pOld ++ r₁) (pOld ++ r₂) (fun p hp hnt => ?_) hunf.2
          rcases List.mem_append.mp hp with hp_o | hp_r
          · exact List.mem_append_left _ hp_o
          · by_cases hpn : p ∈ pNew
            · have := hnew_le p hpn; have := List.count_pos_iff.mpr hnt
              exact List.mem_append_left _ (List.count_pos_iff.mp (by omega))
            · by_cases hpo : p ∈ pOld
              · exact List.mem_append_left _ hpo
              · exact List.mem_append_right _ (hsub p hp_r (List.count_pos_iff.mp (by
                  have := hcnt_n p; have := List.count_pos_iff.mpr hnt
                  have := List.count_eq_zero.mpr hpn; have := List.count_eq_zero.mpr hpo
                  simp only [BackKeyTree.flatten]; omega)))
        · obtain ⟨rfl, _⟩ := ht rfl
          exact ⟨(fun hc => by cases hc), hrt r₁ r₂ (fun p hp hnt => hsub p hp (by simp [BackKeyTree.flatten, hnt])) hunf.2⟩
      · iexists preConv, n_ext, n_t, o_t, d_t
        isplitr; · ipureintro; exact ⟨rfl, rfl, h1, hne, hid, hnd, hni, hno, hwo, hwn, hwf, hf, ht, hno_pre, hok⟩
        · iframe Hconv Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.preWrap pre pNew pOld pF pInt t₀) m need unemOut) $$ Hrun with ⟨%⟨_, ho_nil, hall, _⟩, Hrun'⟩
      isplitr
      · ipureintro; exact ⟨(fun _ => ho_nil), fun _ _ _ _ => BackTree.UnfiredHasRem.of_done ho_nil hall⟩
      · iexact Hrun'
  | postWrap t₀ post pOld pNew pOver pInt ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %⟨rfl, rfl, hp⟩, Hconv, Ht⟩
      icases (ih m n_t o_t d_t) $$ Ht with ⟨%⟨_, hrt⟩, Ht'⟩
      isplitr
      · ipureintro
        refine ⟨(fun hc => by cases hc), (fun r₁ r₂ hsub hunf => ?_)⟩
        unfold BackTree.UnfiredHasRem at hunf ⊢
        exact hunf.imp id fun h => hrt r₁ r₂ (fun p hp hnt => hsub p hp hnt) h
      · iexists postConv, n_t, o_ext, o_t, d_t; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
        · iframe Hconv Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.postWrap t₀ post pOld pNew pOver pInt) m need unemOut) $$ Hrun with ⟨%⟨_, ho_nil, hall, _⟩, Hrun'⟩
      isplitr
      · ipureintro; exact ⟨(fun _ => ho_nil), fun _ _ _ _ => BackTree.UnfiredHasRem.of_done ho_nil hall⟩
      · iexact Hrun'
  | scopedPreWrap wrapFn cs t₀ ih =>
    cases done
    · unfold BackTreeRun
      iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf, %⟨rfl, rfl, hp⟩, #Hf, #Hb, Ht⟩
      icases (ih m n_t o_t d_t) $$ Ht with ⟨%⟨_, hrt⟩, Ht'⟩
      isplitr
      · ipureintro
        refine ⟨(fun hc => by cases hc), (fun r₁ r₂ hsub hunf => ?_)⟩
        unfold BackTree.UnfiredHasRem at hunf ⊢
        rcases hunf with ⟨ho, hall⟩ | hunf; · exact Or.inl ⟨ho, hall⟩
        refine Or.inr (hrt _ _ (fun p hp _ => ?_) hunf)
        rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩; rw [List.mem_filter] at ha
        exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hsub a ha.1 (List.contains_iff_mem.mp ha.2), ha.2⟩, rfl⟩
      · iexists n_ext, n_t, o_t, d_t, cs_rem, preOf, restoreOf
        isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
        isplitl []; · imodintro; iexact Hf
        isplitl []; · imodintro; iexact Hb
        iexact Ht'
    · iintro Hrun
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.scopedPreWrap wrapFn cs t₀) m need unemOut) $$ Hrun with ⟨%⟨_, ho_nil, hall, _⟩, Hrun'⟩
      isplitr
      · ipureintro; exact ⟨(fun _ => ho_nil), fun _ _ _ _ => BackTree.UnfiredHasRem.of_done ho_nil hall⟩
      · iexact Hrun'

noncomputable abbrev BackTreeExecPost (t : BackTree ctx GF)
    (m_in : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
    (remNeed remSelf extEdge : List (BackSlotKey × SymTy)) (F watch : List BackSlotKey)
    (m_out : SlotValMap ctx) : IProp GF :=
  iprop(∃ (need' unemOut' : BackKeyTree) (done' : Bool)
      (extNeed' emitted' remNeed' remSelf' extEdge' : List (BackSlotKey × SymTy)),
    ⌜SlotMapExtends m_in m_out ∧ SlotMapDisjoint m_out F ∧
      (∀ k ∈ watch, m_out k = none ∨ k ∈ emitted'.map Prod.fst) ∧
      SlotMapDisjoint m_out (remNeed'.map Prod.fst) ∧
      (∀ k ∈ remNeed'.map Prod.fst, t.KeyNonInterf k) ∧
      (remNeed'.map Prod.fst).Nodup ∧
      (∀ p ∈ remNeed', p ∈ remNeed) ∧
      (∀ p ∈ remNeed, p ∉ remNeed' → (m_out p.1).isSome = true) ∧
      (done = true → done' = true) ∧
      (∀ q ∈ emitted', q ∈ t.allOutKeys) ∧
      (∀ q, remNeed'.count q ≤ remNeed.count q ∧
        (remNeed.count q - remNeed'.count q) + unemOut'.flatten.count q + emitted'.count q =
          unemOut.flatten.count q) ∧
      removeSlotKeys? remNeed' need'.flatten = some extNeed' ∧
      BackTreePlan t remSelf' need' unemOut' ∧
      (∀ q, remNeed'.count q = remSelf'.count q + extEdge'.count q) ∧
      (∀ q, remSelf'.count q ≤ remSelf.count q ∧ extEdge'.count q ≤ extEdge.count q) ∧
      (extEdge = [] → done' = true ∧ remNeed' = [] ∧ unemOut'.flatten = []) ∧
      (∀ p, p ∈ need'.flatten → p ∈ need.flatten ∨ p.1 ∈ t.internalKeys) ∧
      (∀ p, p.1 ∉ t.internalKeys → need'.flatten.count p ≤ need.flatten.count p) ∧
      (∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
        BackTreeUnblockedOut t remSelf need unemOut blocked readyOut →
        ∀ q ∈ readyOut, unemOut'.flatten.count q = 0) ∧
      (∀ blocked₀ readyOut,
        BackTreeUnblockedOut t remSelf need unemOut blocked₀ readyOut →
        BackTreeUnblockedOut t remSelf' need' unemOut' blocked₀
          (readyOut.filter (unemOut'.flatten.contains ·))) ∧
      (∀ b ∈ t.bypassReqs, BypassReady m_out b) ∧
      (∀ b ∈ t.rawOwnedBypasses, BypassReady m_out b) ∧
      t.NoEmptyUnconvPre need' ∧
      SlotMapAllFired m_out t.zeroInFiredKeys ∧
      t.UnfiredHasRem m_out remNeed' need' unemOut' ∧
      (∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
        t.UnfiredHasRem m_unf r_unf need unemOut →
        (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
        (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
        BackTreeUnblockedOut t remSelf need unemOut blocked₀ readyOut →
        ∀ q ∈ readyOut, emitted'.count q = 0)⌝ ∗
    BackTreeRun env ctx bridge L γt slotRes MSpecs m_out t need' unemOut' done' ∗
    NaPool γt (↑unsyncN) ∗
    WireSlotBag env ctx bridge L γt slotRes extNeed' m_out ∗
    WireSlotBag env ctx bridge L γt slotRes emitted' m_out)

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut_leaf_eq_zero {u : BackLeaf ctx GF}
    {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    {blocked readyOut extEdge : List (BackSlotKey × SymTy)}
    (hsub : ∀ p ∈ extEdge, p ∈ blocked) (hne : extEdge ≠ []) (hcnt : ∀ p ∈ extEdge, p ∈ nt.flatten)
    (hu : BackTreeUnblockedOut (.leaf u) remSelf nt ot blocked readyOut) :
    ∀ q ∈ readyOut, ot.flatten.count q = 0 := by
  have hgen : ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
      {blocked readyOut : List (BackSlotKey × SymTy)}, BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      t = .leaf u → (∀ p ∈ extEdge, p ∈ blocked) → (∀ p ∈ extEdge, p ∈ nt.flatten) → ∀ q ∈ readyOut, ot.flatten.count q = 0 := by
    intro t remSelf nt ot blocked readyOut hu; induction hu with
    | nil => intro _ _ _ _ hq; cases hq
    | empty_blocked => intro _ hsub _ _ _; cases extEdge with | nil => exact absurd rfl hne | cons p _ => exact absurd (hsub p (.head _)) (by simp)
    | mono_ready hs _ ih => exact fun ht hsub hcnt q hq => ih ht hsub hcnt q (hs q hq)
    | append _ _ ih1 ih2 => exact fun ht hsub hcnt q hq => (List.mem_append.mp hq).elim (ih1 ht hsub hcnt q) (ih2 ht hsub hcnt q)
    | leaf hd => intro _ hsub hcnt _ _; cases extEdge with | nil => exact absurd rfl hne | cons p _ => exact absurd (hcnt p (.head _)) (hd p (hsub p (.head _)))
    | preWrapFalse _ _ _ | preWrapTrue _ _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _ | postWrapTrue _ _
    | scopedPreWrap _ _ | compose_left _ _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _ _ _
    | seq_left _ _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ _ _ => intro ht; cases ht
  exact hgen hu rfl hsub hcnt

omit [LLBCBaseGS GF] in
theorem compose_split_unique
    {remSelf s₁ edge₁ s₂ edge₂ s₁' edge₁' s₂' edge₂' : List (BackSlotKey × SymTy)}
    {nt₁ nt₂ ot₁ ot₂ : BackKeyTree}
    (hrem : ∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q)
    (hs1 : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q) (hs2 : ∀ q, edge₁.count q + s₂.count q ≤ ot₂.flatten.count q)
    (hn1 : ∀ q, s₁.count q + edge₁.count q ≤ nt₁.flatten.count q) (hn2 : ∀ q, s₂.count q + edge₂.count q ≤ nt₂.flatten.count q)
    (_hni2 : ∀ p ∈ s₁ ++ edge₁, p ∉ nt₂.flatten) (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten) (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten)
    (hrem' : ∀ q, remSelf.count q = s₁'.count q + edge₁'.count q + s₂'.count q + edge₂'.count q)
    (hs1' : ∀ q, edge₂'.count q + s₁'.count q ≤ ot₁.flatten.count q) (hs2' : ∀ q, edge₁'.count q + s₂'.count q ≤ ot₂.flatten.count q)
    (hni2' : ∀ p ∈ s₁' ++ edge₁', p ∉ nt₂.flatten) (hni1' : ∀ p ∈ s₂' ++ edge₂', p ∉ nt₁.flatten) (q : BackSlotKey × SymTy) :
    s₁'.count q = s₁.count q ∧ edge₁'.count q = edge₁.count q ∧ s₂'.count q = s₂.count q ∧ edge₂'.count q = edge₂.count q := by
  have hr := hrem q; have hr' := hrem' q; have hs1q := hs1 q; have hs2q := hs2 q
  have hn1q := hn1 q; have hn2q := hn2 q; have hs1q' := hs1' q; have hs2q' := hs2' q
  by_cases hnt1 : q ∈ nt₁.flatten
  · have hm2 : s₂.count q = 0 ∧ edge₂.count q = 0 := ⟨List.count_eq_zero.mpr fun h => hni1 q (List.mem_append_left _ h) hnt1, List.count_eq_zero.mpr fun h => hni1 q (List.mem_append_right _ h) hnt1⟩
    have hm2' : s₂'.count q = 0 ∧ edge₂'.count q = 0 := ⟨List.count_eq_zero.mpr fun h => hni1' q (List.mem_append_left _ h) hnt1, List.count_eq_zero.mpr fun h => hni1' q (List.mem_append_right _ h) hnt1⟩
    by_cases hot1 : q ∈ ot₁.flatten
    · have hot2 : ot₂.flatten.count q = 0 := List.count_eq_zero.mpr (ho12 q hot1); omega
    · have hot1z : ot₁.flatten.count q = 0 := List.count_eq_zero.mpr hot1; omega
  · have hnt1z : nt₁.flatten.count q = 0 := List.count_eq_zero.mpr hnt1
    by_cases hnt2 : q ∈ nt₂.flatten
    · have hm1' : s₁'.count q = 0 ∧ edge₁'.count q = 0 := ⟨List.count_eq_zero.mpr fun h => hni2' q (List.mem_append_left _ h) hnt2, List.count_eq_zero.mpr fun h => hni2' q (List.mem_append_right _ h) hnt2⟩
      by_cases hot1 : q ∈ ot₁.flatten
      · have hot2 : ot₂.flatten.count q = 0 := List.count_eq_zero.mpr (ho12 q hot1); omega
      · have hot1z : ot₁.flatten.count q = 0 := List.count_eq_zero.mpr hot1; omega
    · have hnt2z : nt₂.flatten.count q = 0 := List.count_eq_zero.mpr hnt2; omega

omit [LLBCBaseGS GF] in
theorem seq_split_unique
    {remSelf s₁ edge₂ s₂ s₁' edge₂' s₂' : List (BackSlotKey × SymTy)} {nt₁ nt₂ ot₁ ot₂ : BackKeyTree}
    (hrem : ∀ q, remSelf.count q = s₁.count q + edge₂.count q + s₂.count q)
    (hs1 : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q) (hs2 : ∀ q, s₂.count q ≤ ot₂.flatten.count q)
    (hn1 : ∀ q, s₁.count q ≤ nt₁.flatten.count q) (hn2 : ∀ q, edge₂.count q + s₂.count q ≤ nt₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁, p ∉ nt₂.flatten) (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten) (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten)
    (hrem' : ∀ q, remSelf.count q = s₁'.count q + edge₂'.count q + s₂'.count q)
    (hs1' : ∀ q, edge₂'.count q + s₁'.count q ≤ ot₁.flatten.count q) (hs2' : ∀ q, s₂'.count q ≤ ot₂.flatten.count q)
    (hni2' : ∀ p ∈ s₁', p ∉ nt₂.flatten) (hni1' : ∀ p ∈ s₂' ++ edge₂', p ∉ nt₁.flatten) (q : BackSlotKey × SymTy) :
    s₁'.count q = s₁.count q ∧ edge₂'.count q = edge₂.count q ∧ s₂'.count q = s₂.count q :=
  let h := compose_split_unique
    (remSelf := remSelf) (s₁ := s₁) (edge₁ := []) (s₂ := s₂) (edge₂ := edge₂) (s₁' := s₁') (edge₁' := []) (s₂' := s₂') (edge₂' := edge₂')
    (nt₁ := nt₁) (nt₂ := nt₂) (ot₁ := ot₁) (ot₂ := ot₂)
    (fun q => by have := hrem q; simp; omega) hs1 (fun q => by simpa using hs2 q) (fun q => by simpa using hn1 q) (fun q => by have := hn2 q; omega)
    (fun p hp => hni2 p (by simpa using hp)) hni1 ho12 (fun q => by have := hrem' q; simp; omega) hs1' (fun q => by simpa using hs2' q)
    (fun p hp => hni2' p (by simpa using hp)) hni1' q
  ⟨h.1, h.2.2.2, h.2.2.1⟩


end BackTreeSemantics

end InterpAbsBackAndDag

end Aeneas.IrisWP
