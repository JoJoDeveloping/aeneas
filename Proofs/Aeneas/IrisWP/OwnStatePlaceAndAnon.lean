/-
  Wave-3B Detached Anon Physical Memory, Shared-Loan Sidecars, Call Shared-Wand Bag,
  & Extended Root-Loan Injectivity (`Aeneas.IrisWP.OwnStatePlaceAndAnon`).

  Zero-rebuild companion imported by `OwnStateLedger.lean` (re-exporting `OwnStatePlaceHole`,
  with 0 edits to any of the 14 locked `M47` upstream `.olean`s):
  - **Sections 1–2** *(via `OwnStatePlaceHole`)*: `LUpd1Steps`, `SymTyAppCompat`,
      `OwnLocalHole_focus_acc`, `OwnValNoAddr_hole_acc`, `OwnAnonPolySlot_borrowMut_extract`.
  - **Section 3**: `OwnAnonPolySlot` & `OwnAnonPolyVals` (detached `ownValNoAddrAppOpt` ownership
      for `Ω.anons` via `anonApp? : LLBC.Unnamed → Option TyApp`).
  - **Section 4**:
      - **4a**: `LocalShrSidecar` (1-to-1 with `LocalShrLoanLedger`: persistent `haddr`, `t_app`,
          `hdf_compound`, `unshareApp` resolving `M48` Gaps 3a–3c).
      - **4b**: `AbsBorrowMutPlain` & `AbsShrSidecar` (1-to-1 with `AbsShrLoanLedger`, resolving Gap 4).
      - **4c**: `CallShrWandsBag` & `SubpinShrParkEntry` (decoupling `(Γ_symB, F_abs, shrReqs)` from
          unwrapped `InterpAbsShrDag` `(Γ_symB_free, F_abs_free, fun _ => [])`, resolving `M54` & `M49b`).
      - **4d**: `FullRootLoanMapInj` (`AbsHostedLoanShrPA` + `ExtMutInState`).
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 3: `OwnAnonPolySlot` & `OwnAnonPolyVals` (`Ω.anons`) -/

section OwnAnonPolyValsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem pa_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup m
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem)
    · cases heq; exact hm
    · split at hmem
      · cases hmem
      · exact hmem

private theorem pa_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v)
  have hnd_m := cntExtTreeMap_toList_nodup m
  have hnotin : (k, v) ∉ m.toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; intro h; cases h
  have hnd2 : ((k, v) :: m.toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_m⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr hk'
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; rw [hnone] at hmem; cases hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; exact hmem

private theorem pa_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v_new)
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v_new) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v_new) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'
      exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]
        simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem
        exact hmem

/-- `TyApp`-generalized `ownValNoAddrOpt`: `emp` on `.bot` and `(evalTyAppPreds κ t).ownNoAddr γt v`
    otherwise. Reduces definitionally to `ownValNoAddrOpt` when `t = TyApp.ofPoly κ pty`. -/
noncomputable def ownValNoAddrAppOpt {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (t : TyApp) (v : LLBCVal) : IProp GF :=
  match v with
  | .bot => iprop(emp)
  | _ => (evalTyAppPreds κ t).ownNoAddr γt v

@[simp] theorem ownValNoAddrAppOpt_bot {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (t : TyApp) :
    ownValNoAddrAppOpt κ γt t .bot = iprop(emp) := rfl

theorem ownValNoAddrAppOpt_ne_bot {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (t : TyApp) {v : LLBCVal} (hne : v ≠ .bot) :
    ownValNoAddrAppOpt κ γt t v = (evalTyAppPreds κ t).ownNoAddr γt v := by
  cases v <;> first | exact absurd rfl hne | rfl

theorem ownValNoAddrAppOpt_ofPoly {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (pty : PolyTyId) (v : LLBCVal) :
    ownValNoAddrAppOpt κ γt (TyApp.ofPoly κ pty) v = ownValNoAddrOpt κ γt pty v := by
  cases v <;> rfl

/-- Detached physical ownership for a single evacuated anonymous slot `u ↦ v_sym` in `Ω.anons`,
    typed by `anonApp? u : Option TyApp` and `SymTyAppCompat`. -/
noncomputable def OwnAnonPolySlot (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (u : LLBC.Unnamed) (_v_sym : SymVal) : IProp GF :=
  match anonTy? u, anonApp? u with
  | some τ_u, some t_u =>
    iprop(⌜SymTyAppCompat env τ_u t_u⌝ ∗
      ownValNoAddrAppOpt env.hκ.toInstCtx γt t_u (llbcAnon u))
  | _, _ => iprop(⌜False⌝)

theorem OwnAnonPolySlot_eq (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    (llbcAnon : LLBC.Unnamed → LLBCVal) {u : LLBC.Unnamed} {τ_u : SymTy} {t_u : TyApp}
    (hτ : anonTy? u = some τ_u) (ht : anonApp? u = some t_u) (v_sym : SymVal) :
    OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym =
      iprop(⌜SymTyAppCompat env τ_u t_u⌝ ∗
        ownValNoAddrAppOpt env.hκ.toInstCtx γt t_u (llbcAnon u)) := by
  simp [OwnAnonPolySlot, hτ, ht]

theorem OwnAnonPolySlot_congr_llbc (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal} {u : LLBC.Unnamed} (v_sym : SymVal)
    (heq : llbcAnon₁ u = llbcAnon₂ u) :
    OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon₁ u v_sym =
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon₂ u v_sym := by
  simp only [OwnAnonPolySlot, heq]

theorem OwnAnonPolySlot_congr_ctx (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy}
    {anonApp₁? anonApp₂? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal} (u : LLBC.Unnamed) (v_sym : SymVal)
    (hτ : anonTy₁? u = anonTy₂? u) (ht : anonApp₁? u = anonApp₂? u)
    (hl : llbcAnon₁ u = llbcAnon₂ u) :
    OwnAnonPolySlot env γt anonTy₁? anonApp₁? llbcAnon₁ u v_sym =
      OwnAnonPolySlot env γt anonTy₂? anonApp₂? llbcAnon₂ u v_sym := by
  simp only [OwnAnonPolySlot, hτ, ht, hl]

/-- Whole-state detached physical ownership for all anonymous slots in `Ω.anons`. -/
noncomputable def OwnAnonPolyVals (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) : IProp GF :=
  iprop([∗list] p ∈ Ω.anons.toList, OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon p.1 p.2)

theorem OwnAnonPolyVals_empty (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon SymState.empty ⊣⊢@{IProp GF} emp := by
  unfold OwnAnonPolyVals SymState.empty
  rw [cntExtTreeMap_empty_toList]; exact BigSepL.bigSepL_nil

theorem OwnAnonPolyVals_congr_llbc (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal} (Ω : SymState)
    (hl : ∀ u v, Ω.getAnon? u = some v → llbcAnon₁ u = llbcAnon₂ u) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon₁ Ω ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon₂ Ω := by
  unfold OwnAnonPolyVals
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · rw [OwnAnonPolySlot_congr_llbc env γt anonTy? anonApp? v (hl u v hu)]
  · rw [OwnAnonPolySlot_congr_llbc env γt anonTy? anonApp? v (hl u v hu).symm]

theorem OwnAnonPolyVals_congr_ctx (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy}
    {anonApp₁? anonApp₂? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal} (Ω : SymState)
    (hτ : ∀ u v, Ω.getAnon? u = some v → anonTy₁? u = anonTy₂? u)
    (ht : ∀ u v, Ω.getAnon? u = some v → anonApp₁? u = anonApp₂? u)
    (hl : ∀ u v, Ω.getAnon? u = some v → llbcAnon₁ u = llbcAnon₂ u) :
    OwnAnonPolyVals env γt anonTy₁? anonApp₁? llbcAnon₁ Ω ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy₂? anonApp₂? llbcAnon₂ Ω := by
  unfold OwnAnonPolyVals
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · rw [OwnAnonPolySlot_congr_ctx env γt u v (hτ u v hu) (ht u v hu) (hl u v hu)]
  · rw [OwnAnonPolySlot_congr_ctx env γt u v (hτ u v hu).symm (ht u v hu).symm (hl u v hu).symm]

theorem OwnAnonPolyVals_insert_fresh (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    {u : LLBC.Unnamed} (v_sym : SymVal) (hnone : Ω.getAnon? u = none) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.setAnon u v_sym) ⊣⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym ∗
        OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  unfold OwnAnonPolyVals
  exact (BigSepL.bigSepL_perm (pa_extTreeMap_insert_none_perm Ω.anons v_sym hnone)).trans
    BigSepL.bigSepL_cons

theorem OwnAnonPolyVals_extract (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊣⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym ∗
        OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) := by
  unfold OwnAnonPolyVals
  exact (BigSepL.bigSepL_perm (pa_extTreeMap_erase_cons_perm Ω.anons hsome)).trans
    BigSepL.bigSepL_cons

theorem OwnAnonPolyVals_erase (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) := by
  iintro H
  icases (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).mp $$ H with ⟨_, H'⟩
  iexact H'

theorem OwnAnonPolyVals_eraseAll (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon { Ω with anons := ∅ } := by
  unfold OwnAnonPolyVals
  rw [cntExtTreeMap_empty_toList]
  iintro _
  iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
  itrivial

private theorem erased_anons_poly_congr_llbc (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (u : LLBC.Unnamed) (v_llbc' : LLBCVal) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp?
        (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.eraseAnon u) := by
  unfold OwnAnonPolyVals; apply BigSepL.bigSepL_mono; intro _ ⟨w, v⟩ hmem
  have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  dsimp only [SymState.eraseAnon] at hmem'; rw [Std.ExtTreeMap.getElem?_erase] at hmem'
  by_cases hwu : w = u
  · subst hwu; simp at hmem'
  · rw [OwnAnonPolySlot_congr_llbc env γt anonTy? anonApp?
      (llbcAnon₂ := fun z => if z = u then v_llbc' else llbcAnon z) v (by simp [hwu])]

theorem OwnAnonPolyVals_update (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym ∗
      (∀ (v' : SymVal) (v_llbc' : LLBCVal),
        OwnAnonPolySlot env γt anonTy? anonApp? (fun w => if w = u then v_llbc' else llbcAnon w) u v' -∗
        OwnAnonPolyVals env γt anonTy? anonApp?
          (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.setAnon u v')) := by
  refine (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).1.trans ?_
  iintro ⟨Hu, Hrest⟩
  isplitl [Hu]; · iexact Hu
  iintro %v' %v_llbc' Hu'
  ihave Hrest' := erased_anons_poly_congr_llbc env γt anonTy? anonApp? llbcAnon Ω u v_llbc' $$ Hrest
  unfold OwnAnonPolyVals; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
  have hperm := pa_extTreeMap_insert_some_perm Ω.anons v' hsome
  iapply (BigSepL.bigSepL_perm hperm).mpr
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  iframe Hu' Hrest'

theorem OwnAnonPolyVals_substLoan (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  unfold OwnAnonPolyVals; simp only [SymState.substLoan]
  refine (BigSepL.bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old))).trans ?_
  rw [BigSepL.bigSepL_map]
  exact BIBase.BiEntails.rfl

theorem OwnAnonPolyVals_substSymB (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (σ_new σ_old : SymId) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.substSymB σ_new σ_old) ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  unfold OwnAnonPolyVals; simp only [SymState.substSymB]
  refine (BigSepL.bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old))).trans ?_
  rw [BigSepL.bigSepL_map]
  exact BIBase.BiEntails.rfl

theorem OwnAnonPolyVals_absPerm (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) {Ω₁ Ω₂ : SymState} (han : Ω₁.anons = Ω₂.anons) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω₁ =
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω₂ := by
  unfold OwnAnonPolyVals; rw [han]

/-- Joint 1-hole focus/update across `OwnAnonSlots` and `OwnAnonPolyVals` for any `.anonHole u C`
    with `C.insideLoanShr = false`, `SymCtxTraversesSized env C τ_u`, and `llbcAnon u ≠ .bot`. -/
theorem OwnAnonPolyVals_focus_hole_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {C : SymValCtx} {v_sym v_hole : SymVal}
    (hsome : Ω.getAnon? u = some v_sym) (hplug : v_sym = C.plug v_hole)
    (hns : C.insideLoanShr = false)
    (hsz : ∀ τ_u, anonTy? u = some τ_u → SymCtxTraversesSized env C τ_u)
    (hnbot : llbcAnon u ≠ .bot) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ∗
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      ∃ (τ_u τ_sub : SymTy) (t_u t' : TyApp) (p? : Option MrPlace) (v_sub : LLBCVal),
        ⌜anonTy? u = some τ_u ∧ anonApp? u = some t_u ∧
          SymTyAppCompat env τ_u t_u ∧
          SymTyAppCompat env τ_sub t'⌝ ∗
        SymCtxOptPlaceTrace env L C τ_u t_u (llbcAnon u) t' p? v_sub ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt ((F_anon u).atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
            (∀ w v_w, (Ω.eraseAnon u).getAnon? w = some v_w →
              (∀ ℓ, v_w.containsLoan ℓ = true → L' ℓ = L ℓ) ∧
              (∀ σ, v_w.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
              (∀ σ, v_w.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
              (∀ σ e, v_w.containsSymB σ = true → Γ_symB.get? σ = some e →
                (∀ ℓ, e.valSym.containsLoan ℓ = true → L' ℓ = L ℓ) ∧
                (∀ σ', e.valSym.containsSym σ' = true → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true) →
                  S'.get? (L' ℓ) = S.get? (L ℓ))) ∧
              (∀ ℓ, (v_w.containsLoanShr ℓ = true ∨ v_w.containsBorrowShrRes ℓ = true) →
                S'.get? (L' ℓ) = S.get? (L ℓ)))⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          ∃ v_llbc' : LLBCVal,
            let llbcAnon' := fun w => if w = u then v_llbc' else llbcAnon w
            let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
            iprop(OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon' (Ω.setAnon u (C.plug v_hole')) ∗
              OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon' (Ω.setAnon u (C.plug v_hole')))) := by
  iintro ⟨Hslots, Hpoly⟩
  icases (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).mp $$ Hslots with
    ⟨Hu_fr, Hslots_er⟩
  icases (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).mp $$ Hpoly with
    ⟨Hu_pl, Hpoly_er⟩
  unfold OwnAnonSlot OwnAnonPolySlot
  cases hτ : anonTy? u with
  | none => iexfalso; iexact Hu_fr
  | some τ_u =>
    cases ht : anonApp? u with
    | none =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro %hf; iexfalso; ipureintro; exact hf
    | some t_u =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro ⟨%hcomp_u, Hna⟩
      irevert Hna; rw [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
      icases (OwnValNoAddr_hole_acc_any env L Γ Γ_symB S γt hns (hsz τ_u hτ) hcomp_u hplug) $$
        [Hna Hu_fr] with ⟨%t', %p?, %τ_sub, %v_sub, %hcomp', #Htr, Ht', Hfrac', Hw_acc⟩
      · iframe Hna Hu_fr
      iexists τ_u, τ_sub, t_u, t', p?, v_sub
      isplitr; · ipureintro; exact ⟨rfl, rfl, hcomp_u, hcomp'⟩
      isplitr; · iexact Htr
      isplitl [Ht']; · iexact Ht'
      isplitl [Hfrac']; · iexact Hfrac'
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %⟨hctx, her_pres⟩ Hu_pl' Hu_fr'
      icases Hw_acc $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl' Hu_fr' with
        ⟨%v_llbc', Hna', Hfrac_out⟩
      iexists v_llbc'
      let llbcAnon' := fun w => if w = u then v_llbc' else llbcAnon w
      let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
      have hslots_congr :
          OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
            OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon' (Ω.eraseAnon u) := by
        unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨w, v_w⟩ hmem
        have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
        dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
        by_cases hwu : w = u
        · subst hwu; simp at hm'
        · have hget_er : (Ω.eraseAnon u).getAnon? w = some v_w := by
            dsimp only [SymState.getAnon?, SymState.eraseAnon]; rw [Std.ExtTreeMap.getElem?_erase]
            exact hm'
          obtain ⟨hL', hΓ', hΓB', hExt', hS'⟩ := her_pres w v_w hget_er
          rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon
            (llbcAnon₂ := llbcAnon') v_w (by simp [llbcAnon', hwu])]
          exact (OwnAnonSlot_congr_ctx env γt llbcAnon' w v_w rfl
            (fun ℓ hl => (hL' ℓ hl).symm) (fun σ hs => (hΓ' σ hs).symm)
            (fun σ hs => (hΓB' σ hs).symm)
            (fun σ e hs hgB => by
              have ⟨h1, h2, h3⟩ := hExt' σ e hs hgB
              exact ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
            (fun ℓ ho => (hS' ℓ ho).symm) (fun p ℓ => by simp [F_anon', hwu])).1
      ihave Hslots_er' := hslots_congr $$ Hslots_er
      have hperm := pa_extTreeMap_insert_some_perm Ω.anons (C.plug v_hole') hsome
      isplitl [Hslots_er' Hfrac_out]
      · unfold OwnAnonSlots; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
        iapply (BigSepL.bigSepL_perm hperm).mpr
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitr [Hslots_er']
        · rw [OwnAnonSlot_eq env L' Γ' Γ_symB' S' γt F_anon' llbcAnon' hτ (C.plug v_hole')]
          simp only [F_anon', llbcAnon', ↓reduceIte]
          iexact Hfrac_out
        · iexact Hslots_er'
      · ihave Hpoly_er' := erased_anons_poly_congr_llbc env γt anonTy? anonApp? llbcAnon Ω u v_llbc' $$ Hpoly_er
        unfold OwnAnonPolyVals; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
        iapply (BigSepL.bigSepL_perm hperm).mpr
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitr [Hpoly_er']
        · rw [OwnAnonPolySlot_eq env γt llbcAnon' hτ ht (C.plug v_hole')]
          isplitr; · ipureintro; exact hcomp_u
          simp only [llbcAnon', ↓reduceIte]
          cases v_llbc' with
          | bot => dsimp only [ownValNoAddrAppOpt]; itrivial
          | _ => dsimp only [ownValNoAddrAppOpt]; iexact Hna'
        · iexact Hpoly_er'

private theorem ovs_ownValLoanFrac_borrowMut_not_bot
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (ℓ : LLBC.Loan) (v_hole : SymVal)
    (τ : SymTy) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_hole) τ .bot ⊢@{IProp GF} ⌜False⌝ := by
  have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ v_hole ≠ .bot t ∧ SymVal.borrowMut ℓ v_hole ≠ .loanMut ℓ' t ∧
      SymVal.borrowMut ℓ v_hole ≠ .ignored t ∧ SymVal.borrowMut ℓ v_hole ≠ .sym σ t ∧
      SymVal.borrowMut ℓ v_hole ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_hole ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ v_hole) .bot hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | ref _ innerTy rk =>
    cases rk with
    | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
    | Mut =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      split
      · cases _ : env.resolveSem? innerTy with
        | none => exact BI.pure_elim' False.elim
        | some I => iintro ⟨%ℓ_w, %p', %v_in, %h_eq, _⟩; ipureintro; cases h_eq
      · exact BI.pure_elim' False.elim
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]

/-- Extract `(L ℓ ↦addr p_bor) ∗ ownPlace ... p_bor v_in` from an `.anonHole u .hole` storing
    `SymVal.borrowMut ℓ v_hole` (discharging `llbcAnon u ≠ .bot` automatically). -/
theorem OwnAnonPolyVals_borrowMut_extract (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {v_hole : SymVal}
    (hsome : Ω.getAnon? u = some (.borrowMut ℓ v_hole))
    (hsz : ∀ τ_u, anonTy? u = some τ_u → SymCtxTraversesSized env (.borrowMut ℓ .hole) τ_u) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ∗
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      ∃ (τ_u innerTy : SymTy) (t_u t_in : TyApp) (p_bor : MrPlace) (v_in : LLBCVal),
        ⌜anonTy? u = some τ_u ∧ anonApp? u = some t_u ∧
          SymTyAppCompat env τ_u t_u ∧
          SymTyAppCompat env innerTy t_in ∧
          llbcAnon u = .borrowMut (L ℓ) v_in ∧
          isUnsizedTarget env innerTy = false⌝ ∗
        ((L ℓ) ↦addr p_bor) ∗
        (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_bor v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u).atInner v_hole innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (v_hole' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ w v_w, (Ω.eraseAnon u).getAnon? w = some v_w →
              (∀ ℓ', v_w.containsLoan ℓ' = true → L' ℓ' = L ℓ') ∧
              (∀ σ, v_w.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
              (∀ σ, v_w.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
              (∀ σ e, v_w.containsSymB σ = true → Γ_symB.get? σ = some e →
                (∀ ℓ', e.valSym.containsLoan ℓ' = true → L' ℓ' = L ℓ') ∧
                (∀ σ', e.valSym.containsSym σ' = true → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ', (e.valSym.containsLoanShr ℓ' = true ∨ e.valSym.containsBorrowShrRes ℓ' = true) →
                  S'.get? (L' ℓ') = S.get? (L ℓ'))) ∧
              (∀ ℓ', (v_w.containsLoanShr ℓ' = true ∨ v_w.containsBorrowShrRes ℓ' = true) →
                S'.get? (L' ℓ') = S.get? (L ℓ')))⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_bor v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' v_hole' innerTy v_in' -∗
          let llbcAnon' := fun w => if w = u then LLBCVal.borrowMut (L ℓ) v_in' else llbcAnon w
          let F_anon' := fun w => if w = u then (F_anon u).plugCtx (.borrowMut ℓ .hole) F_in' else F_anon w
          iprop(OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon' (Ω.setAnon u (.borrowMut ℓ v_hole')) ∗
            OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon' (Ω.setAnon u (.borrowMut ℓ v_hole')))) := by
  iintro ⟨Hslots, Hpoly⟩
  icases (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).mp $$ Hslots with
    ⟨Hu_fr, Hslots_er⟩
  icases (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).mp $$ Hpoly with
    ⟨Hu_pl, Hpoly_er⟩
  unfold OwnAnonSlot OwnAnonPolySlot
  cases hτ : anonTy? u with
  | none => iexfalso; iexact Hu_fr
  | some τ_u =>
    cases ht : anonApp? u with
    | none =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro %hf; iexfalso; ipureintro; exact hf
    | some t_u =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro ⟨%hcomp_u, Hna⟩
      by_cases hbot : llbcAnon u = .bot
      · iexfalso
        irevert Hu_fr; rw [hbot]
        iapply ovs_ownValLoanFrac_borrowMut_not_bot
      · irevert Hna; rw [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt t_u hbot]; iintro Hna
        icases (OwnAnonPolySlot_borrowMut_extract env L Γ Γ_symB S γt (hsz τ_u hτ) hcomp_u) $$
          [Hna Hu_fr] with ⟨%t_in, %p_bor, %innerTy, %v_in, %⟨hc', hv_eq, huns⟩, #Haddr, Ht', Hfr', Hw⟩
        · iframe Hna Hu_fr
        iexists τ_u, innerTy, t_u, t_in, p_bor, v_in
        isplitr; · ipureintro; exact ⟨rfl, rfl, hcomp_u, hc', hv_eq, huns⟩
        isplitr; · iexact Haddr
        isplitl [Ht']; · iexact Ht'
        isplitl [Hfr']; · iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %⟨hL', her_pres⟩ Hu_pl' Hu_fr'
        ihave ⟨Hna_out, Hfr_out⟩ := Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hL' Hu_pl' Hu_fr'
        let llbcAnon' := fun w => if w = u then LLBCVal.borrowMut (L ℓ) v_in' else llbcAnon w
        let F_anon' := fun w => if w = u then (F_anon u).plugCtx (.borrowMut ℓ .hole) F_in' else F_anon w
        have hslots_congr :
            OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
              OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon' (Ω.eraseAnon u) := by
          unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨w, v_w⟩ hmem
          have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
          dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
          by_cases hwu : w = u
          · subst hwu; simp at hm'
          · have hget_er : (Ω.eraseAnon u).getAnon? w = some v_w := by
              dsimp only [SymState.getAnon?, SymState.eraseAnon]; rw [Std.ExtTreeMap.getElem?_erase]
              exact hm'
            obtain ⟨hLw, hΓw, hΓBw, hExtw, hSw⟩ := her_pres w v_w hget_er
            rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon
              (llbcAnon₂ := llbcAnon') v_w (by simp [llbcAnon', hwu])]
            exact (OwnAnonSlot_congr_ctx env γt llbcAnon' w v_w rfl
              (fun ℓ' hl => (hLw ℓ' hl).symm) (fun σ hs => (hΓw σ hs).symm)
              (fun σ hs => (hΓBw σ hs).symm)
              (fun σ e hs hgB => by
                have ⟨h1, h2, h3⟩ := hExtw σ e hs hgB
                exact ⟨fun ℓ' h => (h1 ℓ' h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ' h => (h3 ℓ' h).symm⟩)
              (fun ℓ' ho => (hSw ℓ' ho).symm) (fun p ℓ' => by simp [F_anon', hwu])).1
        ihave Hslots_er' := hslots_congr $$ Hslots_er
        have hperm := pa_extTreeMap_insert_some_perm Ω.anons (.borrowMut ℓ v_hole') hsome
        isplitl [Hslots_er' Hfr_out]
        · unfold OwnAnonSlots; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
          iapply (BigSepL.bigSepL_perm hperm).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitr [Hslots_er']
          · rw [OwnAnonSlot_eq env L' Γ' Γ_symB' S' γt F_anon' llbcAnon' hτ (.borrowMut ℓ v_hole')]
            simp only [F_anon', llbcAnon', ↓reduceIte]
            iexact Hfr_out
          · iexact Hslots_er'
        · ihave Hpoly_er' :=
            erased_anons_poly_congr_llbc env γt anonTy? anonApp? llbcAnon Ω u (.borrowMut (L ℓ) v_in') $$
              Hpoly_er
          unfold OwnAnonPolyVals; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
          iapply (BigSepL.bigSepL_perm hperm).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitr [Hpoly_er']
          · rw [OwnAnonPolySlot_eq env γt llbcAnon' hτ ht (.borrowMut ℓ v_hole')]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon', ↓reduceIte, ownValNoAddrAppOpt]
            iexact Hna_out
          · iexact Hpoly_er'

/-- `[P2-1]` Unsized counterpart of `OwnAnonPolyVals_borrowMut_extract` for `.anonHole u .hole`
    storing an unsized `SymVal.borrowMut ℓ v_hole` (e.g. `&mut [T]`): extracts `(ℓ_w ↦addr p_wide)`,
    the native-or-wide array-to-slice coercion witness, `I.ownPlace γt p_wide v_in`, and
    `OwnValLoanFrac ... (F_anon u).atInner v_hole innerTy v_in` (discharging `llbcAnon u ≠ .bot` automatically). -/
theorem OwnAnonPolyVals_borrowMut_unsized_extract (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {v_hole : SymVal}
    {ρ : RegionVar} {innerTy : SymTy} {I : SemTyInterp T GF pc}
    (hsome : Ω.getAnon? u = some (.borrowMut ℓ v_hole))
    (hstrip : ∀ τ_u, anonTy? u = some τ_u → ovsStripPatternsCore τ_u = .ref ρ innerTy .Mut)
    (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ∗
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      ∃ (τ_u : SymTy) (t_u t_in : TyApp) (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (v_in : LLBCVal),
        ⌜anonTy? u = some τ_u ∧ anonApp? u = some t_u ∧
          SymTyAppCompat env τ_u t_u ∧
          SymTyAppCompat env innerTy t_in ∧
          llbcAnon u = .borrowRes ℓ_w⌝ ∗
        (ℓ_w ↦addr p_wide) ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
              (id : AllocId) (off : Offset),
            (L ℓ ↦addr p_thin) ∗
            place_meta T p_thin arrMiniTy id off ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (match v_hole with | .slice _ es => es.length = N | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False) ∧
              (∀ elemMiniTy, I.resolvedTy.ty = .Slice elemMiniTy →
                arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
        I.ownPlace γt p_wide v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u).atInner v_hole innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (v_hole' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ elemTy es, v_hole = .slice elemTy es →
              ∃ elemTy' es', v_hole' = .slice elemTy' es' ∧ es'.length = es.length) ∧
            (((∃ σ ty, v_hole = .sym σ ty) ∨ (∃ σ ty, v_hole = .symB σ ty) ∨ (∃ ty, v_hole = .ignored ty)) →
              (∃ σ' ty', v_hole' = .sym σ' ty') ∨ (∃ σ' ty', v_hole' = .symB σ' ty') ∨
                (∃ ty', v_hole' = .ignored ty')) ∧
            (∀ w v_w, (Ω.eraseAnon u).getAnon? w = some v_w →
              (∀ ℓ', v_w.containsLoan ℓ' = true → L' ℓ' = L ℓ') ∧
              (∀ σ, v_w.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
              (∀ σ, v_w.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
              (∀ σ e, v_w.containsSymB σ = true → Γ_symB.get? σ = some e →
                (∀ ℓ', e.valSym.containsLoan ℓ' = true → L' ℓ' = L ℓ') ∧
                (∀ σ', e.valSym.containsSym σ' = true → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ', (e.valSym.containsLoanShr ℓ' = true ∨ e.valSym.containsBorrowShrRes ℓ' = true) →
                  S'.get? (L' ℓ') = S.get? (L ℓ'))) ∧
              (∀ ℓ', (v_w.containsLoanShr ℓ' = true ∨ v_w.containsBorrowShrRes ℓ' = true) →
                S'.get? (L' ℓ') = S.get? (L ℓ')))⌝ -∗
          I.ownPlace γt p_wide v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' v_hole' innerTy v_in' -∗
          let llbcAnon' := fun w => if w = u then LLBCVal.borrowRes ℓ_w else llbcAnon w
          let F_anon' := fun w => if w = u then (F_anon u).plugCtx (.borrowMut ℓ .hole) F_in' else F_anon w
          iprop(OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon' (Ω.setAnon u (.borrowMut ℓ v_hole')) ∗
            OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon' (Ω.setAnon u (.borrowMut ℓ v_hole')))) := by
  iintro ⟨Hslots, Hpoly⟩
  icases (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).mp $$ Hslots with
    ⟨Hu_fr, Hslots_er⟩
  icases (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).mp $$ Hpoly with
    ⟨Hu_pl, Hpoly_er⟩
  unfold OwnAnonSlot OwnAnonPolySlot
  cases hτ : anonTy? u with
  | none => iexfalso; iexact Hu_fr
  | some τ_u =>
    cases ht : anonApp? u with
    | none =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro %hf; iexfalso; ipureintro; exact hf
    | some t_u =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro ⟨%hcomp_u, Hna⟩
      by_cases hbot : llbcAnon u = .bot
      · iexfalso; irevert Hu_fr; rw [hbot]; iapply ovs_ownValLoanFrac_borrowMut_not_bot
      · irevert Hna; rw [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt t_u hbot]; iintro Hna
        icases (OwnAnonPolySlot_borrowMut_unsized_extract env L Γ Γ_symB S γt
          (hstrip τ_u hτ) hsem hunsized hcomp_u) $$ [Hna Hu_fr] with
          ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc', hv_eq⟩, #Haddr, Hdisj, Hpl', Hfr', Hw⟩
        · iframe Hna Hu_fr
        iexists τ_u, t_u, t_in, ℓ_w, p_wide, v_in
        isplitr; · { ipureintro; exact ⟨rfl, rfl, hcomp_u, hc', hv_eq⟩ }
        isplitr; · { iexact Haddr }
        isplitl [Hdisj]
        · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_t, #Hpm, %⟨h1, h2, h3, h4, h5⟩⟩⟩
          · ileft; ipureintro; exact heq
          · iright; iexists p_thin, N, arrMiniTy, id, off
            isplitr; · { iexact Ha_t }; isplitr; · { iexact Hpm }
            ipureintro; exact ⟨h1, h2, h3, by cases v_hole <;> exact h4, h5⟩
        isplitl [Hpl']; · { iexact Hpl' }
        isplitl [Hfr']; · iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %⟨hL', hsl, hsy, her_pres⟩ Hu_pl' Hu_fr'
        have hpres_u := And.intro hL' (And.intro hsl hsy)
        ihave ⟨Hna_out, Hfr_out⟩ := Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres_u Hu_pl' Hu_fr'
        let llbcAnon' := fun w => if w = u then LLBCVal.borrowRes ℓ_w else llbcAnon w
        let F_anon' := fun w => if w = u then (F_anon u).plugCtx (.borrowMut ℓ .hole) F_in' else F_anon w
        have hslots_congr :
            OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
              OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon' (Ω.eraseAnon u) := by
          unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨w, v_w⟩ hmem
          have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
          dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
          by_cases hwu : w = u
          · subst hwu; simp at hm'
          · have hget_er : (Ω.eraseAnon u).getAnon? w = some v_w := by
              dsimp only [SymState.getAnon?, SymState.eraseAnon]; rw [Std.ExtTreeMap.getElem?_erase]; exact hm'
            obtain ⟨hLw, hΓw, hΓBw, hExtw, hSw⟩ := her_pres w v_w hget_er
            rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon
              (llbcAnon₂ := llbcAnon') v_w (by simp [llbcAnon', hwu])]
            exact (OwnAnonSlot_congr_ctx env γt llbcAnon' w v_w rfl
              (fun ℓ' hl => (hLw ℓ' hl).symm) (fun σ hs => (hΓw σ hs).symm)
              (fun σ hs => (hΓBw σ hs).symm)
              (fun σ e hs hgB => by
                have ⟨h1, h2, h3⟩ := hExtw σ e hs hgB
                exact ⟨fun ℓ' h => (h1 ℓ' h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ' h => (h3 ℓ' h).symm⟩)
              (fun ℓ' ho => (hSw ℓ' ho).symm) (fun p ℓ' => by simp [F_anon', hwu])).1
        ihave Hslots_er' := hslots_congr $$ Hslots_er
        have hperm := pa_extTreeMap_insert_some_perm Ω.anons (.borrowMut ℓ v_hole') hsome
        isplitl [Hslots_er' Hfr_out]
        · unfold OwnAnonSlots; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
          iapply (BigSepL.bigSepL_perm hperm).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitr [Hslots_er']
          · rw [OwnAnonSlot_eq env L' Γ' Γ_symB' S' γt F_anon' llbcAnon' hτ (.borrowMut ℓ v_hole')]
            simp only [F_anon', llbcAnon', ↓reduceIte]; iexact Hfr_out
          · iexact Hslots_er'
        · ihave Hpoly_er' :=
            erased_anons_poly_congr_llbc env γt anonTy? anonApp? llbcAnon Ω u (.borrowRes ℓ_w) $$ Hpoly_er
          unfold OwnAnonPolyVals; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
          iapply (BigSepL.bigSepL_perm hperm).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitr [Hpoly_er']
          · rw [OwnAnonPolySlot_eq env γt llbcAnon' hτ ht (.borrowMut ℓ v_hole')]
            isplitr; · { ipureintro; exact hcomp_u }
            simp only [llbcAnon', ↓reduceIte, ownValNoAddrAppOpt]; iexact Hna_out
          · iexact Hpoly_er'

end OwnAnonPolyValsSection

/-! ## Section 4: `LocalShrSidecar`, `AbsShrSidecar`, `CallShrWandsBag`, & `FullRootLoanMapInj` -/

/-! ### 4a. `LocalShrSidecar` (1-to-1 with `LocalShrLoanLedger`) -/

section LocalShrSidecarSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Context-independent sidecar entry accompanying each `LocalShrLoanLedgerEntry`:
    carries the persistent `haddr` witness (fixing Gap 3a for `anonHole`), `t_app` +
    `SymTyAppCompat` (fixing Gap 3b), `hdf_compound` (`ownsSnap = false → isDeepFreezeVal`,
    fixing Gap 3c), and `unshareApp` returning `ownPlace` at `(t_app, place)` and `ownSnapRel`. -/
structure LocalShrSidecarEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) : Type 2 where
  ℓ_root       : LLBC.Loan
  ℓ_phys       : LLBC.Loan
  place        : MrPlace
  τ_snap       : SymTy
  t_app        : TyApp
  snap         : SymVal
  F_snap       : BorShrFracMap
  pin          : ShrLoanPinEntry T GF Eff pc
  ownSnapRel   : LLBCVal → IProp GF
  hcompat      : SymTyAppCompat env τ_snap t_app
  haddr        : ⊢@{IProp GF} (ℓ_phys ↦addr place)
  hdf_compound : pin.ownsSnap = false → pin.valLlbc.isDeepFreezeVal = true
  unshareApp   :
    ∀ (E F_na : CoPset), ⌜↑syncN ⊆ E⌝ -∗
      pin.tokOf γt 1 ℓ_phys -∗ (ℓ_phys ↦addr place) -∗ NaPool γt F_na -∗
        |={E}[∅]▷=>^[if pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx t_app pin.valLlbc 64]
        |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' pin.valLlbc⌝ ∗
          (evalTyAppPreds env.hκ.toInstCtx t_app).ownPlace γt place v' ∗
          (if pin.ownsSnap then ownSnapRel v' else emp) ∗
          NaPool γt F_na

/-- Sidecar list of `LocalShrSidecarEntry`s stored in `CharonStateWit`. -/
structure LocalShrSidecar (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) : Type 2 where
  entries   : List (LocalShrSidecarEntry T GF Eff pc env γt)
  nodupRoot : (entries.map (·.ℓ_root)).Nodup

namespace LocalShrSidecar

def empty (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := []
  nodupRoot := .nil

def Covers {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (side : LocalShrSidecar T GF Eff pc env γt)
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms) : Prop :=
  ∀ e ∈ ledger.entries, ∃ s ∈ side.entries,
    s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧ s.place = e.place ∧
    s.τ_snap = e.τ_snap ∧ s.snap = e.snap ∧ s.F_snap = e.F_snap ∧
    s.pin = e.pin ∧ (∀ v, s.ownSnapRel v = e.ownSnapRel v)

theorem Covers.empty {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt SymState.empty F_loc F_anon F_abs complSyms}
    (hnil : ledger.entries = []) :
    (empty env γt).Covers ledger := fun _ he => by rw [hnil] at he; cases he

theorem Covers.lookup {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    (hcov : side.Covers ledger) {e} (he : e ∈ ledger.entries) :
    ∃ s ∈ side.entries,
      s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧ s.place = e.place ∧
      s.τ_snap = e.τ_snap ∧ s.snap = e.snap ∧ s.F_snap = e.F_snap ∧
      s.pin = e.pin ∧ (∀ v, s.ownSnapRel v = e.ownSnapRel v) :=
  hcov e he

def insert {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : LocalShrSidecar T GF Eff pc env γt) (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (hfresh : ∀ s' ∈ side.entries, s'.ℓ_root ≠ s.ℓ_root) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := s :: side.entries
  nodupRoot := List.nodup_cons.mpr ⟨fun hm => by
    obtain ⟨s', hs', heq⟩ := List.mem_map.mp hm; exact hfresh s' hs' heq, side.nodupRoot⟩

def eraseRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : LocalShrSidecar T GF Eff pc env γt) (ℓ_root : LLBC.Loan) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.filter (fun s => s.ℓ_root != ℓ_root)
  nodupRoot := by
    have hsub : (side.entries.filter (fun s => s.ℓ_root != ℓ_root)).Sublist side.entries :=
      List.filter_sublist
    exact side.nodupRoot.sublist (hsub.map _)

theorem Covers.insert {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    (hcov : side.Covers ledger) (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (hfresh : ∀ s' ∈ side.entries, s'.ℓ_root ≠ s.ℓ_root)
    (hmap : ∀ e' ∈ ledger'.entries,
      (s.ℓ_root = e'.ℓ_root ∧ s.ℓ_phys = e'.ℓ_phys ∧ s.place = e'.place ∧
        s.τ_snap = e'.τ_snap ∧ s.snap = e'.snap ∧ s.F_snap = e'.F_snap ∧
        s.pin = e'.pin ∧ (∀ v, s.ownSnapRel v = e'.ownSnapRel v)) ∨
      ∃ e ∈ ledger.entries,
        e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
        e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
        e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    (side.insert s hfresh).Covers ledger' := by
  intro e' he'
  rcases hmap e' he' with hs | ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact ⟨s, .head _, hs⟩
  · obtain ⟨s', hs', a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov e he
    exact ⟨s', List.mem_cons_of_mem s hs', a1.trans h1, a2.trans h2, a3.trans h3,
      a4.trans h4, a5.trans h5, a6.trans h6, a7.trans h7, fun v => (a8 v).trans (h8 v)⟩

theorem Covers.eraseRoot {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    (hcov : side.Covers ledger) (ℓ_root : LLBC.Loan)
    (hmap : ∀ e' ∈ ledger'.entries, e'.ℓ_root ≠ ℓ_root ∧ ∃ e ∈ ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
      e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
      e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    (side.eraseRoot ℓ_root).Covers ledger' := by
  intro e' he'
  obtain ⟨hne, e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'
  obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov e he
  refine ⟨s, List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr (by rw [a1, h1]; exact hne)⟩,
    a1.trans h1, a2.trans h2, a3.trans h3, a4.trans h4, a5.trans h5, a6.trans h6,
    a7.trans h7, fun v => (a8 v).trans (h8 v)⟩

/-- `[P2-1]` Rename loan `ℓ_old ↦ ℓ_new` across `side` (`substLoan` when `ℓ_new` is fresh):
    unconditionally updates `snap := s.snap.substLoan ℓ_new ℓ_old` and
    `F_snap := s.F_snap.renameLoan ℓ_new ℓ_old` on every entry (matching `LocalShrLoanLedger_substLoan`
    even when `s.ℓ_root ≠ ℓ_old` has `ℓ_old` nested inside `s.snap`), and conditionally renames
    `ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root`. -/
def retargetRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : LocalShrSidecar T GF Eff pc env γt) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.map fun s =>
    { s with
      ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root
      snap := s.snap.substLoan ℓ_new ℓ_old
      F_snap := s.F_snap.renameLoan ℓ_new ℓ_old }
  nodupRoot := by
    have hnd := side.nodupRoot
    rw [List.map_map]
    have hfn : ((fun x : LocalShrSidecarEntry T GF Eff pc env γt => x.ℓ_root) ∘
        fun (s : LocalShrSidecarEntry T GF Eff pc env γt) =>
          { s with
            ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root
            snap := s.snap.substLoan ℓ_new ℓ_old
            F_snap := s.F_snap.renameLoan ℓ_new ℓ_old }) =
        (fun (s : LocalShrSidecarEntry T GF Eff pc env γt) =>
          if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root) := rfl
    rw [hfn]
    have h : ∀ xs : List (LocalShrSidecarEntry T GF Eff pc env γt),
        (xs.map (·.ℓ_root)).Nodup → (∀ s ∈ xs, s.ℓ_root ≠ ℓ_new) →
        (xs.map (fun s => if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root)).Nodup := by
      intro xs
      induction xs with
      | nil => intro _ _; exact .nil
      | cons s ss ih =>
        intro hnd hfr
        simp only [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨fun hm => ?_, ih hnd.2 (fun s' hs' => hfr s' (.tail _ hs'))⟩
        simp only [List.mem_map] at hm
        rcases hm with ⟨s', hs', hs'eq⟩
        by_cases h1 : s.ℓ_root = ℓ_old <;> by_cases h2 : s'.ℓ_root = ℓ_old
        · exact hnd.1 (List.mem_map.mpr ⟨s', hs', h2.trans h1.symm⟩)
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2] at hs'eq
          exact hfr s' (.tail _ hs') hs'eq
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2] at hs'eq
          exact hfr s (.head _) hs'eq.symm
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2] at hs'eq
          exact hnd.1 (List.mem_map.mpr ⟨s', hs', hs'eq⟩)
    exact h side.entries hnd hfresh

/-- `[P2-1]` `Covers` preservation for `retargetRoot` across `LocalShrLoanLedger_substLoan`
    (covering both `e.ℓ_root = ℓ_old` and `e.ℓ_root ≠ ℓ_old` with `ℓ_old` nested in `e.snap`). -/
theorem Covers.retargetRoot {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    (hcov : side.Covers ledger) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new)
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e'.ℓ_root = (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) ∧
      e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧ e'.τ_snap = e.τ_snap ∧
      e'.snap = e.snap.substLoan ℓ_new ℓ_old ∧ e'.F_snap = e.F_snap.renameLoan ℓ_new ℓ_old ∧
      e'.pin = e.pin ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v)) :
    (side.retargetRoot ℓ_new ℓ_old hfresh).Covers ledger' := by
  intro e' he'
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'
  obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov e he
  refine ⟨{ s with
      ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root
      snap := s.snap.substLoan ℓ_new ℓ_old
      F_snap := s.F_snap.renameLoan ℓ_new ℓ_old },
    List.mem_map_of_mem hs, ?_⟩
  refine ⟨?_, a2.trans h2.symm, a3.trans h3.symm, a4.trans h4.symm, ?_, ?_, a7.trans h7.symm,
    fun v => (a8 v).trans (h8 v).symm⟩
  · dsimp only; rw [a1, h1]
  · dsimp only; rw [a5, h5]
  · dsimp only; rw [a6, h6]

/-- Rename `.symB σ_old ↦ .symB σ_new` unconditionally across every `s.snap` in `side`. -/
def substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : LocalShrSidecar T GF Eff pc env γt) (σ_new σ_old : SymId) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.map fun s => { s with snap := s.snap.substSymB σ_new σ_old }
  nodupRoot := by rw [List.map_map]; exact side.nodupRoot

theorem Covers.substSymB {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    (hcov : side.Covers ledger) (σ_new σ_old : SymId)
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
      e'.τ_snap = e.τ_snap ∧ e'.snap = e.snap.substSymB σ_new σ_old ∧ e'.F_snap = e.F_snap ∧
      e'.pin = e.pin ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v)) :
    (side.substSymB σ_new σ_old).Covers ledger' := by
  intro e' he'
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'
  obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov e he
  refine ⟨{ s with snap := s.snap.substSymB σ_new σ_old }, List.mem_map_of_mem hs,
    a1.trans h1.symm, a2.trans h2.symm, a3.trans h3.symm, a4.trans h4.symm,
    by dsimp only; rw [a5, h5], a6.trans h6.symm, a7.trans h7.symm,
    fun v => (a8 v).trans (h8 v).symm⟩

theorem Covers.transport_ledger {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    (hcov : side.Covers ledger)
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
      e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
      e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    side.Covers ledger' := by
  intro e' he'
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'
  obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov e he
  exact ⟨s, hs, a1.trans h1, a2.trans h2, a3.trans h3, a4.trans h4, a5.trans h5, a6.trans h6,
    a7.trans h7, fun v => (a8 v).trans (h8 v)⟩

/-- Reassemble `1` of `e.pin` when `¬ Ω.containsBorrowShrRes e.ℓ_root` and fire `s.unshareApp`
    (`endShrLoan` on `localHole` / `anonHole`), returning `(t_app).ownPlace γt place v'` and
    `OwnValLoanFrac ... F_snap snap τ_snap v'` (for `ownsSnap = true`) or `ShareRel` `isDeepFreezeVal`! -/
theorem reassemble_unshareApp_of_not_containsBorrowShrRes
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (h1 : s.ℓ_phys = e.ℓ_phys) (h2 : s.place = e.place) (_h3 : s.τ_snap = e.τ_snap)
    (_h4 : s.snap = e.snap) (_h5 : s.F_snap = e.F_snap) (h6 : s.pin = e.pin)
    (h7 : ∀ v, s.ownSnapRel v = e.ownSnapRel v)
    (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.retTok ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64]
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
        (if e.pin.ownsSnap then
           OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
         else iprop(emp)) ∗
        NaPool γt F_na := by
  have hq1 := e.q_ret_eq_one_of_not_containsBorrowShrRes hno
  unfold LocalShrLoanLedgerEntry.retTok; rw [hq1]
  iintro ⟨Htok, Hpool⟩
  ihave #Haddr := s.haddr
  have hf_steps :
      (if s.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app s.pin.valLlbc 64) =
      (if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64) := by
    rw [h6]
  ihave Hsub : ⌜↑syncN ⊆ E⌝ $$ []
  · ipureintro; exact hsub
  ihave Htok' : s.pin.tokOf γt 1 s.ℓ_phys $$ [Htok]
  · dsimp only; rw [h6, h1]; iexact Htok
  ihave H1 := (s.unshareApp E F_na) $$ Hsub
  ihave H2 := H1 $$ Htok'
  ihave H3 := H2 $$ Haddr
  ihave Hsteps := H3 $$ Hpool
  irevert Hsteps; rw [hf_steps]; iintro Hsteps
  iapply (step_fupdN_mono (PROP := IProp GF)
    (P := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗
      (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ∗
      (if s.pin.ownsSnap then s.ownSnapRel v' else iprop(emp)) ∗
      NaPool γt F_na))
    (Q := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
      (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
      (if e.pin.ownsSnap then
         OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
       else iprop(emp)) ∗
      NaPool γt F_na)))
  · iintro Hinner
    imod Hinner with ⟨%v', %hshr, Hpl, Hsn, Hpool'⟩
    imodintro
    iexists v'
    isplitr; · ipureintro; rw [← h6]; exact hshr
    isplitl [Hpl]; · rw [← h2]; iexact Hpl
    isplitl [Hsn]
    · cases hos : e.pin.ownsSnap with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true =>
        simp only [↓reduceIte]
        irevert Hsn; rw [h6, hos]; simp only [↓reduceIte]; rw [h7 v']; iintro Hsn
        iapply (e.ownSnapToFrac L Γ Γ_symB S (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) v')
        iexact Hsn
    · iexact Hpool'
  · iexact Hsteps

/-- `activateResBor` reassembly of `e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys` when
    `¬ SymStateContainsBorrowShr Ω e.ℓ_root` into `s.unshareApp`. -/
theorem reassemble_unshareApp_activateResBor
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (h1 : s.ℓ_phys = e.ℓ_phys) (h2 : s.place = e.place)
    (h6 : s.pin = e.pin) (h7 : ∀ v, s.ownSnapRel v = e.ownSnapRel v)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root)
    (q_resBor : Qp)
    (hres_eq : stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys = q_resBor.val)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64]
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
        (if e.pin.ownsSnap then
           OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
         else iprop(emp)) ∗
        NaPool γt F_na := by
  have h1sum := e.optQpVal_q_ret_add_q_resBor_eq_one_of_not_containsBorrowShr hnoShr q_resBor hres_eq
  have htok1 : e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys ⊢@{IProp GF} e.pin.tokOf γt 1 e.ℓ_phys := by
    unfold LocalShrLoanLedgerEntry.retTok
    cases hqr : e.q_ret with
    | none =>
      rw [hqr, optQpVal_none, Rat.zero_add] at h1sum
      have hq1 : q_resBor = 1 := Subtype.ext h1sum
      subst hq1; iintro ⟨_, Ht⟩; iexact Ht
    | some q_r =>
      rw [hqr, optQpVal_some] at h1sum
      have hq1 : q_r + q_resBor = 1 := Subtype.ext h1sum
      iintro ⟨H1, H2⟩
      have ha := ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q_r q_resBor).mpr
      rw [hq1] at ha; iapply ha; iframe H1 H2
  iintro ⟨Hr, Hb, Hpool⟩
  ihave Htok := htok1 $$ [Hr Hb]
  · iframe Hr Hb
  ihave #Haddr := s.haddr
  have hf_steps :
      (if s.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app s.pin.valLlbc 64) =
      (if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64) := by
    rw [h6]
  ihave Hsub : ⌜↑syncN ⊆ E⌝ $$ []
  · ipureintro; exact hsub
  ihave Htok' : s.pin.tokOf γt 1 s.ℓ_phys $$ [Htok]
  · rw [h6, h1]; iexact Htok
  ihave H1 := (s.unshareApp E F_na) $$ Hsub
  ihave H2 := H1 $$ Htok'
  ihave H3 := H2 $$ Haddr
  ihave Hsteps := H3 $$ Hpool
  irevert Hsteps; rw [hf_steps]; iintro Hsteps
  iapply (step_fupdN_mono (PROP := IProp GF)
    (P := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗
      (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ∗
      (if s.pin.ownsSnap then s.ownSnapRel v' else iprop(emp)) ∗
      NaPool γt F_na))
    (Q := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
      (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
      (if e.pin.ownsSnap then
         OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
       else iprop(emp)) ∗
      NaPool γt F_na)))
  · iintro Hinner
    imod Hinner with ⟨%v', %hshr, Hpl, Hsn, Hpool'⟩
    imodintro; iexists v'
    isplitr; · ipureintro; rw [← h6]; exact hshr
    isplitl [Hpl]; · rw [← h2]; iexact Hpl
    isplitl [Hsn]
    · cases hos : e.pin.ownsSnap with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true =>
        simp only [↓reduceIte]
        irevert Hsn; rw [h6, hos]; simp only [↓reduceIte]; rw [h7 v']; iintro Hsn
        iapply (e.ownSnapToFrac L Γ Γ_symB S (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) v')
        iexact Hsn
    · iexact Hpool'
  · iexact Hsteps

end LocalShrSidecar

end LocalShrSidecarSection

/-! ### 4b. `AbsBorrowMutPlain` & `AbsShrSidecar` (`absHole` `endShrLoan`) -/

section AbsShrSidecarSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure invariant ensuring every `.borrowMut ℓ v ∈ A.entries` stores `.ignored t`.
    Combined with `hnotInShr : h_loan.insideLoanShr = false`, this forces `C = .hole`
    whenever `SymLoanTarget.absHole aid idx C` reads `.loanShr ℓ snap`. -/
def AbsBorrowMutPlain (Ω : SymState) : Prop :=
  ∀ A ∈ Ω.abs, ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ A.entries → ∃ t, v = .ignored t

theorem AbsBorrowMutPlain.empty : AbsBorrowMutPlain SymState.empty := by
  intro _ h; cases h

theorem AbsBorrowMutPlain.perm {Ω₁ Ω₂ : SymState} (hp : Ω₁.abs.Perm Ω₂.abs)
    (h : AbsBorrowMutPlain Ω₁) : AbsBorrowMutPlain Ω₂ := fun A hA =>
  h A (hp.symm.subset hA)

theorem AbsBorrowMutPlain.setLocal {Ω : SymState} (h : AbsBorrowMutPlain Ω) (x : LocalId) (s : LocalSlot) :
    AbsBorrowMutPlain (Ω.setLocal x s) := h

theorem AbsBorrowMutPlain.eraseLocal {Ω : SymState} (h : AbsBorrowMutPlain Ω) (x : LocalId) :
    AbsBorrowMutPlain (Ω.eraseLocal x) := h

theorem AbsBorrowMutPlain.setAnon {Ω : SymState} (h : AbsBorrowMutPlain Ω) (u : LLBC.Unnamed) (v : SymVal) :
    AbsBorrowMutPlain (Ω.setAnon u v) := h

theorem AbsBorrowMutPlain.eraseAnon {Ω : SymState} (h : AbsBorrowMutPlain Ω) (u : LLBC.Unnamed) :
    AbsBorrowMutPlain (Ω.eraseAnon u) := h

theorem AbsBorrowMutPlain.setStaticLoan {Ω : SymState} (h : AbsBorrowMutPlain Ω) (ℓ : LLBC.Loan) (ty : SymTy) :
    AbsBorrowMutPlain (Ω.setStaticLoan ℓ ty) := h

theorem AbsBorrowMutPlain.substLoan {Ω : SymState} (h : AbsBorrowMutPlain Ω) (ℓ_new ℓ_old : LLBC.Loan) :
    AbsBorrowMutPlain (Ω.substLoan ℓ_new ℓ_old) := by
  intro A hA ℓ v hv
  simp only [SymState.substLoan, List.mem_map] at hA
  rcases hA with ⟨A₀, hA₀, rfl⟩
  simp only [RegionAbs.substLoan, List.mem_map] at hv
  rcases hv with ⟨e, he, hsub⟩
  cases e with
  | borrowMut ℓ₀ v₀ =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at hsub
    obtain ⟨t, rfl⟩ := h A₀ hA₀ ℓ₀ v₀ he
    exact ⟨t, by simpa [SymVal.substLoan] using hsub.2.symm⟩
  | _ => cases hsub

theorem AbsBorrowMutPlain.substSymB {Ω : SymState} (h : AbsBorrowMutPlain Ω) (σ_new σ_old : SymId) :
    AbsBorrowMutPlain (Ω.substSymB σ_new σ_old) := by
  intro A hA ℓ v hv
  simp only [SymState.substSymB, List.mem_map] at hA
  rcases hA with ⟨A₀, hA₀, rfl⟩
  simp only [RegionAbs.substSymB, List.mem_map] at hv
  rcases hv with ⟨e, he, hsub⟩
  cases e with
  | borrowMut ℓ₀ v₀ =>
    simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at hsub
    obtain ⟨t, rfl⟩ := h A₀ hA₀ ℓ₀ v₀ he
    exact ⟨t, by simpa [SymVal.substSymB] using hsub.2.symm⟩
  | _ => cases hsub

/-- Gap 4 elimination: under `AbsBorrowMutPlain Ω` and `insideLoanShr = false`, an `absHole`
    reading `.loanShr ℓ snap` MUST have `C = .hole`! -/
theorem AbsBorrowMutPlain.absHole_loanShr_eq_hole {Ω : SymState} (hp : AbsBorrowMutPlain Ω)
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {ℓ : LLBC.Loan} {snap : SymVal}
    (hns : (SymLoanTarget.absHole aid idx C).insideLoanShr = false)
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap)) :
    C = .hole ∧ ∃ A ∈ Ω.abs, A.id = aid ∧ A.entries[idx]? = some (.loanShr ℓ snap) := by
  dsimp only [SymLoanTarget.insideLoanShr] at hns
  dsimp only [SymLoanTarget.read?] at hread
  cases hf : Ω.findAbs? aid with
  | none => rw [hf] at hread; cases hread
  | some A =>
    rw [hf] at hread; dsimp only at hread
    dsimp only [SymState.findAbs?] at hf
    have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hf
    have hid : A.id = aid := by
      generalize Ω.abs = xs at hf
      induction xs with
      | nil => simp at hf
      | cons B Bs ih =>
        simp only [List.find?_cons] at hf
        cases hb : B.id == aid <;> simp only [hb] at hf
        · exact ih hf
        · cases hf; exact beq_iff_eq.mp hb
    cases he : A.entries[idx]? with
    | none => rw [he] at hread; cases hread
    | some e =>
      rw [he] at hread; dsimp only at hread
      cases hv : e.loanVal? with
      | none => rw [hv] at hread; cases hread
      | some v_root =>
        rw [hv] at hread; simp only [Option.bind_some] at hread
        cases C with
        | hole =>
          simp only [SymValCtx.extract?, Option.some.injEq] at hread
          subst hread
          cases e <;> simp [AbsProjEntry.loanVal?] at hv
          rw [hv.1, hv.2] at he
          exact ⟨rfl, A, hA, hid, he⟩
        | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
        | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ | box _ =>
          cases e <;> simp [AbsProjEntry.loanVal?] at hv <;> subst hv <;>
            simp [SymValCtx.extract?] at hread
        | borrowMut _ C_i =>
          cases e with
          | borrowMut ℓ' v' =>
            dsimp only [AbsProjEntry.loanVal?] at hv; cases hv
            obtain ⟨t, rfl⟩ := hp A hA ℓ' v' (List.mem_of_getElem? he)
            simp only [SymValCtx.extract?] at hread
            cases C_i <;> simp [SymValCtx.extract?] at hread
          | loanMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _
          | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp [AbsProjEntry.loanVal?] at hv <;> subst hv <;>
              simp [SymValCtx.extract?] at hread

/-- Abstraction-hosted shared loan (`∃ A ∈ Ω.abs, ∃ snap, .loanShr ℓ snap ∈ A.entries`). -/
def AbsHostedLoanShrPA (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ∃ A ∈ Ω.abs, ∃ snap : SymVal, .loanShr ℓ snap ∈ A.entries

private theorem pa_map_attach_fn (f : SymVal → SymVal) (fs : List SymVal) :
    (fs.attach.map fun ⟨x, _⟩ => f x) = fs.map f := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f x :: ·) ih

private theorem pa_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal), v.hasNoSymB = true → ∀ σ, v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ | .loanShr _ inner, h, σ | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using pa_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [pa_containsSymB_false_of_hasNoSymB f hno σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _ | .bot _, _, _
  | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by
    simp [SymVal.containsSymB]
termination_by v => sizeOf v

private theorem pa_containsSymB_list_false {σ : SymId} {fs : List SymVal}
    (h : (fs.attach.any fun f => f.val.containsSymB σ) = false) :
    ∀ f ∈ fs, f.containsSymB σ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

private theorem pa_substSymB_slice_match_iff (σ_new σ_old : SymId) (v : SymVal) (N : Nat) :
    (match v.substSymB σ_new σ_old with
      | .slice _ es => es.length = N | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False) ↔
      (match v with
      | .slice _ es => es.length = N | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False) := by
  cases v <;> simp [SymVal.substSymB]

private theorem pa_stripPatterns_substSymB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (v_llbc : LLBCVal) (σ_new σ_old : SymId) (τ : SymTy)
    (hnot₁ : ∀ t ℓ σ snap, v.substSymB σ_new σ_old ≠ .bot t ∧
      v.substSymB σ_new σ_old ≠ .loanMut ℓ t ∧ v.substSymB σ_new σ_old ≠ .ignored t ∧
      v.substSymB σ_new σ_old ≠ .sym σ t ∧ v.substSymB σ_new σ_old ≠ .symB σ t ∧
      v.substSymB σ_new σ_old ≠ .loanShr ℓ snap)
    (hnot₂ : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧
      v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap)
    (hcore : OwnValLoanFrac env L Γ Γ_symB' S γt F (v.substSymB σ_new σ_old) (ovsStripPatterns τ) v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v (ovsStripPatterns τ) v_llbc) :
    OwnValLoanFrac env L Γ Γ_symB' S γt F (v.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc :=
  (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB' S γt F _ v_llbc hnot₁ τ).trans
    (hcore.trans (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot₂ τ).symm)

mutual
  /-- `OwnValLoanFrac` equivalence across `v_sym.substSymB σ_new σ_old` when `σ_new` is fresh in `v_sym`. -/
  theorem OwnValLoanFrac_substSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId)
      (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsSymB σ_new = false →
        OwnValLoanFrac env L Γ Γ_symB' S γt F (v_sym.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc
    | F, .bool _, τ, v_llbc, _ | F, .int _ _, τ, v_llbc, _ | F, .char _, τ, v_llbc, _
    | F, .fnDef _, τ, v_llbc, _ | F, .boxDerefPtr _ _, τ, v_llbc, _ | F, .bot _, τ, v_llbc, _
    | F, .loanMut _ _, τ, v_llbc, _ | F, .borrowShr _ _, τ, v_llbc, _ | F, .borrowRes _ _, τ, v_llbc, _
    | F, .borrowFake _, τ, v_llbc, _ | F, .sym _ _, τ, v_llbc, _ | F, .ignored _, τ, v_llbc, _ => by
      simp only [SymVal.substSymB]
      exact OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ hs => by simp [SymVal.containsSymB] at hs)
        (fun _ _ hs _ => by simp [SymVal.containsSymB] at hs) (fun _ _ => rfl) (fun _ _ => rfl)
    | F, .symB σ τ_b, τ, v_llbc, hfr => by
      simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr
      rw [SymVal.substSymB.eq_def]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB' S γt F (if σ == σ_old then σ_new else σ) τ_b τ v_llbc).trans ?_
      refine .trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm
      rw [hΓ' σ hfr.symm]
      isplit <;> iintro ⟨%e, %hg, H⟩ <;> iexists e <;> (isplitr; · { ipureintro; exact hg })
      · iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs' => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun σ' _ hs' _ => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact H
      · iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs' => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun σ' _ hs' _ => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun _ _ => rfl) (fun _ _ => rfl)).2; iexact H
    | F, .box inner, τ, v_llbc, hfr => by
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.box inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB])
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB' S γt F (inner.substSymB σ_new σ_old) innerTy p_heap inner_v).trans ?_
          refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).symm
          exact OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ'
            F.atInner inner innerTy inner_v (by simpa [SymVal.containsSymB] using hfr)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr => by
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.borrowMut ℓ inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB])
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun v_in => OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓ' F.atInner inner innerTy v_in (by simpa [SymVal.containsSymB] using hfr)
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB' S γt F ℓ
              (inner.substSymB σ_new σ_old) ρ innerTy v_llbc huns).trans ?_
            refine .trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm
            isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; · { ipureintro; exact hv })
            · iapply (ih v_in).mp; iexact H
            · iapply (ih v_in).mpr; iexact H
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
              simp only [huns, ↓reduceIte, hsem]; exact .rfl
            | some I =>
              have hunsized : I.resolvedTy.pointee.layout.isSized = false := by
                simpa [isUnsizedTarget, hsem] using huns
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB' S γt F ℓ
                (inner.substSymB σ_new σ_old) ρ innerTy v_llbc hsem hunsized).trans ?_
              refine .trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · { iexact Ht }; isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (pa_substSymB_slice_match_iff σ_new σ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · { iexact Hpl }; iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · { iexact Ht }; isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (pa_substSymB_slice_match_iff σ_new σ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · { iexact Hpl }; iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def]
      cases hp : S.get? (L ℓ) with
      | none =>
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp).trans ?_
        refine .trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm
        have ih := fun u_s => OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ' F.atInner snap τ u_s (by simpa [SymVal.containsSymB] using hfr)
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e =>
        cases hos : e.ownsSnap with
        | true =>
          exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp hos).trans
            (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
        | false =>
          refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          exact BI.sep_congr .rfl (OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓ' F.atInner snap τ e.valLlbc (by simpa [SymVal.containsSymB] using hfr))
    | F, .tuple fs, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.tuple fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB' S γt F (fs.map (SymVal.substSymB σ_new σ_old)) τs vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs τs vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB' S γt F (fs.map (SymVal.substSymB σ_new σ_old)) id rs ts cs trs vs hst).trans ?_
            refine .trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm
            simp only [List.length_map]
            exact BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs fTys vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.variant tyId vid disc fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB' S γt F tyId vid disc (fs.map (SymVal.substSymB σ_new σ_old)) rs ts cs trs vs hen).trans ?_
                refine .trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm
                simp only [List.length_map]
                exact BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs vTys vs hm)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.array elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.slice elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem pa_ownValLoanFracList_substSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId)
      (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSymB σ_new = false) →
        OwnValLoanFracList env L Γ Γ_symB' S γt F k (fs.map (SymVal.substSymB σ_new σ_old)) τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, [], [], [], _ => by
      simp only [List.map_nil]
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, [], [], _ :: _, _ | F, k, [], _ :: _, _, _
    | F, k, _ :: _, [], _, _ | F, k, _ :: _, _ :: _, [], _ =>
      (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB' S γt F k _ _ _ (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).symm
    | F, k, f :: fs', t :: ts, v :: vs', hfr => by
      simp only [List.map_cons]
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB' S γt F k
        (f.substSymB σ_new σ_old) (fs'.map (SymVal.substSymB σ_new σ_old)) t ts v vs').trans ?_
      refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm
      exact BI.sep_congr
        (OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ'
          (F.atIdx k) f t v (hfr f (.head _)))
        (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ'
          F (k + 1) fs' ts vs' (fun g hg => hfr g (.tail _ hg)))
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem pa_valToAbsEntries?_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
      ∀ v : SymVal, valToAbsEntries? (v.substLoan ℓ_new ℓ_old) =
        (valToAbsEntries? v).map (List.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _
    | .sym _ _ | .ignored _ | .borrowFake _ | .borrowRes _ _
    | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ => by
      simp [SymVal.substLoan, valToAbsEntries?, AbsProjEntry.substLoan]
    | .symB _ _ => by
      simp only [SymVal.substLoan, valToAbsEntries?]
      split <;> simp [AbsProjEntry.substLoan]
    | .box inner => by
      simp only [SymVal.substLoan, valToAbsEntries?]
      exact pa_valToAbsEntries?_substLoan ℓ_new ℓ_old inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => by
      simp only [SymVal.substLoan, valToAbsEntries?, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old)]
      exact pa_valListToAbsEntries?_substLoan ℓ_new ℓ_old fs
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem pa_valListToAbsEntries?_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
      ∀ fs : List SymVal, valListToAbsEntries? (fs.map (SymVal.substLoan ℓ_new ℓ_old)) =
        (valListToAbsEntries? fs).map (List.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
    | [] => by simp [valListToAbsEntries?]
    | f :: fs => by
      simp only [List.map_cons, valListToAbsEntries?]
      rw [pa_valToAbsEntries?_substLoan ℓ_new ℓ_old f, pa_valListToAbsEntries?_substLoan ℓ_new ℓ_old fs]
      cases valToAbsEntries? f <;> cases valListToAbsEntries? fs <;> simp [List.map_append]
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem pa_valToAbsEntries?_substSymB (σ_new σ_old : SymId) :
      ∀ v : SymVal, valToAbsEntries? (v.substSymB σ_new σ_old) =
        (valToAbsEntries? v).map (List.map (AbsProjEntry.substSymB σ_new σ_old))
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _
    | .sym _ _ | .ignored _ | .borrowFake _ | .borrowRes _ _
    | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ => by
      simp [SymVal.substSymB, valToAbsEntries?, AbsProjEntry.substSymB]
    | .symB _ _ => by
      simp only [SymVal.substSymB, valToAbsEntries?]
      split <;> simp [AbsProjEntry.substSymB]
    | .box inner => by
      simp only [SymVal.substSymB, valToAbsEntries?]
      exact pa_valToAbsEntries?_substSymB σ_new σ_old inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => by
      simp only [SymVal.substSymB, valToAbsEntries?, pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      exact pa_valListToAbsEntries?_substSymB σ_new σ_old fs
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem pa_valListToAbsEntries?_substSymB (σ_new σ_old : SymId) :
      ∀ fs : List SymVal, valListToAbsEntries? (fs.map (SymVal.substSymB σ_new σ_old)) =
        (valListToAbsEntries? fs).map (List.map (AbsProjEntry.substSymB σ_new σ_old))
    | [] => by simp [valListToAbsEntries?]
    | f :: fs => by
      simp only [List.map_cons, valListToAbsEntries?]
      rw [pa_valToAbsEntries?_substSymB σ_new σ_old f, pa_valListToAbsEntries?_substSymB σ_new σ_old fs]
      cases valToAbsEntries? f <;> cases valListToAbsEntries? fs <;> simp [List.map_append]
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- `[P1-1]` Sidecar entry accompanying each `AbsShrLoanLedgerEntry` (fixing Gap 4):
    stores creation-time reference contexts `(L₀, Γ₀, Γ_symB₀, S₀)` alongside `valEntries`
    (`valToAbsEntries? snap = some valEntries`), `hdf_compound`, `ownSnapRel`, `unsharePin`,
    and context-guarded `ownSnapToFrac` (constructible for any `snap` containing `.sym`/`.symB`/loans,
    and closed under `substLoan` and `substSymB`). -/
structure AbsShrSidecarEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) : Type 2 where
  aid          : AbsId
  ℓ_root       : LLBC.Loan
  ℓ_phys       : LLBC.Loan
  snap         : SymVal
  τ_snap       : SymTy
  valEntries   : List AbsProjEntry
  pin          : ShrLoanPinEntry T GF Eff pc
  F_snap       : BorShrFracMap
  L₀           : LLBC.Loan → LLBC.Loan
  Γ₀           : SymValTypedEnv T GF Eff pc
  Γ_symB₀      : SymBValEnv
  S₀           : ShrLoanPin T GF Eff pc
  ownSnapRel   : LLBCVal → IProp GF
  hval         : valToAbsEntries? snap = some valEntries
  hdf_compound : pin.ownsSnap = false → pin.valLlbc.isDeepFreezeVal = true
  unsharePin   :
    pin.tokOf γt 1 ℓ_phys -∗ NaPool γt (↑unsyncN) -∗
      |={⊤}=> ∃ v' : LLBCVal, ⌜ShareRel v' pin.valLlbc⌝ ∗
        (if pin.ownsSnap then ownSnapRel v' else emp) ∗
        NaPool γt (↑unsyncN)
  ownSnapToFrac :
    ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
      (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc),
      (∀ ℓ, snap.containsLoan ℓ = true → L' ℓ = L₀ ℓ) →
      (∀ σ, snap.containsSym σ = true → Γ'.get? σ = Γ₀.get? σ) →
      (∀ σ, snap.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB₀.get? σ) →
      (∀ σ e, snap.containsSymB σ = true → Γ_symB₀.get? σ = some e →
        (∀ ℓ, e.valSym.containsLoan ℓ = true → L' ℓ = L₀ ℓ) ∧
        (∀ σ', e.valSym.containsSym σ' = true → Γ'.get? σ' = Γ₀.get? σ') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true) →
          S'.get? (L' ℓ) = S₀.get? (L₀ ℓ))) →
      (∀ ℓ, (snap.containsLoanShr ℓ = true ∨ snap.containsBorrowShrRes ℓ = true) →
        S'.get? (L' ℓ) = S₀.get? (L₀ ℓ)) →
      ∀ v' : LLBCVal, ownSnapRel v' ⊢@{IProp GF}
        OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_snap snap τ_snap v'

namespace AbsShrSidecarEntry

/-- `[P1-1]` Canonical constructor for `AbsShrSidecarEntry` at creation state `(L₀, Γ₀, Γ_symB₀, S₀)`
    with `ownSnapRel := fun v' => OwnValLoanFrac env L₀ Γ₀ Γ_symB₀ S₀ γt F_snap snap τ_snap v'`. -/
noncomputable def mkOfCurrent {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (aid : AbsId) (ℓ_root ℓ_phys : LLBC.Loan) (snap : SymVal) (τ_snap : SymTy)
    (valEntries : List AbsProjEntry) (pin : ShrLoanPinEntry T GF Eff pc)
    (F_snap : BorShrFracMap) (L₀ : LLBC.Loan → LLBC.Loan)
    (Γ₀ : SymValTypedEnv T GF Eff pc) (Γ_symB₀ : SymBValEnv) (S₀ : ShrLoanPin T GF Eff pc)
    (hval : valToAbsEntries? snap = some valEntries)
    (hdf_compound : pin.ownsSnap = false → pin.valLlbc.isDeepFreezeVal = true)
    (unsharePin :
      pin.tokOf γt 1 ℓ_phys -∗ NaPool γt (↑unsyncN) -∗
        |={⊤}=> ∃ v' : LLBCVal, ⌜ShareRel v' pin.valLlbc⌝ ∗
          (if pin.ownsSnap then OwnValLoanFrac env L₀ Γ₀ Γ_symB₀ S₀ γt F_snap snap τ_snap v' else emp) ∗
          NaPool γt (↑unsyncN)) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := aid
  ℓ_root := ℓ_root
  ℓ_phys := ℓ_phys
  snap := snap
  τ_snap := τ_snap
  valEntries := valEntries
  pin := pin
  F_snap := F_snap
  L₀ := L₀
  Γ₀ := Γ₀
  Γ_symB₀ := Γ_symB₀
  S₀ := S₀
  ownSnapRel := fun v' => OwnValLoanFrac env L₀ Γ₀ Γ_symB₀ S₀ γt F_snap snap τ_snap v'
  hval := hval
  hdf_compound := hdf_compound
  unsharePin := unsharePin
  ownSnapToFrac L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS _ :=
    (OwnValLoanFrac_congr_ctx env γt (fun ℓ h => (hL ℓ h).symm) (fun σ h => (hΓ σ h).symm)
      (fun σ h => (hΓB σ h).symm)
      (fun σ e hs hg => by
        obtain ⟨h1, h2, h3⟩ := hExt σ e hs hg
        exact ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
      (fun ℓ h => (hS ℓ h).symm) (fun _ _ => rfl)).1

/-- Fire `s.unsharePin` at a later state `(L', Γ', Γ_symB', S')` agreeing with `(s.L₀, s.Γ₀, s.Γ_symB₀, s.S₀)`
    on `s.snap`, recovering `OwnValLoanFrac env L' Γ' Γ_symB' S' γt s.F_snap s.snap s.τ_snap v'`
    when `s.pin.ownsSnap = true`. -/
theorem fire_unsharePin {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt)
    (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
    (hL : ∀ ℓ, s.snap.containsLoan ℓ = true → L' ℓ = s.L₀ ℓ)
    (hΓ : ∀ σ, s.snap.containsSym σ = true → Γ'.get? σ = s.Γ₀.get? σ)
    (hΓB : ∀ σ, s.snap.containsSymB σ = true → Γ_symB'.get? σ = s.Γ_symB₀.get? σ)
    (hExt : ∀ σ e, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some e →
      (∀ ℓ, e.valSym.containsLoan ℓ = true → L' ℓ = s.L₀ ℓ) ∧
      (∀ σ', e.valSym.containsSym σ' = true → Γ'.get? σ' = s.Γ₀.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true) →
        S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ)))
    (hS : ∀ ℓ, (s.snap.containsLoanShr ℓ = true ∨ s.snap.containsBorrowShrRes ℓ = true) →
      S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ)) :
    s.pin.tokOf γt 1 s.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗
        (if s.pin.ownsSnap then
           OwnValLoanFrac env L' Γ' Γ_symB' S' γt s.F_snap s.snap s.τ_snap v'
         else iprop(emp)) ∗
        NaPool γt (↑unsyncN) := by
  iintro ⟨Htok, Hpool⟩
  ihave H1 := s.unsharePin $$ Htok
  ihave H2 := H1 $$ Hpool
  imod H2 with ⟨%v', %hshr, Hsn, Hpool'⟩
  imodintro; iexists v'
  isplitr; · { ipureintro; exact hshr }
  isplitl [Hsn]
  · cases hos : s.pin.ownsSnap with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      iapply (s.ownSnapToFrac L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS v'); iexact Hsn
  · iexact Hpool'

private theorem pa_substLoan_contains (ℓ_new ℓ_old : LLBC.Loan) (w : SymVal) :
    (∀ ℓ, w.containsLoan ℓ_new = false → w.containsLoan ℓ = true →
      (w.substLoan ℓ_new ℓ_old).containsLoan (if ℓ == ℓ_old then ℓ_new else ℓ) = true) ∧
    (∀ σ, (w.substLoan ℓ_new ℓ_old).containsSym σ = w.containsSym σ) ∧
    (∀ σ, (w.substLoan ℓ_new ℓ_old).containsSymB σ = w.containsSymB σ) ∧
    (∀ ℓ, w.containsLoanShr ℓ = true →
      (w.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) = true) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = true →
      (w.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ == ℓ_old then ℓ_new else ℓ) = true) ∧
    (ℓ_new ≠ ℓ_old → (w.substLoan ℓ_new ℓ_old).containsLoan ℓ_old = false) := by
  have hlist_false : ∀ {ℓ₀ : LLBC.Loan} {fs : List SymVal},
      (fs.attach.any fun ⟨f, _⟩ => f.containsLoan ℓ₀) = false → ∀ f ∈ fs, f.containsLoan ℓ₀ = false := by
    intro ℓ₀ fs h f hf; rw [List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach _ _))
  induction w using SymVal.ind with
  | loanMut ℓ' _ =>
    refine ⟨fun ℓ _ hl => ?_, fun _ => by simp [SymVal.substLoan, SymVal.containsSym],
      fun _ => by simp [SymVal.substLoan, SymVal.containsSymB],
      fun _ h => by simp [SymVal.containsLoanShr] at h,
      fun _ h => by simp [SymVal.containsBorrowShrRes] at h, fun hno => ?_⟩
    · simp only [SymVal.containsLoan, beq_iff_eq] at hl; subst hl; simp [SymVal.substLoan, SymVal.containsLoan]
    · simp only [SymVal.substLoan, SymVal.containsLoan]
      exact if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h]
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    refine ⟨fun ℓ _ hl => ?_, fun _ => by simp [SymVal.substLoan, SymVal.containsSym],
      fun _ => by simp [SymVal.substLoan, SymVal.containsSymB],
      fun _ h => by simp [SymVal.containsLoanShr] at h, fun ℓ h => ?_, fun hno => ?_⟩
    · simp only [SymVal.containsLoan, beq_iff_eq] at hl; subst hl; simp [SymVal.substLoan, SymVal.containsLoan]
    · simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h; subst h; simp [SymVal.substLoan, SymVal.containsBorrowShrRes]
    · simp only [SymVal.substLoan, SymVal.containsLoan]
      exact if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h]
  | borrowMut ℓ' inner ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    refine ⟨fun ℓ hwf hl => ?_, fun σ => by simpa [SymVal.substLoan, SymVal.containsSym] using i2 σ,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSymB] using i3 σ,
      fun ℓ h => by simp only [SymVal.containsLoanShr] at h; simpa [SymVal.substLoan, SymVal.containsLoanShr] using i4 ℓ h,
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using i5 ℓ h,
      fun hno => ?_⟩
    · simp only [SymVal.containsLoan, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq] at hwf hl
      rcases hl with rfl | hin
      · simp [SymVal.substLoan, SymVal.containsLoan]
      · simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true]; exact Or.inr (i1 ℓ hwf.2 hin)
    · simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff]
      exact ⟨if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h], i6 hno⟩
  | loanShr ℓ' snap ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    refine ⟨fun ℓ hwf hl => ?_, fun σ => by simpa [SymVal.substLoan, SymVal.containsSym] using i2 σ,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSymB] using i3 σ,
      fun ℓ h => ?_,
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using i5 ℓ h,
      fun hno => ?_⟩
    · simp only [SymVal.containsLoan, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq] at hwf hl
      rcases hl with rfl | hin
      · simp [SymVal.substLoan, SymVal.containsLoan]
      · simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true]; exact Or.inr (i1 ℓ hwf.2 hin)
    · simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | hin
      · simp [SymVal.substLoan, SymVal.containsLoanShr]
      · simp only [SymVal.substLoan, SymVal.containsLoanShr, Bool.or_eq_true]; exact Or.inr (i4 ℓ hin)
    · simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff]
      exact ⟨if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h], i6 hno⟩
  | box inner ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    refine ⟨fun ℓ hwf hl => ?_,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSym] using i2 σ,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSymB] using i3 σ,
      fun ℓ h => by simp only [SymVal.containsLoanShr] at h; simpa [SymVal.substLoan, SymVal.containsLoanShr] using i4 ℓ h,
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using i5 ℓ h,
      fun hno => by simpa [SymVal.substLoan, SymVal.containsLoan] using i6 hno⟩
    simp only [SymVal.containsLoan] at hwf hl
    simpa [SymVal.substLoan, SymVal.containsLoan] using i1 ℓ hwf hl
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    refine ⟨fun ℓ hwf hl => ?_, fun σ => ?_, fun σ => ?_, fun ℓ h => ?_, fun ℓ h => ?_, fun hno => ?_⟩
    · rw [SymVal.containsLoan] at hwf; have hm := hlist_false hwf
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hl
      rcases hl with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoan,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1 ℓ (hm f hf) hcf⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsSym,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.1 σ ▸ hc⟩,
        fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.1 σ ▸ hc⟩⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsSymB,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.1 σ ▸ hc⟩,
        fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.1 σ ▸ hc⟩⟩
    · simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      rcases h with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoanShr,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.1 ℓ hcf⟩
    · simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      rcases h with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsBorrowShrRes,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.2.1 ℓ hcf⟩
    · simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoan,
        List.any_eq_false, List.mem_attach]
      intro ⟨g, hg⟩ _; simp only [List.mem_map] at hg; rcases hg with ⟨f, hf, rfl⟩; simp [(ih f hf).2.2.2.2.2 hno]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | sym _ _ | symB _ _ | ignored _ | borrowFake _ =>
    exact ⟨fun _ _ h => by simp [SymVal.containsLoan] at h,
      fun _ => by simp [SymVal.substLoan, SymVal.containsSym],
      fun _ => by simp [SymVal.substLoan, SymVal.containsSymB],
      fun _ h => by simp [SymVal.containsLoanShr] at h,
      fun _ h => by simp [SymVal.containsBorrowShrRes] at h,
      fun _ => by simp [SymVal.substLoan, SymVal.containsLoan]⟩

private theorem pa_substSymB_contains (σ_new σ_old : SymId) (w : SymVal) :
    (∀ ℓ, (w.substSymB σ_new σ_old).containsLoan ℓ = w.containsLoan ℓ) ∧
    (∀ σ, w.containsSym σ = true →
      σ = σ_old ∨ (w.substSymB σ_new σ_old).containsSym σ = true) ∧
    (∀ σ, w.containsSymB σ = true →
      (w.substSymB σ_new σ_old).containsSymB (if σ == σ_old then σ_new else σ) = true) ∧
    (∀ ℓ, (w.substSymB σ_new σ_old).containsLoanShr ℓ = w.containsLoanShr ℓ) ∧
    (∀ ℓ, (w.substSymB σ_new σ_old).containsBorrowShrRes ℓ = w.containsBorrowShrRes ℓ) := by
  induction w using SymVal.ind with
  | symB σ' _ =>
    refine ⟨fun _ => by simp [SymVal.substSymB, SymVal.containsLoan],
      fun σ h => ?_,
      fun σ h => ?_,
      fun _ => by simp [SymVal.substSymB, SymVal.containsLoanShr],
      fun _ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes]⟩
    · simp only [SymVal.containsSym, beq_iff_eq] at h; subst h
      by_cases ho : σ = σ_old
      · exact Or.inl ho
      · exact Or.inr (by simp [SymVal.substSymB, SymVal.containsSym, beq_false_of_ne ho])
    · simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; simp [SymVal.substSymB, SymVal.containsSymB]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    exact ⟨fun ℓ => by simp [SymVal.substSymB, SymVal.containsLoan, i1 ℓ],
      fun σ h => by
        simp only [SymVal.containsSym] at h
        exact (i2 σ h).imp id fun h' => by simpa [SymVal.substSymB, SymVal.containsSym] using h',
      fun σ h => by simp only [SymVal.containsSymB] at h; simpa [SymVal.substSymB, SymVal.containsSymB] using i3 σ h,
      fun ℓ => by simp [SymVal.substSymB, SymVal.containsLoanShr, i4 ℓ],
      fun ℓ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes, i5 ℓ]⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    refine ⟨fun ℓ => ?_, fun σ h => ?_, fun σ h => ?_, fun ℓ => ?_, fun ℓ => ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsLoan,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).1 ℓ ▸ hc⟩,
        fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1 ℓ ▸ hc⟩⟩
    · simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      rcases h with ⟨f, hf, hcf⟩
      refine ((ih f hf).2.1 σ hcf).imp id fun h' => ?_
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsSym,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, h'⟩
    · simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      rcases h with ⟨f, hf, hcf⟩
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsSymB,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.1 σ hcf⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsLoanShr,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.2.1 ℓ ▸ hc⟩,
        fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.1 ℓ ▸ hc⟩⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsBorrowShrRes,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.2.2 ℓ ▸ hc⟩,
        fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.2 ℓ ▸ hc⟩⟩
  | sym _ _ =>
    refine ⟨fun _ => by simp [SymVal.substSymB, SymVal.containsLoan],
      fun _ h => Or.inr (by simpa [SymVal.substSymB, SymVal.containsSym] using h),
      fun _ h => by simp [SymVal.containsSymB] at h,
      fun _ => by simp [SymVal.substSymB, SymVal.containsLoanShr],
      fun _ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes]⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    exact ⟨fun _ => by simp [SymVal.substSymB, SymVal.containsLoan],
      fun _ h => by simp [SymVal.containsSym] at h,
      fun _ h => by simp [SymVal.containsSymB] at h,
      fun _ => by simp [SymVal.substSymB, SymVal.containsLoanShr],
      fun _ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes]⟩

/-- `[P1-1]` Transport an `AbsShrSidecarEntry` across `substLoan ℓ_new ℓ_old`. -/
def substLoan {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt) (ℓ_new ℓ_old : LLBC.Loan)
    (L₀' : LLBC.Loan → LLBC.Loan)
    (hL_new : L₀' ℓ_new = s.L₀ ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L₀' ℓ = s.L₀ ℓ)
    (hfr_snap : s.snap.containsLoan ℓ_new = false)
    (hfr_sb : ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := s.aid
  ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root
  ℓ_phys := s.ℓ_phys
  snap := s.snap.substLoan ℓ_new ℓ_old
  τ_snap := s.τ_snap
  valEntries := s.valEntries.map (AbsProjEntry.substLoan ℓ_new ℓ_old)
  pin := s.pin
  F_snap := s.F_snap.renameLoan ℓ_new ℓ_old
  L₀ := L₀'
  Γ₀ := s.Γ₀
  Γ_symB₀ := s.Γ_symB₀.substLoan ℓ_new ℓ_old
  S₀ := s.S₀
  ownSnapRel := s.ownSnapRel
  hval := by rw [pa_valToAbsEntries?_substLoan, s.hval]; rfl
  hdf_compound := s.hdf_compound
  unsharePin := s.unsharePin
  ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hExt1 hS1 v' := by
    let L_mid : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_old then L₁' ℓ_new else L₁' ℓ
    let L_rhs : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then L_mid ℓ_old else L_mid ℓ
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pa_substLoan_contains ℓ_new ℓ_old s.snap
    have hown_mid : s.ownSnapRel v' ⊢@{IProp GF}
        OwnValLoanFrac env L_mid Γ₁' s.Γ_symB₀ S₁' γt s.F_snap s.snap s.τ_snap v' := by
      refine s.ownSnapToFrac L_mid Γ₁' s.Γ_symB₀ S₁' ?_ ?_ (fun _ _ => rfl) ?_ ?_ v'
      · intro ℓ hl
        have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hfr_snap] at hl; cases hl
        have h1 := hL1 (if ℓ == ℓ_old then ℓ_new else ℓ) (c1 ℓ hfr_snap hl)
        dsimp only [L_mid]
        by_cases h0 : ℓ = ℓ_old
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans hL_new
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans (hL_ne ℓ hne)
      · intro σ hs; exact hΓ1 σ (by rwa [c2 σ])
      · intro σ e hs hg
        have hs' : (s.snap.substLoan ℓ_new ℓ_old).containsSymB σ = true := by rwa [c3 σ]
        have hg' : (s.Γ_symB₀.substLoan ℓ_new ℓ_old).get? σ = some (e.substLoan ℓ_new ℓ_old) := by
          rw [SymBValEnv.get?_substLoan, hg]; rfl
        obtain ⟨eL, eΓ, eS⟩ := hExt1 σ (e.substLoan ℓ_new ℓ_old) hs' hg'
        have hfr_e := hfr_sb σ e hs hg
        obtain ⟨d1, d2, _, d4, d5, _⟩ := pa_substLoan_contains ℓ_new ℓ_old e.valSym
        refine ⟨fun ℓ hl => ?_, fun σ' hσ' => eΓ σ' (by dsimp only [SymBValEntry.substLoan]; rwa [d2 σ']),
          fun ℓ ho => ?_⟩
        · have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hfr_e] at hl; cases hl
          have h1 := eL (if ℓ == ℓ_old then ℓ_new else ℓ) (d1 ℓ hfr_e hl)
          dsimp only [L_mid]
          by_cases h0 : ℓ = ℓ_old
          · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans hL_new
          · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans (hL_ne ℓ hne)
        · have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
          have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hfr_e] at hl; cases hl
          have hs1 := eS (if ℓ == ℓ_old then ℓ_new else ℓ) (ho.elim (fun h => Or.inl (d4 ℓ h)) (fun h => Or.inr (d5 ℓ h)))
          dsimp only [L_mid]
          by_cases h0 : ℓ = ℓ_old
          · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? hL_new)
          · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? (hL_ne ℓ hne))
      · intro ℓ ho
        have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
        have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hfr_snap] at hl; cases hl
        have hs1 := hS1 (if ℓ == ℓ_old then ℓ_new else ℓ) (ho.elim (fun h => Or.inl (c4 ℓ h)) (fun h => Or.inr (c5 ℓ h)))
        dsimp only [L_mid]
        by_cases h0 : ℓ = ℓ_old
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? hL_new)
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? (hL_ne ℓ hne))
    refine hown_mid.trans ?_
    refine (OwnValLoanFrac_substLoan_rename_symB env (L := L_mid) (L' := L_rhs) Γ₁' s.Γ_symB₀ S₁' γt
      s.F_snap s.snap s.τ_snap v' ℓ_new ℓ_old (by dsimp only [L_rhs]; simp)
      (fun ℓ hne => by dsimp only [L_rhs]; simp [beq_false_of_ne hne]) hfr_snap hfr_sb).2.trans ?_
    by_cases hno : ℓ_new = ℓ_old
    · subst hno
      have hLr : L_rhs = L₁' := funext fun ℓ => by by_cases h : ℓ = ℓ_new <;> simp [L_rhs, L_mid, h]
      rw [hLr]
      exact (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
        (fun σ hs => (hΓB1 σ hs).symm) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)).1
    · have hno_old := c6 hno
      have hLr_ne_old : ∀ ℓ, ℓ ≠ ℓ_old → L_rhs ℓ = L₁' ℓ := fun ℓ hne_o => by
        by_cases h1 : ℓ = ℓ_new <;> simp [L_rhs, L_mid, h1, hne_o]
      refine (OwnValLoanFrac_congr_ctx env γt ?_ (fun _ _ => rfl) (fun σ hs => (hΓB1 σ hs).symm) ?_ ?_ (fun _ _ => rfl)).1
      · intro ℓ hl; exact hLr_ne_old ℓ (fun h => by subst h; rw [hno_old] at hl; cases hl)
      · intro σ entry' _ hget'
        rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hget'
        rcases hget' with ⟨e₀, _, rfl⟩
        have hfr_o := (pa_substLoan_contains ℓ_new ℓ_old e₀.valSym).2.2.2.2.2 hno
        refine ⟨fun ℓ hl => hLr_ne_old ℓ (fun h => by
            subst h; dsimp only [SymBValEntry.substLoan] at hl; rw [hfr_o] at hl; cases hl),
          fun _ _ => rfl,
          fun ℓ ho => by
            have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
            rw [hLr_ne_old ℓ (fun h => by subst h; dsimp only [SymBValEntry.substLoan] at hl; rw [hfr_o] at hl; cases hl)]⟩
      · intro ℓ ho
        have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
        rw [hLr_ne_old ℓ (fun h => by subst h; rw [hno_old] at hl; cases hl)]

/-- `[P1-1]` Transport an `AbsShrSidecarEntry` across `substSymB σ_new σ_old`. -/
def substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt) (σ_new σ_old : SymId)
    (Γ_symB₀' : SymBValEnv)
    (hΓ_sb' : ∀ σ, σ ≠ σ_new → Γ_symB₀'.get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ)
    (hfr_snap : s.snap.containsSymB σ_new = false) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := s.aid
  ℓ_root := s.ℓ_root
  ℓ_phys := s.ℓ_phys
  snap := s.snap.substSymB σ_new σ_old
  τ_snap := s.τ_snap
  valEntries := s.valEntries.map (AbsProjEntry.substSymB σ_new σ_old)
  pin := s.pin
  F_snap := s.F_snap
  L₀ := s.L₀
  Γ₀ := s.Γ₀
  Γ_symB₀ := Γ_symB₀'
  S₀ := s.S₀
  ownSnapRel := s.ownSnapRel
  hval := by rw [pa_valToAbsEntries?_substSymB, s.hval]; rfl
  hdf_compound := s.hdf_compound
  unsharePin := s.unsharePin
  ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hExt1 hS1 v' := by
    let Γ_mid : SymValTypedEnv T GF Eff pc := ⟨fun σ => if σ == σ_old then s.Γ₀.get? σ_old else Γ₁'.get? σ⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := pa_substSymB_contains σ_new σ_old s.snap
    have hown1 : s.ownSnapRel v' ⊢@{IProp GF}
        OwnValLoanFrac env L₁' Γ_mid s.Γ_symB₀ S₁' γt s.F_snap s.snap s.τ_snap v' := by
      refine s.ownSnapToFrac L₁' Γ_mid s.Γ_symB₀ S₁'
        (fun ℓ hl => hL1 ℓ (by rwa [c1 ℓ]))
        (fun σ hs => by
          dsimp only [Γ_mid]
          rcases c2 σ hs with rfl | hs'
          · simp
          · by_cases ho : σ = σ_old
            · subst ho; simp
            · simp [beq_false_of_ne ho, hΓ1 σ hs'])
        (fun _ _ => rfl)
        (fun σ e hs hg => by
          have hne : σ ≠ σ_new := fun h => by subst h; rw [hfr_snap] at hs; cases hs
          have hg' : Γ_symB₀'.get? (if σ == σ_old then σ_new else σ) = some e :=
            (hΓ_sb' σ hne).trans hg
          obtain ⟨eL, eΓ, eS⟩ := hExt1 (if σ == σ_old then σ_new else σ) e (c3 σ hs) hg'
          refine ⟨eL, fun σ' hσ' => ?_, eS⟩
          dsimp only [Γ_mid]
          by_cases ho : σ' = σ_old
          · subst ho; simp
          · simp [beq_false_of_ne ho, eΓ σ' hσ'])
        (fun ℓ ho => hS1 ℓ (ho.imp (fun h => by rwa [c4 ℓ]) (fun h => by rwa [c5 ℓ]))) v'
    refine hown1.trans ((OwnValLoanFrac_substSymB env L₁' Γ_mid s.Γ_symB₀ Γ_symB₀' S₁' γt
      σ_new σ_old hΓ_sb' s.F_snap s.snap s.τ_snap v' hfr_snap).2.trans ?_)
    refine (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) ?_
      (fun σ hs => (hΓB1 σ hs).symm) ?_ (fun _ _ => rfl) (fun _ _ => rfl)).1
    · intro σ hs; dsimp only [Γ_mid]
      by_cases ho : σ = σ_old
      · subst ho; simp [hΓ1 σ hs]
      · simp [beq_false_of_ne ho]
    · intro σ e hs hg
      refine ⟨fun _ _ => rfl, fun σ' hσ' => ?_, fun _ _ => rfl⟩
      dsimp only [Γ_mid]
      by_cases ho : σ' = σ_old
      · subst ho; simp [(hExt1 σ e hs hg).2.1 σ' hσ']
      · simp [beq_false_of_ne ho]

end AbsShrSidecarEntry

structure AbsShrSidecar (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) : Type 2 where
  entries   : List (AbsShrSidecarEntry T GF Eff pc env γt)
  nodupRoot : (entries.map (·.ℓ_root)).Nodup

namespace AbsShrSidecar

def empty (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := []
  nodupRoot := .nil

def Covers {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt)
    (items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)) : Prop :=
  ∀ p ∈ items, ∃ s ∈ side.entries,
    s.aid = p.1 ∧ s.ℓ_root = p.2.1 ∧ s.ℓ_phys = p.2.2.1 ∧ s.pin = p.2.2.2

theorem Covers.empty {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt) :
    side.Covers [] := fun _ h => by cases h

def insert {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt)
    (s : AbsShrSidecarEntry T GF Eff pc env γt)
    (hfresh : ∀ s' ∈ side.entries, s'.ℓ_root ≠ s.ℓ_root) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := s :: side.entries
  nodupRoot := List.nodup_cons.mpr ⟨fun hm => by
    obtain ⟨s', hs', heq⟩ := List.mem_map.mp hm; exact hfresh s' hs' heq, side.nodupRoot⟩

def eraseRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt) (ℓ_root : LLBC.Loan) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := side.entries.filter (fun s => s.ℓ_root != ℓ_root)
  nodupRoot := side.nodupRoot.sublist (List.filter_sublist.map _)

def eraseAid {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt) (aid : AbsId) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := side.entries.filter (fun s => s.aid != aid)
  nodupRoot := side.nodupRoot.sublist (List.filter_sublist.map _)

/-- `[P1-1]` Transport `AbsShrSidecar` across `substLoan ℓ_new ℓ_old`. -/
def retargetRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt) (ℓ_new ℓ_old : LLBC.Loan)
    (L₀_tr : ∀ s ∈ side.entries, LLBC.Loan → LLBC.Loan)
    (hL_new : ∀ s (hs : s ∈ side.entries), L₀_tr s hs ℓ_new = s.L₀ ℓ_old)
    (hL_ne : ∀ s (hs : s ∈ side.entries) ℓ, ℓ ≠ ℓ_new → L₀_tr s hs ℓ = s.L₀ ℓ)
    (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsLoan ℓ_new = false)
    (hfr_sb : ∀ s ∈ side.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := side.entries.attach.map fun ⟨s, hs⟩ =>
    s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs)
      (hfr_snap s hs) (hfr_sb s hs)
  nodupRoot := by
    have hmap : (side.entries.attach.map fun ⟨s, hs⟩ =>
        (s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs)
          (hfr_snap s hs) (hfr_sb s hs)).ℓ_root) =
        side.entries.map fun s => if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root := by
      suffices ∀ (xs : List (AbsShrSidecarEntry T GF Eff pc env γt))
          (tx : ∀ s ∈ xs, AbsShrSidecarEntry T GF Eff pc env γt),
          (∀ s hs, (tx s hs).ℓ_root = if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root) →
          (xs.attach.map fun ⟨s, hs⟩ => (tx s hs).ℓ_root) =
            xs.map (fun s => if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root) from
        this side.entries
          (fun s hs => s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs)
            (hfr_snap s hs) (hfr_sb s hs))
          (fun _ _ => rfl)
      intro xs; induction xs with | nil => intro _ _; rfl | cons s ss ih =>
        intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr s (.head _)]
        exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
    rw [List.map_map, Function.comp_def, hmap]
    have h : ∀ xs : List (AbsShrSidecarEntry T GF Eff pc env γt),
        (xs.map (·.ℓ_root)).Nodup → (∀ s ∈ xs, s.ℓ_root ≠ ℓ_new) →
        (xs.map (fun s => if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root)).Nodup := by
      intro xs; induction xs with | nil => intro _ _; exact .nil | cons s ss ih =>
        intro hnd hfr
        simp only [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨fun hm => ?_, ih hnd.2 (fun s' hs' => hfr s' (.tail _ hs'))⟩
        simp only [List.mem_map] at hm; rcases hm with ⟨s', hs', hs'eq⟩
        by_cases h1 : s.ℓ_root = ℓ_old <;> by_cases h2 : s'.ℓ_root = ℓ_old
        · exact hnd.1 (List.mem_map.mpr ⟨s', hs', h2.trans h1.symm⟩)
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2] at hs'eq; exact hfr s' (.tail _ hs') hs'eq
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2] at hs'eq; exact hfr s (.head _) hs'eq.symm
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2] at hs'eq; exact hnd.1 (List.mem_map.mpr ⟨s', hs', hs'eq⟩)
    exact h side.entries side.nodupRoot hfresh

theorem Covers.retargetRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items items' : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    (hcov : side.Covers items) (ℓ_new ℓ_old : LLBC.Loan)
    (L₀_tr : ∀ s ∈ side.entries, LLBC.Loan → LLBC.Loan)
    (hL_new : ∀ s (hs : s ∈ side.entries), L₀_tr s hs ℓ_new = s.L₀ ℓ_old)
    (hL_ne : ∀ s (hs : s ∈ side.entries) ℓ, ℓ ≠ ℓ_new → L₀_tr s hs ℓ = s.L₀ ℓ)
    (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsLoan ℓ_new = false)
    (hfr_sb : ∀ s ∈ side.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false)
    (hmap : ∀ p' ∈ items', ∃ p ∈ items,
      p'.1 = p.1 ∧ p'.2.1 = (if p.2.1 == ℓ_old then ℓ_new else p.2.1) ∧
      p'.2.2.1 = p.2.2.1 ∧ p'.2.2.2 = p.2.2.2) :
    (side.retargetRoot ℓ_new ℓ_old L₀_tr hL_new hL_ne hfresh hfr_snap hfr_sb).Covers items' := by
  intro p' hp'
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := hmap p' hp'
  obtain ⟨s, hs, a1, a2, a3, a4⟩ := hcov p hp
  refine ⟨s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs) (hfr_snap s hs) (hfr_sb s hs),
    List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, rfl⟩,
    a1.trans h1.symm, ?_, a3.trans h3.symm, a4.trans h4.symm⟩
  dsimp only [AbsShrSidecarEntry.substLoan]; rw [a2, h2]

/-- `[P1-1]` Transport `AbsShrSidecar` across `substSymB σ_new σ_old`. -/
def substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt) (σ_new σ_old : SymId)
    (Γ_sb_tr : ∀ s ∈ side.entries, SymBValEnv)
    (hΓ_sb' : ∀ s (hs : s ∈ side.entries) σ, σ ≠ σ_new →
      (Γ_sb_tr s hs).get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsSymB σ_new = false) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := side.entries.attach.map fun ⟨s, hs⟩ =>
    s.substSymB σ_new σ_old (Γ_sb_tr s hs) (hΓ_sb' s hs) (hfr_snap s hs)
  nodupRoot := by
    have hmap : (side.entries.attach.map fun ⟨s, hs⟩ =>
        (s.substSymB σ_new σ_old (Γ_sb_tr s hs) (hΓ_sb' s hs) (hfr_snap s hs)).ℓ_root) =
        side.entries.map (·.ℓ_root) := by
      suffices ∀ (xs : List (AbsShrSidecarEntry T GF Eff pc env γt))
          (tx : ∀ s ∈ xs, AbsShrSidecarEntry T GF Eff pc env γt),
          (∀ s hs, (tx s hs).ℓ_root = s.ℓ_root) →
          (xs.attach.map fun ⟨s, hs⟩ => (tx s hs).ℓ_root) = xs.map (·.ℓ_root) from
        this side.entries
          (fun s hs => s.substSymB σ_new σ_old (Γ_sb_tr s hs) (hΓ_sb' s hs) (hfr_snap s hs))
          (fun _ _ => rfl)
      intro xs; induction xs with | nil => intro _ _; rfl | cons s ss ih =>
        intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr s (.head _)]
        exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
    rw [List.map_map, Function.comp_def, hmap]; exact side.nodupRoot

theorem Covers.substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    (hcov : side.Covers items) (σ_new σ_old : SymId)
    (Γ_sb_tr : ∀ s ∈ side.entries, SymBValEnv)
    (hΓ_sb' : ∀ s (hs : s ∈ side.entries) σ, σ ≠ σ_new →
      (Γ_sb_tr s hs).get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsSymB σ_new = false) :
    (side.substSymB σ_new σ_old Γ_sb_tr hΓ_sb' hfr_snap).Covers items := by
  intro p hp
  obtain ⟨s, hs, a1, a2, a3, a4⟩ := hcov p hp
  exact ⟨s.substSymB σ_new σ_old (Γ_sb_tr s hs) (hΓ_sb' s hs) (hfr_snap s hs),
    List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, rfl⟩, a1, a2, a3, a4⟩

end AbsShrSidecar

end AbsShrSidecarSection

/-! ### 4c. `CallShrWandsBag` & `(Γ_symB_free, F_abs_free)` Decoupling (`M54`, `M49b`) -/

section CallShrWandsBagSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- One caller shared borrow currently parked inside an active `CallShrRegionWand`'s
    `inTokensProp` (so `F_abs_free` maps its `A.entries` slot to `.none` while `wit.F_abs`
    retains `.shr q_in`; if `MergeAbs.shrCancel` drops it early, `isCancelled := true`). -/
structure CallParkedBorrow where
  aid         : AbsId
  ℓ_in        : LLBC.Loan
  q_in        : Qp
  isCancelled : Bool := false
  deriving DecidableEq, Repr

/-- Per-region unfired call return wand from `ShrReturnWands` (decoupled from `InterpAbsShrDag`,
    holding already-returned `retCollected` fractions of `retLoans`). -/
structure CallShrRegionWand (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) : Type 2 where
  retLoans     : List (LLBC.Loan × Qp)
  retCollected : List (LLBC.Loan × Qp)
  parkedIn     : List CallParkedBorrow
  held         : IProp GF
  inTokensProp : IProp GF
  wand         :
    held -∗
    NaPool γt (↑unsyncN) -∗
    InterpAbsLoanShrIn S L γt retLoans -∗
    |={⊤}=> NaPool γt (↑unsyncN) ∗ inTokensProp

namespace CallShrRegionWand

noncomputable def inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (w : CallShrRegionWand T GF Eff pc S L γt) : IProp GF :=
  iprop(w.held ∗ InterpAbsLoanShrIn S L γt w.retCollected)

/-- Deposit one released `(ℓ_ret, q_ret)` token into `w.retCollected`. -/
def deposit {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (w : CallShrRegionWand T GF Eff pc S L γt) (ℓ_ret : LLBC.Loan) (q_ret : Qp) :
    CallShrRegionWand T GF Eff pc S L γt :=
  { w with retCollected := (ℓ_ret, q_ret) :: w.retCollected }

theorem deposit_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (w : CallShrRegionWand T GF Eff pc S L γt) {ℓ_ret : LLBC.Loan} {q_ret : Qp}
    {pin : ShrLoanPinEntry T GF Eff pc} (hS : S.get? (L ℓ_ret) = some pin) :
    w.inv ∗ pin.tokOf γt q_ret (L ℓ_ret) ⊢@{IProp GF} (w.deposit ℓ_ret q_ret).inv := by
  unfold inv deposit
  dsimp only
  iintro ⟨⟨Hheld, Hcol⟩, Htok⟩
  isplitl [Hheld]; · iexact Hheld
  iapply (InterpAbsLoanShrIn_cons S L γt (ℓ_ret, q_ret) w.retCollected).mpr
  rw [hS]; iframe Htok Hcol

/-- Fire `w.wand` once `w.retCollected` is a permutation of `w.retLoans`, releasing `w.inTokensProp`. -/
theorem fire {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (w : CallShrRegionWand T GF Eff pc S L γt) (hperm : w.retCollected.Perm w.retLoans) :
    w.inv ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> NaPool γt (↑unsyncN) ∗ w.inTokensProp := by
  unfold inv
  iintro ⟨⟨Hheld, Hcol⟩, Hpool⟩
  ihave H1 := w.wand $$ Hheld
  ihave H2 := H1 $$ Hpool
  iapply H2
  unfold InterpAbsLoanShrIn
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1
  iexact Hcol

end CallShrRegionWand

/-- Sub-pinning parking entry for `M49b` `expandSymRefShr_subpin` (`OwnValSplitShr.lean:1645`):
    records the split of `e_full` (`Γ_symB`) vs `e_half` (`Γ_symB_free`) and witnesses
    `subpinShrTok_recombine` restoring `pin_old.tokOf γt q_old ℓ_old_phys` from `1` of `ℓ_phys_sub`. -/
structure SubpinShrParkEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) : Type 2 where
  σ          : SymId
  ℓ_phys_sub : LLBC.Loan
  ℓ_old_phys : LLBC.Loan
  q_old      : Qp
  pin_old    : ShrLoanPinEntry T GF Eff pc
  e_full     : SymBValEntry
  e_half     : SymBValEntry
  pin_sub    : ShrLoanPinEntry T GF Eff pc
  hpin_sub   : S.get? ℓ_phys_sub = some pin_sub
  hrecombine :
    pin_sub.tokOf γt 1 ℓ_phys_sub ⊢@{IProp GF} pin_old.tokOf γt q_old ℓ_old_phys

/-- Decoupling bag storing all active `CallShrRegionWand`s and `SubpinShrParkEntry`s in `CharonStateWit`. -/
structure CallShrWandsBag (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) : Type 2 where
  wands   : List (CallShrRegionWand T GF Eff pc S L γt)
  subpins : List (SubpinShrParkEntry T GF Eff pc S γt)

namespace CallShrWandsBag

def empty (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    CallShrWandsBag T GF Eff pc S L γt where
  wands := []
  subpins := []

noncomputable def inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) : IProp GF :=
  [∗list] w ∈ bag.wands, w.inv

theorem empty_inv (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    (empty S L γt).inv ⊣⊢@{IProp GF} emp := by
  unfold inv empty; exact BigSepL.bigSepL_nil

theorem pushWand {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (w : CallShrRegionWand T GF Eff pc S L γt) :
    let bag' : CallShrWandsBag T GF Eff pc S L γt := { bag with wands := w :: bag.wands }
    w.inv ∗ bag.inv ⊣⊢@{IProp GF} bag'.inv := by
  unfold inv; dsimp only
  isplit
  · iintro ⟨Hw, Hbag⟩; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hw Hbag
  · iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hbag⟩; iframe Hw Hbag

theorem fireAt {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {pre post : List (CallShrRegionWand T GF Eff pc S L γt)}
    {w : CallShrRegionWand T GF Eff pc S L γt}
    {subpins : List (SubpinShrParkEntry T GF Eff pc S γt)}
    (hperm : w.retCollected.Perm w.retLoans) :
    ({ wands := pre ++ w :: post, subpins := subpins } : CallShrWandsBag T GF Eff pc S L γt).inv ∗
      NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> NaPool γt (↑unsyncN) ∗ w.inTokensProp ∗
        ({ wands := pre ++ post, subpins := subpins } : CallShrWandsBag T GF Eff pc S L γt).inv := by
  unfold inv; dsimp only
  iintro ⟨Hbag, Hpool⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hbag with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hw, Hpost⟩
  imod (w.fire hperm) $$ [Hw Hpool] with ⟨Hpool', Hin⟩
  · iframe Hw Hpool
  imodintro; iframe Hpool' Hin
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  iframe Hpre Hpost

theorem depositAt {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {pre post : List (CallShrRegionWand T GF Eff pc S L γt)}
    {w : CallShrRegionWand T GF Eff pc S L γt}
    {subpins : List (SubpinShrParkEntry T GF Eff pc S γt)}
    {ℓ_ret : LLBC.Loan} {q_ret : Qp} {pin : ShrLoanPinEntry T GF Eff pc}
    (hS : S.get? (L ℓ_ret) = some pin) :
    ({ wands := pre ++ w :: post, subpins := subpins } : CallShrWandsBag T GF Eff pc S L γt).inv ∗
      pin.tokOf γt q_ret (L ℓ_ret) ⊢@{IProp GF}
      ({ wands := pre ++ (w.deposit ℓ_ret q_ret) :: post, subpins := subpins } :
        CallShrWandsBag T GF Eff pc S L γt).inv := by
  unfold inv; dsimp only
  iintro ⟨Hbag, Htok⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hbag with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hw, Hpost⟩
  ihave Hw' := (w.deposit_inv hS) $$ [Hw Htok]
  · iframe Hw Htok
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hpre]; · iexact Hpre
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  iframe Hw' Hpost

/-- Pure coherence linking `Γ_symB` (ledger accounting) and `Γ_symB_free` (unwrapped DAG)
    modulo active `subpins` (`σ ↦ e_full` vs `e_half`). -/
def symBFreeCoherent {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Γ_symB Γ_symB_free : SymBValEnv) (bag : CallShrWandsBag T GF Eff pc S L γt) : Prop :=
  (bag.subpins.map (·.σ)).Nodup ∧
  ∀ σ : SymId,
    (∀ s ∈ bag.subpins, s.σ ≠ σ → Γ_symB_free.get? σ = Γ_symB.get? σ) ∧
    (∀ s ∈ bag.subpins, s.σ = σ →
      Γ_symB.get? σ = some s.e_full ∧ Γ_symB_free.get? σ = some s.e_half)

/-- Pure coherence linking `F_abs` (ledger accounting) and `F_abs_free` (unwrapped DAG)
    modulo active `parkedIn` slots in `bag.wands`. -/
def fAbsFreeCoherent {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω : SymState) (F_abs F_abs_free : AbsId → List AbsEntryFrac)
    (bag : CallShrWandsBag T GF Eff pc S L γt) : Prop :=
  ∀ A ∈ Ω.abs,
    (F_abs A.id).length = A.entries.length ∧
    (F_abs_free A.id).length = A.entries.length ∧
    ∀ idx : Nat, ∀ e ∈ A.entries[idx]?,
      match e with
      | .borrowShr ℓ_in _ =>
        ((F_abs_free A.id)[idx]? = (F_abs A.id)[idx]?) ∨
        (∃ w ∈ bag.wands, ∃ p ∈ w.parkedIn,
          p.aid = A.id ∧ p.ℓ_in = ℓ_in ∧ p.isCancelled = false ∧
          (F_abs A.id)[idx]? = some (.shr p.q_in) ∧ (F_abs_free A.id)[idx]? = some .none)
      | _ => (F_abs_free A.id)[idx]? = (F_abs A.id)[idx]?

end CallShrWandsBag

end CallShrWandsBagSection

/-! ### 4d. `FullRootLoanMapInj` (`AbsHostedLoanShrPA` + `ExtMutInState`) -/

section FullRootLoanMapInjSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- An external caller mutable borrow `ℓ ∈ ext.mutLoans` whose `.borrowMut ℓ` exists
    anywhere in `Ω` (locals, anons, `canEnd = true` abstractions, or `canEnd = false` `A_ext`). -/
def ExtMutInState (ext : ExtSigEnv) (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ℓ ∈ ext.mutLoans ∧ Ω.containsBorrowMut ℓ

theorem extMutInState_of_extMutInNonEndAbs {ext : ExtSigEnv} {Ω : SymState} {ℓ : LLBC.Loan}
    (h : ExtMutInNonEndAbs ext Ω ℓ) : ExtMutInState ext Ω ℓ :=
  ⟨h.1, let ⟨A, hA, _, hbm⟩ := h.2; Or.inr (Or.inr ⟨A, hA, hbm⟩)⟩

/-- Extended physical root loans (`SymHole`-hosted `.loanShr`, `Ω.abs`-hosted `.loanShr` including
    `expandSymRefShr_subpin`, `'static` globals, `SymHole`-hosted `.loanMut`, and `ExtMutInState`). -/
def IsFullPhysicalRootLoan (ext : ExtSigEnv) (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  SymHoleHostedLoanShr Ω ℓ ∨
  AbsHostedLoanShrPA Ω ℓ ∨
  (Ω.getStaticLoan? ℓ).isSome = true ∨
  SymHoleHostedLoanMut Ω ℓ ∨
  ExtMutInState ext Ω ℓ

/-- Full physical-root-loan injectivity of `L` (extending `RootLoanMapInj` with `AbsHostedLoanShrPA`
    and full-state `ExtMutInState`). -/
structure FullRootLoanMapInj (ext : ExtSigEnv) (Ω : SymState)
    (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) : Prop where
  staticId : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → L ℓ = ℓ
  rootInj : ∀ ℓ₁ ℓ₂,
    IsFullPhysicalRootLoan ext Ω ℓ₁ → IsFullPhysicalRootLoan ext Ω ℓ₂ → L ℓ₁ = L ℓ₂ → ℓ₁ = ℓ₂
  nonStaticDisj :
    ∀ ℓ, (SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShrPA Ω ℓ ∨
          SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ) →
      ∀ e ∈ sglob.entries, L ℓ ≠ e.staticLoan

namespace FullRootLoanMapInj

theorem empty (ext : ExtSigEnv) (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    FullRootLoanMapInj ext SymState.empty sglob L where
  staticId _ _ h := by simp at h
  rootInj ℓ₁ _ h1 := by
    exfalso
    rcases h1 with ⟨h, _, hr⟩ | ⟨A, hA, _⟩ | hst | ⟨h, _, hr⟩ | ⟨_, hbm⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases hA
    · simp at hst
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · rcases hbm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
      · simp [SymState.getLocal?, SymState.empty] at hx
      · simp [SymState.getAnon?, SymState.empty] at hu
      · cases hA
  nonStaticDisj ℓ h := by
    exfalso
    rcases h with ⟨h, _, hr⟩ | ⟨A, hA, _⟩ | ⟨h, _, hr⟩ | ⟨_, hbm⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases hA
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · rcases hbm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
      · simp [SymState.getLocal?, SymState.empty] at hx
      · simp [SymState.getAnon?, SymState.empty] at hu
      · cases hA

theorem toRootLoanMapInj {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L) : RootLoanMapInj ext Ω sglob L where
  staticId := hf.staticId
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have lift : ∀ {ℓ}, IsPhysicalRootLoan ext Ω ℓ → IsFullPhysicalRootLoan ext Ω ℓ := by
      intro ℓ h
      rcases h with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (extMutInState_of_extMutInNonEndAbs h4))))
    exact hf.rootInj ℓ₁ ℓ₂ (lift h1) (lift h2) heq
  nonStaticDisj ℓ hns e he := by
    refine hf.nonStaticDisj ℓ ?_ e he
    rcases hns with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (extMutInState_of_extMutInNonEndAbs h3)))

theorem mono {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L)
    (hstatEq : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty)
    (hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext Ω' ℓ → IsFullPhysicalRootLoan ext Ω ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ AbsHostedLoanShrPA Ω' ℓ ∨
        SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShrPA Ω ℓ ∨
        SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ)) :
    FullRootLoanMapInj ext Ω' sglob L where
  staticId ℓ ty h := hf.staticId ℓ ty (hstatEq ℓ ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he

theorem alias_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L) (ℓ_fresh ℓ₀ : LLBC.Loan)
    (hnotRoot : ¬ IsFullPhysicalRootLoan ext Ω' ℓ_fresh)
    (hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext Ω' ℓ → IsFullPhysicalRootLoan ext Ω ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ AbsHostedLoanShrPA Ω' ℓ ∨
        SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShrPA Ω ℓ ∨
        SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hstatEq : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty) :
    FullRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_fresh then L ℓ₀ else L ℓ') where
  staticId ℓ ty h := by
    have hne : ℓ ≠ ℓ_fresh := fun heq => hnotRoot (heq ▸ Or.inr (Or.inr (Or.inl (by simp [h]))))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.staticId ℓ ty (hstatEq ℓ ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h1)
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h2)
    simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
    exact hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := by
    have hr : IsFullPhysicalRootLoan ext Ω' ℓ := by
      rcases hns with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    have hne : ℓ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ hr)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he

theorem fresh_root_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_phys : LLBC.Loan)
    (hfreshRoot : ¬ IsFullPhysicalRootLoan ext Ω ℓ_new)
    (hnewNotStat : ∀ ty, Ω'.getStaticLoan? ℓ_new ≠ some ty)
    (hphysFresh : ∀ ℓ, IsFullPhysicalRootLoan ext Ω ℓ → L ℓ ≠ ℓ_phys)
    (hphysNonStat : ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan)
    (hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext Ω' ℓ → ℓ = ℓ_new ∨ IsFullPhysicalRootLoan ext Ω ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ AbsHostedLoanShrPA Ω' ℓ ∨
        SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      ℓ = ℓ_new ∨
        (SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShrPA Ω ℓ ∨
          SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hstatEq : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty) :
    FullRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_new then ℓ_phys else L ℓ') where
  staticId ℓ ty h := by
    have hne : ℓ ≠ ℓ_new := fun heq => hnewNotStat ty (heq ▸ h)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.staticId ℓ ty (hstatEq ℓ ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    rcases hsubRoot ℓ₁ h1 with rfl | h1' <;> rcases hsubRoot ℓ₂ h2 with rfl | h2'
    · rfl
    · have hne2 : ℓ₂ ≠ ℓ₁ := fun h => hfreshRoot (h ▸ h2')
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne2] at heq
      exact absurd heq.symm (hphysFresh ℓ₂ h2')
    · have hne1 : ℓ₁ ≠ ℓ₂ := fun h => hfreshRoot (h ▸ h1')
      simp only [beq_false_of_ne hne1, beq_self_eq_true, ↓reduceIte] at heq
      exact absurd heq (hphysFresh ℓ₁ h1')
    · have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfreshRoot (h ▸ h1')
      have hne2 : ℓ₂ ≠ ℓ_new := fun h => hfreshRoot (h ▸ h2')
      simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
      exact hf.rootInj ℓ₁ ℓ₂ h1' h2' heq
  nonStaticDisj ℓ hns e he := by
    rcases hsubNonStat ℓ hns with rfl | hns'
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hphysNonStat e he
    · have hr : IsFullPhysicalRootLoan ext Ω ℓ := by
        rcases hns' with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
      have hne : ℓ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hr)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hf.nonStaticDisj ℓ hns' e he

end FullRootLoanMapInj

end FullRootLoanMapInjSection

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (κ : InstCtx T GF pc (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (P : IProp GF) :
    LUpd1Steps 0 κ γt γf ⊤ F P = LUpd1 κ γt γf ⊤ F P := by
  exact LUpd1Steps_zero_eq κ γt γf ⊤ F P

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ext : ExtSigEnv) (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    RootLoanMapInj ext SymState.empty sglob L :=
  (FullRootLoanMapInj.empty ext sglob L).toRootLoanMapInj

private example {Ω : SymState} (hp : AbsBorrowMutPlain Ω)
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {ℓ : LLBC.Loan} {snap : SymVal}
    (hns : (SymLoanTarget.absHole aid idx C).insideLoanShr = false)
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap)) :
    C = .hole :=
  (hp.absHole_loanShr_eq_hole hns hread).1

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
  (CallShrWandsBag.empty S L γt).inv ⊣⊢@{IProp GF} emp :=
  CallShrWandsBag.empty_inv S L γt

private example := @OwnAnonPolyVals_focus_hole_acc
private example := @OwnAnonPolyVals_borrowMut_extract
private example := @OwnAnonPolyVals_borrowMut_unsized_extract
private example := @LocalShrSidecar.Covers.retargetRoot
private noncomputable example := @AbsShrSidecarEntry.mkOfCurrent
private example := @AbsShrSidecar.Covers.retargetRoot
private example := @AbsShrSidecar.Covers.substSymB

end SanityCanaries

end Aeneas.IrisWP

