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
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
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
  refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m)
    (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some],
      cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', v'⟩ => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (⟨rfl, rfl⟩ | hmem)
    · exact hm
    · split at hmem; { cases hmem }; { exact hmem }
private theorem pa_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v))
    (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone],
      cntExtTreeMap_toList_nodup m⟩) fun ⟨k', v'⟩ => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro hk'; by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'; exact Or.inl (hk' ▸ rfl)
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr hk'
  · rintro (⟨rfl, rfl⟩ | hmem)
    · simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; rw [hnone] at hmem; cases hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; exact hmem
private theorem pa_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v_new))
    (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some],
      cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', v'⟩ => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'; exact Or.inl (hk' ▸ rfl)
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (⟨rfl, rfl⟩ | hmem)
    · simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem; exact hmem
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
    partitioned by `anonApp? u : Option TyApp` against `AnonMutSlot` (`OwnStateSlotRes.lean:1551`):
    - Mode B (`some τ_u, some t_u`): owns `⌜SymTyAppCompat env τ_u t_u⌝ ∗ ownValNoAddrAppOpt ...`
      (while `AnonMutSlot` emits `emp`).
    - Mode A (`some _, none`): emits `iprop(emp)` (while `AnonMutSlot` owns `AnonValMutPayloads`). -/
noncomputable def OwnAnonPolySlot (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (u : LLBC.Unnamed) (_v_sym : SymVal) : IProp GF :=
  match anonTy? u, anonApp? u with
  | some τ_u, some t_u =>
    iprop(⌜SymTyAppCompat env τ_u t_u⌝ ∗
      ownValNoAddrAppOpt env.hκ.toInstCtx γt t_u (llbcAnon u))
  | some _, none => iprop(emp)
  | none, _ => iprop(⌜False⌝)

@[simp] theorem OwnAnonPolySlot_eq_emp_of_anonApp_none (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    (llbcAnon : LLBC.Unnamed → LLBCVal) {u : LLBC.Unnamed} {τ_u : SymTy}
    (hτ : anonTy? u = some τ_u) (ht : anonApp? u = none) (v_sym : SymVal) :
    OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym = iprop(emp) := by
  simp [OwnAnonPolySlot, hτ, ht]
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
  unfold OwnAnonPolyVals SymState.empty; rw [cntExtTreeMap_empty_toList]; exact BigSepL.bigSepL_nil
theorem OwnAnonPolyVals_eq_emp_of_anonApp_none (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    (hmodeA : ∀ u v, Ω.getAnon? u = some v → (anonTy? u).isSome = true ∧ anonApp? u = none) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊣⊢@{IProp GF} emp := by
  unfold OwnAnonPolyVals
  have haux : ∀ xs : List (LLBC.Unnamed × SymVal), (∀ p ∈ xs, (anonTy? p.1).isSome = true ∧ anonApp? p.1 = none) →
      (iprop([∗list] p ∈ xs, OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon p.1 p.2) ⊣⊢@{IProp GF} emp) := by
    intro xs; induction xs with | nil => intro _; exact BigSepL.bigSepL_nil | cons hd tl ih =>
      intro hxs; obtain ⟨hτ_some, ht_none⟩ := hxs hd (.head _)
      cases hτ : anonTy? hd.1 with | none => simp [hτ] at hτ_some | some τ_u =>
        refine BigSepL.bigSepL_cons.trans ?_
        rw [OwnAnonPolySlot_eq_emp_of_anonApp_none env γt llbcAnon hτ ht_none hd.2]
        exact BI.emp_sep.trans (ih (fun p hp => hxs p (.tail _ hp)))
  exact haux Ω.anons.toList fun ⟨u, v⟩ hm => hmodeA u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm)
theorem OwnAnonPolyVals_congr_llbc (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal} (Ω : SymState)
    (hl : ∀ u v, Ω.getAnon? u = some v → llbcAnon₁ u = llbcAnon₂ u) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon₁ Ω ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon₂ Ω := by
  unfold OwnAnonPolyVals; constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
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
  unfold OwnAnonPolyVals; constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · rw [OwnAnonPolySlot_congr_ctx env γt u v (hτ u v hu) (ht u v hu) (hl u v hu)]
  · rw [OwnAnonPolySlot_congr_ctx env γt u v (hτ u v hu).symm (ht u v hu).symm (hl u v hu).symm]
theorem OwnAnonPolyVals_insert_fresh (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) {u : LLBC.Unnamed} (v_sym : SymVal) (hnone : Ω.getAnon? u = none) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.setAnon u v_sym) ⊣⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym ∗ OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  unfold OwnAnonPolyVals; exact (BigSepL.bigSepL_perm (pa_extTreeMap_insert_none_perm Ω.anons v_sym hnone)).trans BigSepL.bigSepL_cons
theorem OwnAnonPolyVals_extract (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊣⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym ∗ OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) := by
  unfold OwnAnonPolyVals; exact (BigSepL.bigSepL_perm (pa_extTreeMap_erase_cons_perm Ω.anons hsome)).trans BigSepL.bigSepL_cons
theorem OwnAnonPolyVals_erase (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF} OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) := by
  iintro H; icases (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).mp $$ H with ⟨_, H'⟩; iexact H'
theorem OwnAnonPolyVals_eraseAll (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF} OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon { Ω with anons := ∅ } := by
  unfold OwnAnonPolyVals; rw [cntExtTreeMap_empty_toList]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
private theorem erased_anons_poly_congr_llbc (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (u : LLBC.Unnamed) (v_llbc' : LLBCVal) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.eraseAnon u) := by
  unfold OwnAnonPolyVals; apply BigSepL.bigSepL_mono; intro _ ⟨w, v⟩ hmem
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases hwu : w = u
  · subst hwu; simp at hm'
  · rw [OwnAnonPolySlot_congr_llbc env γt anonTy? anonApp? (llbcAnon₂ := fun z => if z = u then v_llbc' else llbcAnon z) v (by simp [hwu])]
theorem OwnAnonPolyVals_update (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_sym ∗
      (∀ (v' : SymVal) (v_llbc' : LLBCVal),
        OwnAnonPolySlot env γt anonTy? anonApp? (fun w => if w = u then v_llbc' else llbcAnon w) u v' -∗
        OwnAnonPolyVals env γt anonTy? anonApp? (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.setAnon u v')) := by
  refine (OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hsome).1.trans ?_
  iintro ⟨Hu, Hrest⟩; isplitl [Hu]; { iexact Hu }; iintro %v' %v_llbc' Hu'
  ihave Hrest' := erased_anons_poly_congr_llbc env γt anonTy? anonApp? llbcAnon Ω u v_llbc' $$ Hrest
  unfold OwnAnonPolyVals; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
  iapply (BigSepL.bigSepL_perm (pa_extTreeMap_insert_some_perm Ω.anons v' hsome)).mpr
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hu' Hrest'
theorem OwnAnonPolyVals_substLoan (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  unfold OwnAnonPolyVals; simp only [SymState.substLoan]
  refine (BigSepL.bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old))).trans ?_
  rw [BigSepL.bigSepL_map]; exact BIBase.BiEntails.rfl
theorem OwnAnonPolyVals_substSymB (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (σ_new σ_old : SymId) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.substSymB σ_new σ_old) ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  unfold OwnAnonPolyVals; simp only [SymState.substSymB]
  refine (BigSepL.bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old))).trans ?_
  rw [BigSepL.bigSepL_map]; exact BIBase.BiEntails.rfl
theorem OwnAnonPolyVals_absPerm (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) {Ω₁ Ω₂ : SymState} (han : Ω₁.anons = Ω₂.anons) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω₁ = OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω₂ := by
  unfold OwnAnonPolyVals; rw [han]
private theorem pa_erased_anons_congr_ctx (env : HiTypeEnv T GF Eff pc)
    (L L' : LLBC.Loan → LLBC.Loan) (Γ Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (u : LLBC.Unnamed)
    (F_u' : BorShrFracMap) (v_u' : LLBCVal)
    (her : ∀ w v_w, (Ω.eraseAnon u).getAnon? w = some v_w →
      (∀ ℓ', v_w.containsLoan ℓ' = true → L' ℓ' = L ℓ') ∧
      (∀ σ, v_w.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
      (∀ σ, v_w.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
      (∀ σ e, v_w.containsSymB σ = true → Γ_symB.get? σ = some e →
        (∀ ℓ', (e.valSym.containsLoan ℓ' = true ∨ e.inner.containsLoan ℓ' = true) → L' ℓ' = L ℓ') ∧
        (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
        (∀ ℓ', (e.valSym.containsLoanShr ℓ' = true ∨ e.valSym.containsBorrowShrRes ℓ' = true ∨
            e.inner.containsLoanShr ℓ' = true ∨ e.inner.containsBorrowShrRes ℓ' = true) →
          S'.get? (L' ℓ') = S.get? (L ℓ'))) ∧
      (∀ ℓ', (v_w.containsLoanShr ℓ' = true ∨ v_w.containsBorrowShrRes ℓ' = true) →
        S'.get? (L' ℓ') = S.get? (L ℓ'))) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
      OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy?
        (fun w => if w = u then F_u' else F_anon w)
        (fun w => if w = u then v_u' else llbcAnon w) (Ω.eraseAnon u) := by
  unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨w, v_w⟩ hmem
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases hwu : w = u
  · subst hwu; simp at hm'
  · have hget_er : (Ω.eraseAnon u).getAnon? w = some v_w := by
      dsimp only [SymState.getAnon?, SymState.eraseAnon]; rw [Std.ExtTreeMap.getElem?_erase]; exact hm'
    obtain ⟨hLw, hΓw, hΓBw, hExtw, hSw⟩ := her w v_w hget_er
    rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon
      (llbcAnon₂ := fun w => if w = u then v_u' else llbcAnon w) v_w (by simp [hwu])]
    exact (OwnAnonSlot_congr_ctx env γt (fun w => if w = u then v_u' else llbcAnon w) w v_w rfl
      (fun ℓ' hl => (hLw ℓ' hl).symm) (fun σ hs => (hΓw σ hs).symm) (fun σ hs => (hΓBw σ hs).symm)
      (fun σ e hs hgB => have ⟨h1, h2, h3⟩ := hExtw σ e hs hgB
        ⟨fun ℓ' h => (h1 ℓ' h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ' h => (h3 ℓ' h).symm⟩)
      (fun ℓ' ho => (hSw ℓ' ho).symm) (fun p ℓ' => by simp [hwu])).1
/-- Joint 1-hole focus/update across `OwnAnonSlots` and `OwnAnonPolyVals` for any Mode-B `.anonHole u C`
    (`(anonApp? u).isSome = true`) with `C.insideLoanShr = false`, `SymCtxTraversesSized env C τ_u`,
    and `llbcAnon u ≠ .bot`. -/
theorem OwnAnonPolyVals_focus_hole_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {C : SymValCtx} {v_sym v_hole : SymVal}
    (hsome : Ω.getAnon? u = some v_sym) (happ : (anonApp? u).isSome = true)
    (hplug : v_sym = C.plug v_hole)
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
                (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ) ∧
                (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
                    e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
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
    | none => simp [ht] at happ
    | some t_u =>
      irevert Hu_pl; dsimp only [OwnAnonPolySlot]
      iintro ⟨%hcomp_u, Hna⟩
      irevert Hna; rw [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
      icases (OwnValNoAddr_hole_acc_any env L Γ Γ_symB S γt hns (hsz τ_u hτ) hcomp_u hplug) $$
        [Hna Hu_fr] with ⟨%t', %p?, %τ_sub, %v_sub, %hcomp', #Htr, Ht', Hfrac', Hw_acc⟩
      · iframe Hna Hu_fr
      iexists τ_u, τ_sub, t_u, t', p?, v_sub
      isplitr; { ipureintro; exact ⟨rfl, rfl, hcomp_u, hcomp'⟩ }
      isplitr; { iexact Htr }
      isplitl [Ht']; { iexact Ht' }
      isplitl [Hfrac']; { iexact Hfrac' }
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %⟨hctx, her_pres⟩ Hu_pl' Hu_fr'
      icases Hw_acc $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl' Hu_fr' with
        ⟨%v_llbc', Hna', Hfrac_out⟩
      iexists v_llbc'
      let llbcAnon' := fun w => if w = u then v_llbc' else llbcAnon w
      let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
      ihave Hslots_er' := pa_erased_anons_congr_ctx env L L' Γ Γ' Γ_symB Γ_symB' S S' γt
        anonTy? F_anon llbcAnon Ω u ((F_anon u).plugCtx C F_hole') v_llbc' her_pres $$ Hslots_er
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
          isplitr; { ipureintro; exact hcomp_u }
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
/-- Extract `(L ℓ ↦addr p_bor) ∗ ownPlace ... p_bor v_in` from a Mode-B `.anonHole u .hole`
    (`(anonApp? u).isSome = true`) storing `SymVal.borrowMut ℓ v_hole`
    (discharging `llbcAnon u ≠ .bot` automatically). -/
theorem OwnAnonPolyVals_borrowMut_extract (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {v_hole : SymVal}
    (hsome : Ω.getAnon? u = some (.borrowMut ℓ v_hole))
    (happ : (anonApp? u).isSome = true)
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
                (∀ ℓ', (e.valSym.containsLoan ℓ' = true ∨ e.inner.containsLoan ℓ' = true) → L' ℓ' = L ℓ') ∧
                (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ', (e.valSym.containsLoanShr ℓ' = true ∨ e.valSym.containsBorrowShrRes ℓ' = true ∨
                    e.inner.containsLoanShr ℓ' = true ∨ e.inner.containsBorrowShrRes ℓ' = true) →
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
    | none => simp [ht] at happ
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
        isplitr; { ipureintro; exact ⟨rfl, rfl, hcomp_u, hc', hv_eq, huns⟩ }
        isplitr; { iexact Haddr }
        isplitl [Ht']; { iexact Ht' }
        isplitl [Hfr']; { iexact Hfr' }
        iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %⟨hL', her_pres⟩ Hu_pl' Hu_fr'
        ihave ⟨Hna_out, Hfr_out⟩ := Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hL' Hu_pl' Hu_fr'
        let llbcAnon' := fun w => if w = u then LLBCVal.borrowMut (L ℓ) v_in' else llbcAnon w
        let F_anon' := fun w => if w = u then (F_anon u).plugCtx (.borrowMut ℓ .hole) F_in' else F_anon w
        ihave Hslots_er' := pa_erased_anons_congr_ctx env L L' Γ Γ' Γ_symB Γ_symB' S S' γt
          anonTy? F_anon llbcAnon Ω u ((F_anon u).plugCtx (.borrowMut ℓ .hole) F_in')
          (.borrowMut (L ℓ) v_in') her_pres $$ Hslots_er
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
            isplitr; { ipureintro; exact hcomp_u }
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
    (happ : (anonApp? u).isSome = true)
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
              (match (generalizing := false) v_hole with | .slice _ es => es.length = N | _ => True) ∧
              (∀ elemMiniTy, I.resolvedTy.ty = .Slice elemMiniTy →
                arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
        I.ownPlace γt p_wide v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u).atInner v_hole innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (v_hole' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ elemTy' es', v_hole' = .slice elemTy' es' →
              (∃ elemTy es, v_hole = .slice elemTy es ∧ es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) ∧
            (∀ w v_w, (Ω.eraseAnon u).getAnon? w = some v_w →
              (∀ ℓ', v_w.containsLoan ℓ' = true → L' ℓ' = L ℓ') ∧
              (∀ σ, v_w.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
              (∀ σ, v_w.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
              (∀ σ e, v_w.containsSymB σ = true → Γ_symB.get? σ = some e →
                (∀ ℓ', (e.valSym.containsLoan ℓ' = true ∨ e.inner.containsLoan ℓ' = true) → L' ℓ' = L ℓ') ∧
                (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ', (e.valSym.containsLoanShr ℓ' = true ∨ e.valSym.containsBorrowShrRes ℓ' = true ∨
                    e.inner.containsLoanShr ℓ' = true ∨ e.inner.containsBorrowShrRes ℓ' = true) →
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
    | none => simp [ht] at happ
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
        isplitr; { ipureintro; exact ⟨rfl, rfl, hcomp_u, hc', hv_eq⟩ }
        isplitr; { iexact Haddr }
        isplitl [Hdisj]
        · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_t, #Hpm, %⟨h1, h2, h3, h4, h5⟩⟩⟩
          · ileft; ipureintro; exact heq
          · iright; iexists p_thin, N, arrMiniTy, id, off
            isplitr; { iexact Ha_t }; isplitr; { iexact Hpm }
            ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
        isplitl [Hpl']; { iexact Hpl' }
        isplitl [Hfr']; { iexact Hfr' }
        iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %⟨hL', hsl_or_meta, her_pres⟩ Hu_pl' Hu_fr'
        have hpres_u := And.intro hL' hsl_or_meta
        ihave ⟨Hna_out, Hfr_out⟩ := Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres_u Hu_pl' Hu_fr'
        let llbcAnon' := fun w => if w = u then LLBCVal.borrowRes ℓ_w else llbcAnon w
        let F_anon' := fun w => if w = u then (F_anon u).plugCtx (.borrowMut ℓ .hole) F_in' else F_anon w
        ihave Hslots_er' := pa_erased_anons_congr_ctx env L L' Γ Γ' Γ_symB Γ_symB' S S' γt
          anonTy? F_anon llbcAnon Ω u ((F_anon u).plugCtx (.borrowMut ℓ .hole) F_in')
          (.borrowRes ℓ_w) her_pres $$ Hslots_er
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
            isplitr; { ipureintro; exact hcomp_u }
            simp only [llbcAnon', ↓reduceIte, ownValNoAddrAppOpt]; iexact Hna_out
          · iexact Hpoly_er'

end OwnAnonPolyValsSection

/-! ## Section 4: `LocalShrSidecar`, `AbsShrSidecar`, `CallShrWandsBag`, & `FullRootLoanMapInj` -/

/-! ### 4a. `LocalShrSidecar` (1-to-1 with `LocalShrLoanLedger`) -/
/-- Whether `e` is a scaled external shared-loan entry (`.hi ... (some _)` or initial half-pin `.compound (.loanMut 0) true ...`). -/
def ShrLoanPinEntry.isScaledHi {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} : ShrLoanPinEntry T GF Eff pc → Bool
  | .hi _ _ _ _ (some _) => true
  | .compound valLlbc true _ _ .. => match valLlbc with | .loanMut 0 => true | _ => false
  | _ => false

def ShrLoanPinEntry.isCallRetHi {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} : ShrLoanPinEntry T GF Eff pc → Bool
  | .hi _ _ _ _ (some _) => true
  | _ => false

theorem ShrLoanPinEntry.isScaledHi_of_isCallRetHi {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {e : ShrLoanPinEntry T GF Eff pc}
    (h : e.isCallRetHi = true) : e.isScaledHi = true := by
  cases e with | hi _ _ _ _ sc => cases sc <;> cases h <;> rfl | compound => cases h

section LocalShrSidecarSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
/-- Context-independent sidecar entry accompanying each `LocalShrLoanLedgerEntry`:
    carries `t_app` + `SymTyAppCompat`, `hdf_compound`, and `unshareApp` returning `ownPlace`
    at `(t_app, place)` and `ownSnapRel` (physical `(ℓ_phys ↦addr place)` is stored in `CallShrWandsBag.addrPins`). -/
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
  hdf_compound : pin.ownsSnap = false → pin.valLlbc.isDeepFreezeVal = true
  hnotScaled   : pin.isScaledHi = false := by rfl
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
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (addrPins? : Option (List (LLBC.Loan × MrPlace)) := none) : Prop :=
  match addrPins? with
  | none =>
    ∀ e ∈ ledger.entries, ∃ s ∈ side.entries,
      s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧ s.place = e.place ∧
      s.τ_snap = e.τ_snap ∧ s.snap = e.snap ∧ s.F_snap = e.F_snap ∧
      s.pin = e.pin ∧ (∀ v, s.ownSnapRel v = e.ownSnapRel v)
  | some pins =>
    (∀ e ∈ ledger.entries, ∃ s ∈ side.entries,
      s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧ s.place = e.place ∧
      s.τ_snap = e.τ_snap ∧ s.snap = e.snap ∧ s.F_snap = e.F_snap ∧
      s.pin = e.pin ∧ (∀ v, s.ownSnapRel v = e.ownSnapRel v)) ∧
    (∀ s ∈ side.entries, (s.ℓ_phys, s.place) ∈ pins)
theorem Covers.to_none {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?) : side.Covers ledger := by
  cases addrPins? with | none => exact hcov | some _ => exact hcov.1
theorem Covers.of_addrPins {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {pins : List (LLBC.Loan × MrPlace)} (hcov : side.Covers ledger) (hpins : ∀ s ∈ side.entries, (s.ℓ_phys, s.place) ∈ pins) :
    side.Covers ledger (some pins) := ⟨hcov, hpins⟩
theorem Covers.empty {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt SymState.empty F_loc F_anon F_abs complSyms}
    (hnil : ledger.entries = []) (addrPins? : Option (List (LLBC.Loan × MrPlace)) := none) :
    (empty env γt).Covers ledger addrPins? := by
  cases addrPins? with
  | none => exact fun _ he => (by rw [hnil] at he; cases he)
  | some _ => exact ⟨fun _ he => (by rw [hnil] at he; cases he), fun _ hs => (by cases hs)⟩
theorem Covers.lookup {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?) {e} (he : e ∈ ledger.entries) :
    ∃ s ∈ side.entries, s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧ s.place = e.place ∧ s.τ_snap = e.τ_snap ∧
      s.snap = e.snap ∧ s.F_snap = e.F_snap ∧ s.pin = e.pin ∧ (∀ v, s.ownSnapRel v = e.ownSnapRel v) :=
  hcov.to_none e he
theorem Covers.mem_addrPins {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {pins : List (LLBC.Loan × MrPlace)} (hcov : side.Covers ledger (some pins)) {s} (hs : s ∈ side.entries) :
    (s.ℓ_phys, s.place) ∈ pins := hcov.2 s hs
def insert {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : LocalShrSidecar T GF Eff pc env γt)
    (s : LocalShrSidecarEntry T GF Eff pc env γt) (hfresh : ∀ s' ∈ side.entries, s'.ℓ_root ≠ s.ℓ_root) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := s :: side.entries
  nodupRoot := List.nodup_cons.mpr ⟨fun hm => by obtain ⟨s', hs', heq⟩ := List.mem_map.mp hm; exact hfresh s' hs' heq, side.nodupRoot⟩
def eraseRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : LocalShrSidecar T GF Eff pc env γt) (ℓ_root : LLBC.Loan) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.filter (fun s => s.ℓ_root != ℓ_root)
  nodupRoot := side.nodupRoot.sublist (List.filter_sublist.map _)
theorem Covers.insert {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?) (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (hfresh : ∀ s' ∈ side.entries, s'.ℓ_root ≠ s.ℓ_root)
    (hmap : ∀ e' ∈ ledger'.entries,
      (s.ℓ_root = e'.ℓ_root ∧ s.ℓ_phys = e'.ℓ_phys ∧ s.place = e'.place ∧ s.τ_snap = e'.τ_snap ∧ s.snap = e'.snap ∧ s.F_snap = e'.F_snap ∧ s.pin = e'.pin ∧ (∀ v, s.ownSnapRel v = e'.ownSnapRel v)) ∨
      ∃ e ∈ ledger.entries, e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧ e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧ e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v))
    (hs_pin : ∀ pins, addrPins? = some pins → (s.ℓ_phys, s.place) ∈ pins := by intro _ h; cases h) :
    (side.insert s hfresh).Covers ledger' addrPins? := by
  have hbase : (side.insert s hfresh).Covers ledger' := fun e' he' => by
    rcases hmap e' he' with hs | ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨s, .head _, hs⟩
    obtain ⟨s', hs', a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov.to_none e he
    exact ⟨s', .tail _ hs', a1.trans h1, a2.trans h2, a3.trans h3, a4.trans h4, a5.trans h5, a6.trans h6, a7.trans h7, fun v => (a8 v).trans (h8 v)⟩
  cases addrPins? with | none => exact hbase | some pins => exact ⟨hbase, fun s' hs' => (List.mem_cons.mp hs').elim (fun | rfl => hs_pin pins rfl) (hcov.2 s')⟩
theorem Covers.eraseRoot {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?) (ℓ_root : LLBC.Loan)
    (hmap : ∀ e' ∈ ledger'.entries, e'.ℓ_root ≠ ℓ_root ∧ ∃ e ∈ ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧ e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧ e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    (side.eraseRoot ℓ_root).Covers ledger' addrPins? := by
  have hbase : (side.eraseRoot ℓ_root).Covers ledger' := fun e' he' => by
    obtain ⟨hne, e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'; obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov.to_none e he
    exact ⟨s, List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr (by rw [a1, h1]; exact hne)⟩,
      a1.trans h1, a2.trans h2, a3.trans h3, a4.trans h4, a5.trans h5, a6.trans h6, a7.trans h7, fun v => (a8 v).trans (h8 v)⟩
  cases addrPins? with | none => exact hbase | some _ => exact ⟨hbase, fun s hs => hcov.2 s (List.mem_filter.mp hs).1⟩
private theorem pa_nodup_retarget {α : Type _} (key : α → LLBC.Loan) (xs : List α) (ℓ_new ℓ_old : LLBC.Loan)
    (hnd : (xs.map key).Nodup) (hfr : ∀ x ∈ xs, key x ≠ ℓ_new) :
    (xs.map fun x => if key x == ℓ_old then ℓ_new else key x).Nodup := by
  induction xs with | nil => exact .nil | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hfr z (.tail _ hz))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hyq⟩; by_cases h1 : key x = ℓ_old <;> by_cases h2 : key y = ℓ_old
    · exact hnd.1 (List.mem_map.mpr ⟨y, hy, h2.trans h1.symm⟩)
    · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2] at hyq; exact hfr y (.tail _ hy) hyq
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at hyq; exact hfr x (.head _) hyq.symm
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h2] at hyq; exact hnd.1 (List.mem_map.mpr ⟨y, hy, hyq⟩)
def retargetRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : LocalShrSidecar T GF Eff pc env γt)
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new) : LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.map fun s =>
    { s with ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root, snap := s.snap.substLoan ℓ_new ℓ_old, F_snap := s.F_snap.renameLoan ℓ_new ℓ_old }
  nodupRoot := by rw [List.map_map]; exact pa_nodup_retarget (·.ℓ_root) side.entries ℓ_new ℓ_old side.nodupRoot hfresh
theorem Covers.retargetRoot {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new)
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e'.ℓ_root = (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧ e'.τ_snap = e.τ_snap ∧
      e'.snap = e.snap.substLoan ℓ_new ℓ_old ∧ e'.F_snap = e.F_snap.renameLoan ℓ_new ℓ_old ∧ e'.pin = e.pin ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v)) :
    (side.retargetRoot ℓ_new ℓ_old hfresh).Covers ledger' addrPins? := by
  have hbase : (side.retargetRoot ℓ_new ℓ_old hfresh).Covers ledger' := fun e' he' => by
    obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'; obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov.to_none e he
    refine ⟨{ s with ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root, snap := s.snap.substLoan ℓ_new ℓ_old, F_snap := s.F_snap.renameLoan ℓ_new ℓ_old },
      List.mem_map_of_mem hs, by dsimp only; rw [a1, h1], a2.trans h2.symm, a3.trans h3.symm, a4.trans h4.symm,
      by dsimp only; rw [a5, h5], by dsimp only; rw [a6, h6], a7.trans h7.symm, fun v => (a8 v).trans (h8 v).symm⟩
  cases addrPins? with | none => exact hbase | some _ => exact ⟨hbase, fun _ hs' => by rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩; exact hcov.2 s hs⟩
def substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : LocalShrSidecar T GF Eff pc env γt) (σ_new σ_old : SymId) :
    LocalShrSidecar T GF Eff pc env γt where
  entries := side.entries.map fun s => { s with snap := s.snap.substSymB σ_new σ_old }
  nodupRoot := by rw [List.map_map]; exact side.nodupRoot
theorem Covers.substSymB {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?) (σ_new σ_old : SymId)
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧ e'.τ_snap = e.τ_snap ∧
      e'.snap = e.snap.substSymB σ_new σ_old ∧ e'.F_snap = e.F_snap ∧ e'.pin = e.pin ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v)) :
    (side.substSymB σ_new σ_old).Covers ledger' addrPins? := by
  have hbase : (side.substSymB σ_new σ_old).Covers ledger' := fun e' he' => by
    obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'; obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov.to_none e he
    exact ⟨{ s with snap := s.snap.substSymB σ_new σ_old }, List.mem_map_of_mem hs,
      a1.trans h1.symm, a2.trans h2.symm, a3.trans h3.symm, a4.trans h4.symm, by dsimp only; rw [a5, h5], a6.trans h6.symm, a7.trans h7.symm, fun v => (a8 v).trans (h8 v).symm⟩
  cases addrPins? with | none => exact hbase | some _ => exact ⟨hbase, fun _ hs' => by rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩; exact hcov.2 s hs⟩
theorem Covers.transport_ledger {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt} {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))} (hcov : side.Covers ledger addrPins?)
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧ e.τ_snap = e'.τ_snap ∧
      e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧ e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    side.Covers ledger' addrPins? := by
  have hbase : side.Covers ledger' := fun e' he' => by
    obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'; obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hcov.to_none e he
    exact ⟨s, hs, a1.trans h1, a2.trans h2, a3.trans h3, a4.trans h4, a5.trans h5, a6.trans h6, a7.trans h7, fun v => (a8 v).trans (h8 v)⟩
  cases addrPins? with | none => exact hbase | some _ => exact ⟨hbase, hcov.2⟩
private theorem pa_reassemble_unshareApp_core {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms) (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (h1 : s.ℓ_phys = e.ℓ_phys) (h2 : s.place = e.place) (h6 : s.pin = e.pin) (h7 : ∀ v, s.ownSnapRel v = e.ownSnapRel v)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.pin.tokOf γt 1 e.ℓ_phys ∗ (s.ℓ_phys ↦addr s.place) ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64]
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
        (if e.pin.ownsSnap then OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v' else iprop(emp)) ∗ NaPool γt F_na := by
  iintro ⟨Htok, #Haddr, Hpool⟩
  have hf_steps : (if s.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app s.pin.valLlbc 64) =
      (if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64) := by rw [h6]
  ihave Hsub : ⌜↑syncN ⊆ E⌝ $$ []; { ipureintro; exact hsub }
  ihave Htok' : s.pin.tokOf γt 1 s.ℓ_phys $$ [Htok]; { rw [h6, h1]; iexact Htok }
  ihave Hsteps := (s.unshareApp E F_na) $$ Hsub Htok' Haddr Hpool; irevert Hsteps; rw [hf_steps]; iintro Hsteps
  iapply (step_fupdN_mono (PROP := IProp GF)
    (P := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ∗
      (if s.pin.ownsSnap then s.ownSnapRel v' else iprop(emp)) ∗ NaPool γt F_na))
    (Q := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
      (if e.pin.ownsSnap then OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v' else iprop(emp)) ∗ NaPool γt F_na)))
  · iintro Hinner; imod Hinner with ⟨%v', %hshr, Hpl, Hsn, Hpool'⟩; imodintro; iexists v'
    isplitr; { ipureintro; rw [← h6]; exact hshr }
    isplitl [Hpl]; { rw [← h2]; iexact Hpl }
    isplitl [Hsn]
    · cases hos : e.pin.ownsSnap with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true => simp only [↓reduceIte]; irevert Hsn; rw [h6, hos]; simp only [↓reduceIte]; rw [h7 v']; iintro Hsn
                iapply (e.ownSnapToFrac v'); iexact Hsn
    · iexact Hpool'
  · iexact Hsteps
/-- Reassemble `1` of `e.pin` when `¬ Ω.containsBorrowShrRes e.ℓ_root` and fire `s.unshareApp`,
    taking `(s.ℓ_phys ↦addr s.place)` explicitly. -/
theorem reassemble_unshareApp_of_not_containsBorrowShrRes
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (h1 : s.ℓ_phys = e.ℓ_phys) (h2 : s.place = e.place) (_h3 : s.τ_snap = e.τ_snap)
    (_h4 : s.snap = e.snap) (_h5 : s.F_snap = e.F_snap) (h6 : s.pin = e.pin)
    (h7 : ∀ v, s.ownSnapRel v = e.ownSnapRel v) (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.retTok ∗ (s.ℓ_phys ↦addr s.place) ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64]
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
        (if e.pin.ownsSnap then OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v' else iprop(emp)) ∗ NaPool γt F_na := by
  have hq1 := e.q_ret_eq_one_of_not_containsBorrowShrRes hno
  unfold LocalShrLoanLedgerEntry.retTok; rw [hq1]
  exact pa_reassemble_unshareApp_core e s h1 h2 h6 h7 E F_na hsub
/-- `activateResBor` reassembly into `s.unshareApp`, taking `(s.ℓ_phys ↦addr s.place)` explicitly. -/
theorem reassemble_unshareApp_activateResBor
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (s : LocalShrSidecarEntry T GF Eff pc env γt)
    (h1 : s.ℓ_phys = e.ℓ_phys) (h2 : s.place = e.place) (h6 : s.pin = e.pin)
    (h7 : ∀ v, s.ownSnapRel v = e.ownSnapRel v) (hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root)
    (q_resBor : Qp) (hres_eq : stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys = q_resBor.val)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys ∗ (s.ℓ_phys ↦addr s.place) ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64]
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
        (if e.pin.ownsSnap then OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v' else iprop(emp)) ∗ NaPool γt F_na := by
  have h1sum := e.optQpVal_q_ret_add_q_resBor_eq_one_of_not_containsBorrowShr hnoShr q_resBor hres_eq
  have htok1 : e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys ⊢@{IProp GF} e.pin.tokOf γt 1 e.ℓ_phys := by
    unfold LocalShrLoanLedgerEntry.retTok; cases hqr : e.q_ret with
    | none => rw [hqr, optQpVal_none, Rat.zero_add] at h1sum; have hq1 : q_resBor = 1 := Subtype.ext h1sum; subst hq1; iintro ⟨_, Ht⟩; iexact Ht
    | some q_r =>
      rw [hqr, optQpVal_some] at h1sum; have hq1 : q_r + q_resBor = 1 := Subtype.ext h1sum
      iintro ⟨H1, H2⟩; have ha := ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q_r q_resBor).mpr; rw [hq1] at ha; iapply ha; iframe H1 H2
  iintro ⟨Hr, Hb, Haddr, Hpool⟩; ihave Htok := htok1 $$ [Hr Hb]; { iframe Hr Hb }
  iapply (pa_reassemble_unshareApp_core e s h1 h2 h6 h7 E F_na hsub); iframe Htok Haddr Hpool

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
theorem AbsBorrowMutPlain.empty : AbsBorrowMutPlain SymState.empty := fun _ h => by cases h
theorem AbsBorrowMutPlain.perm {Ω₁ Ω₂ : SymState} (hp : Ω₁.abs.Perm Ω₂.abs) (h : AbsBorrowMutPlain Ω₁) : AbsBorrowMutPlain Ω₂ := fun A hA => h A (hp.symm.subset hA)
theorem AbsBorrowMutPlain.setLocal {Ω : SymState} (h : AbsBorrowMutPlain Ω) (x : LocalId) (s : LocalSlot) : AbsBorrowMutPlain (Ω.setLocal x s) := h
theorem AbsBorrowMutPlain.eraseLocal {Ω : SymState} (h : AbsBorrowMutPlain Ω) (x : LocalId) : AbsBorrowMutPlain (Ω.eraseLocal x) := h
theorem AbsBorrowMutPlain.setAnon {Ω : SymState} (h : AbsBorrowMutPlain Ω) (u : LLBC.Unnamed) (v : SymVal) : AbsBorrowMutPlain (Ω.setAnon u v) := h
theorem AbsBorrowMutPlain.eraseAnon {Ω : SymState} (h : AbsBorrowMutPlain Ω) (u : LLBC.Unnamed) : AbsBorrowMutPlain (Ω.eraseAnon u) := h
theorem AbsBorrowMutPlain.setStaticLoan {Ω : SymState} (h : AbsBorrowMutPlain Ω) (ℓ : LLBC.Loan) (ty : SymTy) : AbsBorrowMutPlain (Ω.setStaticLoan ℓ ty) := h
theorem AbsBorrowMutPlain.substLoan {Ω : SymState} (h : AbsBorrowMutPlain Ω) (ℓ_new ℓ_old : LLBC.Loan) : AbsBorrowMutPlain (Ω.substLoan ℓ_new ℓ_old) := by
  intro A hA ℓ v hv; simp only [SymState.substLoan, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
  simp only [RegionAbs.substLoan, List.mem_map] at hv; rcases hv with ⟨e, he, hsub⟩
  cases e with
  | borrowMut ℓ₀ v₀ =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at hsub
    obtain ⟨t, rfl⟩ := h A₀ hA₀ ℓ₀ v₀ he; exact ⟨t, by simpa [SymVal.substLoan] using hsub.2.symm⟩
  | _ => cases hsub
theorem AbsBorrowMutPlain.substSymB {Ω : SymState} (h : AbsBorrowMutPlain Ω) (σ_new σ_old : SymId) : AbsBorrowMutPlain (Ω.substSymB σ_new σ_old) := by
  intro A hA ℓ v hv; simp only [SymState.substSymB, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
  simp only [RegionAbs.substSymB, List.mem_map] at hv; rcases hv with ⟨e, he, hsub⟩
  cases e with
  | borrowMut ℓ₀ v₀ =>
    simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at hsub
    obtain ⟨t, rfl⟩ := h A₀ hA₀ ℓ₀ v₀ he; exact ⟨t, by simpa [SymVal.substSymB] using hsub.2.symm⟩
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
  cases hv : Ω.findAbs? aid with
  | none => rw [hv] at hread; cases hread
  | some A =>
    rw [hv] at hread; dsimp only at hread
    have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hv
    have hid : A.id = aid := by
      unfold SymState.findAbs? at hv
      generalize Ω.abs = xs at hv; induction xs with | nil => simp at hv | cons B Bs ih =>
        simp only [List.find?_cons] at hv; cases hb : B.id == aid <;> simp only [hb] at hv
        · exact ih hv
        · cases hv; exact beq_iff_eq.mp hb
    cases he : A.entries[idx]? with
    | none => rw [he] at hread; cases hread
    | some e =>
      rw [he] at hread; dsimp only at hread; cases hlv : e.loanVal? with
      | none => rw [hlv] at hread; cases hread
      | some v_root =>
        rw [hlv] at hread; simp only [Option.bind_some] at hread
        cases C with
        | hole =>
          simp only [SymValCtx.extract?, Option.some.injEq] at hread; subst hread
          cases e <;> simp [AbsProjEntry.loanVal?] at hlv; rw [hlv.1, hlv.2] at he; exact ⟨rfl, A, hA, hid, he⟩
        | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
        | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ | box _ =>
          cases e <;> simp [AbsProjEntry.loanVal?] at hlv <;> subst hlv <;> simp [SymValCtx.extract?] at hread
        | borrowMut _ C_i =>
          cases e with
          | borrowMut ℓ' v' =>
            dsimp only [AbsProjEntry.loanVal?] at hlv; cases hlv
            obtain ⟨t, rfl⟩ := hp A hA ℓ' v' (List.mem_of_getElem? he)
            simp only [SymValCtx.extract?] at hread; cases C_i <;> simp [SymValCtx.extract?] at hread
          | _ => simp [AbsProjEntry.loanVal?] at hlv <;> subst hlv <;> simp [SymValCtx.extract?] at hread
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
      | .slice _ es => es.length = N | _ => True) ↔
      (match v with
      | .slice _ es => es.length = N | _ => True) := by
  cases v with
  | slice _ es => rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn, List.length_map]
  | _ => rw [SymVal.substSymB.eq_def]; try (dsimp only; first | exact Iff.rfl | (split <;> exact Iff.rfl))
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
      simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr; rw [SymVal.substSymB.eq_def]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB' S γt F (if σ == σ_old then σ_new else σ) τ_b τ v_llbc).trans
        (.trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm)
      rw [hΓ' σ hfr.symm]
      isplit <;> iintro ⟨%e, %hg, H, Hin⟩ <;> iexists e <;> (isplitr; { ipureintro; exact hg })
      · isplitl [H]
        · iapply (ownValLoanFracCore_congr_ctx env γt false (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' hs' => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun σ' _ hs' _ => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact H
        · iapply (OwnSymBInner_congr_ctx env (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) γt e.inner e.valSym e.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hin
      · isplitl [H]
        · iapply (ownValLoanFracCore_congr_ctx env γt false (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' hs' => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun σ' _ hs' _ => False.elim (by rw [pa_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun _ _ => rfl) (fun _ _ => rfl)).2; iexact H
        · iapply (OwnSymBInner_congr_ctx env (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) γt e.inner e.valSym e.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2; iexact Hin
    | F, .box inner, τ, v_llbc, hfr => by
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.box inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB]) (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy => cases v_llbc with
        | box p_heap inner_v =>
          exact (OwnValLoanFrac_box_iff env L Γ Γ_symB' S γt F _ innerTy p_heap inner_v).trans
            ((OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F.atInner inner innerTy inner_v
              (by simpa [SymVal.containsSymB] using hfr)).trans
              (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).symm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr => by
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.borrowMut ℓ inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB]) (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k => cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun v_in => OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F.atInner inner innerTy v_in (by simpa [SymVal.containsSymB] using hfr)
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB' S γt F ℓ _ ρ innerTy v_llbc huns).trans
              (.trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm)
            isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; { ipureintro; exact hv })
            · iapply (ih v_in).mp; iexact H
            · iapply (ih v_in).mpr; iexact H
          | true => cases hsem : env.resolveSem? innerTy with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte, hsem]; exact .rfl
            | some I =>
              have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB' S γt F ℓ _ ρ innerTy v_llbc hsem hunsized).trans
                (.trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm)
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; { ipureintro; exact hv }) <;> (isplitr; { iexact Ha })
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; { iexact Ht }; isplitr; { iexact Hpm }
                    ipureintro; exact ⟨hmeta, hw, hal, (pa_substSymB_slice_match_iff σ_new σ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; { iexact Hpl }; iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; { iexact Ht }; isplitr; { iexact Hpm }
                    ipureintro; exact ⟨hmeta, hw, hal, (pa_substSymB_slice_match_iff σ_new σ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; { iexact Hpl }; iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def]; cases hp : S.get? (L ℓ) with
      | none =>
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB' S γt F ℓ _ τ v_llbc hp).trans
          (.trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm)
        have ih := fun u_s => OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F.atInner snap τ u_s (by simpa [SymVal.containsSymB] using hfr)
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e => cases hos : e.ownsSnap with
        | true => exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB' S γt F ℓ _ τ v_llbc hp hos).trans (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
        | false =>
          exact (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB' S γt F ℓ _ τ v_llbc hp hos).trans
            ((BI.sep_congr .rfl (OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F.atInner snap τ e.valLlbc (by simpa [SymVal.containsSymB] using hfr))).trans
              (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm)
    | F, .tuple fs, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.tuple fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs => cases v_llbc with
        | tuple vs =>
          exact (OwnValLoanFrac_tuple_iff env L Γ Γ_symB' S γt F _ τs vs).trans (by
            simp only [List.length_map]
            exact (BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs τs vs hm)).trans
              (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs => cases v_llbc with
        | tuple vs => cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
          | some fTys =>
            exact (OwnValLoanFrac_struct_iff env L Γ Γ_symB' S γt F _ id rs ts cs trs vs hst).trans (by
              simp only [List.length_map]
              exact (BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs fTys vs hm)).trans
                (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.variant tyId vid disc fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs => cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2; cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                exact (OwnValLoanFrac_variant_iff env L Γ Γ_symB' S γt F tyId vid disc _ rs ts cs trs vs hen).trans (by
                  simp only [List.length_map]
                  exact (BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs vTys vs hm)).trans
                    (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.array elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len => cases v_llbc with
        | array vs =>
          exact (OwnValLoanFrac_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' _ len vs).trans (by
            simp only [List.length_map]
            exact (BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)).trans
              (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := pa_containsSymB_list_false hfr
      refine pa_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.slice elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp) (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' => cases v_llbc with
        | slice vs =>
          exact (OwnValLoanFrac_slice_iff env L Γ Γ_symB' S γt F elemTy elemTy' _ vs).trans (by
            simp only [List.length_map]
            exact (BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)).trans
              (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len => cases v_llbc with
        | array vs =>
          exact (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' _ len vs).trans (by
            simp only [List.length_map]
            exact (BI.sep_congr .rfl (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)).trans
              (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega
  private theorem pa_ownValLoanFracList_substSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ_new σ_old : SymId)
      (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSymB σ_new = false) →
        OwnValLoanFracList env L Γ Γ_symB' S γt F k (fs.map (SymVal.substSymB σ_new σ_old)) τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, [], [], [], _ => by simp only [List.map_nil]; unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, [], [], _ :: _, _ | F, k, [], _ :: _, _, _ | F, k, _ :: _, [], _, _ | F, k, _ :: _, _ :: _, [], _ =>
      (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB' S γt F k _ _ _ (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).symm
    | F, k, f :: fs', t :: ts, v :: vs', hfr => by
      simp only [List.map_cons]
      exact (OwnValLoanFracList_cons_iff env L Γ Γ_symB' S γt F k _ _ t ts v vs').trans
        ((BI.sep_congr (OwnValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' (F.atIdx k) f t v (hfr f (.head _)))
          (pa_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F (k + 1) fs' ts vs' (fun g hg => hfr g (.tail _ hg)))).trans
          (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm)
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem pa_valToAbsEntries?_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
      ∀ v : SymVal, valToAbsEntries? (v.substLoan ℓ_new ℓ_old) = (valToAbsEntries? v).map (List.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .sym _ _ | .ignored _
    | .borrowFake _ | .borrowRes _ _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ => by simp [SymVal.substLoan, valToAbsEntries?, AbsProjEntry.substLoan]
    | .symB _ _ => by simp only [SymVal.substLoan, valToAbsEntries?]; split <;> simp [AbsProjEntry.substLoan]
    | .box inner => by simp only [SymVal.substLoan, valToAbsEntries?]; exact pa_valToAbsEntries?_substLoan ℓ_new ℓ_old inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => by
      simp only [SymVal.substLoan, valToAbsEntries?, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old)]
      exact pa_valListToAbsEntries?_substLoan ℓ_new ℓ_old fs
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega
  private theorem pa_valListToAbsEntries?_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
      ∀ fs : List SymVal, valListToAbsEntries? (fs.map (SymVal.substLoan ℓ_new ℓ_old)) = (valListToAbsEntries? fs).map (List.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
    | [] => by simp [valListToAbsEntries?]
    | f :: fs => by
      simp only [List.map_cons, valListToAbsEntries?]; rw [pa_valToAbsEntries?_substLoan ℓ_new ℓ_old f, pa_valListToAbsEntries?_substLoan ℓ_new ℓ_old fs]
      cases valToAbsEntries? f <;> cases valListToAbsEntries? fs <;> simp [List.map_append]
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem pa_valToAbsEntries?_substSymB (σ_new σ_old : SymId) :
      ∀ v : SymVal, valToAbsEntries? (v.substSymB σ_new σ_old) = (valToAbsEntries? v).map (List.map (AbsProjEntry.substSymB σ_new σ_old))
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .sym _ _ | .ignored _
    | .borrowFake _ | .borrowRes _ _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ => by simp [SymVal.substSymB, valToAbsEntries?, AbsProjEntry.substSymB]
    | .symB _ _ => by simp only [SymVal.substSymB, valToAbsEntries?]; split <;> simp [AbsProjEntry.substSymB]
    | .box inner => by simp only [SymVal.substSymB, valToAbsEntries?]; exact pa_valToAbsEntries?_substSymB σ_new σ_old inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => by
      simp only [SymVal.substSymB, valToAbsEntries?, pa_map_attach_fn (SymVal.substSymB σ_new σ_old)]
      exact pa_valListToAbsEntries?_substSymB σ_new σ_old fs
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega
  private theorem pa_valListToAbsEntries?_substSymB (σ_new σ_old : SymId) :
      ∀ fs : List SymVal, valListToAbsEntries? (fs.map (SymVal.substSymB σ_new σ_old)) = (valListToAbsEntries? fs).map (List.map (AbsProjEntry.substSymB σ_new σ_old))
    | [] => by simp [valListToAbsEntries?]
    | f :: fs => by
      simp only [List.map_cons, valListToAbsEntries?]; rw [pa_valToAbsEntries?_substSymB σ_new σ_old f, pa_valListToAbsEntries?_substSymB σ_new σ_old fs]
      cases valToAbsEntries? f <;> cases valListToAbsEntries? fs <;> simp [List.map_append]
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end
/-- `[P1-1]` Sidecar entry accompanying each `AbsShrLoanLedgerEntry` (fixing Gap 4):
    stores creation-time reference contexts `(L₀, Γ₀, Γ_symB₀, S₀)` alongside `valEntries`
    (`valToAbsEntries? snap = some valEntries`), `topLevelOnly` (`mkPassthroughEmpty` fast-path
    when `valEntries = []` at top level `C = .hole`), `hdf_compound`, `ownSnapRel`, `unsharePin`,
    and context-guarded `ownSnapToFrac` (constructible for any `snap` containing `.sym`/`.symB`/loans,
    and closed under `substLoan`, `substSymB`, and `mergeAbs`). -/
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
  topLevelOnly : Bool := false
  addrPin?     : Option (LLBC.Loan × MrPlace) := none
  pin          : ShrLoanPinEntry T GF Eff pc
  F_snap       : BorShrFracMap
  L₀           : LLBC.Loan → LLBC.Loan
  Γ₀           : SymValTypedEnv T GF Eff pc
  Γ_symB₀      : SymBValEnv
  S₀           : ShrLoanPin T GF Eff pc
  ownSnapRel   : LLBCVal → IProp GF
  hval         : valToAbsEntries? snap = some valEntries
  htop_empty   : topLevelOnly = true → valEntries = []
  hdf_compound : topLevelOnly = false → pin.ownsSnap = false → pin.valLlbc.isDeepFreezeVal = true
  unsharePin   :
    (match addrPin? with | some p => p.1 ↦addr p.2 | none => emp) -∗
    pin.tokOf γt 1 ℓ_phys -∗ NaPool γt (↑unsyncN) -∗
      |={⊤}=> ∃ v' : LLBCVal, ⌜topLevelOnly = false → ShareRel v' pin.valLlbc⌝ ∗
        (if topLevelOnly then emp else if pin.ownsSnap then ownSnapRel v' else emp) ∗
        NaPool γt (↑unsyncN)
  ownSnapToFrac :
    ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
      (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc),
      (∀ ℓ, snap.containsLoan ℓ = true → L' ℓ = L₀ ℓ) →
      (∀ σ, snap.containsSym σ = true → Γ'.get? σ = Γ₀.get? σ) →
      (∀ σ, snap.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB₀.get? σ) →
      (∀ σ e, snap.containsSymB σ = true → Γ_symB₀.get? σ = some e →
        (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L₀ ℓ) ∧
        (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ₀.get? σ') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
            e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          S'.get? (L' ℓ) = S₀.get? (L₀ ℓ))) →
      (∀ ℓ, (snap.containsLoanShr ℓ = true ∨ snap.containsBorrowShrRes ℓ = true) →
        S'.get? (L' ℓ) = S₀.get? (L₀ ℓ)) →
      ∀ v' : LLBCVal, ownSnapRel v' ⊢@{IProp GF}
        OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_snap snap τ_snap v'

namespace AbsShrSidecarEntry
/-- `[P1-1]` Canonical constructor for `AbsShrSidecarEntry` (`addrPin? := none`). -/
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
  aid := aid; ℓ_root := ℓ_root; ℓ_phys := ℓ_phys; snap := snap; τ_snap := τ_snap
  valEntries := valEntries; topLevelOnly := false; addrPin? := none; pin := pin
  F_snap := F_snap; L₀ := L₀; Γ₀ := Γ₀; Γ_symB₀ := Γ_symB₀; S₀ := S₀
  ownSnapRel := fun v' => OwnValLoanFrac env L₀ Γ₀ Γ_symB₀ S₀ γt F_snap snap τ_snap v'
  hval := hval; htop_empty := fun h => (by cases h); hdf_compound := fun _ h => hdf_compound h
  unsharePin := by
    iintro _ Htok Hpool; ihave H2 := unsharePin $$ Htok Hpool
    imod H2 with ⟨%v', %hshr, Hsn, Hpool'⟩; imodintro; iexists v'
    isplitr; { ipureintro; exact fun _ => hshr }
    simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hsn Hpool'
  ownSnapToFrac L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS _ :=
    (OwnValLoanFrac_congr_ctx env γt (fun ℓ h => (hL ℓ h).symm) (fun σ h => (hΓ σ h).symm)
      (fun σ h => (hΓB σ h).symm)
      (fun σ e hs hg => have ⟨h1, h2, h3⟩ := hExt σ e hs hg
        ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
      (fun ℓ h => (hS ℓ h).symm) (fun _ _ => rfl)).1
/-- Constructor with an explicit physical address pin `addrPin? := some (ℓ_phys, place)`
    (backed by `CallShrWandsBag.addrPins`). -/
noncomputable def mkOfLocalAddr {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (aid : AbsId) (ℓ_root ℓ_phys : LLBC.Loan) (place : MrPlace) (snap : SymVal) (τ_snap : SymTy)
    (valEntries : List AbsProjEntry) (pin : ShrLoanPinEntry T GF Eff pc)
    (F_snap : BorShrFracMap) (L₀ : LLBC.Loan → LLBC.Loan)
    (Γ₀ : SymValTypedEnv T GF Eff pc) (Γ_symB₀ : SymBValEnv) (S₀ : ShrLoanPin T GF Eff pc)
    (hval : valToAbsEntries? snap = some valEntries)
    (hdf_compound : pin.ownsSnap = false → pin.valLlbc.isDeepFreezeVal = true)
    (unsharePin :
      (ℓ_phys ↦addr place) -∗ pin.tokOf γt 1 ℓ_phys -∗ NaPool γt (↑unsyncN) -∗
        |={⊤}=> ∃ v' : LLBCVal, ⌜ShareRel v' pin.valLlbc⌝ ∗
          (if pin.ownsSnap then OwnValLoanFrac env L₀ Γ₀ Γ_symB₀ S₀ γt F_snap snap τ_snap v' else emp) ∗
          NaPool γt (↑unsyncN)) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := aid; ℓ_root := ℓ_root; ℓ_phys := ℓ_phys; snap := snap; τ_snap := τ_snap
  valEntries := valEntries; topLevelOnly := false; addrPin? := some (ℓ_phys, place); pin := pin
  F_snap := F_snap; L₀ := L₀; Γ₀ := Γ₀; Γ_symB₀ := Γ_symB₀; S₀ := S₀
  ownSnapRel := fun v' => OwnValLoanFrac env L₀ Γ₀ Γ_symB₀ S₀ γt F_snap snap τ_snap v'
  hval := hval; htop_empty := fun h => (by cases h); hdf_compound := fun _ h => hdf_compound h
  unsharePin := by
    iintro Haddr Htok Hpool; ihave H2 := unsharePin $$ Haddr Htok Hpool
    imod H2 with ⟨%v', %hshr, Hsn, Hpool'⟩; imodintro; iexists v'
    isplitr; { ipureintro; exact fun _ => hshr }
    simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hsn Hpool'
  ownSnapToFrac L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS _ :=
    (OwnValLoanFrac_congr_ctx env γt (fun ℓ h => (hL ℓ h).symm) (fun σ h => (hΓ σ h).symm)
      (fun σ h => (hΓB σ h).symm)
      (fun σ e hs hg => have ⟨h1, h2, h3⟩ := hExt σ e hs hg
        ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
      (fun ℓ h => (hS ℓ h).symm) (fun _ _ => rfl)).1
/-- Passthrough constructor for top-level `.loanShr ℓ_root snap` (`C = .hole`) whose `snap` produces
    `valEntries = []`. -/
noncomputable def mkPassthroughEmpty {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (aid : AbsId) (ℓ_root ℓ_phys : LLBC.Loan) (snap : SymVal) (τ_snap : SymTy)
    (pin : ShrLoanPinEntry T GF Eff pc) (L₀ : LLBC.Loan → LLBC.Loan)
    (Γ₀ : SymValTypedEnv T GF Eff pc) (Γ_symB₀ : SymBValEnv) (S₀ : ShrLoanPin T GF Eff pc)
    (hval : valToAbsEntries? snap = some []) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := aid; ℓ_root := ℓ_root; ℓ_phys := ℓ_phys; snap := snap; τ_snap := τ_snap
  valEntries := []; topLevelOnly := true; addrPin? := none; pin := pin; F_snap := BorShrFracMap.empty
  L₀ := L₀; Γ₀ := Γ₀; Γ_symB₀ := Γ_symB₀; S₀ := S₀
  ownSnapRel := fun _ => iprop(⌜False⌝)
  hval := hval; htop_empty := fun _ => rfl; hdf_compound := fun h => by cases h
  unsharePin := by
    iintro _ _ Hpool; imodintro; iexists .tuple []
    isplitr; { ipureintro; intro h; cases h }
    simp only [↓reduceIte]; isplitr; { itrivial }
    iexact Hpool
  ownSnapToFrac _ _ _ _ _ _ _ _ _ _ := by iintro %hf; exact False.elim hf
/-- Retarget `s.aid` to `aid'`, preserving `topLevelOnly`, `addrPin?`, and all snapshot invariants. -/
def retargetAid {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt) (aid' : AbsId) :
    AbsShrSidecarEntry T GF Eff pc env γt :=
  { s with aid := aid' }
/-- Fire `s.unsharePin` (`s.topLevelOnly = false`) with an explicit address-pin premise
    `(match s.addrPin? with | some p => p.1 ↦addr p.2 | none => iprop(emp))`. -/
theorem fire_unsharePin_withAddr {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt)
    (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
    (hL : ∀ ℓ, s.snap.containsLoan ℓ = true → L' ℓ = s.L₀ ℓ)
    (hΓ : ∀ σ, s.snap.containsSym σ = true → Γ'.get? σ = s.Γ₀.get? σ)
    (hΓB : ∀ σ, s.snap.containsSymB σ = true → Γ_symB'.get? σ = s.Γ_symB₀.get? σ)
    (hExt : ∀ σ e, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = s.L₀ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = s.Γ₀.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ)))
    (hS : ∀ ℓ, (s.snap.containsLoanShr ℓ = true ∨ s.snap.containsBorrowShrRes ℓ = true) →
      S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ))
    (htop : s.topLevelOnly = false := by rfl) :
    (match s.addrPin? with | some p => p.1 ↦addr p.2 | none => iprop(emp)) ∗
      s.pin.tokOf γt 1 s.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗
        (if s.pin.ownsSnap then
           OwnValLoanFrac env L' Γ' Γ_symB' S' γt s.F_snap s.snap s.τ_snap v'
         else iprop(emp)) ∗
        NaPool γt (↑unsyncN) := by
  iintro ⟨Haddr, Htok, Hpool⟩
  ihave H2 := s.unsharePin $$ Haddr Htok Hpool
  imod H2 with ⟨%v', %hshr, Hsn, Hpool'⟩
  irevert Hsn; simp only [htop, Bool.false_eq_true, ↓reduceIte]; iintro Hsn
  imodintro; iexists v'; isplitr; { ipureintro; exact hshr htop }
  isplitl [Hsn]
  · cases hos : s.pin.ownsSnap with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true => simp only [↓reduceIte]; iapply (s.ownSnapToFrac L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS v'); iexact Hsn
  · iexact Hpool'
/-- Backwards-compatible `fire_unsharePin` when `s.addrPin? = none`. -/
theorem fire_unsharePin {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt)
    (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
    (hL : ∀ ℓ, s.snap.containsLoan ℓ = true → L' ℓ = s.L₀ ℓ)
    (hΓ : ∀ σ, s.snap.containsSym σ = true → Γ'.get? σ = s.Γ₀.get? σ)
    (hΓB : ∀ σ, s.snap.containsSymB σ = true → Γ_symB'.get? σ = s.Γ_symB₀.get? σ)
    (hExt : ∀ σ e, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = s.L₀ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = s.Γ₀.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ)))
    (hS : ∀ ℓ, (s.snap.containsLoanShr ℓ = true ∨ s.snap.containsBorrowShrRes ℓ = true) →
      S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ))
    (htop : s.topLevelOnly = false := by rfl)
    (hnoAddr : s.addrPin? = none := by rfl) :
    s.pin.tokOf γt 1 s.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗
        (if s.pin.ownsSnap then
           OwnValLoanFrac env L' Γ' Γ_symB' S' γt s.F_snap s.snap s.τ_snap v'
         else iprop(emp)) ∗
        NaPool γt (↑unsyncN) := by
  iintro ⟨Htok, Hpool⟩
  iapply (s.fire_unsharePin_withAddr L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS htop)
  rw [hnoAddr]; isplitr; { itrivial }
  iframe Htok Hpool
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
    refine ⟨fun ℓ _ hl => by simp only [SymVal.containsLoan, beq_iff_eq] at hl; subst hl; simp [SymVal.substLoan, SymVal.containsLoan],
      fun _ => by simp [SymVal.substLoan, SymVal.containsSym], fun _ => by simp [SymVal.substLoan, SymVal.containsSymB],
      fun _ h => by simp [SymVal.containsLoanShr] at h, fun _ h => by simp [SymVal.containsBorrowShrRes] at h,
      fun hno => by simp only [SymVal.substLoan, SymVal.containsLoan]; exact if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h]⟩
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    refine ⟨fun ℓ _ hl => by simp only [SymVal.containsLoan, beq_iff_eq] at hl; subst hl; simp [SymVal.substLoan, SymVal.containsLoan],
      fun _ => by simp [SymVal.substLoan, SymVal.containsSym], fun _ => by simp [SymVal.substLoan, SymVal.containsSymB],
      fun _ h => by simp [SymVal.containsLoanShr] at h,
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h; subst h; simp [SymVal.substLoan, SymVal.containsBorrowShrRes],
      fun hno => by simp only [SymVal.substLoan, SymVal.containsLoan]; exact if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h]⟩
  | borrowMut ℓ' _ ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    refine ⟨fun ℓ hwf hl => by
        simp only [SymVal.containsLoan, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq] at hwf hl
        rcases hl with rfl | hin; { simp [SymVal.substLoan, SymVal.containsLoan] }; { simp only [SymVal.substLoan, SymVal.containsLoan, i1 ℓ hwf.2 hin, Bool.or_true] },
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSym] using i2 σ,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSymB] using i3 σ,
      fun ℓ h => by simp only [SymVal.containsLoanShr] at h; simpa [SymVal.substLoan, SymVal.containsLoanShr] using i4 ℓ h,
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using i5 ℓ h,
      fun hno => by simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff]
                    exact ⟨if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h], i6 hno⟩⟩
  | loanShr ℓ' _ ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    refine ⟨fun ℓ hwf hl => by
        simp only [SymVal.containsLoan, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq] at hwf hl
        rcases hl with rfl | hin; { simp [SymVal.substLoan, SymVal.containsLoan] }; { simp only [SymVal.substLoan, SymVal.containsLoan, i1 ℓ hwf.2 hin, Bool.or_true] },
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSym] using i2 σ,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSymB] using i3 σ,
      fun ℓ h => by simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
                    rcases h with rfl | hin; { simp [SymVal.substLoan, SymVal.containsLoanShr] }; { simp only [SymVal.substLoan, SymVal.containsLoanShr, i4 ℓ hin, Bool.or_true] },
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using i5 ℓ h,
      fun hno => by simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff]
                    exact ⟨if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h], i6 hno⟩⟩
  | box _ ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    exact ⟨fun ℓ hwf hl => by simp only [SymVal.containsLoan] at hwf hl; simpa [SymVal.substLoan, SymVal.containsLoan] using i1 ℓ hwf hl,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSym] using i2 σ,
      fun σ => by simpa [SymVal.substLoan, SymVal.containsSymB] using i3 σ,
      fun ℓ h => by simp only [SymVal.containsLoanShr] at h; simpa [SymVal.substLoan, SymVal.containsLoanShr] using i4 ℓ h,
      fun ℓ h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using i5 ℓ h,
      fun hno => by simpa [SymVal.substLoan, SymVal.containsLoan] using i6 hno⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    refine ⟨fun ℓ hwf hl => ?_, fun σ => ?_, fun σ => ?_, fun ℓ h => ?_, fun ℓ h => ?_, fun hno => ?_⟩
    · rw [SymVal.containsLoan] at hwf; have hm := hlist_false hwf
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hl
      rcases hl with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoan,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1 ℓ (hm f hf) hcf⟩
    · exact Bool.eq_iff_iff.mpr (by simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.1 σ ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.1 σ ▸ hc⟩⟩)
    · exact Bool.eq_iff_iff.mpr (by simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.1 σ ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.1 σ ▸ hc⟩⟩)
    · simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.1 ℓ hcf⟩
    · simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩
      simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.2.1 ℓ hcf⟩
    · simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoan, List.any_eq_false, List.mem_attach]
      intro ⟨g, hg⟩ _; simp only [List.mem_map] at hg; rcases hg with ⟨f, hf, rfl⟩; simp [(ih f hf).2.2.2.2.2 hno]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | symB _ _ | ignored _ | borrowFake _ =>
    exact ⟨fun _ _ h => by simp [SymVal.containsLoan] at h, fun _ => by simp [SymVal.substLoan, SymVal.containsSym],
      fun _ => by simp [SymVal.substLoan, SymVal.containsSymB], fun _ h => by simp [SymVal.containsLoanShr] at h,
      fun _ h => by simp [SymVal.containsBorrowShrRes] at h, fun _ => by simp [SymVal.substLoan, SymVal.containsLoan]⟩
private theorem pa_substSymB_contains (σ_new σ_old : SymId) (w : SymVal) :
    (∀ ℓ, (w.substSymB σ_new σ_old).containsLoan ℓ = w.containsLoan ℓ) ∧
    (∀ σ, w.containsSym σ = true → σ = σ_old ∨ (w.substSymB σ_new σ_old).containsSym σ = true) ∧
    (∀ σ, w.containsSymB σ = true → (w.substSymB σ_new σ_old).containsSymB (if σ == σ_old then σ_new else σ) = true) ∧
    (∀ ℓ, (w.substSymB σ_new σ_old).containsLoanShr ℓ = w.containsLoanShr ℓ) ∧
    (∀ ℓ, (w.substSymB σ_new σ_old).containsBorrowShrRes ℓ = w.containsBorrowShrRes ℓ) := by
  induction w using SymVal.ind with
  | symB σ' _ =>
    refine ⟨fun _ => by simp [SymVal.substSymB, SymVal.containsLoan],
      fun σ h => by simp only [SymVal.containsSym, beq_iff_eq] at h; subst h; by_cases ho : σ = σ_old; { exact Or.inl ho }; { exact Or.inr (by simp [SymVal.substSymB, SymVal.containsSym, beq_false_of_ne ho]) },
      fun σ h => by simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; simp [SymVal.substSymB, SymVal.containsSymB],
      fun _ => by simp [SymVal.substSymB, SymVal.containsLoanShr], fun _ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes]⟩
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    exact ⟨fun ℓ => by simp [SymVal.substSymB, SymVal.containsLoan, i1 ℓ],
      fun σ h => by simp only [SymVal.containsSym] at h; exact (i2 σ h).imp id fun h' => by simpa [SymVal.substSymB, SymVal.containsSym] using h',
      fun σ h => by simp only [SymVal.containsSymB] at h; simpa [SymVal.substSymB, SymVal.containsSymB] using i3 σ h,
      fun ℓ => by simp [SymVal.substSymB, SymVal.containsLoanShr, i4 ℓ], fun ℓ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes, i5 ℓ]⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    refine ⟨fun ℓ => ?_, fun σ h => ?_, fun σ h => ?_, fun ℓ => ?_, fun ℓ => ?_⟩
    · exact Bool.eq_iff_iff.mpr (by simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).1 ℓ ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1 ℓ ▸ hc⟩⟩)
    · simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩
      refine ((ih f hf).2.1 σ hcf).imp id fun h' => ?_
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨_, ⟨f, hf, rfl⟩, h'⟩
    · simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩
      simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.1 σ hcf⟩
    · exact Bool.eq_iff_iff.mpr (by simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.2.1 ℓ ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.1 ℓ ▸ hc⟩⟩)
    · exact Bool.eq_iff_iff.mpr (by simp only [SymVal.substSymB, pa_map_attach_fn (SymVal.substSymB σ_new σ_old), SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]; exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.2.2 ℓ ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.2.2 ℓ ▸ hc⟩⟩)
  | sym _ _ =>
    exact ⟨fun _ => by simp [SymVal.substSymB, SymVal.containsLoan], fun _ h => Or.inr (by simpa [SymVal.substSymB, SymVal.containsSym] using h),
      fun _ h => by simp [SymVal.containsSymB] at h, fun _ => by simp [SymVal.substSymB, SymVal.containsLoanShr], fun _ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes]⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    exact ⟨fun _ => by simp [SymVal.substSymB, SymVal.containsLoan], fun _ h => by simp [SymVal.containsSym] at h,
      fun _ h => by simp [SymVal.containsSymB] at h, fun _ => by simp [SymVal.substSymB, SymVal.containsLoanShr], fun _ => by simp [SymVal.substSymB, SymVal.containsBorrowShrRes]⟩
private theorem pa_inner_substLoan_contains (ℓ_new ℓ_old : LLBC.Loan) (s : SymBInnerSnap) :
    (∀ ℓ, s.containsLoan ℓ_new = false → s.containsLoan ℓ = true →
      (s.substLoan ℓ_new ℓ_old).containsLoan (if ℓ == ℓ_old then ℓ_new else ℓ) = true) ∧
    (∀ σ, (s.substLoan ℓ_new ℓ_old).containsPlainSym σ = s.containsPlainSym σ) ∧
    (∀ ℓ, s.containsBorrowShrRes ℓ = true →
      (s.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ == ℓ_old then ℓ_new else ℓ) = true) ∧
    (ℓ_new ≠ ℓ_old → (s.substLoan ℓ_new ℓ_old).containsLoan ℓ_old = false) := by
  induction s using SymBInnerSnap.ind with
  | none => exact ⟨fun _ _ h => by simp at h, fun _ => by simp, fun _ h => by simp at h, fun _ => by simp⟩
  | shr v_in _ sub _ _ _ ih =>
    obtain ⟨v1, v2, _, _, v5, v6⟩ := pa_substLoan_contains ℓ_new ℓ_old v_in
    obtain ⟨s1, s2, s3, s4⟩ := ih
    refine ⟨fun ℓ hfr hl => ?_, fun σ => ?_, fun ℓ hb => ?_, fun hno => ?_⟩
    · rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hfr
      rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true] at hl
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]
      exact hl.elim (fun h => Or.inl (v1 ℓ hfr.1 h)) (fun h => Or.inr (s1 ℓ hfr.2 h))
    · rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def]; dsimp only; rw [v2 σ, s2 σ]
    · rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_true] at hb
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only; rw [Bool.or_eq_true]
      exact hb.elim (fun h => Or.inl (v5 ℓ h)) (fun h => Or.inr (s3 ℓ h))
    · rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_false_iff]; exact ⟨v6 hno, s4 hno⟩
  | fields ss ih =>
    refine ⟨fun ℓ hfr hl => ?_, fun σ => ?_, fun ℓ hb => ?_, fun hno => ?_⟩
    · have hm := SymBInnerSnap.containsLoan_fields_false hfr
      rw [SymBInnerSnap.containsLoan.eq_def] at hl; dsimp only at hl; rw [List.any_eq_true] at hl; rcases hl with ⟨⟨f, hf⟩, _, hcf⟩
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [List.any_eq_true]
      exact ⟨⟨_, List.mem_map_of_mem hf⟩, List.mem_attach _ _, (ih f hf).1 ℓ (hm f hf) hcf⟩
    · exact Bool.eq_iff_iff.mpr (by
        rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.containsPlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def]; dsimp only
        simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
        exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.1 σ ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.1 σ ▸ hc⟩⟩)
    · rw [SymBInnerSnap.containsBorrowShrRes.eq_def] at hb; dsimp only at hb; rw [List.any_eq_true] at hb; rcases hb with ⟨⟨f, hf⟩, _, hcf⟩
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only; rw [List.any_eq_true]
      exact ⟨⟨_, List.mem_map_of_mem hf⟩, List.mem_attach _ _, (ih f hf).2.2.1 ℓ hcf⟩
    · rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [List.any_eq_false]
      intro ⟨g, hg⟩ _; rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩; simp [(ih f hf).2.2.2 hno]
/-- `[P1-1]` Transport an `AbsShrSidecarEntry` across `substLoan ℓ_new ℓ_old`. -/
def substLoan {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt) (ℓ_new ℓ_old : LLBC.Loan)
    (L₀' : LLBC.Loan → LLBC.Loan)
    (hL_new : L₀' ℓ_new = s.L₀ ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L₀' ℓ = s.L₀ ℓ)
    (hfr_snap : s.snap.containsLoan ℓ_new = false)
    (hfr_sb : ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := s.aid; ℓ_root := if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root; ℓ_phys := s.ℓ_phys
  snap := s.snap.substLoan ℓ_new ℓ_old; τ_snap := s.τ_snap
  valEntries := s.valEntries.map (AbsProjEntry.substLoan ℓ_new ℓ_old); topLevelOnly := s.topLevelOnly
  addrPin? := s.addrPin?; pin := s.pin; F_snap := s.F_snap.renameLoan ℓ_new ℓ_old
  L₀ := L₀'; Γ₀ := s.Γ₀; Γ_symB₀ := s.Γ_symB₀.substLoan ℓ_new ℓ_old; S₀ := s.S₀; ownSnapRel := s.ownSnapRel
  hval := by rw [pa_valToAbsEntries?_substLoan, s.hval]; rfl
  htop_empty := fun h => (by simp [s.htop_empty h]); hdf_compound := s.hdf_compound; unsharePin := s.unsharePin
  ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hExt1 hS1 v' := by
    let L_mid : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_old then L₁' ℓ_new else L₁' ℓ
    let L_rhs : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then L_mid ℓ_old else L_mid ℓ
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pa_substLoan_contains ℓ_new ℓ_old s.snap
    have hown_mid : s.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac env L_mid Γ₁' s.Γ_symB₀ S₁' γt s.F_snap s.snap s.τ_snap v' := by
      refine s.ownSnapToFrac L_mid Γ₁' s.Γ_symB₀ S₁' (fun ℓ hl => ?_) (fun σ hs => hΓ1 σ (by rwa [c2 σ])) (fun _ _ => rfl) (fun σ e hs hg => ?_) (fun ℓ ho => ?_) v'
      · have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hfr_snap] at hl; cases hl
        have h1 := hL1 (if ℓ == ℓ_old then ℓ_new else ℓ) (c1 ℓ hfr_snap hl)
        by_cases h0 : ℓ = ℓ_old
        · simp only [L_mid, h0, beq_self_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans hL_new
        · simp only [L_mid, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans (hL_ne ℓ hne)
      · have hg' : (s.Γ_symB₀.substLoan ℓ_new ℓ_old).get? σ = some (e.substLoan ℓ_new ℓ_old) := by rw [SymBValEnv.get?_substLoan, hg]; rfl
        obtain ⟨eL, eΓ, eS⟩ := hExt1 σ (e.substLoan ℓ_new ℓ_old) (by rwa [c3 σ]) hg'
        obtain ⟨hfr_ev, hfr_ei⟩ := hfr_sb σ e hs hg
        obtain ⟨d1, d2, _, d4, d5, _⟩ := pa_substLoan_contains ℓ_new ℓ_old e.valSym
        obtain ⟨i1, i2, i3, _⟩ := pa_inner_substLoan_contains ℓ_new ℓ_old e.inner
        refine ⟨fun ℓ hl => ?_, fun σ' hσ' => eΓ σ' (hσ'.imp (fun h => by dsimp only [SymBValEntry.substLoan]; rwa [d2 σ'])
            (fun h => by dsimp only [SymBValEntry.substLoan]; rwa [i2 σ'])), fun ℓ ho => ?_⟩
        · have hne : ℓ ≠ ℓ_new := fun h => by subst h; rcases hl with hl | hl; rw [hfr_ev] at hl; cases hl; rw [hfr_ei] at hl; cases hl
          have h1 := eL (if ℓ == ℓ_old then ℓ_new else ℓ) (hl.imp (fun h => d1 ℓ hfr_ev h) (fun h => i1 ℓ hfr_ei h))
          by_cases h0 : ℓ = ℓ_old
          · simp only [L_mid, h0, beq_self_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans hL_new
          · simp only [L_mid, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans (hL_ne ℓ hne)
        · have hne : ℓ ≠ ℓ_new := fun h => by
            subst h; rcases ho with h | h | h | h
            · have hl := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_ev] at hl; cases hl
            · have hl := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_ev] at hl; cases hl
            · rw [symBInnerSnap_containsLoanShr_false] at h; cases h
            · have hl := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hfr_ei] at hl; cases hl
          have hs1 := eS (if ℓ == ℓ_old then ℓ_new else ℓ) (by
            rcases ho with h | h | h | h
            · exact Or.inl (d4 ℓ h)
            · exact Or.inr (Or.inl (d5 ℓ h))
            · rw [symBInnerSnap_containsLoanShr_false] at h; cases h
            · exact Or.inr (Or.inr (Or.inr (i3 ℓ h))))
          by_cases h0 : ℓ = ℓ_old
          · simp only [L_mid, h0, beq_self_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? hL_new)
          · simp only [L_mid, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? (hL_ne ℓ hne))
      · have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
        have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hfr_snap] at hl; cases hl
        have hs1 := hS1 (if ℓ == ℓ_old then ℓ_new else ℓ) (ho.elim (fun h => Or.inl (c4 ℓ h)) (fun h => Or.inr (c5 ℓ h)))
        by_cases h0 : ℓ = ℓ_old
        · simp only [L_mid, h0, beq_self_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? hL_new)
        · simp only [L_mid, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg s.S₀.get? (hL_ne ℓ hne))
    refine hown_mid.trans ((OwnValLoanFrac_substLoan_rename_symB env (L := L_mid) (L' := L_rhs) Γ₁' s.Γ_symB₀ S₁' γt
      s.F_snap s.snap s.τ_snap v' ℓ_new ℓ_old (by dsimp only [L_rhs]; simp)
      (fun ℓ hne => by dsimp only [L_rhs]; simp [beq_false_of_ne hne]) hfr_snap hfr_sb).2.trans ?_)
    by_cases hno : ℓ_new = ℓ_old
    · subst hno; have hLr : L_rhs = L₁' := funext fun ℓ => by by_cases h : ℓ = ℓ_new <;> simp [L_rhs, L_mid, h]
      rw [hLr]; exact (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun σ hs => (hΓB1 σ hs).symm)
        (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).1
    · have hno_old := c6 hno; have hLr_ne_old : ∀ ℓ, ℓ ≠ ℓ_old → L_rhs ℓ = L₁' ℓ := fun ℓ hne_o => by by_cases h1 : ℓ = ℓ_new <;> simp [L_rhs, L_mid, h1, hne_o]
      refine (OwnValLoanFrac_congr_ctx env γt (fun ℓ hl => hLr_ne_old ℓ (fun h => by subst h; rw [hno_old] at hl; cases hl))
        (fun _ _ => rfl) (fun σ hs => (hΓB1 σ hs).symm) (fun σ entry' _ hget' => ?_) (fun ℓ ho => ?_) (fun _ _ => rfl)).1
      · rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hget'; rcases hget' with ⟨e₀, _, rfl⟩
        have hfr_ov := (pa_substLoan_contains ℓ_new ℓ_old e₀.valSym).2.2.2.2.2 hno
        have hfr_oi := (pa_inner_substLoan_contains ℓ_new ℓ_old e₀.inner).2.2.2 hno
        exact ⟨fun ℓ hl => hLr_ne_old ℓ (fun h => by subst h; dsimp only [SymBValEntry.substLoan] at hl; rcases hl with hl | hl; rw [hfr_ov] at hl; cases hl; rw [hfr_oi] at hl; cases hl),
          fun _ _ => rfl, fun ℓ ho => by
            have hne_o : ℓ ≠ ℓ_old := fun h => by
              subst h; dsimp only [SymBValEntry.substLoan] at ho; rcases ho with h | h | h | h
              · have hl := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_ov] at hl; cases hl
              · have hl := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_ov] at hl; cases hl
              · rw [symBInnerSnap_containsLoanShr_false] at h; cases h
              · have hl := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hfr_oi] at hl; cases hl
            rw [hLr_ne_old ℓ hne_o]⟩
      · have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
        rw [hLr_ne_old ℓ (fun h => by subst h; rw [hno_old] at hl; cases hl)]
/-- `[P1-1]` Transport an `AbsShrSidecarEntry` across `substSymB σ_new σ_old`. -/
def substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (s : AbsShrSidecarEntry T GF Eff pc env γt) (σ_new σ_old : SymId) (Γ_symB₀' : SymBValEnv)
    (hΓ_sb' : ∀ σ, σ ≠ σ_new → Γ_symB₀'.get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ)
    (hfr_snap : s.snap.containsSymB σ_new = false) :
    AbsShrSidecarEntry T GF Eff pc env γt where
  aid := s.aid; ℓ_root := s.ℓ_root; ℓ_phys := s.ℓ_phys; snap := s.snap.substSymB σ_new σ_old; τ_snap := s.τ_snap
  valEntries := s.valEntries.map (AbsProjEntry.substSymB σ_new σ_old); topLevelOnly := s.topLevelOnly; addrPin? := s.addrPin?; pin := s.pin
  F_snap := s.F_snap; L₀ := s.L₀; Γ₀ := s.Γ₀; Γ_symB₀ := Γ_symB₀'; S₀ := s.S₀; ownSnapRel := s.ownSnapRel
  hval := by rw [pa_valToAbsEntries?_substSymB, s.hval]; rfl
  htop_empty := fun h => (by simp [s.htop_empty h]); hdf_compound := s.hdf_compound; unsharePin := s.unsharePin
  ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hExt1 hS1 v' := by
    let Γ_mid : SymValTypedEnv T GF Eff pc := ⟨fun σ => if σ == σ_old then s.Γ₀.get? σ_old else Γ₁'.get? σ⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := pa_substSymB_contains σ_new σ_old s.snap
    have hown1 : s.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac env L₁' Γ_mid s.Γ_symB₀ S₁' γt s.F_snap s.snap s.τ_snap v' :=
      s.ownSnapToFrac L₁' Γ_mid s.Γ_symB₀ S₁' (fun ℓ hl => hL1 ℓ (by rwa [c1 ℓ]))
        (fun σ hs => by dsimp only [Γ_mid]; rcases c2 σ hs with rfl | hs'; simp; by_cases ho : σ = σ_old <;> simp [ho, beq_false_of_ne, hΓ1 σ hs'])
        (fun _ _ => rfl) (fun σ e hs hg => by
          have hne : σ ≠ σ_new := fun h => by subst h; rw [hfr_snap] at hs; cases hs
          obtain ⟨eL, eΓ, eS⟩ := hExt1 (if σ == σ_old then σ_new else σ) e (c3 σ hs) ((hΓ_sb' σ hne).trans hg)
          exact ⟨eL, fun σ' hσ' => by dsimp only [Γ_mid]; by_cases ho : σ' = σ_old <;> simp [ho, beq_false_of_ne, eΓ σ' hσ'], eS⟩)
        (fun ℓ ho => hS1 ℓ (ho.imp (fun h => by rwa [c4 ℓ]) (fun h => by rwa [c5 ℓ]))) v'
    refine hown1.trans ((OwnValLoanFrac_substSymB env L₁' Γ_mid s.Γ_symB₀ Γ_symB₀' S₁' γt σ_new σ_old hΓ_sb' s.F_snap s.snap s.τ_snap v' hfr_snap).2.trans ?_)
    refine (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl)
      (fun σ hs => by
        dsimp only [Γ_mid]
        by_cases ho : σ = σ_old; { subst ho; simp [(hΓ1 σ hs).symm] }; { simp [beq_false_of_ne ho] })
      (fun σ hs => (hΓB1 σ hs).symm) (fun σ e hs hg => ⟨fun _ _ => rfl, fun σ' hσ' => by
        dsimp only [Γ_mid]
        by_cases ho : σ' = σ_old; { subst ho; simp [((hExt1 σ e hs hg).2.1 σ' hσ').symm] }; { simp [beq_false_of_ne ho] }, fun _ _ => rfl⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)).1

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
def Covers {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : AbsShrSidecar T GF Eff pc env γt)
    (items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc))
    (addrPins? : Option (List (LLBC.Loan × MrPlace)) := none) : Prop :=
  match addrPins? with
  | none => ∀ p ∈ items, ∃ s ∈ side.entries, s.aid = p.1 ∧ s.ℓ_root = p.2.1 ∧ s.ℓ_phys = p.2.2.1 ∧ s.pin = p.2.2.2
  | some pins => (∀ p ∈ items, ∃ s ∈ side.entries, s.aid = p.1 ∧ s.ℓ_root = p.2.1 ∧ s.ℓ_phys = p.2.2.1 ∧ s.pin = p.2.2.2) ∧
    (∀ s ∈ side.entries, ∀ q, s.addrPin? = some q → q ∈ pins)
theorem Covers.to_none {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)} {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hcov : side.Covers items addrPins?) : side.Covers items := by
  cases addrPins? with | none => exact hcov | some _ => exact hcov.1
theorem Covers.of_addrPins {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)} {pins : List (LLBC.Loan × MrPlace)}
    (hcov : side.Covers items) (hpins : ∀ s ∈ side.entries, ∀ q, s.addrPin? = some q → q ∈ pins) :
    side.Covers items (some pins) := ⟨hcov, hpins⟩
theorem Covers.lookup {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)} {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hcov : side.Covers items addrPins?) {p} (hp : p ∈ items) :
    ∃ s ∈ side.entries, s.aid = p.1 ∧ s.ℓ_root = p.2.1 ∧ s.ℓ_phys = p.2.2.1 ∧ s.pin = p.2.2.2 := hcov.to_none p hp
theorem Covers.mem_addrPins {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)} {pins : List (LLBC.Loan × MrPlace)}
    (hcov : side.Covers items (some pins)) {s} (hs : s ∈ side.entries) {q} (hq : s.addrPin? = some q) : q ∈ pins := hcov.2 s hs q hq
theorem Covers.empty {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : AbsShrSidecar T GF Eff pc env γt) :
    side.Covers [] := fun _ h => by cases h

/-- Top-level placement invariant for `mkPassthroughEmpty` (`s.topLevelOnly = true`) entries:
    any occurrence of `.loanShr s.ℓ_root` inside `A.entries` (`A.id = s.aid`) must be at top level
    `C = .hole` (`e = .loanShr s.ℓ_root snap'`). -/
def TopLevelWf {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : AbsShrSidecar T GF Eff pc env γt) (Ω : SymState) : Prop :=
  ∀ s ∈ side.entries, s.topLevelOnly = true → ∀ A ∈ Ω.abs, A.id = s.aid → ∀ e ∈ A.entries,
    e.containsLoanShr s.ℓ_root = true → ∃ snap', e = .loanShr s.ℓ_root snap'

def CoversIn {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : AbsShrSidecar T GF Eff pc env γt) (Ω : SymState)
    (items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)) : Prop := side.Covers items ∧ side.TopLevelWf Ω

theorem TopLevelWf.empty_side {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (Ω : SymState) : (empty env γt).TopLevelWf Ω := fun _ h => by cases h
theorem TopLevelWf.empty_state {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} (side : AbsShrSidecar T GF Eff pc env γt) :
    side.TopLevelWf SymState.empty := fun _ _ _ _ hA => by cases hA

/-- Retarget `aid₁` and `aid₂` sidecar entries to `aid_merged` across `MergeAbs` / `mergeParentChild`,
    preserving `topLevelOnly`, `ℓ_root`, `ℓ_phys`, and `pin` identically. -/
def mergeAbs {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (side : AbsShrSidecar T GF Eff pc env γt) (aid₁ aid₂ aid_merged : AbsId) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := side.entries.map fun s =>
    if (s.aid == aid₁) || (s.aid == aid₂) then s.retargetAid aid_merged else s
  nodupRoot := by
    have hmap : (side.entries.map fun s =>
        (if (s.aid == aid₁) || (s.aid == aid₂) then s.retargetAid aid_merged else s).ℓ_root) =
        side.entries.map (·.ℓ_root) :=
      List.map_congr_left fun s _ => by split <;> rfl
    rw [List.map_map, Function.comp_def, hmap]; exact side.nodupRoot

theorem Covers.mergeAbs {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items items' : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hcov : side.Covers items addrPins?) (aid₁ aid₂ aid_merged : AbsId)
    (hmap : ∀ p' ∈ items', ∃ p ∈ items,
      p'.1 = (if (p.1 == aid₁) || (p.1 == aid₂) then aid_merged else p.1) ∧
      p'.2 = p.2) :
    (side.mergeAbs aid₁ aid₂ aid_merged).Covers items' addrPins? := by
  have hbase : (side.mergeAbs aid₁ aid₂ aid_merged).Covers items' := fun p' hp' => by
    obtain ⟨p, hp, h1, h2⟩ := hmap p' hp'
    obtain ⟨s, hs, a1, a2, a3, a4⟩ := hcov.to_none p hp
    refine ⟨if (s.aid == aid₁) || (s.aid == aid₂) then s.retargetAid aid_merged else s,
      List.mem_map_of_mem hs, ?_, ?_, ?_, ?_⟩
    · rw [h1, ← a1]; split <;> rfl
    · split <;> simp [AbsShrSidecarEntry.retargetAid, a2, h2]
    · split <;> simp [AbsShrSidecarEntry.retargetAid, a3, h2]
    · split <;> simp [AbsShrSidecarEntry.retargetAid, a4, h2]
  cases addrPins? with
  | none => exact hbase
  | some pins => exact ⟨hbase, fun s' hs' q hq => by
    rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
    by_cases hm : ((s.aid == aid₁) || (s.aid == aid₂)) = true
    · simp only [hm, ↓reduceIte, AbsShrSidecarEntry.retargetAid] at hq; exact hcov.2 s hs q hq
    · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte] at hq; exact hcov.2 s hs q hq⟩

theorem TopLevelWf.mergeAbs {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt} {Ω Ω' : SymState}
    (hwf : side.TopLevelWf Ω) (aid₁ aid₂ aid_merged : AbsId)
    (huniq_shr : ∀ s ∈ side.entries, s.topLevelOnly = true →
      ∀ B ∈ Ω.abs, B.id ≠ s.aid → ∀ e ∈ B.entries, e.containsLoanShr s.ℓ_root = false)
    (hsub : ∀ A' ∈ Ω'.abs, ∀ e ∈ A'.entries,
      if A'.id == aid_merged then
        ∃ A ∈ Ω.abs, (A.id = aid₁ ∨ A.id = aid₂) ∧ e ∈ A.entries
      else A'.id ≠ aid₁ ∧ A'.id ≠ aid₂ ∧ ∃ A ∈ Ω.abs, A.id = A'.id ∧ e ∈ A.entries) :
    (side.mergeAbs aid₁ aid₂ aid_merged).TopLevelWf Ω' := by
  intro s' hs' htop A' hA' hid e he hcl
  simp only [AbsShrSidecar.mergeAbs, List.mem_map] at hs'
  rcases hs' with ⟨s, hs, rfl⟩
  have hsub_e := hsub A' hA' e he
  by_cases hm : ((s.aid == aid₁) || (s.aid == aid₂)) = true
  · simp only [hm, ↓reduceIte, AbsShrSidecarEntry.retargetAid] at htop hid hcl ⊢
    simp only [hid, beq_self_eq_true, ↓reduceIte] at hsub_e
    obtain ⟨A₀, hA₀, _, he₀⟩ := hsub_e
    by_cases hAid : A₀.id = s.aid
    · exact hwf s hs htop A₀ hA₀ hAid e he₀ hcl
    · rw [huniq_shr s hs htop A₀ hA₀ hAid e he₀] at hcl; cases hcl
  · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte] at htop hid hcl ⊢
    have hnot_m : (A'.id == aid_merged) = false := by
      cases hc : (A'.id == aid_merged) with
      | false => rfl
      | true =>
        simp only [hc, ↓reduceIte] at hsub_e
        obtain ⟨A₀, hA₀, h12, he₀⟩ := hsub_e
        have hne : A₀.id ≠ s.aid := by
          intro heq; apply hm; rw [← heq]; rcases h12 with h1 | h2; { simp [h1] }; { simp [h2] }
        rw [huniq_shr s hs htop A₀ hA₀ hne e he₀] at hcl; cases hcl
    simp only [hnot_m, Bool.false_eq_true, ↓reduceIte] at hsub_e
    obtain ⟨_, _, A₀, hA₀, hAid, he₀⟩ := hsub_e
    exact hwf s hs htop A₀ hA₀ (hAid.trans hid) e he₀ hcl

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
      s.Γ_symB₀.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    AbsShrSidecar T GF Eff pc env γt where
  entries := side.entries.attach.map fun ⟨s, hs⟩ =>
    s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs) (hfr_snap s hs) (hfr_sb s hs)
  nodupRoot := by
    have hmap : ((side.entries.attach.map fun ⟨s, hs⟩ =>
        s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs) (hfr_snap s hs) (hfr_sb s hs)).map (·.ℓ_root)) =
        side.entries.map (fun s => if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root) := by
      apply List.ext_getElem (by simp); intro i h1 h2; simp [AbsShrSidecarEntry.substLoan]
    rw [hmap]; exact LocalShrSidecar.pa_nodup_retarget (·.ℓ_root) side.entries ℓ_new ℓ_old side.nodupRoot hfresh

theorem Covers.retargetRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items items' : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hcov : side.Covers items addrPins?) (ℓ_new ℓ_old : LLBC.Loan)
    (L₀_tr : ∀ s ∈ side.entries, LLBC.Loan → LLBC.Loan)
    (hL_new : ∀ s (hs : s ∈ side.entries), L₀_tr s hs ℓ_new = s.L₀ ℓ_old)
    (hL_ne : ∀ s (hs : s ∈ side.entries) ℓ, ℓ ≠ ℓ_new → L₀_tr s hs ℓ = s.L₀ ℓ)
    (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsLoan ℓ_new = false)
    (hfr_sb : ∀ s ∈ side.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hmap : ∀ p' ∈ items', ∃ p ∈ items,
      p'.1 = p.1 ∧ p'.2.1 = (if p.2.1 == ℓ_old then ℓ_new else p.2.1) ∧
      p'.2.2.1 = p.2.2.1 ∧ p'.2.2.2 = p.2.2.2) :
    (side.retargetRoot ℓ_new ℓ_old L₀_tr hL_new hL_ne hfresh hfr_snap hfr_sb).Covers items' addrPins? := by
  have hbase : (side.retargetRoot ℓ_new ℓ_old L₀_tr hL_new hL_ne hfresh hfr_snap hfr_sb).Covers items' := fun p' hp' => by
    obtain ⟨p, hp, h1, h2, h3, h4⟩ := hmap p' hp'
    obtain ⟨s, hs, a1, a2, a3, a4⟩ := hcov.to_none p hp
    refine ⟨s.substLoan ℓ_new ℓ_old (L₀_tr s hs) (hL_new s hs) (hL_ne s hs) (hfr_snap s hs) (hfr_sb s hs),
      List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, rfl⟩,
      a1.trans h1.symm, ?_, a3.trans h3.symm, a4.trans h4.symm⟩
    dsimp only [AbsShrSidecarEntry.substLoan]; rw [a2, h2]
  cases addrPins? with
  | none => exact hbase
  | some pins => exact ⟨hbase, fun s' hs' q hq => by
    simp only [AbsShrSidecar.retargetRoot, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hs'
    rcases hs' with ⟨s, hs, rfl⟩; exact hcov.2 s hs q hq⟩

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
    have hmap : ((side.entries.attach.map fun ⟨s, hs⟩ =>
        s.substSymB σ_new σ_old (Γ_sb_tr s hs) (hΓ_sb' s hs) (hfr_snap s hs)).map (·.ℓ_root)) =
        side.entries.map (·.ℓ_root) := by
      apply List.ext_getElem (by simp); intro i h1 h2; simp [AbsShrSidecarEntry.substSymB]
    rw [hmap]; exact side.nodupRoot

theorem Covers.substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    {addrPins? : Option (List (LLBC.Loan × MrPlace))}
    (hcov : side.Covers items addrPins?) (σ_new σ_old : SymId)
    (Γ_sb_tr : ∀ s ∈ side.entries, SymBValEnv)
    (hΓ_sb' : ∀ s (hs : s ∈ side.entries) σ, σ ≠ σ_new →
      (Γ_sb_tr s hs).get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsSymB σ_new = false) :
    (side.substSymB σ_new σ_old Γ_sb_tr hΓ_sb' hfr_snap).Covers items addrPins? := by
  have hbase : (side.substSymB σ_new σ_old Γ_sb_tr hΓ_sb' hfr_snap).Covers items := fun p hp => by
    obtain ⟨s, hs, a1, a2, a3, a4⟩ := hcov.to_none p hp
    exact ⟨s.substSymB σ_new σ_old (Γ_sb_tr s hs) (hΓ_sb' s hs) (hfr_snap s hs),
      List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, rfl⟩, a1, a2, a3, a4⟩
  cases addrPins? with
  | none => exact hbase
  | some pins => exact ⟨hbase, fun s' hs' q hq => by
    simp only [AbsShrSidecar.substSymB, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hs'
    rcases hs' with ⟨s, hs, rfl⟩; exact hcov.2 s hs q hq⟩

private theorem pa_substLoan_val_containsLoanShr_rev {ℓ_new ℓ_old ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = true →
      ∃ ℓ₁, v.containsLoanShr ℓ₁ = true ∧ (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) = ℓ := by
  intro v; induction v using SymVal.ind with
  | loanShr ℓ₀ sn ih =>
    simp only [SymVal.substLoan, SymVal.containsLoanShr, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨ℓ₀, Or.inl (beq_self_eq_true ℓ₀), (beq_iff_eq.mp h).symm⟩
    · obtain ⟨ℓ₁, h1, heq⟩ := ih h; exact ⟨ℓ₁, Or.inr h1, heq⟩
  | borrowMut _ inner ih | box inner ih =>
    simp only [SymVal.substLoan, SymVal.containsLoanShr]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substLoan, pa_map_attach_fn (SymVal.substLoan ℓ_new ℓ_old), SymVal.containsLoanShr,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    rintro ⟨_, ⟨f, hf, rfl⟩, hcf⟩
    obtain ⟨ℓ₁, h1, heq⟩ := ih f hf hcf
    exact ⟨ℓ₁, ⟨f, hf, h1⟩, heq⟩
  | _ => intro h; simp [SymVal.substLoan, SymVal.containsLoanShr] at h

theorem TopLevelWf.retargetRoot {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt} {Ω : SymState} (hwf : side.TopLevelWf Ω) (ℓ_new ℓ_old : LLBC.Loan)
    (L₀_tr : ∀ s ∈ side.entries, LLBC.Loan → LLBC.Loan) (hL_new : ∀ s (hs : s ∈ side.entries), L₀_tr s hs ℓ_new = s.L₀ ℓ_old)
    (hL_ne : ∀ s (hs : s ∈ side.entries) ℓ, ℓ ≠ ℓ_new → L₀_tr s hs ℓ = s.L₀ ℓ) (hfresh : ∀ s ∈ side.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsLoan ℓ_new = false)
    (hfr_sb : ∀ s ∈ side.entries, ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hno_new : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoanShr ℓ_new = false) :
    (side.retargetRoot ℓ_new ℓ_old L₀_tr hL_new hL_ne hfresh hfr_snap hfr_sb).TopLevelWf (Ω.substLoan ℓ_new ℓ_old) := by
  intro s' hs' htop A' hA' hid e' he' hcl'
  simp only [AbsShrSidecar.retargetRoot, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hs'; rcases hs' with ⟨s, hs, rfl⟩
  simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A₀, hA₀, rfl⟩
  simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e₀, he₀, rfl⟩
  dsimp only [AbsShrSidecarEntry.substLoan] at htop hid hcl'
  have hrev : ∃ ℓ₁, e₀.containsLoanShr ℓ₁ = true ∧ (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) = (if s.ℓ_root == ℓ_old then ℓ_new else s.ℓ_root) := by
    cases e₀ with
    | loanShr ℓ₀ _ => simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoanShr, Bool.or_eq_true] at hcl' ⊢
                      rcases hcl' with h | h; exact ⟨ℓ₀, Or.inl (beq_self_eq_true ℓ₀), (beq_iff_eq.mp h).symm⟩; obtain ⟨ℓ₁, h1, heq⟩ := pa_substLoan_val_containsLoanShr_rev h; exact ⟨ℓ₁, Or.inr h1, heq⟩
    | borrowMut _ _ => simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoanShr] at hcl' ⊢; exact pa_substLoan_val_containsLoanShr_rev hcl'
    | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoanShr] at hcl'
  obtain ⟨ℓ₁, hcl₀, heq₁⟩ := hrev
  have hℓ₁_eq : ℓ₁ = s.ℓ_root := by
    have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; rw [hno_new A₀ hA₀ e₀ he₀] at hcl₀; cases hcl₀
    by_cases h1 : ℓ₁ = ℓ_old <;> by_cases h2 : s.ℓ_root = ℓ_old
    · exact h1.trans h2.symm
    · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2, Bool.false_eq_true] at heq₁; exact absurd heq₁.symm (hfresh s hs)
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at heq₁; exact absurd heq₁ hne₁
    · simpa [beq_false_of_ne h1, beq_false_of_ne h2] using heq₁
  subst hℓ₁_eq; obtain ⟨snap', rfl⟩ := hwf s hs htop A₀ hA₀ hid e₀ he₀ hcl₀; exact ⟨snap'.substLoan ℓ_new ℓ_old, rfl⟩

theorem TopLevelWf.substSymB {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt} {Ω : SymState} (hwf : side.TopLevelWf Ω) (σ_new σ_old : SymId)
    (Γ_sb_tr : ∀ s ∈ side.entries, SymBValEnv)
    (hΓ_sb' : ∀ s (hs : s ∈ side.entries) σ, σ ≠ σ_new → (Γ_sb_tr s hs).get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ)
    (hfr_snap : ∀ s ∈ side.entries, s.snap.containsSymB σ_new = false) :
    (side.substSymB σ_new σ_old Γ_sb_tr hΓ_sb' hfr_snap).TopLevelWf (Ω.substSymB σ_new σ_old) := by
  intro s' hs' htop A' hA' hid e' he' hcl'
  simp only [AbsShrSidecar.substSymB, List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hs'; rcases hs' with ⟨s, hs, rfl⟩
  simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A₀, hA₀, rfl⟩
  simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e₀, he₀, rfl⟩
  dsimp only [AbsShrSidecarEntry.substSymB] at htop hid hcl'
  have hcl₀ : e₀.containsLoanShr s.ℓ_root = true := by
    cases e₀ with
    | loanShr _ sn | borrowMut _ sn =>
      simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, (AbsShrSidecarEntry.pa_substSymB_contains σ_new σ_old sn).2.2.2.1] using hcl'
    | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr] at hcl'
  obtain ⟨snap', rfl⟩ := hwf s hs htop A₀ hA₀ hid e₀ he₀ hcl₀; exact ⟨snap'.substSymB σ_new σ_old, rfl⟩

end AbsShrSidecar

end AbsShrSidecarSection

/-! ### 4c. `CallShrWandsBag` & `(Γ_symB_free, F_abs_free)` Decoupling (`M54`, `M49b`) -/

section CallShrWandsBagSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
attribute [local simp] Rat.zero_add Rat.add_zero

/-- One caller shared borrow `(aid, idx)` currently parked inside an active `CallShrRegionWand`'s
    `inTokensProp` (so `F_abs_free` maps its `A.entries[idx]` slot to `.parked` while `wit.F_abs`
    retains `.shr q_in`; if `MergeAbs.shrCancel` drops it early, `isCancelled := true`). -/
structure CallParkedBorrow where
  aid         : AbsId
  idx         : Nat
  ℓ_in        : LLBC.Loan
  q_in        : Qp
  isCancelled : Bool := false
  deriving DecidableEq, Repr

/-- Per-region unfired call return wand from `ShrReturnWands` (decoupled from `InterpAbsShrDag`,
    holding already-returned `retCollected` fractions of `retLoans`, with `hinTokens` linking
    `inTokensProp` to the exact `pin.tokOf γt p.q_in (L p.ℓ_in)` tokens of `parkedIn`). -/
structure CallShrRegionWand (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) : Type 2 where
  ownerAid     : AbsId := 0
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
  hinTokens    :
    inTokensProp ⊢@{IProp GF} InterpAbsLoanShrIn S L γt (parkedIn.map fun p => (p.ℓ_in, p.q_in))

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
  isplitl [Hheld]; { iexact Hheld }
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

/-- Fire `w.wand` and unpack `w.inTokensProp` into `InterpAbsLoanShrIn` for every `p ∈ w.parkedIn`. -/
theorem fireTokens {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (w : CallShrRegionWand T GF Eff pc S L γt) (hperm : w.retCollected.Perm w.retLoans) :
    w.inv ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> NaPool γt (↑unsyncN) ∗
        InterpAbsLoanShrIn S L γt (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)) := by
  refine (w.fire hperm).trans ?_
  iintro H; imod H with ⟨Hpool, Hin⟩; imodintro; isplitl [Hpool]; { iexact Hpool }
  iapply w.hinTokens; iexact Hin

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

/-- Intermediate `.loanShr ℓ_root` relay entry moved out of `AbsShrLoanLedger` by
    `absEndSharedLoanDrop` while `bag.cancelledFracSym ℓ_root > 0`. -/
structure CallRelayLedgerEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) : Type 2 where
  ℓ_root : LLBC.Loan
  ℓ_phys : LLBC.Loan
  pin    : ShrLoanPinEntry T GF Eff pc
  q_ret  : Option Qp
  q_tot  : Qp
  hL     : L ℓ_root = ℓ_phys
  hS     : S.get? ℓ_phys = some pin

namespace CallRelayLedgerEntry

noncomputable def retTok {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (r : CallRelayLedgerEntry T GF Eff pc S L γt) : IProp GF :=
  match r.q_ret with
  | some q => r.pin.tokOf γt q r.ℓ_phys
  | none => iprop(emp)

end CallRelayLedgerEntry

/-- Decoupling bag storing active `CallShrRegionWand`s, `SubpinShrParkEntry`s, dropped-relay
    entries `relays`, and physical shared-borrow address pins `addrPins` in `CharonStateWit`. -/
structure CallShrWandsBag (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) : Type 2 where
  wands    : List (CallShrRegionWand T GF Eff pc S L γt)
  subpins  : List (SubpinShrParkEntry T GF Eff pc S γt)
  relays   : List (CallRelayLedgerEntry T GF Eff pc S L γt) := []
  addrPins : List (LLBC.Loan × MrPlace) := []

namespace CallShrWandsBag

def empty (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    CallShrWandsBag T GF Eff pc S L γt where
  wands := []
  subpins := []
  relays := []
  addrPins := []

noncomputable def inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) : IProp GF :=
  iprop(([∗list] w ∈ bag.wands, w.inv) ∗ (([∗list] r ∈ bag.relays, r.retTok) ∗ ([∗list] p ∈ bag.addrPins, p.1 ↦addr p.2)))

theorem empty_inv (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    (empty S L γt).inv ⊣⊢@{IProp GF} emp := by
  unfold inv empty; exact (BI.sep_congr BigSepL.bigSepL_nil ((BI.sep_congr BigSepL.bigSepL_nil BigSepL.bigSepL_nil).trans BI.emp_sep)).trans BI.emp_sep

theorem pushWand {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (w : CallShrRegionWand T GF Eff pc S L γt) :
    w.inv ∗ bag.inv ⊣⊢@{IProp GF} ({ bag with wands := w :: bag.wands } : CallShrWandsBag T GF Eff pc S L γt).inv := by
  unfold inv; dsimp only; isplit
  · iintro ⟨Hw, Hwands, Hrest⟩; isplitl [Hw Hwands]; { iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hw Hwands }; { iexact Hrest }
  · iintro ⟨Hwands, Hrest⟩; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hwands with ⟨Hw, Hwrest⟩; iframe Hw Hwrest Hrest

theorem pushAddrPin {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (ℓ_p : LLBC.Loan) (pl : MrPlace) :
    (ℓ_p ↦addr pl) ∗ bag.inv ⊣⊢@{IProp GF} ({ bag with addrPins := (ℓ_p, pl) :: bag.addrPins } : CallShrWandsBag T GF Eff pc S L γt).inv := by
  unfold inv; dsimp only; isplit
  · iintro ⟨Hp, Hw, Hrel, Hadd⟩; isplitl [Hw]; { iexact Hw }; isplitl [Hrel]; { iexact Hrel }
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hp Hadd
  · iintro ⟨Hw, Hrel, Hadd⟩; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hadd with ⟨Hp, Hadd'⟩; iframe Hp Hw Hrel Hadd'

private theorem pa_bigSepL_addr_extract (ℓ_p : LLBC.Loan) (pl : MrPlace) :
    ∀ (xs : List (LLBC.Loan × MrPlace)), (ℓ_p, pl) ∈ xs →
      ([∗list] p ∈ xs, p.1 ↦addr p.2) ⊢@{IProp GF} (ℓ_p ↦addr pl) ∗ ([∗list] p ∈ xs, p.1 ↦addr p.2)
  | [], h => by cases h
  | x :: xs, h => by
    iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨#Hx, Hxs⟩
    rcases List.mem_cons.mp h with rfl | htl
    · isplitr; { iexact Hx }; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr; { iexact Hx }; { iexact Hxs }
    · icases (pa_bigSepL_addr_extract ℓ_p pl xs htl) $$ Hxs with ⟨#Hp, Hxs'⟩
      isplitr; { iexact Hp }; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr; { iexact Hx }; { iexact Hxs' }

theorem extractAddrPin {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) {ℓ_p : LLBC.Loan} {pl : MrPlace} (hmem : (ℓ_p, pl) ∈ bag.addrPins) :
    bag.inv ⊢@{IProp GF} (ℓ_p ↦addr pl) ∗ bag.inv := by
  unfold inv; iintro ⟨Hw, Hrel, Hadd⟩; icases (pa_bigSepL_addr_extract ℓ_p pl bag.addrPins hmem) $$ Hadd with ⟨#Hp, Hadd'⟩
  isplitr; { iexact Hp }; iframe Hw Hrel Hadd'

theorem fireAt {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {pre post : List (CallShrRegionWand T GF Eff pc S L γt)} {w : CallShrRegionWand T GF Eff pc S L γt}
    {subpins : List (SubpinShrParkEntry T GF Eff pc S γt)} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    {addrPins : List (LLBC.Loan × MrPlace)} (hperm : w.retCollected.Perm w.retLoans) :
    ({ wands := pre ++ w :: post, subpins := subpins, relays := relays, addrPins := addrPins } : CallShrWandsBag T GF Eff pc S L γt).inv ∗
      NaPool γt (↑unsyncN) ⊢@{IProp GF} |={⊤}=> NaPool γt (↑unsyncN) ∗ w.inTokensProp ∗
        ({ wands := pre ++ post, subpins := subpins, relays := relays, addrPins := addrPins } : CallShrWandsBag T GF Eff pc S L γt).inv := by
  unfold inv; dsimp only; iintro ⟨⟨Hbag, Hrest⟩, Hpool⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hbag with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hw, Hpost⟩
  imod (w.fire hperm) $$ [Hw Hpool] with ⟨Hpool', Hin⟩; { iframe Hw Hpool }
  imodintro; iframe Hpool' Hin; isplitr [Hrest]; { iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost }; { iexact Hrest }

theorem depositAt {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {pre post : List (CallShrRegionWand T GF Eff pc S L γt)} {w : CallShrRegionWand T GF Eff pc S L γt}
    {subpins : List (SubpinShrParkEntry T GF Eff pc S γt)} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    {addrPins : List (LLBC.Loan × MrPlace)} {ℓ_ret : LLBC.Loan} {q_ret : Qp} {pin : ShrLoanPinEntry T GF Eff pc}
    (hS : S.get? (L ℓ_ret) = some pin) :
    ({ wands := pre ++ w :: post, subpins := subpins, relays := relays, addrPins := addrPins } : CallShrWandsBag T GF Eff pc S L γt).inv ∗
      pin.tokOf γt q_ret (L ℓ_ret) ⊢@{IProp GF}
      ({ wands := pre ++ (w.deposit ℓ_ret q_ret) :: post, subpins := subpins, relays := relays, addrPins := addrPins } : CallShrWandsBag T GF Eff pc S L γt).inv := by
  unfold inv; dsimp only; iintro ⟨⟨Hbag, Hrest⟩, Htok⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hbag with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hw, Hpost⟩
  ihave Hw' := (w.deposit_inv hS) $$ [Hw Htok]; { iframe Hw Htok }
  isplitr [Hrest]
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hpre]; { iexact Hpre }
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hw' Hpost
  · iexact Hrest

/-- Cancelled-parked shared fraction anchored at symbolic loan `ℓ_root` across a wand list. -/
def cancelledFracWs {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (ws : List (CallShrRegionWand T GF Eff pc S L γt)) (ℓ_root : LLBC.Loan) : Rat :=
  (ws.flatMap fun w => w.parkedIn.map fun p =>
    if p.isCancelled && (p.ℓ_in == ℓ_root) then p.q_in.val else (0 : Rat)).sum

/-- Total cancelled-parked shared fraction anchored at symbolic loan `ℓ_root`. -/
def cancelledFracSym {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (ℓ_root : LLBC.Loan) : Rat :=
  cancelledFracWs bag.wands ℓ_root

private theorem pa_rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind
private theorem pa_rat_add_nonneg_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by grind
private theorem pa_rat_add_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) : b ≤ a + c := by grind
private theorem pa_rat_lt_le_trans {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind
private theorem pa_rat_le_trans {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by grind

private theorem pa_list_rat_sum_nonneg : ∀ (xs : List Rat), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum
  | [], _ => Rat.le_refl
  | x :: xs, h => by
    simp only [List.sum_cons]
    exact pa_rat_add_nonneg (h x (.head _)) (pa_list_rat_sum_nonneg xs fun z hz => h z (.tail _ hz))

theorem cancelledFracSym_nonneg {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (ℓ_root : LLBC.Loan) :
    0 ≤ bag.cancelledFracSym ℓ_root := by
  unfold cancelledFracSym cancelledFracWs
  refine pa_list_rat_sum_nonneg _ fun x hx => ?_
  simp only [List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨w, _, p, _, rfl⟩
  split; { exact Rat.le_of_lt p.q_in.2 }; { exact Rat.le_refl }

@[simp] theorem cancelledFracSym_empty (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (ℓ_root : LLBC.Loan) :
    (empty S L γt).cancelledFracSym ℓ_root = 0 := rfl

theorem cancelledFracSym_substLoan {S S' : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt)
    (bag' : CallShrWandsBag T GF Eff pc S' L' γt) (ℓ_new ℓ_old ℓ_root : LLBC.Loan)
    (hp : bag'.wands.map (·.parkedIn) = bag.wands.map fun w =>
      w.parkedIn.map fun p => { p with ℓ_in := if p.ℓ_in == ℓ_old then ℓ_new else p.ℓ_in })
    (hfr : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new) (hfr_r : ℓ_root ≠ ℓ_new) :
    bag'.cancelledFracSym (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) = bag.cancelledFracSym ℓ_root := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  let term : LLBC.Loan → CallParkedBorrow → Rat := fun r p =>
    if p.isCancelled && (p.ℓ_in == r) then p.q_in.val else (0 : Rat)
  have hconv : ∀ (ws' : List (CallShrRegionWand T GF Eff pc S' L' γt))
      (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
      ws'.map (·.parkedIn) = ws.map (fun w => w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
      (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new) →
      (ws'.flatMap fun w => w.parkedIn.map (term (ren ℓ_root))).sum =
        (ws.flatMap fun w => w.parkedIn.map (term ℓ_root)).sum := by
    intro ws'; induction ws' with
    | nil => intro ws heq _; cases ws <;> simp at heq; rfl
    | cons w' ws' ih =>
      intro ws heq hfr_w; cases ws with
      | nil => simp at heq
      | cons w ws =>
        simp only [List.map_cons, List.cons.injEq] at heq
        simp only [List.flatMap_cons, List.sum_append]
        rw [ih ws heq.2 (fun z hz => hfr_w z (.tail _ hz)), heq.1]
        congr 1; have hps := hfr_w w (.head _); clear ih heq ws' hfr_w ws
        revert hps; induction w.parkedIn with
        | nil => intro _; rfl
        | cons p ps ihp =>
          intro hps; simp only [List.map_cons, List.sum_cons, ihp (fun z hz => hps z (.tail _ hz))]
          congr 1
          have hne : p.ℓ_in ≠ ℓ_new := hps p (.head _)
          have hbeq : (ren p.ℓ_in == ren ℓ_root) = (p.ℓ_in == ℓ_root) := by
            apply Bool.eq_iff_iff.mpr; dsimp only [ren]; simp only [beq_iff_eq]
            by_cases h1 : p.ℓ_in = ℓ_old <;> by_cases h2 : ℓ_root = ℓ_old
            · simp [h1, h2]
            · rw [ite_eq_left h1, ite_eq_right h2]; exact ⟨fun h => absurd h.symm hfr_r, fun h => absurd (h1.symm.trans h).symm h2⟩
            · rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨fun h => absurd h hne, fun h => absurd (h.trans h2) h1⟩
            · rw [ite_eq_right h1, ite_eq_right h2]
          dsimp only [term]; rw [hbeq]
  exact hconv bag'.wands bag.wands hp hfr

/-- Total active (`!isCancelled`) parked shared fraction at `(aid, idx)`. -/
def parkedActiveFracAt {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx : Nat) : Rat :=
  (bag.wands.flatMap fun w => w.parkedIn.map fun p =>
    if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum

theorem parkedActiveFracAt_nonneg {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx : Nat) :
    0 ≤ bag.parkedActiveFracAt aid idx := by
  unfold parkedActiveFracAt
  refine pa_list_rat_sum_nonneg _ fun x hx => ?_
  simp only [List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨w, _, p, _, rfl⟩
  split; { exact Rat.le_of_lt p.q_in.2 }; { exact Rat.le_refl }

@[simp] theorem parkedActiveFracAt_empty (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (aid : AbsId) (idx : Nat) :
    (empty S L γt).parkedActiveFracAt aid idx = 0 := rfl

private theorem pa_parked_single_pos {ps : List CallParkedBorrow} {p : CallParkedBorrow}
    (hp : p ∈ ps) (hnc : p.isCancelled = false) :
    0 < (ps.map fun q =>
      if !q.isCancelled && (q.aid == p.aid) && (q.idx == p.idx) then q.q_in.val else (0 : Rat)).sum := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | htl
    · have hnn : 0 ≤ (qs.map fun q =>
          if !q.isCancelled && (q.aid == p.aid) && (q.idx == p.idx) then q.q_in.val else (0 : Rat)).sum :=
        pa_list_rat_sum_nonneg _ fun _ hx => by
          rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
          split; { exact Rat.le_of_lt r.q_in.2 }; { exact Rat.le_refl }
      have hhd : (if !p.isCancelled && (p.aid == p.aid) && (p.idx == p.idx) then p.q_in.val else (0 : Rat)) = p.q_in.val := by
        simp [hnc]
      rw [hhd]; exact pa_rat_lt_le_trans p.q_in.2 (pa_rat_add_nonneg_right hnn)
    · have hhd : 0 ≤ (if !q.isCancelled && (q.aid == p.aid) && (q.idx == p.idx) then q.q_in.val else (0 : Rat)) := by
        split; { exact Rat.le_of_lt q.q_in.2 }; { exact Rat.le_refl }
      exact pa_rat_lt_le_trans (ih htl) (pa_rat_add_nonneg_left hhd Rat.le_refl)

theorem parkedActiveFracAt_pos_of_mem {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {bag : CallShrWandsBag T GF Eff pc S L γt} {w : CallShrRegionWand T GF Eff pc S L γt}
    {p : CallParkedBorrow} (hw : w ∈ bag.wands) (hp : p ∈ w.parkedIn)
    (hnc : p.isCancelled = false) :
    0 < bag.parkedActiveFracAt p.aid p.idx := by
  unfold parkedActiveFracAt
  suffices h : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt), w ∈ ws →
      0 < (ws.flatMap fun w1 => w1.parkedIn.map fun q =>
        if !q.isCancelled && (q.aid == p.aid) && (q.idx == p.idx) then q.q_in.val else (0 : Rat)).sum from
    h bag.wands hw
  intro ws hmem; induction ws with
  | nil => cases hmem
  | cons w0 ws ih =>
    rw [List.flatMap_cons, List.sum_append]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hnn : 0 ≤ (ws.flatMap fun w1 => w1.parkedIn.map fun q =>
          if !q.isCancelled && (q.aid == p.aid) && (q.idx == p.idx) then q.q_in.val else (0 : Rat)).sum :=
        pa_list_rat_sum_nonneg _ fun _ hx => by
          simp only [List.mem_flatMap, List.mem_map] at hx; rcases hx with ⟨_, _, r, _, rfl⟩
          split; { exact Rat.le_of_lt r.q_in.2 }; { exact Rat.le_refl }
      exact pa_rat_lt_le_trans (pa_parked_single_pos hp hnc) (pa_rat_add_nonneg_right hnn)
    · have hnn : 0 ≤ (w0.parkedIn.map fun q =>
          if !q.isCancelled && (q.aid == p.aid) && (q.idx == p.idx) then q.q_in.val else (0 : Rat)).sum :=
        pa_list_rat_sum_nonneg _ fun _ hx => by
          rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
          split; { exact Rat.le_of_lt r.q_in.2 }; { exact Rat.le_refl }
      exact pa_rat_lt_le_trans (ih htl) (pa_rat_add_nonneg_left hnn Rat.le_refl)

/-- Pure coherence linking `Γ_symB` (ledger accounting) and `Γ_symB_free` (unwrapped DAG),
    enforcing `bag.subpins = []` (`expandSymRefShr` recombines `subpinShrTok` inside `OwnAbsShrEntryEager`)
    so `Γ_symB_free.get? σ = Γ_symB.get? σ` for all `σ`. -/
def symBFreeCoherent {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Γ_symB Γ_symB_free : SymBValEnv) (bag : CallShrWandsBag T GF Eff pc S L γt) : Prop :=
  bag.subpins = [] ∧
  (bag.subpins.map (·.σ)).Nodup ∧
  ∀ σ : SymId,
    ((∀ s ∈ bag.subpins, s.σ ≠ σ) → Γ_symB_free.get? σ = Γ_symB.get? σ) ∧
    (∀ s ∈ bag.subpins, s.σ = σ →
      Γ_symB.get? σ = some s.e_full ∧ Γ_symB_free.get? σ = some s.e_half)

theorem symBFreeCoherent_empty {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Γ_symB : SymBValEnv) :
    symBFreeCoherent Γ_symB Γ_symB (empty S L γt) :=
  ⟨rfl, List.nodup_nil, fun _ => ⟨fun _ => rfl, fun _ h => False.elim (by cases h)⟩⟩

/-- Inductive topological well-formedness of the wand stack `ws` (newest at head) against `relays`. -/
def WandListWf {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω : SymState) (ws : List (CallShrRegionWand T GF Eff pc S L γt))
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)) : Prop :=
  match ws with
  | [] => True
  | w :: ws' =>
    ((w.retLoans.map Prod.fst).Nodup ∧
      ∀ p ∈ w.retLoans, p.2 = 1 ∧ ∃ pin, S.get? (L p.1) = some pin ∧ pin.isCallRetHi = true) ∧
    (∀ p ∈ w.retLoans, ∀ w' ∈ ws', ∀ p' ∈ w'.retLoans, p'.1 ≠ p.1) ∧
    (∀ p ∈ w.retLoans, (∀ q ∈ w.parkedIn, q.ℓ_in ≠ p.1) ∧ (∀ w' ∈ ws', ∀ q ∈ w'.parkedIn, q.ℓ_in ≠ p.1)) ∧
    (∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = w.ownerAid) ∧
    (∀ p ∈ w.parkedIn, p.isCancelled = true →
      ((∃ A ∈ Ω.abs, A.id = w.ownerAid ∧ ∃ sn, AbsProjEntry.loanShr p.ℓ_in sn ∈ A.entries) ∨
       (∃ r ∈ relays, r.ℓ_root = p.ℓ_in)) ∧
      (∀ w' ∈ ws', ∀ pr ∈ w'.retLoans, pr ∉ w'.retCollected → pr.1 = p.ℓ_in → w'.ownerAid = w.ownerAid)) ∧
    (w.retCollected.map Prod.fst).Nodup ∧
    (∀ c ∈ w.retCollected, c ∈ w.retLoans) ∧
    (∀ p ∈ w.retLoans, p ∉ w.retCollected →
      (∃ A ∈ Ω.abs, A.id = w.ownerAid ∧ ∃ sn, AbsProjEntry.loanShr p.1 sn ∈ A.entries) ∨
      (∃ r ∈ relays, r.ℓ_root = p.1 ∧ r.q_tot = p.2)) ∧
    WandListWf Ω ws' relays

/-- Pure coherence linking `F_abs` (ledger accounting) and `F_abs_free` (unwrapped DAG). -/
def fAbsFreeCoherent {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω : SymState) (F_abs F_abs_free : AbsId → List AbsEntryFrac)
    (bag : CallShrWandsBag T GF Eff pc S L γt) : Prop :=
  (∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false →
    ∃ A ∈ Ω.abs, A.id = p.aid ∧ ∃ ty, A.entries[p.idx]? = some (.borrowShr p.ℓ_in ty)) ∧
  ((bag.relays.map (·.ℓ_root)).Nodup ∧
    ∀ r ∈ bag.relays, ¬ Ω.containsLoan r.ℓ_root ∧
      optQpVal r.q_ret + bag.cancelledFracSym r.ℓ_root = r.q_tot.val) ∧
  (∀ A ∈ Ω.abs,
    (∀ f ∈ F_abs A.id, f ≠ .parked) ∧
    (F_abs A.id).length = A.entries.length ∧
    (F_abs_free A.id).length = A.entries.length ∧
    ∀ idx : Nat, ∀ e ∈ A.entries[idx]?,
      match e with
      | .borrowShr ℓ_in _ =>
        let q_park := bag.parkedActiveFracAt A.id idx
        (∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn,
          p.isCancelled = false → p.aid = A.id → p.idx = idx → p.ℓ_in = ℓ_in) ∧
        ((q_park = 0 ∧ (F_abs_free A.id)[idx]? = (F_abs A.id)[idx]?) ∨
         (0 < q_park ∧ ∃ q_tot : Qp,
           (F_abs A.id)[idx]? = some (.shr q_tot) ∧
           (((F_abs_free A.id)[idx]? = some .parked ∧ q_tot.val = q_park) ∨
            (∃ q_free : Qp, (F_abs_free A.id)[idx]? = some (.shr q_free) ∧
              q_tot.val = q_free.val + q_park))))
      | _ => (F_abs_free A.id)[idx]? = (F_abs A.id)[idx]?) ∧
  WandListWf Ω bag.wands bag.relays

theorem fAbsFreeCoherent_empty {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω : SymState) (F_abs : AbsId → List AbsEntryFrac)
    (hF : ∀ A ∈ Ω.abs, (F_abs A.id).length = A.entries.length)
    (hnoPark : ∀ A ∈ Ω.abs, ∀ f ∈ F_abs A.id, f ≠ .parked := by intro _ h; cases h) :
    fAbsFreeCoherent Ω F_abs F_abs (empty S L γt) := by
  refine ⟨fun _ h => False.elim (by cases h), ⟨List.nodup_nil, fun _ h => False.elim (by cases h)⟩,
    fun A hA => ⟨hnoPark A hA, hF A hA, hF A hA, fun idx e _ => ?_⟩, trivial⟩
  cases e <;> try rfl
  exact ⟨fun _ h => False.elim (by cases h), Or.inl ⟨rfl, rfl⟩⟩

/-- Remap active parked borrows and `ownerAid` on `A₁`/`A₂` across `MergeAbs`. -/
def mergeAbs {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    (aid₁ aid₂ newId : AbsId) (map₁ map₂ : Nat → Option Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        ownerAid := if (w.ownerAid == aid₁) || (w.ownerAid == aid₂) then newId else w.ownerAid
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid₁) then
            match map₁ p.idx with
            | some i' => { p with aid := newId, idx := i' }
            | none => { p with isCancelled := true }
          else if !p.isCancelled && (p.aid == aid₂) then
            match map₂ p.idx with
            | some i' => { p with aid := newId, idx := i' }
            | none => { p with isCancelled := true }
          else p
        hinTokens := by
          have hmap : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid₁) then
                match map₁ p.idx with
                | some i' => { p with aid := newId, idx := i' }
                | none => { p with isCancelled := true }
              else if !p.isCancelled && (p.aid == aid₂) then
                match map₂ p.idx with
                | some i' => { p with aid := newId, idx := i' }
                | none => { p with isCancelled := true }
              else p).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]
            split; { cases map₁ p.idx <;> rfl }; { split; { cases map₂ p.idx <;> rfl }; { rfl } }
          rw [hmap]; exact w.hinTokens } }

theorem mergeAbs_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    (aid₁ aid₂ newId : AbsId) (map₁ map₂ : Nat → Option Nat) :
    (bag.mergeAbs aid₁ aid₂ newId map₁ map₂).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold inv mergeAbs; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩

/-- Remap active parked borrows across `absEndDupSharedBorrow` erasing `idx + 1` into `idx`
    and shifting indices `> idx + 1` down by `1` without changing `inv` or `cancelledFracSym`. -/
def dupSharedBorrow {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx : Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) then
            if p.idx == idx + 1 then { p with idx := idx }
            else if idx + 1 < p.idx then { p with idx := p.idx - 1 }
            else p
          else p
        hinTokens := by
          have hmap : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid) then
                if p.idx == idx + 1 then { p with idx := idx }
                else if idx + 1 < p.idx then { p with idx := p.idx - 1 }
                else p
              else p).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split; { split; { rfl }; { split <;> rfl } }; { rfl }
          rw [hmap]; exact w.hinTokens } }

theorem dupSharedBorrow_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx : Nat) :
    (bag.dupSharedBorrow aid idx).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold inv dupSharedBorrow; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩

theorem dupSharedBorrow_cancelledFracSym {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx : Nat) (ℓ_root : LLBC.Loan) :
    (bag.dupSharedBorrow aid idx).cancelledFracSym ℓ_root = bag.cancelledFracSym ℓ_root := by
  unfold cancelledFracSym cancelledFracWs dupSharedBorrow; dsimp only
  congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp_def]; split; { split; { rfl }; { split <;> rfl } }; { rfl }

/-- Total index-remap helper on `w.parkedIn` for ancestor `aid` (used by `endAbsFlat`/`endAbsDag`). -/
def remapAbsEntries {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (mapIdx : Nat → Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) then { p with idx := mapIdx p.idx } else p
        hinTokens := by
          have hm : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid) then { p with idx := mapIdx p.idx } else p).map
                (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split <;> rfl
          rw [hm]; exact w.hinTokens } }

theorem remapAbsEntries_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (mapIdx : Nat → Nat) :
    (bag.remapAbsEntries aid mapIdx).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold inv remapAbsEntries; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩

theorem remapAbsEntries_cancelledFracSym {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (mapIdx : Nat → Nat) (ℓ_root : LLBC.Loan) :
    (bag.remapAbsEntries aid mapIdx).cancelledFracSym ℓ_root = bag.cancelledFracSym ℓ_root := by
  unfold cancelledFracSym cancelledFracWs remapAbsEntries; dsimp only
  congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split <;> rfl

private theorem pa_nodup_mem_eq_of_key {α β : Type _} (key : α → β) :
    ∀ xs : List α, (xs.map key).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs → key a = key b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | _ :: xs, hnd, _, _, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact pa_nodup_mem_eq_of_key key xs hnd.2 ha' hb' he

private theorem pa_rat_sum_eq_zero : ∀ xs : List Rat, (∀ x ∈ xs, x = 0) → xs.sum = 0
  | [], _ => rfl | x :: xs, h => by simp [h x (.head _), pa_rat_sum_eq_zero xs fun z hz => h z (.tail _ hz)]

private theorem pa_mem_abs_eq_of_findAbs? {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hB : B ∈ Ω.abs) (hid : B.id = aid) : B = A := by
  dsimp only [SymState.findAbs?, SymState.UniqueAbsAt] at hA huniq; generalize Ω.abs = xs at hA huniq hB
  induction xs with | nil => cases hB | cons x xs ih =>
    simp only [List.find?_cons] at hA; simp only [List.countP_cons] at huniq
    by_cases hx : x.id = aid
    · simp only [hx, beq_self_eq_true, ↓reduceIte] at hA huniq; cases hA; have h0 : xs.countP (fun X => X.id == aid) = 0 := by omega
      rcases List.mem_cons.mp hB with rfl | htl
      · rfl
      · exfalso; have hp : 0 < xs.countP (fun X => X.id == aid) := List.countP_pos_iff.mpr ⟨B, htl, beq_iff_eq.mpr hid⟩; omega
    · simp only [beq_false_of_ne hx] at hA huniq; rcases List.mem_cons.mp hB with rfl | htl; exact absurd hid hx; exact ih hA huniq htl

private theorem pa_perm_filter_not {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter fun x => !p x)
  | [] => .nil
  | x :: xs => by
    have ih := pa_perm_filter_not p xs; cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · exact List.Perm.cons x ih

private theorem pa_perm_filter_pred {α : Type} [DecidableEq α] (pred : α → Bool) {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hpred : ∀ a, pred a = true ↔ a ∉ ys) (hsub : ∀ y ∈ ys, y ∈ xs) :
    (ys ++ xs.filter pred).Perm xs := by
  refine cntPerm_of_nodup_iff (List.nodup_append.mpr ⟨hy, hx.sublist List.filter_sublist,
    fun y hy1 z hy2 heq => ?_⟩) hx fun a => ?_
  · subst heq; exact (hpred y).mp (List.mem_filter.mp hy2).2 hy1
  · rw [List.mem_append, List.mem_filter, hpred a]
    exact ⟨fun | .inl h => hsub a h | .inr ⟨h, _⟩ => h, fun ha => by
      by_cases h : a ∈ ys; { exact Or.inl h }; { exact Or.inr ⟨ha, h⟩ }⟩

private theorem pa_wandListWf_tail {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)} :
    ∀ (pre ws : List (CallShrRegionWand T GF Eff pc S L γt)), WandListWf Ω (pre ++ ws) relays → WandListWf Ω ws relays
  | [], _, h => h | _ :: pre, ws, h => pa_wandListWf_tail pre ws h.2.2.2.2.2.2.2.2

private theorem pa_wandListWf_cancelled_ne {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)} {aid : AbsId} {w : CallShrRegionWand T GF Eff pc S L γt}
    {ws' : List (CallShrRegionWand T GF Eff pc S L γt)} (hw_aid : w.ownerAid = aid) :
    ∀ (pre : List (CallShrRegionWand T GF Eff pc S L γt)), WandListWf Ω (pre ++ w :: ws') relays → (∀ w₀ ∈ pre, w₀.ownerAid ≠ aid) →
      ∀ p ∈ w.retLoans, p ∉ w.retCollected → ∀ w₁ ∈ pre ++ w :: ws', ∀ q ∈ w₁.parkedIn, q.isCancelled = true → q.ℓ_in ≠ p.1
  | [], hwf, _, p, hp, _, w₁, hw₁, q, hq, _ => (List.mem_cons.mp hw₁).elim
      (fun hw_eq => by subst hw_eq; exact (hwf.2.2.1 p hp).1 q hq) fun htl => (hwf.2.2.1 p hp).2 w₁ htl q hq
  | w₀ :: pre', hwf, hpre, p, hp, hnc, w₁, hw₁, q, hq, hqc => by
    rcases List.mem_cons.mp hw₁ with rfl | htl
    · intro heq
      exact hpre w₁ (.head _) (((hwf.2.2.2.2.1 q hq hqc).2 w (List.mem_append_right _ (.head _)) p hp hnc heq.symm).symm.trans hw_aid)
    · exact pa_wandListWf_cancelled_ne hw_aid pre' hwf.2.2.2.2.2.2.2.2 (fun z hz => hpre z (.tail _ hz)) p hp hnc w₁ htl q hq hqc

private theorem pa_wandListWf_mono_relays {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {relays relays' : List (CallRelayLedgerEntry T GF Eff pc S L γt)} :
    ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)), WandListWf Ω ws relays →
      (∀ w ∈ ws, ∀ q ∈ w.parkedIn, q.isCancelled = true → ∀ r ∈ relays, r.ℓ_root = q.ℓ_in →
        ∃ r' ∈ relays', r'.ℓ_root = r.ℓ_root) →
      (∀ w ∈ ws, ∀ p ∈ w.retLoans, ∀ r ∈ relays, r.ℓ_root = p.1 →
        ∃ r' ∈ relays', r'.ℓ_root = r.ℓ_root ∧ r'.q_tot = r.q_tot) →
      WandListWf Ω ws relays'
  | [], h, _, _ => h
  | _ :: ws, h, hpk, hm => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
     fun q hq hqc => ⟨(h.2.2.2.2.1 q hq hqc).1.imp id fun ⟨r, hr, h1⟩ =>
       let ⟨r', hr', h1'⟩ := hpk _ (.head _) q hq hqc r hr h1; ⟨r', hr', h1'.trans h1⟩,
       (h.2.2.2.2.1 q hq hqc).2⟩,
     h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
     fun p hp hn => (h.2.2.2.2.2.2.2.1 p hp hn).imp id fun ⟨r, hr, h1, h2⟩ =>
       let ⟨r', hr', h1', h2'⟩ := hm _ (.head _) p hp r hr h1; ⟨r', hr', h1'.trans h1, h2'.trans h2⟩,
     pa_wandListWf_mono_relays ws h.2.2.2.2.2.2.2.2 (fun u hu => hpk u (.tail _ hu)) (fun u hu => hm u (.tail _ hu))⟩

private theorem pa_wandListWf_remove_w {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {relays relays' : List (CallRelayLedgerEntry T GF Eff pc S L γt)} {aid : AbsId} {w : CallShrRegionWand T GF Eff pc S L γt}
    {ws' : List (CallShrRegionWand T GF Eff pc S L γt)} (hw_aid : w.ownerAid = aid) :
    ∀ (pre : List (CallShrRegionWand T GF Eff pc S L γt)), WandListWf Ω (pre ++ w :: ws') relays → (∀ w₀ ∈ pre, w₀.ownerAid ≠ aid) →
      (∀ r ∈ relays, (∀ p ∈ w.retLoans, p ∉ w.retCollected → r.ℓ_root ≠ p.1) → ∃ r' ∈ relays', r'.ℓ_root = r.ℓ_root ∧ r'.q_tot = r.q_tot) →
      WandListWf Ω (pre ++ ws') relays'
  | [], hwf, _, hm => pa_wandListWf_mono_relays ws' hwf.2.2.2.2.2.2.2.2
      (fun u hu q hq _ r hr h1 => let ⟨r', hr', h1', _⟩ := hm r hr fun p hp _ heq => (hwf.2.2.1 p hp).2 u hu q hq (h1 ▸ heq); ⟨r', hr', h1'⟩)
      (fun u hu p hp r hr heq => hm r hr fun q hq _ heq' => hwf.2.1 q hq u hu p hp (heq.symm.trans heq'))
  | w₀ :: pre', hwf, hpre, hm => ⟨hwf.1,
      fun p hp u hu => hwf.2.1 p hp u ((List.mem_append.mp hu).elim (List.mem_append_left _) (List.mem_append_right _ ∘ .tail _)),
      fun p hp => ⟨(hwf.2.2.1 p hp).1, fun u hu => (hwf.2.2.1 p hp).2 u ((List.mem_append.mp hu).elim (List.mem_append_left _) (List.mem_append_right _ ∘ .tail _))⟩,
      hwf.2.2.2.1,
      fun q hq hqc => ⟨(hwf.2.2.2.2.1 q hq hqc).1.imp id fun ⟨r, hr, h1⟩ =>
          let ⟨r', hr', h1', _⟩ := hm r hr fun p hp hnc heq => hpre w₀ (.head _)
            (((hwf.2.2.2.2.1 q hq hqc).2 w (List.mem_append_right _ (.head _)) p hp hnc (h1 ▸ heq.symm)).symm.trans hw_aid)
          ⟨r', hr', h1'.trans h1⟩,
        fun u hu => (hwf.2.2.2.2.1 q hq hqc).2 u ((List.mem_append.mp hu).elim (List.mem_append_left _) (List.mem_append_right _ ∘ .tail _))⟩,
      hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
      fun p hp hn => (hwf.2.2.2.2.2.2.2.1 p hp hn).imp id fun ⟨r, hr, h1, h2⟩ =>
        let ⟨r', hr', h1', h2'⟩ := hm r hr fun q hq _ heq => hwf.2.1 p hp w (List.mem_append_right _ (.head _)) q hq (heq.symm.trans h1)
        ⟨r', hr', h1'.trans h1, h2'.trans h2⟩,
      pa_wandListWf_remove_w hw_aid pre' hwf.2.2.2.2.2.2.2.2 (fun z hz => hpre z (.tail _ hz)) hm⟩

private theorem pa_withdrawRelays {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (reqs : List (LLBC.Loan × Qp)) (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt))
    (hnd_req : (reqs.map Prod.fst).Nodup) (hnd_rel : (relays.map (·.ℓ_root)).Nodup)
    (hcov : ∀ p ∈ reqs, ∃ r ∈ relays, r.ℓ_root = p.1 ∧ r.q_tot = p.2 ∧ r.q_ret = some r.q_tot) :
    ([∗list] r ∈ relays, r.retTok) ⊢@{IProp GF}
      InterpAbsLoanShrIn S L γt reqs ∗ ([∗list] r ∈ relays.filter (fun r => !reqs.any (fun p => p.1 == r.ℓ_root)), r.retTok) := by
  induction reqs generalizing relays with
  | nil => simp only [InterpAbsLoanShrIn_nil, List.any_nil, Bool.not_false]; rw [List.filter_eq_self.mpr fun _ _ => rfl]; exact BI.emp_sep.2
  | cons p reqs' ih =>
    rw [List.map_cons, List.nodup_cons] at hnd_req
    obtain ⟨r, hr, hr1, hr2, hqr⟩ := hcov p (.head _); obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hr
    have hnd_cons : (r.ℓ_root :: (r1 ++ r2).map (·.ℓ_root)).Nodup := by
      rw [List.map_append, List.map_cons] at hnd_rel; rw [List.map_append]; exact List.perm_middle.nodup_iff.mp hnd_rel
    have hnd_mid : ((r1 ++ r2).map (·.ℓ_root)).Nodup := (List.nodup_cons.mp hnd_cons).2
    have hnot_mem : ∀ z ∈ r1 ++ r2, z.ℓ_root ≠ r.ℓ_root := fun z hz he =>
      (List.nodup_cons.mp hnd_cons).1 (he ▸ List.mem_map_of_mem hz)
    have hcov' : ∀ p' ∈ reqs', ∃ z ∈ r1 ++ r2, z.ℓ_root = p'.1 ∧ z.q_tot = p'.2 ∧ z.q_ret = some z.q_tot := fun p' hp' => by
      obtain ⟨z, hz, hz1, hz2, hzq⟩ := hcov p' (.tail _ hp')
      rcases List.mem_append.mp hz with h1 | h2; exact ⟨z, List.mem_append_left _ h1, hz1, hz2, hzq⟩
      exact (List.mem_cons.mp h2).elim (fun hz_eq => by subst hz_eq; exact absurd (hz1.symm.trans hr1) (fun he => hnd_req.1 (he ▸ List.mem_map_of_mem hp')))
        fun h2' => ⟨z, List.mem_append_right _ h2', hz1, hz2, hzq⟩
    have hfilt : (r1 ++ r :: r2).filter (fun z => !(p :: reqs').any (fun q => q.1 == z.ℓ_root)) =
        (r1 ++ r2).filter (fun z => !reqs'.any (fun q => q.1 == z.ℓ_root)) := by
      rw [List.filter_append, List.filter_cons, show (!(p :: reqs').any (fun q => q.1 == r.ℓ_root)) = false by simp [hr1]]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [← List.filter_append]
      clear hnd_mid hcov' hnd_cons; revert hnot_mem
      induction (r1 ++ r2) with | nil => intro _; rfl | cons x xs ihx =>
        intro hnot_mem; have hne : (p.1 == x.ℓ_root) = false := beq_false_of_ne (hr1 ▸ (hnot_mem x (.head _)).symm)
        rw [List.filter_cons, List.any_cons, hne, Bool.false_or, List.filter_cons, ihx fun z hz => hnot_mem z (.tail _ hz)]
    iintro Hrel; icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hrel with ⟨Hr1, Hc⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hc with ⟨Hr, Hr2⟩
    ihave Hmid := (BigSepL.bigSepL_append (PROP := IProp GF)).mpr $$ [Hr1 Hr2]; { iframe Hr1 Hr2 }
    icases (ih (r1 ++ r2) hnd_req.2 hnd_mid hcov') $$ Hmid with ⟨Hreqs', Hrem⟩
    isplitr [Hrem]
    · iapply (InterpAbsLoanShrIn_cons S L γt p reqs').mpr; isplitr [Hreqs']
      · irevert Hr; unfold CallRelayLedgerEntry.retTok; rw [hqr, ← hr1, r.hL, r.hS, hr2]; iintro Ht; iexact Ht
      · iexact Hreqs'
    · rw [hfilt]; iexact Hrem

private def paDepositRelay {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (ℓ_in : LLBC.Loan) (q_in : Qp) : List (CallRelayLedgerEntry T GF Eff pc S L γt) → List (CallRelayLedgerEntry T GF Eff pc S L γt)
  | [] => []
  | r :: rs => if r.ℓ_root == ℓ_in then { r with q_ret := some (match r.q_ret with | none => q_in | some q0 => q0 + q_in) } :: rs
      else r :: paDepositRelay ℓ_in q_in rs

private theorem pa_depositRelay_roots {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (ℓ_in : LLBC.Loan) (q_in : Qp) : ∀ rs : List (CallRelayLedgerEntry T GF Eff pc S L γt), (paDepositRelay ℓ_in q_in rs).map (·.ℓ_root) = rs.map (·.ℓ_root)
  | [] => rfl | r :: rs => by dsimp only [paDepositRelay]; split; rfl; simp only [List.map_cons, pa_depositRelay_roots ℓ_in q_in rs]

private theorem pa_depositRelay_step {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} (ℓ_in : LLBC.Loan) (q_in : Qp) :
    ∀ rs : List (CallRelayLedgerEntry T GF Eff pc S L γt), (rs.map (·.ℓ_root)).Nodup → (∃ r ∈ rs, r.ℓ_root = ℓ_in) →
      (([∗list] r ∈ rs, r.retTok) ∗ InterpAbsLoanShrIn S L γt [(ℓ_in, q_in)] ⊢@{IProp GF} ([∗list] r ∈ paDepositRelay ℓ_in q_in rs, r.retTok)) ∧
      ∀ r' ∈ paDepositRelay ℓ_in q_in rs, ∃ r ∈ rs, r'.ℓ_root = r.ℓ_root ∧ r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin ∧
        optQpVal r'.q_ret = optQpVal r.q_ret + (if r.ℓ_root == ℓ_in then q_in.val else 0)
  | [], _, ⟨_, h, _⟩ => by cases h
  | r :: rs, hnd, ⟨r₀, hr₀, hr0eq⟩ => by
    rw [List.map_cons, List.nodup_cons] at hnd; by_cases hhit : r.ℓ_root = ℓ_in
    · have hnotin : ∀ z ∈ rs, z.ℓ_root ≠ ℓ_in := fun z hz he => hnd.1 (hhit ▸ he ▸ List.mem_map_of_mem hz)
      have hbeq : (r.ℓ_root == ℓ_in) = true := beq_iff_eq.mpr hhit
      refine ⟨?_, fun r' hr' => ?_⟩
      · simp only [paDepositRelay, hbeq, ↓reduceIte]; iintro ⟨Hrs, Hin⟩
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hrs with ⟨Hr, Htl⟩
        icases (InterpAbsLoanShrIn_cons S L γt (ℓ_in, q_in) []).mp $$ Hin with ⟨Htok, _⟩
        have hL_in : L ℓ_in = r.ℓ_phys := hhit ▸ r.hL
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr [Htl]
        · irevert Htok; dsimp only; rw [hL_in, r.hS]; iintro Htok
          unfold CallRelayLedgerEntry.retTok; dsimp only; cases hqr : r.q_ret with
          | none => iexact Htok
          | some q0 => irevert Hr; dsimp only; iintro Hr
                       iapply ((r.pin.instFractionalTokOf γt r.ℓ_phys).fractional q0 q_in).mpr; iframe Hr Htok
        · iexact Htl
      · simp only [paDepositRelay, hbeq, ↓reduceIte, List.mem_cons] at hr'
        exact hr'.elim (fun h_eq => by rw [h_eq]; refine ⟨r, .head _, rfl, rfl, rfl, rfl, ?_⟩; dsimp only; cases hqr : r.q_ret <;> simp [hbeq, optQpVal, Rat.add_comm])
          fun htl => ⟨r', .tail _ htl, rfl, rfl, rfl, rfl, by simp [beq_false_of_ne (hnotin r' htl)]⟩
    · have hmem' : ∃ z ∈ rs, z.ℓ_root = ℓ_in := (List.mem_cons.mp hr₀).elim (fun h => absurd (h ▸ hr0eq) hhit) fun h => ⟨r₀, h, hr0eq⟩
      obtain ⟨hsep, hpure⟩ := pa_depositRelay_step ℓ_in q_in rs hnd.2 hmem'; refine ⟨?_, fun r' hr' => ?_⟩
      · simp only [paDepositRelay, beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hrs, Hin⟩
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hrs with ⟨Hr, Htl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; { iexact Hr }; { iapply hsep; iframe Htl Hin }
      · simp only [paDepositRelay, beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr'
        exact hr'.elim (fun h_eq => by rw [h_eq]; exact ⟨r, .head _, rfl, rfl, rfl, rfl, by simp [beq_false_of_ne hhit]⟩)
          fun htl => let ⟨z, hz, h1, hp, h2, hpin, h3⟩ := hpure r' htl; ⟨z, .tail _ hz, h1, hp, h2, hpin, h3⟩

private def paDepositRelayFold {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} :
    List CallParkedBorrow → List (CallRelayLedgerEntry T GF Eff pc S L γt) → List (CallRelayLedgerEntry T GF Eff pc S L γt)
  | [], rs => rs | p :: ps, rs => paDepositRelayFold ps (paDepositRelay p.ℓ_in p.q_in rs)

private theorem pa_depositRelayFold_sound {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} :
    ∀ (ps : List CallParkedBorrow) (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt)),
      (rs.map (·.ℓ_root)).Nodup → (∀ p ∈ ps, ∃ r ∈ rs, r.ℓ_root = p.ℓ_in) →
      (paDepositRelayFold ps rs).map (·.ℓ_root) = rs.map (·.ℓ_root) ∧
      (([∗list] r ∈ rs, r.retTok) ∗ InterpAbsLoanShrIn S L γt (ps.map fun p => (p.ℓ_in, p.q_in)) ⊢@{IProp GF} ([∗list] r ∈ paDepositRelayFold ps rs, r.retTok)) ∧
      ∀ r' ∈ paDepositRelayFold ps rs, ∃ r ∈ rs, r'.ℓ_root = r.ℓ_root ∧ r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin ∧
        optQpVal r'.q_ret = optQpVal r.q_ret + ((ps.filter fun p => p.ℓ_in == r.ℓ_root).map (·.q_in.val)).sum
  | [], rs, _, _ => ⟨rfl, BI.sep_emp.1, fun r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl, by simp⟩⟩
  | p :: ps, rs, hnd, hmem => by
    obtain ⟨hsep0, hpur0⟩ := pa_depositRelay_step p.ℓ_in p.q_in rs hnd (hmem p (.head _))
    have hrt := pa_depositRelay_roots p.ℓ_in p.q_in rs
    have hmem1 : ∀ q ∈ ps, ∃ r' ∈ paDepositRelay p.ℓ_in p.q_in rs, r'.ℓ_root = q.ℓ_in := fun q hq =>
      let ⟨r, hr, he⟩ := hmem q (.tail _ hq)
      let ⟨r', hr', he'⟩ := List.mem_map.mp (hrt ▸ List.mem_map_of_mem hr); ⟨r', hr', he' ▸ he⟩
    obtain ⟨ihrt, ihsep, ihpur⟩ := pa_depositRelayFold_sound ps (paDepositRelay p.ℓ_in p.q_in rs) (hrt ▸ hnd) hmem1
    refine ⟨ihrt.trans hrt, ?_, fun r'' hr'' => ?_⟩
    · iintro ⟨Hrs, Hps⟩; simp only [List.map_cons]
      icases (InterpAbsLoanShrIn_cons S L γt (p.ℓ_in, p.q_in) (ps.map fun q => (q.ℓ_in, q.q_in))).mp $$ Hps with ⟨Hp, Htl⟩
      dsimp only [paDepositRelayFold]; iapply ihsep; isplitr [Htl]
      · iapply hsep0; isplitl [Hrs]; { iexact Hrs }
        iapply (InterpAbsLoanShrIn_cons S L γt (p.ℓ_in, p.q_in) []).mpr; isplitl [Hp]; { iexact Hp }; rw [InterpAbsLoanShrIn_nil]; itrivial
      · iexact Htl
    · obtain ⟨r', hr', he1, hp1, he2, hpin1, hopt1⟩ := ihpur r'' hr''; obtain ⟨r, hr, heq1, hp0, heq2, hpin0, hopt0⟩ := hpur0 r' hr'
      refine ⟨r, hr, he1.trans heq1, hp1.trans hp0, he2.trans heq2, hpin1.trans hpin0, ?_⟩; rw [hopt1, heq1, hopt0]; simp only [List.filter_cons]
      by_cases hp : (p.ℓ_in == r.ℓ_root) = true
      · have hp' : (r.ℓ_root == p.ℓ_in) = true := beq_iff_eq.mpr (beq_iff_eq.mp hp).symm
        simp only [hp, hp', ↓reduceIte, List.map_cons, List.sum_cons]; exact (Rat.add_assoc (optQpVal r.q_ret) p.q_in.val _).symm ▸ rfl
      · have hpf : (p.ℓ_in == r.ℓ_root) = false := Bool.eq_false_iff.mpr hp
        have hpf' : (r.ℓ_root == p.ℓ_in) = false := Bool.eq_false_iff.mpr fun h => hp (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
        simp [hpf, hpf']

private theorem pa_cancelledFracWs_app {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (xs ys : List (CallShrRegionWand T GF Eff pc S L γt)) (ℓ : LLBC.Loan) :
    cancelledFracWs (xs ++ ys) ℓ = cancelledFracWs xs ℓ + cancelledFracWs ys ℓ := by
  simp [cancelledFracWs, List.flatMap_append, List.sum_append]

private theorem pa_cancelledFracWs_single_eq_filter {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (w : CallShrRegionWand T GF Eff pc S L γt) (ℓ : LLBC.Loan) :
    cancelledFracWs [w] ℓ = (((w.parkedIn.filter (·.isCancelled)).filter (·.ℓ_in == ℓ)).map (·.q_in.val)).sum := by
  simp only [cancelledFracWs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction w.parkedIn with | nil => rfl | cons p ps ih =>
    cases h1 : p.isCancelled <;> cases h2 : (p.ℓ_in == ℓ) <;>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, h2, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.zero_add, ih]

private theorem pa_act_filter_sum (aid : AbsId) (idx : Nat) :
    ∀ (ps : List CallParkedBorrow), (∀ p ∈ ps, p.isCancelled = false → p.aid = aid) →
      (((ps.filter fun p => !p.isCancelled).filter fun p => p.idx == idx).map (·.q_in.val)).sum =
        (ps.map fun p => if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum
  | [], _ => rfl
  | p :: ps, hp => by
    have ih := pa_act_filter_sum aid idx ps fun q hq => hp q (.tail _ hq)
    cases hc : p.isCancelled with
    | false =>
      have ha : p.aid = aid := hp p (.head _) hc
      cases hi : (p.idx == idx) <;>
        simp only [List.filter_cons, List.map_cons, List.sum_cons, hc, ha, hi, beq_self_eq_true,
          Bool.not_false, Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Rat.zero_add, ih]
    | true =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, hc, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Rat.zero_add, ih]

private theorem pa_parkedActiveFracAt_filter_ne {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)} (aid bid : AbsId) (hne : bid ≠ aid) (idx : Nat) :
    ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt), WandListWf Ω ws relays →
      ((ws.filter fun w => w.ownerAid != aid).flatMap fun w => w.parkedIn.map fun p =>
        if !p.isCancelled && (p.aid == bid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum =
      (ws.flatMap fun w => w.parkedIn.map fun p =>
        if !p.isCancelled && (p.aid == bid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum
  | [], _ => rfl
  | w :: ws, hwf => by
    have ih := pa_parkedActiveFracAt_filter_ne aid bid hne idx ws hwf.2.2.2.2.2.2.2.2
    by_cases hw : w.ownerAid = aid
    · have hw0 : (w.parkedIn.map fun p => if !p.isCancelled && (p.aid == bid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum = 0 :=
        pa_rat_sum_eq_zero _ fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          split; { rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                   exact absurd (hc.1.2.symm.trans ((hwf.2.2.2.1 p hp hc.1.1).trans hw)) hne }; { rfl }
      simp only [List.filter_cons, hw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.sum_append, hw0, Rat.zero_add, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hw, ↓reduceIte, List.flatMap_cons, List.sum_append, ih]

private theorem pa_nodup_of_map {α β : Type _} (f : α → β) : ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => .nil | _ :: _, h => by rw [List.map_cons, List.nodup_cons] at h; exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), pa_nodup_of_map f h.2⟩

private theorem pa_unparkWs_loop {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hnoLoan : ∀ ℓ snap, .loanShr ℓ snap ∉ A.entries) :
    ∀ (ws pre : List (CallShrRegionWand T GF Eff pc S L γt)) (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)),
      (∀ w₀ ∈ pre, w₀.ownerAid ≠ aid) → WandListWf Ω (pre ++ ws) relays → (relays.map (·.ℓ_root)).Nodup →
      (∀ r ∈ relays, ¬ Ω.containsLoan r.ℓ_root ∧ optQpVal r.q_ret + cancelledFracWs (pre ++ ws) r.ℓ_root = r.q_tot.val) →
      ([∗list] w ∈ ws, w.inv) ∗ ([∗list] r ∈ relays, r.retTok) ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
        |={⊤}=> ∃ (ws' : List (CallShrRegionWand T GF Eff pc S L γt))
          (relays' : List (CallRelayLedgerEntry T GF Eff pc S L γt)) (parkedAct : List CallParkedBorrow),
          ⌜ws' = ws.filter (fun w => w.ownerAid != aid) ∧ WandListWf Ω (pre ++ ws') relays' ∧ (relays'.map (·.ℓ_root)).Nodup ∧
           (∀ r' ∈ relays', ¬ Ω.containsLoan r'.ℓ_root ∧ optQpVal r'.q_ret + cancelledFracWs (pre ++ ws') r'.ℓ_root = r'.q_tot.val) ∧
           (∀ ℓ, Ω.containsLoan ℓ → cancelledFracWs (pre ++ ws') ℓ = cancelledFracWs (pre ++ ws) ℓ) ∧
           (∀ p ∈ parkedAct, ∃ w ∈ ws, p ∈ w.parkedIn ∧ p.isCancelled = false ∧ p.aid = aid) ∧
           (∀ idx, ((parkedAct.filter fun p => p.idx == idx).map (·.q_in.val)).sum =
             (ws.flatMap fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum) ∧
           (∀ rel₁ ∈ relays, rel₁.pin.isCallRetHi = false →
             ∃ rel₂ ∈ relays', rel₂.ℓ_phys = rel₁.ℓ_phys ∧ rel₂.q_tot = rel₁.q_tot ∧ rel₂.pin = rel₁.pin)⌝ ∗
          NaPool γt (↑unsyncN) ∗ ([∗list] w ∈ ws', w.inv) ∗ ([∗list] r ∈ relays', r.retTok) ∗
          InterpAbsLoanShrIn S L γt (parkedAct.map fun p => (p.ℓ_in, p.q_in))
  | [], pre, relays, _, hwf, hnd, hrel => by
    iintro ⟨_, Hrel, Hpool⟩; imodintro; iexists [], relays, []
    isplitr; { ipureintro; exact ⟨rfl, hwf, hnd, hrel, fun _ _ => rfl, fun _ h => (by cases h), fun _ => rfl, fun r hr _ => ⟨r, hr, rfl, rfl, rfl⟩⟩ }
    iframe Hpool Hrel; isplitr; { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }; { simp only [List.map_nil, InterpAbsLoanShrIn_nil]; itrivial }
  | w :: ws_tl, pre, relays, hpre_aid, hwf, hnd_rel, hrel_prop => by
    by_cases hw_aid : w.ownerAid = aid
    · have hwf_w := pa_wandListWf_tail pre (w :: ws_tl) hwf
      let reqs := w.retLoans.filter (fun p => !decide (p ∈ w.retCollected))
      have hperm_ret : (w.retCollected ++ reqs).Perm w.retLoans :=
        pa_perm_filter_pred (fun p => !decide (p ∈ w.retCollected))
          (pa_nodup_of_map Prod.fst hwf_w.1.1) (pa_nodup_of_map Prod.fst hwf_w.2.2.2.2.2.1)
          (fun a => by rw [Bool.not_eq_true', decide_eq_false_iff_not]) hwf_w.2.2.2.2.2.2.1
      have hcov_reqs : ∀ p ∈ reqs, ∃ r ∈ relays, r.ℓ_root = p.1 ∧ r.q_tot = p.2 ∧ r.q_ret = some r.q_tot := fun p hp => by
        simp only [reqs, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hwf_w.2.2.2.2.2.2.2.1 p hp.1 hp.2 with ⟨B, hB, hid, sn, hsn⟩ | ⟨r, hr, hr1, hr2⟩
        · exact absurd (pa_mem_abs_eq_of_findAbs? hA huniq hB (hid.trans hw_aid) ▸ hsn) (hnoLoan p.1 sn)
        · have hc0 : cancelledFracWs (pre ++ w :: ws_tl) p.1 = 0 := by
            unfold cancelledFracWs; refine pa_rat_sum_eq_zero _ fun x hx => ?_
            simp only [List.mem_flatMap, List.mem_map] at hx; rcases hx with ⟨w₁, hw₁, q, hq, rfl⟩
            split; { rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                     exact absurd hc.2 (pa_wandListWf_cancelled_ne hw_aid pre hwf hpre_aid p hp.1 hp.2 w₁ hw₁ q hq hc.1) }; { rfl }
          obtain ⟨_, hsum⟩ := hrel_prop r hr; rw [hr1, hc0, Rat.add_zero] at hsum; refine ⟨r, hr, hr1, hr2, ?_⟩
          cases hqr : r.q_ret with
          | none => rw [hqr, optQpVal_none] at hsum; exfalso; have := r.q_tot.2; rw [← hsum] at this; exact absurd this (by decide)
          | some q => rw [hqr, optQpVal_some] at hsum; exact congrArg some (Subtype.ext hsum)
      let relays_mid := relays.filter (fun r => !reqs.any (fun p => p.1 == r.ℓ_root))
      have hnd_mid : (relays_mid.map (·.ℓ_root)).Nodup := hnd_rel.sublist (List.filter_sublist.map _)
      let canc := w.parkedIn.filter (·.isCancelled); let act := w.parkedIn.filter (fun p => !p.isCancelled)
      have hmem_canc : ∀ q ∈ canc, ∃ r ∈ relays_mid, r.ℓ_root = q.ℓ_in := fun q hq => by
        simp only [canc, List.mem_filter] at hq
        rcases (hwf_w.2.2.2.2.1 q hq.1 hq.2).1 with ⟨B, hB, hid, sn, hsn⟩ | ⟨r, hr, hr1⟩
        · exact absurd (pa_mem_abs_eq_of_findAbs? hA huniq hB (hid.trans hw_aid) ▸ hsn) (hnoLoan q.ℓ_in sn)
        · refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hr1⟩
          simp only [Bool.not_eq_true', List.any_eq_false]; intro p hp
          simp only [reqs, List.mem_filter] at hp
          exact fun he => absurd (hr1.symm.trans (beq_iff_eq.mp he).symm) ((hwf_w.2.2.1 p hp.1).1 q hq.1)
      let relays_after := paDepositRelayFold canc relays_mid
      obtain ⟨hrt_after, hsep_after, hpur_after⟩ := pa_depositRelayFold_sound canc relays_mid hnd_mid hmem_canc
      have hmid_to_after : ∀ r ∈ relays_mid, ∃ r' ∈ relays_after, r'.ℓ_root = r.ℓ_root ∧ r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin := fun r hr_mid => by
        rcases List.mem_map.mp (hrt_after ▸ List.mem_map_of_mem hr_mid) with ⟨r', hr', heq⟩
        obtain ⟨r₀, hr₀, hr01, hrp, hr02, hrpin, _⟩ := hpur_after r' hr'
        have : r₀ = r := pa_nodup_mem_eq_of_key (·.ℓ_root) relays_mid hnd_mid hr₀ hr_mid (hr01.symm.trans heq)
        subst this; exact ⟨r', hr', heq, hrp, hr02, hrpin⟩
      have hwf_next : WandListWf Ω (pre ++ ws_tl) relays_after :=
        pa_wandListWf_remove_w hw_aid pre hwf hpre_aid fun r hr hne_w => by
          have hr_mid : r ∈ relays_mid := List.mem_filter.mpr ⟨hr, by
            simp only [Bool.not_eq_true', List.any_eq_false]; intro p hp; simp only [reqs, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
            exact fun he => hne_w p hp.1 hp.2 (beq_iff_eq.mp he).symm⟩
          obtain ⟨r', hr', heq, _, hr02, _⟩ := hmid_to_after r hr_mid; exact ⟨r', hr', heq, hr02⟩
      have hrel_after : ∀ r' ∈ relays_after, ¬ Ω.containsLoan r'.ℓ_root ∧ optQpVal r'.q_ret + cancelledFracWs (pre ++ ws_tl) r'.ℓ_root = r'.q_tot.val := fun r' hr' => by
        obtain ⟨r, hr, hrt1, _, hrt2, _, hopt⟩ := hpur_after r' hr'; obtain ⟨hnc, hsum⟩ := hrel_prop r (List.mem_filter.mp hr).1
        refine ⟨hrt1 ▸ hnc, ?_⟩; rw [hopt, hrt1, hrt2, ← pa_cancelledFracWs_single_eq_filter w r.ℓ_root]
        have heq_sum : cancelledFracWs (pre ++ w :: ws_tl) r.ℓ_root = cancelledFracWs [w] r.ℓ_root + cancelledFracWs (pre ++ ws_tl) r.ℓ_root := by
          rw [pa_cancelledFracWs_app, pa_cancelledFracWs_app,
            show cancelledFracWs (w :: ws_tl) r.ℓ_root = cancelledFracWs [w] r.ℓ_root + cancelledFracWs ws_tl r.ℓ_root from by simp [cancelledFracWs, List.flatMap_cons, List.sum_append]]
          exact Rat.add_left_comm _ _ _
        rw [Rat.add_assoc, ← heq_sum]; exact hsum
      have hcanc_inv : ∀ ℓ, Ω.containsLoan ℓ → cancelledFracWs (pre ++ ws_tl) ℓ = cancelledFracWs (pre ++ w :: ws_tl) ℓ := fun ℓ hloc => by
        have hzero : cancelledFracWs [w] ℓ = 0 := by
          rw [pa_cancelledFracWs_single_eq_filter]; refine pa_rat_sum_eq_zero _ fun x hx => ?_
          simp only [List.mem_map, List.mem_filter] at hx; rcases hx with ⟨q, ⟨hq, hbeq⟩, rfl⟩
          obtain ⟨r, hr, hrt⟩ := hmem_canc q (List.mem_filter.mpr hq); exact absurd (hrt ▸ beq_iff_eq.mp hbeq ▸ hloc) (hrel_prop r (List.mem_filter.mp hr).1).1
        rw [pa_cancelledFracWs_app, pa_cancelledFracWs_app,
          show cancelledFracWs (w :: ws_tl) ℓ = cancelledFracWs [w] ℓ + cancelledFracWs ws_tl ℓ from by simp [cancelledFracWs, List.flatMap_cons, List.sum_append], hzero, Rat.zero_add]
      iintro ⟨Hw_list, Hrel, Hpool⟩; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hw_list with ⟨Hw, Hws_tl⟩
      icases (pa_withdrawRelays reqs relays (hwf_w.1.1.sublist (List.filter_sublist.map _)) hnd_rel hcov_reqs) $$ Hrel with ⟨Hreqs, Hrel_mid⟩
      ihave Hw_unf : w.held ∗ InterpAbsLoanShrIn S L γt w.retCollected $$ [Hw]; { unfold CallShrRegionWand.inv; iexact Hw }
      icases Hw_unf with ⟨Hheld, Hcol⟩
      ihave Hret_in : InterpAbsLoanShrIn S L γt w.retLoans $$ [Hcol Hreqs]
      · unfold InterpAbsLoanShrIn; iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_ret).1
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hcol Hreqs
      imod w.wand $$ Hheld Hpool Hret_in with ⟨Hpool1, Hin⟩; ihave Hpark := w.hinTokens $$ Hin
      have hperm_pk : (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)).Perm ((canc ++ act).map fun p => (p.ℓ_in, p.q_in)) :=
        (pa_perm_filter_not (·.isCancelled) w.parkedIn).map _
      ihave Hpark_split : InterpAbsLoanShrIn S L γt (canc.map fun p => (p.ℓ_in, p.q_in)) ∗
          InterpAbsLoanShrIn S L γt (act.map fun p => (p.ℓ_in, p.q_in)) $$ [Hpark]
      · unfold InterpAbsLoanShrIn; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mp
        rw [← List.map_append]; iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_pk).1; iexact Hpark
      icases Hpark_split with ⟨Hcanc, Hact_hd⟩
      ihave Hrel_after := hsep_after $$ [Hrel_mid Hcanc]; { iframe Hrel_mid Hcanc }
      ihave Hloop_mod := (pa_unparkWs_loop hA huniq hnoLoan ws_tl pre relays_after hpre_aid hwf_next (hrt_after ▸ hnd_mid) hrel_after) $$
          [Hws_tl Hrel_after Hpool1]; { iframe Hws_tl Hrel_after Hpool1 }
      imod Hloop_mod with ⟨%ws', %relays', %p_tl, %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hpool', Hws', Hrel', Hact_tl⟩
      imodintro; iexists ws', relays', (act ++ p_tl); isplitr
      · ipureintro; refine ⟨by simp [hw_aid, h1], h2, h3, h4, fun ℓ hl => (h5 ℓ hl).trans (hcanc_inv ℓ hl),
          fun p hp => (List.mem_append.mp hp).elim
            (fun h => let h' := List.mem_filter.mp h; ⟨w, .head _, h'.1, by simpa using h'.2, (hwf_w.2.2.2.1 p h'.1 (by simpa using h'.2)).trans hw_aid⟩)
            (fun h => let ⟨w', hw', hrest⟩ := h6 p h; ⟨w', .tail _ hw', hrest⟩), (fun idx => ?_), fun rel₁ hrel₁ hcr₁ => ?_⟩
        · rw [List.filter_append, List.map_append, List.sum_append, List.flatMap_cons, List.sum_append, h7 idx]
          congr 1; exact pa_act_filter_sum aid idx w.parkedIn fun p hp hc => (hwf_w.2.2.2.1 p hp hc).trans hw_aid
        · have hr_mid : rel₁ ∈ relays_mid := List.mem_filter.mpr ⟨hrel₁, by
            simp only [Bool.not_eq_true', List.any_eq_false]; intro p hp
            obtain ⟨_, pin', hSpin', hcr'⟩ := hwf_w.1.2 p (List.mem_filter.mp hp).1
            exact fun he => by rw [beq_iff_eq.mp he, rel₁.hL, rel₁.hS, Option.some.injEq] at hSpin'; subst hSpin'; rw [hcr₁] at hcr'; cases hcr'⟩
          obtain ⟨r_a, hr_a, _, hp_a, hq_a, hpin_a⟩ := hmid_to_after rel₁ hr_mid
          obtain ⟨rel₂, hrel₂, hp₂, hq₂, hpin₂⟩ := h8 r_a hr_a (hpin_a.symm ▸ hcr₁)
          exact ⟨rel₂, hrel₂, hp₂.trans hp_a, hq₂.trans hq_a, hpin₂.trans hpin_a⟩
      iframe Hpool' Hws' Hrel'; unfold InterpAbsLoanShrIn; rw [List.map_append]
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hact_hd]; { iexact Hact_hd }; { iexact Hact_tl }
    · have hwf_w := pa_wandListWf_tail pre (w :: ws_tl) hwf
      have hpre' : ∀ w₀ ∈ pre ++ [w], w₀.ownerAid ≠ aid := fun w₀ hw₀ => (List.mem_append.mp hw₀).elim (hpre_aid w₀) fun h => by rcases List.mem_singleton.mp h with rfl; exact hw_aid
      iintro ⟨Hw_list, Hrel, Hpool⟩; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hw_list with ⟨Hw, Htl⟩
      ihave Hloop_mod := (pa_unparkWs_loop hA huniq hnoLoan ws_tl (pre ++ [w]) relays hpre' (by simpa [List.append_assoc] using hwf) hnd_rel
          (by simpa [List.append_assoc] using hrel_prop)) $$ [Htl Hrel Hpool]; { iframe Htl Hrel Hpool }
      imod Hloop_mod with ⟨%ws', %relays', %p_act, %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hpool', Hws', Hrel', Hact⟩
      imodintro; iexists w :: ws', relays', p_act
      have hw0 : ∀ idx, (w.parkedIn.map fun p => if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum = 0 := fun idx =>
        pa_rat_sum_eq_zero _ fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          split; { rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                   exact absurd ((hwf_w.2.2.2.1 p hp hc.1.1).symm.trans hc.1.2) hw_aid }; { rfl }
      isplitr
      · ipureintro; refine ⟨by simp [bne_iff_ne.mpr hw_aid, h1], by simpa [List.append_assoc] using h2, h3,
          by simpa [List.append_assoc] using h4, fun ℓ hl => by simpa [List.append_assoc] using h5 ℓ hl,
          fun p hp => let ⟨w', hw', hrest⟩ := h6 p hp; ⟨w', .tail _ hw', hrest⟩, (fun idx => ?_), h8⟩
        rw [List.flatMap_cons, List.sum_append, hw0 idx, Rat.zero_add, h7 idx]
      iframe Hpool' Hrel' Hact; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hw Hws'

/-- Top-down firing & unparking of every `CallShrRegionWand` owned by `aid` (`w.ownerAid = aid`)
    when `A` has no `.loanShr` entries. Returns active unparked tokens, sets `F_abs_free' aid = F_abs aid`,
    and preserves `bag.cancelledFracSym ℓ` at every loan `ℓ` hosted in `Ω`. -/
theorem unparkAbs_of_noLoanShr {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnoLoan : ∀ ℓ snap, .loanShr ℓ snap ∉ A.entries) (hcoh : fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    bag.inv ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> ∃ (bag' : CallShrWandsBag T GF Eff pc S L γt) (parkedAct : List CallParkedBorrow),
        ⌜bag'.subpins = bag.subpins ∧ bag'.addrPins = bag.addrPins ∧
          (∀ w ∈ bag'.wands, w ∈ bag.wands) ∧ (∀ w ∈ bag'.wands, w.ownerAid ≠ aid) ∧
          (∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid ≠ aid) ∧
          (∀ p ∈ parkedAct, p.isCancelled = false ∧ p.aid = aid ∧ ∃ ty, A.entries[p.idx]? = some (.borrowShr p.ℓ_in ty)) ∧
          (∀ idx, ((parkedAct.filter fun p => p.idx == idx).map (·.q_in.val)).sum = bag.parkedActiveFracAt aid idx) ∧
          (∀ ℓ, Ω.containsLoan ℓ → bag'.cancelledFracSym ℓ = bag.cancelledFracSym ℓ) ∧
          fAbsFreeCoherent Ω F_abs (fun id => if id == aid then F_abs aid else F_abs_free id) bag' ∧
          (∀ rel₁ ∈ bag.relays, rel₁.pin.isCallRetHi = false →
            ∃ rel₂ ∈ bag'.relays, rel₂.ℓ_phys = rel₁.ℓ_phys ∧ rel₂.q_tot = rel₁.q_tot ∧ rel₂.pin = rel₁.pin)⌝ ∗
        NaPool γt (↑unsyncN) ∗ bag'.inv ∗ InterpAbsLoanShrIn S L γt (parkedAct.map fun p => (p.ℓ_in, p.q_in)) := by
  obtain ⟨hpk_in, ⟨hnd_rel, hrel_prop⟩, hloop, hwl⟩ := hcoh; unfold inv; iintro ⟨⟨Hwands, Hrel, Haddr⟩, Hpool⟩
  ihave Hloop_mod := (pa_unparkWs_loop hA huniq hnoLoan bag.wands [] bag.relays (fun _ h => by cases h) hwl hnd_rel hrel_prop) $$
      [Hwands Hrel Hpool]; { iframe Hwands Hrel Hpool }
  imod Hloop_mod with ⟨%ws', %relays', %p_act, %⟨hws', hwl', hnd', hrel', hcanc_eq, hp_act, hp_sum, hrel_pres⟩, Hpool', Hws', Hrel', Hact⟩
  let bag' : CallShrWandsBag T GF Eff pc S L γt := { wands := ws', subpins := bag.subpins, relays := relays', addrPins := bag.addrPins }
  have hmem_ws' : ∀ w ∈ ws', w ∈ bag.wands ∧ w.ownerAid ≠ aid := fun w hw => by
    have := List.mem_filter.mp (hws' ▸ hw); exact ⟨this.1, bne_iff_ne.mp this.2⟩
  have hno_aid' : ∀ w ∈ ws', ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid ≠ aid := fun w hw p hp hnc he => by
    have haid : p.aid = w.ownerAid := by
      clear hws' hmem_ws' bag' hrel' hcanc_eq
      induction ws' with | nil => cases hw | cons x xs ih =>
        rcases List.mem_cons.mp hw with rfl | htl; exact hwl'.2.2.2.1 p hp hnc; exact ih hwl'.2.2.2.2.2.2.2.2 htl
    exact (hmem_ws' w hw).2 (haid ▸ he)
  have hp_entry : ∀ p ∈ p_act, p.isCancelled = false ∧ p.aid = aid ∧ ∃ ty, A.entries[p.idx]? = some (.borrowShr p.ℓ_in ty) := fun p hp => by
    obtain ⟨w, hw, hp_w, hnc, rfl⟩ := hp_act p hp; obtain ⟨B, hB, hBid, ty, hBe⟩ := hpk_in w hw p hp_w hnc
    exact ⟨hnc, rfl, ty, pa_mem_abs_eq_of_findAbs? hA huniq hB hBid ▸ hBe⟩
  have hcoh' : fAbsFreeCoherent Ω F_abs (fun id => if id == aid then F_abs aid else F_abs_free id) bag' := by
    refine ⟨fun w hw => hpk_in w (hmem_ws' w hw).1, ⟨hnd', hrel'⟩, fun B hB => ?_, hwl'⟩
    obtain ⟨hnpB, hl1, hl2, hBloop⟩ := hloop B hB
    by_cases hBid : B.id = aid
    · refine ⟨hnpB, hl1, by simp only [hBid, beq_self_eq_true, ↓reduceIte]; rw [← hBid]; exact hl1, fun idx e he => ?_⟩
      cases e with
      | borrowShr ℓ_in _ =>
        have h0 : bag'.parkedActiveFracAt B.id idx = 0 := by
          unfold parkedActiveFracAt; refine pa_rat_sum_eq_zero _ fun x hx => ?_
          simp only [List.mem_flatMap, List.mem_map] at hx; rcases hx with ⟨w', hw', q, hq, rfl⟩
          split; { rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                   exact absurd (hc.1.2.trans hBid) (hno_aid' w' hw' q hq hc.1.1) }; { rfl }
        exact ⟨fun w' hw' => (hBloop idx _ he).1 w' (hmem_ws' w' hw').1, Or.inl ⟨h0, by simp [hBid]⟩⟩
      | _ => simp [hBid]
    · refine ⟨hnpB, hl1, by simp [beq_false_of_ne hBid, hl2], fun idx e he => ?_⟩
      have h0 := hBloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        have hp_eq : bag'.parkedActiveFracAt B.id idx = bag.parkedActiveFracAt B.id idx := by
          unfold parkedActiveFracAt; dsimp only [bag']; rw [hws']; exact pa_parkedActiveFracAt_filter_ne aid B.id hBid idx bag.wands hwl
        refine ⟨fun w' hw' => h0.1 w' (hmem_ws' w' hw').1, ?_⟩; dsimp only; rw [hp_eq]; simpa [beq_false_of_ne hBid] using h0.2
      | _ => simpa [beq_false_of_ne hBid] using h0
  imodintro; iexists bag', p_act; isplitr
  · ipureintro; exact ⟨rfl, rfl, fun w hw => (hmem_ws' w hw).1, fun w hw => (hmem_ws' w hw).2, hno_aid', hp_entry, hp_sum, hcanc_eq, hcoh', hrel_pres⟩
  iframe Hpool'; isplitr [Hact]; { dsimp only [bag', inv]; iframe Hws' Hrel' Haddr }; { iexact Hact }

end CallShrWandsBag

end CallShrWandsBagSection

/-! ### 4d. `FullRootLoanMapInj` (`ExtMutInState` + Crate-Scoped `'static` Globals) -/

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

/-- Extended physical root loans (`[P1-A3]` / `[P1-LedCore-2]`): `SymHole`-hosted `.loanShr`,
    crate `'static` globals (`e ∈ sglob.entries` with `(Ω.getStaticLoan? ℓ).isSome = true`),
    `SymHole`-hosted `.loanMut`, and `ExtMutInState` (omitting `AbsHostedLoanShrPA` and dynamic
    `&'static T` loans `ℓ_dyn ∉ sglob.entries` so `id(&G)`, `id_static(&G)`, `dup_static`, and
    `absEndSharedLoanDrop` / `mergeAbs` preserve root-loan injectivity). -/
def IsFullPhysicalRootLoan (ext : ExtSigEnv) (Ω : SymState)
    (sglob : StaticGlobalEnv T GF Eff pc) (ℓ : LLBC.Loan) : Prop :=
  SymHoleHostedLoanShr Ω ℓ ∨
  (∃ e ∈ sglob.entries, e.staticLoan = ℓ ∧ (Ω.getStaticLoan? ℓ).isSome = true) ∨
  SymHoleHostedLoanMut Ω ℓ ∨
  ExtMutInState ext Ω ℓ

/-- Full physical-root-loan injectivity of `L` (`[P1-8]`, `[P1-A3]`, `[P1-LedCore-2]`):
    extends `RootLoanMapInj` with full-state `ExtMutInState`, scoping both `staticId` and the
    static-loan disjunct of `IsFullPhysicalRootLoan` strictly to crate static globals
    `e ∈ sglob.entries` so dynamic `&'static T` loans `ℓ_dyn ∉ sglob.entries` in raw `Ω.staticLoans`
    may alias or remap freely through `L`. -/
structure FullRootLoanMapInj (ext : ExtSigEnv) (Ω : SymState)
    (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) : Prop where
  staticId :
    ∀ e ∈ sglob.entries, ∀ ty, Ω.getStaticLoan? e.staticLoan = some ty → L e.staticLoan = e.staticLoan
  rootInj : ∀ ℓ₁ ℓ₂,
    IsFullPhysicalRootLoan ext Ω sglob ℓ₁ → IsFullPhysicalRootLoan ext Ω sglob ℓ₂ → L ℓ₁ = L ℓ₂ → ℓ₁ = ℓ₂
  nonStaticDisj :
    ∀ ℓ, (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ) →
      ∀ e ∈ sglob.entries, L ℓ ≠ e.staticLoan

namespace FullRootLoanMapInj

theorem empty (ext : ExtSigEnv) (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    FullRootLoanMapInj ext SymState.empty sglob L where
  staticId _ _ _ h := by simp at h
  rootInj ℓ₁ _ h1 := by
    exfalso
    rcases h1 with ⟨h, _, hr⟩ | ⟨_, _, _, hst⟩ | ⟨h, _, hr⟩ | ⟨_, hbm⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · simp at hst
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · rcases hbm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
      · simp [SymState.getLocal?, SymState.empty] at hx
      · simp [SymState.getAnon?, SymState.empty] at hu
      · cases hA
  nonStaticDisj ℓ h := by
    exfalso
    rcases h with ⟨h, _, hr⟩ | ⟨h, _, hr⟩ | ⟨_, hbm⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · rcases hbm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
      · simp [SymState.getLocal?, SymState.empty] at hx
      · simp [SymState.getAnon?, SymState.empty] at hu
      · cases hA

/-- Direct projection of `FullRootLoanMapInj ext Ω sglob L` (on raw `Ω`) onto crate-static-filtered
    `{ Ω with staticLoans := Ω.staticLoans.filter (fun ℓ _ => sglob.entries.any (fun e => e.staticLoan == ℓ)) }`
    (definitionally `Ω.crateStaticView sglob` in `OwnStateLedger.lean`). -/
theorem toRootLoanMapInj_filterStatic {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L) :
    RootLoanMapInj ext
      { Ω with staticLoans := Ω.staticLoans.filter (fun ℓ _ => sglob.entries.any (fun e => e.staticLoan == ℓ)) }
      sglob L where
  staticId ℓ ty h := by
    dsimp only [SymState.getStaticLoan?] at h; rw [Std.ExtTreeMap.getElem?_filter'] at h
    cases hget : Ω.staticLoans[ℓ]? with
    | none => simp [hget] at h
    | some ty₀ =>
      simp only [hget, Option.filter] at h; split at h
      · injection h with hty; subst hty; obtain ⟨e, he, hb⟩ := List.any_eq_true.mp ‹_›
        obtain rfl := beq_iff_eq.mp hb; exact hf.staticId e he ty₀ hget
      · cases h
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    let Ω_f : SymState :=
      { Ω with staticLoans := Ω.staticLoans.filter (fun ℓ _ => sglob.entries.any (fun e => e.staticLoan == ℓ)) }
    have lift : ∀ ℓ, IsPhysicalRootLoan ext Ω_f ℓ → IsFullPhysicalRootLoan ext Ω sglob ℓ := fun ℓ h => by
      rcases h with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · refine Or.inr (Or.inl ?_)
        dsimp only [Ω_f, SymState.getStaticLoan?] at h2; rw [Std.ExtTreeMap.getElem?_filter'] at h2
        cases hget : Ω.staticLoans[ℓ]? with
        | none => rw [hget] at h2; simp at h2
        | some _ =>
          rw [hget] at h2; dsimp only [Option.filter] at h2; split at h2
          · rename_i hcond; obtain ⟨e, he, hb⟩ := List.any_eq_true.mp hcond
            exact ⟨e, he, beq_iff_eq.mp hb, by simp [SymState.getStaticLoan?, hget]⟩
          · simp at h2
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (extMutInState_of_extMutInNonEndAbs h4)))
    exact hf.rootInj ℓ₁ ℓ₂ (lift ℓ₁ h1) (lift ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he :=
    hf.nonStaticDisj ℓ (hns.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ extMutInState_of_extMutInNonEndAbs)) e he

theorem toRootLoanMapInj {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L)
    (honly : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → ∃ e ∈ sglob.entries, e.staticLoan = ℓ) :
    RootLoanMapInj ext Ω sglob L where
  staticId ℓ ty h := by obtain ⟨e, he, rfl⟩ := honly ℓ ty h; exact hf.staticId e he ty h
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have lift : ∀ {ℓ}, IsPhysicalRootLoan ext Ω ℓ → IsFullPhysicalRootLoan ext Ω sglob ℓ := fun h =>
      h.elim Or.inl fun h => h.elim (fun h2 => let ⟨ty, hty⟩ := Option.isSome_iff_exists.mp h2
          let ⟨e, he, heq⟩ := honly _ ty hty; Or.inr (Or.inl ⟨e, he, heq, h2⟩))
        fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ extMutInState_of_extMutInNonEndAbs)
    exact hf.rootInj ℓ₁ ℓ₂ (lift h1) (lift h2) heq
  nonStaticDisj ℓ hns e he :=
    hf.nonStaticDisj ℓ (hns.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ extMutInState_of_extMutInNonEndAbs)) e he

theorem mono {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L)
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty →
      Ω.getStaticLoan? e.staticLoan = some ty)
    (hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext Ω' sglob ℓ → IsFullPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ)) :
    FullRootLoanMapInj ext Ω' sglob L where
  staticId e he ty h := hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he

theorem alias_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L) (ℓ_fresh ℓ₀ : LLBC.Loan)
    (hnotRoot : ¬ IsFullPhysicalRootLoan ext Ω' sglob ℓ_fresh)
    (hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext Ω' sglob ℓ → IsFullPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty →
      Ω.getStaticLoan? e.staticLoan = some ty) :
    FullRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_fresh then L ℓ₀ else L ℓ') where
  staticId e he ty h := by
    have hne : e.staticLoan ≠ ℓ_fresh := fun heq => hnotRoot (Or.inr (Or.inl ⟨e, he, heq, by simp [heq ▸ h]⟩))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h1)
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h2)
    simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
    exact hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := by
    have hne : ℓ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ hns.elim Or.inl fun h' => h'.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he

theorem fresh_root_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_phys : LLBC.Loan)
    (hfreshRoot : ¬ IsFullPhysicalRootLoan ext Ω sglob ℓ_new)
    (hnewNotStat : ∀ e ∈ sglob.entries, ∀ ty, e.staticLoan = ℓ_new → Ω'.getStaticLoan? ℓ_new ≠ some ty)
    (hphysFresh : ∀ ℓ, IsFullPhysicalRootLoan ext Ω sglob ℓ → L ℓ ≠ ℓ_phys)
    (hphysNonStat : ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan)
    (hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext Ω' sglob ℓ → ℓ = ℓ_new ∨ IsFullPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      ℓ = ℓ_new ∨
        (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty →
      Ω.getStaticLoan? e.staticLoan = some ty) :
    FullRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_new then ℓ_phys else L ℓ') where
  staticId e he ty h := by
    have hne : e.staticLoan ≠ ℓ_new := fun heq => hnewNotStat e he ty heq (heq ▸ h)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    rcases hsubRoot ℓ₁ h1 with h1_eq | h1' <;> rcases hsubRoot ℓ₂ h2 with h2_eq | h2'
    · exact h1_eq.trans h2_eq.symm
    · rw [h1_eq] at heq
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne (fun (h : ℓ₂ = ℓ_new) => hfreshRoot (h ▸ h2'))] at heq
      exact absurd heq.symm (hphysFresh ℓ₂ h2')
    · rw [h2_eq] at heq
      simp only [beq_false_of_ne (fun (h : ℓ₁ = ℓ_new) => hfreshRoot (h ▸ h1')), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at heq
      exact absurd heq (hphysFresh ℓ₁ h1')
    · simp only [beq_false_of_ne (fun (h : ℓ₁ = ℓ_new) => hfreshRoot (h ▸ h1')),
        beq_false_of_ne (fun (h : ℓ₂ = ℓ_new) => hfreshRoot (h ▸ h2')), Bool.false_eq_true, ↓reduceIte] at heq
      exact hf.rootInj ℓ₁ ℓ₂ h1' h2' heq
  nonStaticDisj ℓ hns e he := by
    rcases hsubNonStat ℓ hns with rfl | hns'
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hphysNonStat e he
    · have hne : ℓ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hns'.elim Or.inl fun h' => h'.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hf.nonStaticDisj ℓ hns' e he

/-- `[P1-8]` / `[P1-LedCore-2]` Register a fresh dynamic `&'static T` loan `ℓ_dyn ∉ sglob.entries` into
    `Ω.setStaticLoan ℓ_dyn ty_dyn` mapped to any `ℓ_phys`. -/
theorem insert_dyn_static_loan {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : FullRootLoanMapInj ext Ω sglob L)
    (ℓ_dyn ℓ_phys : LLBC.Loan) (ty_dyn : SymTy)
    (hfreshRoot : ¬ IsFullPhysicalRootLoan ext Ω sglob ℓ_dyn)
    (hnotCrate : ∀ e ∈ sglob.entries, ℓ_dyn ≠ e.staticLoan) :
    FullRootLoanMapInj ext (Ω.setStaticLoan ℓ_dyn ty_dyn) sglob
      (fun ℓ' => if ℓ' == ℓ_dyn then ℓ_phys else L ℓ') := by
  have hsubRoot : ∀ ℓ, IsFullPhysicalRootLoan ext (Ω.setStaticLoan ℓ_dyn ty_dyn) sglob ℓ →
      IsFullPhysicalRootLoan ext Ω sglob ℓ := fun ℓ h =>
    h.elim Or.inl fun h => h.elim (fun ⟨e, he, heq, hst⟩ =>
      Or.inr (Or.inl ⟨e, he, heq, by subst heq; rwa [SymState.getStaticLoan?_setStaticLoan_ne Ω ty_dyn (hnotCrate e he)] at hst⟩))
      (Or.inr ∘ Or.inr)
  have hnotRoot' : ¬ IsFullPhysicalRootLoan ext (Ω.setStaticLoan ℓ_dyn ty_dyn) sglob ℓ_dyn :=
    fun h => hfreshRoot (hsubRoot ℓ_dyn h)
  exact {
    staticId := fun e he ty h => by
      simp only [beq_false_of_ne (hnotCrate e he).symm, Bool.false_eq_true, ↓reduceIte]
      exact hf.staticId e he ty (by rwa [SymState.getStaticLoan?_setStaticLoan_ne Ω ty_dyn (hnotCrate e he)] at h)
    rootInj := fun ℓ₁ ℓ₂ h1 h2 heq => by
      simp only [beq_false_of_ne (fun (h : ℓ₁ = ℓ_dyn) => hnotRoot' (h ▸ h1)),
        beq_false_of_ne (fun (h : ℓ₂ = ℓ_dyn) => hnotRoot' (h ▸ h2)), Bool.false_eq_true, ↓reduceIte] at heq
      exact hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
    nonStaticDisj := fun ℓ hns e he => by
      have hne : ℓ ≠ ℓ_dyn := fun h => hnotRoot' (h ▸ hns.elim Or.inl fun h' => h'.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hf.nonStaticDisj ℓ hns e he }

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
  (FullRootLoanMapInj.empty ext sglob L).toRootLoanMapInj (fun _ _ h => by simp at h)
private example := @FullRootLoanMapInj.toRootLoanMapInj_filterStatic
private example := @FullRootLoanMapInj.insert_dyn_static_loan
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
private example : True := by
  have _ := @OwnAnonPolySlot_eq_emp_of_anonApp_none; have _ := @OwnAnonPolyVals_eq_emp_of_anonApp_none; have _ := @OwnAnonPolyVals_focus_hole_acc
  have _ := @OwnAnonPolyVals_borrowMut_extract; have _ := @OwnAnonPolyVals_borrowMut_unsized_extract; have _ := @LocalShrSidecar.Covers.retargetRoot
  have _ := @AbsShrSidecarEntry.mkOfCurrent; have _ := @AbsShrSidecarEntry.mkPassthroughEmpty; have _ := @AbsShrSidecar.Covers.retargetRoot
  have _ := @AbsShrSidecar.Covers.substSymB; have _ := @AbsShrSidecar.Covers.mergeAbs; have _ := @AbsShrSidecar.TopLevelWf.retargetRoot
  have _ := @AbsShrSidecar.TopLevelWf.substSymB; have _ := @AbsShrSidecarEntry.mkOfLocalAddr; have _ := @AbsShrSidecarEntry.fire_unsharePin_withAddr
  have _ := @CallShrWandsBag.pushAddrPin; have _ := @CallShrWandsBag.extractAddrPin; have _ := @CallShrWandsBag.remapAbsEntries_inv
  have _ := @CallShrWandsBag.unparkAbs_of_noLoanShr; have _ := @ShrLoanPinEntry.isScaledHi; have _ := @AbsShrSidecar.TopLevelWf.mergeAbs; trivial

end SanityCanaries

end Aeneas.IrisWP
