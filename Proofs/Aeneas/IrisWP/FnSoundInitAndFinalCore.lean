/-
  Wave-3C Phase-2 Entry Initialization & `CharonExtPinHook` Core
  (`Aeneas.IrisWP.FnSoundInitAndFinalCore`, Milestone `M64` Part 1 / Phase 2).

  Companion module imported by `FnSoundInitAndFinal` (`FnSoundInitAndFinal_p2_stage.lean`),
  keeping both modules cleanly `≤ 3,450` LoC (`0` unproved goals, `0` banned tokens):
  - **Section 0**: Pure `InitSymResult`, `BigSepL.flatMap`, & concrete `InitSymDag` entry
      `inSlotKeyOfEntry?` / `outSlotKeyOfEntry?` / `absInKeys` / `absOutKeys` alignment theorems
      (`initSymDag_main_inKeys_outKeys_spec`, `initSymDag_pipe_inKeys_outKeys_spec`).
  - **Section 1**: `CharonExtPinInvData`, `charonExtPinHook : CharonExtPinHook T GF sc`,
      `CharonFnExtPinInv`, & step preservation across all Phase-2 `SymEval` / `Reorg` / `StateRel`
      / ghost-evacuation / dynamic-`'static` steps (with `L ℓ = L₀ ℓ` supporting both crate
      globals and dynamic `&'static T` args).
  - **Section 2a**: Concrete `InitSymDag` initial `InterpAbsDag` & `EdgeResCtx` builders
      (`initEdgeResCtx`, `fn_ownAbsDagEntry_of_initParamBack_pairs`, `initSymDag_build_interpAbsDag`,
      discharging `hpairs_entry` completely — frame registration, static reserves, & `InitArgDecomp`
      live in `FnSoundInitAndFinal_p2_stage.lean`).
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.Sym.StateWF.NestedAndDagWFCore
set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 0: Pure List, `BigSepL`, `ExtSigEnv`, & `InitSymDag` Entry-Key Helpers -/

section PureHelpers

def initResAbsIds (initRes : InitSymResult) : List AbsId :=
  initRes.mainAbsIds.map Prod.snd ++ initRes.pipeAbsIds.map Prod.snd

def initResExtProjKeys (initRes : InitSymResult) : List (SymId × RegionVar) :=
  ((initRes.mainAbsIds.flatMap fun p => (initRes.extEntries p.1).flatMap absOutKeysOfEntry) ++
   (initRes.pipeAbsIds.flatMap fun p => (initRes.extEntriesPipe p.1).flatMap absInKeysOfEntry)).filterMap fun p =>
    match p.1 with | .proj σ r => some (σ, r) | _ => none

def initResExtProjSyms (initRes : InitSymResult) : List SymId :=
  (initRes.mainAbsIds.flatMap fun p => (initRes.extEntries p.1).filterMap (·.symId?)) ++
  (initRes.pipeAbsIds.flatMap fun p => (initRes.extEntriesPipe p.1).filterMap (·.symId?))

theorem initResExtProjKeys_fst_mem_syms {initRes : InitSymResult} {σ : SymId} {r : RegionVar}
    (hp : (σ, r) ∈ initResExtProjKeys initRes) : σ ∈ initResExtProjSyms initRes := by
  dsimp only [initResExtProjKeys, initResExtProjSyms] at hp ⊢
  rw [List.mem_filterMap] at hp; rcases hp with ⟨⟨k, τ_s⟩, hmem, hsome⟩
  cases k with
  | proj σ' r' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · rw [List.mem_flatMap] at h1; rcases h1 with ⟨p, hp_mem, hfm⟩; rw [List.mem_flatMap] at hfm; rcases hfm with ⟨e, he, hke⟩
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_filterMap.mpr ⟨e, he, ?_⟩⟩)
      cases e with
      | projBorrows _ _ _ =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq; rfl
      | symProj _ _ _ isL =>
        cases isL <;> simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, List.not_mem_nil] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq; rfl
      | borrowMut _ v => simp only [absOutKeysOfEntry, List.mem_map] at hke; rcases hke with ⟨_, _, hq⟩; cases hq
      | _ => simp [absOutKeysOfEntry] at hke
    · rw [List.mem_flatMap] at h2; rcases h2 with ⟨p, hp_mem, hfm⟩; rw [List.mem_flatMap] at hfm; rcases hfm with ⟨e, he, hke⟩
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_filterMap.mpr ⟨e, he, ?_⟩⟩)
      cases e with
      | projLoans _ _ _ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq; rfl
      | symProj _ _ _ isL =>
        cases isL <;> simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, List.not_mem_nil] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq; rfl
      | loanMut _ _ => simp [absInKeysOfEntry] at hke
      | _ => simp [absInKeysOfEntry] at hke
  | _ => simp at hsome

/-- Whether an initial main-abstraction external entry `e` survives in `entries`
    (either verbatim or, when `τ₀` is `.tuple`/`.adt`, with `.projBorrows σ τ₀ [ρ]` refined
    by `splitProj*` to `.projBorrows σ τ' R'` with `ρ ∈ R'`). -/
def InitExtEntryAlive (ρ : RegionVar) (entries : List AbsProjEntry) (e : AbsProjEntry) : Prop :=
  e ∈ entries ∨
  ∃ σ τ₀ τ' R', e = .projBorrows σ τ₀ [ρ] ∧
    ((∃ elems, τ₀ = .tuple elems) ∨ ∃ id rs ts cs trs, τ₀ = .adt id rs ts cs trs) ∧
    ρ ∈ R' ∧ .projBorrows σ τ' R' ∈ entries

theorem InitExtEntryAlive.mono {ρ : RegionVar} {es₁ es₂ : List AbsProjEntry} {e : AbsProjEntry}
    (h : InitExtEntryAlive ρ es₁ e) (hsub : ∀ x ∈ es₁, x ∈ es₂) : InitExtEntryAlive ρ es₂ e :=
  h.imp (hsub e) fun ⟨σ, τ₀, τ', R', he, hsh, hρ, hm⟩ => ⟨σ, τ₀, τ', R', he, hsh, hρ, hsub _ hm⟩

theorem InitExtEntryAlive.mem_of_ne_projBorrows {ρ : RegionVar} {es : List AbsProjEntry} {e : AbsProjEntry}
    (h : InitExtEntryAlive ρ es e) (hne : ∀ σ τ R, e ≠ .projBorrows σ τ R) : e ∈ es :=
  h.elim id fun ⟨σ, τ₀, _, _, he, _⟩ => absurd he (hne σ τ₀ [ρ])

theorem InitExtEntryAlive.mem_of_nonAdtTuple {ρ : RegionVar} {es : List AbsProjEntry}
    {σ : SymId} {τ₀ : SymTy}
    (h : InitExtEntryAlive ρ es (.projBorrows σ τ₀ [ρ]))
    (hnt : ∀ elems, τ₀ ≠ .tuple elems)
    (hna : ∀ id rs ts cs trs, τ₀ ≠ .adt id rs ts cs trs) :
    .projBorrows σ τ₀ [ρ] ∈ es := by
  rcases h with hm | ⟨_, τ₁, _, _, heq, hsh, _⟩
  · exact hm
  · cases heq
    rcases hsh with ⟨elems, he⟩ | ⟨id, rs, ts, cs, trs, he⟩
    · exact absurd he (hnt elems)
    · exact absurd he (hna id rs ts cs trs)

theorem InitExtEntryAlive.exists_mem_symId? {ρ : RegionVar} {entries : List AbsProjEntry}
    {e : AbsProjEntry} {σ : SymId} (h : InitExtEntryAlive ρ entries e) (hs : e.symId? = some σ) :
    ∃ e' ∈ entries, e'.symId? = some σ ∧ e'.containsSym σ = true := by
  rcases h with hm | ⟨σ', τ₀, τ', R', rfl, _, _, hm⟩
  · exact ⟨e, hm, hs, by cases e <;> simp [AbsProjEntry.symId?] at hs <;> simp [AbsProjEntry.containsSym, hs]⟩
  · simp [AbsProjEntry.symId?] at hs; subst hs
    exact ⟨.projBorrows σ' τ' R', hm, rfl, by simp [AbsProjEntry.containsSym]⟩

/-- Unsplittable external `.proj` backward slot keys: all `pipe` keys + all non-ADT/non-tuple `main` keys. -/
def ExtProjKeyFixed (initRes : InitSymResult) (p : SymId × RegionVar) : Prop :=
  (∃ q ∈ initRes.pipeAbsIds, ∃ e ∈ initRes.extEntriesPipe q.1,
    (.proj p.1 p.2) ∈ (absInKeysOfEntry e).map Prod.fst) ∨
  (∃ q ∈ initRes.mainAbsIds, ∃ τ₀,
    .projBorrows p.1 τ₀ [q.1] ∈ initRes.extEntries q.1 ∧
    (.proj p.1 p.2) ∈ (absOutKeysOfEntry (.projBorrows p.1 τ₀ [q.1])).map Prod.fst ∧
    (∀ elems, τ₀ ≠ .tuple elems) ∧ (∀ id rs ts cs trs, τ₀ ≠ .adt id rs ts cs trs))

theorem fn_abs_eq_of_id_eq :
    ∀ {xs : List RegionAbs}, (xs.map RegionAbs.id).Nodup → ∀ {A B : RegionAbs}, A ∈ xs → B ∈ xs → A.id = B.id → A = B
  | [], _, _, _, hA, _, _ => by cases hA
  | x :: xs, hnd, A, B, hA, hB, hid => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · exact absurd ⟨B, hB', hid.symm⟩ hnd.1
    · exact absurd ⟨A, hA', hid⟩ hnd.1
    · exact fn_abs_eq_of_id_eq hnd.2 hA' hB' hid

theorem fn_abs_eq_of_findAbs?_id {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hf : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hB : B ∈ Ω.abs) (hid : B.id = aid) : B = A := by
  have hA₀ := List.mem_of_find?_eq_some hf; have hid₀ := os_findAbs?_id hf
  by_cases he : B = A; · exact he
  · exfalso; obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hA₀
    have hcu := huniq; dsimp only [SymState.UniqueAbsAt] at hcu; rw [hsp] at hB hcu
    rcases List.mem_append.mp hB with hb1 | hb2
    · have h1 := (List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid)).mpr ⟨B, hb1, beq_iff_eq.mpr hid⟩
      simp only [List.countP_append, List.countP_cons, hid₀, beq_self_eq_true, ↓reduceIte] at hcu; omega
    · rcases List.mem_cons.mp hb2 with rfl | hb3; · exact he rfl
      · have h1 := (List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid)).mpr ⟨B, hb3, beq_iff_eq.mpr hid⟩
        simp only [List.countP_append, List.countP_cons, hid₀, beq_self_eq_true, ↓reduceIte] at hcu; omega

theorem fn_uniqueAbsAt_of_map_id_eq {Ω₁ Ω₂ : SymState} {aid : AbsId}
    (h : Ω₂.abs.map RegionAbs.id = Ω₁.abs.map RegionAbs.id) :
    Ω₂.UniqueAbsAt aid ↔ Ω₁.UniqueAbsAt aid := by
  dsimp only [SymState.UniqueAbsAt]
  have h1 : Ω₁.abs.countP (fun A => A.id == aid) = (Ω₁.abs.map RegionAbs.id).countP (· == aid) := by
    rw [List.countP_map]; rfl
  have h2 : Ω₂.abs.countP (fun A => A.id == aid) = (Ω₂.abs.map RegionAbs.id).countP (· == aid) := by
    rw [List.countP_map]; rfl
  rw [h1, h2, h]

theorem fn_uniqueAbsAt_of_perm {Ω₁ Ω₂ : SymState} (hp : Ω₁.abs.Perm Ω₂.abs) {aid : AbsId} :
    Ω₂.UniqueAbsAt aid ↔ Ω₁.UniqueAbsAt aid := by
  dsimp only [SymState.UniqueAbsAt]; rw [hp.countP_eq]

theorem fn_uniqueAbsAt_of_nodup {Ω : SymState} (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (aid : AbsId) : Ω.UniqueAbsAt aid := by
  dsimp only [SymState.UniqueAbsAt]
  suffices h : ∀ (xs : List RegionAbs), (xs.map RegionAbs.id).Nodup → xs.countP (fun X => X.id == aid) ≤ 1 from
    h Ω.abs hnd
  intro xs; induction xs with
  | nil => intro _; simp
  | cons B Bs ih =>
    intro hnd_x; simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_x
    simp only [List.countP_cons]
    by_cases hb : B.id = aid
    · have h0 : Bs.countP (fun X => X.id == aid) = 0 :=
        List.countP_eq_zero.mpr fun X hX hEq => hnd_x.1 ⟨X, hX, (beq_iff_eq.mp hEq).trans hb.symm⟩
      simp [hb, h0]
    · simp [beq_false_of_ne hb, ih hnd_x.2]

theorem fn_abs_eq_of_uniqueAbsAt {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (huniq : Ω.UniqueAbsAt aid) (hA : A ∈ Ω.abs) (hidA : A.id = aid)
    (hB : B ∈ Ω.abs) (hidB : B.id = aid) : A = B := by
  have hsome : (Ω.findAbs? aid).isSome = true := by
    dsimp only [SymState.findAbs?]; rw [List.find?_isSome]; exact ⟨A, hA, beq_iff_eq.mpr hidA⟩
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
  exact (fn_abs_eq_of_findAbs?_id hC huniq hA hidA).trans (fn_abs_eq_of_findAbs?_id hC huniq hB hidB).symm

theorem fn_uniqueAbsAt_pushAbsList_of_fresh {Ω : SymState} {As : List RegionAbs} {aid : AbsId}
    (huniq : Ω.UniqueAbsAt aid) (hA_in : ∃ B ∈ Ω.abs, B.id = aid)
    (hfr : ∀ C ∈ As, Ω.AbsIdFresh C.id) :
    (Ω.pushAbsList As).UniqueAbsAt aid := by
  obtain ⟨B, hB, hidB⟩ := hA_in
  dsimp only [SymState.UniqueAbsAt, SymState.pushAbsList] at huniq ⊢
  have h0 : As.countP (fun X => X.id == aid) = 0 :=
    List.countP_eq_zero.mpr fun C hC hEq => hfr C hC ⟨B, hB, hidB.trans (beq_iff_eq.mp hEq).symm⟩
  rw [List.countP_append, h0]; omega

theorem fn_uniqueAbsAt_removeAbs {Ω : SymState} {rmId aid : AbsId}
    (huniq : Ω.UniqueAbsAt aid) :
    (Ω.removeAbs rmId).UniqueAbsAt aid := by
  dsimp only [SymState.UniqueAbsAt, SymState.removeAbs] at huniq ⊢
  have hle : (Ω.abs.filter (·.id != rmId)).countP (·.id == aid) ≤ Ω.abs.countP (·.id == aid) := by
    induction Ω.abs with
    | nil => simp
    | cons X xs ih => simp only [List.filter_cons]; split <;> simp only [List.countP_cons] <;> split <;> omega
  omega

theorem fn_dagAppendDedupLoanShr_mem {xs ys : List AbsProjEntry} {e : AbsProjEntry}
    (h : e ∈ dagAppendDedupLoanShr xs ys) : e ∈ xs ∨ e ∈ ys := by
  dsimp only [dagAppendDedupLoanShr] at h
  rcases List.mem_append.mp h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_filter.mp h2).1

theorem initResExtProjKeys_mem_spec {initRes : InitSymResult} {σ : SymId} {r : RegionVar}
    (hp : (σ, r) ∈ initResExtProjKeys initRes) :
    ∃ τ_s,
      (∃ p ∈ initRes.mainAbsIds, (.proj σ r, τ_s) ∈ (initRes.extEntries p.1).flatMap absOutKeysOfEntry) ∨
      (∃ p ∈ initRes.pipeAbsIds, (.proj σ r, τ_s) ∈ (initRes.extEntriesPipe p.1).flatMap absInKeysOfEntry) := by
  dsimp only [initResExtProjKeys] at hp
  rw [List.mem_filterMap] at hp; rcases hp with ⟨⟨k, τ_s⟩, hmem, hsome⟩
  cases k with
  | proj σ' r' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · rw [List.mem_flatMap] at h1; rcases h1 with ⟨p, hp_mem, hke⟩; exact ⟨τ_s, Or.inl ⟨p, hp_mem, hke⟩⟩
    · rw [List.mem_flatMap] at h2; rcases h2 with ⟨p, hp_mem, hke⟩; exact ⟨τ_s, Or.inr ⟨p, hp_mem, hke⟩⟩
  | _ => simp at hsome

theorem ext_proj_mem_initMain_or_initPipe {initRes : InitSymResult} {Ω : SymState}
    {σ : SymId} {r : RegionVar}
    (hmain : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧ (∀ e ∈ initRes.extEntries p.1, InitExtEntryAlive p.1 A.entries e))
    (hpipe : ∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ Ω.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
        (∀ e ∈ initRes.extEntriesPipe p.1, absInKeysOfEntry e ≠ [] → e ∈ A.entries))
    (hp : (σ, r) ∈ initResExtProjKeys initRes) :
    ∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ e ∈ A.entries, e.containsSym σ = true := by
  obtain ⟨τ_s, hm⟩ := initResExtProjKeys_mem_spec hp
  rcases hm with ⟨p, hp_mem, hmA⟩ | ⟨p, hp_mem, hmP⟩
  · obtain ⟨A, hA, _, hcan, _, hsub⟩ := hmain p hp_mem
    rw [List.mem_flatMap] at hmA; rcases hmA with ⟨e, he, hke⟩
    rcases hsub e he with heA | ⟨σ', τ₀, τ', R', rfl, _, _, heA⟩
    · refine ⟨A, hA, hcan, e, heA, ?_⟩
      cases e with
      | projBorrows σ' _ _ =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq; simp [AbsProjEntry.containsSym]
      | symProj σ' _ _ isL =>
        cases isL with
        | true => simp [absOutKeysOfEntry] at hke
        | false =>
          simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
          rcases hke with ⟨_, _, _, _, hq⟩; cases hq; simp [AbsProjEntry.containsSym]
      | borrowMut _ v => simp only [absOutKeysOfEntry, List.mem_map] at hke; rcases hke with ⟨_, _, hq⟩; cases hq
      | _ => simp [absOutKeysOfEntry] at hke
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
      rcases hke with ⟨_, _, _, _, hq⟩; cases hq
      exact ⟨A, hA, hcan, .projBorrows σ τ' R', heA, by simp [AbsProjEntry.containsSym]⟩
  · obtain ⟨A, hA, _, hcan, _, hsub⟩ := hpipe p hp_mem
    rw [List.mem_flatMap] at hmP; rcases hmP with ⟨e, he, hke⟩
    have hne : absInKeysOfEntry e ≠ [] := fun hnil => by rw [hnil] at hke; cases hke
    refine ⟨A, hA, hcan, e, hsub e he hne, ?_⟩
    cases e with
    | projLoans σ' _ _ =>
      simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
      rcases hke with ⟨_, _, _, _, hq⟩; cases hq; simp [AbsProjEntry.containsSym]
    | symProj σ' _ _ isL =>
      cases isL with
      | false => simp [absInKeysOfEntry] at hke
      | true =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq; simp [AbsProjEntry.containsSym]
    | _ => simp [absInKeysOfEntry] at hke

theorem ext_proj_ne_of_validSubstSymB {initRes : InitSymResult} {Ω : SymState}
    {σ σ_old : SymId} {r : RegionVar}
    (hmain : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧ (∀ e ∈ initRes.extEntries p.1, InitExtEntryAlive p.1 A.entries e))
    (hpipe : ∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ Ω.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
        (∀ e ∈ initRes.extEntriesPipe p.1, absInKeysOfEntry e ≠ [] → e ∈ A.entries))
    (hpipeShape : ∀ ρ, ∀ e ∈ initRes.extEntriesPipe ρ, ∃ σ τ R, e = .symProj σ τ R true)
    (hvalid : Ω.ValidSubstSymB σ_old)
    (hp : (σ, r) ∈ initResExtProjKeys initRes) : σ ≠ σ_old := by
  obtain ⟨τ_s, hm⟩ := initResExtProjKeys_mem_spec hp
  rcases hm with ⟨p, hp_mem, hmA⟩ | ⟨p, hp_mem, hmP⟩
  · obtain ⟨A, hA, _, hcan, _, hsub⟩ := hmain p hp_mem
    rw [List.mem_flatMap] at hmA; rcases hmA with ⟨e, he, hke⟩
    rcases hsub e he with heA | ⟨σ', τ₀, τ', R', rfl, _, _, heA⟩
    · cases e with
      | projBorrows σ' τ' R' =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        rcases hke with ⟨_, _, _, _, hq⟩; cases hq
        exact hvalid A hA hcan (.projBorrows σ τ' R') heA
      | symProj σ' τ' R' isL =>
        cases isL with
        | true => simp [absOutKeysOfEntry] at hke
        | false =>
          simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
          rcases hke with ⟨_, _, _, _, hq⟩; cases hq
          exact hvalid A hA hcan (.symProj σ τ' R' false) heA
      | borrowMut _ v => simp only [absOutKeysOfEntry, List.mem_map] at hke; rcases hke with ⟨_, _, hq⟩; cases hq
      | _ => simp [absOutKeysOfEntry] at hke
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
      rcases hke with ⟨_, _, _, _, hq⟩; cases hq
      exact hvalid A hA hcan (.projBorrows σ τ' R') heA
  · obtain ⟨A, hA, _, hcan, _, hsub⟩ := hpipe p hp_mem
    rw [List.mem_flatMap] at hmP; rcases hmP with ⟨e, he, hke⟩
    have hne : absInKeysOfEntry e ≠ [] := fun hnil => by rw [hnil] at hke; cases hke
    obtain ⟨σ', τ', R', rfl⟩ := hpipeShape p.1 e he
    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
    rcases hke with ⟨_, _, _, _, hq⟩; cases hq
    exact hvalid A hA hcan (.symProj σ τ' R' true) (hsub _ he hne)

mutual
theorem initExternDag_entry_shapes' {Ω : SymState} {τ : SymTy}
    {A P : RegionVar → List AbsProjEntry} (h : InitExternDag Ω τ A P) :
    (∀ ρ, ∀ e ∈ A ρ,
      (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨
      (∃ σ ty, e = .projBorrows σ ty [ρ])) ∧
    (∀ ρ, ∀ e ∈ P ρ, ∃ σ ty, e = .symProj σ ty [ρ] true ∧ .projBorrows σ ty [ρ] ∈ A ρ) :=
  match h with
  | .symbolic _ | .sharedStatic _ =>
    ⟨fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
  | .tuple hl => initExternDagList_entry_shapes' hl
  | .box _ hi | .pattern _ hi => initExternDag_entry_shapes' hi
  | .shared _ _ _ =>
    ⟨fun _ e he => (by
      dsimp only at he; split at he
      · simp only [List.mem_singleton] at he; subst he; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · cases he),
     fun _ _ hm => (by cases hm)⟩
  | .sharedUnfold _ _ _ _ hi _ =>
    let ih := initExternDag_entry_shapes' hi
    ⟨fun ρ e he => (by
      dsimp only at he; rcases List.mem_append.mp he with h1 | h2
      · split at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · cases h1
      · exact ih.1 ρ e h2),
     fun ρ e he => (by
      obtain ⟨σ, ty, h1, h2⟩ := ih.2 ρ e he
      exact ⟨σ, ty, h1, List.mem_append_right _ h2⟩)⟩
  | .«mut» _ _ _ =>
    ⟨fun _ e he => (by
      dsimp only at he; split at he
      · simp only [List.mem_singleton] at he; subst he; exact Or.inl ⟨_, _, rfl⟩
      · cases he),
     fun _ _ hm => (by cases hm)⟩
  | .refMutNested (τ_in := τ_in) _ _ _ _ _ _ _ _ =>
    ⟨fun _ e he => (by
      dsimp only at he; rcases List.mem_append.mp he with h1 | h2
      · split at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact Or.inl ⟨_, _, rfl⟩
        · cases h1
      · split at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
        · cases h2),
     fun ρ e he => (by
      dsimp only at he
      by_cases hc : (ρ != .erased && τ_in.containsRegion ρ) = true
      · simp only [hc, ↓reduceIte, List.mem_singleton] at he; subst he
        exact ⟨_, _, rfl, List.mem_append_right _ (by simp [hc])⟩
      · simp [hc] at he)⟩
  | .symProj _ _ _ _ _ =>
    ⟨fun _ e he => (by
      dsimp only at he; split at he
      · simp only [List.mem_singleton] at he; subst he; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
      · cases he),
     fun _ _ hm => (by cases hm)⟩

theorem initExternDagList_entry_shapes' {Ω : SymState} {τs : List SymTy}
    {A P : RegionVar → List AbsProjEntry} (h : InitExternDagList Ω τs A P) :
    (∀ ρ, ∀ e ∈ A ρ,
      (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨
      (∃ σ ty, e = .projBorrows σ ty [ρ])) ∧
    (∀ ρ, ∀ e ∈ P ρ, ∃ σ ty, e = .symProj σ ty [ρ] true ∧ .projBorrows σ ty [ρ] ∈ A ρ) :=
  match h with
  | .nil => ⟨fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
  | .cons hhd htl _ _ =>
    let ih1 := initExternDag_entry_shapes' hhd
    let ih2 := initExternDagList_entry_shapes' htl
    ⟨fun ρ e he => (List.mem_append.mp he).elim (ih1.1 ρ e) (ih2.1 ρ e),
     fun ρ e he => by
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨σ, ty, heq, hm⟩ := ih1.2 ρ e h1
        exact ⟨σ, ty, heq, List.mem_append_left _ hm⟩
      · obtain ⟨σ, ty, heq, hm⟩ := ih2.2 ρ e h2
        exact ⟨σ, ty, heq, List.mem_append_right _ hm⟩⟩
end

theorem fn_initSymDag_ext_shapes {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {aliasFuel : Nat} {ext : ExtSigEnv} {initRes : InitSymResult}
    (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (hwf₀ : StateWF krate opaqueAdts ext initRes.state) :
    initRes.mainAbsIds.map Prod.fst = initRes.info.outlivesDagOrder ∧
    (∀ ρ, ∀ e ∈ initRes.extEntries ρ,
      (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨
      (∃ σ ty, e = .projBorrows σ ty [ρ])) ∧
    (∀ ρ, ∀ e ∈ initRes.extEntriesPipe ρ, ∃ σ ty R, e = .symProj σ ty R true) ∧
    (∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v, .borrowMut ℓ v ∈ initRes.extEntries ρ → ℓ ∈ ext.mutLoans) ∧
    (∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ τ, .borrowShr ℓ τ ∈ initRes.extEntries ρ → ℓ ∈ ext.shrLoans) ∧
    (∀ ℓ ∈ ext.shrLoans, ∃ p ∈ initRes.mainAbsIds, ∃ τ, .borrowShr ℓ τ ∈ initRes.extEntries p.1) ∧
    (∀ p ∈ initRes.pipeAbsIds, ∀ e ∈ initRes.extEntriesPipe p.1, ∀ σ, e.symId? = some σ →
      ∃ q ∈ initRes.mainAbsIds, ∃ e_m ∈ initRes.extEntries q.1, e_m.symId? = some σ) := by
  have hwf_init := InitSymDag.stateWF (opaqueAdts := opaqueAdts) hinit
  rcases initRes with ⟨info, mainPairs, pipePairs, paramVals, A_ext, P_ext, _⟩
  dsimp only at hinit hwf₀ hwf_init ⊢
  cases hinit with
  | @mk A_out P_out _ extraLocals staticLoans hsig hdag hm_k hp_k _ hext _ _ _ _ _ _ =>
    have hsh := initExternDagList_entry_shapes' hext
    have hord_complete : ∀ r ∈ info.sig.activeRegions, r ∈ info.outlivesDagOrder := fun r hr => by
      simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig
      rcases hsig with ⟨sig, _, heq⟩; subst heq; exact outlivesDagOrder_complete_of_isDag hdag r hr
    refine ⟨hm_k, hsh.1, fun ρ e he => let ⟨σ, ty, h, _⟩ := hsh.2 ρ e he; ⟨σ, ty, [ρ], h⟩,
      fun ρ hρ ℓ v hm => ?_, fun ρ hρ ℓ τ hm => ?_, fun ℓ hℓ => ?_, fun p hp e he σ hsym => ?_⟩
    · have hm0 : ℓ ∈ (ExtSigEnv.ofInitEntries info A_ext P_ext).mutLoans := by
        dsimp only [ExtSigEnv.ofInitEntries]
        exact List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_filterMap.mpr ⟨.borrowMut ℓ v, List.mem_append_left _ hm, rfl⟩⟩
      have hdisj := hwf_init.countingWF.mutCons.extDisjMut ℓ hm0
      have hcnt1 := hwf_init.countingWF.mutCons.extLoan_unique_borrow hm0
      have hcnt2 := hwf₀.countingWF.mutCons.countEq ℓ
      dsimp only [mutBorrowCount, mutLoanCount] at hcnt2
      have h0 : (mkInitSymState info mainPairs pipePairs paramVals extraLocals staticLoans _ _).allMutLoans.count ℓ = 0 :=
        List.count_eq_zero.mpr fun hc => hdisj ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mp hc)
      exact List.count_pos_iff.mp (by omega)
    · have hm0 : ℓ ∈ (ExtSigEnv.ofInitEntries info A_ext P_ext).shrLoans := by
        dsimp only [ExtSigEnv.ofInitEntries]
        exact List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_filterMap.mpr ⟨.borrowShr ℓ τ, List.mem_append_left _ hm, rfl⟩⟩
      have hdisj := hwf_init.countingWF.shrBacked.extShrDisjShr ℓ hm0
      obtain ⟨A, hA, _, hbs⟩ := hwf_init.countingWF.shrBacked.extShrInNonEndAbs ℓ hm0
      rcases hwf₀.countingWF.shrBacked.backed ℓ (Or.inr (Or.inr ⟨A, hA, hbs⟩)) with hl | hse
      · exact absurd hl hdisj
      · exact hse
    · obtain ⟨A, hA, _, hbs⟩ := hwf₀.countingWF.shrBacked.extShrInNonEndAbs ℓ hℓ
      have hm0 : ℓ ∈ (ExtSigEnv.ofInitEntries info A_ext P_ext).shrLoans := by
        rcases hwf_init.countingWF.shrBacked.backed ℓ (Or.inr (Or.inr ⟨A, hA, hbs⟩)) with hl | hse
        · exact absurd hl (hwf₀.countingWF.shrBacked.extShrDisjShr ℓ hℓ)
        · exact hse
      dsimp only [ExtSigEnv.ofInitEntries] at hm0
      obtain ⟨ρ, hρ, hfm⟩ := List.mem_flatMap.mp hm0
      obtain ⟨e, he, hsome⟩ := List.mem_filterMap.mp hfm
      cases e with
      | borrowShr ℓ' τ =>
        simp only [Option.some.injEq] at hsome; subst hsome
        rcases List.mem_append.mp he with heA | heP
        · obtain ⟨p, hp, hp1⟩ := List.mem_map.mp (hm_k ▸ hρ)
          exact ⟨p, hp, τ, hp1 ▸ heA⟩
        · obtain ⟨_, _, hsym, _⟩ := hsh.2 ρ _ heP; cases hsym
      | _ => simp at hsome
    · obtain ⟨σ', ty, heq, hmA⟩ := hsh.2 p.1 e he
      subst heq; simp only [AbsProjEntry.symId?, Option.some.injEq] at hsym; subst hsym
      have hni : p.1 ∈ info.sig.nestedInnerRegions := hp_k ▸ List.mem_map_of_mem hp
      have hord : p.1 ∈ info.outlivesDagOrder := hord_complete p.1 (info.sig.nestedInnerRegions_subset _ hni)
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp (hm_k ▸ hord)
      exact ⟨q, hq, .projBorrows σ' ty [q.1], hq1 ▸ hmA, rfl⟩

private theorem fn_nodup_map_of_inj {α β : Type _} {f : α → β}
    (hf : ∀ x y, f x = f y → x = y) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, fn_nodup_map_of_inj hf hnd.2⟩
    rw [List.mem_map] at hm; rcases hm with ⟨y, hy, heq⟩; exact hnd.1 (hf y x heq ▸ hy)

private theorem fn_foldl_congr {α β : Type _} {f g : β → α → β} {l : List α}
    (hfg : ∀ b a, a ∈ l → f b a = g b a) : ∀ (b : β), l.foldl f b = l.foldl g b := by
  induction l with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro b; simp only [List.foldl_cons, hfg b a (.head _)]
    exact ih (fun b' a' ha' => hfg b' a' (.tail _ ha')) (g b a)

theorem fn_bigSepL_mono_mem {GF : BundledGFunctors} {α : Type _} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) : ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    exact (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ y => Φ y)).1.trans
      ((BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ y => Ψ y)).2)

theorem fn_bigSepL_of_mem {GF : BundledGFunctors} {α : Type _} {xs : List α} {Φ : α → IProp GF}
    (h : ∀ x ∈ xs, ⊢@{IProp GF} Φ x) : ⊢@{IProp GF} ([∗list] x ∈ xs, Φ x) := by
  induction xs with
  | nil => exact (BigSepL.bigSepL_nil (PROP := IProp GF) (Φ := fun _ y => Φ y)).2
  | cons x xs ih =>
    exact BI.emp_sep.2.trans ((BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))).trans
      (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ y => Φ y)).2)

theorem fn_bigSepL_flatMap {GF : BundledGFunctors} {α β : Type _} (xs : List α)
    (f : α → List β) (Φ : β → IProp GF) :
    ([∗list] b ∈ xs.flatMap f, Φ b) ⊣⊢@{IProp GF}
      ([∗list] a ∈ xs, [∗list] b ∈ f a, Φ b) := by
  induction xs with
  | nil =>
    simp only [List.flatMap_nil]
    exact (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    refine (BigSepL.bigSepL_append (PROP := IProp GF)).trans ?_
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
    exact BI.sep_congr .rfl ih


theorem fn_initSymDag_inferSigSlots_eq {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {initRes : InitSymResult}
    (h : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state) :
    inferSigSlots? krate aliasFuel fd = some initRes.info := by
  rcases initRes with ⟨_, _, _, _, _, _, _⟩; dsimp only at h ⊢
  cases h with | mk hsig => exact hsig

theorem fn_initSymDag_abs_ids_nodup {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {initRes : InitSymResult}
    (h : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state) :
    (initRes.state.abs.map RegionAbs.id).Nodup := by
  rcases initRes with ⟨info, mainPairs, pipePairs, _, _, _, _⟩; dsimp only at h ⊢
  cases h with
  | mk hsig _ hm_k hp_k hall_nd _ _ _ _ _ _ _ =>
    exact buildDagAbsList_ids_nodup (inferSigSlots?_outlivesDagOrder_nodup hsig)
      (fun ρ hρ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hm_k ▸ hρ)
        exact Option.isSome_iff_exists.mpr ⟨x.2, lookupDagAbsId?_mem (hm_k ▸ inferSigSlots?_outlivesDagOrder_nodup hsig) hx⟩)
      (fun ρ hρ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hp_k ▸ hρ)
        exact Option.isSome_iff_exists.mpr ⟨x.2, lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hx⟩)
      hall_nd


/-! ### Concrete `InitSymDag` Entry-Key Alignment (`hpairs_entry` Elimination) -/

theorem initExternDag_entry_shapes {Ω : SymState}
    {τ : SymTy} {A P : RegionVar → List AbsProjEntry}
    (h : InitExternDag Ω τ A P) :
    (∀ ρ, ∀ e ∈ A ρ,
      (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨
      (∃ σ ty, e = .projBorrows σ ty [ρ])) ∧
    (∀ ρ, ∀ e ∈ P ρ, ∃ σ ty, e = .symProj σ ty [ρ] true) :=
  let h' := initExternDag_entry_shapes' h
  ⟨h'.1, fun ρ e he => let ⟨σ, ty, heq, _⟩ := h'.2 ρ e he; ⟨σ, ty, heq⟩⟩

theorem initExternDagList_entry_shapes {Ω : SymState}
    {τs : List SymTy} {A P : RegionVar → List AbsProjEntry}
    (h : InitExternDagList Ω τs A P) :
    (∀ ρ, ∀ e ∈ A ρ,
      (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨
      (∃ σ ty, e = .projBorrows σ ty [ρ])) ∧
    (∀ ρ, ∀ e ∈ P ρ, ∃ σ ty, e = .symProj σ ty [ρ] true) :=
  let h' := initExternDagList_entry_shapes' h
  ⟨h'.1, fun ρ e he => let ⟨σ, ty, heq, _⟩ := h'.2 ρ e he; ⟨σ, ty, heq⟩⟩

mutual
theorem projOutputDag_entry_shapes {Ω : SymState} :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDag Ω τ v A P S →
      (∀ ρ, P ρ = []) ∧
      (∀ ρ, ∀ e ∈ A ρ,
        (∃ ℓ ty, e = .loanMut ℓ ty) ∨
        (∃ ℓ snap, e = .loanShr ℓ snap) ∨
        (∃ σ ty, e = .projLoans σ ty [ρ]))
  | _, _, _, _, _, .symbolic _ _ | _, _, _, _, _, .sharedStatic _ _ =>
    ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩
  | _, _, _, _, _, .tuple h => projOutputDagList_entry_shapes h
  | _, _, _, _, _, .box _ h | _, _, _, _, _, .pattern _ h => projOutputDag_entry_shapes h
  | _, _, _, _, _, .shared (ρ := ρ₀) _ _ _ _ =>
    ⟨fun _ => rfl, fun ρ e he => (by
      dsimp only at he
      by_cases hρ : ρ == ρ₀
      · simp [hρ] at he; subst he; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · simp [hρ] at he)⟩
  | _, _, _, _, _, .sharedUnfold (ρ := ρ₀) _ _ _ _ h _ =>
    let ih := projOutputDag_entry_shapes h
    ⟨ih.1, fun ρ e he => (by
      dsimp only at he
      rcases List.mem_append.mp he with h1 | h2
      · by_cases hρ : ρ == ρ₀
        · simp [hρ] at h1; subst h1; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · simp [hρ] at h1
      · exact ih.2 ρ e h2)⟩
  | _, _, _, _, _, .«mut» (ρ := ρ₀) _ _ _ _ =>
    ⟨fun _ => rfl, fun ρ e he => (by
      dsimp only at he
      by_cases hρ : ρ == ρ₀
      · simp [hρ] at he; subst he; exact Or.inl ⟨_, _, rfl⟩
      · simp [hρ] at he)⟩
  | _, _, _, _, _, .refMutNested (ρ' := ρ₀) (τ_in := τ_in) _ _ _ _ _ _ _ _ =>
    ⟨fun _ => rfl, fun ρ e he => (by
      dsimp only at he
      rcases List.mem_append.mp he with h1 | h2
      · by_cases hρ : ρ == ρ₀
        · simp [hρ] at h1; subst h1; exact Or.inl ⟨_, _, rfl⟩
        · simp [hρ] at h1
      · by_cases hρ : (ρ != .erased && τ_in.containsRegion ρ)
        · simp [hρ] at h2; subst h2; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
        · simp [hρ] at h2)⟩
  | _, _, _, _, _, .symProj (τ := τ₀) _ _ _ _ _ =>
    ⟨fun _ => rfl, fun ρ e he => (by
      dsimp only at he
      by_cases hρ : (ρ != .erased && τ₀.containsRegion ρ)
      · simp [hρ] at he; subst he; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
      · simp [hρ] at he)⟩

theorem projOutputDagList_entry_shapes {Ω : SymState} :
    ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDagList Ω τs vs A P S →
      (∀ ρ, P ρ = []) ∧
      (∀ ρ, ∀ e ∈ A ρ,
        (∃ ℓ ty, e = .loanMut ℓ ty) ∨
        (∃ ℓ snap, e = .loanShr ℓ snap) ∨
        (∃ σ ty, e = .projLoans σ ty [ρ]))
  | _, _, _, _, _, .nil => ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩
  | _, _, _, _, _, .cons hhd htl _ _ =>
    let ih1 := projOutputDag_entry_shapes hhd
    let ih2 := projOutputDagList_entry_shapes htl
    ⟨fun ρ => by simp [ih1.1 ρ, ih2.1 ρ],
     fun ρ e he => (List.mem_append.mp he).elim (ih1.2 ρ e) (ih2.2 ρ e)⟩
end

theorem absInKeys_eq_filterMap_of_init {ρ : RegionVar} {A_ext A_out : List AbsProjEntry}
    (hExt : ∀ e ∈ A_ext, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [ρ]))
    (hOut : ∀ e ∈ A_out, (∃ ℓ ty, e = .loanMut ℓ ty) ∨
      (∃ ℓ snap, e = .loanShr ℓ snap) ∨ (∃ σ ty, e = .projLoans σ ty [ρ])) :
    (A_ext ++ A_out).filterMap (inSlotKeyOfEntry? ρ) = (A_ext ++ A_out).flatMap absInKeysOfEntry := by
  have h1 : A_ext.filterMap (inSlotKeyOfEntry? ρ) = [] :=
    List.filterMap_eq_nil_iff.mpr fun e he => by
      rcases hExt e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have h1' : A_ext.flatMap absInKeysOfEntry = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => by
      rcases hExt e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have h2 : A_out.filterMap (inSlotKeyOfEntry? ρ) = A_out.flatMap absInKeysOfEntry := by
    induction A_out with
    | nil => rfl
    | cons e es ih =>
      rw [List.filterMap_cons, List.flatMap_cons, ih (fun g hg => hOut g (.tail _ hg))]
      rcases hOut e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, snap, rfl⟩ | ⟨σ, ty, rfl⟩
      · rfl
      · simp [inSlotKeyOfEntry?]
      · dsimp only [inSlotKeyOfEntry?, absInKeysOfEntry]
        cases hg : ty.giveBackSlotTy? [ρ] <;> simp [hg]
  rw [List.filterMap_append, List.flatMap_append, h1, h1', h2]

theorem absOutKeys_eq_filterMap_of_init {ρ : RegionVar} {A_ext A_out : List AbsProjEntry}
    (hExt : ∀ e ∈ A_ext, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
      (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [ρ]))
    (hOut : ∀ e ∈ A_out, (∃ ℓ ty, e = .loanMut ℓ ty) ∨
      (∃ ℓ snap, e = .loanShr ℓ snap) ∨ (∃ σ ty, e = .projLoans σ ty [ρ])) :
    A_ext.filterMap (outSlotKeyOfEntry? ρ) = (A_ext ++ A_out).flatMap absOutKeysOfEntry := by
  have h1 : A_ext.filterMap (outSlotKeyOfEntry? ρ) = A_ext.flatMap absOutKeysOfEntry := by
    induction A_ext with
    | nil => rfl
    | cons e es ih =>
      rw [List.filterMap_cons, List.flatMap_cons, ih (fun g hg => hExt g (.tail _ hg))]
      rcases hExt e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨σ, ty, rfl⟩
      · simp [outSlotKeyOfEntry?, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
      · simp [outSlotKeyOfEntry?]
      · dsimp only [outSlotKeyOfEntry?, absOutKeysOfEntry]
        cases hg : ty.giveBackSlotTy? [ρ] <;> simp [hg]
  have h2' : A_out.flatMap absOutKeysOfEntry = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => by
      rcases hOut e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  rw [List.flatMap_append, h1, h2', List.append_nil]

theorem pipeInKeys_eq_filterMap_of_init {ρ : RegionVar} {P_ext : List AbsProjEntry}
    (hPipe : ∀ e ∈ P_ext, ∃ σ ty, e = .symProj σ ty [ρ] true) :
    P_ext.filterMap (inSlotKeyOfEntry? ρ) = P_ext.flatMap absInKeysOfEntry ∧
    P_ext.flatMap absOutKeysOfEntry = [] := by
  induction P_ext with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    have ih' := ih (fun g hg => hPipe g (.tail _ hg))
    obtain ⟨σ, ty, rfl⟩ := hPipe e (.head _)
    refine ⟨?_, ?_⟩
    · rw [List.filterMap_cons, List.flatMap_cons, ih'.1]
      dsimp only [inSlotKeyOfEntry?, absInKeysOfEntry]
      cases hg : ty.giveBackSlotTy? [ρ] <;> simp [hg]
    · simp only [List.flatMap_cons, absOutKeysOfEntry, List.nil_append]
      exact ih'.2

mutual
private theorem initExternDag_pipe_nil_of_canUnfoldShared {Ω : SymState} :
    ∀ {τ : SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDag Ω τ A P → τ.canUnfoldShared = true → ∀ ρ, P ρ = []
  | _, _, _, .symbolic _, _, _ | _, _, _, .sharedStatic _, _, _
  | _, _, _, .shared _ _ _, _, _ | _, _, _, .«mut» _ _ _, _, _
  | _, _, _, .symProj _ _ _ _ _, _, _ => rfl
  | _, _, _, .refMutNested _ _ _ _ _ _ _ _, h, _ => by simp [SymTy.canUnfoldShared] at h
  | _, _, _, .box _ hi, h, ρ | _, _, _, .pattern _ hi, h, ρ =>
    initExternDag_pipe_nil_of_canUnfoldShared hi (by simpa [SymTy.canUnfoldShared] using h) ρ
  | _, _, _, .sharedUnfold _ _ hunf _ hi _, _, ρ =>
    initExternDag_pipe_nil_of_canUnfoldShared hi hunf ρ
  | _, _, _, .tuple hl, h, ρ =>
    initExternDagList_pipe_nil_of_canUnfoldShared hl
      (fun t ht => by
        rw [SymTy.canUnfoldShared, List.all_eq_true] at h
        exact h ⟨t, ht⟩ (List.mem_attach _ _)) ρ

private theorem initExternDagList_pipe_nil_of_canUnfoldShared {Ω : SymState} :
    ∀ {τs : List SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDagList Ω τs A P → (∀ t ∈ τs, t.canUnfoldShared = true) → ∀ ρ, P ρ = []
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons hhd htl _ _, hall, ρ => by
    dsimp only
    rw [initExternDag_pipe_nil_of_canUnfoldShared hhd (hall _ (.head _)) ρ,
      initExternDagList_pipe_nil_of_canUnfoldShared htl (fun z hz => hall z (.tail _ hz)) ρ]
    rfl
end

mutual
private theorem initExternDag_outKeys_nodup_aux {Ω : SymState} :
    ∀ {τ : SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDag Ω τ A P →
      (∀ ρ, (((A ρ).flatMap absOutKeysOfEntry).map Prod.fst).Nodup) ∧
      (∀ ρ k, k ∈ ((A ρ).flatMap absOutKeysOfEntry).map Prod.fst →
        (∃ ℓ, k = .loan ℓ ∧ AbsMapDag.containsLoan A ℓ) ∨
        (∃ σ, k = .proj σ ρ ∧ AbsMapDag.containsSym A σ))
  | _, _, _, .symbolic _ | _, _, _, .sharedStatic _ =>
    ⟨fun _ => List.nodup_nil, fun _ _ h => (by simp at h)⟩
  | _, _, _, .tuple hl => initExternDagList_outKeys_nodup_aux hl
  | _, _, _, .box _ hi | _, _, _, .pattern _ hi => initExternDag_outKeys_nodup_aux hi
  | _, _, _, .shared (ρ := ρ₀) _ _ _ =>
    ⟨fun ρ => (by dsimp only; by_cases h : ρ == ρ₀ <;> simp [h, absOutKeysOfEntry]),
     fun ρ _ hk => (by dsimp only at hk; by_cases h : ρ == ρ₀ <;> simp [h, absOutKeysOfEntry] at hk)⟩
  | _, _, _, .sharedUnfold (ρ := ρ₀) (τ := τ₀) (ℓ := ℓ₀) _ _ _ _ hi _ =>
    let ih := initExternDag_outKeys_nodup_aux hi
    ⟨fun ρ => (by
      dsimp only
      have h0 : ((if ρ == ρ₀ then [AbsProjEntry.borrowShr ℓ₀ τ₀] else []).flatMap absOutKeysOfEntry) = [] := by
        split <;> rfl
      rw [List.flatMap_append, h0, List.nil_append]; exact ih.1 ρ),
     fun ρ k hk => (by
      dsimp only at hk
      have h0 : ((if ρ == ρ₀ then [AbsProjEntry.borrowShr ℓ₀ τ₀] else []).flatMap absOutKeysOfEntry) = [] := by
        split <;> rfl
      rw [List.flatMap_append, h0, List.nil_append] at hk
      rcases ih.2 ρ k hk with ⟨ℓ, rfl, r', e, he, hc⟩ | ⟨σ, rfl, r', e, he, hc⟩
      · exact Or.inl ⟨ℓ, rfl, r', e, List.mem_append_right _ he, hc⟩
      · exact Or.inr ⟨σ, rfl, r', e, List.mem_append_right _ he, hc⟩)⟩
  | _, _, _, .«mut» (ρ := ρ₀) (ℓ := ℓ) (τ := τ) _ _ _ =>
    ⟨fun ρ => (by dsimp only; by_cases h : ρ == ρ₀ <;> simp [h, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]),
     fun ρ k hk => (by
      dsimp only at hk
      by_cases h : (ρ == ρ₀) = true
      · simp [h, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?] at hk; subst hk
        exact Or.inl ⟨ℓ, rfl, ρ, .borrowMut ℓ (.ignored τ), by simp [h], by simp [AbsProjEntry.containsLoan]⟩
      · simp [h] at hk)⟩
  | _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ_ext := ℓ_ext) (σ_ext := σ_ext) _ _ _ _ _ _ _ _ =>
    ⟨fun ρ => (by
      dsimp only; rw [List.flatMap_append, List.map_append]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · by_cases h1 : (ρ == ρ') = true <;> simp [h1, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
      · by_cases h2 : (ρ != .erased && τ_in.containsRegion ρ) = true
        · simp only [h2, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry]
          cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp [hg]
        · simp [h2]
      · intro k1 hk1 k2 hk2 heq
        have h1 : k1 = .loan ℓ_ext := by
          by_cases h : (ρ == ρ') = true <;> simp [h, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?] at hk1; exact hk1
        have h2 : k2 = .proj σ_ext ρ := by
          by_cases h : (ρ != .erased && τ_in.containsRegion ρ) = true
          · simp only [h, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry] at hk2
            cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp [hg] at hk2; exact hk2
          · simp [h] at hk2
        rw [h1, h2] at heq; cases heq),
     fun ρ k hk => (by
      dsimp only at hk; rw [List.flatMap_append, List.map_append] at hk
      rcases List.mem_append.mp hk with hk1 | hk2
      · by_cases h1 : (ρ == ρ') = true <;> simp [h1, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?] at hk1
        subst hk1
        exact Or.inl ⟨ℓ_ext, rfl, ρ, .borrowMut ℓ_ext (.ignored τ_in), List.mem_append_left _ (by simp [h1]),
          by simp [AbsProjEntry.containsLoan]⟩
      · by_cases h2 : (ρ != .erased && τ_in.containsRegion ρ) = true
        · simp only [h2, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry] at hk2
          cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp [hg] at hk2
          subst hk2
          exact Or.inr ⟨σ_ext, rfl, ρ, .projBorrows σ_ext τ_in [ρ], List.mem_append_right _ (by simp [h2]),
            by simp [AbsProjEntry.containsSym]⟩
        · simp [h2] at hk2)⟩
  | _, _, _, .symProj (τ := τ₀) (σ_ext := σ_ext) _ _ _ _ _ =>
    ⟨fun ρ => (by
      dsimp only
      by_cases h2 : (ρ != .erased && τ₀.containsRegion ρ) = true
      · simp only [h2, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry]
        cases hg : τ₀.giveBackSlotTy? [ρ] <;> simp [hg]
      · simp [h2]),
     fun ρ k hk => (by
      dsimp only at hk
      by_cases h2 : (ρ != .erased && τ₀.containsRegion ρ) = true
      · simp only [h2, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry] at hk
        cases hg : τ₀.giveBackSlotTy? [ρ] <;> simp [hg] at hk
        subst hk
        exact Or.inr ⟨σ_ext, rfl, ρ, .projBorrows σ_ext τ₀ [ρ], by simp [h2], by simp [AbsProjEntry.containsSym]⟩
      · simp [h2] at hk)⟩

private theorem initExternDagList_outKeys_nodup_aux {Ω : SymState} :
    ∀ {τs : List SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDagList Ω τs A P →
      (∀ ρ, (((A ρ).flatMap absOutKeysOfEntry).map Prod.fst).Nodup) ∧
      (∀ ρ k, k ∈ ((A ρ).flatMap absOutKeysOfEntry).map Prod.fst →
        (∃ ℓ, k = .loan ℓ ∧ AbsMapDag.containsLoan A ℓ) ∨
        (∃ σ, k = .proj σ ρ ∧ AbsMapDag.containsSym A σ))
  | _, _, _, .nil => ⟨fun _ => List.nodup_nil, fun _ _ h => (by simp at h)⟩
  | _, _, _, .cons hhd htl hdl hds =>
    let ih1 := initExternDag_outKeys_nodup_aux hhd
    let ih2 := initExternDagList_outKeys_nodup_aux htl
    ⟨fun ρ => (by
      dsimp only; rw [List.flatMap_append, List.map_append]
      refine List.nodup_append.mpr ⟨ih1.1 ρ, ih2.1 ρ, fun k1 hk1 k2 hk2 heq => ?_⟩
      subst heq
      rcases ih1.2 ρ k1 hk1 with ⟨ℓ, rfl, hL1⟩ | ⟨σ, rfl, hS1⟩ <;>
        rcases ih2.2 ρ _ hk2 with ⟨ℓ', hq, hL2⟩ | ⟨σ', hq, hS2⟩
      · cases hq; exact (hdl ℓ (Or.inl hL1)).1 hL2
      · cases hq
      · cases hq
      · cases hq; exact (hds σ (Or.inl hS1)).1 hS2),
     fun ρ k hk => (by
      dsimp only at hk; rw [List.flatMap_append, List.map_append] at hk
      rcases List.mem_append.mp hk with hk1 | hk2
      · rcases ih1.2 ρ k hk1 with ⟨ℓ, rfl, r', e, he, hc⟩ | ⟨σ, rfl, r', e, he, hc⟩
        · exact Or.inl ⟨ℓ, rfl, r', e, List.mem_append_left _ he, hc⟩
        · exact Or.inr ⟨σ, rfl, r', e, List.mem_append_left _ he, hc⟩
      · rcases ih2.2 ρ k hk2 with ⟨ℓ, rfl, r', e, he, hc⟩ | ⟨σ, rfl, r', e, he, hc⟩
        · exact Or.inl ⟨ℓ, rfl, r', e, List.mem_append_right _ he, hc⟩
        · exact Or.inr ⟨σ, rfl, r', e, List.mem_append_right _ he, hc⟩)⟩
end

mutual
private theorem initExternDag_empty_of_hasBorrows_false {Ω : SymState} :
    ∀ {τ : SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDag Ω τ A P → τ.hasBorrows = false → ∀ ρ, A ρ = [] ∧ P ρ = []
  | _, _, _, .symbolic _, _, _ | _, _, _, .sharedStatic _, _, _ => ⟨rfl, rfl⟩
  | _, _, _, .box hb _, hnb, _ | _, _, _, .pattern hb _, hnb, _
  | _, _, _, .symProj hb _ _ _ _, hnb, _ => by simp [SymTy.hasBorrows, hb] at hnb
  | _, _, _, .shared _ _ _, hnb, _ | _, _, _, .sharedUnfold _ _ _ _ _ _, hnb, _
  | _, _, _, .«mut» _ _ _, hnb, _ | _, _, _, .refMutNested _ _ _ _ _ _ _ _, hnb, _ => by
    simp [SymTy.hasBorrows] at hnb
  | _, _, _, .tuple hl, hnb, ρ =>
    initExternDagList_empty_of_hasBorrows_false hl
      (fun t ht => by
        rw [SymTy.hasBorrows, List.any_eq_false] at hnb
        simpa using hnb ⟨t, ht⟩ (List.mem_attach _ _)) ρ

private theorem initExternDagList_empty_of_hasBorrows_false {Ω : SymState} :
    ∀ {τs : List SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDagList Ω τs A P → (∀ t ∈ τs, t.hasBorrows = false) → ∀ ρ, A ρ = [] ∧ P ρ = []
  | _, _, _, .nil, _, _ => ⟨rfl, rfl⟩
  | _, _, _, .cons hhd htl _ _, hall, ρ => by
    obtain ⟨ha1, hp1⟩ := initExternDag_empty_of_hasBorrows_false hhd (hall _ (.head _)) ρ
    obtain ⟨ha2, hp2⟩ := initExternDagList_empty_of_hasBorrows_false htl (fun z hz => hall z (.tail _ hz)) ρ
    dsimp only; rw [ha1, ha2, hp1, hp2]; exact ⟨rfl, rfl⟩
end

private theorem nestedParamPipeSlots_sym_eq_nil (ρ : RegionVar) (σ : SymId) (τ : SymTy) :
    ∀ t : SymTy, nestedParamPipeSlots ρ t (.sym σ τ) = [] := by
  intro t; induction t with
  | pattern base _ ih => simpa [nestedParamPipeSlots] using ih
  | ref _ _ rk => cases rk <;> rfl
  | _ => rfl

mutual
private theorem projOutputDag_empty_of_hasBorrows_false {Ω : SymState} (ρ : RegionVar) :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDag Ω τ v A P S → τ.hasBorrows = false →
      A ρ = [] ∧ P ρ = [] ∧ nestedParamPipeSlots ρ τ v = []
  | τ, _, _, _, _, .symbolic (σ := σ) _ _, _ =>
    ⟨rfl, rfl, nestedParamPipeSlots_sym_eq_nil ρ σ τ τ⟩
  | _, _, _, _, _, .sharedStatic _ _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .box hb _, hnb | _, _, _, _, _, .pattern hb _, hnb
  | _, _, _, _, _, .symProj hb _ _ _ _, hnb => by simp [SymTy.hasBorrows, hb] at hnb
  | _, _, _, _, _, .shared _ _ _ _, hnb | _, _, _, _, _, .sharedUnfold _ _ _ _ _ _, hnb
  | _, _, _, _, _, .«mut» _ _ _ _, hnb | _, _, _, _, _, .refMutNested _ _ _ _ _ _ _ _, hnb => by
    simp [SymTy.hasBorrows] at hnb
  | _, _, _, _, _, .tuple hl, hnb =>
    projOutputDagList_empty_of_hasBorrows_false ρ hl
      (fun t ht => by
        rw [SymTy.hasBorrows, List.any_eq_false] at hnb
        simpa using hnb ⟨t, ht⟩ (List.mem_attach _ _))

private theorem projOutputDagList_empty_of_hasBorrows_false {Ω : SymState} (ρ : RegionVar) :
    ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDagList Ω τs vs A P S → (∀ t ∈ τs, t.hasBorrows = false) →
      A ρ = [] ∧ P ρ = [] ∧ nestedParamPipeSlotsList ρ τs vs = []
  | _, _, _, _, _, .nil, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .cons hhd htl _ _, hall => by
    obtain ⟨ha1, hp1, hn1⟩ := projOutputDag_empty_of_hasBorrows_false ρ hhd (hall _ (.head _))
    obtain ⟨ha2, hp2, hn2⟩ := projOutputDagList_empty_of_hasBorrows_false ρ htl (fun z hz => hall z (.tail _ hz))
    dsimp only [nestedParamPipeSlotsList]; rw [ha1, ha2, hp1, hp2, hn1, hn2]; exact ⟨rfl, rfl, rfl⟩
end

mutual
private theorem init_mut_keys_lockstep_aux (ρ : RegionVar) :
    ∀ {τ : SymTy} {v : SymVal} {A_ext P_ext A_out P_out : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      InitExternDag SymState.empty τ A_ext P_ext →
      ProjOutputDag SymState.empty τ v A_out P_out S →
      ((A_out ρ).flatMap absInKeysOfEntry).map Prod.snd = ((A_ext ρ).flatMap absOutKeysOfEntry).map Prod.snd ∧
      ((P_ext ρ).flatMap absInKeysOfEntry).map Prod.snd = (nestedParamPipeSlots ρ τ v).map Prod.snd
  | _, _, _, _, _, _, _, .symbolic hnb, hpar => by
    obtain ⟨ha, hp, hn⟩ := projOutputDag_empty_of_hasBorrows_false ρ hpar hnb
    dsimp only; rw [ha, hn]; exact ⟨rfl, rfl⟩
  | τ, _, _, _, _, _, _, hext, .symbolic (σ := σ) hnb _ => by
    obtain ⟨ha, hp⟩ := initExternDag_empty_of_hasBorrows_false hext hnb ρ
    have hn := nestedParamPipeSlots_sym_eq_nil ρ σ τ τ
    dsimp only; rw [ha, hp, hn]; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .sharedStatic _, .sharedStatic _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .shared (ρ := ρ₀) _ _ _, .shared _ _ _ _ =>
    ⟨by dsimp only; by_cases h : ρ == ρ₀ <;> simp [h, absInKeysOfEntry, absOutKeysOfEntry], rfl⟩
  | _, _, _, _, _, _, _, .«mut» (ρ := ρ₀) _ _ _, .«mut» _ _ _ _ =>
    ⟨by dsimp only; by_cases h : ρ == ρ₀ <;> simp [h, absInKeysOfEntry, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?], rfl⟩
  | _, _, _, _, _, _, _, .symProj (τ := τ₀) _ _ _ hhead _, .symProj _ _ _ _ _ => by
    refine ⟨?_, ?_⟩
    · dsimp only
      by_cases h : (ρ != .erased && τ₀.containsRegion ρ) = true
      · simp only [h, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry, absOutKeysOfEntry]
        cases hg : τ₀.giveBackSlotTy? [ρ] <;> simp [hg]
      · simp [h]
    · cases τ₀ <;> simp [SymTy.isSymProjHeadDag] at hhead <;> rfl
  | _, _, _, _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) hne' hbor hshape hnoSelf _ _ _ _,
      .refMutNested _ _ _ _ _ _ _ _ => by
    refine ⟨?_, ?_⟩
    · dsimp only
      by_cases h1 : (ρ == ρ') = true <;> by_cases h2 : (ρ != .erased && τ_in.containsRegion ρ) = true
      · exfalso
        have hEq := beq_iff_eq.mp h1; subst hEq
        simp [hnoSelf] at h2
      · simp [h1, h2, absInKeysOfEntry, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, absInKeysOfEntry, absOutKeysOfEntry]
        cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp [hg]
      · simp [h1, h2]
    · dsimp only [nestedParamPipeSlots]
      by_cases h2 : (ρ != .erased && τ_in.containsRegion ρ) = true
      · have hc : (ρ != .erased && ρ' != .erased && ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne] at h2 ⊢
          refine ⟨⟨⟨⟨⟨h2.1, hne'⟩, ?_⟩, hbor⟩, hshape⟩, h2.2⟩
          intro heq; subst heq; simp [h2.2] at hnoSelf
        simp only [h2, ↓reduceIte, hc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          absInKeysOfEntry]
        cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp [hg]
      · have hcf : (ρ != .erased && ρ' != .erased && ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = false := by
          cases hne_b : (ρ != .erased) <;> cases hcr_b : τ_in.containsRegion ρ <;> simp_all
        simp [h2, hcf]
  | _, _, _, _, _, _, _, .box _ hi1, .box _ hi2 => by
    simpa [nestedParamPipeSlots] using init_mut_keys_lockstep_aux ρ hi1 hi2
  | _, _, _, _, _, _, _, .pattern _ hi1, .pattern _ hi2 => by
    simpa [nestedParamPipeSlots] using init_mut_keys_lockstep_aux ρ hi1 hi2
  | _, _, _, _, _, _, _, .sharedUnfold (ρ := ρ₀) (τ := τ₀) (ℓ := ℓ₁) _ _ hunf _ hi1 _,
      .sharedUnfold (ℓ := ℓ₂) (v_in := v_in) _ _ _ _ hi2 _ => by
    have ih := init_mut_keys_lockstep_aux ρ hi1 hi2
    refine ⟨?_, ?_⟩
    · dsimp only; simp only [List.flatMap_append, List.map_append]
      have h1 : ((if ρ == ρ₀ then [AbsProjEntry.loanShr ℓ₂ v_in] else []).flatMap absInKeysOfEntry).map Prod.snd = [] := by
        split <;> rfl
      have h2 : ((if ρ == ρ₀ then [AbsProjEntry.borrowShr ℓ₁ τ₀] else []).flatMap absOutKeysOfEntry).map Prod.snd = [] := by
        split <;> rfl
      rw [h1, h2, List.nil_append, List.nil_append]; exact ih.1
    · rw [initExternDag_pipe_nil_of_canUnfoldShared hi1 hunf ρ]; rfl
  | _, _, _, _, _, _, _, .tuple hl1, .tuple hl2 =>
    init_mut_keys_lockstep_list_aux ρ hl1 hl2
  | _, _, _, _, _, _, _, .sharedStatic _, .shared hne _ _ _
  | _, _, _, _, _, _, _, .sharedStatic _, .sharedUnfold hne _ _ _ _ _ => absurd rfl hne
  | _, _, _, _, _, _, _, .shared hne _ _, .sharedStatic _ _
  | _, _, _, _, _, _, _, .sharedUnfold hne _ _ _ _ _, .sharedStatic _ _ => absurd rfl hne
  | _, _, _, _, _, _, _, .shared _ hnb _, .sharedUnfold _ hb _ _ _ _ => by rw [hnb] at hb; cases hb
  | _, _, _, _, _, _, _, .sharedUnfold _ hb _ _ _ _, .shared _ hnb _ _ => by rw [hnb] at hb; cases hb
  | _, _, _, _, _, _, _, .«mut» _ hnb _, .refMutNested _ hb _ _ _ _ _ _ => by rw [hnb] at hb; cases hb
  | _, _, _, _, _, _, _, .refMutNested _ hb _ _ _ _ _ _, .«mut» _ hnb _ _ => by rw [hnb] at hb; cases hb
  | _, _, _, _, _, _, _, .sharedStatic _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .shared _ _ _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .sharedUnfold _ _ _ _ _ _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .«mut» _ _ _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .refMutNested _ _ _ _ _ _ _ _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .tuple _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .box _ _, .symProj _ _ _ hhead _
  | _, _, _, _, _, _, _, .pattern _ _, .symProj _ _ _ hhead _ => by simp [SymTy.isSymProjHeadDag] at hhead
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .sharedStatic _ _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .shared _ _ _ _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .sharedUnfold _ _ _ _ _ _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .«mut» _ _ _ _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .refMutNested _ _ _ _ _ _ _ _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .tuple _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .box _ _
  | _, _, _, _, _, _, _, .symProj _ _ _ hhead _, .pattern _ _ => by simp [SymTy.isSymProjHeadDag] at hhead
private theorem init_mut_keys_lockstep_list_aux (ρ : RegionVar) :
    ∀ {τs : List SymTy} {vs : List SymVal} {A_ext P_ext A_out P_out : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      InitExternDagList SymState.empty τs A_ext P_ext →
      ProjOutputDagList SymState.empty τs vs A_out P_out S →
      ((A_out ρ).flatMap absInKeysOfEntry).map Prod.snd = ((A_ext ρ).flatMap absOutKeysOfEntry).map Prod.snd ∧
      ((P_ext ρ).flatMap absInKeysOfEntry).map Prod.snd = (nestedParamPipeSlotsList ρ τs vs).map Prod.snd
  | _, _, _, _, _, _, _, .nil, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .cons hhd1 htl1 _ _, .cons hhd2 htl2 _ _ => by
    have ih1 := init_mut_keys_lockstep_aux ρ hhd1 hhd2
    have ih2 := init_mut_keys_lockstep_list_aux ρ htl1 htl2
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_append, List.map_append, ih1.1, ih2.1]
    · simp only [nestedParamPipeSlotsList, List.flatMap_append, List.map_append, ih1.2, ih2.2]
end

private theorem zip_nestedParamPipeSlotsList_eq (ρ : RegionVar) :
    ∀ {τs : List SymTy} {vs : List SymVal}, τs.length = vs.length →
      ((τs.zip vs).flatMap fun (t, v) => nestedParamPipeSlots ρ t v) = nestedParamPipeSlotsList ρ τs vs
  | [], [], _ => rfl
  | t :: ts, v :: vs, hlen => by
    simp only [List.zip_cons_cons, List.flatMap_cons, nestedParamPipeSlotsList,
      zip_nestedParamPipeSlotsList_eq ρ (Nat.succ.inj hlen)]
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen

/-- Concrete `InitSymDag` entry-key lockstep theorem (`hpairs_entry` elimination):
    for every `A ∈ initRes.state.abs`, `inKeys` and `outKeys` match `absInKeys` / `absOutKeys`
    + pipe `innerOut` wires in exact length, type, and output-key uniqueness. -/
theorem initSymDag_inOutKeys_match {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {initRes : InitSymResult}
    (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state) :
    (∀ (p : RegionVar × AbsId) (_ : p ∈ initRes.mainAbsIds),
      ∃ A_m ∈ initRes.state.abs, A_m.id = p.2 ∧
        let inKeys := A_m.entries.filterMap (inSlotKeyOfEntry? p.1)
        let outKeys := (initRes.extEntries p.1).filterMap (outSlotKeyOfEntry? p.1)
        inKeys = absInKeys A_m ∧
        outKeys = absOutKeys A_m ∧
        inKeys.length = outKeys.length ∧
        (∀ q ∈ inKeys.zip outKeys, q.1.2 = q.2.2) ∧
        (outKeys.map Prod.fst).Nodup) ∧
    (∀ (p : RegionVar × AbsId) (_ : p ∈ initRes.pipeAbsIds),
      ∃ A_p ∈ initRes.state.abs, A_p.id = p.2 ∧
        let inKeys := (initRes.extEntriesPipe p.1).filterMap (inSlotKeyOfEntry? p.1)
        let outTargets := (initRes.info.sig.inputs.zip initRes.paramVals).flatMap fun (t, v) =>
          nestedParamPipeSlots p.1 t v
        inKeys = absInKeys A_p ∧
        absOutKeys A_p = [] ∧
        inKeys.length = outTargets.length ∧
        (∀ q ∈ inKeys.zip outTargets, q.1.2 = q.2.2)) := by
  rcases initRes with ⟨info, mainPairs, pipePairs, paramVals, A_ext, P_ext, st₀⟩
  dsimp only at hinit ⊢
  cases hinit with
  | @mk A_out P_out _ extraLocals staticLoans
      hsig hdag hm_k hp_k hall_nd hext hparams hdl hds hextra hscope hst_nd =>
    have hnd_ord : info.outlivesDagOrder.Nodup := inferSigSlots?_outlivesDagOrder_nodup hsig
    have hord_complete : ∀ r ∈ info.sig.activeRegions, r ∈ info.outlivesDagOrder := fun r hr => by
      simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig
      rcases hsig with ⟨sig, _, heq⟩; subst heq; exact outlivesDagOrder_complete_of_isDag hdag r hr
    have hsh_ext := initExternDagList_entry_shapes hext
    have hsh_out := projOutputDagList_entry_shapes hparams
    refine ⟨fun (ρ, id_m) hp => ?_, fun (ρ, id_p) hp => ?_⟩
    · have hρ_ord : ρ ∈ info.outlivesDagOrder := hm_k ▸ List.mem_map_of_mem hp
      have hlk := lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp
      have hA_mem := buildDagAbsList_mem_main (mainPairs := mainPairs) (pipePairs := pipePairs)
        (pipeEntries := fun ρ => P_ext ρ ++ P_out ρ) (mainEntries := fun ρ => A_ext ρ ++ A_out ρ)
        (canEnd := false) hρ_ord
      refine ⟨_, hA_mem, by dsimp only [Option.getD]; rw [hlk], ?_⟩
      dsimp only
      have hin := absInKeys_eq_filterMap_of_init (hsh_ext.1 ρ) (hsh_out.2 ρ)
      have hout := absOutKeys_eq_filterMap_of_init (hsh_ext.1 ρ) (hsh_out.2 ρ)
      have hlock := (init_mut_keys_lockstep_list_aux ρ hext hparams).1
      have hflat_in : ((A_ext ρ ++ A_out ρ).flatMap absInKeysOfEntry).map Prod.snd =
          ((A_out ρ).flatMap absInKeysOfEntry).map Prod.snd := by
        have h1 : (A_ext ρ).flatMap absInKeysOfEntry = [] :=
          List.flatMap_eq_nil_iff.mpr fun e he => by
            rcases hsh_ext.1 ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        rw [List.flatMap_append, h1, List.nil_append]
      have hflat_out : ((A_ext ρ ++ A_out ρ).flatMap absOutKeysOfEntry).map Prod.snd =
          ((A_ext ρ).flatMap absOutKeysOfEntry).map Prod.snd := by
        have h2 : (A_out ρ).flatMap absOutKeysOfEntry = [] :=
          List.flatMap_eq_nil_iff.mpr fun e he => by
            rcases hsh_out.2 ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        rw [List.flatMap_append, h2, List.append_nil]
      have hmap_eq : ((A_ext ρ ++ A_out ρ).filterMap (inSlotKeyOfEntry? ρ)).map Prod.snd =
          ((A_ext ρ).filterMap (outSlotKeyOfEntry? ρ)).map Prod.snd := by
        have h1 : ((A_ext ρ ++ A_out ρ).filterMap (inSlotKeyOfEntry? ρ)).map Prod.snd =
            ((A_ext ρ ++ A_out ρ).flatMap absInKeysOfEntry).map Prod.snd := congrArg (List.map Prod.snd) hin
        have h2 : ((A_ext ρ).filterMap (outSlotKeyOfEntry? ρ)).map Prod.snd =
            ((A_ext ρ ++ A_out ρ).flatMap absOutKeysOfEntry).map Prod.snd := congrArg (List.map Prod.snd) hout
        rw [h1, h2, hflat_in, hflat_out, hlock]
      have hlen : ((A_ext ρ ++ A_out ρ).filterMap (inSlotKeyOfEntry? ρ)).length =
          ((A_ext ρ).filterMap (outSlotKeyOfEntry? ρ)).length := by
        have := congrArg List.length hmap_eq; simp only [List.length_map] at this; exact this
      have hty_eq : ∀ q ∈ ((A_ext ρ ++ A_out ρ).filterMap (inSlotKeyOfEntry? ρ)).zip
          ((A_ext ρ).filterMap (outSlotKeyOfEntry? ρ)), q.1.2 = q.2.2 := by
        intro q hq
        have haux : ∀ (xs ys : List (BackSlotKey × SymTy)), xs.map Prod.snd = ys.map Prod.snd →
            ∀ p ∈ xs.zip ys, p.1.2 = p.2.2 := by
          intro xs; induction xs with
          | nil => intro ys _ p hp; cases ys <;> simp at hp
          | cons x xs ih =>
            intro ys hm p hp; cases ys with
            | nil => simp at hm
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hm
              simp only [List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | htl; exact hm.1; exact ih ys hm.2 p htl
        exact haux _ _ hmap_eq q hq
      have hnd_out : (((A_ext ρ).filterMap (outSlotKeyOfEntry? ρ)).map Prod.fst).Nodup := by
        rw [hout, List.flatMap_append]
        have h2 : (A_out ρ).flatMap absOutKeysOfEntry = [] :=
          List.flatMap_eq_nil_iff.mpr fun e he => by
            rcases hsh_out.2 ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        rw [h2, List.append_nil]; exact (initExternDagList_outKeys_nodup_aux hext).1 ρ
      exact ⟨hin, hout, hlen, hty_eq, hnd_out⟩
    · have hni : ρ ∈ info.sig.nestedInnerRegions := hp_k ▸ List.mem_map_of_mem hp
      have hρ_ord : ρ ∈ info.outlivesDagOrder := hord_complete ρ (info.sig.nestedInnerRegions_subset ρ hni)
      have hlk := lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp
      refine ⟨_, buildDagAbsList_mem_pipe hρ_ord hni, by dsimp only [Option.getD]; rw [hlk], ?_⟩
      dsimp only
      have hp0 := pipeInKeys_eq_filterMap_of_init (hsh_ext.2 ρ)
      have hP_rw : P_ext ρ ++ P_out ρ = P_ext ρ := by rw [hsh_out.1 ρ, List.append_nil]
      rw [hP_rw]
      have hlock := (init_mut_keys_lockstep_list_aux ρ hext hparams).2
      have hz := zip_nestedParamPipeSlotsList_eq ρ hparams.length_eq.symm
      have hmap_eq : ((P_ext ρ).filterMap (inSlotKeyOfEntry? ρ)).map Prod.snd =
          ((info.sig.inputs.zip paramVals).flatMap fun (t, v) => nestedParamPipeSlots ρ t v).map Prod.snd := by
        rw [hp0.1, hz]; exact hlock
      have hlen : ((P_ext ρ).filterMap (inSlotKeyOfEntry? ρ)).length =
          ((info.sig.inputs.zip paramVals).flatMap fun (t, v) => nestedParamPipeSlots ρ t v).length := by
        have := congrArg List.length hmap_eq; simp only [List.length_map] at this; exact this
      have hty_eq : ∀ q ∈ ((P_ext ρ).filterMap (inSlotKeyOfEntry? ρ)).zip
          ((info.sig.inputs.zip paramVals).flatMap fun (t, v) => nestedParamPipeSlots ρ t v), q.1.2 = q.2.2 := by
        intro q hq
        have haux : ∀ (xs : List (BackSlotKey × SymTy)) (ys : List (LLBC.Loan × SymTy)),
            xs.map Prod.snd = ys.map Prod.snd → ∀ p ∈ xs.zip ys, p.1.2 = p.2.2 := by
          intro xs; induction xs with
          | nil => intro ys _ p hp; cases ys <;> simp at hp
          | cons x xs ih =>
            intro ys hm p hp; cases ys with
            | nil => simp at hm
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hm
              simp only [List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | htl; exact hm.1; exact ih ys hm.2 p htl
        exact haux _ _ hmap_eq q hq
      exact ⟨hp0.1, hp0.2, hlen, hty_eq⟩

end PureHelpers

/-! ## Section 1: `CharonExtPinInvData`, `charonExtPinHook`, & Core Step Preservation -/

section ExtPinInvariant

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

structure CharonExtPinInvData
    (sc : CharonStateCtx T GF Eff pc krate fd) (_γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan)
    (Ω : SymState) (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)) : Prop where
  mainKeysEq : initRes.mainAbsIds.map Prod.fst = initRes.info.outlivesDagOrder
  extMainEntryShapes : ∀ ρ, ∀ e ∈ initRes.extEntries ρ,
    (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ)) ∨
    (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
    (∃ σ τ, e = .projBorrows σ τ [ρ])
  extPipeEntryShapes : ∀ ρ, ∀ e ∈ initRes.extEntriesPipe ρ, ∃ σ τ R, e = .symProj σ τ R true
  extMutLoansMem : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v,
    .borrowMut ℓ v ∈ initRes.extEntries ρ → ℓ ∈ sc.ext.mutLoans
  extShrLoansMem : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ τ,
    .borrowShr ℓ τ ∈ initRes.extEntries ρ → ℓ ∈ sc.ext.shrLoans
  extShrLoansInMain : ∀ ℓ ∈ sc.ext.shrLoans,
    ∃ p ∈ initRes.mainAbsIds, ∃ τ, .borrowShr ℓ τ ∈ initRes.extEntries p.1
  extPipeSymsInMain : ∀ p ∈ initRes.pipeAbsIds, ∀ e ∈ initRes.extEntriesPipe p.1, ∀ σ,
    e.symId? = some σ → ∃ q ∈ initRes.mainAbsIds, ∃ e_m ∈ initRes.extEntries q.1, e_m.symId? = some σ
  initOutShrNotCallRet : ∀ ℓ_p ∈ initOutShrPhysLoans, ∀ pin, S₀.get? ℓ_p = some pin → pin.isCallRetHi = false
  extMutL : ∀ ℓ ∈ sc.ext.mutLoans, L ℓ = L₀ ℓ
  extShrL : ∀ ℓ ∈ sc.ext.shrLoans, L ℓ = L₀ ℓ
  staticSub : ∀ ℓ ty, initRes.state.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty ∧ L ℓ = L₀ ℓ
  extShrPin : ∀ ℓ ∈ sc.ext.shrLoans, S.get? (L₀ ℓ) = S₀.get? (L₀ ℓ) ∧ (S.get? (L₀ ℓ)).isSome = true
  extMutSlotRes : ∀ ℓ ∈ sc.ext.mutLoans, slotRes (.loan ℓ) = slotRes₀ (.loan ℓ)
  extMutUNone : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
    .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
    ovsStripPatternsCore τ = .slice e_sl → U (L₀ ℓ) = none
  extProjSlotRes : ∀ p ∈ initResExtProjKeys initRes,
    ExtProjKeyFixed initRes p → slotRes (.proj p.1 p.2) = slotRes₀ (.proj p.1 p.2)
  initMainAlive : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω.abs,
    A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
    (∀ e ∈ initRes.extEntries p.1, InitExtEntryAlive p.1 A.entries e)
  initPipeAlive : ∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ Ω.abs,
    A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
    (∀ e ∈ initRes.extEntriesPipe p.1, absInKeysOfEntry e ≠ [] → e ∈ A.entries)
  nonEndOnlyInit : ∀ A ∈ Ω.abs, A.canEnd = false → A.id ∈ initResAbsIds initRes
  nonEndAbsUnique : ∀ A ∈ Ω.abs, A.canEnd = false → Ω.UniqueAbsAt A.id
  noInitEdges : ∀ e ∈ edges,
    e.prodId ∉ initResAbsIds initRes ∧ e.consId ∉ initResAbsIds initRes
  noInitEdgeRes : ∀ p c m,
    (p ∈ initResAbsIds initRes ∨ c ∈ initResAbsIds initRes) →
    ectx.edgeRes p c m ⊣⊢@{IProp GF} iprop(emp)
  extShrRetiredPin : ∀ r ∈ extShrRetired, S.get? r.2.1 = some r.2.2.2
  initShrReqsEmpty : ∀ aid ∈ initResAbsIds initRes, shrReqs aid = []
  initExtShrFracOne : ∀ p ∈ initRes.mainAbsIds, ∀ ℓ τ,
    .borrowShr ℓ τ ∈ initRes.extEntries p.1 →
    ∃ A ∈ Ω.abs, A.id = p.2 ∧ (.borrowShr ℓ τ, .shr 1) ∈ A.entries.zip (F_abs A.id)
  initOutShrAliveOrRetired : ∀ ℓ_p ∈ initOutShrPhysLoans,
    (∃ ℓ_now snap A, A ∈ Ω.abs ∧ A.id ∈ initResAbsIds initRes ∧
      .loanShr ℓ_now snap ∈ A.entries ∧ L ℓ_now = ℓ_p ∧
      S.get? ℓ_p = S₀.get? ℓ_p ∧ (S.get? ℓ_p).isSome = true) ∨
    (∃ r ∈ extShrRetired, r.2.1 = ℓ_p ∧
      (r.2.2.2.isScaledHi = true → r.2.2.1 = 1) ∧ S.get? ℓ_p = S₀.get? ℓ_p)
  noExtProjLoans : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ ty R,
    (e = .projLoans σ ty R ∨ ∃ b, A.canEnd = true ∧ e = .symProj σ ty R b) →
    σ ∉ initResExtProjSyms initRes

def charonExtPinHook
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) : CharonExtPinHook T GF sc :=
  CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans

abbrev CharonFnExtPinInv
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) : Prop :=
  CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
    Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired

namespace CharonExtPinInvData

variable {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
  {initRes : InitSymResult} {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
  {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}

theorem uniqueAbsAt_of_mem_initRes {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {aid : AbsId} (hm : aid ∈ initResAbsIds initRes) :
    ∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false ∧ Ω.UniqueAbsAt aid := by
  simp only [initResAbsIds, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨A₀, hA₀, hid₀, hc₀, _⟩ := hpin.initMainAlive p hp
    exact ⟨A₀, hA₀, hid₀, hc₀, hid₀ ▸ hpin.nonEndAbsUnique A₀ hA₀ hc₀⟩
  · obtain ⟨A₀, hA₀, hid₀, hc₀, _⟩ := hpin.initPipeAlive p hp
    exact ⟨A₀, hA₀, hid₀, hc₀, hid₀ ▸ hpin.nonEndAbsUnique A₀ hA₀ hc₀⟩

theorem canEnd_false_of_mem_initRes {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hm : A.id ∈ initResAbsIds initRes) :
    A.canEnd = false := by
  obtain ⟨A₀, hA₀, hid₀, hc₀, huniq⟩ := hpin.uniqueAbsAt_of_mem_initRes hm
  exact (fn_abs_eq_of_uniqueAbsAt huniq hA rfl hA₀ hid₀) ▸ hc₀

theorem not_mem_initRes_of_canEnd_self {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hcan : A.canEnd = true) :
    A.id ∉ initResAbsIds initRes := fun hm => by
  have hc₀ := hpin.canEnd_false_of_mem_initRes hA hm
  rw [hcan] at hc₀; cases hc₀

theorem not_mem_initRes_of_canEnd {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (_hnd : (Ω.abs.map RegionAbs.id).Nodup)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hcan : A.canEnd = true) :
    A.id ∉ initResAbsIds initRes :=
  hpin.not_mem_initRes_of_canEnd_self hA hcan

theorem not_mem_initRes_of_fresh {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {aid : AbsId} (hf : Ω.AbsIdFresh aid) :
    aid ∉ initResAbsIds initRes := fun hm => by
  obtain ⟨A₀, hA₀, hid₀, _⟩ := hpin.uniqueAbsAt_of_mem_initRes hm
  exact hf ⟨A₀, hA₀, hid₀⟩

theorem exists_live_extProjSym {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {σ : SymId} (hm : σ ∈ initResExtProjSyms initRes) :
    ∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ e ∈ B.entries, e.symId? = some σ ∧ e.containsSym σ = true := by
  dsimp only [initResExtProjSyms] at hm; rcases List.mem_append.mp hm with hm_m | hm_p
  · rw [List.mem_flatMap] at hm_m; rcases hm_m with ⟨p, hp, hfm⟩
    rw [List.mem_filterMap] at hfm; rcases hfm with ⟨e₀, he₀, hsym⟩
    obtain ⟨B, hB, _, hc, _, hsub⟩ := hpin.initMainAlive p hp
    exact ⟨B, hB, hc, (hsub e₀ he₀).exists_mem_symId? hsym⟩
  · rw [List.mem_flatMap] at hm_p; rcases hm_p with ⟨p, hp, hfm⟩
    rw [List.mem_filterMap] at hfm; rcases hfm with ⟨e₀, he₀, hsym⟩
    obtain ⟨q, hq, e_m, he_m, hsym_m⟩ := hpin.extPipeSymsInMain p hp e₀ he₀ σ hsym
    obtain ⟨B, hB, _, hc, _, hsub⟩ := hpin.initMainAlive q hq
    exact ⟨B, hB, hc, (hsub e_m he_m).exists_mem_symId? hsym_m⟩

theorem not_mem_extProjSyms_of_fresh {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {σ : SymId} (hf : Ω.SymFresh σ) :
    σ ∉ initResExtProjSyms initRes := fun hm => by
  obtain ⟨B, hB, _, e, he, _, hcs⟩ := hpin.exists_live_extProjSym hm
  exact hf (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hcs⟩⟩))

theorem active_of_extProjKeyFixed {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {p : SymId × RegionVar} (hf : ExtProjKeyFixed initRes p) :
    ∃ B ∈ Ω.abs, B.canEnd = false ∧ (.proj p.1 p.2) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst := by
  rcases hf with ⟨q, hq, e, he, hmem⟩ | ⟨q, hq, τ₀, he, hmem, hnt, hna⟩
  · obtain ⟨B, hB, _, hc, _, hsub⟩ := hpin.initPipeAlive q hq
    have hne : absInKeysOfEntry e ≠ [] := fun hnil => by rw [hnil] at hmem; cases hmem
    obtain ⟨⟨k, τ_s⟩, hke, hfst⟩ := List.mem_map.mp hmem
    dsimp only at hfst; subst hfst
    exact ⟨B, hB, hc, List.mem_map.mpr ⟨(.proj p.1 p.2, τ_s),
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hsub e he hne, hke⟩), rfl⟩⟩
  · obtain ⟨B, hB, _, hc, _, hsub⟩ := hpin.initMainAlive q hq
    have heB := (hsub _ he).mem_of_nonAdtTuple hnt hna
    obtain ⟨⟨k, τ_s⟩, hke, hfst⟩ := List.mem_map.mp hmem
    dsimp only at hfst; subst hfst
    exact ⟨B, hB, hc, List.mem_map.mpr ⟨(.proj p.1 p.2, τ_s),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, heB, hke⟩), rfl⟩⟩

theorem step_core
    {Ω₁ Ω₂ : SymState} {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    {sr₁ sr₂ : SlotResMap sc.ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat}
    {edges₁ edges₂ : List (HandoffEdge sc.ctx GF)} {ectx₁ ectx₂ : EdgeResCtx sc.ctx GF}
    {F₁ F₂ : AbsId → List AbsEntryFrac} {req₁ req₂ : AbsId → List (LLBC.Loan × Qp)}
    {ret₁ ret₂ : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₁ L₁ S₁ sr₁ U₁ edges₁ ectx₁ F₁ req₁ ret₁)
    (hL_mut : ∀ ℓ ∈ sc.ext.mutLoans, L₂ ℓ = L₁ ℓ)
    (hL_shr : ∀ ℓ ∈ sc.ext.shrLoans, L₂ ℓ = L₁ ℓ)
    (hstat : ∀ ℓ ty, initRes.state.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty ∧ L₂ ℓ = L₀ ℓ)
    (hS_ext : ∀ ℓ ∈ sc.ext.shrLoans, S₂.get? (L₀ ℓ) = S₁.get? (L₀ ℓ))
    (hsr_loan : ∀ ℓ ∈ sc.ext.mutLoans, sr₂ (.loan ℓ) = sr₁ (.loan ℓ))
    (hU_ext : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
      .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
      ovsStripPatternsCore τ = .slice e_sl → U₂ (L₀ ℓ) = none)
    (hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      sr₂ (.proj p.1 p.2) = sr₁ (.proj p.1 p.2))
    (hmain : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω₂.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
      (∀ e ∈ initRes.extEntries p.1, InitExtEntryAlive p.1 A.entries e))
    (hpipe : ∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ Ω₂.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
      (∀ e ∈ initRes.extEntriesPipe p.1, absInKeysOfEntry e ≠ [] → e ∈ A.entries))
    (hnonEnd : ∀ A ∈ Ω₂.abs, A.canEnd = false → A.id ∈ initResAbsIds initRes)
    (hnonEndUniq : ∀ A ∈ Ω₂.abs, A.canEnd = false → Ω₂.UniqueAbsAt A.id)
    (hnoEdges : ∀ e ∈ edges₂, e.prodId ∉ initResAbsIds initRes ∧ e.consId ∉ initResAbsIds initRes)
    (hnoEdgeRes : ∀ p c m, (p ∈ initResAbsIds initRes ∨ c ∈ initResAbsIds initRes) →
      ectx₂.edgeRes p c m ⊣⊢@{IProp GF} ectx₁.edgeRes p c m)
    (hretPin : ∀ r ∈ ret₂, S₂.get? r.2.1 = some r.2.2.2)
    (hreq_empty : ∀ aid ∈ initResAbsIds initRes, req₂ aid = [])
    (hshr_frac1 : ∀ p ∈ initRes.mainAbsIds, ∀ ℓ τ, .borrowShr ℓ τ ∈ initRes.extEntries p.1 →
      ∃ A ∈ Ω₂.abs, A.id = p.2 ∧ (.borrowShr ℓ τ, .shr 1) ∈ A.entries.zip (F₂ A.id))
    (hinitOut : ∀ ℓ_p ∈ initOutShrPhysLoans,
      (∃ ℓ_now snap A, A ∈ Ω₂.abs ∧ A.id ∈ initResAbsIds initRes ∧
        .loanShr ℓ_now snap ∈ A.entries ∧ L₂ ℓ_now = ℓ_p ∧
        S₂.get? ℓ_p = S₀.get? ℓ_p ∧ (S₂.get? ℓ_p).isSome = true) ∨
      (∃ r ∈ ret₂, r.2.1 = ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1) ∧ S₂.get? ℓ_p = S₀.get? ℓ_p))
    (hnoProj : ∀ A ∈ Ω₂.abs, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, A.canEnd = true ∧ e = .symProj σ ty R b) → σ ∉ initResExtProjSyms initRes) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₂ L₂ S₂ sr₂ U₂ edges₂ ectx₂ F₂ req₂ ret₂ :=
  { mainKeysEq := hpin.mainKeysEq
    extMainEntryShapes := hpin.extMainEntryShapes
    extPipeEntryShapes := hpin.extPipeEntryShapes
    extMutLoansMem := hpin.extMutLoansMem
    extShrLoansMem := hpin.extShrLoansMem
    extShrLoansInMain := hpin.extShrLoansInMain
    extPipeSymsInMain := hpin.extPipeSymsInMain
    initOutShrNotCallRet := hpin.initOutShrNotCallRet
    extMutL := fun ℓ hm => (hL_mut ℓ hm).trans (hpin.extMutL ℓ hm)
    extShrL := fun ℓ hm => (hL_shr ℓ hm).trans (hpin.extShrL ℓ hm)
    staticSub := hstat
    extShrPin := fun ℓ hm => ⟨(hS_ext ℓ hm).trans (hpin.extShrPin ℓ hm).1, by rw [hS_ext ℓ hm]; exact (hpin.extShrPin ℓ hm).2⟩
    extMutSlotRes := fun ℓ hm => (hsr_loan ℓ hm).trans (hpin.extMutSlotRes ℓ hm)
    extMutUNone := hU_ext
    extProjSlotRes := fun p hp hf => (hsr_proj p hp hf).trans (hpin.extProjSlotRes p hp hf)
    initMainAlive := hmain, initPipeAlive := hpipe
    nonEndOnlyInit := hnonEnd, nonEndAbsUnique := hnonEndUniq
    noInitEdges := hnoEdges
    noInitEdgeRes := fun p c m h => (hnoEdgeRes p c m h).trans (hpin.noInitEdgeRes p c m h)
    extShrRetiredPin := hretPin
    initShrReqsEmpty := hreq_empty, initExtShrFracOne := hshr_frac1
    initOutShrAliveOrRetired := hinitOut, noExtProjLoans := hnoProj }

theorem of_loc_anon_update
    {Ω₁ Ω₂ : SymState} {L S slotRes U edges ectx F₁ F₂ shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₁ L S slotRes U edges ectx F₁ shrReqs extRet)
    (habs : Ω₂.abs = Ω₁.abs)
    (hstat : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty)
    (hF : ∀ aid ∈ initResAbsIds initRes, F₂ aid = F₁ aid) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₂ L S slotRes U edges ectx F₂ shrReqs extRet :=
  hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty hst => let ⟨hg, hLℓ⟩ := hpin.staticSub ℓ ty hst; ⟨hstat ℓ ty hg, hLℓ⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => habs ▸ hpin.initMainAlive p hp) (fun p hp => habs ▸ hpin.initPipeAlive p hp)
    (fun A hA => hpin.nonEndOnlyInit A (habs ▸ hA))
    (fun A hA hc => (fn_uniqueAbsAt_of_map_id_eq (congrArg (List.map RegionAbs.id) habs)).mpr
      (hpin.nonEndAbsUnique A (habs ▸ hA) hc))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ τ he => let ⟨A, hA, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      have hi : A.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      ⟨A, habs ▸ hA, hid, (hF A.id hi) ▸ hz⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, A, hA, rest⟩ => ⟨ℓ_now, snap, A, habs ▸ hA, rest⟩) id)
    (fun A hA => hpin.noExtProjLoans A (habs ▸ hA))

theorem of_expr_step
    {Ω₁ Ω₂ : SymState} {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    {sr₁ sr₂ : SlotResMap sc.ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat}
    {edges ectx₁ ectx₂ F₁ F₂ req₁ req₂ extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₁ L₁ S₁ sr₁ U₁ edges ectx₁ F₁ req₁ extRet)
    (habs_id : Ω₂.abs.map RegionAbs.id = Ω₁.abs.map RegionAbs.id)
    (habs_fwd_main : ∀ A ∈ Ω₁.abs, A.canEnd = false → ∃ A' ∈ Ω₂.abs,
      A'.id = A.id ∧ A'.canEnd = false ∧ A'.regions = A.regions ∧
      (∀ e ∈ A.entries, (∀ σ τ R, e ≠ .projLoans σ τ R ∧ e ≠ .symProj σ τ R true) → e ∈ A'.entries))
    (habs_fwd_pipe : ∀ p ∈ initRes.pipeAbsIds, ∃ A' ∈ Ω₂.abs,
      A'.id = p.2 ∧ A'.canEnd = false ∧ p.1 ∈ A'.regions ∧
      (∀ e ∈ initRes.extEntriesPipe p.1, absInKeysOfEntry e ≠ [] → e ∈ A'.entries))
    (habs_back : ∀ A' ∈ Ω₂.abs, ∃ A ∈ Ω₁.abs,
      A'.id = A.id ∧ A'.canEnd = A.canEnd ∧
      (∀ e ∈ A'.entries, ∀ σ ty R,
        (e = .projLoans σ ty R ∨ ∃ b, A'.canEnd = true ∧ e = .symProj σ ty R b) →
        e ∈ A.entries ∨ σ ∉ initResExtProjSyms initRes))
    (hstat : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty ∧ L₂ ℓ = L₁ ℓ)
    (hL : ∀ ℓ, (ℓ ∈ sc.ext.shrLoans ∨ ℓ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω₁.abs, A.containsLoan ℓ = true) → L₂ ℓ = L₁ ℓ)
    (hS : ∀ ℓp, (S₁.get? ℓp).isSome = true → S₂.get? ℓp = S₁.get? ℓp)
    (hsr_loan : ∀ ℓ ∈ sc.ext.mutLoans, sr₂ (.loan ℓ) = sr₁ (.loan ℓ))
    (hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      sr₂ (.proj p.1 p.2) = sr₁ (.proj p.1 p.2))
    (hU : ∀ ℓ ∈ sc.ext.mutLoans, U₁ (L₀ ℓ) = none → U₂ (L₀ ℓ) = none)
    (hedRes : ectx₂.edgeRes = ectx₁.edgeRes)
    (hF_shr : ∀ B' ∈ Ω₂.abs, ∀ B ∈ Ω₁.abs, B'.id = B.id → B'.canEnd = false →
      ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F₁ B.id) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ B'.entries.zip (F₂ B'.id))
    (hreq : ∀ aid ∈ initResAbsIds initRes, req₂ aid = req₁ aid) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₂ L₂ S₂ sr₂ U₂ edges ectx₂ F₂ req₂ extRet :=
  hpin.step_core
    (fun ℓ hm => hL ℓ (Or.inr (Or.inl hm)))
    (fun ℓ hm => hL ℓ (Or.inl hm))
    (fun ℓ ty hst => let ⟨hg, hL₁⟩ := hpin.staticSub ℓ ty hst
      let ⟨hg₂, hL₂⟩ := hstat ℓ ty hg; ⟨hg₂, hL₂.trans hL₁⟩)
    (fun ℓ hm => hS (L₀ ℓ) (hpin.extShrPin ℓ hm).2)
    hsr_loan
    (fun ρ hρ ℓ v τ e_sl he hpt hsl =>
      hU ℓ (hpin.extMutLoansMem ρ hρ ℓ v he) (hpin.extMutUNone ρ hρ ℓ v τ e_sl he hpt hsl))
    hsr_proj
    (fun p hp => by
      obtain ⟨A, hA, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
      obtain ⟨A', hA', hid', hc', hr', hsub'⟩ := habs_fwd_main A hA hc
      refine ⟨A', hA', hid'.trans hid, hc', hr' ▸ hr, fun e he => ?_⟩
      rcases hsub e he with heA | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, heA⟩
      · rcases hpin.extMainEntryShapes p.1 e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact Or.inl (hsub' _ heA fun _ _ _ => ⟨by simp, by simp⟩)
        · exact Or.inl (hsub' _ heA fun _ _ _ => ⟨by simp, by simp⟩)
        · exact Or.inl (hsub' _ heA fun _ _ _ => ⟨by simp, by simp⟩)
      · exact Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hsub' _ heA fun _ _ _ => ⟨by simp, by simp⟩⟩)
    habs_fwd_pipe
    (fun A' hA' hc' => let ⟨A, hA, hid, hc, _⟩ := habs_back A' hA'
      hid ▸ hpin.nonEndOnlyInit A hA (hc.symm.trans hc'))
    (fun A' hA' hc' => let ⟨A, hA, hid, hc, _⟩ := habs_back A' hA'
      (fn_uniqueAbsAt_of_map_id_eq habs_id).mpr (hid ▸ hpin.nonEndAbsUnique A hA (hc.symm.trans hc')))
    hpin.noInitEdges (fun _ _ _ _ => by rw [hedRes]; exact .rfl)
    (fun r hr => let h1 := hpin.extShrRetiredPin r hr
      (hS r.2.1 (Option.isSome_iff_exists.mpr ⟨_, h1⟩)).trans h1)
    (fun aid ha => (hreq aid ha).trans (hpin.initShrReqsEmpty aid ha))
    (fun p hp ℓ τ he => by
      obtain ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      have hi : B.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      have hcB := hpin.canEnd_false_of_mem_initRes hB hi
      obtain ⟨B', hB', hid', hc', _⟩ := habs_fwd_main B hB hcB
      exact ⟨B', hB', hid'.trans hid, hF_shr B' hB' B hB hid' hc' ℓ τ (.shr 1) hz⟩)
    (fun ℓ_p hm => by
      rcases hpin.initOutShrAliveOrRetired ℓ_p hm with
        ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, hSome⟩ | ⟨r, hr, hrp, hq1, hSp⟩
      · have hcA := hpin.canEnd_false_of_mem_initRes hA hid
        obtain ⟨A', hA', hid', _, _, hsub'⟩ := habs_fwd_main A hA hcA
        have hcl : A.containsLoan ℓ_now = true :=
          List.any_eq_true.mpr ⟨.loanShr ℓ_now snap, he, by simp [AbsProjEntry.containsLoan]⟩
        have hS_eq := hS ℓ_p hSome
        exact Or.inl ⟨ℓ_now, snap, A', hA', hid'.symm ▸ hid,
          hsub' _ he (fun _ _ _ => ⟨by simp, by simp⟩),
          (hL ℓ_now (Or.inr (Or.inr ⟨A, hA, hcl⟩))).trans hLp, hS_eq.trans hSp, hS_eq ▸ hSome⟩
      · have h1 := hpin.extShrRetiredPin r hr
        have hS_eq := hS ℓ_p (hrp ▸ Option.isSome_iff_exists.mpr ⟨_, h1⟩)
        exact Or.inr ⟨r, hr, hrp, hq1, hS_eq.trans hSp⟩)
    (fun A' hA' e' he' σ ty R hor => by
      obtain ⟨A, hA, _, hc, hback_e⟩ := habs_back A' hA'
      rcases hback_e e' he' σ ty R hor with heA | hnot
      · exact hpin.noExtProjLoans A hA e' heA σ ty R
          (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩)
      · exact hnot)

theorem of_substLoan_evac
    {Ω : SymState} {L L' : LLBC.Loan → LLBC.Loan} {S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hL : ∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
      (∃ x ∈ extRet, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = L ℓ) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L' S slotRes U edges ectx F_abs shrReqs extRet :=
  hpin.step_core
    (fun ℓ hm => hL ℓ (Or.inr (Or.inl (List.mem_append_left _ hm))))
    (fun ℓ hm => hL ℓ (Or.inr (Or.inl (List.mem_append_right _ hm))))
    (fun ℓ ty hst => let ⟨hg, hLℓ⟩ := hpin.staticSub ℓ ty hst
      have hm : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
        (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, hg⟩))))
      ⟨hg, (hL ℓ (Or.inl hm)).trans hLℓ⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    hpin.initMainAlive hpin.initPipeAlive hpin.nonEndOnlyInit hpin.nonEndAbsUnique
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    hpin.initExtShrFracOne
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, hSome⟩ =>
        have hmem : ℓ_now ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ_now).mpr
          (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ_now snap, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        ⟨ℓ_now, snap, A, hA, hid, he, (hL ℓ_now (Or.inl hmem)).trans hLp, hSp, hSome⟩) id)
    hpin.noExtProjLoans

theorem of_substLoan
    {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan} {L : LLBC.Loan → LLBC.Loan}
    {S slotRes slotRes' U edges ectx ectx' F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old)
    (_hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hsr_loan : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (if ℓ == ℓ_old then ℓ_new else ℓ)) = slotRes (.loan ℓ))
    (hsr_proj : ∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r))
    (hedRes : ectx'.edgeRes = ectx.edgeRes) :
    let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then L ℓ_old else L ℓ
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω.substLoan ℓ_new ℓ_old) L' S slotRes' U edges ectx' F_abs' shrReqs' extRet := by
  intro L' F_abs' shrReqs'
  have hnot_mut_new : ℓ_new ∉ sc.ext.mutLoans := hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfresh
  have hnot_shr_new : ℓ_new ∉ sc.ext.shrLoans := fun hm => by
    obtain ⟨A, hA, _, hbs⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ_new hm
    exact hfresh (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hbs⟩)))
  have hnot_mut_old : ℓ_old ∉ sc.ext.mutLoans := fun hm => by
    rcases hvalid with ⟨hlm, _, _, _⟩ | ⟨_, _, hnbm⟩
    · exact hwf.countingWF.mutCons.extDisjMut ℓ_old hm hlm
    · have hc := hwf.countingWF.mutCons.extLoan_unique_borrow hm
      exact hnbm ((mem_allMutBorrows_iff_containsBorrowMut Ω ℓ_old).mp (List.count_pos_iff.mp (by omega)))
  have hnot_shr_old : ℓ_old ∉ sc.ext.shrLoans := fun hm => by
    obtain ⟨A, hA, _, hbs⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ_old hm
    rcases hvalid with ⟨_, _, _, hnbs⟩ | ⟨hls, _, _⟩
    · exact hnbs (Or.inr (Or.inr ⟨A, hA, hbs⟩))
    · exact hwf.countingWF.shrBacked.extShrDisjShr ℓ_old hm hls
  have hext_main_eq : ∀ p ∈ initRes.mainAbsIds, ∀ e ∈ initRes.extEntries p.1, e.substLoan ℓ_new ℓ_old = e := fun p hp e he => by
    have hp_ord : p.1 ∈ initRes.info.outlivesDagOrder := hpin.mainKeysEq ▸ List.mem_map_of_mem hp
    rcases hpin.extMainEntryShapes p.1 e he with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩ | ⟨σ, τ, rfl⟩
    · have hne : ℓ ≠ ℓ_old := fun h => hnot_mut_old (h ▸ hpin.extMutLoansMem p.1 hp_ord ℓ (.ignored τ) he)
      simp [AbsProjEntry.substLoan, SymVal.substLoan, beq_false_of_ne hne]
    · have hne : ℓ ≠ ℓ_old := fun h => hnot_shr_old (h ▸ hpin.extShrLoansMem p.1 hp_ord ℓ τ he)
      simp [AbsProjEntry.substLoan, beq_false_of_ne hne]
    · rfl
  have hext_pipe_eq : ∀ p ∈ initRes.pipeAbsIds, ∀ e ∈ initRes.extEntriesPipe p.1, e.substLoan ℓ_new ℓ_old = e := fun p _ e he => by
    obtain ⟨_, _, _, rfl⟩ := hpin.extPipeEntryShapes p.1 e he; rfl
  refine hpin.step_core
    (fun ℓ hm => by
      have hne : ℓ ≠ ℓ_new := fun h => hnot_mut_new (h ▸ hm)
      dsimp only [L']; rw [beq_false_of_ne hne]; rfl)
    (fun ℓ hm => by
      have hne : ℓ ≠ ℓ_new := fun h => hnot_shr_new (h ▸ hm)
      dsimp only [L']; rw [beq_false_of_ne hne]; rfl)
    (fun ℓ ty hst => by
      obtain ⟨hget, hLℓ⟩ := hpin.staticSub ℓ ty hst
      have hne : ℓ ≠ ℓ_new := fun h => hfresh (Or.inr (Or.inr (Or.inl (by simp [← h, hget]))))
      exact ⟨by simpa [SymState.substLoan, SymState.getStaticLoan?] using hget,
        by dsimp only [L']; rw [beq_false_of_ne hne]; exact hLℓ⟩)
    (fun _ _ => rfl)
    (fun ℓ hm => by
      have hne_new : ℓ ≠ ℓ_new := fun h => hnot_mut_new (h ▸ hm)
      have hne_old : ℓ ≠ ℓ_old := fun h => hnot_mut_old (h ▸ hm)
      have h1 := hsr_loan ℓ hne_new
      rwa [beq_false_of_ne hne_old] at h1)
    hpin.extMutUNone (fun p _ _ => hsr_proj p.1 p.2)
    (fun p hp => let ⟨A, hA, hid, hcan, hreg, hsub⟩ := hpin.initMainAlive p hp
      ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, hcan, hreg, fun e he => by
        rcases hsub e he with heA | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, heA⟩
        · exact Or.inl (hext_main_eq p hp e he ▸ List.mem_map_of_mem heA)
        · exact Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, List.mem_map.mpr ⟨.projBorrows σ τ' R', heA, rfl⟩⟩⟩)
    (fun p hp => let ⟨A, hA, hid, hcan, hreg, hsub⟩ := hpin.initPipeAlive p hp
      ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, hcan, hreg,
        fun e he hne => hext_pipe_eq p hp e he ▸ List.mem_map_of_mem (hsub e he hne)⟩)
    (fun A' hA' hc => by simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; exact hpin.nonEndOnlyInit A hA hc)
    (fun A' hA' hc => by
      simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      have hmap : (Ω.substLoan ℓ_new ℓ_old).abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
        dsimp only [SymState.substLoan]; rw [List.map_map]; rfl
      exact (fn_uniqueAbsAt_of_map_id_eq hmap).mpr (hpin.nonEndAbsUnique A hA hc))
    hpin.noInitEdges (fun p c m _ => by rw [hedRes]; exact .rfl)
    hpin.extShrRetiredPin
    (fun aid ha => by dsimp only [shrReqs']; rw [hpin.initShrReqsEmpty aid ha]; rfl)
    (fun p hp ℓ τ he => by
      obtain ⟨A, hA, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      refine ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, ?_⟩
      have hz_map : ∀ (xs : List AbsProjEntry) (ys : List AbsEntryFrac) {x y}, (x, y) ∈ xs.zip ys →
          (x.substLoan ℓ_new ℓ_old, y.substLoan ℓ_new ℓ_old) ∈
            (xs.map (·.substLoan ℓ_new ℓ_old)).zip (ys.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) := by
        intro xs; induction xs with | nil => intro _ _ _ h; cases h | cons x0 xs ih =>
          intro ys x y h; cases ys with | nil => cases h | cons y0 ys =>
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
            rcases h with heq | htl
            · cases heq; exact Or.inl rfl
            · exact Or.inr (ih ys htl)
      have hz' := hz_map A.entries (F_abs A.id) hz
      rwa [hext_main_eq p hp (.borrowShr ℓ τ) he] at hz')
    (fun ℓ_p hm => by
      rcases hpin.initOutShrAliveOrRetired ℓ_p hm with
        ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, hSome⟩ | h23
      · have hne : ℓ_now ≠ ℓ_new := fun h =>
          hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ_now snap, he, by simp [AbsProjEntry.containsLoan, h]⟩⟩)))
        refine Or.inl ⟨if ℓ_now == ℓ_old then ℓ_new else ℓ_now, snap.substLoan ℓ_new ℓ_old,
          A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid,
          List.mem_map.mpr ⟨.loanShr ℓ_now snap, he, rfl⟩, ?_, hSp, hSome⟩
        dsimp only [L']; by_cases ho : ℓ_now = ℓ_old
        · subst ho; simp [hLp]
        · simp [beq_false_of_ne ho, beq_false_of_ne hne, hLp]
      · exact Or.inr h23)
    (fun A' hA' e' he' σ ty R hor => by
      simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      rcases hor with h | ⟨b_val, hcan, h⟩
      · cases e <;> simp [AbsProjEntry.substLoan] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact hpin.noExtProjLoans A hA _ he _ _ _ (Or.inl rfl)
      · cases e <;> simp [AbsProjEntry.substLoan] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hpin.noExtProjLoans A hA _ he _ _ _ (Or.inr ⟨_, hcan, rfl⟩))

theorem of_substSymB
    {Ω : SymState} {σ_new σ_old : SymId}
    {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hfresh : Ω.SymFresh σ_new) (hvalid : Ω.ValidSubstSymB σ_old) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω.substSymB σ_new σ_old) L S (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
      U edges ectx F_abs shrReqs extRet := by
  have hnot_fresh : σ_new ∉ initResExtProjSyms initRes := hpin.not_mem_extProjSyms_of_fresh hfresh
  have hext_main_eq : ∀ p ∈ initRes.mainAbsIds, ∀ e ∈ initRes.extEntries p.1,
      e.substSymB σ_new σ_old = e ∧ ∀ σ τ₀, e = .projBorrows σ τ₀ [p.1] → σ ≠ σ_old := fun p hp e he => by
    obtain ⟨A, hA, _, hcan, _, hsub⟩ := hpin.initMainAlive p hp
    rcases hpin.extMainEntryShapes p.1 e he with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩ | ⟨σ, τ, rfl⟩
    · exact ⟨by simp [AbsProjEntry.substSymB, SymVal.substSymB], fun _ _ h => by cases h⟩
    · exact ⟨rfl, fun _ _ h => by cases h⟩
    · have hne : σ ≠ σ_old := by
        rcases hsub _ he with heA | ⟨σ', _, τ', R', heq, _, _, heA⟩
        · exact hvalid A hA hcan _ heA
        · cases heq; exact hvalid A hA hcan (.projBorrows σ τ' R') heA
      exact ⟨by simp [AbsProjEntry.substSymB, beq_false_of_ne hne], fun _ _ h => by cases h; exact hne⟩
  have hext_pipe_eq : ∀ p ∈ initRes.pipeAbsIds, ∀ e ∈ initRes.extEntriesPipe p.1,
      absInKeysOfEntry e ≠ [] → e.substSymB σ_new σ_old = e := fun p hp e he hne_k => by
    obtain ⟨A, hA, _, hcan, _, hsub⟩ := hpin.initPipeAlive p hp
    obtain ⟨σ, τ, R, rfl⟩ := hpin.extPipeEntryShapes p.1 e he
    have hne : σ ≠ σ_old := hvalid A hA hcan _ (hsub _ he hne_k)
    simp [AbsProjEntry.substSymB, beq_false_of_ne hne]
  refine hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty' hst => by simpa [SymState.substSymB, SymState.getStaticLoan?] using hpin.staticSub ℓ ty' hst)
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone
    (fun p hp _ => by
      rcases p with ⟨σ, r⟩
      have hne_new : σ ≠ σ_new := fun heq => hnot_fresh (heq ▸ initResExtProjKeys_fst_mem_syms hp)
      have hne_old : σ ≠ σ_old := ext_proj_ne_of_validSubstSymB hpin.initMainAlive hpin.initPipeAlive
        hpin.extPipeEntryShapes hvalid hp
      funext τ_s a_s; change slotRes (BackSlotKey.swapSym σ_new σ_old (.proj σ r)) τ_s a_s = _
      simp [BackSlotKey.swapSym, beq_false_of_ne hne_new, beq_false_of_ne hne_old])
    (fun p hp => let ⟨A, hA, hid, hcan, hreg, hsub⟩ := hpin.initMainAlive p hp
      ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid, hcan, hreg, fun e he => by
        rcases hsub e he with heA | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, heA⟩
        · exact Or.inl ((hext_main_eq p hp e he).1 ▸ List.mem_map_of_mem heA)
        · have hne := (hext_main_eq p hp _ he).2 σ τ₀ rfl
          refine Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, List.mem_map.mpr ⟨.projBorrows σ τ' R', heA, ?_⟩⟩
          simp [AbsProjEntry.substSymB, beq_false_of_ne hne]⟩)
    (fun p hp => let ⟨A, hA, hid, hcan, hreg, hsub⟩ := hpin.initPipeAlive p hp
      ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid, hcan, hreg,
        fun e he hne => hext_pipe_eq p hp e he hne ▸ List.mem_map_of_mem (hsub e he hne)⟩)
    (fun A' hA' hc => by simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; exact hpin.nonEndOnlyInit A hA hc)
    (fun A' hA' hc => by
      simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      have hmap : (Ω.substSymB σ_new σ_old).abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
        dsimp only [SymState.substSymB]; rw [List.map_map]; rfl
      exact (fn_uniqueAbsAt_of_map_id_eq hmap).mpr (hpin.nonEndAbsUnique A hA hc))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ τ he => by
      obtain ⟨A, hA, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      refine ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid, ?_⟩
      have hz_map : ∀ (xs : List AbsProjEntry) (ys : List AbsEntryFrac) {x y}, (x, y) ∈ xs.zip ys →
          (x.substSymB σ_new σ_old, y) ∈ (xs.map (·.substSymB σ_new σ_old)).zip ys := by
        intro xs; induction xs with | nil => intro _ _ _ h; cases h | cons x0 xs ih =>
          intro ys x y h; cases ys with | nil => cases h | cons y0 ys =>
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
            rcases h with heq | htl
            · cases heq; exact Or.inl rfl
            · exact Or.inr (ih ys htl)
      have hz' := hz_map A.entries (F_abs A.id) hz
      rwa [(hext_main_eq p hp (.borrowShr ℓ τ) he).1] at hz')
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, hSome⟩ =>
        ⟨ℓ_now, snap.substSymB σ_new σ_old, A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid,
          List.mem_map.mpr ⟨.loanShr ℓ_now snap, he, rfl⟩, hLp, hSp, hSome⟩) id)
    (fun A' hA' e' he' σ ty R hor => by
      simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      cases e with
      | projLoans σ₀ ty₀ R₀ =>
        rcases hor with h | ⟨_, _, h⟩ <;> simp [AbsProjEntry.substSymB] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        by_cases ho : σ₀ = σ_old
        · simp only [ho, ↓reduceIte]; exact hnot_fresh
        · simp only [ho, ↓reduceIte]; exact hpin.noExtProjLoans A hA _ he σ₀ ty₀ R₀ (Or.inl rfl)
      | symProj σ₀ ty₀ R₀ isL =>
        rcases hor with h | ⟨b, hcan, h⟩ <;> simp [AbsProjEntry.substSymB] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        by_cases ho : σ₀ = σ_old
        · simp only [ho, ↓reduceIte]; exact hnot_fresh
        · simp only [ho, ↓reduceIte]; exact hpin.noExtProjLoans A hA _ he σ₀ ty₀ R₀ (Or.inr ⟨isL, hcan, rfl⟩)
      | _ => rcases hor with h | ⟨_, _, h⟩ <;> simp [AbsProjEntry.substSymB] at h)

theorem of_registerUnsizedLoan
    {Ω₁ Ω₂ : SymState} {L S sr U edges ectx F_abs shrReqs extRet}
    {ℓ_arr : LLBC.Loan} {len : Nat}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₁ L S sr U edges ectx F_abs shrReqs extRet)
    (habs : Ω₂.abs = Ω₁.abs)
    (hstat : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty)
    (huns : UnsizeReadyInv sc.ctx sr L U Ω₁)
    (harr : ∃ e_arr, hasLoanMutAt Ω₁ ℓ_arr (.array e_arr len)) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₂ L S sr (fun ℓp => if ℓp == L ℓ_arr then some len else U ℓp)
      edges ectx F_abs shrReqs extRet :=
  (hpin.of_loc_anon_update habs hstat (fun _ _ => rfl)).step_core
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty hst => let ⟨hg, hLℓ⟩ := hpin.staticSub ℓ ty hst; ⟨hstat ℓ ty hg, hLℓ⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ρ hρ ℓ v τ e_sl he hpt hsl => by
      have hu0 := hpin.extMutUNone ρ hρ ℓ v τ e_sl he hpt hsl
      have hne : L₀ ℓ ≠ L ℓ_arr := by
        cases hU_arr : U (L ℓ_arr) with
        | some _ => exact fun heq => by rw [← heq, hu0] at hU_arr; cases hU_arr
        | none =>
          rcases harr with ⟨e_arr, harr'⟩
          obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp (hpin.mainKeysEq ▸ hρ)
          obtain ⟨A, hA, _, _, _, hsub⟩ := hpin.initMainAlive p hp_mem
          rw [← hpin.extMutL ℓ (hpin.extMutLoansMem p.1 hρ ℓ v he)]
          exact (huns.2.1 ℓ_arr e_arr len harr' hU_arr A hA).2 ℓ v τ e_sl
            ((hsub _ he).mem_of_ne_projBorrows (by simp)) hpt hsl
      simp [beq_false_of_ne hne, hu0])
    (fun _ _ _ => rfl)
    (fun p hp => habs ▸ hpin.initMainAlive p hp) (fun p hp => habs ▸ hpin.initPipeAlive p hp)
    (fun A hA => hpin.nonEndOnlyInit A (habs ▸ hA))
    (fun A hA hc => (fn_uniqueAbsAt_of_map_id_eq (congrArg (List.map RegionAbs.id) habs)).mpr
      (hpin.nonEndAbsUnique A (habs ▸ hA) hc))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ τ he => let ⟨A, hA, rest⟩ := hpin.initExtShrFracOne p hp ℓ τ he; ⟨A, habs ▸ hA, rest⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, A, hA, rest⟩ => ⟨ℓ_now, snap, A, habs ▸ hA, rest⟩) id)
    (fun A hA => hpin.noExtProjLoans A (habs ▸ hA))

theorem of_absListPerm
    {Ω₁ Ω₂ : SymState} {L S slotRes U edges ectx F₁ F₂ shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₁ L S slotRes U edges ectx F₁ shrReqs extRet)
    (hperm : Ω₁.abs.Perm Ω₂.abs) (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hF : ∀ aid ∈ initResAbsIds initRes, F₂ aid = F₁ aid) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₂ L S slotRes U edges ectx F₂ shrReqs extRet :=
  hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty hst => by simpa [SymState.getStaticLoan?, hstat] using hpin.staticSub ℓ ty hst)
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => let ⟨A, hA, rest⟩ := hpin.initMainAlive p hp; ⟨A, hperm.subset hA, rest⟩)
    (fun p hp => let ⟨A, hA, rest⟩ := hpin.initPipeAlive p hp; ⟨A, hperm.subset hA, rest⟩)
    (fun A hA => hpin.nonEndOnlyInit A (hperm.symm.subset hA))
    (fun A hA hc => (fn_uniqueAbsAt_of_perm hperm).mpr (hpin.nonEndAbsUnique A (hperm.symm.subset hA) hc))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ τ he => let ⟨A, hA, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      have hi : A.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      ⟨A, hperm.subset hA, hid, (hF A.id hi) ▸ hz⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, A, hA, rest⟩ => ⟨ℓ_now, snap, A, hperm.subset hA, rest⟩) id)
    (fun A hA => hpin.noExtProjLoans A (hperm.symm.subset hA))

theorem of_pushAbsList
    {Ω₁ Ω₂ : SymState} {As : List RegionAbs}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    {sr₁ sr₂ : SlotResMap sc.ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat}
    {edges ectx₁ ectx₂ F₁ F₂ req₁ req₂ extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₁ L₁ S₁ sr₁ U₁ edges ectx₁ F₁ req₁ extRet)
    (habs : Ω₂.abs = Ω₁.abs)
    (hstat : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty ∧ L₂ ℓ = L₁ ℓ)
    (hfr : ∀ A ∈ As, Ω₁.AbsIdFresh A.id ∧ A.canEnd = true)
    (hno_projLoan : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, e = .symProj σ ty R b) → σ ∉ initResExtProjSyms initRes)
    (hL : ∀ ℓ, (ℓ ∈ sc.ext.shrLoans ∨ ℓ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω₁.abs, A.containsLoan ℓ = true) → L₂ ℓ = L₁ ℓ)
    (hS : ∀ ℓp, (S₁.get? ℓp).isSome = true → S₂.get? ℓp = S₁.get? ℓp)
    (hsr_loan : ∀ ℓ ∈ sc.ext.mutLoans, sr₂ (.loan ℓ) = sr₁ (.loan ℓ))
    (hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      sr₂ (.proj p.1 p.2) = sr₁ (.proj p.1 p.2))
    (hU : ∀ ℓ ∈ sc.ext.mutLoans, U₁ (L₀ ℓ) = none → U₂ (L₀ ℓ) = none)
    (hedRes : ectx₂.edgeRes = ectx₁.edgeRes)
    (hF : ∀ aid ∈ initResAbsIds initRes, F₂ aid = F₁ aid)
    (hreq : ∀ aid ∈ initResAbsIds initRes, req₂ aid = req₁ aid) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω₂.pushAbsList As) L₂ S₂ sr₂ U₂ edges ectx₂ F₂ req₂ extRet := by
  have hmid : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω₂ L₂ S₂ sr₂ U₂ edges ectx₂ F₂ req₂ extRet :=
    hpin.of_expr_step (congrArg (List.map RegionAbs.id) habs)
      (fun A hA hc => ⟨A, habs ▸ hA, rfl, hc, rfl, fun _ h _ => h⟩)
      (fun p hp => let ⟨A, hA, rest⟩ := hpin.initPipeAlive p hp; ⟨A, habs ▸ hA, rest⟩)
      (fun A' hA' => ⟨A', habs ▸ hA', rfl, rfl, fun _ h _ _ _ _ => Or.inl h⟩)
      hstat hL hS hsr_loan hsr_proj hU hedRes
      (fun B' hB' B hB hid hc' _ _ _ hz => by
        have hBeq := fn_abs_eq_of_uniqueAbsAt (hpin.nonEndAbsUnique B' (habs ▸ hB') hc')
          (habs ▸ hB') rfl hB hid.symm
        subst hBeq
        rw [hF B'.id (hpin.nonEndOnlyInit B' hB hc')]; exact hz)
      hreq
  exact hmid.step_core (fun _ _ => rfl) (fun _ _ => rfl) hmid.staticSub
    (fun _ _ => rfl) (fun _ _ => rfl) hmid.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => let ⟨B, hB, rest⟩ := hmid.initMainAlive p hp; ⟨B, List.mem_append_left _ hB, rest⟩)
    (fun p hp => let ⟨B, hB, rest⟩ := hmid.initPipeAlive p hp; ⟨B, List.mem_append_left _ hB, rest⟩)
    (fun B hB hc => by
      rcases List.mem_append.mp hB with hB1 | hB2
      · exact hmid.nonEndOnlyInit B hB1 hc
      · rw [(hfr B hB2).2] at hc; cases hc)
    (fun B hB hc => by
      rcases List.mem_append.mp hB with hB1 | hB2
      · exact fn_uniqueAbsAt_pushAbsList_of_fresh (hmid.nonEndAbsUnique B hB1 hc) ⟨B, hB1, rfl⟩
          fun C hC ⟨X, hX, hidX⟩ => (hfr C hC).1 ⟨X, habs ▸ hX, hidX⟩
      · rw [(hfr B hB2).2] at hc; cases hc)
    hmid.noInitEdges (fun _ _ _ _ => .rfl) hmid.extShrRetiredPin hmid.initShrReqsEmpty
    (fun p hp ℓ τ he => let ⟨B, hB, rest⟩ := hmid.initExtShrFracOne p hp ℓ τ he
      ⟨B, List.mem_append_left _ hB, rest⟩)
    (fun ℓ_p hm => (hmid.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B, hB, rest⟩ => ⟨ℓ_now, snap, B, List.mem_append_left _ hB, rest⟩) id)
    (fun B hB e he σ ty R hor => by
      rcases List.mem_append.mp hB with hB1 | hB2
      · exact hmid.noExtProjLoans B hB1 e he σ ty R hor
      · exact hno_projLoan B hB2 e he σ ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩))

theorem of_pushAbs
    {Ω : SymState} {A : RegionAbs} {L S slotRes U edges ectx F₁ F₂ shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F₁ shrReqs extRet)
    (hfresh : Ω.AbsIdFresh A.id) (hcan : A.canEnd = true)
    (hno_projLoan : ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, e = .symProj σ ty R b) → σ ∉ initResExtProjSyms initRes)
    (hF : ∀ aid ∈ initResAbsIds initRes, F₂ aid = F₁ aid) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω.pushAbs A) L S slotRes U edges ectx F₂ shrReqs extRet :=
  hpin.of_pushAbsList (As := [A]) rfl (fun _ _ h => ⟨h, rfl⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨hfresh, hcan⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact hno_projLoan)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ h => h) rfl hF (fun _ _ => rfl)

theorem of_clearAbs
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    {L S slotRes U edges ectx ectx' F₁ F₂ req₁ req₂ extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F₁ req₁ extRet)
    (hA : Ω.findAbs? aid = some A) (hcan : A.canEnd = true)
    (hedRes : ectx'.edgeRes = ectx.edgeRes)
    (hF : ∀ aid' ∈ initResAbsIds initRes, F₂ aid' = F₁ aid')
    (hreq : ∀ aid' ∈ initResAbsIds initRes, req₂ aid' = req₁ aid') :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω.removeAbs aid) L S slotRes U edges ectx' F₂ req₂ extRet := by
  have hnot_init : aid ∉ initResAbsIds initRes :=
    os_findAbs?_id hA ▸ hpin.not_mem_initRes_of_canEnd_self (List.mem_of_find?_eq_some hA) hcan
  exact hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl) hpin.staticSub
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => let ⟨B, hB, hid, rest⟩ := hpin.initMainAlive p hp
      ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun h =>
        hnot_init (h ▸ hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp))⟩, hid, rest⟩)
    (fun p hp => let ⟨B, hB, hid, rest⟩ := hpin.initPipeAlive p hp
      ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun h =>
        hnot_init (h ▸ hid ▸ List.mem_append_right _ (List.mem_map_of_mem hp))⟩, hid, rest⟩)
    (fun B hB => hpin.nonEndOnlyInit B (List.mem_filter.mp hB).1)
    (fun B hB hc => fn_uniqueAbsAt_removeAbs (hpin.nonEndAbsUnique B (List.mem_filter.mp hB).1 hc))
    hpin.noInitEdges (fun _ _ _ _ => by rw [hedRes]; exact .rfl) hpin.extShrRetiredPin
    (fun id ha => (hreq id ha).trans (hpin.initShrReqsEmpty id ha))
    (fun p hp ℓ τ he => let ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      have hi : B.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun h => hnot_init (h ▸ hi)⟩, hid, (hF B.id hi) ▸ hz⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B, hB, hid, rest⟩ =>
        ⟨ℓ_now, snap, B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun h => hnot_init (h ▸ hid)⟩, hid, rest⟩) id)
    (fun B hB => hpin.noExtProjLoans B (List.mem_filter.mp hB).1)

theorem of_absPerm
    {Ω : SymState} {A : RegionAbs} {es' : List AbsProjEntry}
    {L S slotRes U edges ectx F₁ F₂ shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F₁ shrReqs extRet)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id) (hperm : es'.Perm A.entries)
    (hF_rem : ∀ id, id ≠ A.id → F₂ id = F₁ id)
    (hF_perm : (es'.zip (F₂ A.id)).Perm (A.entries.zip (F₁ A.id))) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω.updateAbsEntries A.id es') L S slotRes U edges ectx F₂ shrReqs extRet := by
  have hstep : ∀ B ∈ Ω.abs, ∃ B' ∈ (Ω.updateAbsEntries A.id es').abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧ (∀ e, e ∈ B'.entries ↔ e ∈ B.entries) := fun B hB => by
    refine ⟨if B.id == A.id then { B with entries := es' } else B, List.mem_map_of_mem hB,
      by split <;> rfl, by split <;> rfl, by split <;> rfl, fun e => ?_⟩
    by_cases hid : B.id = A.id
    · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hid; subst hBeq
      simp only [beq_self_eq_true, ↓reduceIte]; exact hperm.mem_iff
    · simp [beq_false_of_ne hid]
  have hmap_id : (Ω.updateAbsEntries A.id es').abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
    dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp_apply]; split <;> rfl
  exact hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl) hpin.staticSub
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => let ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
      let ⟨B', hB', hid', hc', hr', hiff⟩ := hstep B hB
      ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr, fun e he => (hsub e he).mono fun x hx => (hiff x).mpr hx⟩)
    (fun p hp => let ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
      let ⟨B', hB', hid', hc', hr', hiff⟩ := hstep B hB
      ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr, fun e he hne => (hiff e).mpr (hsub e he hne)⟩)
    (fun B' hB' hc => by
      simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      have hcB : B.canEnd = false := by split at hc <;> exact hc
      have hidB : (if B.id == A.id then { B with entries := es' } else B).id = B.id := by split <;> rfl
      rw [hidB]; exact hpin.nonEndOnlyInit B hB hcB)
    (fun B' hB' hc => by
      simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      have hcB : B.canEnd = false := by split at hc <;> exact hc
      have hidB : (if B.id == A.id then { B with entries := es' } else B).id = B.id := by split <;> rfl
      rw [hidB]; exact (fn_uniqueAbsAt_of_map_id_eq hmap_id).mpr (hpin.nonEndAbsUnique B hB hcB))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ₀ τ₀ he => by
      obtain ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
      by_cases hBA : B.id = A.id
      · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
        exact ⟨{ B with entries := es' }, List.mem_map.mpr ⟨B, hB, by simp⟩, hid, hF_perm.symm.subset hz⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, (hF_rem B.id hBA) ▸ hz⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B, hB, hid, he, rest⟩ =>
        let ⟨B', hB', hid', _, _, hiff⟩ := hstep B hB
        ⟨ℓ_now, snap, B', hB', hid'.symm ▸ hid, (hiff _).mpr he, rest⟩) id)
    (fun B' hB' e' he' σ ty R hor => by
      simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      by_cases hid : B.id = A.id
      · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hid; subst hBeq
        simp only [beq_self_eq_true, ↓reduceIte] at he' hor
        exact hpin.noExtProjLoans B hB e' (hperm.subset he') σ ty R hor
      · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he' hor
        exact hpin.noExtProjLoans B hB e' he' σ ty R hor)

theorem of_statRes_pin
    {Ω : SymState} {L : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {slotRes U edges ectx F₁ F₂ shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F₁ shrReqs extRet)
    (hF : ∀ aid ∈ initResAbsIds initRes, F₂ aid = F₁ aid)
    (hS_ext : ∀ ℓ ∈ sc.ext.shrLoans, S'.get? (L₀ ℓ) = S.get? (L₀ ℓ))
    (hS_out : ∀ ℓ_p ∈ initOutShrPhysLoans, (S.get? ℓ_p).isSome = true → S'.get? ℓ_p = S.get? ℓ_p)
    (hS_ret : ∀ r ∈ extRet, S'.get? r.2.1 = some r.2.2.2) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S' slotRes U edges ectx F₂ shrReqs extRet :=
  hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl) hpin.staticSub hS_ext
    (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    hpin.initMainAlive hpin.initPipeAlive hpin.nonEndOnlyInit hpin.nonEndAbsUnique
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hS_ret hpin.initShrReqsEmpty
    (fun p hp ℓ τ he => let ⟨A, hA, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      have hi : A.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      ⟨A, hA, hid, (hF A.id hi) ▸ hz⟩)
    (fun ℓ_p hm => by
      rcases hpin.initOutShrAliveOrRetired ℓ_p hm with
        ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, hSome⟩ | ⟨r, hr, hrp, hq1, hSp⟩
      · have hSeq := hS_out ℓ_p hm hSome
        exact Or.inl ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSeq.trans hSp, hSeq ▸ hSome⟩
      · have h1 := hpin.extShrRetiredPin r hr
        have hSeq := hS_out ℓ_p hm (hrp ▸ Option.isSome_iff_exists.mpr ⟨_, h1⟩)
        exact Or.inr ⟨r, hr, hrp, hq1, hSeq.trans hSp⟩)
    hpin.noExtProjLoans

mutual
  private theorem callArgToAbs_no_projLoan {opaqueAdts : List TypeDeclId} {Ω : SymState} :
      ∀ {τ v A P}, CallArgToAbs krate opaqueAdts Ω τ v A P →
        (∀ ρ e, e ∈ A ρ → ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b) ∧ ∀ ρ, P ρ = []
    | _, _, _, _, .plain _ _ _ | _, _, _, _, .sharedStatic _ _ => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    | _, _, _, _, .tuple h => callArgsToAbs_no_projLoan h
    | _, _, _, _, .box _ h | _, _, _, _, .pattern _ h => callArgToAbs_no_projLoan h
    | _, _, _, _, .shared _ _ _ | _, _, _, _, .«mut» _ _ _ _ =>
      ⟨fun ρ e he σ ty R => (by dsimp only at he; split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he <;> subst he <;> exact ⟨by simp, fun _ => by simp⟩), fun _ => rfl⟩
    | _, _, _, _, .sharedUnfold _ _ _ _ _ _ _ h =>
      let ih := callArgToAbs_no_projLoan h
      ⟨fun ρ e he σ ty R => (by
        rcases fn_dagAppendDedupLoanShr_mem he with h1 | h2
        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; subst h1; exact ⟨by simp, fun _ => by simp⟩
        · exact ih.1 ρ e h2 σ ty R), ih.2⟩
    | _, _, _, _, .refMutNestedSym _ _ _ _ _ _ _ =>
      ⟨fun ρ e he σ ty R => (by dsimp only at he; rcases List.mem_append.mp he with h | h <;> (split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h; subst h; exact ⟨by simp, fun _ => by simp⟩)), fun _ => rfl⟩
    | _, _, _, _, .symProj _ _ _ _ _ =>
      ⟨fun ρ e he σ ty R => (by dsimp only at he; split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he; subst he; exact ⟨by simp, fun _ => by simp⟩), fun _ => rfl⟩

  private theorem callArgsToAbs_no_projLoan {opaqueAdts : List TypeDeclId} {Ω : SymState} :
      ∀ {τs vs A P}, CallArgsToAbs krate opaqueAdts Ω τs vs A P →
        (∀ ρ e, e ∈ A ρ → ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b) ∧ ∀ ρ, P ρ = []
    | _, _, _, _, .nil => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    | _, _, _, _, .cons hhd htl =>
      let ih1 := callArgToAbs_no_projLoan hhd; let ih2 := callArgsToAbs_no_projLoan htl
      ⟨fun ρ e he σ ty R => (List.mem_append.mp he).elim (fun h => ih1.1 ρ e h σ ty R) (fun h => ih2.1 ρ e h σ ty R),
       fun ρ => by simp [ih1.2 ρ, ih2.2 ρ]⟩
end

mutual
  private theorem projOutputDag_fresh_projLoans {Ω : SymState} :
      ∀ {τ v A P S}, ProjOutputDag Ω τ v A P S →
        (∀ ρ, P ρ = []) ∧
        (∀ ρ e, e ∈ A ρ → ∀ σ ty R, (∀ b, e ≠ .symProj σ ty R b) ∧ (e = .projLoans σ ty R → Ω.SymFresh σ))
    | _, _, _, _, _, .symbolic _ _ | _, _, _, _, _, .sharedStatic _ _ => ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩
    | _, _, _, _, _, .tuple h => projOutputDagList_fresh_projLoans h
    | _, _, _, _, _, .box _ h | _, _, _, _, _, .pattern _ h => projOutputDag_fresh_projLoans h
    | _, _, _, _, _, .shared _ _ _ _ | _, _, _, _, _, .«mut» _ _ _ _ =>
      ⟨fun _ => rfl, fun ρ e he σ ty R => (by dsimp only at he; split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he <;> subst he <;> exact ⟨fun _ => by simp, fun h => by cases h⟩)⟩
    | _, _, _, _, _, .sharedUnfold _ _ _ _ h _ =>
      let ih := projOutputDag_fresh_projLoans h
      ⟨ih.1, fun ρ e he σ ty R => (by
        dsimp only at he; rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; subst h1; exact ⟨fun _ => by simp, fun h => by cases h⟩
        · exact ih.2 ρ e h2 σ ty R)⟩
    | _, _, _, _, _, .refMutNested _ _ _ _ _ _ hfr _ =>
      ⟨fun _ => rfl, fun ρ e he σ ty R => (by
        dsimp only at he; rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; subst h1; exact ⟨fun _ => by simp, fun h => by cases h⟩
        · split at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2; subst h2; exact ⟨fun _ => by simp, fun h => by cases h; exact hfr⟩)⟩
    | _, _, _, _, _, .symProj _ _ hfr _ _ =>
      ⟨fun _ => rfl, fun ρ e he σ ty R => (by dsimp only at he; split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he; subst he; exact ⟨fun _ => by simp, fun h => by cases h; exact hfr⟩)⟩

  private theorem projOutputDagList_fresh_projLoans {Ω : SymState} :
      ∀ {τs vs A P S}, ProjOutputDagList Ω τs vs A P S →
        (∀ ρ, P ρ = []) ∧
        (∀ ρ e, e ∈ A ρ → ∀ σ ty R, (∀ b, e ≠ .symProj σ ty R b) ∧ (e = .projLoans σ ty R → Ω.SymFresh σ))
    | _, _, _, _, _, .nil => ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩
    | _, _, _, _, _, .cons hhd htl _ _ =>
      let ih1 := projOutputDag_fresh_projLoans hhd; let ih2 := projOutputDagList_fresh_projLoans htl
      ⟨fun ρ => by simp [ih1.1 ρ, ih2.1 ρ],
       fun ρ e he σ ty R => (List.mem_append.mp he).elim (fun h => ih1.2 ρ e h σ ty R) (fun h => ih2.2 ρ e h σ ty R)⟩
end

theorem of_callPush
    {Ω_in Ω_post : SymState} {info : InferredSigSlots} {argVals : List SymVal} {v_ret : SymVal}
    {L L' : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {sr sr' : SlotResMap sc.ctx GF} {U U' : LLBC.Loan → Option Nat}
    {edges edges' : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {extRet}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω_in)
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω_in L S sr U edges ectx F_abs shrReqs extRet)
    (m : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_in Ω_post info argVals v_ret)
    (hL_old : ∀ ℓ ∈ Ω_in.allLoans, L' ℓ = L ℓ)
    (hU_ext : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
      .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
      ovsStripPatternsCore τ = .slice e_sl → U' (L₀ ℓ) = none)
    (hsr_loan : ∀ ℓ ∈ sc.ext.mutLoans, sr' (.loan ℓ) = sr (.loan ℓ))
    (hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      sr' (.proj p.1 p.2) = sr (.proj p.1 p.2))
    (hshr_old : ∀ aid ∈ initResAbsIds initRes, shrReqs' aid = shrReqs aid)
    (hF_old : ∀ aid ∈ initResAbsIds initRes, F_abs' aid = F_abs aid)
    (hnewEdges : ∀ e ∈ edges', e ∈ edges ∨ (Ω_in.AbsIdFresh e.prodId ∧ Ω_in.AbsIdFresh e.consId))
    (hnoInitER : ∀ p c m, (p ∈ initResAbsIds initRes ∨ c ∈ initResAbsIds initRes) →
      ectx'.edgeRes p c m ⊣⊢@{IProp GF} ectx.edgeRes p c m)
    (hS_ret : ∀ r ∈ extRet, S'.get? r.2.1 = some r.2.2.2)
    (hS_out : ∀ ℓ_p ∈ initOutShrPhysLoans, (S.get? ℓ_p).isSome = true → S'.get? ℓ_p = S.get? ℓ_p)
    (hS_ext_shr : ∀ ℓ ∈ sc.ext.shrLoans, S'.get? (L₀ ℓ) = S.get? (L₀ ℓ)) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω_post L' S' sr' U' edges' ectx' F_abs' shrReqs' extRet := by
  have hmut_mem : ∀ ℓ ∈ sc.ext.mutLoans, ℓ ∈ Ω_in.allLoans := fun ℓ hm => by
    by_cases ha : ℓ ∈ Ω_in.allLoans
    · exact ha
    · exact absurd hm (hwf.countingWF.mutCons.loanFresh_not_mem_extLoans
        (mt (mem_allLoans_iff_containsLoan Ω_in ℓ).mpr ha))
  have hshr_mem : ∀ ℓ ∈ sc.ext.shrLoans, ℓ ∈ Ω_in.allLoans := fun ℓ hm => by
    obtain ⟨A, hA, _, hbs⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ hm
    exact (mem_allLoans_iff_containsLoan Ω_in ℓ).mpr
      (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hbs⟩)))
  have hargs_np := callArgsToAbs_no_projLoan m.hargs_abs
  have hret_fr := projOutputDag_fresh_projLoans m.hret_proj
  refine hpin.step_core
    (fun ℓ hm => hL_old ℓ (hmut_mem ℓ hm))
    (fun ℓ hm => hL_old ℓ (hshr_mem ℓ hm))
    (fun ℓ ty hst => by
      obtain ⟨hg, hLℓ⟩ := hpin.staticSub ℓ ty hst
      have hmem_in : ℓ ∈ Ω_in.allLoans := (mem_allLoans_iff_containsLoan Ω_in ℓ).mpr
        (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, hg⟩))))
      have hnot_s : ∀ p ∈ m.S_ret, p.1 ≠ ℓ := fun p hp h =>
        m.hstat_fresh p hp (h ▸ Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, hg⟩))))
      have hfold : ∀ (xs : List (LLBC.Loan × SymTy)) (acc : Std.ExtTreeMap LLBC.Loan SymTy compare),
          (∀ p ∈ xs, p.1 ≠ ℓ) → (xs.foldl (fun mp (ℓ', t') => mp.insert ℓ' t') acc)[ℓ]? = acc[ℓ]? := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons p ps ih =>
          intro acc hne; rw [List.foldl_cons, ih _ (fun q hq => hne q (.tail _ hq))]
          simp only [Std.ExtTreeMap.getElem?_insert]; split
          · rename_i hcmp
            exact absurd (Std.LawfulEqCmp.eq_of_compare (cmp := compare) hcmp) (hne p (.head _))
          · rfl
      refine ⟨?_, (hL_old ℓ hmem_in).trans hLℓ⟩
      change Ω_post.staticLoans[ℓ]? = some ty
      rw [m.hpost_stat, hfold m.S_ret Ω_in.staticLoans hnot_s]; exact hg)
    hS_ext_shr hsr_loan hU_ext hsr_proj
    (fun p hp => let ⟨B, hB, rest⟩ := hpin.initMainAlive p hp; ⟨B, m.hpost_abs ▸ List.mem_append_left _ hB, rest⟩)
    (fun p hp => let ⟨B, hB, rest⟩ := hpin.initPipeAlive p hp; ⟨B, m.hpost_abs ▸ List.mem_append_left _ hB, rest⟩)
    (fun B hB hc => by
      rw [m.hpost_abs, List.mem_append] at hB; rcases hB with h1 | h2
      · exact hpin.nonEndOnlyInit B h1 hc
      · rcases buildDagAbsList_mem_cases h2 with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hc)
    (fun B hB hc => by
      have hB' := m.hpost_abs ▸ hB
      rcases List.mem_append.mp hB' with h1 | h2
      · exact (fn_uniqueAbsAt_of_map_id_eq (congrArg (List.map RegionAbs.id) m.hpost_abs)).mpr
          (fn_uniqueAbsAt_pushAbsList_of_fresh (hpin.nonEndAbsUnique B h1 hc) ⟨B, h1, rfl⟩ m.habs_fresh)
      · rcases buildDagAbsList_mem_cases h2 with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hc)
    (fun e he => (hnewEdges e he).elim (hpin.noInitEdges e)
      fun ⟨hfp, hfc⟩ => ⟨hpin.not_mem_initRes_of_fresh hfp, hpin.not_mem_initRes_of_fresh hfc⟩)
    hnoInitER hS_ret
    (fun aid ha => (hshr_old aid ha).trans (hpin.initShrReqsEmpty aid ha))
    (fun p hp ℓ τ he => let ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      have hi : B.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      ⟨B, m.hpost_abs ▸ List.mem_append_left _ hB, hid, (hF_old B.id hi) ▸ hz⟩)
    (fun ℓ_p hm => by
      rcases hpin.initOutShrAliveOrRetired ℓ_p hm with
        ⟨ℓ_now, snap, B, hB, hid, he, hLp, hSp, hSome⟩ | ⟨r, hr, hrp, hq1, hSp⟩
      · have hmem_in : ℓ_now ∈ Ω_in.allLoans := (mem_allLoans_iff_containsLoan Ω_in ℓ_now).mpr
          (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ_now snap, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        have hSeq := hS_out ℓ_p hm hSome
        exact Or.inl ⟨ℓ_now, snap, B, m.hpost_abs ▸ List.mem_append_left _ hB, hid, he,
          (hL_old ℓ_now hmem_in).trans hLp, hSeq.trans hSp, hSeq ▸ hSome⟩
      · have h1 := hpin.extShrRetiredPin r hr
        have hSeq := hS_out ℓ_p hm (hrp ▸ Option.isSome_iff_exists.mpr ⟨_, h1⟩)
        exact Or.inr ⟨r, hr, hrp, hq1, hSeq.trans hSp⟩)
    (fun B hB e he σ ty R hor => by
      rw [m.hpost_abs, List.mem_append] at hB; rcases hB with h1 | h2
      · exact hpin.noExtProjLoans B h1 e he σ ty R hor
      · rcases buildDagAbsList_mem_cases h2 with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
        · rw [m.hpipe_ent] at he; rcases List.mem_append.mp he with hpin_e | hpout_e
          · rw [hargs_np.2 ρ] at hpin_e; cases hpin_e
          · rw [hret_fr.1 ρ] at hpout_e; cases hpout_e
        · rw [m.hmain_ent] at he; rcases fn_dagAppendDedupLoanShr_mem he with hain | haout
          · have hno := hargs_np.1 ρ e hain σ ty R
            rcases hor with rfl | ⟨b, _, rfl⟩
            · exact absurd rfl hno.1
            · exact absurd rfl (hno.2 b)
          · have hfr := hret_fr.2 ρ e haout σ ty R
            rcases hor with rfl | ⟨b, _, rfl⟩
            · exact hpin.not_mem_extProjSyms_of_fresh (hfr.2 rfl)
            · exact absurd rfl (hfr.1 b))

end CharonExtPinInvData

namespace CharonFnExtPinInv

variable {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
  {initRes : InitSymResult} {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
  {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}

theorem not_mem_initRes_of_canEnd {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω env_exec wit)
    (_hnd : (Ω.abs.map RegionAbs.id).Nodup)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hcan : A.canEnd = true) :
    A.id ∉ initResAbsIds initRes :=
  CharonExtPinInvData.not_mem_initRes_of_canEnd_self hpin hA hcan

theorem not_mem_initRes_of_fresh {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω env_exec wit)
    {aid : AbsId} (hf : Ω.AbsIdFresh aid) :
    aid ∉ initResAbsIds initRes :=
  CharonExtPinInvData.not_mem_initRes_of_fresh hpin hf

theorem initExtShrFracOne_free {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω env_exec wit)
    (hfAbsF : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    {p : RegionVar × AbsId} (hp : p ∈ initRes.mainAbsIds) {ℓ : LLBC.Loan} {τ : SymTy}
    (he : .borrowShr ℓ τ ∈ initRes.extEntries p.1)
    (hno_park : ∀ A ∈ Ω.abs, A.id = p.2 → ∀ idx : Nat,
      A.entries[idx]? = some (.borrowShr ℓ τ) → (wit.F_abs A.id)[idx]? = some (.shr 1) →
      ∀ w ∈ wit.callShrBag.wands, ∀ pk ∈ w.parkedIn, pk.isCancelled = false → pk.aid = A.id → pk.idx ≠ idx) :
    ∃ A ∈ Ω.abs, A.id = p.2 ∧ (.borrowShr ℓ τ, .shr 1) ∈ A.entries.zip (wit.F_abs_free A.id) := by
  obtain ⟨A, hA, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ τ he
  have hzip_idx : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) {e f}, (e, f) ∈ es.zip fs →
      ∃ idx : Nat, es[idx]? = some e ∧ fs[idx]? = some f := by
    intro es; induction es with | nil => intro _ _ _ hm; cases hm | cons x xs ih =>
      intro fs e f hm; cases fs with | nil => cases hm | cons y ys =>
        simp only [List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with heq | htl
        · exact ⟨0, by cases heq; rfl, by cases heq; rfl⟩
        · obtain ⟨k, h1, h2⟩ := ih ys htl; exact ⟨k + 1, h1, h2⟩
  have hmem_zip : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) {idx : Nat} {e f},
      es[idx]? = some e → fs[idx]? = some f → (e, f) ∈ es.zip fs := by
    intro es; induction es with | nil => intro _ idx _ _ h1; simp at h1 | cons x xs ih =>
      intro fs idx e f h1 h2; cases fs with | nil => simp at h2 | cons y ys =>
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; exact List.Mem.head _
        | succ k =>
          simp only [List.getElem?_cons_succ] at h1 h2
          exact List.Mem.tail _ (ih ys h1 h2)
  obtain ⟨idx, hA_i, hF_i⟩ := hzip_idx A.entries (wit.F_abs A.id) hz
  have hpark0 : wit.callShrBag.parkedActiveFracAt A.id idx = 0 := by
    unfold CallShrWandsBag.parkedActiveFracAt
    have hzero : ∀ (ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
        (∀ w ∈ ws, ∀ pk ∈ w.parkedIn, pk.isCancelled = false → pk.aid = A.id → pk.idx ≠ idx) →
        (ws.flatMap fun w => w.parkedIn.map fun pk =>
          if !pk.isCancelled && (pk.aid == A.id) && (pk.idx == idx) then pk.q_in.val else (0 : Rat)).sum = 0 := by
      intro ws; induction ws with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hws; simp only [List.flatMap_cons, List.sum_append]
        have hw0 : (w.parkedIn.map fun pk =>
            if !pk.isCancelled && (pk.aid == A.id) && (pk.idx == idx) then pk.q_in.val else (0 : Rat)).sum = 0 := by
          have hps := hws w (.head _)
          clear ih hws
          revert hps
          induction w.parkedIn with
          | nil => intro _; rfl
          | cons pk pks ihp =>
            intro hps
            simp only [List.map_cons, List.sum_cons, ihp fun q hq => hps q (.tail _ hq)]
            have hpk := hps pk (.head _)
            by_cases hc : pk.isCancelled = true
            · simp [hc]
            · by_cases ha : pk.aid = A.id
              · have hne := hpk (Bool.eq_false_iff.mpr hc) ha
                simp [hc, ha, beq_false_of_ne hne]
              · simp [hc, beq_false_of_ne ha]
        rw [hw0, ih (fun z hz => hws z (.tail _ hz)), Rat.zero_add]
    exact hzero wit.callShrBag.wands (hno_park A hA hid idx hA_i hF_i)
  have hcoh_e := (hfAbsF.2.2.1 A hA).2.2.2 idx (.borrowShr ℓ τ) hA_i
  dsimp only at hcoh_e
  have hfree_eq : (wit.F_abs_free A.id)[idx]? = (wit.F_abs A.id)[idx]? := by
    rcases hcoh_e.2 with ⟨_, hEq⟩ | ⟨hpos, _⟩
    · exact hEq
    · rw [hpark0] at hpos; exfalso; have _ := hpos; grind
  exact ⟨A, hA, hid, hmem_zip A.entries (wit.F_abs_free A.id) hA_i (hfree_eq.trans hF_i)⟩

theorem of_eq9 {Ω : SymState} {env₁ env₂ : SymExecEnv sc.ctx}
    {wit₁ : CharonStateWit sc γt Ω env₁} {wit₂ : CharonStateWit sc γt Ω env₂}
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω env₁ wit₁)
    (hL : wit₂.L = wit₁.L) (hS : wit₂.S = wit₁.S) (hsr : wit₂.slotRes = wit₁.slotRes)
    (hU : wit₂.U = wit₁.U) (hed : wit₂.edges = wit₁.edges) (hect : wit₂.ectx = wit₁.ectx)
    (hF : wit₂.F_abs = wit₁.F_abs) (hreq : wit₂.shrReqs = wit₁.shrReqs)
    (hret : wit₂.extShrRetired = wit₁.extShrRetired) :
    CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω env₂ wit₂ := by
  dsimp only [CharonFnExtPinInv] at hpin ⊢
  rw [hL, hS, hsr, hU, hed, hect, hF, hreq, hret]; exact hpin

end CharonFnExtPinInv
end ExtPinInvariant

/-! ## Section 2a: `InitSymDag` Initial `InterpAbsDag` & `EdgeResCtx` Builders (`M64_init`) -/

section InitSymDagDagBuild

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem fn_wireSlotBag_perm
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    {ks₁ ks₂ : List (BackSlotKey × SymTy)} (hp : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  (BigSepL.bigSepL_perm (PROP := IProp GF)
    (Φ := fun p : BackSlotKey × SymTy => SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m) hp).1

private theorem fn_foldl_eq_of_not_mem
    {ctx : PolyTyCtx Eff krate fd}
    (f : SlotValMap ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap ctx)
    (hf : ∀ acc p k, k ≠ p.2.1 → f acc p k = acc k) :
    ∀ (ps : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy))) (acc : SlotValMap ctx) (k : BackSlotKey),
      (∀ p ∈ ps, k ≠ p.2.1) → ps.foldl f acc k = acc k
  | [], acc, _, _ => rfl
  | p :: ps, acc, k, hne => by
    simp only [List.foldl_cons]
    rw [fn_foldl_eq_of_not_mem f hf ps _ k (fun q hq => hne q (.tail _ hq))]
    exact hf acc p k (hne p (.head _))

private theorem fn_foldl_initRelay_bag
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (step : SlotValMap ctx → SlotValMap ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap ctx)
    (hstep_pres : ∀ m_in acc p k, k ≠ p.2.1 → step m_in acc p k = acc k) :
    ∀ (pairs : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy))) (m_in acc : SlotValMap ctx),
      ((pairs.map Prod.snd).map Prod.fst).Nodup → (∀ p ∈ pairs, ∀ q r s, p.2.1 ≠ .edge q r s) →
      (∀ p ∈ pairs, ∀ acc', SlotResEntry env ctx bridge L γt slotRes U p.1.1 p.1.2 m_in ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U p.2.1 p.2.2 (step m_in acc' p)) →
      WireSlotBag env ctx bridge L γt slotRes U (pairs.map Prod.fst) m_in ⊢@{IProp GF}
        ⌜(∀ p q r, (pairs.foldl (step m_in) acc (.edge p q r)).isSome = (acc (.edge p q r)).isSome) ∧
         (∀ k, (∀ q r s, k ≠ .edge q r s) → (pairs.foldl (step m_in) acc k).isSome = true →
            (acc k).isSome = true ∨ k ∈ (pairs.map Prod.snd).map Prod.fst)⌝ ∗
        WireSlotBag env ctx bridge L γt slotRes U (pairs.map Prod.snd) (pairs.foldl (step m_in) acc)
  | [], _, _, _, _, _ => by
    iintro _; isplitr; · ipureintro; exact ⟨fun _ _ _ => rfl, fun _ _ hs => Or.inl hs⟩
    · simp only [List.map_nil, List.foldl_nil, WireSlotBag_nil]; itrivial
  | p :: ps, m_in, acc, hnd, hne_edge, hstep_ent => by
    rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
    have hnot_tl : ∀ q ∈ ps, p.2.1 ≠ q.2.1 := fun q hq heq => by
      rw [List.mem_map] at hnd; exact hnd.1 ⟨q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, heq.symm⟩
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p.1 (ps.map Prod.fst) m_in).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    ihave Hhd_out := hstep_ent p (.head _) acc $$ Hhd
    icases (fn_foldl_initRelay_bag env ctx bridge L γt slotRes step hstep_pres
      ps m_in (step m_in acc p) hnd.2 (fun q hq => hne_edge q (.tail _ hq))
      (fun q hq => hstep_ent q (.tail _ hq))) $$ Htl with ⟨%⟨h_edge_tl, h_non_tl⟩, Htl_out⟩
    isplitr
    · ipureintro; constructor
      · intro q r s; simp only [List.foldl_cons]
        rw [h_edge_tl q r s, hstep_pres m_in acc p (.edge q r s) (hne_edge p (.head _) q r s).symm]
      · intro k hk hs; simp only [List.foldl_cons] at hs
        rcases h_non_tl k hk hs with hacc1 | hmem
        · by_cases heq : k = p.2.1
          · exact Or.inr (heq ▸ .head _)
          · rw [hstep_pres m_in acc p k heq] at hacc1; exact Or.inl hacc1
        · exact Or.inr (.tail _ hmem)
    · simp only [List.map_cons, List.foldl_cons]
      iapply (WireSlotBag_cons env ctx bridge L γt slotRes p.2 (ps.map Prod.snd)
        (ps.foldl (step m_in) (step m_in acc p))).mpr
      isplitl [Hhd_out]
      · rw [SlotResEntry_congr_map (fn_foldl_eq_of_not_mem (step m_in)
          (hstep_pres m_in) ps (step m_in acc p) p.2.1 hnot_tl).symm]; iexact Hhd_out
      · iexact Htl_out

/-- Membership-guarded paired-fold abstraction builder for `initParamBacks`, discharging
    `hpairs_entry` without an unguarded `∀ p` quantifier on `hstep_ent`. -/
theorem fn_ownAbsDagEntry_of_initParamBack_pairs
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (pairs : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)))
    (step : SlotValMap ctx → SlotValMap ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap ctx)
    (hlen : A.entries.length = fs.length)
    (hpin : (pairs.map Prod.fst).Perm (absInKeys A ++ ectx.inWiresOf A.id))
    (hpout : (absOutKeys A ++ ectx.outWiresOf A.id).Perm (pairs.map Prod.snd))
    (hnd_out : ((pairs.map Prod.snd).map Prod.fst).Nodup)
    (hne_edge : ∀ p ∈ pairs, ∀ q r s, p.2.1 ≠ .edge q r s)
    (hcons : ∀ cid ∈ ectx.consumers A.id, ∀ m, ⊢@{IProp GF} ectx.edgeRes A.id cid m)
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun m_in => pure (pairs.foldl (step m_in) (SlotValMap.empty ctx)))
    (hstep_pres : ∀ m_in acc p k, k ≠ p.2.1 → step m_in acc p k = acc k)
    (hstep_ent : ∀ m_in acc p, p ∈ pairs →
      SlotResEntry env ctx bridge L γt slotRes U p.1.1 p.1.2 m_in ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U p.2.1 p.2.2 (step m_in acc p)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iapply (OwnAbsDagEntry_of_pure_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env_exec edges A fs iprop(emp) hlen)
  · itrivial
  · iintro %m_in %TermPost %Ψ _ Hpool Hin Hwin _ _ Hwp
    ihave Hin' := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_in A.entries).1 $$ Hin
    ihave Htot : WireSlotBag env ctx bridge L γt slotRes U (absInKeys A ++ ectx.inWiresOf A.id) m_in $$ [Hin' Hwin]
    · iapply (WireSlotBag_append env ctx bridge L γt slotRes (U := U) (absInKeys A)
        (ectx.inWiresOf A.id) m_in).2
      dsimp only [absInKeys]
      isplitl [Hin']
      · iexact Hin'
      · iexact Hwin
    ihave Hpairs_in := (fn_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) hpin.symm m_in) $$ Htot
    let m_out := pairs.foldl (step m_in) (SlotValMap.empty ctx)
    irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
    icases (fn_foldl_initRelay_bag env ctx bridge L γt slotRes step hstep_pres
      pairs m_in (SlotValMap.empty ctx) hnd_out hne_edge (fun p hp acc' => hstep_ent m_in acc' p hp))
      $$ Hpairs_in with ⟨%⟨h_edge, h_non⟩, Hpairs_out⟩
    have hdom : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out := by
      refine ⟨fun p q r hs => ?_, fun k hk hs => ?_⟩
      · have := h_edge p q r; rw [hs] at this; simp [SlotValMap.empty] at this
      · rcases h_non k hk hs with h0 | hmem
        · simp [SlotValMap.empty] at h0
        · rw [List.mem_map] at hmem; rcases hmem with ⟨q, hq, rfl⟩
          exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hpout.symm.subset hq, rfl⟩)
    ihave Hout_tot := (fn_wireSlotBag_perm env ctx bridge L γt slotRes hpout.symm m_out) $$ Hpairs_out
    icases (WireSlotBag_append env ctx bridge L γt slotRes
      (absOutKeys A) (ectx.outWiresOf A.id) m_out).1 $$ Hout_tot with ⟨HoutA, Hwout⟩
    imodintro; iexists m_out; isplitr; · ipureintro; exact hdom
    isplitl [Hpool]; · iexact Hpool
    isplitl [HoutA]
    · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).mpr
      dsimp only [absOutKeys]; iexact HoutA
    isplitl [Hwout]; · iexact Hwout
    isplitl []; · iapply (fn_bigSepL_of_mem fun cid hc => hcons cid hc _)
    isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    iexact Hψ

/-- Initial pipe inner-output wires for every `(ρ, id_p) ∈ initRes.pipeAbsIds`, matching
    `initParamBacks`'s `(.loanInner ℓ_out ρ)` targets from `nestedParamPipeSlots` (`[P1-B1]`). -/
def initPipeInnerOut (initRes : InitSymResult) (aid : AbsId) :
    List (LLBC.Loan × RegionVar × SymTy) :=
  match initRes.pipeAbsIds.find? (fun p => p.2 == aid) with
  | none => []
  | some (ρ, _) =>
    ((initRes.info.sig.inputs.zip initRes.paramVals).flatMap fun (t, v) =>
      nestedParamPipeSlots ρ t v).map fun (ℓ_out, τ_out) => (ℓ_out, ρ, τ_out)

mutual
private theorem nestedParamPipeSlots_containsLoan_one (ρ : RegionVar) (τ : SymTy) :
    ∀ (v : SymVal) (ℓ : LLBC.Loan) (τ_s : SymTy),
      (ℓ, τ_s) ∈ nestedParamPipeSlots ρ τ v → v.containsLoan ℓ = true := by
  cases τ with
  | pattern base _ =>
    intro v ℓ τ_s hm
    exact nestedParamPipeSlots_containsLoan_one ρ base v ℓ τ_s (by simpa [nestedParamPipeSlots] using hm)
  | tuple ts =>
    intro v ℓ τ_s hm
    cases v with
    | tuple vs =>
      simpa [SymVal.containsLoan] using
        nestedParamPipeSlots_containsLoan_list ρ ts vs ℓ τ_s (by simpa [nestedParamPipeSlots] using hm)
    | _ => simp [nestedParamPipeSlots] at hm
  | box inner =>
    intro v ℓ τ_s hm
    cases v with
    | box w =>
      simpa [SymVal.containsLoan] using
        nestedParamPipeSlots_containsLoan_one ρ inner w ℓ τ_s (by simpa [nestedParamPipeSlots] using hm)
    | _ => simp [nestedParamPipeSlots] at hm
  | ref _ inner rk =>
    intro v ℓ τ_s hm
    cases rk with
    | Shared => simp [nestedParamPipeSlots] at hm
    | Mut =>
      cases v with
      | borrowMut ℓ_out w =>
        cases w with
        | symB _ _ =>
          dsimp only [nestedParamPipeSlots] at hm
          split at hm
          · cases hg : inner.giveBackSlotTy? [ρ] <;> simp [hg] at hm
            rcases hm with ⟨rfl, rfl⟩; simp [SymVal.containsLoan]
          · cases hm
        | _ => simp [nestedParamPipeSlots] at hm
      | _ => simp [nestedParamPipeSlots] at hm
  | _ => intro _ _ _ hm; simp [nestedParamPipeSlots] at hm
termination_by sizeOf τ

private theorem nestedParamPipeSlots_containsLoan_list (ρ : RegionVar) (τs : List SymTy) :
    ∀ (vs : List SymVal) (ℓ : LLBC.Loan) (τ_s : SymTy),
      (ℓ, τ_s) ∈ nestedParamPipeSlotsList ρ τs vs → vs.any (·.containsLoan ℓ) = true := by
  cases τs with
  | nil => intro vs _ _ hm; cases vs <;> simp [nestedParamPipeSlotsList] at hm
  | cons t ts =>
    intro vs ℓ τ_s hm
    cases vs with
    | nil => simp [nestedParamPipeSlotsList] at hm
    | cons v vs =>
      simp only [nestedParamPipeSlotsList, List.mem_append, List.any_cons, Bool.or_eq_true] at hm ⊢
      rcases hm with h1 | h2
      · exact Or.inl (nestedParamPipeSlots_containsLoan_one ρ t v ℓ τ_s h1)
      · exact Or.inr (nestedParamPipeSlots_containsLoan_list ρ ts vs ℓ τ_s h2)
termination_by sizeOf τs
end

private theorem nestedParamPipeSlots_containsLoan (ρ : RegionVar) :
    (∀ (τ : SymTy) (v : SymVal) (ℓ : LLBC.Loan) (τ_s : SymTy),
      (ℓ, τ_s) ∈ nestedParamPipeSlots ρ τ v → v.containsLoan ℓ = true) ∧
    (∀ (τs : List SymTy) (vs : List SymVal) (ℓ : LLBC.Loan) (τ_s : SymTy),
      (ℓ, τ_s) ∈ nestedParamPipeSlotsList ρ τs vs → vs.any (·.containsLoan ℓ) = true) :=
  ⟨nestedParamPipeSlots_containsLoan_one ρ, nestedParamPipeSlots_containsLoan_list ρ⟩

mutual
private theorem projOutputDag_nestedParamPipeSlots_nodup_one {Ω : SymState} (ρ : RegionVar) :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDag Ω τ v A P S → ((nestedParamPipeSlots ρ τ v).map Prod.fst).Nodup
  | τ, _, _, _, _, .symbolic (σ := σ) _ _ => by
    rw [nestedParamPipeSlots_sym_eq_nil ρ σ τ τ]; exact List.nodup_nil
  | _, _, _, _, _, .sharedStatic _ _ | _, _, _, _, _, .shared _ _ _ _
  | _, _, _, _, _, .sharedUnfold _ _ _ _ _ _ | _, _, _, _, _, .«mut» _ _ _ _ => by
    simp [nestedParamPipeSlots]
  | τ, _, _, _, _, .symProj _ _ _ hhead _ => by
    cases τ <;> simp [SymTy.isSymProjHeadDag] at hhead <;> exact List.nodup_nil
  | _, _, _, _, _, .box _ h | _, _, _, _, _, .pattern _ h => by
    simpa [nestedParamPipeSlots] using projOutputDag_nestedParamPipeSlots_nodup_one ρ h
  | _, _, _, _, _, .tuple hlist => by
    simpa [nestedParamPipeSlots] using projOutputDag_nestedParamPipeSlots_nodup_list ρ hlist
  | _, _, _, _, _, .refMutNested (τ_in := τ_in) _ _ _ _ _ _ _ _ => by
    dsimp only [nestedParamPipeSlots]
    split
    · cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp
    · simp

private theorem projOutputDag_nestedParamPipeSlots_nodup_list {Ω : SymState} (ρ : RegionVar) :
    ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDagList Ω τs vs A P S → ((nestedParamPipeSlotsList ρ τs vs).map Prod.fst).Nodup
  | _, _, _, _, _, .nil => by simp [nestedParamPipeSlotsList]
  | _, _, _, _, _, .cons hhead htail hdisj _ => by
    simp only [nestedParamPipeSlotsList, List.map_append]
    refine List.nodup_append.mpr ⟨projOutputDag_nestedParamPipeSlots_nodup_one ρ hhead,
      projOutputDag_nestedParamPipeSlots_nodup_list ρ htail, ?_⟩
    intro ℓ h1 ℓ' h2 heq; subst heq
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨⟨ℓ₁, τ₁⟩, hm1, he1⟩; dsimp only at he1; subst ℓ₁
    rcases h2 with ⟨⟨ℓ₂, τ₂⟩, hm2, he2⟩; dsimp only at he2; subst ℓ₂
    have hcl := (nestedParamPipeSlots_containsLoan ρ).1 _ _ _ _ hm1
    have hfalse := (hdisj.2 ℓ (Or.inl hcl)).1
    have htrue := (nestedParamPipeSlots_containsLoan ρ).2 _ _ _ _ hm2
    rw [hfalse] at htrue; cases htrue
end

mutual
private theorem projOutputDag_nestedParamPipeSlots_loanMut_one {Ω : SymState}
    (nt nc : Nat) (regOk : RegionVar → Bool) (ρ : RegionVar) :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDag Ω τ v A P S → τ.dagWellScoped nt nc regOk = true →
      ∀ {ℓ : LLBC.Loan} {τ_s : SymTy}, (ℓ, τ_s) ∈ nestedParamPipeSlots ρ τ v →
      ∃ ρ' τ_in, ρ' ≠ .erased ∧ regOk ρ' = true ∧ .loanMut ℓ τ_in ∈ A ρ'
  | τ, _, _, _, _, .symbolic (σ := σ) _ _, _, _, _, hm => by
    rw [nestedParamPipeSlots_sym_eq_nil ρ σ τ τ] at hm; cases hm
  | _, _, _, _, _, .sharedStatic _ _, _, _, _, hm | _, _, _, _, _, .shared _ _ _ _, _, _, _, hm
  | _, _, _, _, _, .sharedUnfold _ _ _ _ _ _, _, _, _, hm | _, _, _, _, _, .«mut» _ _ _ _, _, _, _, hm => by
    simp [nestedParamPipeSlots] at hm
  | τ, _, _, _, _, .symProj _ _ _ hhead _, _, _, _, hm => by
    cases τ <;> simp [SymTy.isSymProjHeadDag] at hhead <;> cases hm
  | _, _, _, _, _, .box _ h, hws, _, _, hm =>
    projOutputDag_nestedParamPipeSlots_loanMut_one nt nc regOk ρ h (by simpa [SymTy.dagWellScoped] using hws)
      (by simpa [nestedParamPipeSlots] using hm)
  | _, _, _, _, _, .pattern _ h, hws, _, _, hm =>
    projOutputDag_nestedParamPipeSlots_loanMut_one nt nc regOk ρ h (by simpa [SymTy.dagWellScoped] using hws)
      (by simpa [nestedParamPipeSlots] using hm)
  | _, _, _, _, _, .tuple (τs := τs) hlist, hws, _, _, hm =>
    projOutputDag_nestedParamPipeSlots_loanMut_list nt nc regOk ρ hlist
      (fun t ht => by
        rw [SymTy.dagWellScoped, List.all_eq_true] at hws
        exact hws ⟨t, ht⟩ (List.mem_attach _ _))
      (by simpa [nestedParamPipeSlots] using hm)
  | _, _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ := ℓ₀) hne _ _ _ _ _ _ _, hws, ℓ, τ_s, hm => by
    have hr_ok : regOk ρ' = true := (Bool.and_eq_true _ _).mp (by simpa [SymTy.dagWellScoped] using hws) |>.1
    dsimp only [nestedParamPipeSlots] at hm
    split at hm
    · cases hg : τ_in.giveBackSlotTy? [ρ] <;> simp [hg] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨ρ', τ_in, hne, hr_ok, List.mem_append_left _ (by simp)⟩
    · cases hm

private theorem projOutputDag_nestedParamPipeSlots_loanMut_list {Ω : SymState}
    (nt nc : Nat) (regOk : RegionVar → Bool) (ρ : RegionVar) :
    ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDagList Ω τs vs A P S → (∀ t ∈ τs, t.dagWellScoped nt nc regOk = true) →
      ∀ {ℓ : LLBC.Loan} {τ_s : SymTy}, (ℓ, τ_s) ∈ nestedParamPipeSlotsList ρ τs vs →
      ∃ ρ' τ_in, ρ' ≠ .erased ∧ regOk ρ' = true ∧ .loanMut ℓ τ_in ∈ A ρ'
  | _, _, _, _, _, .nil, _, _, _, hm => by simp [nestedParamPipeSlotsList] at hm
  | _, _, _, _, _, .cons hhead htail _ _, hall, _, _, hm => by
    simp only [nestedParamPipeSlotsList, List.mem_append] at hm
    rcases hm with h1 | h2
    · obtain ⟨ρ', τ_in, hne, hok, hmem⟩ :=
        projOutputDag_nestedParamPipeSlots_loanMut_one nt nc regOk ρ hhead (hall _ (.head _)) h1
      exact ⟨ρ', τ_in, hne, hok, List.mem_append_left _ hmem⟩
    · obtain ⟨ρ', τ_in, hne, hok, hmem⟩ :=
        projOutputDag_nestedParamPipeSlots_loanMut_list nt nc regOk ρ htail (fun t ht => hall t (.tail _ ht)) h2
      exact ⟨ρ', τ_in, hne, hok, List.mem_append_right _ hmem⟩
end

theorem projOutputDag_nestedParamPipeSlots_nodup {Ω : SymState} (ρ : RegionVar) :
    (∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDag Ω τ v A P S → ((nestedParamPipeSlots ρ τ v).map Prod.fst).Nodup) ∧
    (∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDagList Ω τs vs A P S → ((nestedParamPipeSlotsList ρ τs vs).map Prod.fst).Nodup) :=
  ⟨fun h => projOutputDag_nestedParamPipeSlots_nodup_one ρ h,
   fun h => projOutputDag_nestedParamPipeSlots_nodup_list ρ h⟩

/-- Initial `EdgeResCtx` for `initRes.state`: tracks exact `consumers` from `C.parents` and
    populates pipe `innerOut` wires via `pipeInnerOut` (`initPipeInnerOut initRes`). -/
noncomputable def initEdgeResCtx (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState)
    (pipeInnerOut : AbsId → List (LLBC.Loan × RegionVar × SymTy) := fun _ => []) :
    EdgeResCtx sc.ctx GF :=
  { consumers := fun pid =>
      if Ω.abs.any (·.id == pid) then (Ω.abs.filter (fun C => C.parents.contains pid)).map RegionAbs.id else []
    innerOut := pipeInnerOut }

/-- Non-consuming `SlotResEntry` key extractor (`[P1-B16-FIFC-1]`). -/
theorem SlotResEntry_extract_key {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy} {m : SlotValMap ctx} :
    SlotResEntry env ctx bridge L γt slotRes U k τ m ⊢@{IProp GF}
      ⌜SlotMapHasKey m (k, τ)⌝ ∗ SlotResEntry env ctx bridge L γt slotRes U k τ m := by
  unfold SlotResEntry
  iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
  isplitr
  · ipureintro; exact Option.isSome_iff_exists.mpr ⟨a, hg⟩
  · iexists a; isplitr; · ipureintro; exact ⟨hg, hrel⟩
    · iexact Hpay

/-- Concrete `InterpAbsDag` builder for `InitSymDag` + `initParamBacks sc.ctx initRes`:
    discharges `hpairs_entry` automatically from `initSymDag_inOutKeys_match` for BOTH `mainAbsIds`
    AND `pipeAbsIds` (`[P1-B1]`, zero `hPipeEmpty`!), leaving only pointwise `(L₀, slotRes₀)`
    relay coherence across main & pipe argument pairs! -/
theorem initSymDag_build_interpAbsDag (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (initRes : InitSymResult) {env₀ : SymExecEnv sc.ctx}
    (hinit : InitSymDag krate fd sc.ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (L₀ : LLBC.Loan → LLBC.Loan) (Γ₀ : SymValTypedEnv T GF Eff pc) (Γ_symB₀ : SymBValEnv)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF) (F_abs₀ : AbsId → List AbsEntryFrac)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hbacks : env₀.backs = initParamBacks sc.ctx initRes)
    (hio₀ : ∀ ℓ ∈ initRes.state.allLoans,
      env₀.innerOrigin ℓ ∈ env₀.usedOrigins ∧ ℓ ∈ env₀.usedOrigins)
    (hcoh₀ : ProjSlotTyCoherent initRes.state)
    (hmut₀ : MutLoanSlotTyCoherent sc.env L₀ (fun _ => none) initRes.state)
    (hsr₀ : SlotResEraseCoherent sc.ctx slotRes₀ L₀ (fun _ => none) (· ∈ initRes.state.allLoans))
    (hF_main_len : ∀ p ∈ initRes.mainAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 → A.entries.length = (F_abs₀ A.id).length)
    (hF_pipe_len : ∀ p ∈ initRes.pipeAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 → A.entries.length = (F_abs₀ A.id).length)
    (hMainRelay : ∀ p ∈ initRes.mainAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 →
      ∀ q ∈ (A.entries.filterMap (inSlotKeyOfEntry? p.1)).zip ((initRes.extEntries p.1).filterMap (outSlotKeyOfEntry? p.1)),
        ∀ (m_in acc : SlotValMap sc.ctx) (a : sc.ctx.carrier q.1.2) (hte : q.1.2 = q.2.2),
          m_in.getTyped? q.1.1 q.1.2 = some a →
          SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.1.1 q.1.2 m_in ⊢@{IProp GF}
            SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.2.1 q.2.2
              (acc.insert q.2.1 q.2.2 (cast (congrArg sc.ctx.carrier hte) a)))
    (hPipeRelay : ∀ p ∈ initRes.pipeAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 →
      let outTargets := (initRes.info.sig.inputs.zip initRes.paramVals).flatMap fun (t, v) =>
        nestedParamPipeSlots p.1 t v
      let outWires := outTargets.map fun (ℓ_out, τ_out) => (BackSlotKey.loanInner ℓ_out p.1, τ_out)
      ∀ q ∈ ((initRes.extEntriesPipe p.1).filterMap (inSlotKeyOfEntry? p.1)).zip outWires,
        ∀ (m_in acc : SlotValMap sc.ctx) (a : sc.ctx.carrier q.1.2) (hte : q.1.2 = q.2.2),
          m_in.getTyped? q.1.1 q.1.2 = some a →
          SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.1.1 q.1.2 m_in ⊢@{IProp GF}
            SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.2.1 q.2.2
              (acc.insert q.2.1 q.2.2 (cast (congrArg sc.ctx.carrier hte) a))) :
    ⊢@{IProp GF} InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L₀ Γ₀ Γ_symB₀ S₀ γt
      slotRes₀ (fun _ => none) (initEdgeResCtx sc initRes.state (initPipeInnerOut initRes)) []
      F_abs₀ initRes.state env₀ := by
  have hk_spec := initSymDag_inOutKeys_match hinit
  rcases initRes with ⟨info, mainPairs, pipePairs, paramVals, A_ext, P_ext, st₀⟩
  dsimp only at *
  cases hinit with
  | @mk A_out P_out _ extraLocals staticLoans
      hsig hdag hm_k hp_k hall_nd hext hparams hdl hds hextra hscope hst_nd =>
    have hnd_ord : info.outlivesDagOrder.Nodup := inferSigSlots?_outlivesDagOrder_nodup hsig
    have hord_complete : ∀ r ∈ info.sig.activeRegions, r ∈ info.outlivesDagOrder := fun r hr => by
      simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig
      rcases hsig with ⟨sig, _, heq⟩; subst heq; exact outlivesDagOrder_complete_of_isDag hdag r hr
    let Ω₀ := mkInitSymState info mainPairs pipePairs paramVals extraLocals staticLoans
      (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ)
    let res0 : InitSymResult :=
      { info := info, mainAbsIds := mainPairs, pipeAbsIds := pipePairs
        extEntries := A_ext, extEntriesPipe := P_ext, paramVals := paramVals, state := Ω₀ }
    have hnd_ids : (Ω₀.abs.map RegionAbs.id).Nodup :=
      buildDagAbsList_ids_nodup hnd_ord
        (fun ρ hρ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm_k ▸ hρ)
          exact Option.isSome_iff_exists.mpr ⟨p.2, lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp⟩)
        (fun ρ hρ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hp_k ▸ hρ)
          exact Option.isSome_iff_exists.mpr ⟨p.2, lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp⟩)
        hall_nd
    have hfind_pipe : ∀ p ∈ pipePairs, pipePairs.find? (fun q => q.2 == p.2) = some p := fun p hp => by
      have hnd_p : (pipePairs.map Prod.snd).Nodup := (List.nodup_append.mp hall_nd).2.1
      have haux : ∀ (ps : List (RegionVar × AbsId)),
          (ps.map Prod.snd).Nodup → p ∈ ps → ps.find? (fun q => q.2 == p.2) = some p := by
        intro ps; induction ps with
        | nil => intro _ hm; cases hm
        | cons q qs ih =>
          intro hnd_q hm
          rw [List.map_cons, List.nodup_cons] at hnd_q
          simp only [List.find?_cons]
          rcases List.mem_cons.mp hm with rfl | htl
          · simp
          · have hne : (q.2 == p.2) = false := beq_false_of_ne fun he => hnd_q.1 (he ▸ List.mem_map_of_mem htl)
            simp only [hne]; exact ih hnd_q.2 htl
      exact haux pipePairs hnd_p hp
    have hfind_none_not_mem : ∀ aid : AbsId, (∀ p ∈ pipePairs, p.2 ≠ aid) →
        pipePairs.find? (fun q => q.2 == aid) = none := fun aid hne => by
      rw [List.find?_eq_none]; intro q hq hb; exact hne q hq (beq_iff_eq.mp hb)
    let ectx₀ := initEdgeResCtx sc Ω₀ (initPipeInnerOut res0)
    have hwf_c₀ : EdgeResCtxWF Ω₀ ectx₀ := by
      refine ⟨hnd_ids, fun _ _ _ _ _ => .rfl, fun P hP => ?_, fun _ _ _ hk => (by cases hk), ?_, ?_,
        fun _ _ _ _ _ hp₁ _ _ _ => (by cases hp₁), fun aid haid => ?_⟩
      · have hany : Ω₀.abs.any (·.id == P.id) = true := List.any_eq_true.mpr ⟨P, hP, by simp⟩
        refine ⟨by dsimp only [ectx₀, initEdgeResCtx]; rw [hany]; simp only [↓reduceIte]
                   exact hnd_ids.sublist (List.Sublist.map _ List.filter_sublist),
          fun cid => by dsimp only [ectx₀, initEdgeResCtx]; rw [hany]; simp only [↓reduceIte, List.mem_map, List.mem_filter, List.contains_iff_mem]
                        exact ⟨fun ⟨C, ⟨hC, hm⟩, hid⟩ => ⟨C, hC, hid, hm⟩, fun ⟨C, hC, hid, hm⟩ => ⟨C, ⟨hC, hm⟩, hid⟩⟩⟩
      · have : (Ω₀.abs.flatMap fun A => ectx₀.inWiresOf A.id) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro _ _; rfl
        rw [this]; simp
      · have hnd_pipe_fst : (pipePairs.map Prod.fst).Nodup := by
          rw [hp_k]; exact info.sig.nestedInnerRegions_nodup
        have hstep_map : ∀ (As : List RegionAbs),
            (As.map RegionAbs.id).Nodup →
            (∀ A ∈ As, ∀ p ∈ pipePairs, A.id = p.2 →
              ((ectx₀.outWiresOf A.id).map Prod.fst).Nodup ∧
              ∀ k ∈ (ectx₀.outWiresOf A.id).map Prod.fst, ∃ ℓ, k = .loanInner ℓ p.1) →
            (∀ A ∈ As, (∀ p ∈ pipePairs, A.id ≠ p.2) → ectx₀.outWiresOf A.id = []) →
            ((As.flatMap fun A => ectx₀.outWiresOf A.id).map Prod.fst).Nodup := by
          intro As; induction As with
          | nil => intro _ _ _; simp
          | cons A As ih =>
            intro hndA hpipeA hmainA
            rw [List.map_cons, List.nodup_cons] at hndA
            simp only [List.flatMap_cons, List.map_append]
            refine List.nodup_append.mpr ⟨?_, ih hndA.2 (fun B hB => hpipeA B (.tail _ hB)) (fun B hB => hmainA B (.tail _ hB)), ?_⟩
            · cases hf : pipePairs.find? (fun q => q.2 == A.id) with
              | none =>
                have hnone : ∀ p ∈ pipePairs, A.id ≠ p.2 := fun p hp he => by
                  have h1 := List.find?_eq_none.mp hf p hp; exact absurd (beq_iff_eq.mpr he.symm) h1
                rw [hmainA A (.head _) hnone]; simp
              | some p =>
                have hp := List.mem_of_find?_eq_some hf
                have hid := (beq_iff_eq.mp (List.find?_some (p := fun (q : RegionVar × AbsId) => q.2 == A.id) hf)).symm
                exact (hpipeA A (.head _) p hp hid).1
            · intro k hk1 k' hk2 heq; subst heq
              cases hf : pipePairs.find? (fun q => q.2 == A.id) with
              | none =>
                have hnone : ∀ p ∈ pipePairs, A.id ≠ p.2 := fun p hp he => by
                  have h1 := List.find?_eq_none.mp hf p hp; exact absurd (beq_iff_eq.mpr he.symm) h1
                rw [hmainA A (.head _) hnone] at hk1; simp at hk1
              | some p =>
                have hp := List.mem_of_find?_eq_some hf
                have hid := (beq_iff_eq.mp (List.find?_some (p := fun (q : RegionVar × AbsId) => q.2 == A.id) hf)).symm
                obtain ⟨ℓ, rfl⟩ := (hpipeA A (.head _) p hp hid).2 k hk1
                rw [List.mem_map] at hk2; rcases hk2 with ⟨⟨k₀, τ₀⟩, hm_fl, rfl⟩
                rw [List.mem_flatMap] at hm_fl; rcases hm_fl with ⟨B, hB, hmB⟩
                cases hfB : pipePairs.find? (fun q => q.2 == B.id) with
                | none =>
                  have hnone : ∀ q ∈ pipePairs, B.id ≠ q.2 := fun q hq he => by
                    have h1 := List.find?_eq_none.mp hfB q hq; exact absurd (beq_iff_eq.mpr he.symm) h1
                  rw [hmainA B (.tail _ hB) hnone] at hmB; cases hmB
                | some q =>
                  have hq := List.mem_of_find?_eq_some hfB
                  have hidB := (beq_iff_eq.mp (List.find?_some (p := fun (q : RegionVar × AbsId) => q.2 == B.id) hfB)).symm
                  obtain ⟨ℓ', hkq⟩ := (hpipeA B (.tail _ hB) q hq hidB).2 (.loanInner ℓ p.1) (List.mem_map_of_mem (f := Prod.fst) hmB)
                  injection hkq with _ hr_eq
                  have hpq : p = q := by
                    have hne_id : A.id ≠ B.id := fun h => hndA.1 (h ▸ List.mem_map_of_mem hB)
                    have hne_fst : p.1 ≠ q.1 := fun h => by
                      have haux : ∀ (ps : List (RegionVar × AbsId)),
                          (ps.map Prod.fst).Nodup → p ∈ ps → q ∈ ps → False := by
                        intro ps; induction ps with
                        | nil => intro _ hp0 _; cases hp0
                        | cons z zs ihz =>
                          intro hnd_z hp0 hq0
                          rw [List.map_cons, List.nodup_cons] at hnd_z
                          rcases List.mem_cons.mp hp0 with rfl | hp' <;> rcases List.mem_cons.mp hq0 with rfl | hq'
                          · exact hne_id (hid.trans hidB.symm)
                          · exact hnd_z.1 (h ▸ List.mem_map_of_mem hq')
                          · exact hnd_z.1 (h.symm ▸ List.mem_map_of_mem hp')
                          · exact ihz hnd_z.2 hp' hq'
                      exact haux pipePairs hnd_pipe_fst hp hq
                    exact absurd hr_eq hne_fst
                  subst hpq; exact hndA.1 (by rw [hid, ← hidB]; exact List.mem_map_of_mem hB)
        refine hstep_map Ω₀.abs hnd_ids (fun A _ p hp hid => ?_) (fun A _ hnone => ?_)
        · dsimp only [ectx₀, initEdgeResCtx, EdgeResCtx.outWiresOf, initPipeInnerOut]
          rw [hid, hfind_pipe p hp]; dsimp only [List.map]
          rw [List.append_nil, List.map_map, List.map_map]
          have hmf : ((Prod.fst ∘ fun (x : LLBC.Loan × RegionVar × SymTy) => (BackSlotKey.loanInner x.1 x.2.1, x.2.2)) ∘
              fun (x : LLBC.Loan × SymTy) => (x.1, p.1, x.2)) =
              (fun ℓ => BackSlotKey.loanInner ℓ p.1) ∘ Prod.fst := rfl
          refine ⟨?_, fun k hk => ?_⟩
          · rw [hmf, ← List.map_map]
            refine fn_nodup_map_of_inj (fun _ _ h => by injection h) ?_
            have hnod_list := (projOutputDag_nestedParamPipeSlots_nodup p.1).2 hparams
            rw [zip_nestedParamPipeSlotsList_eq p.1 hparams.length_eq.symm]; exact hnod_list
          · rw [hmf, List.mem_map] at hk; rcases hk with ⟨⟨ℓ, _⟩, _, rfl⟩; exact ⟨ℓ, rfl⟩
        · dsimp only [ectx₀, initEdgeResCtx, EdgeResCtx.outWiresOf, initPipeInnerOut]
          rw [hfind_none_not_mem A.id (fun p hp he => hnone p hp he.symm)]; rfl
      · have hany : Ω₀.abs.any (·.id == aid) = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨B, hB, heq⟩ := List.any_eq_true.mp h; exact haid ⟨B, hB, beq_iff_eq.mp heq⟩
        have hnone_p : pipePairs.find? (fun q => q.2 == aid) = none := hfind_none_not_mem aid fun p hp heq => by
          have hni : p.1 ∈ info.sig.nestedInnerRegions := hp_k ▸ List.mem_map_of_mem hp
          exact haid ⟨_, buildDagAbsList_mem_pipe (hord_complete p.1 (info.sig.nestedInnerRegions_subset _ hni)) hni, by
            have := lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp
            dsimp only [Option.getD]; rw [this]; exact heq⟩
        exact ⟨by dsimp only [ectx₀, initEdgeResCtx]; rw [hany]; rfl, rfl,
          by dsimp only [ectx₀, initEdgeResCtx, initPipeInnerOut]; rw [hnone_p], rfl, rfl, rfl⟩
    let cl_m (ρ : RegionVar) (Aq : RegionAbs) : LocalBackClosure sc.ctx :=
      fun m => pure (((Aq.entries.filterMap (inSlotKeyOfEntry? ρ)).zip
        ((A_ext ρ).filterMap (outSlotKeyOfEntry? ρ))).foldl (fun acc ((k_in, ty_in), (k_out, ty_out)) =>
        match m.getTyped? k_in ty_in with
        | some a => if h : ty_in = ty_out then acc.insert k_out ty_out (cast (congrArg sc.ctx.carrier h) a)
                    else if he : ty_in.eraseSlotTy = ty_out.eraseSlotTy then acc.insert k_out ty_out (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a)
                    else acc
        | none => acc) (SlotValMap.empty sc.ctx))
    let cl_p (ρ : RegionVar) : LocalBackClosure sc.ctx :=
      fun m => pure ((((P_ext ρ).filterMap (inSlotKeyOfEntry? ρ)).zip
        ((info.sig.inputs.zip paramVals).flatMap fun (t, v) => nestedParamPipeSlots ρ t v)).foldl
        (fun acc ((k_in, ty_in), (ℓ_out, ty_out)) =>
          match m.getTyped? k_in ty_in with
          | some a => if h : ty_in = ty_out then acc.insert (.loanInner ℓ_out ρ) ty_out (cast (congrArg sc.ctx.carrier h) a)
                      else if he : ty_in.eraseSlotTy = ty_out.eraseSlotTy then acc.insert (.loanInner ℓ_out ρ) ty_out (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a)
                      else acc
          | none => acc) (SlotValMap.empty sc.ctx))
    let step_m (b : AbsId → LocalBackClosure sc.ctx) (q : RegionVar × AbsId) : AbsId → LocalBackClosure sc.ctx :=
      match Ω₀.findAbs? q.2 with
      | none => b
      | some Aq => fun i => if i == q.2 then cl_m q.1 Aq else b i
    let step_p (b : AbsId → LocalBackClosure sc.ctx) (q : RegionVar × AbsId) : AbsId → LocalBackClosure sc.ctx :=
      fun i => if i == q.2 then cl_p q.1 else b i
    have hfold_m_ne : ∀ (aid : AbsId) (ps : List (RegionVar × AbsId)) (acc : AbsId → LocalBackClosure sc.ctx),
        (∀ q ∈ ps, q.2 ≠ aid) → (ps.foldl step_m acc) aid = acc aid := by
      intro aid ps; induction ps with
      | nil => intro _ _; rfl
      | cons q qs ih =>
        intro acc hne; rw [List.foldl_cons, ih _ (fun z hz => hne z (.tail _ hz))]
        dsimp only [step_m]
        cases Ω₀.findAbs? q.2 with
        | none => rfl
        | some _ => simp [beq_false_of_ne (hne q (.head _)).symm]
    have hfold_p_ne : ∀ (aid : AbsId) (ps : List (RegionVar × AbsId)) (acc : AbsId → LocalBackClosure sc.ctx),
        (∀ q ∈ ps, q.2 ≠ aid) → (ps.foldl step_p acc) aid = acc aid := by
      intro aid ps; induction ps with
      | nil => intro _ _; rfl
      | cons q qs ih =>
        intro acc hne; rw [List.foldl_cons, ih _ (fun z hz => hne z (.tail _ hz))]
        dsimp only [step_p]; simp [beq_false_of_ne (hne q (.head _)).symm]
    let emptyBacks : AbsId → LocalBackClosure sc.ctx := fun _ _ => pure (SlotValMap.empty sc.ctx)
    have hbacks_eq : env₀.backs = pipePairs.foldl step_p (mainPairs.foldl step_m emptyBacks) := by
      rw [hbacks]; unfold initParamBacks
      dsimp only [step_p, step_m, cl_p, cl_m, Ω₀, emptyBacks]
      congr 1
      · funext b ⟨ρ, id_p⟩ i; dsimp only
        by_cases h : (i == id_p) = true
        · simp only [h, ↓reduceIte]; funext m; congr 1; congr 1
          funext acc ⟨⟨k_in, ty_in⟩, ⟨ℓ_out, ty_out⟩⟩; dsimp only
          cases m.getTyped? k_in ty_in <;> rfl
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
      · congr 1; funext b ⟨ρ, id_m⟩; dsimp only
        cases (mkInitSymState info mainPairs pipePairs paramVals extraLocals staticLoans
          (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ)).findAbs? id_m with
        | none => rfl
        | some A_m =>
          funext i; by_cases h : (i == id_m) = true
          · simp only [h, ↓reduceIte]; funext m; congr 1; congr 1
            funext acc ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩; dsimp only
            cases m.getTyped? k_in ty_in <;> rfl
          · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hfr₀ : ∀ aid, Ω₀.AbsIdFresh aid → env₀.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) := by
      intro aid haid; rw [hbacks_eq]
      rw [hfold_p_ne aid pipePairs _ (fun p hp heq => by
        have hni : p.1 ∈ info.sig.nestedInnerRegions := hp_k ▸ List.mem_map_of_mem hp
        exact haid ⟨_, buildDagAbsList_mem_pipe (hord_complete p.1 (info.sig.nestedInnerRegions_subset _ hni)) hni, by
          have := lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp; dsimp only [Option.getD]; rw [this]; exact heq⟩)]
      exact hfold_m_ne aid mainPairs _ (fun p hp heq =>
        haid ⟨_, buildDagAbsList_mem_main (hm_k ▸ List.mem_map_of_mem hp), by
          have := lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp; dsimp only [Option.getD]; rw [this]; exact heq⟩)
    have hfold_lookup_main : ∀ (p : RegionVar × AbsId) (A_m : RegionAbs), p ∈ mainPairs → Ω₀.findAbs? p.2 = some A_m →
        env₀.backs p.2 = cl_m p.1 A_m := fun p A_m hp hfa => by
      rw [hbacks_eq, hfold_p_ne p.2 pipePairs _ (fun q hq heq =>
        (List.nodup_append.mp hall_nd).2.2 p.2 (List.mem_map_of_mem hp) q.2 (List.mem_map_of_mem hq) heq.symm)]
      have hhit : ∀ (ps : List (RegionVar × AbsId)) (acc : AbsId → LocalBackClosure sc.ctx),
          (ps.map Prod.snd).Nodup → p ∈ ps → (ps.foldl step_m acc) p.2 = cl_m p.1 A_m := by
        intro ps; induction ps with
        | nil => intro _ _ hm; cases hm
        | cons q qs ih =>
          intro acc hnd_s hm; rw [List.map_cons, List.nodup_cons] at hnd_s
          rw [List.foldl_cons]
          rcases List.mem_cons.mp hm with rfl | htl
          · rw [hfold_m_ne p.2 qs _ (fun z hz heq => hnd_s.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) hz))]
            dsimp only [step_m]; rw [hfa]; simp
          · exact ih _ hnd_s.2 htl
      exact hhit mainPairs (fun _ _ => pure (SlotValMap.empty sc.ctx)) (List.nodup_append.mp hall_nd).1 hp
    have hfold_lookup_pipe : ∀ (p : RegionVar × AbsId), p ∈ pipePairs →
        env₀.backs p.2 = cl_p p.1 := fun p hp => by
      rw [hbacks_eq]
      have hhit : ∀ (ps : List (RegionVar × AbsId)) (acc : AbsId → LocalBackClosure sc.ctx),
          (ps.map Prod.snd).Nodup → p ∈ ps → (ps.foldl step_p acc) p.2 = cl_p p.1 := by
        intro ps; induction ps with
        | nil => intro _ _ hm; cases hm
        | cons q qs ih =>
          intro acc hnd_s hm; rw [List.map_cons, List.nodup_cons] at hnd_s
          rw [List.foldl_cons]
          rcases List.mem_cons.mp hm with rfl | htl
          · rw [hfold_p_ne p.2 qs _ (fun z hz heq => hnd_s.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) hz))]
            dsimp only [step_p]; simp
          · exact ih _ hnd_s.2 htl
      exact hhit pipePairs (mainPairs.foldl step_m (fun _ _ => pure (SlotValMap.empty sc.ctx)))
        (List.nodup_append.mp hall_nd).2.1 hp
    have hwire_orig : ∀ A ∈ Ω₀.abs, ∀ o r τ,
        (o, r, τ) ∈ ectx₀.innerIn A.id ++ ectx₀.innerOut A.id ++ ectx₀.outerPipeIn A.id ++ ectx₀.outerPipeOut A.id →
        o ∈ env₀.usedOrigins := fun A _ o r τ hm => by
      dsimp only [ectx₀, initEdgeResCtx, initPipeInnerOut] at hm
      simp only [List.nil_append, List.append_nil] at hm
      cases hf : pipePairs.find? (fun p => p.2 == A.id) with
      | none => rw [hf] at hm; cases hm
      | some p =>
        rw [hf] at hm; rcases p with ⟨ρ, id_p⟩; dsimp only at hm
        rw [List.mem_map] at hm; rcases hm with ⟨⟨ℓ_out, τ_out⟩, hslot, heq⟩
        injection heq with ho _; subst ho
        rw [zip_nestedParamPipeSlotsList_eq ρ hparams.length_eq.symm] at hslot
        have hws_in : ∀ t ∈ info.sig.inputs,
            t.dagWellScoped fd.generics.numTypes fd.generics.numTraitClauses
              (fun | .erased => true | .free rid => rid < fd.generics.numRegions && info.sig.activeRegions.contains (.free rid) | .bound _ _ | .body _ => false) = true := by
          dsimp only [SymFunSig.dagWellScopedFor] at hscope
          have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hscope).1).1).2
          exact List.all_eq_true.mp h1
        obtain ⟨ρ', τ_in, hne', hreg', hlm⟩ :=
          projOutputDag_nestedParamPipeSlots_loanMut_list _ _ _ ρ hparams hws_in hslot
        have hact' : ρ' ∈ info.sig.activeRegions := by
          cases ρ' with
          | erased => exact absurd rfl hne'
          | free rid => exact List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hreg').2
          | bound _ _ | body _ => cases hreg'
        have hAm : ∃ B ∈ Ω₀.abs, .loanMut ℓ_out τ_in ∈ B.entries :=
          ⟨_, buildDagAbsList_mem_main (hord_complete ρ' hact'), List.mem_append_right _ hlm⟩
        obtain ⟨B, hB, heB⟩ := hAm
        refine (hio₀ ℓ_out ?_).2
        dsimp only [SymState.allLoans]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨.loanMut ℓ_out τ_in, heB, by simp [loansInAbsEntry]⟩⟩)
    unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c₀, HandoffEdgesWF.nil _, hEnv, hcoh₀, hmut₀, hsr₀, hfr₀,
        fun ℓ hℓ => (hio₀ ℓ hℓ).1, hwire_orig, (fun _ _ _ hk => (by cases hk))⟩
    · refine fn_bigSepL_of_mem fun A hA => ?_
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, hni, hA_eq⟩ | ⟨ρ, hρ, hA_eq⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hp_k ▸ hni)
        have hlk_p := lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp
        have hAid_p : A.id = p.2 := by rw [hA_eq]; dsimp only [Option.getD]; rw [hlk_p]
        obtain ⟨A_p, hAp, hid_p, hin_eq, hout_nil, hlen_p, hty_p⟩ := hk_spec.2 p hp
        have hAeq : A = A_p := fn_abs_eq_of_id_eq hnd_ids hA hAp (hAid_p.trans hid_p.symm)
        subst hAeq
        let inKeys := (P_ext p.1).filterMap (inSlotKeyOfEntry? p.1)
        let outTargets := (info.sig.inputs.zip paramVals).flatMap fun (t, v) => nestedParamPipeSlots p.1 t v
        let outWires : List (BackSlotKey × SymTy) := outTargets.map fun (ℓ_out, τ_out) => (.loanInner ℓ_out p.1, τ_out)
        let pairs := inKeys.zip outWires
        let step : SlotValMap sc.ctx → SlotValMap sc.ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap sc.ctx :=
          fun m_in acc ((k_in, ty_in), (k_out, ty_out)) =>
            match m_in.getTyped? k_in ty_in with
            | some a => if h : ty_in = ty_out then acc.insert k_out ty_out (cast (congrArg sc.ctx.carrier h) a) else acc
            | none => acc
        have hlen_w : inKeys.length = outWires.length := by rw [List.length_map]; exact hlen_p
        have hty_w : ∀ q ∈ pairs, q.1.2 = q.2.2 := fun q hq => by
          rcases q with ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩
          have haux : ∀ (xs : List (BackSlotKey × SymTy)) (ys : List (LLBC.Loan × SymTy)),
              (∀ z ∈ xs.zip ys, z.1.2 = z.2.2) →
              ∀ w ∈ xs.zip (ys.map fun (ℓ_o, τ_o) => (BackSlotKey.loanInner ℓ_o p.1, τ_o)), w.1.2 = w.2.2 := by
            intro xs; induction xs with
            | nil => intro ys _ w hw; cases ys <;> simp at hw
            | cons x xs ih =>
              intro ys hz w hw; cases ys with
              | nil => simp at hw
              | cons y ys =>
                simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hw
                rcases hw with rfl | htl
                · exact hz _ (.head _)
                · exact ih ys (fun z hz' => hz z (.tail _ hz')) w htl
          exact haux inKeys outTargets hty_p _ hq
        have hback_eq : env₀.backs A.id = fun m_in => pure (pairs.foldl (step m_in) (SlotValMap.empty sc.ctx)) := by
          rw [hAid_p, hfold_lookup_pipe p hp]
          funext m_in; dsimp only [cl_p]; congr 1
          have hfold_zip : ∀ (xs : List (BackSlotKey × SymTy)) (ys : List (LLBC.Loan × SymTy)) (acc₀ : SlotValMap sc.ctx),
              (∀ z ∈ xs.zip ys, z.1.2 = z.2.2) →
              (xs.zip ys).foldl (fun acc ((k_in, ty_in), (ℓ_out, ty_out)) =>
                match m_in.getTyped? k_in ty_in with
                | some a => if h : ty_in = ty_out then acc.insert (.loanInner ℓ_out p.1) ty_out (cast (congrArg sc.ctx.carrier h) a)
                            else if he : ty_in.eraseSlotTy = ty_out.eraseSlotTy then acc.insert (.loanInner ℓ_out p.1) ty_out (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a)
                            else acc
                | none => acc) acc₀ =
              (xs.zip (ys.map fun (ℓ_out, τ_out) => (BackSlotKey.loanInner ℓ_out p.1, τ_out))).foldl (step m_in) acc₀ := by
            intro xs; induction xs with
            | nil => intro ys acc₀ _; cases ys <;> rfl
            | cons x xs ih =>
              intro ys acc₀ hz; cases ys with
              | nil => rfl
              | cons y ys =>
                simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
                have hte : x.2 = y.2 := hz _ (.head _)
                refine Eq.trans ?_ (ih ys _ (fun z hz' => hz z (.tail _ hz')))
                congr 1
                dsimp only [step]
                cases m_in.getTyped? x.1 x.2 <;> simp only [hte, ↓reduceDIte]
          exact hfold_zip inKeys outTargets (SlotValMap.empty sc.ctx) hty_p
        have hpin : (pairs.map Prod.fst).Perm (absInKeys A ++ ectx₀.inWiresOf A.id) := by
          have hin_w : ectx₀.inWiresOf A.id = [] := rfl
          rw [← hin_eq, hin_w, List.append_nil, List.map_fst_zip (by omega)]
        have hout_ectx : ectx₀.outWiresOf A.id = outWires := by
          dsimp only [ectx₀, initEdgeResCtx, EdgeResCtx.outWiresOf, initPipeInnerOut]
          rw [hAid_p, hfind_pipe p hp]; dsimp only [List.map]
          rw [List.append_nil, List.map_map]; rfl
        have hpout : (absOutKeys A ++ ectx₀.outWiresOf A.id).Perm (pairs.map Prod.snd) := by
          rw [hout_nil, List.nil_append, hout_ectx, List.map_snd_zip (by omega)]
        have hnd_out : ((pairs.map Prod.snd).map Prod.fst).Nodup := by
          rw [List.map_snd_zip (by omega)]
          dsimp only [outWires, outTargets]; rw [List.map_map]
          have hmf : (Prod.fst ∘ fun (x : LLBC.Loan × SymTy) => (BackSlotKey.loanInner x.1 p.1, x.2)) =
              (fun ℓ => BackSlotKey.loanInner ℓ p.1) ∘ Prod.fst := rfl
          rw [hmf, ← List.map_map]
          refine fn_nodup_map_of_inj (fun _ _ h => by injection h) ?_
          have hnod_list := (projOutputDag_nestedParamPipeSlots_nodup p.1).2 hparams
          rw [zip_nestedParamPipeSlotsList_eq p.1 hparams.length_eq.symm]; exact hnod_list
        have hne_edge : ∀ q ∈ pairs, ∀ q₁ r s, q.2.1 ≠ .edge q₁ r s := fun q hq q₁ r s h => by
          have hm2 := (List.of_mem_zip hq).2
          rw [List.mem_map] at hm2; rcases hm2 with ⟨_, _, heq⟩; rw [← heq] at h; cases h
        refine fn_ownAbsDagEntry_of_initParamBack_pairs sc.env sc.ctx sc.bridge sc.MSpecs L₀ Γ₀ Γ_symB₀ S₀ γt slotRes₀
          ectx₀ env₀ [] A (F_abs₀ A.id) pairs step (hF_pipe_len p hp A hA hAid_p)
          hpin hpout hnd_out hne_edge (fun _ _ _ => by dsimp only [ectx₀, initEdgeResCtx]; itrivial) rfl hback_eq
          (fun m_in acc q k hne => by
            rcases q with ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩; dsimp only [step]
            cases m_in.getTyped? k_in ty_in with
            | none => rfl
            | some a => split; simp [SlotValMap.insert, beq_false_of_ne hne]; rfl)
          (fun m_in acc q hq => by
            iintro Hs
            icases SlotResEntry_extract_key $$ Hs with ⟨%hhas, Hs⟩
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hhas
            have hte : q.1.2 = q.2.2 := hty_w _ hq
            have hpr := hPipeRelay p hp A hA hAid_p q hq m_in acc a hte ha
            rcases q with ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩
            dsimp only at ha hte hpr
            have heq_map : step m_in acc ((k_in, ty_in), (k_out, ty_out)) =
                acc.insert k_out ty_out (cast (congrArg sc.ctx.carrier hte) a) := by
              subst hte; simp only [step, ha, ↓reduceDIte]
            rw [heq_map]; iapply hpr; iexact Hs)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm_k ▸ hρ)
        have hlk_m := lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp
        have hAid_m : A.id = p.2 := by rw [hA_eq]; dsimp only [Option.getD]; rw [hlk_m]
        have hfind : Ω₀.findAbs? p.2 = some A := by
          have hfind_list : ∀ (xs : List RegionAbs), (xs.map RegionAbs.id).Nodup → A ∈ xs → A.id = p.2 →
              xs.find? (fun X => X.id == p.2) = some A := by
            intro xs; induction xs with | nil => intro _ hm; cases hm | cons B Bs ih =>
              intro hnd_x hm hid_x; simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_x
              simp only [List.find?_cons]
              rcases List.mem_cons.mp hm with rfl | htl
              · simp [hid_x]
              · have hne : B.id ≠ p.2 := fun hb => hnd_x.1 ⟨A, htl, hid_x.trans hb.symm⟩
                simp [beq_false_of_ne hne, ih hnd_x.2 htl hid_x]
          exact hfind_list Ω₀.abs hnd_ids hA hAid_m
        obtain ⟨A_m, hAm, hid_m, hin_eq, hout_eq, hlen_io, hty_io, hnd_out⟩ := hk_spec.1 p hp
        have hAeq : A = A_m := fn_abs_eq_of_id_eq hnd_ids hA hAm (hAid_m.trans hid_m.symm)
        subst hAeq
        let inKeys := A.entries.filterMap (inSlotKeyOfEntry? p.1)
        let outKeys := (A_ext p.1).filterMap (outSlotKeyOfEntry? p.1)
        have hlen_k : inKeys.length = outKeys.length := hlen_io
        let pairs := inKeys.zip outKeys
        let step : SlotValMap sc.ctx → SlotValMap sc.ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap sc.ctx :=
          fun m_in acc ((k_in, ty_in), (k_out, ty_out)) =>
            match m_in.getTyped? k_in ty_in with
            | some a => if h : ty_in = ty_out then acc.insert k_out ty_out (cast (congrArg sc.ctx.carrier h) a) else acc
            | none => acc
        have hback_eq : env₀.backs A.id = fun m_in => pure (pairs.foldl (step m_in) (SlotValMap.empty sc.ctx)) := by
          rw [hAid_m, hfold_lookup_main p A hp hfind]
          funext m_in; dsimp only [cl_m]; congr 1
          refine fn_foldl_congr (fun acc q hq => ?_) _
          rcases q with ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩
          have hte : ty_in = ty_out := hty_io _ hq
          dsimp only [step]
          cases m_in.getTyped? k_in ty_in <;> simp only [hte, ↓reduceDIte]
        have hmain_not_pipe : ∀ q ∈ pipePairs, q.2 ≠ A.id := fun q hq he =>
          (List.nodup_append.mp hall_nd).2.2 p.2 (List.mem_map_of_mem hp) q.2 (List.mem_map_of_mem hq) (hAid_m ▸ he.symm)
        have hpin : (pairs.map Prod.fst).Perm (absInKeys A ++ ectx₀.inWiresOf A.id) := by
          have hin_w : ectx₀.inWiresOf A.id = [] := rfl
          rw [← hin_eq, hin_w, List.append_nil]
          have hm : (inKeys.zip outKeys).map Prod.fst = inKeys := List.map_fst_zip (by omega)
          rw [hm]
        have hpout : (absOutKeys A ++ ectx₀.outWiresOf A.id).Perm (pairs.map Prod.snd) := by
          have hout_nil : ectx₀.outWiresOf A.id = [] := by
            dsimp only [ectx₀, initEdgeResCtx, EdgeResCtx.outWiresOf, initPipeInnerOut]
            rw [hfind_none_not_mem A.id hmain_not_pipe]; rfl
          rw [← hout_eq, hout_nil, List.append_nil]
          have hm : (inKeys.zip outKeys).map Prod.snd = outKeys := List.map_snd_zip (by omega)
          rw [hm]
        have hne_edge : ∀ q ∈ pairs, ∀ q₁ r s, q.2.1 ≠ .edge q₁ r s := fun q hq q₁ r s h => by
          have hmem2 := List.of_mem_zip hq |>.2
          rw [List.mem_filterMap] at hmem2; rcases hmem2 with ⟨e, he, hok⟩
          rcases (initExternDagList_entry_shapes hext).1 p.1 e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, τ, rfl⟩
          · simp only [outSlotKeyOfEntry?, Option.some.injEq] at hok; rw [← hok] at h; cases h
          · simp [outSlotKeyOfEntry?] at hok
          · simp only [outSlotKeyOfEntry?, Option.map_eq_some_iff] at hok
            rcases hok with ⟨_, _, hok⟩; rw [← hok] at h; cases h
        refine fn_ownAbsDagEntry_of_initParamBack_pairs sc.env sc.ctx sc.bridge sc.MSpecs L₀ Γ₀ Γ_symB₀ S₀ γt slotRes₀
          ectx₀ env₀ [] A (F_abs₀ A.id) pairs step (hF_main_len p hp A hA hAid_m)
          hpin hpout (by rwa [List.map_snd_zip (by omega)]) hne_edge
          (fun _ _ _ => by dsimp only [ectx₀, initEdgeResCtx]; itrivial) rfl hback_eq
          (fun m_in acc q k hne => by
            rcases q with ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩; dsimp only [step]
            cases m_in.getTyped? k_in ty_in with
            | none => rfl
            | some a => split; simp [SlotValMap.insert, beq_false_of_ne hne]; rfl)
          (fun m_in acc q hq => by
            iintro Hs
            icases SlotResEntry_extract_key $$ Hs with ⟨%hhas, Hs⟩
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hhas
            have hte : q.1.2 = q.2.2 := hty_io _ hq
            have hmr := hMainRelay p hp A hA hAid_m q hq m_in acc a hte ha
            rcases q with ⟨⟨k_in, ty_in⟩, ⟨k_out, ty_out⟩⟩
            dsimp only at ha hte hmr
            have heq_map : step m_in acc ((k_in, ty_in), (k_out, ty_out)) =
                acc.insert k_out ty_out (cast (congrArg sc.ctx.carrier hte) a) := by
              subst hte; simp only [step, ha, ↓reduceDIte]
            rw [heq_map]; iapply hmr; iexact Hs)

end InitSymDagDagBuild

end Aeneas.IrisWP
