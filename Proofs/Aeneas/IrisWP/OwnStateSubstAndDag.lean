/-
  Substitutions (`substSymB`) & DAG Forwarders (`aliasInnerLoan`, `mintFreshLoan`,
  `absPerm`, `splitPendingMutBorrow*`) (`Aeneas.IrisWP.OwnStateSubstAndDag`, Milestone `M47` Part 2 / Barrier `B3a`).

  Imports `OwnStateSubstAndDagCore` (`substLoan` & `substSymB` base lemmas) alongside
  `OwnStateDagSplitPending`, keeping every `.lean` file cleanly `≤ 2,100` LoC with `0` banned tokens.
-/
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDagCore
import Proofs.Aeneas.IrisWP.OwnStateDagSplitPending

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ZeroUnfoldSubstAndSplit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Full-state `substSymB σ_new σ_old` preservation (`StateRelStepWithEnv.substSymB`):
    evacuates any retired `σ_new ∈ wit.complSyms` via `CharonStateInterpBody_evacuateComplSym`,
    then maps `.symB σ_old ↦ .symB σ_new` across all 16 conjuncts using `InterpAbsDag_renameSymBKey`
    and R3 `InterpAbsShrDag_substSymB`. -/
theorem CharonStateInterpBody_substSymB
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {σ_new σ_old : SymId} {ty : SymTy} {a : sc.ctx.carrier ty}
    (hfresh : Ω.SymFresh σ_new)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old))
    (hcoh' : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      let Γ_symB' := match wit₁.Γ_symB.get? σ_old with
        | some e => wit₁.Γ_symB.insert σ_new e | none => wit₁.Γ_symB.erase σ_new
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        ((Ω.substSymB σ_new σ_old).crateStaticView sc.sglob) wit₁.Γ Γ_symB' wit₁.S wit₁.L
        ((env_exec.insertVal σ_new ty a).renameSymBKey σ_new σ_old))
    (hinj' : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      RootLoanMapInj sc.ext ((Ω.substSymB σ_new σ_old).crateStaticView sc.sglob) sc.sglob wit₁.L)
    (hbdp' : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit₁.llbcLoc wit₁.llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit₁.llbcLoc wit₁.llbcAnon (Ω.substSymB σ_new σ_old))
    (hhosted_tr : ∀ (ℓ_r : LLBC.Loan) (h : SymHole) (snap : SymVal),
      h.read? Ω = some (.loanShr ℓ_r snap) →
      ∃ h' : SymHole, h'.read? (Ω.substSymB σ_new σ_old) = some (.loanShr ℓ_r (snap.substSymB σ_new σ_old)) ∧
        snap.containsSymB σ_new = false)
    (hfr_led : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      ∀ e ∈ wit₁.ledger.entries, e.snap.containsSymB σ_new = false ∧ e.snap.containsSymB σ_old = false) :
    let env' := (env_exec.insertVal σ_new ty a).renameSymBKey σ_new σ_old
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substSymB σ_new σ_old) env',
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.S = wit.S ∧ wit'.U = wit.U ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.F_abs = wit.F_abs ∧
          wit'.slotRes = wit.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old) ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substSymB σ_new σ_old) env' wit' := by
  intro env'
  refine (CharonStateInterpBody_evacuateComplSym sc γt γf fr Ω env_exec wit hfresh).trans ?_
  iintro ⟨%wit₁, %⟨hnot_comp, hL1, hΓ1, hS1, hFl1, hFa1, hFabs1, hec1, hed1, hU1, hsr1, hsrq1, hlt1, hexr1⟩, Hb⟩
  irevert Hb; unfold CharonStateInterpBody
  iintro ⟨%hwf1, %hcoh1, %hinj1, %⟨hwire1, hpin_all1, huns1⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  have hfr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → v.containsSymB σ_new = false := fun x v hx =>
    Bool.eq_false_iff.mpr fun hc => hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hc⟩)))
  have hfr_an : ∀ u v, Ω.getAnon? u = some v → v.containsSymB σ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hc⟩))))
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → s ≠ σ_new :=
    fun A hA e he s hs heq => hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (heq ▸ os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))))
  let Γ_symB' := match wit₁.Γ_symB.get? σ_old with
    | some e => wit₁.Γ_symB.insert σ_new e | none => wit₁.Γ_symB.erase σ_new
  have hΓB_new : Γ_symB'.get? σ_new = wit₁.Γ_symB.get? σ_old := by
    dsimp only [Γ_symB']; cases hget : wit₁.Γ_symB.get? σ_old with
    | none => exact os_symB_get?_erase_self wit₁.Γ_symB σ_new
    | some e => exact SymBValEnv.get?_insert_self wit₁.Γ_symB σ_new e
  have hΓB_ne : ∀ s, s ≠ σ_new → Γ_symB'.get? s = wit₁.Γ_symB.get? s := fun s hne => by
    dsimp only [Γ_symB']; cases wit₁.Γ_symB.get? σ_old with
    | none => exact os_symB_get?_erase_ne wit₁.Γ_symB hne
    | some e => exact SymBValEnv.get?_insert_ne wit₁.Γ_symB hne e
  have hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = wit₁.Γ_symB.get? s := fun s hne => by
    by_cases ho : s = σ_old
    · subst ho; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new
    · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]; exact hΓB_ne s hne
  have hΓ'_comp : ∀ s ∈ wit₁.complSyms, Γ_symB'.get? s = wit₁.Γ_symB.get? s := fun s hs =>
    hΓB_ne s (fun heq => hnot_comp (heq ▸ hs))
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old)
  have hphys_eq : ∀ o L₀ ℓ_phys,
      stateShrFracSumPhys o sc.env.krate (Ω.substSymB σ_new σ_old) Γ_symB' L₀
        wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_phys wit₁.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω wit₁.Γ_symB L₀
        wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_phys wit₁.complSyms := by
    intro o L₀ ℓ_phys; unfold stateShrFracSumPhys; dsimp only [SymState.substSymB]
    have h1 :
        ((Ω.locals.map fun _ => LocalSlot.substSymB σ_new σ_old).toList.map fun p =>
          match p.2 with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum o L₀ (wit₁.F_loc p.1) ℓ_phys v + valSymBShrFracSum o Γ_symB' L₀ ℓ_phys v).sum =
        (Ω.locals.toList.map fun p =>
          match p.2 with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum o L₀ (wit₁.F_loc p.1) ℓ_phys v + valSymBShrFracSum o wit₁.Γ_symB L₀ ℓ_phys v).sum := by
      let f_loc : LocalId × LocalSlot → Rat := fun p => match p.2 with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum o L₀ (wit₁.F_loc p.1) ℓ_phys v + valSymBShrFracSum o Γ_symB' L₀ ℓ_phys v
      have hp1 := os_rat_perm_sum_eq (hperm_loc.map f_loc)
      rw [List.map_map] at hp1
      refine hp1.trans (congrArg List.sum (List.map_congr_left fun ⟨x, s⟩ hm => ?_))
      cases s with
      | dead _ => rfl
      | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        dsimp only [Function.comp_def, f_loc, LocalSlot.substSymB]
        rw [os_valShrFracSum_substSymB o L₀ (wit₁.F_loc x) ℓ_phys σ_new σ_old v,
            os_valSymBShrFracSum_substSymB o wit₁.Γ_symB Γ_symB' L₀ ℓ_phys σ_new σ_old hΓ' v (hfr_loc x v hx)]
    have h2 : ((Ω.anons.map fun _ => SymVal.substSymB σ_new σ_old).toList.map fun p =>
          valShrFracSum o L₀ (wit₁.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o Γ_symB' L₀ ℓ_phys p.2).sum =
        (Ω.anons.toList.map fun p =>
          valShrFracSum o L₀ (wit₁.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o wit₁.Γ_symB L₀ ℓ_phys p.2).sum := by
      let f_an : LLBC.Unnamed × SymVal → Rat := fun p =>
        valShrFracSum o L₀ (wit₁.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o Γ_symB' L₀ ℓ_phys p.2
      have hp2 := os_rat_perm_sum_eq (hperm_an.map f_an)
      rw [List.map_map] at hp2
      refine hp2.trans (congrArg List.sum (List.map_congr_left fun p hm => ?_))
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hm; dsimp only [Function.comp_def, f_an]
      rw [os_valShrFracSum_substSymB o L₀ (wit₁.F_anon p.1) ℓ_phys σ_new σ_old p.2,
          os_valSymBShrFracSum_substSymB o wit₁.Γ_symB Γ_symB' L₀ ℓ_phys σ_new σ_old hΓ' p.2 (hfr_an p.1 p.2 hu)]
    have h3 : ((Ω.abs.map (RegionAbs.substSymB σ_new σ_old)).map fun A =>
          absEntriesShrFracSum o L₀ A.entries (wit₁.F_abs A.id) ℓ_phys +
            absProjBorrowsShrFracSum sc.env.krate Γ_symB' L₀ ℓ_phys A.entries +
            absEntriesSymBShrFracSum o Γ_symB' L₀ A.entries (wit₁.F_abs A.id) ℓ_phys).sum =
        (Ω.abs.map fun A =>
          absEntriesShrFracSum o L₀ A.entries (wit₁.F_abs A.id) ℓ_phys +
            absProjBorrowsShrFracSum sc.env.krate wit₁.Γ_symB L₀ ℓ_phys A.entries +
            absEntriesSymBShrFracSum o wit₁.Γ_symB L₀ A.entries (wit₁.F_abs A.id) ℓ_phys).sum := by
      rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun A hA => by
        have ha := os_absEntries_substSymB o sc.env.krate wit₁.Γ_symB Γ_symB' L₀ ℓ_phys σ_new σ_old hΓ'
          A.entries (wit₁.F_abs A.id) (hfr_abs A hA)
        dsimp only [Function.comp_def, RegionAbs.substSymB]; rw [ha.1, ha.2.1, ha.2.2.1])
    have h4 : complSymsShrFracSum sc.env.krate Γ_symB' L₀ ℓ_phys wit₁.complSyms =
        complSymsShrFracSum sc.env.krate wit₁.Γ_symB L₀ ℓ_phys wit₁.complSyms := by
      unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro s hs; rw [hΓ'_comp s hs]
    have hsum12 := congr (congrArg HAdd.hAdd h1) h2
    have hsum123 := congr (congrArg HAdd.hAdd hsum12) h3
    exact congr (congrArg HAdd.hAdd hsum123) h4
  have hres_eq : ∀ o L₀ ℓ_phys,
      stateResOnlyFracSum o (Ω.substSymB σ_new σ_old) L₀ wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_phys =
        stateResOnlyFracSum o Ω L₀ wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_phys := by
    intro o L₀ ℓ_phys; unfold stateResOnlyFracSum; dsimp only [SymState.substSymB]
    let g_loc : LocalId × LocalSlot → Rat := fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o L₀ (wit₁.F_loc p.1) ℓ_phys v
    let g_an : LLBC.Unnamed × SymVal → Rat := fun p => valResFracSum o L₀ (wit₁.F_anon p.1) ℓ_phys p.2
    congr 1
    · congr 1
      · have hp1 := os_rat_perm_sum_eq (hperm_loc.map g_loc)
        rw [List.map_map] at hp1
        refine hp1.trans (congrArg List.sum (List.map_congr_left fun p _ => by
          dsimp only [Function.comp_def, g_loc]; cases p.2 with | dead _ => rfl | live v => exact os_valResFracSum_substSymB o L₀ (wit₁.F_loc p.1) ℓ_phys σ_new σ_old v))
      · have hp2 := os_rat_perm_sum_eq (hperm_an.map g_an)
        rw [List.map_map] at hp2
        refine hp2.trans (congrArg List.sum (List.map_congr_left fun p _ => by
          dsimp only [Function.comp_def, g_an]; exact os_valResFracSum_substSymB o L₀ (wit₁.F_anon p.1) ℓ_phys σ_new σ_old p.2))
    · rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun A hA =>
        (os_absEntries_substSymB o sc.env.krate wit₁.Γ_symB Γ_symB' L₀ ℓ_phys σ_new σ_old hΓ'
          A.entries (wit₁.F_abs A.id) (hfr_abs A hA)).2.2.2)
  have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr (Ω.substSymB σ_new σ_old) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := by
    have hv_iff : ∀ ℓ_r (v : SymVal), symValContainsBorrowShrLeaf ℓ_r (v.substSymB σ_new σ_old) ↔ symValContainsBorrowShrLeaf ℓ_r v := by
      intro ℓ_r v; constructor
      · induction v using SymVal.ind with
        | borrowShr _ _ => simp only [SymVal.substSymB]; intro h; exact h
        | box _ ih => simp only [SymVal.substSymB]; intro h; cases h with | box h' => exact .box (ih h')
        | borrowMut _ _ ih => simp only [SymVal.substSymB]; intro h; cases h with | borrowMut h' => exact .borrowMut (ih h')
        | loanShr _ _ ih => simp only [SymVal.substSymB]; intro h; cases h with | loanShr h' => exact .loanShr (ih h')
        | tuple fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .tuple hg (ih g hg h')
        | variant _ _ _ fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .variant hg (ih g hg h')
        | array _ fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .array hg (ih g hg h')
        | slice _ fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact .slice hg (ih g hg h')
        | _ => simp only [SymVal.substSymB]; intro h; cases h
      · induction v using SymVal.ind with
        | borrowShr _ _ => simp only [SymVal.substSymB]; intro h; exact h
        | box _ ih => simp only [SymVal.substSymB]; intro h; cases h with | box h' => exact .box (ih h')
        | borrowMut _ _ ih => simp only [SymVal.substSymB]; intro h; cases h with | borrowMut h' => exact .borrowMut (ih h')
        | loanShr _ _ ih => simp only [SymVal.substSymB]; intro h; cases h with | loanShr h' => exact .loanShr (ih h')
        | tuple fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | tuple hm h' => exact .tuple (List.mem_map_of_mem hm) (ih _ hm h')
        | variant _ _ _ fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | variant hm h' => exact .variant (List.mem_map_of_mem hm) (ih _ hm h')
        | array _ fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | array hm h' => exact .array (List.mem_map_of_mem hm) (ih _ hm h')
        | slice _ fs ih =>
          simp only [SymVal.substSymB, os_map_attach_substSymB]; intro h
          cases h with | slice hm h' => exact .slice (List.mem_map_of_mem hm) (ih _ hm h')
        | _ => simp only [SymVal.substSymB]; intro h; cases h
    intro ℓ_r; constructor
    · rintro (⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A', hA', e', he', hm'⟩)
      · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨s, hs, heq⟩
        cases s with | dead _ => cases heq | live v =>
          simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hs, (hv_iff ℓ_r v).mp hv'⟩
      · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩
        exact Or.inr (Or.inl ⟨u, v, hv, (hv_iff ℓ_r v).mp hv'⟩)
      · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
        cases e with
        | borrowShr _ _ => exact Or.inr (Or.inr ⟨A, hA, _, he, hm'⟩)
        | borrowMut _ v | loanShr _ v => exact Or.inr (Or.inr ⟨A, hA, _, he, (hv_iff ℓ_r v).mp hm'⟩)
        | _ => cases hm'
    · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hm⟩)
      · exact Or.inl ⟨x, v.substSymB σ_new σ_old, by simp [SymState.substSymB_getLocal?, hx, LocalSlot.substSymB], (hv_iff ℓ_r v).mpr hv⟩
      · exact Or.inr (Or.inl ⟨u, v.substSymB σ_new σ_old, by simp [SymState.substSymB_getAnon?, hu], (hv_iff ℓ_r v).mpr hv⟩)
      · refine Or.inr (Or.inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, e.substSymB σ_new σ_old, List.mem_map_of_mem he, ?_⟩)
        cases e with | borrowShr _ _ => exact hm | borrowMut _ v | loanShr _ v => exact (hv_iff ℓ_r v).mpr hm | _ => exact False.elim hm
  have hsh_tr : ∀ ℓ_r ℓ_p,
      RootShrShadowed sc.env.krate wit₁.S.ownsSnapFn Ω wit₁.Γ_symB wit₁.L wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_r ℓ_p wit₁.complSyms →
      RootShrShadowed sc.env.krate wit₁.S.ownsSnapFn (Ω.substSymB σ_new σ_old) Γ_symB' wit₁.L
        wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_r ℓ_p wit₁.complSyms := by
    intro ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
    refine ⟨⟨fun x v' hx => ?_, fun u v' hu => ?_, fun A' hA' => ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨s, hs0, heq⟩
      cases s with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
        rw [os_valSymBShrFracSum_substSymB wit₁.S.ownsSnapFn wit₁.Γ_symB Γ_symB' wit₁.L ℓ_p σ_new σ_old hΓ' v (hfr_loc x v hs0)]
        exact (hl x v hs0).imp id (hshr_iff ℓ_r).mpr
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv0, rfl⟩
      rw [os_valSymBShrFracSum_substSymB wit₁.S.ownsSnapFn wit₁.Γ_symB Γ_symB' wit₁.L ℓ_p σ_new σ_old hΓ' v (hfr_an u v hv0)]
      exact (ha u v hv0).imp id (hshr_iff ℓ_r).mpr
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      have h1 := os_absEntries_substSymB wit₁.S.ownsSnapFn sc.env.krate wit₁.Γ_symB Γ_symB' wit₁.L ℓ_p σ_new σ_old hΓ'
        A.entries (wit₁.F_abs A.id) (hfr_abs A hA)
      dsimp only [RegionAbs.substSymB]; rw [h1.2.1, h1.2.2.1]; exact (hab A hA).imp id (hshr_iff ℓ_r).mpr
    · rw [show complSymsShrFracSum sc.env.krate Γ_symB' wit₁.L ℓ_p wit₁.complSyms =
          complSymsShrFracSum sc.env.krate wit₁.Γ_symB wit₁.L ℓ_p wit₁.complSyms from by
        unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro s hsm; rw [hΓ'_comp s hsm]]
      exact hcp.imp id (hshr_iff ℓ_r).mpr
    · rw [show stateShrFracSumSym (fun ℓ => wit₁.S.ownsSnapFn (wit₁.L ℓ)) sc.env.krate (Ω.substSymB σ_new σ_old) Γ_symB'
          wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_v wit₁.complSyms =
        stateShrFracSumSym (fun ℓ => wit₁.S.ownsSnapFn (wit₁.L ℓ)) sc.env.krate Ω wit₁.Γ_symB
          wit₁.F_loc wit₁.F_anon wit₁.F_abs ℓ_v wit₁.complSyms from hphys_eq _ id ℓ_v]
      exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr
    · rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL
  have hdag_ins : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt
      wit₁.slotRes wit₁.U wit₁.ectx wit₁.edges wit₁.F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt
        wit₁.slotRes wit₁.U wit₁.ectx wit₁.edges wit₁.F_abs Ω (env_exec.insertVal σ_new ty a) := by
    unfold InterpAbsDag; iintro ⟨%hp, Hl⟩; isplitr; · ipureintro; exact hp
    iapply (BigSepL.bigSepL_mono (l := Ω.abs)
      (Φ := fun _ A => OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs
        wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt wit₁.slotRes wit₁.U wit₁.ectx env_exec wit₁.edges A (wit₁.F_abs A.id))
      (Ψ := fun _ A => OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs
        wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt wit₁.slotRes wit₁.U wit₁.ectx (env_exec.insertVal σ_new ty a) wit₁.edges A (wit₁.F_abs A.id))
      fun {_ A} _ => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env_exec.insertVal σ_new ty a) (ectx := wit₁.ectx) rfl)
    iexact Hl
  ihave Hdag1 := (hdag_ins.trans (InterpAbsDag_renameSymBKey σ_new σ_old hfresh)) $$ Hdag
  irevert Hdag1; unfold InterpAbsDag
  iintro ⟨%⟨hwc1, hwe1, hEnv1, hcoh1_d, hmut1_d, hsr1_d, hfr1_d, hio1_d, hwu1_d, hru1_d⟩, HdagL1⟩
  have hdag1_repack : ([∗list] A ∈ (Ω.substSymB σ_new σ_old).abs,
        OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt
          (wit₁.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) wit₁.U wit₁.ectx env' wit₁.edges A (wit₁.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt
        (wit₁.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) wit₁.U wit₁.ectx wit₁.edges wit₁.F_abs
        (Ω.substSymB σ_new σ_old) env' := by
    iintro Hl; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwc1, hwe1, hEnv1, hcoh1_d, hmut1_d, hsr1_d, hfr1_d, hio1_d, hwu1_d, hru1_d⟩
    · iexact Hl
  ihave Hdag1' := hdag1_repack $$ HdagL1
  ihave Hdag' := InterpAbsDag_congr_ctx wit₁.Γ wit₁.Γ wit₁.Γ_symB Γ_symB' wit₁.S wit₁.S (fun _ _ => rfl) hsr1_d $$ Hdag1'
  ihave hshrDag' := InterpAbsShrDag_substSymB σ_new σ_old hfresh hΓB_new hΓB_ne $$ HshrDag
  have hsubstSymB_eq_self : ∀ v : SymVal, v.containsSymB σ_old = false → v.substSymB σ_new σ_old = v := by
    intro v; induction v using SymVal.ind with
    | symB s₀ _ =>
      intro h; rw [SymVal.substSymB.eq_def]; simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at h
      simp [beq_false_of_ne h.symm]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro h; simpa [SymVal.substSymB, SymVal.containsSymB] using ih (by simpa [SymVal.containsSymB] using h)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; rw [SymVal.containsSymB, List.any_eq_false] at h
      rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
      have hm := List.map_congr_left fun f hf => ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht)
      rw [List.map_id'] at hm; exact congrArg _ hm
    | _ => intro _; simp [SymVal.substSymB]
  let trLed : ∀ e ∈ wit₁.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt
        (Ω.substSymB σ_new σ_old) wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms := fun e he =>
    have hhost := e.hosted.elim fun h ⟨sn, hr⟩ => by
      obtain ⟨h', hr', _⟩ := hhosted_tr e.ℓ_root h sn hr; exact ⟨h', sn.substSymB σ_new σ_old, hr'⟩
    have hfr_sn : e.snap.containsSymB σ_new = false := (hfr_led wit₁ e he).1
    have hfr_sn_old : e.snap.containsSymB σ_old = false := (hfr_led wit₁ e he).2
    { ℓ_root := e.ℓ_root, snap := e.snap.substSymB σ_new σ_old, τ_snap := e.τ_snap
      polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin
      q_ret := e.q_ret, F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := hhost, hL := e.hL, hS := e.hS
      hsum := by rw [hphys_eq _ wit₁.L e.ℓ_phys]; exact e.hsum
      hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand
      ownSnapToFrac := fun L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hS1 v' => by
        have hsn_eq : e.snap.substSymB σ_new σ_old = e.snap := hsubstSymB_eq_self e.snap hfr_sn_old
        rw [hsn_eq] at hL1 hΓ1 hΓB1 hS1 ⊢
        have hcon1 := e.ownSnapToFrac L₁' Γ₁' wit₁.Γ_symB S₁' hL1 hΓ1 (fun _ _ => rfl) hS1 v'
        refine hcon1.trans ?_
        exact (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ hs => (hΓB_ne σ (fun h => by subst h; rw [hfr_sn] at hs; cases hs)).symm.trans (hΓB1 σ hs).symm)
          (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).1 }
  let hex_rev := os_symValCtx_extract?_substSymB_rev σ_new σ_old
  let entries_led' := wit₁.ledger.entries.attach.map fun p => trLed p.1 p.2
  have hnd_led' : (entries_led'.map (·.ℓ_root)).Nodup := by
    have hmap : entries_led'.map (·.ℓ_root) = wit₁.ledger.entries.map (·.ℓ_root) := by
      dsimp only [entries_led']; rw [List.map_map]
      suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt Ω wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms))
          (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt
            (Ω.substSymB σ_new σ_old) wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms),
          (∀ e he, (tx e he).ℓ_root = e.ℓ_root) →
          (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map (·.ℓ_root) from
        h wit₁.ledger.entries trLed (fun _ _ => rfl)
      intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
        intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
        exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
    rw [hmap]; exact wit₁.ledger.nodupRoot
  have hsn_led : entries_led'.map (·.snap) = wit₁.ledger.entries.map (fun e => e.snap.substSymB σ_new σ_old) := by
    dsimp only [entries_led']; rw [List.map_map]
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt Ω wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt
          (Ω.substSymB σ_new σ_old) wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms),
        (∀ e he, (tx e he).snap = e.snap.substSymB σ_new σ_old) →
        (xs.attach.map fun p => (tx p.1 p.2).snap) = xs.map (fun e => e.snap.substSymB σ_new σ_old) from
      h wit₁.ledger.entries trLed (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hLed : wit₁.ledger.inv ⊢@{IProp GF} ([∗list] e ∈ entries_led', e.retTok) := by
    unfold LocalShrLoanLedger.inv; dsimp only [entries_led']
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt Ω wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt
          (Ω.substSymB σ_new σ_old) wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h wit₁.ledger.entries trLed (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [He]; · rw [hrt e (.head _)]; iexact He
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx))); iexact Hes
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt
      (Ω.substSymB σ_new σ_old) wit₁.F_loc wit₁.F_anon wit₁.F_abs wit₁.complSyms :=
    { entries := entries_led', nodupRoot := hnd_led'
      covers := fun ℓ_r ⟨h', sn', hr'⟩ => by
        have hcov : SymHoleHostedLoanShr Ω ℓ_r := by
          cases h' with
          | localHole x C' =>
            simp only [SymHole.read?, SymState.substSymB_getLocal?] at hr'; cases hx : Ω.getLocal? x <;> simp [hx] at hr'
            rename_i s; cases s <;> simp [LocalSlot.substSymB] at hr'
            rename_i v; obtain ⟨C, w, hex, hw⟩ := hex_rev C' v (.loanShr _ sn') hr'
            cases w <;> simp [SymVal.substSymB] at hw; rename_i _ sn₀; exact ⟨.localHole x C, sn₀, by simp [SymHole.read?, hx, hex, hw.1]⟩
          | anonHole u C' =>
            simp only [SymHole.read?, SymState.substSymB_getAnon?] at hr'; cases hu : Ω.getAnon? u <;> simp [hu] at hr'
            rename_i v; obtain ⟨C, w, hex, hw⟩ := hex_rev C' v (.loanShr _ sn') hr'
            cases w <;> simp [SymVal.substSymB] at hw; rename_i _ sn₀; exact ⟨.anonHole u C, sn₀, by simp [SymHole.read?, hu, hex, hw.1]⟩
        obtain ⟨e, he, hroot⟩ := wit₁.ledger.covers ℓ_r hcov
        exact ⟨trLed e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, hroot⟩ }
  obtain ⟨absLedger', hAbsLed⟩ := wit₁.absLedger.transport_congr
    (L₂ := wit₁.L) (Γ_symB₂ := Γ_symB') (S₂ := wit₁.S) (Ω₂ := Ω.substSymB σ_new σ_old)
    (F_loc₂ := wit₁.F_loc) (F_anon₂ := wit₁.F_anon) (F_abs₂ := wit₁.F_abs)
    (shrReqs₂ := wit₁.shrReqs) (complSyms₂ := wit₁.complSyms)
    (fun ℓ_r ⟨A', hA', sn', hs'⟩ => by
      simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at hs'; rcases hs' with ⟨e₀, he₀, heq⟩
      cases e₀ with
      | loanShr ℓ₀ sn₀ => simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at heq; exact ⟨A, hA, sn₀, heq.1 ▸ he₀⟩
      | _ => simp [AbsProjEntry.substSymB] at heq)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A, hA, hid, sn, hs⟩ := e.hosted; ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid,
      sn.substSymB σ_new σ_old, List.mem_map.mpr ⟨.loanShr e.ℓ_root sn, hs, rfl⟩⟩)
    (fun e _ => ⟨fun A' hA' hid hc => by simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; exact e.hq_tot.1 A hA hid hc,
      fun A' hA' hid hc => by simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; exact e.hq_tot.2 A hA hid hc⟩)
    (fun e _ => hphys_eq _ wit₁.L e.ℓ_phys) (fun e _ => hsh_tr e.ℓ_root e.ℓ_phys e.hshadow)
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit₁.S wit₁.L γt ((Ω.substSymB σ_new σ_old).crateStaticView sc.sglob) :=
    { entries := wit₁.statRes.entries, nodupLoans := wit₁.statRes.nodupLoans, staticL := wit₁.statRes.staticL
      covers := fun ℓ τ hs => wit₁.statRes.covers ℓ τ (by
        simpa only [crateStaticView_substSymB, SymState.substSymB_getStaticLoan?] using hs) }
  let wit' : CharonStateWit sc γt (Ω.substSymB σ_new σ_old) env' :=
    { wit₁ with
      Γ_symB := Γ_symB', slotRes := wit₁.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)
      ledger := ledger', absLedger := absLedger', statRes := statRes' }
  have henv_io : env'.innerOrigin = env_exec.innerOrigin := by
    dsimp only [env', SymExecEnv.renameSymBKey]; split <;> rfl
  have hwire' : CharonWireCoherent (Ω.substSymB σ_new σ_old) env'.innerOrigin wit₁.ectx := by
    rw [henv_io]
    have hmem_abs : ∀ B ∈ (Ω.substSymB σ_new σ_old).abs, ∃ A ∈ Ω.abs, B = A.substSymB σ_new σ_old := fun B hB => by
      simp only [SymState.substSymB, List.mem_map] at hB; rcases hB with ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
    have hlm_iff : ∀ {A : RegionAbs} {ℓ₀ ty₀}, AbsProjEntry.loanMut ℓ₀ ty₀ ∈ (A.substSymB σ_new σ_old).entries ↔
        AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A.entries := fun {A ℓ₀ ty₀} => by
      simp only [RegionAbs.substSymB, List.mem_map]
      exact ⟨fun ⟨e, he, heq⟩ => by cases e <;> simp [AbsProjEntry.substSymB] at heq; exact heq.1 ▸ heq.2 ▸ he,
        fun he => ⟨.loanMut ℓ₀ ty₀, he, rfl⟩⟩
    refine ⟨fun C hC x hx => ?_, fun C hC o r τ hm => ?_, fun P hP o r τ hm => ?_,
      fun A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := hmem_abs C hC
      obtain ⟨P, hP, hp1, hp2⟩ := hwire1.outerPipeIn_backed A hA x hx
      exact ⟨P.substSymB σ_new σ_old, List.mem_map_of_mem hP, hp1, hp2⟩
    · obtain ⟨A, hA, rfl⟩ := hmem_abs C hC
      obtain ⟨hr1, hr2, hdisj⟩ := hwire1.innerIn_backed A hA o r τ hm
      refine ⟨hr1, hr2, ?_⟩
      rcases hdisj with ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, τ', hgb, hcmp⟩ | ⟨M, hM, hm_par, hm_rest⟩
      · exact Or.inl ⟨P.substSymB σ_new σ_old, List.mem_map_of_mem hP, hp1, ℓ₀, v₀.substSymB σ_new σ_old, ty₀,
          List.mem_map.mpr ⟨.borrowMut ℓ₀ v₀, he_p, rfl⟩, by rw [os_absBorrowMutPointeeTy?_substSymB]; exact hpt, htb, rfl, τ', hgb, hcmp⟩
      · refine Or.inr ⟨M.substSymB σ_new σ_old, List.mem_map_of_mem hM, hm_par, ?_⟩
        rcases hm_rest with hc | ⟨P_out, hPo, τ_out, hp_po, hio_po, hcmp⟩
        · exact Or.inl hc
        · exact Or.inr ⟨P_out.substSymB σ_new σ_old, List.mem_map_of_mem hPo, τ_out, hp_po, hio_po, hcmp⟩
    · obtain ⟨P₀, hP₀, rfl⟩ := hmem_abs P hP
      obtain ⟨hr1, hr2, hdisj⟩ := hwire1.innerOut_backed P₀ hP₀ o r τ hm
      refine ⟨hr1, hr2, ?_⟩
      rcases hdisj with ⟨Al, hAl, hpa, ℓ, ty_in, hm_al, htb, rfl, τ', hgb, hcmp⟩ | ⟨M, hM, hm_par, hm_rest⟩
      · exact Or.inl ⟨Al.substSymB σ_new σ_old, List.mem_map_of_mem hAl, hpa, ℓ, ty_in, hlm_iff.mpr hm_al, htb, rfl, τ', hgb, hcmp⟩
      · refine Or.inr ⟨M.substSymB σ_new σ_old, List.mem_map_of_mem hM, hm_par, ?_⟩
        rcases hm_rest with hc | ⟨C_in, hCi, τ_in, hp_ci, hii_ci, hcmp⟩
        · exact Or.inl hc
        · exact Or.inr ⟨C_in.substSymB σ_new σ_old, List.mem_map_of_mem hCi, τ_in, hp_ci, hii_ci, hcmp⟩
    · obtain ⟨A₁₀, hA₁₀, rfl⟩ := hmem_abs A₁ hA₁; obtain ⟨A₂₀, hA₂₀, rfl⟩ := hmem_abs A₂ hA₂
      exact hwire1.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ (hlm_iff.mp hm1) A₂₀ hA₂₀ ℓ₂ ty₂ (hlm_iff.mp hm2) heq
  have hpin_all' : AllShrRefLoansPinned (Ω.substSymB σ_new σ_old) Γ_symB' wit₁.S wit₁.L
      (ledger'.entries.map (·.snap)) wit₁.complSyms := by
    have hcl_sb : ∀ (v : SymVal) (ℓ : LLBC.Loan),
        (v.substSymB σ_new σ_old).containsLoanShr ℓ = v.containsLoanShr ℓ ∧
        (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := fun v ℓ => by
      induction v using SymVal.ind with
      | loanShr _ snap ih => simp [SymVal.substSymB, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, ih]
      | box _ ih | borrowMut _ _ ih => simp [SymVal.substSymB, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, ih]
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        constructor
        · apply Bool.eq_iff_iff.mpr
          rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
          simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
          exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).1 ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1 ▸ hc⟩⟩
        · apply Bool.eq_iff_iff.mpr
          rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
          simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
          exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2 ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2 ▸ hc⟩⟩
      | _ => simp [SymVal.substSymB, SymVal.containsLoanShr, SymVal.containsBorrowShrRes]
    refine ⟨fun x v' hx ℓ hlr => ?_, fun u v' hu ℓ hlr => ?_, fun A' hA' e' he' ℓ hlr => ?_, fun s e hc hg => ?_, fun sn' hsn' ℓ hlr => ?_⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨st, hs, heq⟩
      cases st with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
        rw [(hcl_sb v ℓ).1, (hcl_sb v ℓ).2] at hlr; exact hpin_all1.1 x v hs ℓ hlr
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩
      rw [(hcl_sb v ℓ).1, (hcl_sb v ℓ).2] at hlr; exact hpin_all1.2.1 u v hv ℓ hlr
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      have hclr : ((e.substSymB σ_new σ_old).containsLoanShr ℓ = true ∨ (e.substSymB σ_new σ_old).containsBorrowShrRes ℓ = true) →
          (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) := fun h => by
        cases e with
        | loanShr _ v | borrowMut _ v => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, (hcl_sb v ℓ).1, (hcl_sb v ℓ).2] using h
        | borrowShr _ _ => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] using h
        | _ => rcases h with h | h <;> simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at h
      exact hpin_all1.2.2.1 A hA e he ℓ (hclr hlr)
    · rcases hc with hsΩ | hs_comp
      · have hs_old : Ω.containsSymB (if s == σ_new then σ_old else s) := by
          by_cases hsn : s = σ_new
          · subst s; simp only [beq_self_eq_true, ↓reduceIte]
            have hsb_v : ∀ v : SymVal, v.containsSymB σ_new = false →
                (v.substSymB σ_new σ_old).containsSymB σ_new = true → v.containsSymB σ_old = true := fun v hfr h => by
              induction v using SymVal.ind with
              | symB s₀ _ =>
                simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr
                simp only [SymVal.substSymB] at h; split at h
                · rename_i heq; simp only [beq_iff_eq] at heq; simp [SymVal.containsSymB, heq]
                · simp only [SymVal.containsSymB, beq_iff_eq] at h; exact absurd h hfr
              | box _ ih =>
                have := ih (by simpa [SymVal.containsSymB] using hfr) (by simpa [SymVal.substSymB, SymVal.containsSymB] using h)
                simpa [SymVal.containsSymB] using this
              | borrowMut _ _ ih =>
                have := ih (by simpa [SymVal.containsSymB] using hfr) (by simpa [SymVal.substSymB, SymVal.containsSymB] using h)
                simpa [SymVal.containsSymB] using this
              | loanShr _ _ ih =>
                have := ih (by simpa [SymVal.containsSymB] using hfr) (by simpa [SymVal.substSymB, SymVal.containsSymB] using h)
                simpa [SymVal.containsSymB] using this
              | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                rw [SymVal.containsSymB, List.any_eq_false] at hfr
                simp only [SymVal.substSymB, os_map_attach_substSymB] at h
                rw [SymVal.containsSymB] at h
                simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
                rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩
                have hf_fr : f.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun ht => hfr ⟨f, hf⟩ (List.mem_attach _ _) ht
                rw [SymVal.containsSymB]; simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
                exact ⟨f, hf, ih f hf hf_fr hc⟩
              | _ => simp [SymVal.substSymB, SymVal.containsSymB] at h
            rcases hsΩ with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A', hA', hc'⟩
            · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨st, hs, heq⟩
              cases st with | dead _ => cases heq | live v =>
                simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
                exact Or.inl ⟨x, v, hs, hsb_v v (hfr_loc x v hs) hv'⟩
            · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩
              exact Or.inr (Or.inl ⟨u, v, hv, hsb_v v (hfr_an u v hv) hv'⟩)
            · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
              dsimp only [RegionAbs.containsSymB, RegionAbs.substSymB] at hc'
              simp only [List.any_eq_true, List.mem_map] at hc'; rcases hc' with ⟨_, ⟨e, he, rfl⟩, hce⟩
              refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
              have hsb_to_sym : ∀ v : SymVal, v.containsSymB σ_new = true → v.containsSym σ_new = true := by
                intro v; induction v using SymVal.ind with
                | symB _ _ => intro h; simpa [SymVal.containsSymB, SymVal.containsSym] using h
                | box _ ih => intro h; simp only [SymVal.containsSymB] at h; simpa [SymVal.containsSym] using ih h
                | borrowMut _ _ ih => intro h; simp only [SymVal.containsSymB] at h; simpa [SymVal.containsSym] using ih h
                | loanShr _ _ ih => intro h; simp only [SymVal.containsSymB] at h; simpa [SymVal.containsSym] using ih h
                | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                  intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
                  rcases h with ⟨f, hf, hc⟩
                  simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
                  exact ⟨f, hf, ih f hf hc⟩
                | _ => intro h; simp [SymVal.containsSymB] at h
              cases e with
              | projLoans s₀ _ _ | projBorrows s₀ _ _ | symProj s₀ _ _ _ =>
                simp only [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] at hce ⊢
                split at hce
                · rename_i heq; simp only [beq_iff_eq] at heq; simp [heq]
                · simp only [beq_iff_eq] at hce
                  have hne_fresh : s₀ ≠ σ_new := fun hs₀ => by
                    subst hs₀; exact hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym]⟩⟩))
                  exact absurd hce.symm hne_fresh
              | borrowMut _ v =>
                have hv_fr : v.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun ht =>
                  hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym, hsb_to_sym v ht]⟩⟩))
                simpa [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] using hsb_v v hv_fr hce
              | loanShr _ v =>
                have hv_fr : v.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun ht =>
                  hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym, hsb_to_sym v ht]⟩⟩))
                simpa [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] using hsb_v v hv_fr hce
              | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] at hce
          · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte]
            have hsb_v : ∀ v : SymVal, (v.substSymB σ_new σ_old).containsSymB s = true → v.containsSymB s = true := fun v h => by
              induction v using SymVal.ind with
              | symB s₀ _ =>
                simp only [SymVal.substSymB] at h; split at h
                · simp only [SymVal.containsSymB, beq_iff_eq] at h; exact absurd h hsn
                · simpa [SymVal.containsSymB] using h
              | box _ ih =>
                have := ih (by simpa [SymVal.substSymB, SymVal.containsSymB] using h)
                simpa [SymVal.containsSymB] using this
              | borrowMut _ _ ih =>
                have := ih (by simpa [SymVal.substSymB, SymVal.containsSymB] using h)
                simpa [SymVal.containsSymB] using this
              | loanShr _ _ ih =>
                have := ih (by simpa [SymVal.substSymB, SymVal.containsSymB] using h)
                simpa [SymVal.containsSymB] using this
              | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                rw [SymVal.substSymB.eq_def] at h; simp only [os_map_attach_substSymB] at h
                rw [SymVal.containsSymB] at h
                simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
                rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩
                rw [SymVal.containsSymB]; simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
                exact ⟨f, hf, ih f hf hc⟩
              | _ => simp [SymVal.substSymB, SymVal.containsSymB] at h
            rcases hsΩ with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A', hA', hc'⟩
            · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨st, hs, heq⟩
              cases st with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hs, hsb_v v hv'⟩
            · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, hsb_v v hv'⟩)
            · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
              dsimp only [RegionAbs.containsSymB, RegionAbs.substSymB] at hc'
              simp only [List.any_eq_true, List.mem_map] at hc'; rcases hc' with ⟨_, ⟨e, he, rfl⟩, hce⟩
              refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
              cases e with
              | projLoans s₀ _ _ | projBorrows s₀ _ _ | symProj s₀ _ _ _ =>
                simp only [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] at hce ⊢
                split at hce
                · simp only [beq_iff_eq] at hce; exact absurd hce hsn
                · simp only [beq_iff_eq] at hce; simp [hce]
              | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] using hsb_v v hce
              | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] at hce
        by_cases hsn : s = σ_new
        · subst s
          by_cases hso : σ_new = σ_old
          · subst hso; have heq_b : ∀ s, Γ_symB'.get? s = wit₁.Γ_symB.get? s := fun s => by
              by_cases hss : s = σ_new; subst hss; exact hΓB_new; exact hΓB_ne s hss
            exact hpin_all1.2.2.2.1 σ_new e (Or.inl (by simpa using hs_old)) ((heq_b σ_new).symm.trans hg)
          · exact hpin_all1.2.2.2.1 σ_old e (Or.inl (by simpa using hs_old)) (hΓB_new.symm.trans hg)
        · exact hpin_all1.2.2.2.1 s e (Or.inl (by simpa [beq_false_of_ne hsn] using hs_old)) ((hΓB_ne s hsn).symm.trans hg)
      · exact hpin_all1.2.2.2.1 s e (Or.inr hs_comp) ((hΓ'_comp s hs_comp).symm.trans hg)
    · rw [hsn_led, List.mem_map] at hsn'; rcases hsn' with ⟨e, he, rfl⟩
      rw [(hcl_sb e.snap ℓ).1, (hcl_sb e.snap ℓ).2] at hlr
      exact hpin_all1.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ hlr
  have huns' : UnsizeReadyInv sc.ctx (wit₁.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) wit₁.L wit₁.U (Ω.substSymB σ_new σ_old) := by
    have hsr_loan : ∀ ℓ, wit₁.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old) (.loan ℓ) = wit₁.slotRes (.loan ℓ) := fun _ => rfl
    have hall_sub : ∀ ℓ, ℓ ∈ (Ω.substSymB σ_new σ_old).allLoans → ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
      have hcl_sb : ∀ (v : SymVal), (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := fun v => by
        induction v using SymVal.ind with
        | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [SymVal.substSymB, SymVal.containsLoan]
        | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [SymVal.substSymB, SymVal.containsLoan, ih]
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          apply Bool.eq_iff_iff.mpr
          rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
          simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
          exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, ih f hf ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, ih f hf ▸ hc⟩⟩
        | _ => simp [SymVal.substSymB, SymVal.containsLoan]
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hst | ⟨A', hA', hc'⟩
      · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨st, hs, heq⟩
        cases st with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hs, hcl_sb v ▸ hv'⟩
      · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
        rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, hcl_sb v ▸ hv'⟩)
      · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.substSymB_getStaticLoan?] using hst)))
      · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        dsimp only [RegionAbs.containsLoan, RegionAbs.substSymB] at hc'
        simp only [List.any_eq_true, List.mem_map] at hc'; rcases hc' with ⟨_, ⟨e, he, rfl⟩, hce⟩
        refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
        cases e with
        | loanMut _ _ | borrowShr _ _ => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoan] using hce
        | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoan, hcl_sb v] using hce
        | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoan] at hce
    have hmut_sub : ∀ ℓ ty, hasLoanMutAt (Ω.substSymB σ_new σ_old) ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
      have hv_rev : ∀ v : SymVal, SymValHasLoanMutAt ℓ ty (v.substSymB σ_new σ_old) → SymValHasLoanMutAt ℓ ty v := fun v h => by
        induction v using SymVal.ind with
        | loanMut _ _ => simp only [SymVal.substSymB] at h; cases h; exact .loanMut
        | borrowMut _ _ ih => simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
        | loanShr _ _ ih => simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
        | box _ ih => simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
        | tuple fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
        | variant _ _ _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
        | array _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
        | slice _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
        | _ => simp only [SymVal.substSymB] at h; cases h
      rcases hm with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A', hA', e', he', hsub⟩
      · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨st, hs, heq⟩
        cases st with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hs, hv_rev v hv'⟩
      · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, hv_rev v hv'⟩)
      · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
        refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
        cases e with
        | loanMut _ _ => rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [AbsProjEntry.substSymB] at h; exact Or.inl (by rw [h.1, h.2])
        | borrowMut _ v => rcases hsub with h | ⟨_, _, h, h0⟩ | ⟨_, _, h, _⟩ <;> simp [AbsProjEntry.substSymB] at h; exact Or.inr (Or.inl ⟨_, v, by rw [h.1], hv_rev v (h.2 ▸ h0)⟩)
        | loanShr _ v => rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, h0⟩ <;> simp [AbsProjEntry.substSymB] at h; exact Or.inr (Or.inr ⟨_, v, by rw [h.1], hv_rev v (h.2 ▸ h0)⟩)
        | _ => rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    refine ⟨fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => ?_,
      fun ℓ_arr e_arr len_arr hm_arr hU A' hA' => ?_,
      fun ℓ e_arr len_arr n hm hU => huns1.2.2.1 ℓ e_arr len_arr n (hmut_sub ℓ (.array e_arr len_arr) hm) hU,
      fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 => huns1.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hmut_sub _ _ h1) (hmut_sub _ _ h2)⟩
    · let ⟨hact_m, ℓ_arr, e_arr, len_arr, hm_arr, heqL⟩ := hact
      rw [hsr_loan]; exact huns1.1 ℓ e₁ e₂ len ⟨hall_sub ℓ hact_m, ℓ_arr, e_arr, len_arr, hmut_sub _ _ hm_arr, heqL⟩ hU heq her a₁ a₂ hlen hcast
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      refine ⟨fun ℓ' ty e_sl hm_e hsl => ?_, fun ℓ' v' τ e_sl hm_e hpt hsl => ?_⟩
      · simp only [RegionAbs.substSymB, List.mem_map] at hm_e; rcases hm_e with ⟨e, he, heq⟩
        cases e <;> simp [AbsProjEntry.substSymB] at heq
        exact (huns1.2.1 ℓ_arr e_arr len_arr (hmut_sub _ _ hm_arr) hU A hA).1 ℓ' ty e_sl (heq.1 ▸ heq.2 ▸ he) hsl
      · simp only [RegionAbs.substSymB, List.mem_map] at hm_e; rcases hm_e with ⟨e, he, heq⟩
        cases e with
        | borrowMut ℓ₁ v₁ =>
          simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          rw [os_absBorrowMutPointeeTy?_substSymB] at hpt
          exact (huns1.2.1 ℓ_arr e_arr len_arr (hmut_sub _ _ hm_arr) hU A hA).2 ℓ₁ v₁ τ e_sl he hpt hsl
        | _ => simp [AbsProjEntry.substSymB] at heq
  iexists wit'
  isplitr; · ipureintro; exact ⟨hL1, hΓ1, hS1, hU1, hec1, hed1, hFabs1, hsr1 ▸ rfl, hlt1, hexr1⟩
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh' wit₁
  isplitr; · ipureintro; exact hinj' wit₁
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · dsimp only [wit']; unfold OwnLocalSlots; dsimp only [SymState.substSymB]
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_loc).2; rw [BigSepL.bigSepL_map]; dsimp only [Function.comp_def]
    iapply (BigSepL.bigSepL_mono (A := LocalId × LocalSlot) (l := Ω.locals.toList)
      (Φ := fun _ (p : LocalId × LocalSlot) => OwnLocalSlot sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit₁.F_loc sc.dropRoot? wit₁.llbcLoc p.1 p.2)
      (Ψ := fun _ (p : LocalId × LocalSlot) => OwnLocalSlot sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit₁.F_loc sc.dropRoot? wit₁.llbcLoc p.1 (p.2.substSymB σ_new σ_old))
      fun {_ p} hm => by
      rcases p with ⟨x, s⟩
      have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hm)
      dsimp only [Function.comp_def]
      by_cases hdg : x = 1 ∧ sc.dropRoot?.isSome
      · unfold OwnLocalSlot; simp only [ite_eq_left hdg]
        cases hdr : sc.dropRoot? with | none => exact .rfl | some cfg =>
          dsimp only
          cases s with | dead _ => exact .rfl | live v =>
            cases v with
            | borrowMut ℓ v_in =>
              simp only [LocalSlot.substSymB, SymVal.substSymB]
              have hfr_in : v_in.containsSymB σ_new = false := by
                have := hfr_loc x (.borrowMut ℓ v_in) (hdg.1 ▸ hx); simpa [SymVal.containsSymB] using this
              refine BI.sep_mono .rfl ((DropGlueRootSlot_live_borrowMut_iff sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt γf fr (wit₁.F_loc 1) cfg ℓ v_in).1.trans ?_)
              refine .trans ?_ (DropGlueRootSlot_live_borrowMut_iff sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt γf fr (wit₁.F_loc 1) cfg ℓ (v_in.substSymB σ_new σ_old)).2
              iintro ⟨Hphys, #Haddr, %hℓ, %v_llbc, Hpl, Hfrac⟩
              isplitl [Hphys]; · iexact Hphys
              isplitr; · iexact Haddr
              isplitr; · ipureintro; exact hℓ
              iexists v_llbc; isplitl [Hpl]; · iexact Hpl
              iapply (os_ownValLoanFrac_substSymB sc.env wit₁.L wit₁.Γ wit₁.Γ_symB Γ_symB' wit₁.S γt σ_new σ_old hΓ'
                (wit₁.F_loc 1) v_in cfg.innerSymTy v_llbc hfr_in).2
              iexact Hfrac
            | bot _ => simp [LocalSlot.substSymB, SymVal.substSymB]; exact .rfl
            | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _ | slice _ _
            | box _ | boxDerefPtr _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
            | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
              simp [LocalSlot.substSymB, SymVal.substSymB]; exact .rfl
      · have hndg : x ≠ 1 ∨ sc.dropRoot? = none := by
          cases h : sc.dropRoot? with | none => exact Or.inr rfl | some _ => left; intro hx'; subst hx'; simp [h] at hdg
        cases hτx : sc.localTy? x with
        | none => unfold OwnLocalSlot; simp only [ite_eq_right hdg, hτx]; exact .rfl
        | some τ_x =>
          cases hpx : sc.localPty? x with
          | none => unfold OwnLocalSlot; simp only [ite_eq_right hdg, hτx, hpx]; exact .rfl
          | some pty =>
            cases s with
            | dead _ => unfold OwnLocalSlot; simp only [ite_eq_right hdg, hτx, hpx, LocalSlot.substSymB]; exact .rfl
            | live v =>
              simp only [LocalSlot.substSymB]
              rw [OwnLocalSlot_live_eq sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt γf fr sc.argCount wit₁.F_loc wit₁.llbcLoc hndg hτx hpx v]
              rw [OwnLocalSlot_live_eq sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt γf fr sc.argCount wit₁.F_loc wit₁.llbcLoc hndg hτx hpx (v.substSymB σ_new σ_old)]
              iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, Hown, Hfrac⟩
              iexists id, ba, sz, al, rty; isplitr; · ipureintro; exact hm
              isplitr; · iexact Hloc
              isplitl [Hown]; · iexact Hown
              iapply (os_ownValLoanFrac_substSymB sc.env wit₁.L wit₁.Γ wit₁.Γ_symB Γ_symB' wit₁.S γt
                σ_new σ_old hΓ' (wit₁.F_loc x) v τ_x (wit₁.llbcLoc x) (hfr_loc x v hx)).2
              iexact Hfrac)
    iexact Hloc
  isplitl [Han]
  · dsimp only [wit']; unfold OwnAnonSlots; dsimp only [SymState.substSymB]
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_an).2; rw [BigSepL.bigSepL_map]; dsimp only [Function.comp_def]
    iapply (BigSepL.bigSepL_mono (A := LLBC.Unnamed × SymVal) (l := Ω.anons.toList)
      (Φ := fun _ (p : LLBC.Unnamed × SymVal) => OwnAnonSlot sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt
        wit₁.anonTy? wit₁.F_anon wit₁.llbcAnon p.1 p.2)
      (Ψ := fun _ (p : LLBC.Unnamed × SymVal) => OwnAnonSlot sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt
        wit₁.anonTy? wit₁.F_anon wit₁.llbcAnon p.1 (p.2.substSymB σ_new σ_old))
      fun {_ p} hm => by
      rcases p with ⟨u, v⟩
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
      dsimp only [Function.comp_def]
      cases hτu : wit₁.anonTy? u with | none => unfold OwnAnonSlot; rw [hτu] | some τ_u =>
        rw [OwnAnonSlot_eq sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt wit₁.F_anon wit₁.llbcAnon hτu v]
        rw [OwnAnonSlot_eq sc.env wit₁.L wit₁.Γ Γ_symB' wit₁.S γt wit₁.F_anon wit₁.llbcAnon hτu (v.substSymB σ_new σ_old)]
        exact (os_ownValLoanFrac_substSymB sc.env wit₁.L wit₁.Γ wit₁.Γ_symB Γ_symB' wit₁.S γt
          σ_new σ_old hΓ' (wit₁.F_anon u) v τ_u (wit₁.llbcAnon u) (hfr_an u v hu)).2)
    iexact Han
  isplitr; · iapply hbdp' wit₁; iexact Hbdp
  isplitl [Hdag']
  · dsimp only [wit']
    irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hp_d, Hl_d⟩; isplitr; · ipureintro; exact hp_d
    · iexact Hl_d
  isplitl [hshrDag']; · dsimp only [wit']; iexact hshrDag'
  isplitl [Hled]; · dsimp only [wit']; ihave Hled' := hLed $$ Hled; unfold LocalShrLoanLedger.inv; dsimp only [ledger']; iexact Hled'
  isplitl [HabsLed]; · dsimp only [wit']; iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · dsimp only [wit', statRes']; irevert Hstat; unfold StaticShrLoanReserve.inv; iintro Hstat; dsimp only; iexact Hstat
  isplitl [Hcomp]
  · iapply (ComplSymsTokBag_congr_env sc.env.krate γt wit₁.complSyms
      (fun s hs => (hΓ'_comp s hs).symm) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)).1; iexact Hcomp
  iframe Hlb Hret

/-- Sealed `CharonStateInterp` wrapper for `substSymB`. -/
theorem CharonStateInterp_substSymB
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ_new σ_old : SymId} {ty : SymTy} {a : sc.ctx.carrier ty}
    (hfresh : Ω.SymFresh σ_new)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old))
    (hcoh' : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      let Γ_symB' := match wit₁.Γ_symB.get? σ_old with
        | some e => wit₁.Γ_symB.insert σ_new e | none => wit₁.Γ_symB.erase σ_new
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        ((Ω.substSymB σ_new σ_old).crateStaticView sc.sglob) wit₁.Γ Γ_symB' wit₁.S wit₁.L
        ((env_exec.insertVal σ_new ty a).renameSymBKey σ_new σ_old))
    (hinj' : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      RootLoanMapInj sc.ext ((Ω.substSymB σ_new σ_old).crateStaticView sc.sglob) sc.sglob wit₁.L)
    (hbdp' : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit₁.llbcLoc wit₁.llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit₁.llbcLoc wit₁.llbcAnon (Ω.substSymB σ_new σ_old))
    (hhosted_tr : ∀ (ℓ_r : LLBC.Loan) (h : SymHole) (snap : SymVal),
      h.read? Ω = some (.loanShr ℓ_r snap) →
      ∃ h' : SymHole, h'.read? (Ω.substSymB σ_new σ_old) = some (.loanShr ℓ_r (snap.substSymB σ_new σ_old)) ∧
        snap.containsSymB σ_new = false)
    (hfr_led : ∀ wit₁ : CharonStateWit sc γt Ω env_exec,
      ∀ e ∈ wit₁.ledger.entries, e.snap.containsSymB σ_new = false ∧ e.snap.containsSymB σ_old = false) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old)
        ((env_exec.insertVal σ_new ty a).renameSymBKey σ_new σ_old) :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_substSymB sc γt γf fr Ω env_exec wit hfresh hwf' hcoh' hinj' hbdp' hhosted_tr hfr_led).trans
      (by iintro ⟨%wit', _, Hb⟩; iapply (CharonStateInterp_intro wit'); iexact Hb)

/-! #### 2.5c DAG Forwarders Part 1 (`aliasInnerLoan`, `mintFreshLoan`, `absPerm`, `splitPendingMutBorrow*`) -/

private theorem os_findLoanShr?_hole_congr {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) {ℓ : LLBC.Loan} {h : SymHole}
    (hf : findLoanShr? Ω₁ ℓ = some (.symHole h)) :
    findLoanShr? Ω₂ ℓ = some (.symHole h) := by
  have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  simp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hf ⊢
  split at hf
  · exact hf
  · split at hf
    · exact hf
    · exfalso
      split at hf
      · simp only [Option.some.injEq] at hf; rename_i t3 h3
        obtain ⟨A, _, hfa'⟩ := hmem_findSome h3
        cases hfa'' : Ω₁.findAbs? A.id with
        | none => simp [hfa''] at hfa'
        | some _ => simp only [hfa'', Option.map_eq_some_iff] at hfa'; rcases hfa' with ⟨⟨_, _⟩, _, heq⟩; rw [← heq] at hf; cases hf
      · simp only [Option.map_eq_some_iff] at hf
        rcases hf with ⟨_, _, hmk⟩; cases hmk

/-- `env_exec.aliasInnerLoan ℓ_new ℓ₀` preservation (`ℓ_new` absent from `Ω.abs`). -/
theorem CharonStateInterpBody_aliasInnerLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (ℓ_new ℓ₀ : LLBC.Loan)
    (hno_abs_new : ∀ A ∈ Ω.abs, A.containsLoan ℓ_new = false ∧ A.containsBorrowMut ℓ_new = false) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      CharonStateInterpBody sc γt γf fr Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀)
        { wit with ledger := wit.ledger, absLedger := wit.absLedger, statRes := wit.statRes } := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, Hrest⟩
  have hio_abs_ne : ∀ A ∈ Ω.abs, ∀ ℓ, (A.containsLoan ℓ = true ∨ A.containsBorrowMut ℓ = true) →
      (env_exec.aliasInnerLoan ℓ_new ℓ₀).innerOrigin ℓ = env_exec.innerOrigin ℓ := fun A hA ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun h => by
      subst h; rcases hc with hc | hc
      · rw [(hno_abs_new A hA).1] at hc; cases hc
      · rw [(hno_abs_new A hA).2] at hc; cases hc
    dsimp only [SymExecEnv.aliasInnerLoan]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hwire' : CharonWireCoherent Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀).innerOrigin wit.ectx :=
    ⟨hwire.outerPipeIn_backed,
     fun C hC o r τ hm =>
       let ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC o r τ hm
       ⟨hr1, hr2, hdisj.elim
         (fun ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, hpt, htb, hio_eq, τ', hgb, hcmp⟩ =>
           Or.inl ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, hpt, htb,
             (hio_abs_ne P hP ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, he_p, by simp [AbsProjEntry.containsLoan]⟩))).trans hio_eq,
             τ', hgb, hcmp⟩)
         (fun ⟨M, hM, hm_par, hm_rest⟩ => Or.inr ⟨M, hM, hm_par, hm_rest⟩)⟩,
     fun P hP o r τ hm =>
       let ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP o r τ hm
       ⟨hr1, hr2, hdisj.elim
         (fun ⟨Al, hAl, hpa, ℓ₁, ty_in, hm_al, htb, hio_eq, τ', hgb, hcmp⟩ =>
           Or.inl ⟨Al, hAl, hpa, ℓ₁, ty_in, hm_al, htb,
             (hio_abs_ne Al hAl ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, hm_al, by simp [AbsProjEntry.containsLoan]⟩))).trans hio_eq,
             τ', hgb, hcmp⟩)
         (fun ⟨M, hM, hm_par, hm_rest⟩ => Or.inr ⟨M, hM, hm_par, hm_rest⟩)⟩,
     fun A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq => by
       have h1 := hio_abs_ne A₁ hA₁ ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩))
       have h2 := hio_abs_ne A₂ hA₂ ℓ₂ (Or.inl (List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩))
       exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 (h1.symm.trans (heq.trans h2))⟩
  have hvals : env_exec.vals = (env_exec.aliasInnerLoan ℓ_new ℓ₀).vals := rfl
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L
      (env_exec.aliasInnerLoan ℓ_new ℓ₀) :=
    { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ τ hc => by simpa only [← hvals] using hcoh.symCoherent σ τ hc
      symBCoherent := fun σ τ hc => by simpa only [← hvals] using hcoh.symBCoherent σ τ hc
      pinCoherent := fun ℓ sn H a w u hr hp => by simpa only [← hvals] using hcoh.pinCoherent ℓ sn H a w u hr hp
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ τ hc => by simpa only [← hvals] using hcoh.shrLoanSnapEval ℓ τ hc
      resLoanSnapEval := fun ℓ τ hc => by simpa only [← hvals] using hcoh.resLoanSnapEval ℓ τ hc }
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire', hpin_all, huns⟩
  iframe Hsglob Hloc Han Hbdp Hrest
  iapply (InterpAbsDag_aliasInnerLoan ℓ_new ℓ₀); iexact Hdag

theorem CharonStateInterp_aliasInnerLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (ℓ_new ℓ₀ : LLBC.Loan)
    (hno_abs_new : ∀ A ∈ Ω.abs, A.containsLoan ℓ_new = false ∧ A.containsBorrowMut ℓ_new = false) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀) :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_aliasInnerLoan sc γt γf fr Ω env_exec wit ℓ_new ℓ₀ hno_abs_new).trans
      (CharonStateInterp_intro _)

/-- `env_exec.mintFreshLoan liveLoans ℓ_fresh` preservation with full `GAP-3` `sw`/origin/wire equalities. -/
theorem CharonStateInterpBody_mintFreshLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_fresh) :
    let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) ∧
         (∀ p c i, slotRes' (.edge p c i) = wit.slotRes (.edge p c i)) ∧
         (env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∃ sw : LLBC.Loan → LLBC.Loan, Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = wit.slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = wit.slotRes (.outerToPipe o r)) ∧
           (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))))⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env'
          { wit with slotRes := slotRes', ectx := ectx' } := by
  intro env'
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, Hrest⟩
  have hm_vals : env'.vals = env_exec.vals := by
    dsimp only [env', SymExecEnv.mintFreshLoan]; split <;> rfl
  icases InterpAbsDag_mintFreshLoan liveLoans ℓ_fresh $$ Hdag with
    ⟨%slotRes', %ectx', %⟨hsr_loan, hsr_proj, hsr_edge, henv_m, _, ⟨sw, hinj_sw, hio_sw, hsr_wire, hect_eq⟩⟩, Hdag'⟩
  have hio_abs_eq : ∀ (A : RegionAbs), A ∈ Ω.abs → ∀ (ℓ : LLBC.Loan), A.containsLoan ℓ = true →
      env'.innerOrigin ℓ = sw (env_exec.innerOrigin ℓ) := fun A hA ℓ hl =>
    have hm_Ω : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, hl⟩)))
    (hio_sw ℓ hm_Ω (fun h => hfresh ((mem_allLoans_iff_containsLoan Ω _).mp (h ▸ hm_Ω)))).symm
  have hwire' : CharonWireCoherent Ω env'.innerOrigin ectx' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC ⟨o, r, τ⟩ hm
      rw [(hect_eq C.id).2.2.1, List.mem_map] at hm; rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
      obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C hC (o₀, r, τ) hm₀
      exact ⟨P, hP, hp1, by rw [(hect_eq P.id).2.2.2]; exact List.mem_map.mpr ⟨(o₀, r, τ), hp2, rfl⟩⟩
    · intro C hC o r τ hm
      rw [(hect_eq C.id).1, List.mem_map] at hm; rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
      obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC o₀ r τ hm₀
      refine ⟨hr1, hr2, ?_⟩
      rcases hdisj with ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, τ', hgb, hcmp⟩ |
          ⟨M, hM, hm_par, hm_rest⟩
      · exact Or.inl ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb,
          hio_abs_eq P hP ℓ₀ (List.any_eq_true.mpr ⟨_, he_p, by simp [AbsProjEntry.containsLoan]⟩), τ', hgb, hcmp⟩
      · refine Or.inr ⟨M, hM, hm_par, ?_⟩
        rcases hm_rest with hc | ⟨P_out, hPo, τ_out, hp_po, hio_po, hcmp⟩
        · exact Or.inl hc
        · exact Or.inr ⟨P_out, hPo, τ_out, hp_po,
            by rw [(hect_eq P_out.id).2.1]; exact List.mem_map.mpr ⟨(o₀, r, τ_out), hio_po, rfl⟩, hcmp⟩
    · intro P hP o r τ hm
      rw [(hect_eq P.id).2.1, List.mem_map] at hm; rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
      obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP o₀ r τ hm₀
      refine ⟨hr1, hr2, ?_⟩
      rcases hdisj with ⟨Al, hAl, hpa, ℓ₀, ty_in, hm_al, htb, rfl, τ', hgb, hcmp⟩ |
          ⟨M, hM, hm_par, hm_rest⟩
      · exact Or.inl ⟨Al, hAl, hpa, ℓ₀, ty_in, hm_al, htb,
          hio_abs_eq Al hAl ℓ₀ (List.any_eq_true.mpr ⟨_, hm_al, by simp [AbsProjEntry.containsLoan]⟩), τ', hgb, hcmp⟩
      · refine Or.inr ⟨M, hM, hm_par, ?_⟩
        rcases hm_rest with hc | ⟨C_in, hCi, τ_in, hp_ci, hii_ci, hcmp⟩
        · exact Or.inl hc
        · exact Or.inr ⟨C_in, hCi, τ_in, hp_ci,
            by rw [(hect_eq C_in.id).1]; exact List.mem_map.mpr ⟨(o₀, r, τ_in), hii_ci, rfl⟩, hcmp⟩
    · intro A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq
      have h1 := hio_abs_eq A₁ hA₁ ℓ₁ (List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩)
      have h2 := hio_abs_eq A₂ hA₂ ℓ₂ (List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩)
      exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 (hinj_sw (h1.symm.trans (heq.trans h2)))
  have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω :=
    ⟨fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => by
      rw [hsr_loan]; exact huns.1 ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast,
     huns.2.1, huns.2.2.1, huns.2.2.2⟩
  iexists slotRes', ectx'
  isplitr
  · ipureintro; exact ⟨hsr_loan, hsr_proj, hsr_edge, henv_m, sw, hinj_sw, hio_sw, hsr_wire, hect_eq⟩
  isplitr; · ipureintro; exact hwf
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env' :=
    { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ τ hc => by simpa only [← hm_vals] using hcoh.symCoherent σ τ hc
      symBCoherent := fun σ τ hc => by simpa only [← hm_vals] using hcoh.symBCoherent σ τ hc
      pinCoherent := fun ℓ sn H a w u hr hp => by simpa only [← hm_vals] using hcoh.pinCoherent ℓ sn H a w u hr hp
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ τ hc => by simpa only [← hm_vals] using hcoh.shrLoanSnapEval ℓ τ hc
      resLoanSnapEval := fun ℓ τ hc => by simpa only [← hm_vals] using hcoh.resLoanSnapEval ℓ τ hc }
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire', hpin_all, huns'⟩
  iframe Hsglob Hloc Han Hbdp Hdag' Hrest

theorem CharonStateInterp_mintFreshLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_fresh) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.mintFreshLoan liveLoans ℓ_fresh) :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_mintFreshLoan sc γt γf fr Ω env_exec wit liveLoans ℓ_fresh hfresh).trans
      (by iintro ⟨%sr', %ec', %_, Hb⟩; iapply (CharonStateInterp_intro _); iexact Hb)

private theorem os_resolvePlace_congr_loc_an {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) {bp : SymPlace} {hb : SymHole}
    (h : ResolvePlace Ω₁ bp hb) : ResolvePlace Ω₂ bp hb := by
  have hread : ∀ (h₀ : SymHole) (w : SymVal), h₀.read? Ω₁ = some w → h₀.read? Ω₂ = some w := fun h₀ w hr => by
    cases h₀ <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
  induction h with
  | loc hx => exact .loc (by simpa [SymState.getLocal?, ← hloc] using hx)
  | fieldTuple _ hr hf ih => exact .fieldTuple ih (hread _ _ hr) hf
  | fieldVariant _ hr hf ih => exact .fieldVariant ih (hread _ _ hr) hf
  | indexArray _ hr hi ih => exact .indexArray ih (hread _ _ hr) hi
  | indexSlice _ hr hi ih => exact .indexSlice ih (hread _ _ hr) hi
  | derefMut _ hr ih => exact .derefMut ih (hread _ _ hr)
  | derefBox _ hr ih => exact .derefBox ih (hread _ _ hr)
  | derefBoxPtr _ hr1 _ hr2 ih1 ih2 => exact .derefBoxPtr ih1 (hread _ _ hr1) ih2 (hread _ _ hr2)

theorem os_boxDerefPtrCoherence_congr_loc_an (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω₁ Ω₂ : SymState} (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₂ := by
  have hall : Ω₂.allBoxDerefPtrPlaces = Ω₁.allBoxDerefPtrPlaces := by
    simp [SymState.allBoxDerefPtrPlaces, hloc, hanon]
  have hread_iff : ∀ (h : SymHole) w, h.read? Ω₂ = some w ↔ h.read? Ω₁ = some w := fun h w => by
    cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon]
  have hbdp_unfold : BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      ⌜Ω₁.boxDerefPtrsAlive⌝ ∗ BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ := by
    unfold BoxDerefPtrCoherence; iintro ⟨%halive, #Hlist⟩
    isplitr; · ipureintro; exact halive
    isplitr; · ipureintro; exact halive
    iexact Hlist
  iintro Hbdp
  icases hbdp_unfold $$ Hbdp with ⟨%halive, Hbdp⟩
  iapply (BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty?
    (llbcLoc := llbcLoc) (llbcAnon := llbcAnon) (llbcLoc' := llbcLoc) (llbcAnon' := llbcAnon)
    (fun bp hm => by
      obtain ⟨hb, inner, hr, hrd⟩ := halive bp (hall ▸ hm)
      exact ⟨hb, inner, os_resolvePlace_congr_loc_an hloc hanon hr, (hread_iff hb _).mpr hrd⟩)
    (fun bp hm => hall ▸ hm)
    (fun bp hb inner p_heap inner_v _ hres hread hll hraw =>
      ⟨inner, inner_v, os_resolvePlace_congr_loc_an hloc hanon hres, (hread_iff hb _).mpr hread, hll,
       fun h_src it hs => hraw h_src it ((hread_iff h_src _).mp hs),
       fun _ _ _ => ⟨rfl, rfl⟩,
       fun u C hhb => by
         subst hhb; simp only [SymHole.read?] at hread
         cases hget : Ω₁.getAnon? u with
         | none => simp [hget] at hread
         | some v => simp only [SymState.getAnon?, ← hanon]; exact Option.isSome_iff_exists.mpr ⟨v, hget⟩⟩))
  iexact Hbdp

private theorem os_findLoanShr?_hole_congr_gen {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some t) (ht : t.isHoleTarget = true)
    (hr : t.read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  cases t with
  | symHole h =>
    refine ⟨.symHole h, os_findLoanShr?_hole_congr hloc han hf, rfl, ?_⟩
    cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← han] using hr
  | absHole aid idx C => exact habs_shr ℓ aid idx C snap hf hr
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

private theorem os_count_shrLoansInVal_extract?_pos {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan} {snap : SymVal}
    (h : C.extract? v = some (.loanShr ℓ snap)) : 1 ≤ (shrLoansInVal v).count ℓ := by
  rw [SymValCtx.extract?_eq_some_iff] at h; subst h; rw [count_shrLoansInVal_plug]
  have h1 : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 + (shrLoansInVal snap).count ℓ := by
    simp [shrLoansInVal, collectInVal_loanShr]; omega
  omega

private theorem os_sum_list_append_cons_ge {α : Type _} (f : α → Nat)
    (pre₁ pre₂ post₁ post₂ : List α) (m₁ m₂ : α)
    (heq : pre₁ ++ m₁ :: post₁ = pre₂ ++ m₂ :: post₂) (hlt : pre₁.length < pre₂.length) :
    f m₁ + f m₂ ≤ ((pre₂ ++ m₂ :: post₂).map f).sum := by
  have hget := congrArg (·[pre₁.length]?) heq
  simp only [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero] at hget
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hget.symm)
  simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

private theorem os_extract?_list_unique {ℓ : LLBC.Loan} {fs : List SymVal}
    (hc : (shrLoansInVal (.tuple fs)).count ℓ ≤ 1)
    {pre₁ pre₂ post₁ post₂ : List SymVal} {mid₁ mid₂ snap₁ snap₂ : SymVal} {C₁ C₂ : SymValCtx}
    (heq : pre₁ ++ mid₁ :: post₁ = pre₂ ++ mid₂ :: post₂) (hfs : fs = pre₁ ++ mid₁ :: post₁)
    (h1 : C₁.extract? mid₁ = some (.loanShr ℓ snap₁)) (h2 : C₂.extract? mid₂ = some (.loanShr ℓ snap₂)) :
    mid₁ = mid₂ ∧ (shrLoansInVal mid₁).count ℓ ≤ 1 := by
  subst hfs
  have hsum : ((pre₁ ++ mid₁ :: post₁).map fun f => (shrLoansInVal f).count ℓ).sum ≤ 1 := by
    simpa [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map] using hc
  have hm1 := os_count_shrLoansInVal_extract?_pos h1
  have hm2 := os_count_shrLoansInVal_extract?_pos h2
  have hlen : pre₁.length = pre₂.length := by
    by_cases hlt : pre₁.length < pre₂.length
    · have := os_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₁ pre₂ post₁ post₂ mid₁ mid₂ heq hlt
      rw [← heq] at this; omega
    · by_cases hgt : pre₂.length < pre₁.length
      · have := os_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₂ pre₁ post₂ post₁ mid₂ mid₁ heq.symm hgt; omega
      · omega
  obtain ⟨_, rfl, _⟩ := append_cons_inj_of_length_eq hlen heq
  refine ⟨rfl, ?_⟩
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum; omega

private theorem os_extract?_loanShr_unique {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v snap₁ snap₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 →
      C₁.extract? v = some (.loanShr ℓ snap₁) →
      C₂.extract? v = some (.loanShr ℓ snap₂) →
      snap₁ = snap₂
  | .hole, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h1; subst h1
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact h2.2
    | loanShr ℓ' C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      have hp := os_count_shrLoansInVal_extract?_pos h2
      have hcnt : (shrLoansInVal (.loanShr ℓ snap₁)).count ℓ = 1 + (shrLoansInVal snap₁).count ℓ := by
        simp [shrLoansInVal, collectInVal_loanShr]; omega
      omega
    | _ => simp [SymValCtx.extract?] at h2
  | .box C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i inner
    cases C₂ with
    | box C₂' => exact os_extract?_loanShr_unique C₁' C₂' inner snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_box] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .borrowMut ℓ' C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ inner; split at h1 <;> try contradiction
    cases C₂ with
    | borrowMut ℓ'' C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      exact os_extract?_loanShr_unique C₁' C₂' inner snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_borrowMut] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .loanShr ℓ' C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ snap; split at h1 <;> try contradiction
    rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq
    have hp := os_count_shrLoansInVal_extract?_pos h1
    have hcnt : (shrLoansInVal (.loanShr ℓ' snap)).count ℓ = (if ℓ' = ℓ then 1 else 0) + (shrLoansInVal snap).count ℓ := by
      have hplug := count_shrLoansInVal_plug (.loanShr ℓ' .hole) snap ℓ
      have hctx : (shrLoansInCtx (.loanShr ℓ' .hole)).count ℓ = if ℓ' = ℓ then 1 else 0 := by
        change ([ℓ']).count ℓ = _; simp only [List.count_cons, List.count_nil, beq_iff_eq]; split <;> omega
      rw [SymValCtx.plug, SymValCtx.plug_hole] at hplug; omega
    have hne : ℓ' ≠ ℓ := fun h0 => by subst h0; simp only [↓reduceIte] at hcnt; omega
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact absurd h2.1 hne
    | loanShr ℓ'' C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      exact os_extract?_loanShr_unique C₁' C₂' snap snap₁ snap₂ (by omega) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .tuple pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i fs; simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | tuple pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩; obtain ⟨hm, hc'⟩ := os_extract?_list_unique hc heq rfl h1' h2'
      subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .variant tid vid d pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i tid₀ vid₀ d₀ fs; split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | variant tid₂ vid₂ d₂ pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        simpa [shrLoansInVal, collectInVal_variant, collectInVal_tuple] using hc
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique hc_tup heq rfl h1' h2'
      subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .array et pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i et₀ fs; split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | array et₂ pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        simpa [shrLoansInVal, collectInVal_array, collectInVal_tuple] using hc
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique hc_tup heq rfl h1' h2'
      subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .slice et pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i et₀ fs; split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | slice et₂ pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        simpa [shrLoansInVal, collectInVal_slice, collectInVal_tuple] using hc
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique hc_tup heq rfl h1' h2'
      subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2

private theorem os_absHole_unique_snap {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {aid₁ aid₂ idx₁ idx₂ C₁ C₂ snap₁ snap₂}
    (hr₁ : (SymReadTarget.absHole aid₁ idx₁ C₁).read? Ω = some (.loanShr ℓ snap₁))
    (hr₂ : (SymReadTarget.absHole aid₂ idx₂ C₂).read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have h1 := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at h1
  simp only [count_flatMap_eq_sum] at h1
  have habs_val : ∀ (e : AbsProjEntry) (v : SymVal), e.val? = some v →
      (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
    intro e v hv; cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv
    · simp [shrLoansInAbsEntry]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
  have habs_idx : ∀ (es : List AbsProjEntry) (idx : Nat) (e : AbsProjEntry), es[idx]? = some e →
      (shrLoansInAbsEntry e).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
    intro es idx e he; obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_getElem? he)
    rw [hsp, List.flatMap_append, List.flatMap_cons]; simp [List.count_append]; omega
  simp only [SymReadTarget.read?] at hr₁ hr₂
  cases hfa₁ : Ω.findAbs? aid₁ <;> simp only [hfa₁] at hr₁ <;> try contradiction
  rename_i A₁; cases he₁ : A₁.entries[idx₁]? <;> simp only [he₁] at hr₁ <;> try contradiction
  rename_i e₁; simp only [Option.bind_eq_some_iff] at hr₁; rcases hr₁ with ⟨v₁, hv₁, hr₁'⟩
  cases hfa₂ : Ω.findAbs? aid₂ <;> simp only [hfa₂] at hr₂ <;> try contradiction
  rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
  rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
  have he1_pos : 1 ≤ (shrLoansInAbsEntry e₁).count ℓ :=
    Nat.le_trans (os_count_shrLoansInVal_extract?_pos hr₁') (habs_val e₁ v₁ hv₁)
  have he2_pos : 1 ≤ (shrLoansInAbsEntry e₂).count ℓ :=
    Nat.le_trans (os_count_shrLoansInVal_extract?_pos hr₂') (habs_val e₂ v₂ hv₂)
  have hp₁ := Nat.le_trans he1_pos (habs_idx A₁.entries idx₁ e₁ he₁)
  have hp₂ := Nat.le_trans he2_pos (habs_idx A₂.entries idx₂ e₂ he₂)
  have habs_le : (shrLoansInAbs A₁).count ℓ ≤ (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum := by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
    rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  rw [shrLoansInAbs] at habs_le
  by_cases haid : aid₁ = aid₂
  · subst haid; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
    have hc_abs : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ 1 := by omega
    by_cases hidx : idx₁ = idx₂
    · subst hidx; rw [he₁] at he₂; injection he₂ with heq; subst heq
      rw [hv₁] at hv₂; injection hv₂ with hv; subst hv
      exact os_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂
        (Nat.le_trans (Nat.le_trans (habs_val e₁ v₁ hv₁) (habs_idx A₁.entries idx₁ e₁ he₁)) hc_abs) hr₁' hr₂'
    · have aux : ∀ (es : List AbsProjEntry) (i j : Nat) (x y : AbsProjEntry), i < j →
          es[i]? = some x → es[j]? = some y → (shrLoansInAbsEntry x).count ℓ + (shrLoansInAbsEntry y).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
        intro es i j x y hlt hxi hxj; induction es generalizing i j with
        | nil => simp at hxi
        | cons e es ih =>
          cases i with
          | zero => cases j with | zero => omega | succ j' =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hxi; subst hxi
            have := habs_idx es j' y hxj; simp only [List.flatMap_cons, List.count_append]; omega
          | succ i' => cases j with | zero => omega | succ j' =>
            have := ih i' j' (by omega) hxi hxj; simp only [List.flatMap_cons, List.count_append]; omega
      by_cases hlt : idx₁ < idx₂
      · have := aux A₁.entries idx₁ idx₂ e₁ e₂ hlt he₁ he₂; omega
      · have := aux A₁.entries idx₂ idx₁ e₂ e₁ (by omega) he₂ he₁; omega
  · obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
    have hmem₂ := List.mem_of_find?_eq_some hfa₂
    have hid₁ : (A₁.id == aid₁) = true := (List.find?_eq_some_iff_append.mp hfa₁).1
    have hid₂ : (A₂.id == aid₂) = true := (List.find?_eq_some_iff_append.mp hfa₂).1
    have hneA : A₁ ≠ A₂ := fun heq => by subst heq; simp only [beq_iff_eq] at hid₁ hid₂; exact haid (hid₁.symm.trans hid₂)
    rw [hsp, List.mem_append, List.mem_cons] at hmem₂; simp only [shrLoansInAbs] at h1 habs_le
    rcases hmem₂ with hp | heq | hq
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hp; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
    · exact absurd heq.symm hneA
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega

private theorem os_findLoanShrInList?_isSome :
    ∀ (pre post : List SymVal) (mid : SymVal) (ℓ : LLBC.Loan),
      (findLoanShrInVal? ℓ mid).isSome = true →
      (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true
  | [], post, mid, ℓ, hm => by
    rw [findLoanShrInList?.eq_def]
    cases h : findLoanShrInVal? ℓ mid <;> simp [h] at hm ⊢
  | x :: xs, post, mid, ℓ, hm => by
    rw [findLoanShrInList?.eq_def]; dsimp only
    cases h : findLoanShrInVal? ℓ x <;> simp [h]
    have h2 := os_findLoanShrInList?_isSome xs post mid ℓ hm
    cases hf : findLoanShrInList? ℓ (xs ++ mid :: post) <;> simp [hf] at h2 ⊢

private theorem os_extract?_loanShr_findLoanShrInVal? :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ snap) →
      (findLoanShrInVal? ℓ v).isSome = true
  | .hole, v, ℓ, snap, h => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h
    rw [findLoanShrInVal?.eq_def]; simp
  | .box C, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rename_i inner; rw [findLoanShrInVal?.eq_def]
    have ih := os_extract?_loanShr_findLoanShrInVal? C inner h
    cases hf : findLoanShrInVal? ℓ inner <;> simp [hf] at ih ⊢
  | .borrowMut ℓ' C, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ inner; split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]
    have ih := os_extract?_loanShr_findLoanShrInVal? C inner h
    cases hf : findLoanShrInVal? ℓ inner <;> simp [hf] at ih ⊢
  | .loanShr ℓ' C, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ inner; split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; dsimp only
    by_cases hb : (ℓ₀ == ℓ) = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have ih := os_extract?_loanShr_findLoanShrInVal? C inner h
      cases hf : findLoanShrInVal? ℓ inner <;> simp [hf] at ih ⊢
  | .tuple pre C post, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]
    have h2 := os_findLoanShrInList?_isSome pre post mid ℓ (os_extract?_loanShr_findLoanShrInVal? C mid hm)
    cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
  | .variant _ _ _ pre C post, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]
    have h2 := os_findLoanShrInList?_isSome pre post mid ℓ (os_extract?_loanShr_findLoanShrInVal? C mid hm)
    cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
  | .array _ pre C post, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]
    have h2 := os_findLoanShrInList?_isSome pre post mid ℓ (os_extract?_loanShr_findLoanShrInVal? C mid hm)
    cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
  | .slice _ pre C post, v, ℓ, snap, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]
    have h2 := os_findLoanShrInList?_isSome pre post mid ℓ (os_extract?_loanShr_findLoanShrInVal? C mid hm)
    cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢

theorem os_findLoanShr?_abs_preserve {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hua₂ : Ω₂.AllUniqueAbs) (huniq₂ : Ω₂.UniqueLoanDefs)
    {ℓ : LLBC.Loan} {aid : AbsId} {idx : Nat} {C : SymValCtx} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some (.absHole aid idx C))
    (hex₂ : ∃ A₂ ∈ Ω₂.abs, ∃ (idx₂ : Nat) (C₂ : SymValCtx),
      (A₂.entries[idx₂]?.bind (fun (e : AbsProjEntry) => e.val?.bind C₂.extract?)) = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  have hfindAbs_self : ∀ {Ω : SymState}, Ω.AllUniqueAbs → ∀ {A : RegionAbs}, A ∈ Ω.abs → Ω.findAbs? A.id = some A := by
    intro Ω hua A hA
    have his : (Ω.findAbs? A.id).isSome = true := by
      dsimp only [SymState.findAbs?]; rw [List.find?_isSome]; exact ⟨A, hA, by simp⟩
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp his
    exact hua.eq_of_findAbs? hB hA rfl ▸ hB
  obtain ⟨A₂, hA₂, idx₂, C₂, hread₂⟩ := hex₂
  have hfa₂_self := hfindAbs_self hua₂ hA₂
  have hr_orig₂ : (SymReadTarget.absHole A₂.id idx₂ C₂).read? Ω₂ = some (.loanShr ℓ snap) := by
    simp only [SymReadTarget.read?, hfa₂_self]; cases h : A₂.entries[idx₂]? <;> simp_all
  dsimp only [findLoanShr?] at hf ⊢
  simp only [hloc, hanon] at hf ⊢
  have hgetL : ∀ x, Ω₁.getLocal? x = Ω₂.getLocal? x := fun x => by simp [SymState.getLocal?, hloc]
  have hgetA : ∀ u, Ω₁.getAnon? u = Ω₂.getAnon? u := fun u => by simp [SymState.getAnon?, hanon]
  simp only [hgetL, hgetA] at hf
  split at hf
  · rename_i t₁ hL
    obtain ⟨⟨x, _⟩, _, hfx⟩ := hmem_findSome hL
    cases hgx : Ω₂.getLocal? x <;> rw [hgx] at hfx <;> try contradiction
    rename_i s; cases s <;> dsimp only at hfx <;> try contradiction
    simp only [Option.map_eq_some_iff] at hfx; rcases hfx with ⟨_, _, rfl⟩; cases hf
  · split at hf
    · rename_i t₂ hAn
      obtain ⟨⟨u, _⟩, _, hfu⟩ := hmem_findSome hAn
      cases hgu : Ω₂.getAnon? u <;> rw [hgu] at hfu <;> try contradiction
      simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨_, _, rfl⟩; cases hf
    · rename_i _ hL_n _ hAn_n
      try rw [hL_n, hAn_n]
      split
      · rename_i t₃ hAb₂
        obtain ⟨B', _, hB'_eq⟩ := hmem_findSome hAb₂
        have ht₃_hole : t₃.isHoleTarget = true := by
          cases hfa' : Ω₂.findAbs? B'.id with
          | none => simp [hfa'] at hB'_eq
          | some _ => simp only [hfa', Option.map_eq_some_iff] at hB'_eq; rcases hB'_eq with ⟨⟨_, _⟩, _, rfl⟩; rfl
        have hfin₂ : findLoanShr? Ω₂ ℓ = some t₃ := by
          dsimp only [findLoanShr?]; simp only [hL_n, hAn_n, hAb₂]
        obtain ⟨snap', hr'⟩ : ∃ snap', t₃.read? Ω₂ = some (.loanShr ℓ snap') := by
          rcases findLoanShr?_sound hfin₂ with ⟨_, s, hrs⟩ | ⟨_, _, heq⟩
          · exact ⟨s, hrs⟩
          · rw [heq] at ht₃_hole; cases ht₃_hole
        cases t₃ with
        | absHole aid' idx' C' =>
          have hsn_eq := os_absHole_unique_snap huniq₂ hr' hr_orig₂
          exact ⟨.absHole aid' idx' C', rfl, rfl, hsn_eq ▸ hr'⟩
        | symHole _ | staticLoan _ _ _ | global _ _ =>
          cases hfa' : Ω₂.findAbs? B'.id with
          | none => simp [hfa'] at hB'_eq
          | some _ => simp only [hfa', Option.map_eq_some_iff] at hB'_eq; rcases hB'_eq with ⟨⟨_, _⟩, _, hmk⟩; cases hmk
      · rename_i heq₃
        exfalso
        have hnone_sub := List.findSome?_eq_none_iff.mp heq₃ A₂ hA₂
        rw [hfa₂_self] at hnone_sub
        simp only [Option.map_eq_none_iff] at hnone_sub
        clear hr_orig₂
        generalize A₂.entries = es at hnone_sub hread₂
        generalize (0 : Nat) = k₀ at hnone_sub
        induction es generalizing k₀ idx₂ with
        | nil => cases idx₂ <;> simp at hread₂
        | cons e es ih =>
          cases idx₂ with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some, Option.bind_eq_some_iff] at hread₂
            rcases hread₂ with ⟨v, hv, hex⟩
            have his := os_extract?_loanShr_findLoanShrInVal? C₂ v hex
            conv at hnone_sub => lhs; whnf
            rw [hv, Option.bind_some] at hnone_sub
            cases hfv : findLoanShrInVal? ℓ v <;> simp [hfv] at his hnone_sub
          | succ j =>
            simp only [List.getElem?_cons_succ] at hread₂
            conv at hnone_sub => lhs; whnf
            cases hv : e.val? with
            | none => rw [hv, Option.bind_none] at hnone_sub; exact ih (k₀ := k₀ + 1) (idx₂ := j) hread₂ hnone_sub
            | some v =>
              rw [hv, Option.bind_some] at hnone_sub
              cases hfv : findLoanShrInVal? ℓ v with
              | some _ => simp [hfv] at hnone_sub
              | none => rw [hfv] at hnone_sub; exact ih (k₀ := k₀ + 1) (idx₂ := j) hread₂ hnone_sub

private theorem os_findLoanShr?_abs_perm {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hua₂ : Ω₂.AllUniqueAbs) (huniq₂ : Ω₂.UniqueLoanDefs)
    {ℓ aid idx C snap}
    (hf : findLoanShr? Ω₁ ℓ = some (.absHole aid idx C))
    (hr : (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  simp only [SymReadTarget.read?] at hr
  cases hfa₁ : Ω₁.findAbs? aid with
  | none => simp [hfa₁] at hr
  | some A₁ =>
    simp only [hfa₁] at hr
    exact os_findLoanShr?_abs_preserve hloc hanon hua₂ huniq₂ hf
      ⟨A₁, hperm.subset (List.mem_of_find?_eq_some hfa₁), idx, C, by cases h : A₁.entries[idx]? <;> simp_all⟩

private theorem os_extract?_loanShr_containsBorrowShrRes (ℓ_drop : LLBC.Loan) :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ' : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ_drop = true →
      v.containsBorrowShrRes ℓ_drop = true
  | .hole, v, _, snap, h, hs => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h
    simpa [SymVal.containsBorrowShrRes] using hs
  | .box C, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .borrowMut _ C, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .loanShr _ C, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .tuple pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .variant _ _ _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .array _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .slice _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩

private theorem os_readTarget_loanShr_containsBorrowShrRes {Ω : SymState} {t : SymReadTarget}
    {ℓ' ℓ_drop : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ' snap))
    (hs : snap.containsBorrowShrRes ℓ_drop = true) :
    Ω.containsBorrowShrRes ℓ_drop := by
  cases t with
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact Or.inl ⟨x, _, hx, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hc := os_extract?_loanShr_containsBorrowShrRes ℓ_drop C v hex hs
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ | loanShr _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

private theorem os_evalSymVal_congr_loc_an_stat_guarded {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (keep : LLBC.Loan → Prop)
    (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
      t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ = true → keep ℓ)
    (hvals : Γ₁ = Γ₂) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ₁ v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₂ v τ a) := by
  subst hvals
  intro v τ a h hk
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglob Ω₁ Γ₁
    (fun v τ a _ => (∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₁ v τ a)
    (fun vs el as' _ => (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ₁ vs el as')
    (fun vs τs tup _ => (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ₁ vs τs tup)
    (fun b _ => .bool b) (fun _ _ _ hu _ => .uint _ _ _ hu) (fun _ _ _ hi _ => .sint _ _ _ hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq _ => .sym hg hty heq) (fun hg hty heq _ => .symB hg hty heq)
    (fun hg hty heq _ => .symSliceAsArray hg hty heq) (fun hg hty heq _ => .symBSliceAsArray hg hty heq)
    (fun _ ih hk0 => .box (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun _ ih hk0 => .borrowMut (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun {ℓ _ _ _ t_loan snap _} hf ht hr _ ih hk0 =>
      have hkℓ : keep ℓ := hk0 ℓ (by simp [SymVal.containsBorrowShrRes])
      have hsub : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          refine ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C snap hkℓ hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      let ⟨_, hf', ht', hr'⟩ := hsub
      .borrowShrLocal hf' ht' hr' (ih fun ℓ₀ hc => hkeep_Ω t_loan ℓ snap ℓ₀ ht hr hc))
    (fun {ℓ _ _ _ t_loan snap _} hf ht hr _ ih hk0 =>
      have hkℓ : keep ℓ := hk0 ℓ (by simp [SymVal.containsBorrowShrRes])
      have hsub : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          refine ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C snap hkℓ hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      let ⟨_, hf', ht', hr'⟩ := hsub
      .borrowRes hf' ht' hr' (ih fun ℓ₀ hc => hkeep_Ω t_loan ℓ snap ℓ₀ ht hr hc))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hst hng hg hty heq _ => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, ← hstat] using hst) hng hg hty heq)
    (fun _ ih hk0 => .loanShr (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun hty hlen _ ih hk0 => .array hty hlen (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty _ ih hk0 => .slice hty (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty _ ih hk0 => .arrayAsSlice hty (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty hlen _ ih hk0 => .sliceAsArray hty hlen (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun _ heq ha ih hk0 => .tuple (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) heq ha)
    (fun _ heq ih hk0 => .pattern (ih hk0) heq)
    (fun hfl _ hpk ih hk0 => .structAdt hfl (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) hpk)
    (fun hfl _ hpk ih hk0 => .enumAdt hfl (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hk0 => .cons (ih1 (hk0 _ (.head _))) (ih2 fun f hf => hk0 f (.tail _ hf)))
    (fun _ => .nil)
    (fun _ ih hk0 => .single (ih (hk0 _ (.head _))))
    (fun _ _ ih1 ih2 hk0 => .cons (ih1 (hk0 _ (.head _))) (ih2 fun f hf => hk0 f (.tail _ hf)))
    v τ a h hk

private theorem os_evalSymVal_congr_loc_an_stat {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : Γ₁ = Γ₂) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₂ v τ a) := fun h =>
  os_evalSymVal_congr_loc_an_stat_guarded hloc hanon hstat (fun _ => True)
    (fun ℓ aid idx C snap _ => habs_shr ℓ aid idx C snap) (fun _ _ _ _ _ _ _ => trivial) hvals h (fun _ _ => trivial)

theorem os_symEnvCoherence_congr_loc_an_stat_ne {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    (ℓ_drop : LLBC.Loan)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hnoBor : ¬ Ω₁.containsBorrowShrRes ℓ_drop)
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (hnoSymB : ∀ σ e, Ω₁.containsSymB σ → Γ_symB.get? σ = some e → e.valSym.containsBorrowShrRes ℓ_drop = false)
    (habs_shr : ∀ ℓ aid idx C snap, ℓ ≠ ℓ_drop →
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ :=
  have hkeep_Ω : ∀ (t : SymReadTarget) ℓ' snap ℓ, t.isHoleTarget = true →
      t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop :=
    fun t ℓ' snap ℓ ht hr hs heq => hnoBor (heq ▸ os_readTarget_loanShr_containsBorrowShrRes ht hr hs)
  have hev_ne : ∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded hloc hanon hstat (fun ℓ => ℓ ≠ ℓ_drop) habs_shr hkeep_Ω hvals
  have hcs_env : ∀ {σ τ' v}, SymValContainsSymBTy σ τ' v → v.containsSymB σ = true := by
    intro σ τ' v h; induction h with
    | symB => simp [SymVal.containsSymB]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hmem, ih⟩
  have hleaf_res : ∀ {ℓ : LLBC.Loan} {v : SymVal}, symValContainsBorrowShrLeaf ℓ v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ v; induction v using SymVal.ind with
    | borrowShr _ _ => intro h; cases h; simp [SymVal.containsBorrowShrRes]
    | box _ ih => intro h; cases h with | box h' => simpa [SymVal.containsBorrowShrRes] using ih h'
    | borrowMut _ _ ih => intro h; cases h with | borrowMut h' => simpa [SymVal.containsBorrowShrRes] using ih h'
    | loanShr _ _ ih => intro h; cases h with | loanShr h' => simpa [SymVal.containsBorrowShrRes] using ih h'
    | tuple fs ih =>
      intro h; cases h with | tuple hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | variant _ _ _ fs ih =>
      intro h; cases h with | variant hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | array _ fs ih =>
      intro h; cases h with | array hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | slice _ fs ih =>
      intro h; cases h with | slice hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | _ => intro h; cases h
  { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
    staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
    symCoherent := fun σ τ hc => by
      simpa only [← hvals] using hcoh.symCoherent σ τ (by simpa [SymStateContainsEnvSymTy, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc)
    symBCoherent := fun σ τ hc => by
      have hsb₂ : Ω₂.containsSymB σ := by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
        · exact Or.inl ⟨x, v, hx, hcs_env hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hcs_env hv⟩)
      obtain ⟨e, a_l1, heq, hget, hv, hev⟩ := hcoh.symBCoherent σ τ (by simpa [SymStateContainsEnvSymBTy, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc)
      refine ⟨e, a_l1, heq, hget, hvals ▸ hv, hev_ne hev fun ℓ hc' heq' => ?_⟩
      rw [heq', hnoSymB σ e (hsb_sub σ hsb₂) hget] at hc'; cases hc'
    pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
      have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
      obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp
      exact ⟨τ_s, hres, a_l1, hrel, hev_ne hev fun ℓ₀ hc heq =>
        hkeep_Ω (.symHole h) ℓ sn ℓ₀ rfl hr1 hc heq⟩
    sglobCoherent := hcoh.sglobCoherent
    shrLoanSnapEval := fun ℓ τ hc => by
      rcases hcoh.shrLoanSnapEval ℓ τ (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc) with
        ⟨t, sn, hf, ht, hr, a, hev⟩ | hst
      · have hne : ℓ ≠ ℓ_drop := fun heq => hnoBor (by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
          · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, heq ▸ hleaf_res hv⟩
          · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, heq ▸ hleaf_res hv⟩))
        obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
            t'.read? Ω₂ = some (.loanShr ℓ sn) := by
          cases t with
          | symHole sh =>
            refine ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
            cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
          | absHole aid idx C => exact habs_shr ℓ aid idx C sn hne hf hr
          | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
        exact Or.inl ⟨t', sn, hf', ht', hr', a, hev_ne hev fun ℓ₀ hc0 heq => hkeep_Ω t ℓ sn ℓ₀ ht hr hc0 heq⟩
      · exact Or.inr hst
    resLoanSnapEval := fun ℓ τ hc => by
      obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ τ (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc)
      have hne : ℓ ≠ ℓ_drop := fun heq => hnoBor (by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
        · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, heq ▸ SymVal.containsBorrowShrRes_of_containsBorrowRes hv⟩
        · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, heq ▸ SymVal.containsBorrowShrRes_of_containsBorrowRes hv⟩))
      obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ sn) := by
        cases t with
        | symHole sh =>
          refine ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C sn hne hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      exact ⟨t', sn, hf', ht', hr', a, hev_ne hev fun ℓ₀ hc0 heq => hkeep_Ω t ℓ sn ℓ₀ ht hr hc0 heq⟩ }

theorem os_symEnvCoherence_congr_loc_an_stat {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ :=
  { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
    staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
    symCoherent := fun σ τ hc => by
      simpa only [← hvals] using hcoh.symCoherent σ τ (by simpa [SymStateContainsEnvSymTy, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc)
    symBCoherent := fun σ τ hc => by
      obtain ⟨e, a_l1, heq, hget, hv, hev⟩ := hcoh.symBCoherent σ τ (by simpa [SymStateContainsEnvSymBTy, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc)
      exact ⟨e, a_l1, heq, hget, hvals ▸ hv, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩
    pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
      have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
      obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp
      exact ⟨τ_s, hres, a_l1, hrel, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩
    sglobCoherent := hcoh.sglobCoherent
    shrLoanSnapEval := fun ℓ τ hc => by
      rcases hcoh.shrLoanSnapEval ℓ τ (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc) with
        ⟨t, sn, hf, ht, hr, a, hev⟩ | hst
      · obtain ⟨t', hf', ht', hr'⟩ := os_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
        exact Or.inl ⟨t', sn, hf', ht', hr', a, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩
      · exact Or.inr hst
    resLoanSnapEval := fun ℓ τ hc => by
      obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ τ (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc)
      obtain ⟨t', hf', ht', hr'⟩ := os_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
      exact ⟨t', sn, hf', ht', hr', a, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩ }

/-- Abstraction-list permutation (`Ω₁.abs.Perm Ω₂.abs`) transport for `CharonStateInterpBody` & sealed `CharonStateInterp`. -/
theorem CharonStateInterpBody_absPerm
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂) :
    CharonStateInterpBody sc γt γf fr Ω₁ env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω₂ env_exec,
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.S = wit.S ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.F_abs = wit.F_abs ∧ wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω₂ env_exec wit' := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf₁, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  have hloc_cv : (Ω₁.crateStaticView sc.sglob).locals = (Ω₂.crateStaticView sc.sglob).locals := hloc
  have hanon_cv : (Ω₁.crateStaticView sc.sglob).anons = (Ω₂.crateStaticView sc.sglob).anons := hanon
  have hst_cv : (Ω₁.crateStaticView sc.sglob).staticLoans = (Ω₂.crateStaticView sc.sglob).staticLoans := by
    simp [SymState.crateStaticView, hstat]
  have habs_shr_cv : ∀ ℓ aid idx C snap,
      findLoanShr? (Ω₁.crateStaticView sc.sglob) ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? (Ω₁.crateStaticView sc.sglob) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω₂.crateStaticView sc.sglob) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω₂.crateStaticView sc.sglob) = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hf hr =>
    os_findLoanShr?_abs_perm hloc_cv hanon_cv hperm
      hwf₂.partialWF.allUniqueAbs (os_uniqueLoanDefs_crateStaticView sc.sglob hwf₂.partialWF.uniqueLoanDefs) hf hr
  have hcoh₂ := os_symEnvCoherence_congr_loc_an_stat hloc_cv hanon_cv hst_cv habs_shr_cv rfl hcoh
  have hinj₂ : RootLoanMapInj sc.ext (Ω₂.crateStaticView sc.sglob) sc.sglob wit.L :=
    have hloc_an : ∀ (h : SymHole) w, h.read? (Ω₂.crateStaticView sc.sglob) = some w ↔
        h.read? (Ω₁.crateStaticView sc.sglob) = some w := fun h w => by
      cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon]
    os_rootLoanMapInj_of_sub hinj (fun _ _ h => by simpa [SymState.getStaticLoan?, SymState.crateStaticView, hstat] using h)
      (fun _ hr => by
        rcases hr with ⟨h, s, hr⟩ | hst | ⟨h, t, hr⟩ | ⟨he, A, hA, hc, hm⟩
        · exact Or.inl ⟨h, s, (hloc_an h _).mp hr⟩
        · exact Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, SymState.crateStaticView, hstat] using hst))
        · exact Or.inr (Or.inr (Or.inl ⟨h, t, (hloc_an h _).mp hr⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨he, A, hperm.symm.subset hA, hc, hm⟩)))
      (fun _ hns => by
        rcases hns with ⟨h, s, hr⟩ | ⟨h, t, hr⟩ | ⟨he, A, hA, hc, hm⟩
        · exact Or.inl ⟨h, s, (hloc_an h _).mp hr⟩
        · exact Or.inr (Or.inl ⟨h, t, (hloc_an h _).mp hr⟩)
        · exact Or.inr (Or.inr ⟨he, A, hperm.symm.subset hA, hc, hm⟩))
  have hsum_eq : ∀ o L₀ ℓ_p,
      stateShrFracSumPhys o sc.env.krate Ω₂ wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω₁ wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms :=
    fun o L₀ ℓ_p => by unfold stateShrFracSumPhys; rw [hloc, hanon, (os_rat_perm_sum_eq (hperm.map _)).symm]
  have hres_eq : ∀ o L₀ ℓ_p,
      stateResOnlyFracSum o Ω₂ L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p =
      stateResOnlyFracSum o Ω₁ L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p :=
    fun o L₀ ℓ_p => by unfold stateResOnlyFracSum; rw [hloc, hanon, (os_rat_perm_sum_eq (hperm.map _)).symm]
  have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω₂ ℓ_r ↔ SymStateContainsBorrowShr Ω₁ ℓ_r := fun ℓ_r => by
    constructor <;> rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hm⟩)
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
    · exact Or.inr (Or.inr ⟨A, hperm.symm.subset hA, e, he, hm⟩)
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, ← hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, ← hanon] using hu, hv⟩)
    · exact Or.inr (Or.inr ⟨A, hperm.subset hA, e, he, hm⟩)
  have hsh_tr : ∀ ℓ_r ℓ_p,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₂ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms :=
    fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ =>
    ⟨⟨fun x v hx => (hl x v (by simpa [SymState.getLocal?, hloc] using hx)).imp id (hshr_iff ℓ_r).mpr,
      fun u v hu => (ha u v (by simpa [SymState.getAnon?, hanon] using hu)).imp id (hshr_iff ℓ_r).mpr,
      fun A hA => (hab A (hperm.symm.subset hA)).imp id (hshr_iff ℓ_r).mpr,
      hcp.imp id (hshr_iff ℓ_r).mpr⟩,
     ⟨fun ℓ_v hne hL => by rw [show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₂ wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms = stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₁ wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]; exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr,
      fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
  obtain ⟨ledger', hLed, hsn_led⟩ := os_localLedger_transport wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := let ⟨h, sn, hr⟩ := e.hosted; ⟨h, sn, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr⟩
        hL := e.hL, hS := e.hS, hsum := by rw [hsum_eq]; exact e.hsum
        hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ ⟨h, sn, hr⟩ => ⟨h, sn, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr⟩)
  obtain ⟨absLedger', hAbsLed⟩ := wit.absLedger.transport_congr
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω₂)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (fun _ ⟨A, hA, sn, hs⟩ => ⟨A, hperm.symm.subset hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A, hA, hid, sn, hs⟩ := e.hosted; ⟨A, hperm.subset hA, hid, sn, hs⟩)
    (fun e _ => ⟨fun A hA hid hc => e.hq_tot.1 A (hperm.symm.subset hA) hid hc,
      fun A hA hid hc => e.hq_tot.2 A (hperm.symm.subset hA) hid hc⟩)
    (fun e _ => hsum_eq _ wit.L e.ℓ_phys) (fun e _ => hsh_tr e.ℓ_root e.ℓ_phys e.hshadow)
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω₂.crateStaticView sc.sglob) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      covers := fun ℓ τ hs => wit.statRes.covers ℓ τ (by simpa [SymState.getStaticLoan?, SymState.crateStaticView, hstat] using hs) }
  let wit' : CharonStateWit sc γt Ω₂ env_exec :=
    { wit with ledger := ledger', absLedger := absLedger', statRes := statRes' }
  have hwire₂ : CharonWireCoherent Ω₂ env_exec.innerOrigin wit.ectx := hwire.perm hperm
  have hpin_all₂ : AllShrRefLoansPinned Ω₂ wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
    ⟨fun x v hx => hpin_all.1 x v (by simpa [SymState.getLocal?, hloc] using hx),
     fun u v hu => hpin_all.2.1 u v (by simpa [SymState.getAnon?, hanon] using hu),
     fun A hA => hpin_all.2.2.1 A (hperm.symm.subset hA),
     fun σ e hc => hpin_all.2.2.2.1 σ e (hc.imp_left fun hc => by
       rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
       · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
       · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
       · exact Or.inr (Or.inr ⟨A, hperm.symm.subset hA, ha⟩)),
     hsn_led ▸ hpin_all.2.2.2.2⟩
  have huns₂ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₂ := by
    have hloans₂ : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans := fun ℓ hℓ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hc⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
      · exact Or.inr (Or.inr (Or.inr ⟨A, hperm.symm.subset hA, hc⟩))
    have hmut₂ : ∀ ℓ ty, hasLoanMutAt Ω₂ ℓ ty → hasLoanMutAt Ω₁ ℓ ty := fun ℓ ty hm => by
      rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      · exact Or.inr (Or.inr ⟨A, hperm.symm.subset hA, e, he, hsub⟩)
    exact ⟨fun ℓ e₁ e₂ len ⟨hact_m, ℓ_arr', e_arr, len_arr, hm_arr, heqL⟩ =>
        huns.1 ℓ e₁ e₂ len ⟨hloans₂ ℓ hact_m, ℓ_arr', e_arr, len_arr, hmut₂ _ _ hm_arr, heqL⟩,
      fun ℓ₀ e₀ len₀ hm₀ hU A hA => huns.2.1 ℓ₀ e₀ len₀ (hmut₂ _ _ hm₀) hU A (hperm.symm.subset hA),
      fun ℓ e₀ len₀ n hm₀ => huns.2.2.1 ℓ e₀ len₀ n (hmut₂ _ _ hm₀),
      fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut₂ _ _ h1) (hmut₂ _ _ h2)⟩
  iexists wit'; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitr; · ipureintro; exact hwf₂
  isplitr; · ipureintro; exact hcoh₂
  isplitr; · ipureintro; exact hinj₂
  isplitr; · ipureintro; exact ⟨hwire₂, hpin_all₂, huns₂⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · unfold OwnLocalSlots; rw [← hloc]; iexact Hloc
  isplitl [Han]; · unfold OwnAnonSlots; rw [← hanon]; iexact Han
  isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hloc hanon); iexact Hbdp
  isplitl [Hdag]; · iapply (InterpAbsDag_absPerm hloc hanon hstat hperm); iexact Hdag
  isplitl [HshrDag]; · iapply (InterpAbsShrDag_absPerm hperm); iexact HshrDag
  isplitl [Hled]; · iapply hLed; iexact Hled
  isplitl [HabsLed]; · iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · have hst_inv : wit.statRes.inv = statRes'.inv := rfl; rw [← hst_inv]; iexact Hstat
  iframe Hcomp Hlb Hret

theorem CharonStateInterp_absPerm
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂) :
    CharonStateInterp sc γt γf fr Ω₁ env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω₂ env_exec :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_absPerm sc γt γf fr env_exec wit hloc hanon hstat hperm hwf₂).trans
      (by iintro ⟨%wit', _, Hb⟩; iapply (CharonStateInterp_intro wit'); iexact Hb)

omit [LLBCBaseGS GF] in
theorem os_unsizeReadyInv_mono {ctx : PolyTyCtx Eff krate fd}
    {slotRes : SlotResMap ctx GF} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω₁ Ω₂ : SymState}
    (hloans_sub : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans)
    (hmut_sub : ∀ ℓ ty, hasLoanMutAt Ω₂ ℓ ty → hasLoanMutAt Ω₁ ℓ ty)
    (habs_sub : ∀ A' ∈ Ω₂.abs, (∀ ℓ' ty, .loanMut ℓ' ty ∈ A'.entries → ∃ A ∈ Ω₁.abs, .loanMut ℓ' ty ∈ A.entries) ∧
      (∀ ℓ' v, .borrowMut ℓ' v ∈ A'.entries → ∃ A ∈ Ω₁.abs, .borrowMut ℓ' v ∈ A.entries))
    (h : UnsizeReadyInv ctx slotRes L U Ω₁) :
    UnsizeReadyInv ctx slotRes L U Ω₂ :=
  ⟨fun ℓ e₁ e₂ len ⟨hact_m, ℓ_arr, e_arr, len_arr, hm_arr, heqL⟩ =>
      h.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ hact_m, ℓ_arr, e_arr, len_arr, hmut_sub _ _ hm_arr, heqL⟩,
   fun ℓ₀ e₀ len₀ hm₀ hU A' hA' =>
     ⟨fun ℓ' ty e_sl hm_e hsl =>
       let ⟨A, hA, he⟩ := (habs_sub A' hA').1 ℓ' ty hm_e
       (h.2.1 ℓ₀ e₀ len₀ (hmut_sub _ _ hm₀) hU A hA).1 ℓ' ty e_sl he hsl,
      fun ℓ' v τ e_sl hm_e hpt hsl =>
       let ⟨A, hA, he⟩ := (habs_sub A' hA').2 ℓ' v hm_e
       (h.2.1 ℓ₀ e₀ len₀ (hmut_sub _ _ hm₀) hU A hA).2 ℓ' v τ e_sl he hpt hsl⟩,
   fun ℓ e₀ len₀ n hm₀ => h.2.2.1 ℓ e₀ len₀ n (hmut_sub _ _ hm₀),
   fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => h.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_sub _ _ h1) (hmut_sub _ _ h2)⟩

theorem os_allShrRefLoansPinned_mono {Ω₁ Ω₂ : SymState} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps₁ snaps₂ : List SymVal} {complSyms : List SymId}
    (hloc : Ω₂.locals = Ω₁.locals) (hanon : Ω₂.anons = Ω₁.anons)
    (habs_sub : ∀ A' ∈ Ω₂.abs, ∀ e ∈ A'.entries,
      (∃ A ∈ Ω₁.abs, e ∈ A.entries) ∨
      (∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true))
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (hsn_sub : ∀ sn ∈ snaps₂, sn ∈ snaps₁ ∨
      ∀ ℓ, (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true)
    (h : AllShrRefLoansPinned Ω₁ Γ_symB S L snaps₁ complSyms) :
    AllShrRefLoansPinned Ω₂ Γ_symB S L snaps₂ complSyms :=
  ⟨fun x v hx => h.1 x v (by simpa [SymState.getLocal?, hloc] using hx),
   fun u v hu => h.2.1 u v (by simpa [SymState.getAnon?, hanon] using hu),
   fun A' hA' e he ℓ hlr =>
     (habs_sub A' hA' e he).elim (fun ⟨A, hA, he0⟩ => h.2.2.1 A hA e he0 ℓ hlr) (fun hp => hp ℓ hlr),
   fun σ e hc hg => h.2.2.2.1 σ e (hc.imp_left (hsb_sub σ)) hg,
   fun sn hsn ℓ hlr => (hsn_sub sn hsn).elim (fun h0 => h.2.2.2.2 sn h0 ℓ hlr) (fun hp => hp ℓ hlr)⟩

theorem os_perm_ext_iff_nodup {α : Type _} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx hy).mpr hiff

theorem os_nodup_map_of_inj {α β : Type _} {xs : List α} {f : α → β}
    (hx : xs.Nodup) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) : (xs.map f).Nodup := by
  induction xs with | nil => exact .nil | cons x xs ih =>
    rw [List.nodup_cons] at hx; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hx.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; exact hx.1 (hinj y x heq ▸ hy)

omit [LLBCBaseGS GF] in
/-- Type-compatibility consequence of 4-field `CharonWireCoherent.innerOut_backed` when no
    outlives intermediary `M` exists for `innerOrigin ℓ` on `A_pipe`. -/
theorem charonWire_innerOut_ty_compat {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    {outerId pipeId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy}
    {A_pipe : RegionAbs}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (hno_inter : ∀ M ∈ Ω.abs, M.id ∈ A_pipe.parents →
      M.canEnd = true ∧ ∀ C_in ∈ Ω.abs, ∀ τ_in, M.id ∈ C_in.parents →
        ∀ r τ₀, (innerOrigin ℓ, r, τ₀) ∈ ectx.innerOut pipeId → (innerOrigin ℓ, r, τ_in) ∉ ectx.innerIn C_in.id)
    {r : RegionVar} {τ₀ : SymTy} (hm_out : (innerOrigin ℓ, r, τ₀) ∈ ectx.innerOut pipeId) :
    ∃ Al ∈ Ω.abs, Al.id ∈ A_pipe.parents ∧ ∃ ℓ' ty', .loanMut ℓ' ty' ∈ Al.entries ∧
      innerOrigin ℓ' = innerOrigin ℓ ∧
      ∃ τ', ty'.giveBackSlotTy? [r] = some τ' ∧
        (mutBorrowLoanTyCompat τ' τ₀ = true ∨ mutBorrowLoanTyCompat τ₀ τ' = true) ∧
        (∀ τ_s, ty_in.giveBackSlotTy? [r] = some τ_s →
          mutBorrowLoanTyCompat τ_s τ' = true ∨ mutBorrowLoanTyCompat τ' τ_s = true) := by
  dsimp only [SymLoanTarget.read?] at hloan
  cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at hloan | some A_outer =>
    rw [hfa] at hloan; dsimp only at hloan
    cases hent : A_outer.entries[idx]? with | none => simp [hent] at hloan | some e_o =>
      rw [hent] at hloan; dsimp only at hloan
      cases e_o with
      | loanMut ℓ' ty' =>
        simp only [AbsProjEntry.loanVal?, Option.bind_some, SymValCtx.extract?_hole, Option.some.injEq,
          SymVal.loanMut.injEq] at hloan
        obtain ⟨hℓ, hty⟩ := hloan; subst ℓ' ty'
        have hAo_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hfa
        have he_o_mem : .loanMut ℓ ty_in ∈ A_outer.entries := List.mem_of_getElem? hent
        have hAp_mem : A_pipe ∈ Ω.abs := List.mem_of_find?_eq_some hpipe
        have hAp_id : A_pipe.id = pipeId := os_findAbs?_id hpipe
        obtain ⟨_, _, hdisj⟩ := hwire.innerOut_backed A_pipe hAp_mem (innerOrigin ℓ) r τ₀ (hAp_id ▸ hm_out)
        rcases hdisj with ⟨Al, hAl, hal_par, ℓ', ty', hm_al, _, hio', τ', hgb', hcmp⟩ |
            ⟨M, hM, hm_par, hm_rest⟩
        · exact ⟨Al, hAl, hal_par, ℓ', ty', hm_al, hio', τ', hgb', hcmp, fun τ_s hgb_s =>
            hwire.loanMut_origin_ty_compat A_outer hAo_mem ℓ ty_in he_o_mem Al hAl ℓ' ty' hm_al hio'.symm r τ_s τ' hgb_s hgb'⟩
        · obtain ⟨hcan, hnin⟩ := hno_inter M hM hm_par
          rcases hm_rest with hc | ⟨C_in, hCi, τ_in, hp_ci, hii_ci, _⟩
          · rw [hcan] at hc; cases hc
          · exact absurd hii_ci (hnin C_in hCi τ_in hp_ci r τ₀ hm_out)
      | _ => simp [AbsProjEntry.loanVal?] at hloan

omit [LLBCBaseGS GF] in
/-- Derive `hwire_perm` for `InterpAbsDag_splitPendingMutBorrow{,Multi}` from
    `EdgeResCtxWF` + exactness/completeness on `ectx.innerOut pipeId` (`26b168ed` §2.2). -/
theorem charonWire_hwire_perm {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} (innerOrigin : LLBC.Loan → LLBC.Loan) {ectx : EdgeResCtx ctx GF}
    (hwf_c : EdgeResCtxWF Ω ectx)
    {pipeId : AbsId} (ℓ : LLBC.Loan) (ty_in : SymTy)
    (R_reg : List RegionVar) {A_pipe : RegionAbs}
    (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (hreg : R_reg.Nodup)
    (hexact_out : ∀ r ∈ R_reg, ∀ τ₀, (innerOrigin ℓ, r, τ₀) ∈ ectx.innerOut pipeId →
      ty_in.giveBackSlotTy? [r] = some τ₀)
    (hcomplete_out : ∀ r ∈ R_reg, ∀ τ_s, ty_in.giveBackSlotTy? [r] = some τ_s →
      (innerOrigin ℓ, r, τ_s) ∈ ectx.innerOut pipeId) :
    (((ectx.innerOut pipeId).filter (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
      (dagSplitPending_wireKeys (innerOrigin ℓ) R_reg ty_in) := by
  have hAp_mem : A_pipe ∈ Ω.abs := List.mem_of_find?_eq_some hpipe
  have hAp_id : A_pipe.id = pipeId := os_findAbs?_id hpipe
  have hnd_outW : ((ectx.outWiresOf pipeId).map Prod.fst).Nodup := by
    obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hAp_mem
    have hnd := hwf_c.2.2.2.2.2.1
    rw [hsp, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, hAp_id] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hnd_inOut_k : ((ectx.innerOut pipeId).map (fun (o, r, _) => BackSlotKey.loanInner o r)).Nodup := by
    dsimp only [EdgeResCtx.outWiresOf] at hnd_outW
    rw [List.map_append, List.map_map, Function.comp_def] at hnd_outW
    simpa [Function.comp_def] using (List.nodup_append.mp hnd_outW).1
  have hnd_lhs_k : ((((ectx.innerOut pipeId).filter (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).map Prod.fst).Nodup := by
    rw [List.map_map, Function.comp_def]
    exact hnd_inOut_k.sublist (List.filter_sublist.map _)
  have hnd_lhs : (((ectx.innerOut pipeId).filter (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Nodup := by
    have hof : ∀ {α β : Type _} {f : α → β} {xs : List α}, (xs.map f).Nodup → xs.Nodup := by
      intro α β f xs h; induction xs with | nil => exact .nil | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at h; rw [List.nodup_cons]
        exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    exact hof hnd_lhs_k
  have hnd_rhs : (dagSplitPending_wireKeys (innerOrigin ℓ) R_reg ty_in).Nodup := by
    dsimp only [dagSplitPending_wireKeys]
    clear hwf_c hpipe hAp_mem hAp_id hexact_out hcomplete_out hnd_outW hnd_inOut_k hnd_lhs_k hnd_lhs
    induction R_reg with | nil => simp | cons r rs ih =>
      rw [List.nodup_cons] at hreg; simp only [List.filterMap_cons]
      cases hgb : ty_in.giveBackSlotTy? [r] with
      | none => exact ih hreg.2
      | some τ_s =>
        dsimp only [Option.map_some]; rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih hreg.2⟩
        rw [List.mem_filterMap] at hm; rcases hm with ⟨r', hr', hmp⟩
        simp only [Option.map_eq_some_iff] at hmp; rcases hmp with ⟨τ', _, heq⟩
        injection heq with hk _; injection hk with _ hreq; exact hreg.1 (hreq ▸ hr')
  refine os_perm_ext_iff_nodup hnd_lhs hnd_rhs fun ⟨k, τ⟩ => ?_
  constructor
  · intro hm
    rw [List.mem_map] at hm; rcases hm with ⟨⟨o, r, τ₀⟩, hfm, heq⟩
    cases heq; rw [List.mem_filter] at hfm
    rcases hfm with ⟨hm_out, hc⟩; simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    rcases hc with ⟨rfl, hr_reg⟩
    have hgb := hexact_out r hr_reg τ hm_out
    dsimp only [dagSplitPending_wireKeys]; rw [List.mem_filterMap]
    exact ⟨r, hr_reg, by rw [hgb]; rfl⟩
  · intro hm
    dsimp only [dagSplitPending_wireKeys] at hm; rw [List.mem_filterMap] at hm
    rcases hm with ⟨r, hr_reg, hmp⟩; simp only [Option.map_eq_some_iff] at hmp
    rcases hmp with ⟨τ_s, hgb, heq⟩; cases heq
    have hm_out := hcomplete_out r hr_reg τ hgb
    rw [List.mem_map]; refine ⟨(innerOrigin ℓ, r, τ), List.mem_filter.mpr ⟨hm_out, ?_⟩, rfl⟩
    simp [hr_reg]

end ZeroUnfoldSubstAndSplit

end Aeneas.IrisWP
