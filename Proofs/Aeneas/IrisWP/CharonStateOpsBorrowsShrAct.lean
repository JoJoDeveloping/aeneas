/-
  Phase-2 Two-Phase `activateResBor` (`#3`) Helpers
  (`Aeneas.IrisWP.CharonStateOpsBorrowsShrAct`, Milestone `M48`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShrAux` and imported by
  `CharonStateOpsBorrowsShr` (keeping every Phase-2 borrow module strictly `≤ 3,450` LoC, `0` `sorry`,
  `0` banned tokens):
  - Pure root-disjointness & commutativity (`cs_activateResBor_disjoint_roots`, `cs_activateResBor_comm`),
  - Value/type congruence (`cs_activateResBor_pure_v_vbor`) and `Ω' ⊆ Ω` back-inclusion
    (`cs_activateResBor_back_sub`),
  - Exact fraction-sum conservation (`cs_activateResBor_fracSums`),
  - `evalTyAppPreds.ownPlace` conversion (`cs_ownPlace_borrowRes_to_borrowMut`) and
    `h_loan` (`Ω → Ω_mid`) slot update (`cs_activateResBor_loan_update`),
  - Mode-A `AnonMutPayloads` 2-hole update (`cs_activateResBor_anonMut_upd`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShrAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ActivateResBorHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem cs_plug_borrowRes_eq_borrowMut_contra {ℓ : LLBC.Loan} {ty_bor : SymTy} {v_bor w' : SymVal}
    (v : SymVal) :
    ∀ (C₁ C₂ : SymValCtx),
      C₁.insideLoanShr = false → C₂.insideLoanShr = false →
      C₁.plug (.borrowRes ℓ ty_bor) = C₂.plug (.loanShr ℓ v) →
      C₁.plug (.borrowMut ℓ v_bor) = C₂.plug w' → False := by
  intro C₁; induction C₁ with
  | hole => intro C₂ _ _ h1 _; cases C₂ <;> simp [SymValCtx.plug] at h1
  | loanShr _ _ => intro _ h1; simp [SymValCtx.insideLoanShr] at h1
  | box C₁' ih =>
    intro C₂ h1 h2 he1 he2; cases C₂ with
    | hole => simp [SymValCtx.plug] at he1
    | box C₂' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at he1 he2
      exact ih C₂' (by simpa [SymValCtx.insideLoanShr] using h1) (by simpa [SymValCtx.insideLoanShr] using h2) he1 he2
    | _ => simp [SymValCtx.plug] at he1
  | borrowMut ℓ₁ C₁' ih =>
    intro C₂ h1 h2 he1 he2; cases C₂ with
    | hole => simp [SymValCtx.plug] at he1
    | borrowMut ℓ₂ C₂' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at he1 he2
      exact ih C₂' (by simpa [SymValCtx.insideLoanShr] using h1) (by simpa [SymValCtx.insideLoanShr] using h2) he1.2 he2.2
    | _ => simp [SymValCtx.plug] at he1
  | tuple p₁ C₁' q₁ ih =>
    intro C₂ h1 h2 he1 he2; cases C₂ with
    | hole => simp [SymValCtx.plug] at he1
    | tuple p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at he1 he2
      by_cases hlen : p₁.length = p₂.length
      · obtain ⟨_, hm1, _⟩ := cb_list_append_cons_eq_set he1.symm hlen
        obtain ⟨_, hm2, _⟩ := cb_list_append_cons_eq_set he2.symm hlen
        exact ih C₂' (by simpa [SymValCtx.insideLoanShr] using h1) (by simpa [SymValCtx.insideLoanShr] using h2) hm1.symm hm2.symm
      · exfalso; rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
        · have g1 := congrArg (·[p₁.length]?) he1
          have g2 := congrArg (·[p₁.length]?) he2
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_left hlt] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
        · obtain ⟨k, hk⟩ : ∃ k, p₁.length - p₂.length = k + 1 := ⟨p₁.length - p₂.length - 1, by omega⟩
          have g1 := congrArg (·[p₁.length]?) he1
          have g2 := congrArg (·[p₁.length]?) he2
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_right (Nat.le_of_lt hgt), hk, List.getElem?_cons_succ] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
    | _ => simp [SymValCtx.plug] at he1
  | variant tid vid d p₁ C₁' q₁ ih =>
    intro C₂ h1 h2 he1 he2; cases C₂ with
    | hole => simp [SymValCtx.plug] at he1
    | variant _ _ _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at he1 he2
      rcases he1 with ⟨_, _, _, he1'⟩; rcases he2 with ⟨_, _, _, he2'⟩
      by_cases hlen : p₁.length = p₂.length
      · obtain ⟨_, hm1, _⟩ := cb_list_append_cons_eq_set he1'.symm hlen
        obtain ⟨_, hm2, _⟩ := cb_list_append_cons_eq_set he2'.symm hlen
        exact ih C₂' (by simpa [SymValCtx.insideLoanShr] using h1) (by simpa [SymValCtx.insideLoanShr] using h2) hm1.symm hm2.symm
      · exfalso; rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
        · have g1 := congrArg (·[p₁.length]?) he1'
          have g2 := congrArg (·[p₁.length]?) he2'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_left hlt] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
        · obtain ⟨k, hk⟩ : ∃ k, p₁.length - p₂.length = k + 1 := ⟨p₁.length - p₂.length - 1, by omega⟩
          have g1 := congrArg (·[p₁.length]?) he1'
          have g2 := congrArg (·[p₁.length]?) he2'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_right (Nat.le_of_lt hgt), hk, List.getElem?_cons_succ] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
    | _ => simp [SymValCtx.plug] at he1
  | array et p₁ C₁' q₁ ih =>
    intro C₂ h1 h2 he1 he2; cases C₂ with
    | hole => simp [SymValCtx.plug] at he1
    | array _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at he1 he2
      rcases he1 with ⟨_, he1'⟩; rcases he2 with ⟨_, he2'⟩
      by_cases hlen : p₁.length = p₂.length
      · obtain ⟨_, hm1, _⟩ := cb_list_append_cons_eq_set he1'.symm hlen
        obtain ⟨_, hm2, _⟩ := cb_list_append_cons_eq_set he2'.symm hlen
        exact ih C₂' (by simpa [SymValCtx.insideLoanShr] using h1) (by simpa [SymValCtx.insideLoanShr] using h2) hm1.symm hm2.symm
      · exfalso; rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
        · have g1 := congrArg (·[p₁.length]?) he1'
          have g2 := congrArg (·[p₁.length]?) he2'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_left hlt] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
        · obtain ⟨k, hk⟩ : ∃ k, p₁.length - p₂.length = k + 1 := ⟨p₁.length - p₂.length - 1, by omega⟩
          have g1 := congrArg (·[p₁.length]?) he1'
          have g2 := congrArg (·[p₁.length]?) he2'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_right (Nat.le_of_lt hgt), hk, List.getElem?_cons_succ] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
    | _ => simp [SymValCtx.plug] at he1
  | slice et p₁ C₁' q₁ ih =>
    intro C₂ h1 h2 he1 he2; cases C₂ with
    | hole => simp [SymValCtx.plug] at he1
    | slice _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at he1 he2
      rcases he1 with ⟨_, he1'⟩; rcases he2 with ⟨_, he2'⟩
      by_cases hlen : p₁.length = p₂.length
      · obtain ⟨_, hm1, _⟩ := cb_list_append_cons_eq_set he1'.symm hlen
        obtain ⟨_, hm2, _⟩ := cb_list_append_cons_eq_set he2'.symm hlen
        exact ih C₂' (by simpa [SymValCtx.insideLoanShr] using h1) (by simpa [SymValCtx.insideLoanShr] using h2) hm1.symm hm2.symm
      · exfalso; rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
        · have g1 := congrArg (·[p₁.length]?) he1'
          have g2 := congrArg (·[p₁.length]?) he2'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_left hlt] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
        · obtain ⟨k, hk⟩ : ∃ k, p₁.length - p₂.length = k + 1 := ⟨p₁.length - p₂.length - 1, by omega⟩
          have g1 := congrArg (·[p₁.length]?) he1'
          have g2 := congrArg (·[p₁.length]?) he2'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_right (Nat.le_of_lt hgt), hk, List.getElem?_cons_succ] at g1 g2
          exact (by cases (SymValCtx.plug_inj C₁' (Option.some.inj (g1.trans g2.symm))) : False)
    | _ => simp [SymValCtx.plug] at he1

theorem cs_activateResBor_disjoint_roots
    {Ω Ω₃ Ω' : SymState} {h_bor h_loan : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hns_b : h_bor.insideLoanShr = false) (hns_l : h_loan.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    (∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y) ∧
    (∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w) ∧
    h_loan.read? Ω₃ = some (.loanShr ℓ v) ∧
    h_bor.read? Ω' = some (.borrowMut ℓ v_bor) := by
  have hloc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y := fun x y C₁ C₂ hb hl heq => by
    subst hb hl heq
    simp only [SymHole.read?, SymHole.write?] at hbor hloan hupd₁ hupd₂
    cases hx : Ω.getLocal? x <;> simp [hx] at hbor hloan hupd₁
    rename_i sl; cases sl <;> simp at hbor hloan hupd₁
    rw [SymValCtx.extract?_eq_some_iff] at hbor hloan
    rw [← hupd₁] at hupd₂
    simp only [SymState.getLocal?_setLocal_self] at hupd₂
    cases hex : C₂.extract? (C₁.plug (.borrowMut ℓ v_bor)) with
    | none => simp [hex] at hupd₂
    | some w' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex
      exact cs_plug_borrowRes_eq_borrowMut_contra v C₁ C₂ hns_b hns_l (hbor.symm.trans hloan) hex
  have han : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w := fun u w C₁ C₂ hb hl heq => by
    subst hb hl heq
    simp only [SymHole.read?, SymHole.write?] at hbor hloan hupd₁ hupd₂
    cases hu : Ω.getAnon? u <;> simp [hu] at hbor hloan hupd₁
    rw [SymValCtx.extract?_eq_some_iff] at hbor hloan
    rw [← hupd₁] at hupd₂
    simp only [SymState.getAnon?_setAnon_self] at hupd₂
    cases hex : C₂.extract? (C₁.plug (.borrowMut ℓ v_bor)) with
    | none => simp [hex] at hupd₂
    | some w' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex
      exact cs_plug_borrowRes_eq_borrowMut_contra v C₁ C₂ hns_b hns_l (hbor.symm.trans hloan) hex
  have hl3 : h_loan.read? Ω₃ = some (.loanShr ℓ v) := by
    rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, hbx, _, _, rfl⟩ | ⟨u, _, hbu, _, _, rfl⟩
    · cases h_loan with
      | anonHole _ _ => exact hloan
      | localHole y C₂ =>
        have hne : x ≠ y := hloc x y _ C₂ hbx rfl
        simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ hne] using hloan
    · cases h_loan with
      | localHole _ _ => exact hloan
      | anonHole w C₂ =>
        have hne : u ≠ w := han u w _ C₂ hbu rfl
        simpa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ hne] using hloan
  have hb' : h_bor.read? Ω' = some (.borrowMut ℓ v_bor) := by
    have hb3 : h_bor.read? Ω₃ = some (.borrowMut ℓ v_bor) := by
      rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, hbx, _, _, rfl⟩ | ⟨u, _, hbu, _, _, rfl⟩
      · rw [hbx]; simp [SymHole.read?, SymState.getLocal?_setLocal_self]
      · rw [hbu]; simp [SymHole.read?, SymState.getAnon?_setAnon_self]
    rcases cntWrite?_root_replace hl3 hupd₂ with ⟨y, _, hly, _, _, rfl⟩ | ⟨w, _, hlw, _, _, rfl⟩
    · cases h_bor with
      | anonHole _ _ => exact hb3
      | localHole x C₁ =>
        have hne : y ≠ x := (hloc x y C₁ _ rfl hly).symm
        simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₃ _ hne] using hb3
    · cases h_bor with
      | localHole _ _ => exact hb3
      | anonHole u C₁ =>
        have hne : w ≠ u := (han u w C₁ _ rfl hlw).symm
        simpa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₃ _ hne] using hb3
  exact ⟨hloc, han, hl3, hb'⟩

theorem cs_activateResBor_comm
    {Ω Ω₃ Ω' : SymState} {h_bor h_loan : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω')
    (hloc_ne : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y)
    (han_ne : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w) :
    ∃ Ω_mid : SymState,
      h_loan.write? Ω (.loanMut ℓ ty_loan) = some Ω_mid ∧
      h_bor.write? Ω_mid (.borrowMut ℓ v_bor) = some Ω' ∧
      h_bor.read? Ω_mid = some (.borrowRes ℓ ty_bor) := by
  rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, vr_b, hbx, hxb, hb_root, rfl⟩ | ⟨u_b, vr_b, hbu, hub, hb_root, rfl⟩
  · cases h_loan with
    | localHole x_l C_l =>
      have hne : x_b ≠ x_l := hloc_ne x_b x_l _ C_l hbx rfl
      simp only [SymHole.read?, SymHole.write?, SymState.getLocal?_setLocal_ne Ω _ hne] at hloan hupd₂
      cases hxl : Ω.getLocal? x_l <;> simp [hxl] at hloan hupd₂
      rename_i sl; cases sl <;> simp at hloan hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      refine ⟨Ω.setLocal x_l (.live (C_l.plug (.loanMut ℓ ty_loan))), ?_, ?_, ?_⟩
      · simp [SymHole.write?, hxl, hloan]
      · simp only [SymHole.write?, SymState.getLocal?_setLocal_ne Ω _ hne.symm, hxb]
        simp only [SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, SymValCtx.plug, Option.some.injEq]
        rw [← hupd₂]; refine SymState.ext ?_ rfl rfl rfl
        apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [SymState.setLocal]
        by_cases hkx : x_l = k
        · subst hkx; simp [Std.ExtTreeMap.getElem?_insert, Ne.symm hne]
        · by_cases hkb : x_b = k
          · subst hkb; simp [Std.ExtTreeMap.getElem?_insert]
          · simp [Std.ExtTreeMap.getElem?_insert, Ne.symm hkx, Ne.symm hkb]
      · simpa [hbx, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ hne.symm] using hbor
    | anonHole u_l C_l =>
      simp only [SymHole.read?, SymHole.write?] at hloan hupd₂
      cases hul : Ω.getAnon? u_l <;> simp [hul] at hloan hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      refine ⟨Ω.setAnon u_l (C_l.plug (.loanMut ℓ ty_loan)), ?_, ?_, ?_⟩
      · simp [SymHole.write?, hul, hloan]
      · simp only [SymHole.write?, show (Ω.setAnon u_l _).getLocal? x_b = Ω.getLocal? x_b from rfl, hxb,
          SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [← hupd₂]; refine SymState.ext rfl rfl rfl rfl
      · simpa [hbx, SymHole.read?] using hbor
  · cases h_loan with
    | localHole x_l C_l =>
      simp only [SymHole.read?, SymHole.write?] at hloan hupd₂
      cases hxl : Ω.getLocal? x_l <;> simp [hxl] at hloan hupd₂
      rename_i sl; cases sl <;> simp at hloan hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      refine ⟨Ω.setLocal x_l (.live (C_l.plug (.loanMut ℓ ty_loan))), ?_, ?_, ?_⟩
      · simp [SymHole.write?, hxl, hloan]
      · simp only [SymHole.write?, show (Ω.setLocal x_l _).getAnon? u_b = Ω.getAnon? u_b from rfl, hbu,
          SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [← hupd₂]; refine SymState.ext rfl rfl rfl rfl
      · simpa [hbu, SymHole.read?] using hbor
    | anonHole u_l C_l =>
      have hne : u_b ≠ u_l := han_ne u_b u_l _ C_l hbu rfl
      simp only [SymHole.read?, SymHole.write?, SymState.getAnon?_setAnon_ne Ω _ hne] at hloan hupd₂
      cases hul : Ω.getAnon? u_l <;> simp [hul] at hloan hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      refine ⟨Ω.setAnon u_l (C_l.plug (.loanMut ℓ ty_loan)), ?_, ?_, ?_⟩
      · simp [SymHole.write?, hul, hloan]
      · simp only [SymHole.write?, SymState.getAnon?_setAnon_ne Ω _ hne.symm, hbu,
          SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [← hupd₂]; refine SymState.ext rfl ?_ rfl rfl
        apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [SymState.setAnon]
        by_cases hku : u_l = k
        · subst hku; simp [Std.ExtTreeMap.getElem?_insert, Ne.symm hne]
        · by_cases hkb : u_b = k
          · subst hkb; simp [Std.ExtTreeMap.getElem?_insert]
          · simp [Std.ExtTreeMap.getElem?_insert, Ne.symm hku, Ne.symm hkb]
      · simpa [hbu, SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ hne.symm] using hbor

theorem cs_activateResBor_pure_v_vbor {v v_bor : SymVal} {ty_bor ty_loan : SymTy}
    (hact : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true)) :
    (∀ ℓ', v_bor.containsLoan ℓ' = v.containsLoan ℓ') ∧
    (∀ ℓ', v_bor.containsLoanShr ℓ' = v.containsLoanShr ℓ') ∧
    (∀ ℓ', v_bor.containsBorrowShrRes ℓ' = v.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', v_bor.containsBorrowMut ℓ' = v.containsBorrowMut ℓ') ∧
    (∀ σ, v_bor.containsSym σ = v.containsSym σ) ∧
    (∀ σ, v_bor.containsSymB σ = v.containsSymB σ) ∧
    (∀ σ τ', symValContainsSymTy σ τ' v_bor ↔ symValContainsSymTy σ τ' v) ∧
    (∀ σ τ', symValContainsSymBTy σ τ' v_bor ↔ symValContainsSymBTy σ τ' v) ∧
    (∀ ℓ' τ', symValContainsBorrowShrTy ℓ' τ' v_bor ↔ symValContainsBorrowShrTy ℓ' τ' v) ∧
    (∀ ℓ' τ', symValContainsBorrowResTy ℓ' τ' v_bor ↔ symValContainsBorrowResTy ℓ' τ' v) ∧
    (∀ ℓ' τ', SymValHasLoanMutAt ℓ' τ' v_bor ↔ SymValHasLoanMutAt ℓ' τ' v) ∧
    (∀ σ τ', SymValProjTyAt σ τ' v_bor ↔ SymValProjTyAt σ τ' v) ∧
    (∀ ℓ', symValContainsBorrowShrLeaf ℓ' v_bor ↔ symValContainsBorrowShrLeaf ℓ' v) ∧
    (∀ ownsSnap Γ_symB L ℓ_p, valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_bor = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v) ∧
    (∀ ownsSnap L F ℓ_p, valShrFracSum ownsSnap L F ℓ_p v_bor = valShrFracSum ownsSnap L F ℓ_p v) ∧
    (∀ ownsSnap L F ℓ_p, valResFracSum ownsSnap L F ℓ_p v_bor = valResFracSum ownsSnap L F ℓ_p v) := by
  rcases hact with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl,
      fun _ _ => .rfl, fun _ => .rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · refine ⟨fun ℓ' => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
      fun _ _ => ?_, fun _ => ?_, fun ownsSnap Γ_symB L ℓ_p => ?_, fun ownsSnap L F ℓ_p => ?_, fun ownsSnap L F ℓ_p => ?_⟩
    · simp [SymVal.containsLoan, shrLoansInVal, mutLoansInVal, collectInVal_array, collectInVal_slice]
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · exact ⟨fun h => by cases h with | slice hm hc => exact .array hm hc, fun h => by cases h with | array hm hc => exact .slice hm hc⟩
    · rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
    · rw [valShrFracSum.eq_def (v := .slice _ _), valShrFracSum.eq_def (v := .array _ _)]
    · rw [valResFracSum.eq_def (v := .slice _ _), valResFracSum.eq_def (v := .array _ _)]

theorem cs_activateResBor_back_sub
    {Ω Ω_mid Ω' : SymState} {h_bor h_loan : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hupd_l : h_loan.write? Ω (.loanMut ℓ ty_loan) = some Ω_mid)
    (hupd_b : h_bor.write? Ω_mid (.borrowMut ℓ v_bor) = some Ω')
    (hbor_mid : h_bor.read? Ω_mid = some (.borrowRes ℓ ty_bor))
    (hloc_ne : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y)
    (han_ne : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w)
    (hact : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true)) :
    Ω'.abs = Ω.abs ∧
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms) ∧
    (∀ σ τ', SymStateContainsEnvSymTy Ω' σ τ' → SymStateContainsEnvSymTy Ω σ τ') ∧
    (∀ σ τ', SymStateContainsEnvSymBTy Ω' σ τ' → SymStateContainsEnvSymBTy Ω σ τ') ∧
    (∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) ∧
    (∀ ℓ' ∈ Ω'.allLoans, ℓ' = ℓ ∨ ℓ' ∈ Ω.allLoans) ∧
    (∀ ℓ', Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ') ∧
    (∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ') ∧
    (∀ ℓ', AbsHostedLoanShr Ω' ℓ' → AbsHostedLoanShr Ω ℓ') ∧
    (∀ ℓ' ty', hasLoanMutAt Ω' ℓ' ty' → (ℓ' = ℓ ∧ ty' = ty_loan) ∨ hasLoanMutAt Ω ℓ' ty') ∧
    (∀ σ r τ', projTyAt Ω' σ r τ' → projTyAt Ω σ r τ') ∧
    (∀ ℓ', SymHoleHostedLoanMut Ω' ℓ' → ℓ' = ℓ ∨ SymHoleHostedLoanMut Ω ℓ') ∧
    (∀ ext ℓ', ExtMutInState ext Ω' ℓ' → ℓ' = ℓ ∨ ExtMutInState ext Ω ℓ') ∧
    (∀ ℓ' ty_b,
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ' ty_b vy) ∨
       (∃ u' vu, Ω'.getAnon? u' = some vu ∧ symValContainsBorrowShrTy ℓ' ty_b vu) ∨
       (∃ A ∈ Ω'.abs, ∃ e ∈ A.entries, match e with
         | .borrowShr l' t' => ℓ' = l' ∧ ty_b = t'
         | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsBorrowShrTy ℓ' ty_b v₀
         | _ => False)) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ' ty_b vy) ∨
       (∃ u' vu, Ω.getAnon? u' = some vu ∧ symValContainsBorrowShrTy ℓ' ty_b vu) ∨
       (∃ A ∈ Ω.abs, ∃ e ∈ A.entries, match e with
         | .borrowShr l' t' => ℓ' = l' ∧ ty_b = t'
         | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsBorrowShrTy ℓ' ty_b v₀
         | _ => False))) ∧
    (∀ ℓ' ty_b,
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ' ty_b vy) ∨
       (∃ u' vu, Ω'.getAnon? u' = some vu ∧ symValContainsBorrowResTy ℓ' ty_b vu)) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ' ty_b vy) ∨
       (∃ u' vu, Ω.getAnon? u' = some vu ∧ symValContainsBorrowResTy ℓ' ty_b vu))) := by
  obtain ⟨hv_loan, hv_lshr, hv_bsr, hv_bm, hv_sym, hv_symB,
    hv_symTy, hv_symBTy, hv_bsTy, hv_brTy, hv_lmAt, hv_proj, _, _, _, _⟩ :=
    cs_activateResBor_pure_v_vbor hact
  have habs_m : Ω_mid.abs = Ω.abs := SymHole.write?_abs_eq hupd_l
  have habs' : Ω'.abs = Ω.abs := (SymHole.write?_abs_eq hupd_b).trans habs_m
  have hstat_m : Ω_mid.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd_l
  have hstat' : Ω'.staticLoans = Ω.staticLoans := (SymHole.write?_staticLoans_eq hupd_b).trans hstat_m
  have hmem_loc_or : ∀ y vy, Ω'.getLocal? y = some (.live vy) →
      Ω.getLocal? y = some (.live vy) ∨
      (∃ C_b, h_bor = .localHole y C_b ∧ Ω.getLocal? y = some (.live (C_b.plug (.borrowRes ℓ ty_bor))) ∧ vy = C_b.plug (.borrowMut ℓ v_bor)) ∨
      (∃ C_l, h_loan = .localHole y C_l ∧ Ω.getLocal? y = some (.live (C_l.plug (.loanShr ℓ v))) ∧ vy = C_l.plug (.loanMut ℓ ty_loan)) := by
    intro y vy hy
    rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, vr_b, hbx, hxb, hb_root, rfl⟩ | ⟨u_b, vr_b, hbu, hub, hb_root, rfl⟩
    · by_cases hyb : y = x_b
      · subst hyb; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        right; left; rw [hbx] at hbor ⊢
        have hx_orig : Ω.getLocal? y = some (.live vr_b) := by
          rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, _, _, rfl⟩ | ⟨_, _, hlu, _, _, rfl⟩
          · have hne := hloc_ne y x_l _ _ hbx hlx
            simpa [SymState.getLocal?_setLocal_ne Ω _ hne.symm] using hxb
          · exact hxb
        simp only [SymHole.read?, hx_orig, SymValCtx.extract?_eq_some_iff] at hbor
        exact ⟨_, rfl, by rw [← hbor]; exact hx_orig, rfl⟩
      · rw [SymState.getLocal?_setLocal_ne Ω_mid _ (Ne.symm hyb)] at hy
        rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, hxl, hl_root, rfl⟩ | ⟨_, _, hlu, _, _, rfl⟩
        · by_cases hyl : y = x_l
          · subst hyl; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
            right; right; rw [hlx]; exact ⟨_, rfl, by rw [← hl_root]; exact hxl, rfl⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyl)] at hy; exact Or.inl hy
        · exact Or.inl hy
    · rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, hxl, hl_root, rfl⟩ | ⟨_, _, hlu, _, _, rfl⟩
      · by_cases hyl : y = x_l
        · subst hyl; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy; right; right; rw [hlx]; exact ⟨_, rfl, by rw [← hl_root]; exact hxl, rfl⟩
        · exact Or.inl (by simpa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyl)] using hy)
      · exact Or.inl hy
  have hmem_an_or : ∀ u vu, Ω'.getAnon? u = some vu →
      Ω.getAnon? u = some vu ∨
      (∃ C_b, h_bor = .anonHole u C_b ∧ Ω.getAnon? u = some (C_b.plug (.borrowRes ℓ ty_bor)) ∧ vu = C_b.plug (.borrowMut ℓ v_bor)) ∨
      (∃ C_l, h_loan = .anonHole u C_l ∧ Ω.getAnon? u = some (C_l.plug (.loanShr ℓ v)) ∧ vu = C_l.plug (.loanMut ℓ ty_loan)) := by
    intro u vu hu
    rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨_, _, hbx, _, _, rfl⟩ | ⟨u_b, vr_b, hbu, hub, hb_root, rfl⟩
    · rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, hul, hl_root, rfl⟩
      · exact Or.inl hu
      · by_cases hul_eq : u = u_l
        · subst hul_eq; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          right; right; rw [hlu]; exact ⟨_, rfl, by rw [← hl_root]; exact hul, rfl⟩
        · exact Or.inl (by simpa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hul_eq)] using hu)
    · by_cases hub_eq : u = u_b
      · subst hub_eq; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
        right; left; rw [hbu] at hbor ⊢
        have hu_orig : Ω.getAnon? u = some vr_b := by
          rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, _, _, rfl⟩
          · exact hub
          · have hne := han_ne u u_l _ _ hbu hlu
            simpa [SymState.getAnon?_setAnon_ne Ω _ hne.symm] using hub
        simp only [SymHole.read?, hu_orig, SymValCtx.extract?_eq_some_iff] at hbor
        exact ⟨_, rfl, by rw [← hbor]; exact hu_orig, rfl⟩
      · rw [SymState.getAnon?_setAnon_ne Ω_mid _ (Ne.symm hub_eq)] at hu
        rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, hul, hl_root, rfl⟩
        · exact Or.inl hu
        · by_cases hul_eq : u = u_l
          · subst hul_eq; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            right; right; rw [hlu]; exact ⟨_, rfl, by rw [← hl_root]; exact hul, rfl⟩
          · exact Or.inl (by simpa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hul_eq)] using hu)
  have hplug_loan_back : ∀ (P : SymVal → Prop)
      (h_box : ∀ {inner}, P (.box inner) → P inner) (h_bm : ∀ {ℓ' inner}, P (.borrowMut ℓ' inner) → P inner)
      (h_ls : ∀ {ℓ' snap}, P (.loanShr ℓ' snap) → P snap)
      (h_tup : ∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f) (h_var : ∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f)
      (h_arr : ∀ {et es}, P (.array et es) → ∃ e ∈ es, P e) (h_sl : ∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e)
      (mk_box : ∀ {inner}, P inner → P (.box inner)) (mk_bm : ∀ {ℓ' inner}, P inner → P (.borrowMut ℓ' inner))
      (mk_ls : ∀ {ℓ' snap}, P snap → P (.loanShr ℓ' snap))
      (mk_tup : ∀ {fs f}, f ∈ fs → P f → P (.tuple fs)) (mk_var : ∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs))
      (mk_arr : ∀ {et es e}, e ∈ es → P e → P (.array et es)) (mk_sl : ∀ {et es e}, e ∈ es → P e → P (.slice et es))
      (P_abs : RegionAbs → Prop) (P_st : Prop)
      (habs_p : ∀ A ∈ Ω'.abs, P_abs A → P_abs A)
      (h_not_borRes : ¬ P (.borrowRes ℓ ty_bor)) (h_not_loanMut : ¬ P (.loanMut ℓ ty_loan))
      (h_bm_v : P (.borrowMut ℓ v_bor) → P v),
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω'.getAnon? u = some vu ∧ P vu) ∨ P_st ∨ (∃ A ∈ Ω'.abs, P_abs A)) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω.getAnon? u = some vu ∧ P vu) ∨ P_st ∨ (∃ A ∈ Ω.abs, P_abs A)) := by
    intro P h_box h_bm h_ls h_tup h_var h_arr h_sl mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl P_abs P_st habs_p _ hn2 hbm_v hm
    have hind := fun {v_a v_b} (hend : P v_a → P v_b) =>
      cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hend
    have hput_loan : P v → (∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω.getAnon? u = some vu ∧ P vu) := fun hpv => by
      cases h_loan with
      | localHole x_l C_l =>
        simp only [SymHole.read?] at hloan; cases hx : Ω.getLocal? x_l <;> simp [hx] at hloan
        rename_i sl; cases sl <;> simp at hloan; rw [SymValCtx.extract?_eq_some_iff] at hloan
        exact Or.inl ⟨x_l, _, hx, hloan ▸ hind (fun _ => hpv) C_l (mk_ls hpv)⟩
      | anonHole u_l C_l =>
        simp only [SymHole.read?] at hloan; cases hu : Ω.getAnon? u_l <;> simp [hu] at hloan
        rw [SymValCtx.extract?_eq_some_iff] at hloan
        exact Or.inr ⟨u_l, _, hu, hloan ▸ hind (fun _ => hpv) C_l (mk_ls hpv)⟩
    have hsplit_cb : ∀ C : SymValCtx, P (C.plug (.borrowMut ℓ v_bor)) →
        P (C.plug (.borrowRes ℓ ty_bor)) ∨ P (.borrowMut ℓ v_bor) := by
      intro C hpc; induction C with
      | hole => exact Or.inr hpc
      | box _ ih => exact (ih (h_box hpc)).imp mk_box id
      | borrowMut _ _ ih => exact (ih (h_bm hpc)).imp mk_bm id
      | loanShr _ _ ih => exact (ih (h_ls hpc)).imp mk_ls id
      | tuple pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_tup hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inl (mk_tup (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp (mk_tup (by simp)) id
          · exact Or.inl (mk_tup (List.mem_append_right _ (.tail _ h3)) hpf)
      | variant _ _ _ pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_var hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inl (mk_var (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp (mk_var (by simp)) id
          · exact Or.inl (mk_var (List.mem_append_right _ (.tail _ h3)) hpf)
      | array _ pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_arr hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inl (mk_arr (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp (mk_arr (by simp)) id
          · exact Or.inl (mk_arr (List.mem_append_right _ (.tail _ h3)) hpf)
      | slice _ pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_sl hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inl (mk_sl (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp (mk_sl (by simp)) id
          · exact Or.inl (mk_sl (List.mem_append_right _ (.tail _ h3)) hpf)
    rcases hm with ⟨y, vy, hy, hpy⟩ | ⟨u, vu, hu, hpu⟩ | hst | ⟨A, hA, hpa⟩
    · rcases hmem_loc_or y vy hy with hy' | ⟨C_b, _, hy_b, rfl⟩ | ⟨C_l, _, hy_l, rfl⟩
      · exact Or.inl ⟨y, vy, hy', hpy⟩
      · rcases hsplit_cb C_b hpy with hb | hbm
        · exact Or.inl ⟨y, _, hy_b, hb⟩
        · rcases hput_loan (hbm_v hbm) with hl | ha
          · exact Or.inl hl
          · exact Or.inr (Or.inl ha)
      · exact Or.inl ⟨y, _, hy_l, hind (fun h => absurd h hn2) C_l hpy⟩
    · rcases hmem_an_or u vu hu with hu' | ⟨C_b, _, hu_b, rfl⟩ | ⟨C_l, _, hu_l, rfl⟩
      · exact Or.inr (Or.inl ⟨u, vu, hu', hpu⟩)
      · rcases hsplit_cb C_b hpu with hb | hbm
        · exact Or.inr (Or.inl ⟨u, _, hu_b, hb⟩)
        · rcases hput_loan (hbm_v hbm) with hl | ha
          · exact Or.inl hl
          · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inl ⟨u, _, hu_l, hind (fun h => absurd h hn2) C_l hpu⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, habs' ▸ hA, habs_p A hA hpa⟩))
  refine ⟨habs', hstat', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mem_allSyms_iff_containsSym] at hs ⊢
    exact hplug_loan_back (fun w => w.containsSym s = true)
      (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
      cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
      (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
      cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
      (fun A => A.containsSym s = true) False (fun _ _ h => h)
      (by simp [SymVal.containsSym]) (by simp [SymVal.containsSym])
      (fun h => by simp only [SymVal.containsSym] at h; rw [hv_sym] at h; exact h)
      (by rcases hs with h1 | h2 | ⟨A, hA, ha⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inr ⟨A, hA, ha⟩))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ τ' hc
    exact hplug_loan_back (symValContainsSymTy σ τ')
      (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsSymTy σ τ' v₀ | _ => False) False
      (fun _ _ h => h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h with | borrowMut h' => exact (hv_symTy σ τ').mp h')
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ τ' hc
    exact hplug_loan_back (symValContainsSymBTy σ τ')
      (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsSymBTy σ τ' v₀ | _ => False) False
      (fun _ _ h => h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h with | borrowMut h' => exact (hv_symBTy σ τ').mp h')
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ hc
    exact hplug_loan_back (fun w => w.containsSymB σ = true)
      (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
      cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
      (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
      cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
      (fun A => A.entries.any (·.containsSymB σ) = true) False (fun _ _ h => h)
      (by simp [SymVal.containsSymB]) (by simp [SymVal.containsSymB])
      (fun h => by simp only [SymVal.containsSymB] at h; rw [hv_symB] at h; exact h)
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' hℓ'; rw [mem_allLoans_iff_containsLoan] at hℓ' ⊢
    by_cases hne : ℓ' = ℓ; · exact Or.inl hne
    right
    exact hplug_loan_back (fun w => w.containsLoan ℓ' = true)
      (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h)
      cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
      (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h)
      cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
      (fun A => A.containsLoan ℓ' = true) (∃ ty_s, Ω'.getStaticLoan? ℓ' = some ty_s) (fun _ _ h => h)
      (by simp [SymVal.containsLoan]) (by simp [SymVal.containsLoan, hne])
      (fun h => by simp only [SymVal.containsLoan] at h; rw [hv_loan] at h; exact h)
      hℓ' |> fun hr => by
      rcases hr with h1 | h2 | ⟨ty_s, hst⟩ | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨ty_s, by simpa [SymState.getStaticLoan?, hstat'] using hst⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
  · intro ℓ' hℓ'
    exact hplug_loan_back (fun w => w.containsLoanShr ℓ' = true)
      (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
      cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
      (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
      cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
      (fun A => A.containsLoanShr ℓ' = true) (∃ ty_s, Ω'.getStaticLoan? ℓ' = some ty_s) (fun _ _ h => h)
      (by simp [SymVal.containsLoanShr]) (by simp [SymVal.containsLoanShr])
      (fun h => by simp only [SymVal.containsLoanShr] at h; rw [hv_lshr] at h; exact h)
      hℓ' |> fun hr => by
      rcases hr with h1 | h2 | ⟨ty_s, hst⟩ | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨ty_s, by simpa [SymState.getStaticLoan?, hstat'] using hst⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
  · intro ℓ' ⟨sh, sn, hr⟩
    cases sh with
    | localHole y C₁ =>
      simp only [SymHole.read?] at hr; cases hy : Ω'.getLocal? y <;> simp [hy] at hr
      rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
      have hcon : (∃ z vz, Ω.getLocal? z = some (.live vz) ∧ vz.containsLoanShr ℓ' = true) ∨
          (∃ w vw, Ω.getAnon? w = some vw ∧ vw.containsLoanShr ℓ' = true) := by
        have h1 : (∃ z vz, Ω'.getLocal? z = some (.live vz) ∧ vz.containsLoanShr ℓ' = true) :=
          ⟨y, _, hy, by rw [hr]; exact (mem_shrLoansInVal_iff ℓ' _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ' sn) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))⟩
        rcases hplug_loan_back (fun w => w.containsLoanShr ℓ' = true)
          (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
          cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
          (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
          cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
          (fun _ => False) False (fun _ _ h => h)
          (by simp [SymVal.containsLoanShr]) (by simp [SymVal.containsLoanShr])
          (fun h => by simp only [SymVal.containsLoanShr] at h; rw [hv_lshr] at h; exact h)
          (Or.inl h1) with ha | hb | hf | ⟨_, _, hf⟩
        · exact Or.inl ha
        · exact Or.inr hb
        · cases hf
        · cases hf
      rcases hcon with ⟨z, vz, hz, hc⟩ | ⟨w, vw, hw, hc⟩
      · exact symHoleHostedLoanShr_of_local hz hc
      · exact symHoleHostedLoanShr_of_anon hw hc
    | anonHole u C₁ =>
      simp only [SymHole.read?] at hr; cases hu : Ω'.getAnon? u <;> simp [hu] at hr
      rw [SymValCtx.extract?_eq_some_iff] at hr
      have hcon : (∃ z vz, Ω.getLocal? z = some (.live vz) ∧ vz.containsLoanShr ℓ' = true) ∨
          (∃ w vw, Ω.getAnon? w = some vw ∧ vw.containsLoanShr ℓ' = true) := by
        have h1 : (∃ w vw, Ω'.getAnon? w = some vw ∧ vw.containsLoanShr ℓ' = true) :=
          ⟨u, _, hu, by rw [hr]; exact (mem_shrLoansInVal_iff ℓ' _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ' sn) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))⟩
        rcases hplug_loan_back (fun w => w.containsLoanShr ℓ' = true)
          (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
          cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
          (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
          cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
          (fun _ => False) False (fun _ _ h => h)
          (by simp [SymVal.containsLoanShr]) (by simp [SymVal.containsLoanShr])
          (fun h => by simp only [SymVal.containsLoanShr] at h; rw [hv_lshr] at h; exact h)
          (Or.inr (Or.inl h1)) with ha | hb | hf | ⟨_, _, hf⟩
        · exact Or.inl ha
        · exact Or.inr hb
        · cases hf
        · cases hf
      rcases hcon with ⟨z, vz, hz, hc⟩ | ⟨w, vw, hw, hc⟩
      · exact symHoleHostedLoanShr_of_local hz hc
      · exact symHoleHostedLoanShr_of_anon hw hc
  · intro ℓ' ⟨A, hA, sn, hs⟩; exact ⟨A, habs' ▸ hA, sn, hs⟩
  · intro ℓ' ty' hm
    by_cases heq : ℓ' = ℓ ∧ ty' = ty_loan
    · exact Or.inl heq
    · right
      have hne_lm : ¬ SymValHasLoanMutAt ℓ' ty' (.loanMut ℓ ty_loan) := fun h => by
        cases h; exact heq ⟨rfl, rfl⟩
      exact hplug_loan_back (SymValHasLoanMutAt ℓ' ty')
        (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
        (fun h => by cases h with | loanShr h' => exact h')
        (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
        .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
        (fun A => ∃ e ∈ A.entries, (e = .loanMut ℓ' ty') ∨ match e with | .borrowMut _ v₀ | .loanShr _ v₀ => SymValHasLoanMutAt ℓ' ty' v₀ | _ => False) False
        (fun _ _ h => h) (fun h => by cases h) hne_lm
        (fun h => by cases h with | borrowMut h' => exact (hv_lmAt ℓ' ty').mp h')
        (by rcases hm with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
        rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ r τ' hp
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
    · exact Or.inl ⟨A, habs' ▸ hA, e, he, hm⟩
    · refine Or.inr ⟨?_, hreg⟩
      exact hplug_loan_back (SymValProjTyAt σ τ')
        (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
        (fun h => by cases h with | loanShr h' => exact h')
        (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
        .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
        (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => SymValProjTyAt σ τ' v₀ | _ => False) False
        (fun _ _ h => h) (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h with | borrowMut h' => exact (hv_proj σ τ').mp h')
        (by rcases hb with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
        rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' ⟨sh, ty', hr⟩
    by_cases hne : ℓ' = ℓ; · exact Or.inl hne
    right
    have hm_at : hasLoanMutAt Ω' ℓ' ty' := by
      cases sh with
      | localHole y C₁ =>
        simp only [SymHole.read?] at hr; cases hy : Ω'.getLocal? y <;> simp [hy] at hr
        rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
        exact Or.inl ⟨y, _, hy, hr ▸ cs_plug_ind_sub (SymValHasLoanMutAt ℓ' ty')
          (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
          (fun h => by cases h with | loanShr h' => exact h') (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
          (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
          (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
          .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice id C₁ .loanMut⟩
      | anonHole u C₁ =>
        simp only [SymHole.read?] at hr; cases hu : Ω'.getAnon? u <;> simp [hu] at hr
        rw [SymValCtx.extract?_eq_some_iff] at hr
        exact Or.inr (Or.inl ⟨u, _, hu, hr ▸ cs_plug_ind_sub (SymValHasLoanMutAt ℓ' ty')
          (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
          (fun h => by cases h with | loanShr h' => exact h') (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
          (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
          (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
          .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice id C₁ .loanMut⟩)
    have hmut_ex : (∃ y vy, Ω.getLocal? y = some (.live vy) ∧ vy.containsLoanMut ℓ' = true) ∨
        (∃ u vu, Ω.getAnon? u = some vu ∧ vu.containsLoanMut ℓ' = true) := by
      have hm0 : (∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ vy.containsLoanMut ℓ' = true) ∨
          (∃ u vu, Ω'.getAnon? u = some vu ∧ vu.containsLoanMut ℓ' = true) := by
        have hlm_to_cm : ∀ {w : SymVal}, symValContainsLoanMut ℓ' ty' w → w.containsLoanMut ℓ' = true := by
          intro w hw; induction hw with
          | loanMut => simp [SymVal.containsLoanMut]
          | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsLoanMut] using ih
          | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
            simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
            exact ⟨_, hm, ih⟩
        rcases hm_at with ⟨y, vy, hy, hvy⟩ | ⟨u, vu, hu, hvu⟩ | ⟨_, _, _, _, hs⟩
        · exact Or.inl ⟨y, vy, hy, hlm_to_cm hvy⟩
        · exact Or.inr ⟨u, vu, hu, hlm_to_cm hvu⟩
        · cases hs
      rcases hplug_loan_back (fun w => w.containsLoanMut ℓ' = true)
        (fun h => by simpa [SymVal.containsLoanMut] using h) (fun h => by simpa [SymVal.containsLoanMut] using h) (fun h => by simpa [SymVal.containsLoanMut] using h)
        cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
        (fun h => by simpa [SymVal.containsLoanMut] using h) (fun h => by simpa [SymVal.containsLoanMut] using h) (fun h => by simpa [SymVal.containsLoanMut] using h)
        cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
        (fun _ => False) False (fun _ _ h => h)
        (by simp [SymVal.containsLoanMut]) (by simp [SymVal.containsLoanMut, hne])
        (fun h => by simp only [SymVal.containsLoanMut] at h; rw [show v_bor.containsLoanMut ℓ' = v.containsLoanMut ℓ' from by
          rcases hact with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, _⟩ <;> simp [SymVal.containsLoanMut]] at h; exact h)
        (hm0.imp id Or.inl) with ha | hb | hf | ⟨_, _, hf⟩
      · exact Or.inl ha
      · exact Or.inr hb
      · cases hf
      · cases hf
    rcases hmut_ex with ⟨y, vy, hy, hc⟩ | ⟨u, vu, hu, hc⟩
    · exact symHoleHostedLoanMut_of_local hy hc
    · exact symHoleHostedLoanMut_of_anon hu hc
  · intro ext ℓ' ⟨he, hbm⟩
    by_cases hne : ℓ' = ℓ; · exact Or.inl hne
    right; refine ⟨he, ?_⟩
    exact hplug_loan_back (fun w => w.containsBorrowMut ℓ' = true)
      (fun h => by simpa [SymVal.containsBorrowMut] using h) (fun h => by simpa [SymVal.containsBorrowMut] using h) (fun h => by simpa [SymVal.containsBorrowMut] using h)
      cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
      (fun h => by simpa [SymVal.containsBorrowMut] using h) (fun h => by simpa [SymVal.containsBorrowMut] using h) (fun h => by simpa [SymVal.containsBorrowMut] using h)
      cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
      (fun A => A.containsBorrowMut ℓ' = true) False (fun _ _ h => h)
      (by simp [SymVal.containsBorrowMut]) (by simp [SymVal.containsBorrowMut])
      (fun h => by simp only [SymVal.containsBorrowMut, beq_iff_eq] at h; exact h.elim (fun h' => absurd h'.symm hne) (fun h' => hv_bm ℓ' ▸ h'))
      (by rcases hbm with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' ty_b hc
    exact hplug_loan_back (symValContainsBorrowShrTy ℓ' ty_b)
      (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, match e with
        | .borrowShr l' t' => ℓ' = l' ∧ ty_b = t'
        | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsBorrowShrTy ℓ' ty_b v₀ | _ => False) False
      (fun _ _ h => h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h with | borrowMut h' => exact (hv_bsTy ℓ' ty_b).mp h')
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' ty_b hc
    rcases hplug_loan_back (symValContainsBorrowResTy ℓ' ty_b)
      (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun _ => False) False (fun _ _ h => h)
      (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h with | borrowMut h' => exact (hv_brTy ℓ' ty_b).mp h')
      (hc.imp id Or.inl) with ha | hb | hf | ⟨_, _, hf⟩
    · exact Or.inl ha
    · exact Or.inr hb
    · cases hf
    · cases hf

theorem cs_ownPlace_borrowRes_to_borrowMut
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (p_b p_e : MrPlace) (e_poly : PolyTyId) (ℓ_phys : LLBC.Loan) (v' : LLBCVal)
    {ty_bor : SymTy} {τ_sub : SymTy} {t_sub : TyApp} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ_sub = .ref ρ innerTy .Mut)
    (hcomp : SymTyAppCompat sc.env τ_sub t_sub)
    (heq_ty : ty_bor.eqUpToErasedRegions innerTy = true)
    (hconv : ∀ p v' t_in, SymTyAppCompat sc.env ty_bor t_in →
      ownValPlace sc.env.hκ.toInstCtx γt p e_poly v' ⊢@{IProp GF}
        (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p v') :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_b (.borrowRes ℓ_phys) -∗
    (ℓ_phys ↦addr p_e) -∗
    ownValPlace sc.env.hκ.toInstCtx γt p_e e_poly v' -∗
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_b (.borrowMut ℓ_phys v') := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p_b (.borrowRes ℓ_phys)
    have h2 := evalTyAppPreds_poly_ownPlace_typeVar_all sc.env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p_b (.borrowMut ℓ_phys v')
    iintro H #Ha Hpe
    iapply h2.2; iapply (ih hstrip) $$ (h1.1 $$ H) Ha Hpe
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p_b (.borrowRes ℓ_phys)
    have h2 := evalTyAppPreds_poly_ownPlace_adtAlias_all sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p_b (.borrowMut ℓ_phys v')
    iintro H #Ha Hpe
    rw [h2]; iapply (hfOwn γt p_b (.borrowMut ℓ_phys v')).2
    iapply (ih hstrip) $$ (hfOwn γt p_b (.borrowRes ℓ_phys) |>.1 $$ (by rw [← h1]; exact H)) Ha Hpe
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ ih =>
    iintro H #Ha Hpe
    iapply (hfOwn γt p_b (.borrowMut ℓ_phys v')).2
    iapply (ih hstrip) $$ ((hfOwn γt p_b (.borrowRes ℓ_phys)).1 $$ H) Ha Hpe
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | @refMut _ inner₀ id tyApps cArgs trArgs _ _ _ inner _ hres hrl htrs hgp _ hcomp_in =>
    dsimp only [ovsStripPatternsCore] at hstrip; injection hstrip with _ rfl
    rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes sc.env.hκ.toInstCtx hres hrl htrs hgp γt p_b ℓ_phys,
      evalTyAppPreds_poly_ownPlace_refMut sc.env.hκ.toInstCtx hres hrl htrs hgp γt p_b ℓ_phys v']
    iintro ⟨%p', Hpts, #Ha'⟩ #Ha Hpe
    ihave %hp_eq := loanAddrTok_agree_wand $$ Ha' Ha; subst hp_eq
    have heq_sym : inner₀.eqUpToErasedRegions ty_bor = true := by
      simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at heq_ty ⊢; exact heq_ty.symm
    have hcomp_bor := hcomp_in.of_eqUpToErasedRegions heq_sym
    iexists p'; isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Ha
    iapply (hconv p' v' _ hcomp_bor); iexact Hpe
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | structTuple | structAdt | enumAdt | array | box | adtBox | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
    cases hstrip

theorem cs_ownNoAddr_borrowRes_to_borrowMut
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (p_e : MrPlace) (e_poly : PolyTyId) (ℓ_phys : LLBC.Loan) (v' : LLBCVal)
    {ty_bor : SymTy} {τ_sub : SymTy} {t_sub : TyApp} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ_sub = .ref ρ innerTy .Mut)
    (hcomp : SymTyAppCompat sc.env τ_sub t_sub)
    (heq_ty : ty_bor.eqUpToErasedRegions innerTy = true)
    (hconv : ∀ p v' t_in, SymTyAppCompat sc.env ty_bor t_in →
      ownValPlace sc.env.hκ.toInstCtx γt p e_poly v' ⊢@{IProp GF}
        (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p v') :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownNoAddr γt (.borrowRes ℓ_phys) -∗
    (ℓ_phys ↦addr p_e) -∗
    ownValPlace sc.env.hκ.toInstCtx γt p_e e_poly v' -∗
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownNoAddr γt (.borrowMut ℓ_phys v') := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg _ _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_typeVar_core sc.env.hκ.toInstCtx hres hrl htrs hgp harg γt
      (v := .borrowRes ℓ_phys) (by intro h; cases h) (by intro _ _ h; cases h)
    have h2 := evalTyAppPreds_poly_ownNoAddr_typeVar_core sc.env.hκ.toInstCtx hres hrl htrs hgp harg γt
      (v := .borrowMut ℓ_phys v') (by intro h; cases h) (by intro _ _ h; cases h)
    iintro H #Ha Hpe
    rw [h2]; iapply (ih hstrip) $$ (by rw [h1] at H; exact H) Ha Hpe
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfuelNA _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_adtAlias_core sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt
      (v := .borrowRes ℓ_phys) (by intro h; cases h) (by intro _ _ h; cases h)
    have h2 := evalTyAppPreds_poly_ownNoAddr_adtAlias_core sc.env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt
      (v := .borrowMut ℓ_phys v') (by intro h; cases h) (by intro _ _ h; cases h)
    dsimp only at h1 h2
    iintro H #Ha Hpe
    rw [h2]; iapply (hfuelNA γt (.borrowMut ℓ_phys v')).mpr
    iapply (ih hstrip) $$ ((hfuelNA γt (.borrowRes ℓ_phys)).mp $$ (by rw [← h1]; exact H)) Ha Hpe
  | patternPoly _ _ _ _ _ _ _ hfNA _ _ ih =>
    iintro H #Ha Hpe
    iapply (hfNA γt (.borrowMut ℓ_phys v')).mpr
    iapply (ih hstrip) $$ ((hfNA γt (.borrowRes ℓ_phys)).mp $$ H) Ha Hpe
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | @refMut _ inner₀ id tyApps cArgs trArgs _ _ _ inner _ hres hrl htrs hgp _ hcomp_in =>
    dsimp only [ovsStripPatternsCore] at hstrip; injection hstrip with _ rfl
    rw [evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes sc.env.hκ.toInstCtx hres hrl htrs hgp γt ℓ_phys,
      evalTyAppPreds_poly_ownNoAddr_refMut sc.env.hκ.toInstCtx hres hrl htrs hgp γt ℓ_phys v']
    iintro _ #Ha Hpe
    have heq_sym : inner₀.eqUpToErasedRegions ty_bor = true := by
      simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at heq_ty ⊢; exact heq_ty.symm
    have hcomp_bor := hcomp_in.of_eqUpToErasedRegions heq_sym
    iexists p_e; isplitr; · iexact Ha
    iapply (hconv p_e v' _ hcomp_bor); iexact Hpe
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | structTuple | structAdt | enumAdt | array | box | adtBox | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
    cases hstrip

theorem cs_shareRel_array_inv {v' : LLBCVal} {vs₀ : List LLBCVal}
    (hsh : ShareRel v' (.array vs₀)) : ∃ vs : List LLBCVal, v' = .array vs ∧ vs.length = vs₀.length := by
  cases hsh with | array hfa => exact ⟨_, rfl, List.Forall₂.length_eq hfa⟩

theorem cs_activateResBor_fracSums
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω_mid Ω' : SymState} {h_bor h_loan : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy}
    {v v_bor : SymVal} (F_in : BorShrFracMap)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hupd_l : h_loan.write? Ω (.loanMut ℓ ty_loan) = some Ω_mid)
    (hbor_mid : h_bor.read? Ω_mid = some (.borrowRes ℓ ty_bor))
    (hupd_b : h_bor.write? Ω_mid (.borrowMut ℓ v_bor) = some Ω')
    (hns_l : h_loan.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hloc_ne : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y)
    (han_ne : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w)
    (hF_in : (ownsSnap (L ℓ) = true → v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false) ∧
             (ownsSnap (L ℓ) = false →
               F_in = (match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).atInner ∧
               (∀ ℓ_p, valShrFracSum ownsSnap L F_in ℓ_p v_bor = valShrFracSum ownsSnap L F_in ℓ_p v) ∧
               (∀ ℓ_p, valResFracSum ownsSnap L F_in ℓ_p v_bor = valResFracSum ownsSnap L F_in ℓ_p v) ∧
               (∀ ℓ_p, valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_bor = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v))) :
    let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
    let F_loc' := match h_bor with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_bor' else F_loc y | .anonHole _ _ => F_loc
    let F_anon' := match h_bor with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_bor' else F_anon w
    (∀ ℓ_phys, ℓ_phys ≠ L ℓ →
      stateShrFracSumPhys ownsSnap krate Ω' Γ_symB L F_loc' F_anon' F_abs ℓ_phys complSyms =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms) ∧
    (∀ ℓ_phys, ℓ_phys ≠ L ℓ →
      stateResOnlyFracSum ownsSnap Ω' L F_loc' F_anon' F_abs ℓ_phys =
      stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys) := by
  intro F_bor' F_loc' F_anon'
  have hF_bor_atInner : F_bor'.atInner = F_in := by
    dsimp only [F_bor']; exact BorShrFracMap.plugPath_cons_atIdx_eq 0 [] .empty F_in
  -- Note `(F_loc' x_l).atCtx C_l = (F_loc x_l).atCtx C_l` and `(F_anon' u_l).atCtx C_l = (F_anon u_l).atCtx C_l` by disjoint roots!
  have hshift_shr_b : ∀ ℓ_p,
      (valShrFracSum ownsSnap L F_bor' ℓ_p (.borrowMut ℓ v_bor) -
       valShrFracSum ownsSnap L (match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.borrowRes ℓ ty_bor)) +
      (valShrFracSum ownsSnap L (match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.loanMut ℓ ty_loan) -
       valShrFracSum ownsSnap L (match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.loanShr ℓ v)) =
      if L ℓ == ℓ_p then -(optQpVal ((match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).get? [] ℓ)) else 0 := fun ℓ_p => by
    rw [valShrFracSum.eq_def (v := .borrowMut ℓ v_bor), hF_bor_atInner,
      valShrFracSum.eq_def (v := .borrowRes ℓ ty_bor), valShrFracSum.eq_def (v := .loanMut ℓ ty_loan),
      valShrFracSum.eq_def (v := .loanShr ℓ v)]
    cases hos : ownsSnap (L ℓ)
    · obtain ⟨rfl, h1, _, _⟩ := hF_in.2 hos
      rw [h1 ℓ_p]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> grind
    · obtain ⟨hvl, hvb, hvbl, hvbb⟩ := hF_in.1 hos
      rw [cs_valShrFracSum_eq_zero_of_noLoans_noBorrows ownsSnap L ℓ_p F_in v_bor hvbl hvbb]
      simp only [↓reduceIte]; split <;> grind
  have hshift_res_b : ∀ ℓ_p,
      (valResFracSum ownsSnap L F_bor' ℓ_p (.borrowMut ℓ v_bor) -
       valResFracSum ownsSnap L (match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.borrowRes ℓ ty_bor)) +
      (valResFracSum ownsSnap L (match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.loanMut ℓ ty_loan) -
       valResFracSum ownsSnap L (match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.loanShr ℓ v)) =
      if L ℓ == ℓ_p then -(optQpVal ((match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).get? [] ℓ)) else 0 := fun ℓ_p => by
    rw [valResFracSum.eq_def (v := .borrowMut ℓ v_bor), hF_bor_atInner,
      valResFracSum.eq_def (v := .borrowRes ℓ ty_bor), valResFracSum.eq_def (v := .loanMut ℓ ty_loan),
      valResFracSum.eq_def (v := .loanShr ℓ v)]
    cases hos : ownsSnap (L ℓ)
    · obtain ⟨rfl, _, h2, _⟩ := hF_in.2 hos
      rw [h2 ℓ_p]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> grind
    · obtain ⟨hvl, hvb, hvbl, hvbb⟩ := hF_in.1 hos
      rw [cs_valResFracSum_eq_zero_of_noLoans_noRes ownsSnap L ℓ_p F_in v_bor hvbl (srelWF_hasResBorrow_false_of_hasBorrows_false hvbb)]
      simp only [↓reduceIte]; split <;> grind
  have hshift_sb : ∀ ℓ_p,
      (valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (.borrowMut ℓ v_bor) -
       valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (.borrowRes ℓ ty_bor)) +
      (valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (.loanMut ℓ ty_loan) -
       valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (.loanShr ℓ v)) = 0 := fun ℓ_p => by
    rw [valSymBShrFracSum.eq_def (v := .borrowMut ℓ v_bor),
      valSymBShrFracSum.eq_def (v := .borrowRes ℓ ty_bor), valSymBShrFracSum.eq_def (v := .loanMut ℓ ty_loan),
      valSymBShrFracSum.eq_def (v := .loanShr ℓ v)]
    cases hos : ownsSnap (L ℓ)
    · obtain ⟨_, _, _, h3⟩ := hF_in.2 hos; rw [h3 ℓ_p]; grind
    · obtain ⟨_, _, hvbl, hvbb⟩ := hF_in.1 hos
      rw [cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows ownsSnap Γ_symB L ℓ_p v_bor hvbl hvbb]; grind
  -- Sum equation across `Ω → Ω_mid → Ω'`:
  have hF_bor_same_at_loan : (match h_loan with | .localHole x C => (F_loc' x).atCtx C | .anonHole u C => (F_anon' u).atCtx C) =
      (match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) := by
    cases h_bor <;> cases h_loan <;> dsimp only [F_loc', F_anon']
    · rename_i x_b C_b x_l C_l; simp [hloc_ne x_b x_l C_b C_l rfl rfl |>.symm]
    · rfl
    · rfl
    · rename_i u_b C_b u_l C_l; simp [han_ne u_b u_l C_b C_l rfl rfl |>.symm]
  have hF_loc_eq_id : ∀ y, h_loan.isLocal = false → F_loc y = F_loc y := fun _ _ => rfl
  -- Direct composition of `cs_stateResOnlyFracSum_write_hole` twice (`Ω → Ω_mid → Ω'`):
  have hres_eq : ∀ ℓ_phys, ℓ_phys ≠ L ℓ →
      stateResOnlyFracSum ownsSnap Ω' L F_loc' F_anon' F_abs ℓ_phys =
      stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys := fun ℓ_phys hne => by
    let F_l_hole := match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    have hs_l := cs_stateResOnlyFracSum_write_hole ownsSnap L F_loc F_anon F_abs F_l_hole hloan hns_l hupd_l ℓ_phys
    have hid_fl : (match h_loan with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_l_hole else F_loc y | .anonHole _ _ => F_loc) = F_loc := by
      cases h_loan <;> try rfl
      funext y; by_cases hy : y = _ <;> simp [hy, F_l_hole, BorShrFracMap.plugCtx_atCtx_self]
    have hid_al : (match h_loan with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_l_hole else F_anon w) = F_anon := by
      cases h_loan <;> try rfl
      funext w; by_cases hw : w = _ <;> simp [hw, F_l_hole, BorShrFracMap.plugCtx_atCtx_self]
    dsimp only at hs_l; rw [hid_fl, hid_al] at hs_l
    have hs_b := cs_stateResOnlyFracSum_write_hole ownsSnap L F_loc F_anon F_abs F_bor' hbor_mid hns_b hupd_b ℓ_phys
    dsimp only at hs_b
    change stateResOnlyFracSum ownsSnap Ω' L F_loc' F_anon' F_abs ℓ_phys + _ = _ at hs_b
    have hsh := hshift_res_b ℓ_phys
    rw [beq_false_of_ne hne.symm] at hsh; dsimp only at hsh; grind
  -- Direct composition of `cs_stateShrFracSumPhys_write_hole`-style root replacement for `stateShrFracSumPhys`:
  have hphys_eq : ∀ ℓ_phys, ℓ_phys ≠ L ℓ →
      stateShrFracSumPhys ownsSnap krate Ω' Γ_symB L F_loc' F_anon' F_abs ℓ_phys complSyms =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := fun ℓ_phys hne => by
    let valTerm := fun F v₀ => valShrFracSum ownsSnap L F ℓ_phys v₀ + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v₀
    let locTerm : (LocalId → BorShrFracMap) → SymState → Rat := fun Fl Ω₀ =>
      (Ω₀.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live w => valTerm (Fl p.1) w).sum
    let anTerm : (LLBC.Unnamed → BorShrFracMap) → SymState → Rat := fun Fa Ω₀ =>
      (Ω₀.anons.toList.map fun p => valTerm (Fa p.1) p.2).sum
    have hstep_hole : ∀ {Ω_a Ω_b : SymState} {h : SymHole} {v_old v_new : SymVal}
        (Fl_a : LocalId → BorShrFracMap) (Fa_a : LLBC.Unnamed → BorShrFracMap) (Fh' : BorShrFracMap),
        h.read? Ω_a = some v_old → h.insideLoanShr = false → h.write? Ω_a v_new = some Ω_b →
        let Fh := match h with | .localHole x C => (Fl_a x).atCtx C | .anonHole u C => (Fa_a u).atCtx C
        let Fl_b := match h with | .localHole x C => fun y => if y = x then (Fl_a x).plugCtx C Fh' else Fl_a y | .anonHole _ _ => Fl_a
        let Fa_b := match h with | .localHole _ _ => Fa_a | .anonHole u C => fun w => if w = u then (Fa_a u).plugCtx C Fh' else Fa_a w
        (locTerm Fl_a Ω_a + anTerm Fa_a Ω_a) +
          (valShrFracSum ownsSnap L Fh' ℓ_phys v_new + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (h.ctx.plug v_new)) =
        (locTerm Fl_b Ω_b + anTerm Fa_b Ω_b) +
          (valShrFracSum ownsSnap L Fh ℓ_phys v_old + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (h.ctx.plug v_old)) := by
      intro Ω_a Ω_b h₀ v_o v_n Fl_a Fa_a Fh' hr hns₀ hw
      have h0 := cs_stateShrFracSumPhys_write_hole ownsSnap Γ_symB L Fl_a Fa_a F_abs complSyms Fh' hr hns₀ hw
        (fun _ => rfl) ℓ_phys
      cases h₀ with
      | localHole x C =>
        simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hr hw hns₀
        cases hx : Ω_a.getLocal? x <;> simp [hx] at hr hw
        rename_i s; cases s <;> simp at hr hw
        rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr; subst hw
        let Fl_b := fun y => if y = x then (Fl_a x).plugCtx C Fh' else Fl_a y
        have hloc_er : ∀ y sy, (Ω_a.locals.erase x)[y]? = some sy →
            (match sy with | .dead _ => (0 : Rat) | .live w => valTerm (Fl_b y) w) =
            (match sy with | .dead _ => (0 : Rat) | .live w => valTerm (Fl_a y) w) := by
          intro y sy hy; rw [Std.ExtTreeMap.getElem?_erase] at hy; split at hy
          · cases hy
          · rename_i hne'; have hny : y ≠ x := fun he => hne' (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm)
            simp [Fl_b, hny]
        have hs1 := cb_extTreeMap_insert_sum_eq Ω_a.locals hx (fun k sl =>
          match sl with | .dead _ => 0 | .live w => valTerm (Fl_a k) w)
        have hplug_eq : locTerm Fl_b (Ω_a.setLocal x (.live (C.plug v_n))) =
            locTerm Fl_a (Ω_a.setLocal x (.live (C.plug v_n))) - valTerm (Fl_a x) (C.plug v_n) + valTerm ((Fl_a x).plugCtx C Fh') (C.plug v_n) := by
          have hp_new := cs_extTreeMap_insert_perm_cons_erase Ω_a.locals x (.live (C.plug v_n))
          have hs_a := congrArg List.sum (hp_new.map fun p : LocalId × LocalSlot =>
            match p.2 with | .dead _ => (0 : Rat) | .live w => valTerm (Fl_b p.1) w).perm_sum
          have hs_b := congrArg List.sum (hp_new.map fun p : LocalId × LocalSlot =>
            match p.2 with | .dead _ => (0 : Rat) | .live w => valTerm (Fl_a p.1) w).perm_sum
          have her_eq : ((Ω_a.locals.erase x).toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live w => valTerm (Fl_b p.1) w) =
              ((Ω_a.locals.erase x).toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live w => valTerm (Fl_a p.1) w) :=
            List.map_congr_left fun p hp => hloc_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
          simp only [List.map_cons, List.sum_cons, Fl_b, ↓reduceIte, her_eq] at hs_a hs_b
          dsimp only [locTerm, SymState.setLocal]; grind
        have hsw := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys v_o v_n C (Fl_a x) Fh' hns₀
        have han_eq : (Ω_a.setLocal x (.live (C.plug v_n))).anons = Ω_a.anons := rfl
        dsimp only [SymHole.ctx]; dsimp only [valTerm] at hplug_eq hs1; rw [hplug_eq]; dsimp only [locTerm, anTerm, SymState.setLocal] at hs1 ⊢
        rw [han_eq]; grind
      | anonHole u C =>
        simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hr hw hns₀
        cases hu : Ω_a.getAnon? u <;> simp [hu] at hr hw
        rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr; subst hw
        let Fa_b := fun w => if w = u then (Fa_a u).plugCtx C Fh' else Fa_a w
        have han_er : ∀ w vw, (Ω_a.anons.erase u)[w]? = some vw → valTerm (Fa_b w) vw = valTerm (Fa_a w) vw := by
          intro w vw hw'; rw [Std.ExtTreeMap.getElem?_erase] at hw'; split at hw'
          · cases hw'
          · rename_i hne'; have hnw : w ≠ u := fun he => hne' (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm)
            simp [Fa_b, hnw]
        have hs1 := cb_extTreeMap_insert_sum_eq Ω_a.anons hu (fun k w => valTerm (Fa_a k) w)
        have hplug_eq : anTerm Fa_b (Ω_a.setAnon u (C.plug v_n)) =
            anTerm Fa_a (Ω_a.setAnon u (C.plug v_n)) - valTerm (Fa_a u) (C.plug v_n) + valTerm ((Fa_a u).plugCtx C Fh') (C.plug v_n) := by
          have hp_new := cs_extTreeMap_insert_perm_cons_erase Ω_a.anons u (C.plug v_n)
          have hs_a := congrArg List.sum (hp_new.map fun p : LLBC.Unnamed × SymVal => valTerm (Fa_b p.1) p.2).perm_sum
          have hs_b := congrArg List.sum (hp_new.map fun p : LLBC.Unnamed × SymVal => valTerm (Fa_a p.1) p.2).perm_sum
          have her_eq : ((Ω_a.anons.erase u).toList.map fun p => valTerm (Fa_b p.1) p.2) =
              ((Ω_a.anons.erase u).toList.map fun p => valTerm (Fa_a p.1) p.2) :=
            List.map_congr_left fun p hp => han_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
          simp only [List.map_cons, List.sum_cons, Fa_b, ↓reduceIte, her_eq] at hs_a hs_b
          dsimp only [anTerm, SymState.setAnon]; grind
        have hsw := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys v_o v_n C (Fa_a u) Fh' hns₀
        have hloc_eq : (Ω_a.setAnon u (C.plug v_n)).locals = Ω_a.locals := rfl
        dsimp only [SymHole.ctx]; dsimp only [valTerm] at hplug_eq hs1; rw [hplug_eq]; dsimp only [locTerm, anTerm, SymState.setAnon] at hs1 ⊢
        rw [hloc_eq]; grind
    have hsb_diff : ∀ (C : SymValCtx) (m₁ m₂ : SymVal), C.insideLoanShr = false →
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug m₁) - valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug m₂) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₁ - valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₂ := by
      intro C m₁ m₂ hnsC; induction C with
      | hole => rfl
      | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hnsC
      | box _ ih | borrowMut _ _ ih =>
        simp only [SymValCtx.plug]
        first | rw [valSymBShrFracSum.eq_def (v := .box _), valSymBShrFracSum.eq_def (v := .box _)]
              | rw [valSymBShrFracSum.eq_def (v := .borrowMut _ _), valSymBShrFracSum.eq_def (v := .borrowMut _ _)]
        exact ih (by simpa [SymValCtx.insideLoanShr] using hnsC)
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        have hns' : _ := by simpa [SymValCtx.insideLoanShr] using hnsC
        have ih' := ih hns'
        have hlist : ∀ gs : List SymVal,
            valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (gs ++ _ :: post) -
            valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (gs ++ _ :: post) =
            valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys _ - valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys _ := fun gs => by
          induction gs with
          | nil =>
            simp only [List.nil_append]
            rw [valSymBShrFracSumList.eq_def (fs := _ :: post), valSymBShrFracSumList.eq_def (fs := _ :: post)]
            grind
          | cons g gs ihg =>
            simp only [List.cons_append]
            rw [valSymBShrFracSumList.eq_def (fs := g :: (gs ++ _ :: post)), valSymBShrFracSumList.eq_def (fs := g :: (gs ++ _ :: post))]
            grind
        simp only [SymValCtx.plug]
        first | rw [valSymBShrFracSum.eq_def (v := .tuple _), valSymBShrFracSum.eq_def (v := .tuple _)]
              | rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ _), valSymBShrFracSum.eq_def (v := .variant _ _ _ _)]
              | rw [valSymBShrFracSum.eq_def (v := .array _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
              | rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .slice _ _)]
        exact (hlist pre).trans ih'
    let F_l_hole := match h_loan with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    have hs1 := hstep_hole F_loc F_anon F_l_hole hloan hns_l hupd_l
    have hid_fl : (match h_loan with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_l_hole else F_loc y | .anonHole _ _ => F_loc) = F_loc := by
      cases h_loan <;> try rfl; funext y; by_cases hy : y = _ <;> simp [hy, F_l_hole, BorShrFracMap.plugCtx_atCtx_self]
    have hid_al : (match h_loan with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_l_hole else F_anon w) = F_anon := by
      cases h_loan <;> try rfl; funext w; by_cases hw : w = _ <;> simp [hw, F_l_hole, BorShrFracMap.plugCtx_atCtx_self]
    dsimp only at hs1; rw [hid_fl, hid_al] at hs1
    have hs2 := hstep_hole F_loc F_anon F_bor' hbor_mid hns_b hupd_b
    dsimp only at hs2
    have hsb1 := hsb_diff h_loan.ctx (.loanMut ℓ ty_loan) (.loanShr ℓ v) (by cases h_loan <;> exact hns_l)
    have hsb2 := hsb_diff h_bor.ctx (.borrowMut ℓ v_bor) (.borrowRes ℓ ty_bor) (by cases h_bor <;> exact hns_b)
    have h1 := hshift_shr_b ℓ_phys; rw [beq_false_of_ne hne.symm] at h1
    have h2 := hshift_sb ℓ_phys
    have habs_m' : Ω_mid.abs = Ω.abs := SymHole.write?_abs_eq hupd_l
    have habs'' : Ω'.abs = Ω.abs := (SymHole.write?_abs_eq hupd_b).trans habs_m'
    unfold stateShrFracSumPhys; dsimp only [locTerm, anTerm] at hs1 hs2
    rw [habs'']
    change _ + _ + _ + _ + _ + _ = _
    grind
  exact ⟨hphys_eq, hres_eq⟩

private theorem cs_ctxTargetTy?_of_ownValCtxShape
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} :
    ∀ {C : SymValCtx} {τ₀ : SymTy} {v₀ : LLBCVal} {τ_s : SymTy} {v_s : LLBCVal} {r : LLBCVal → LLBCVal},
      OwnValCtxShape env L S C τ₀ v₀ τ_s v_s r → C.insideLoanShr = false →
      csCtxTargetTy? env.krate C τ₀ = some τ_s
  | _, _, _, _, _, _, .hole, _ => rfl
  | _, _, _, _, _, _, @OwnValCtxShape.pattern _ _ _ _ C_p base pat _ _ _ _ hne_hole hne_lshr hsh, hns => by
    have hpat : csCtxTargetTy? env.krate C_p (.pattern base pat) = csCtxTargetTy? env.krate C_p base := by
      cases C_p <;> first | exact absurd rfl hne_hole | exact absurd rfl (hne_lshr _ _) | simp [csCtxTargetTy?, ovsStripPatternsCore]
    exact hpat ▸ cs_ctxTargetTy?_of_ownValCtxShape hsh hns
  | _, _, _, _, _, _, @OwnValCtxShape.tuple _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [csCtxTargetTy?, ovsStripPatternsCore, hget, Option.bind_some]
    exact cs_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, @OwnValCtxShape.struct _ _ _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ hstruct hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [csCtxTargetTy?, ovsStripPatternsCore, hstruct, hget, Option.bind_some]
    exact cs_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, @OwnValCtxShape.variant _ _ _ _ _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ henum hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [csCtxTargetTy?, ovsStripPatternsCore, beq_self_eq_true, ↓reduceIte, henum, hget, Option.bind_some]
    exact cs_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .array _ _ _ hsh, hns | _, _, _, _, _, _, .slice _ _ _ hsh, hns
  | _, _, _, _, _, _, .sliceArray _ _ _ hsh, hns | _, _, _, _, _, _, .box hsh, hns
  | _, _, _, _, _, _, .borrowMut _ hsh, hns => by
    simp only [csCtxTargetTy?, ovsStripPatternsCore]
    exact cs_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .loanShrUnpinned, hns => by simp [SymValCtx.insideLoanShr] at hns

private theorem cs_ctxTargetTy?_eq_cbCtxTargetTy? (krate : Crate) :
    ∀ C τ, csCtxTargetTy? krate C τ = cbCtxTargetTy? krate C τ
  | .hole, _ | .loanShr _ _, _ => rfl
  | .box C_i, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy? krate C_i]
  | .borrowMut _ C_i, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy? krate C_i]
  | .tuple pre C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy? krate C_i]
  | .variant tid vid disc pre C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy? krate C_i]
  | .array _ _ C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy? krate C_i]
  | .slice _ _ C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy? krate C_i]

private theorem cs_ownNoAddr_loanShr_false
    {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {τ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ t) (ℓ : LLBC.Loan) (u : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt (.loanShr ℓ u) ⊢@{IProp GF} ⌜False⌝ := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt (.loanShr ℓ u)
    exact h1.1.trans ih
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hf _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt (.loanShr ℓ u)
    iintro H; iapply ih; iapply (hf γt (.loanShr ℓ u)).1; rw [← h1]; iexact H
  | patternPoly _ _ _ _ _ _ _ hf _ _ ih =>
    exact (hf γt (.loanShr ℓ u)).1.trans ih
  | patternSym _ _ ih => exact ih
  | @hiResolved _ _ _ H rty _ _ _ hsz_hi hres_t hty hpt _ hna _ =>
    iintro Hn
    have H1 := (hna γt (.loanShr ℓ u)).1 $$ Hn
    exact (H.semInterp.ownNoAddr_iff γt (.loanShr ℓ u)).1.trans
      (by iintro %hf; exact False.elim hf) $$ H1
  | structTuple hres hrl htrs hgp _ _ _ _ _ _ _ _ _ _ _ | structAdt _ hres hrl htrs hgp _ _ _ _ _ _ _ _ _ _ _ _
  | enumAdt hres hrl htrs hgp _ _ _ _ _ _ _ _ _ _ _ | array hres hrl htrs hgp _ _ _ _ _ _ _ _ _
  | refMut hres hrl htrs hgp _ _ | box hres hrl htrs hgp _ _ | adtBox hres hrl htrs hgp _ _ _ _ _ _ _ _
  | refShr hres hrl htrs hgp _ _ | rawPtr hres hrl htrs hgp _ _ | fnPtr hres hrl htrs hgp _ _
  | never hres hrl htrs hgp _ | slice hres hrl htrs hgp _ _ | unsafeCell _ _ hres hrl htrs hgp _ _ _ _ _ _ _ =>
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
    conv => lhs; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    iintro %hf; exact False.elim hf

theorem cs_activateResBor_loan_update
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω_mid : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {h_loan : SymHole} {ℓ : LLBC.Loan} {ty_loan : SymTy} {v : SymVal}
    {e_in : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms}
    (he_root : e_in.ℓ_root = ℓ) (hsnap_eq : e_in.snap = v)
    (hL_eq : wit.L ℓ = e_in.ℓ_phys) (hS_ℓ : wit.S.get? (wit.L ℓ) = some e_in.pin)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hns_l : h_loan.insideLoanShr = false)
    (hupd_l : h_loan.write? Ω (.loanMut ℓ ty_loan) = some Ω_mid)
    (halign :
      boxDerefPtrPlacesInVal e_in.snap = [] ∧
      e_in.snap.hasLoans = false ∧
      (e_in.pin.ownsSnap = true → e_in.snap.hasBorrows = false) ∧
      (∀ {h : SymHole} {τ_sub : SymTy},
        h.read? Ω = some (.loanShr e_in.ℓ_root e_in.snap) →
        csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h = some τ_sub →
        e_in.τ_snap.eqUpToErasedRegions τ_sub = true) ∧
      (∀ {u : LLBC.Unnamed} {C : SymValCtx},
        wit.anonApp? u = none → (SymHole.anonHole u C).read? Ω = some (.loanShr e_in.ℓ_root e_in.snap) →
        e_in.snap.hasMutBorrow = false ∧ C.insideBorrowMut = false) ∧
      (∀ {s : LocalShrSidecarEntry T GF Eff pc sc.env γt}, s ∈ wit.localShrSide.entries → s.ℓ_root = e_in.ℓ_root →
        ∀ {τ_sub : SymTy} {t_sub : TyApp} (p? : Option MrPlace) (v' : LLBCVal),
          SymTyAppCompat sc.env τ_sub t_sub → e_in.τ_snap.eqUpToErasedRegions τ_sub = true →
          ShareRel v' s.pin.valLlbc →
          ((evalTyAppPreds sc.env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ⊢@{IProp GF}
            (match p? with
             | some p_w => ⌜p_w = s.place⌝ ∗ (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_w v'
             | none => (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownNoAddr γt v'))))
    (hno_u_l : ∀ C_o ℓ_s τ_r ρ inT,
      h_loan.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false)
    (hno_bs_l : cbNoBareSlice h_loan.ctx = true) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (∃ (llbcLoc_mid : LocalId → LLBCVal) (llbcAnon_mid : LLBC.Unnamed → LLBCVal),
          ⌜(∃ (x : LocalId) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
                (repl : LLBCVal → LLBCVal) (u : LLBCVal),
              h_loan = .localHole x C ∧
              CbReplShape (krate := sc.env.krate) C τ (wit.llbcLoc x) τ_sub v_sub repl ∧
              llbcLoc_mid = (fun y => if y = x then repl u else wit.llbcLoc y) ∧
              llbcAnon_mid = wit.llbcAnon) ∨
            (∃ (u_id : LLBC.Unnamed) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
                (repl : LLBCVal → LLBCVal) (u : LLBCVal),
              h_loan = .anonHole u_id C ∧
              wit.anonTy? u_id = some τ ∧
              CbReplShape (krate := sc.env.krate) C τ (wit.llbcAnon u_id) τ_sub v_sub repl ∧
              llbcLoc_mid = wit.llbcLoc ∧
              llbcAnon_mid = (fun w => if w = u_id then repl u else wit.llbcAnon w)) ∨
            (∃ (u_id : LLBC.Unnamed) (u_new : LLBCVal),
              h_loan = .anonHole u_id .hole ∧
              llbcLoc_mid = wit.llbcLoc ∧
              llbcAnon_mid = (fun w => if w = u_id then u_new else wit.llbcAnon w)) ∨
            (llbcLoc_mid = wit.llbcLoc ∧ llbcAnon_mid = wit.llbcAnon ∧
              ∀ u C_l, h_loan = .anonHole u C_l → wit.anonApp? u ≠ none)⌝ ∗
          (if e_in.pin.ownsSnap then iprop(emp) else
            ∃ τ_l : SymTy,
              ⌜e_in.τ_snap.eqUpToErasedRegions τ_l = true⌝ ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner
                v τ_l e_in.pin.valLlbc) ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid Ω_mid ∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon_mid Ω_mid ∗
          OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid Ω_mid) := by
  have hctx_pres_refl : ∀ C : SymValCtx,
      OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S := fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  iintro ⟨Hloc, Han, Hpoly⟩
  cases h_loan with
  | localHole x C =>
    have hx_dest : ∃ v_r, Ω.getLocal? x = some (.live v_r) ∧ v_r = C.plug (.loanShr ℓ v) ∧
        Ω_mid = Ω.setLocal x (.live (C.plug (.loanMut ℓ ty_loan))) := by
      simp only [SymHole.read?, SymHole.write?] at hloan hupd_l
      cases hx : Ω.getLocal? x <;> simp [hx] at hloan hupd_l
      rename_i sl; cases sl <;> simp at hloan hupd_l
      rw [SymValCtx.extract?_eq_some_iff] at hloan; subst hloan; exact ⟨_, rfl, rfl, hupd_l.symm⟩
    obtain ⟨v_r, hx, rfl, rfl⟩ := hx_dest
    have han_eq : (Ω.setLocal x (.live (C.plug (.loanMut ℓ ty_loan)))).anons = Ω.anons := rfl
    by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
    · cases hty : sc.localTy? x with
      | none =>
        iexfalso
        icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
          sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).mp $$ Hloc with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
          rcases hndg with h1' | h2'; exact h1' h1; rw [h2'] at h2; cases h2
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty]; iintro %hf; cases hf
      | some τ_x =>
        cases hpty : sc.localPty? x with
        | none =>
          iexfalso
          icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
            sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).mp $$ Hloc with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
            rcases hndg with h1' | h2'; exact h1' h1; rw [h2'] at h2; cases h2
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty, hpty]; iintro %hf; cases hf
        | some pty =>
          have hinfo := hwf_st.localInfo x τ_x hty
          have hpty_eq : hinfo.pty = pty := by
            have h1 := hinfo.hpty; rw [hpty] at h1; exact Option.some.inj h1
          have hcomp : SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty) := by
            rw [hwf_st.hκ, ← hpty_eq]; exact hinfo.hcompat
          unfold LUpd1 LUpd; iintro Hframe Hpool
          ihave Hacc := lupd_locals_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty hpty $$ Hloc Hframe Hpool
          imod Hacc with ⟨Hframe', Hpool', ⟨%id, %ba, %sz, %al, %rty, _, _, _, Hvp, Hclose⟩⟩
          unfold OwnValPlace at Hvp; icases Hvp with ⟨Hfrac, Hpl⟩
          icases (borrows_placed_hole_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
            wit.L wit.Γ wit.Γ_symB wit.S γt hns_l hcomp rfl
            (fun C_o ℓ_s τ_r ρ inT hC => hno_u_l C_o ℓ_s τ_r ρ inT hC τ_x) hno_bs_l) $$ [Hpl Hfrac] with
            ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, hsh⟩, Ht', Hfr_sub, Hw⟩
          have hτ_tgt : csCtxTargetTy? sc.env.krate C τ_x = some τ_sub :=
            (cs_ctxTargetTy?_eq_cbCtxTargetTy? sc.env.krate C τ_x).trans htgt_cb
          have hτ_eq : e_in.τ_snap.eqUpToErasedRegions τ_sub = true :=
            halign.2.2.2.1 (he_root ▸ hsnap_eq ▸ hloan) (by simp only [csHoleTargetTy?, hty, Option.bind_some, hτ_tgt])
          have Hfr_mut : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C)
              (.loanMut ℓ ty_loan) τ_sub (.loanMut (wit.L ℓ)) := by
            iapply (OwnValLoanFrac_loanMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C) ℓ ty_loan τ_sub _).mpr
            ipureintro; rfl
          have H_pair : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C) (.loanShr ℓ v) τ_sub v_sub ⊢@{IProp GF}
              ⌜v_sub = .loanShr (wit.L ℓ) e_in.pin.valLlbc⌝ ∗
              (if e_in.pin.ownsSnap then iprop(emp) else
                ∃ τ_l : SymTy, ⌜e_in.τ_snap.eqUpToErasedRegions τ_l = true⌝ ∗
                  OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C).atInner v τ_l e_in.pin.valLlbc) := by
            iintro Hfr; cases hos : e_in.pin.ownsSnap
            · icases (OwnValLoanFrac_loanShr_compound_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  ((wit.F_loc x).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with ⟨%hv_eq, Hin⟩
              isplitr; · ipureintro; exact hv_eq
              iexists τ_sub; isplitr; · { ipureintro; exact hτ_eq }; exact Hin
            · icases (OwnValLoanFrac_loanShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  ((wit.F_loc x).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with %hv_eq
              isplitr; · ipureintro; exact hv_eq
              itrivial
          icases H_pair $$ Hfr_sub with ⟨%hv_sub, Hsn_out⟩
          subst hv_sub
          ihave Ht'_mut := evalTyAppPreds_ownPlace_loanShr_to_loanMut sc.env.hκ.toInstCtx t' γt p' (wit.L ℓ) e_in.pin.valLlbc $$ Ht'
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_loc x).atCtx C) %(.loanMut ℓ ty_loan) %(.loanMut (wit.L ℓ))
            %(hctx_pres_refl C) Ht'_mut Hfr_mut with ⟨Hpl_out, Hfr_out⟩
          rw [BorShrFracMap.plugCtx_atCtx_self] at Hfr_out
          have Hvp' : OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id ba)
              (C.plug (.loanMut ℓ ty_loan)) τ_x pty (repl (.loanMut (wit.L ℓ))) := by
            unfold OwnValPlace; iframe Hfr_out Hpl_out
          ihave Hloc_upd := Hclose $$ %(C.plug (.loanMut ℓ ty_loan)) %(repl (.loanMut (wit.L ℓ))) %⊤ %(↑unsyncN) Hvp' Hframe' Hpool'
          imod Hloc_upd with ⟨Hframe'', Hpool'', Hloc'⟩
          let llbcLoc_mid : LocalId → LLBCVal := fun y => if y = x then repl (.loanMut (wit.L ℓ)) else wit.llbcLoc y
          imodintro; iframe Hframe'' Hpool''
          iexists llbcLoc_mid, wit.llbcAnon
          isplitr
          · ipureintro
            by_cases hbm : cbHasBorrowMutSlice C = true
            · refine Or.inr (Or.inr (Or.inr ⟨funext fun y => ?_, rfl, fun _ _ h => by cases h⟩))
              by_cases hy : y = x
              · subst hy; simp [llbcLoc_mid, hsh.2 hbm (.loanMut (wit.L ℓ))]
              · simp [llbcLoc_mid, hy]
            · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
              exact Or.inl ⟨x, C, τ_x, τ_sub, .loanShr (wit.L ℓ) e_in.pin.valLlbc, repl, .loanMut (wit.L ℓ),
                rfl, CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) hns_l, rfl, rfl⟩
          isplitl [Hsn_out]; · exact Hsn_out
          isplitl [Hloc']; · exact Hloc'
          isplitl [Han]; · rw [OwnAnonSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon han_eq]; exact Han
          · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon han_eq]; exact Hpoly
    | _ =>
      exfalso
      rcases hwf_st.hdropGuard 1 with h1 | hnone
      · have hx1 : x = 1 := Classical.byContradiction fun hne => hndg (Or.inl hne)
        exact h1 hx1
      · exact hndg (Or.inr hnone)
  | anonHole u C =>
    have hu_dest : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.loanShr ℓ v) ∧
        Ω_mid = Ω.setAnon u (C.plug (.loanMut ℓ ty_loan)) := by
      simp only [SymHole.read?, SymHole.write?] at hloan hupd_l
      cases hu : Ω.getAnon? u <;> simp [hu] at hloan hupd_l
      rw [SymValCtx.extract?_eq_some_iff] at hloan; subst hloan; exact ⟨_, rfl, rfl, hupd_l.symm⟩
    obtain ⟨v_r, hu, rfl, rfl⟩ := hu_dest
    have hloc_eq : (Ω.setAnon u (C.plug (.loanMut ℓ ty_loan))).locals = Ω.locals := rfl
    unfold LUpd1 LUpd; iintro Hframe Hpool; imodintro; iframe Hframe Hpool
    icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).mp $$ Han with
      ⟨Hu_fr, Hclose_an⟩
    unfold OwnAnonSlot
    cases hτ : wit.anonTy? u with
    | none => iexfalso; iexact Hu_fr
    | some τ_u =>
      cases ha : wit.anonApp? u with
      | none =>
        have hnb_C := (halign.2.2.2.2.1 ha (he_root ▸ hsnap_eq ▸ hloan)).2
        icases (borrows_ownValLoanFrac_hole_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hnb_C hns_l rfl) $$ Hu_fr with
          ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
        have hτ_tgt : csCtxTargetTy? sc.env.krate C τ_u = some τ_sub :=
          cs_ctxTargetTy?_of_ownValCtxShape hsh hns_l
        have hτ_eq : e_in.τ_snap.eqUpToErasedRegions τ_sub = true :=
          halign.2.2.2.1 (he_root ▸ hsnap_eq ▸ hloan) (by simp only [csHoleTargetTy?, hτ, Option.bind_some, hτ_tgt])
        have Hfr_mut : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C)
            (.loanMut ℓ ty_loan) τ_sub (.loanMut (wit.L ℓ)) := by
          iapply (OwnValLoanFrac_loanMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) ℓ ty_loan τ_sub _).mpr
          ipureintro; rfl
        have H_pair : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) (.loanShr ℓ v) τ_sub v_sub ⊢@{IProp GF}
            ⌜v_sub = .loanShr (wit.L ℓ) e_in.pin.valLlbc⌝ ∗
            (if e_in.pin.ownsSnap then iprop(emp) else
              ∃ τ_l : SymTy, ⌜e_in.τ_snap.eqUpToErasedRegions τ_l = true⌝ ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C).atInner v τ_l e_in.pin.valLlbc) := by
          iintro Hfr; cases hos : e_in.pin.ownsSnap
          · icases (OwnValLoanFrac_loanShr_compound_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                ((wit.F_anon u).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with ⟨%hv_eq, Hin⟩
            isplitr; · ipureintro; exact hv_eq
            iexists τ_sub; isplitr; · { ipureintro; exact hτ_eq }; exact Hin
          · icases (OwnValLoanFrac_loanShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                ((wit.F_anon u).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with %hv_eq
            isplitr; · ipureintro; exact hv_eq
            itrivial
        icases H_pair $$ Hsub with ⟨%hv_sub, Hsn_out⟩
        subst hv_sub
        have Hfr_out := Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u).atCtx C) %(.loanMut ℓ ty_loan) %(.loanMut (wit.L ℓ))
          %(hctx_pres_refl C) Hfr_mut
        rw [BorShrFracMap.plugCtx_atCtx_self] at Hfr_out
        let llbcAnon_mid : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl (.loanMut (wit.L ℓ)) else wit.llbcAnon w
        have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon_mid
            (Ω.setAnon u (C.plug (.loanMut ℓ ty_loan))) := by
          iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.F_anon
            wit.llbcAnon llbcAnon_mid Ω hu (fun _ _ => rfl) (fun w hw => by dsimp only [llbcAnon_mid]; simp [hw]))
          isplitl [Han]; · exact Han
          unfold OwnAnonSlot; rw [hτ]; dsimp only [llbcAnon_mid]; simp only [↓reduceIte]; exact Hfr_out
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).mp $$ Hpoly with ⟨_, Hclose_poly⟩
        have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid
            (Ω.setAnon u (C.plug (.loanMut ℓ ty_loan))) := by
          iapply (Hclose_poly $$ %(C.plug (.loanMut ℓ ty_loan)) %(repl (.loanMut (wit.L ℓ))))
          rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt _ hτ ha]; itrivial
        iexists wit.llbcLoc, llbcAnon_mid
        isplitr
        · ipureintro; exact Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, .loanShr (wit.L ℓ) e_in.pin.valLlbc, repl, .loanMut (wit.L ℓ),
            rfl, hτ, CbReplShape.of_ownValCtxShape hsh hns_l, rfl, rfl⟩)
        isplitl [Hsn_out]; · exact Hsn_out
        isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc hloc_eq]; exact Hloc
        isplitl [Han']; · exact Han'
        · exact Hpoly'
      | some t_u =>
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).mp $$ Hpoly with ⟨Hu_pl, Hclose_poly⟩
        rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ ha] at Hu_pl
        icases Hu_pl with ⟨%hcomp_u, Hna⟩
        have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
            (C.plug (.loanShr ℓ v)) τ_u (wit.llbcAnon u) ⊢@{IProp GF}
            ⌜wit.llbcAnon u ≠ .bot⌝ ∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (C.plug (.loanShr ℓ v)) τ_u (wit.llbcAnon u) := by
          by_cases h1 : wit.llbcAnon u = .bot
          · iintro Hfr; iexfalso; rw [h1] at Hfr
            cases C with
            | hole =>
              unfold OwnValLoanFrac at Hfr; rw [ownValLoanFracCore.eq_def] at Hfr
              dsimp only at Hfr; cases wit.S.get? (wit.L ℓ) with
              | none => irevert Hfr; iintro ⟨%_, %hf, _⟩; cases hf
              | some e_s =>
                dsimp only at Hfr; cases e_s.ownsSnap <;> simp only [↓reduceIte] at Hfr
                · irevert Hfr; iintro ⟨%hf, _⟩; cases hf
                · irevert Hfr; iintro %hf; cases hf
            | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns_l
            | _ =>
              unfold OwnValLoanFrac at Hfr; revert Hfr
              induction τ_u with
              | pattern _ _ ih =>
                have hnot : ∀ t ℓ' σ' sn', _ := fun t ℓ' σ' sn' => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
                exact (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ .bot hnot).1.trans ih
              | _ => rw [ownValLoanFracCore.eq_def]; dsimp only; repeat (first | split | (iintro %hf; exact False.elim hf)); try (iintro ⟨%_, %_, %_, %hf, _⟩; cases hf)
          · iintro Hfr; isplitr; · { ipureintro; exact h1 }; exact Hfr
        icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
        irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
        icases (borrows_anon_modeB_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
          wit.L wit.Γ wit.Γ_symB wit.S γt hns_l hcomp_u rfl
          (fun C_o ℓ_s τ_r ρ inT hC => hno_u_l C_o ℓ_s τ_r ρ inT hC τ_u) hno_bs_l) $$ [Hna Hu_fr] with
          ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, _, hsh⟩, Hown_p?, Hfr_sub, Hw⟩
        · iframe Hna Hu_fr
        cases p? with
        | none =>
          have H_pair : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) (.loanShr ℓ v) τ_sub v_sub ⊢@{IProp GF}
              ⌜v_sub = .loanShr (wit.L ℓ) e_in.pin.valLlbc⌝ := by
            iintro Hfr; cases hos : e_in.pin.ownsSnap
            · icases (OwnValLoanFrac_loanShr_compound_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  ((wit.F_anon u).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with ⟨%hv_eq, _⟩
              ipureintro; exact hv_eq
            · exact (OwnValLoanFrac_loanShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                ((wit.F_anon u).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).1 $$ Hfr
          icases H_pair $$ Hfr_sub with %hv_sub
          subst hv_sub; dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p?
          iexfalso; iapply (cs_ownNoAddr_loanShr_false hcomp' (wit.L ℓ) e_in.pin.valLlbc); iexact Hown_p?
        | some p' =>
          dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p?
          have hτ_tgt : csCtxTargetTy? sc.env.krate C τ_u = some τ_sub :=
            (cs_ctxTargetTy?_eq_cbCtxTargetTy? sc.env.krate C τ_u).trans htgt_cb
          have hτ_eq : e_in.τ_snap.eqUpToErasedRegions τ_sub = true :=
            halign.2.2.2.1 (he_root ▸ hsnap_eq ▸ hloan) (by simp only [csHoleTargetTy?, hτ, Option.bind_some, hτ_tgt])
          have Hfr_mut : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C)
              (.loanMut ℓ ty_loan) τ_sub (.loanMut (wit.L ℓ)) := by
            iapply (OwnValLoanFrac_loanMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) ℓ ty_loan τ_sub _).mpr
            ipureintro; rfl
          have H_pair : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) (.loanShr ℓ v) τ_sub v_sub ⊢@{IProp GF}
              ⌜v_sub = .loanShr (wit.L ℓ) e_in.pin.valLlbc⌝ ∗
              (if e_in.pin.ownsSnap then iprop(emp) else
                ∃ τ_l : SymTy, ⌜e_in.τ_snap.eqUpToErasedRegions τ_l = true⌝ ∗
                  OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C).atInner v τ_l e_in.pin.valLlbc) := by
            iintro Hfr; cases hos : e_in.pin.ownsSnap
            · icases (OwnValLoanFrac_loanShr_compound_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  ((wit.F_anon u).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with ⟨%hv_eq, Hin⟩
              isplitr; · ipureintro; exact hv_eq
              iexists τ_sub; isplitr; · { ipureintro; exact hτ_eq }; exact Hin
            · icases (OwnValLoanFrac_loanShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  ((wit.F_anon u).atCtx C) ℓ v τ_sub v_sub hS_ℓ hos).mp $$ Hfr with %hv_eq
              isplitr; · ipureintro; exact hv_eq
              itrivial
          icases H_pair $$ Hfr_sub with ⟨%hv_sub, Hsn_out⟩
          subst hv_sub
          ihave Ht'_mut := evalTyAppPreds_ownPlace_loanShr_to_loanMut sc.env.hκ.toInstCtx t' γt p' (wit.L ℓ) e_in.pin.valLlbc $$ Hown_p?
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u).atCtx C) %(.loanMut ℓ ty_loan) %(.loanMut (wit.L ℓ))
            %(hctx_pres_refl C) Ht'_mut Hfr_mut with ⟨Hna_out, Hfr_out⟩
          rw [BorShrFracMap.plugCtx_atCtx_self] at Hfr_out
          let llbcAnon_mid : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl (.loanMut (wit.L ℓ)) else wit.llbcAnon w
          have hnbot' : repl (.loanMut (wit.L ℓ)) ≠ .bot := by
            by_cases hbm : cbHasBorrowMutSlice C = true
            · rw [hsh.2 hbm]; exact hnbot
            · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
              have hrec : ∀ {C₀ : SymValCtx} {τ₀ τ_s : SymTy} {v₀ v_s : LLBCVal} {r₀ : LLBCVal → LLBCVal},
                  OwnValCtxShape sc.env wit.L wit.S C₀ τ₀ v₀ τ_s v_s r₀ → r₀ (.loanMut (wit.L ℓ)) ≠ .bot := by
                intro C₀ τ₀ τ_s v₀ v_s r₀ hs
                induction hs with
                | hole => intro h; cases h
                | pattern _ _ _ ih => exact ih
                | tuple | struct | variant | array | slice | box | borrowMut | loanShrUnpinned => exact fun h => by cases h
              exact hrec (hsh.1 hbm_f)
          have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon_mid
              (Ω.setAnon u (C.plug (.loanMut ℓ ty_loan))) := by
            iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.F_anon
              wit.llbcAnon llbcAnon_mid Ω hu (fun _ _ => rfl) (fun w hw => by dsimp only [llbcAnon_mid]; simp [hw]))
            isplitl [Han]; · exact Han
            unfold OwnAnonSlot; rw [hτ]; dsimp only [llbcAnon_mid]; simp only [↓reduceIte]; exact Hfr_out
          have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid
              (Ω.setAnon u (C.plug (.loanMut ℓ ty_loan))) := by
            iapply (Hclose_poly $$ %(C.plug (.loanMut ℓ ty_loan)) %(repl (.loanMut (wit.L ℓ))))
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon_mid hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon_mid, ↓reduceIte]
            rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot']; exact Hna_out
          iexists wit.llbcLoc, llbcAnon_mid
          isplitr
          · ipureintro
            by_cases hbm : cbHasBorrowMutSlice C = true
            · refine Or.inr (Or.inr (Or.inr ⟨rfl, funext fun w => ?_, fun u₀ C₀ h_eq => by injection h_eq with rfl _; simp [ha]⟩))
              by_cases hw : w = u
              · subst hw; simp [llbcAnon_mid, hsh.2 hbm (.loanMut (wit.L ℓ))]
              · simp [llbcAnon_mid, hw]
            · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
              exact Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, .loanShr (wit.L ℓ) e_in.pin.valLlbc, repl, .loanMut (wit.L ℓ),
                rfl, hτ, CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) hns_l, rfl, rfl⟩)
          isplitl [Hsn_out]; · exact Hsn_out
          isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc hloc_eq]; exact Hloc
          isplitl [Han']; · exact Han'
          · exact Hpoly'

theorem cs_activateResBor_anonMut_upd
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) {Ω Ω_mid Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    {h_bor h_loan : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    {e_in : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v)) (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hns_l : h_loan.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hnb_b : h_bor.insideBorrowMut = false)
    (hupd_l : h_loan.write? Ω (.loanMut ℓ ty_loan) = some Ω_mid)
    (hupd_b : h_bor.write? Ω_mid (.borrowMut ℓ v_bor) = some Ω')
    (hbor_mid : h_bor.read? Ω_mid = some (.borrowRes ℓ ty_bor))
    (hloc_ne : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y)
    (han_ne : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w)
    (hev_congr : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals w τ_in a_in)
    (hanon_mA_loan : ∀ u C, h_loan = .anonHole u C → wit.anonApp? u = none →
      v.hasMutBorrow = false ∧ C.insideBorrowMut = false)
    (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_ne : ∀ w, (∀ C_b, h_bor ≠ .anonHole w C_b) → (∀ C_l, h_loan ≠ .anonHole w C_l) → llbcAnon' w = wit.llbcAnon w)
    (hloan_slot : ∀ u C τ_u, h_loan = .anonHole u C → wit.anonTy? u = some τ_u → wit.anonApp? u = none →
      ∃ τ_sub v_sub repl,
        CbReplShape (krate := sc.env.krate) C τ_u (wit.llbcAnon u) τ_sub v_sub repl ∧
        llbcAnon' u = repl (.loanMut (wit.L ℓ)))
    (hbor_slot : ∀ u C τ_u, h_bor = .anonHole u C → wit.anonTy? u = some τ_u → wit.anonApp? u = none →
      P_ctx -∗
      AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin (C.plug (.borrowRes ℓ ty_bor)) τ_u (wit.llbcAnon u) -∗
        (e_in.ℓ_phys ↦addr e_in.place) -∗
        AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig Ω' env_exec wit.placePin (C.plug (.borrowMut ℓ v_bor)) τ_u (llbcAnon' u))
    (P_ctx : IProp GF := iprop(emp))
    (hP_emp : (∀ u C τ_u, h_bor = .anonHole u C → wit.anonApp? u = none → wit.anonTy? u = some τ_u → Ω'.getAnon? u = none) →
      P_ctx ⊢@{IProp GF} emp) :
    P_ctx -∗
    (e_in.ℓ_phys ↦addr e_in.place) -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' := by
  have han_m_eq : Ω_mid.anons = Ω.anons ∨ ∃ u_l C_l v_rl, h_loan = .anonHole u_l C_l ∧
      Ω.getAnon? u_l = some v_rl ∧ v_rl = C_l.plug (.loanShr ℓ v) ∧ Ω_mid = Ω.setAnon u_l (C_l.plug (.loanMut ℓ ty_loan)) := by
    cases h_loan with
    | localHole _ _ => exact Or.inl (SymHole.write?_anons_eq hupd_l)
    | anonHole u_l C_l =>
      simp only [SymHole.read?, SymHole.write?] at hloan hupd_l
      cases hu : Ω.getAnon? u_l <;> simp [hu] at hloan hupd_l
      rw [SymValCtx.extract?_eq_some_iff] at hloan; subst hloan
      exact Or.inr ⟨u_l, C_l, _, rfl, hu, rfl, hupd_l.symm⟩
  let isBor (u : LLBC.Unnamed) : Prop :=
    ∃ C_b τ_u, h_bor = .anonHole u C_b ∧ wit.anonApp? u = none ∧ wit.anonTy? u = some τ_u
  have hslot_step : ∀ {p : LLBC.Unnamed × SymVal} (P_slot : IProp GF),
      (¬ isBor p.1 → P_slot ⊢@{IProp GF} emp) →
      Ω'.getAnon? p.1 = some p.2 →
      P_slot -∗
      (e_in.ℓ_phys ↦addr e_in.place) -∗
      (match Ω.getAnon? p.1 with
       | some v₀ => AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
           sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon p.1 v₀
       | none => emp) -∗
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' p.1 p.2 := by
    intro ⟨u, vu⟩ P_slot hP_un hu
    iintro HP #Haddr Hu
    rcases (by
      -- Check if `u` is untouched, `h_bor`'s anon hole, or `h_loan`'s anon hole:
      by_cases hb : ∃ C_b, h_bor = .anonHole u C_b
      · obtain ⟨C_b, rfl⟩ := hb
        have hu_l : ∀ C_l, h_loan ≠ .anonHole u C_l := fun C_l h => han_ne u u C_b C_l rfl h rfl
        have hu_orig : Ω.getAnon? u = some (C_b.plug (.borrowRes ℓ ty_bor)) := by
          simp only [SymHole.read?] at hbor; cases hg : Ω.getAnon? u <;> simp [hg] at hbor
          rw [SymValCtx.extract?_eq_some_iff] at hbor; rw [← hbor]; exact hg
        have hu_mid : Ω_mid.getAnon? u = some (C_b.plug (.borrowRes ℓ ty_bor)) := by
          rcases han_m_eq with hm | ⟨u_l, C_l, _, hl, _, _, rfl⟩
          · simpa [SymState.getAnon?, hm] using hu_orig
          · have hne : u ≠ u_l := fun h => hu_l C_l (h ▸ hl)
            simpa [SymState.getAnon?_setAnon_ne Ω _ hne.symm] using hu_orig
        simp only [SymHole.write?, hu_mid, SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte] at hupd_b
        rw [← hupd_b, SymState.getAnon?_setAnon_self] at hu; injection hu with hvu
        exact Or.inl ⟨C_b, rfl, hu_orig, hvu.symm⟩
      · by_cases hl : ∃ C_l, h_loan = .anonHole u C_l
        · obtain ⟨C_l, rfl⟩ := hl
          have hu_orig : Ω.getAnon? u = some (C_l.plug (.loanShr ℓ v)) := by
            simp only [SymHole.read?] at hloan; cases hg : Ω.getAnon? u <;> simp [hg] at hloan
            rw [SymValCtx.extract?_eq_some_iff] at hloan; rw [← hloan]; exact hg
          rcases han_m_eq with hm | ⟨u_l, C_l', _, hl', hg, hvr, rfl⟩
          · exfalso; cases h_loan <;> contradiction
          · injection hl' with rfl rfl
            have hvu : vu = C_l.plug (.loanMut ℓ ty_loan) := by
              cases h_bor with
              | localHole _ _ =>
                have han' := SymHole.write?_anons_eq hupd_b
                rw [SymState.getAnon?, han', ← SymState.getAnon?, SymState.getAnon?_setAnon_self] at hu
                injection hu with h; exact h.symm
              | anonHole u_b C_b =>
                have hne : u ≠ u_b := fun h => hb ⟨C_b, h ▸ rfl⟩
                simp only [SymHole.write?] at hupd_b
                cases hg_b : Ω_mid.getAnon? u_b <;> simp [hg_b] at hupd_b
                rw [← hupd_b, SymState.getAnon?_setAnon_ne Ω_mid _ hne.symm, SymState.getAnon?_setAnon_self] at hu
                injection hu with h; exact h.symm
            exact Or.inr (Or.inl ⟨C_l, rfl, hu_orig, hvu⟩)
        · have hu_orig : Ω.getAnon? u = some vu := by
            have hu_mid : Ω_mid.getAnon? u = some vu := by
              cases h_bor with
              | localHole _ _ => rwa [SymState.getAnon?, SymHole.write?_anons_eq hupd_b] at hu
              | anonHole u_b C_b =>
                have hne : u ≠ u_b := fun h => hb ⟨C_b, h ▸ rfl⟩
                simp only [SymHole.write?] at hupd_b; cases hg_b : Ω_mid.getAnon? u_b <;> simp [hg_b] at hupd_b
                rwa [← hupd_b, SymState.getAnon?_setAnon_ne Ω_mid _ hne.symm] at hu
            rcases han_m_eq with hm | ⟨u_l, C_l, _, hle, _, _, rfl⟩
            · rwa [← SymState.getAnon?, ← hm]
            · have hne : u ≠ u_l := fun h => hl ⟨C_l, h ▸ hle⟩
              rwa [SymState.getAnon?_setAnon_ne Ω _ hne.symm] at hu_mid
          exact Or.inr (Or.inr ⟨hb, hl, hu_orig⟩) :
        (∃ C_b, h_bor = .anonHole u C_b ∧ Ω.getAnon? u = some (C_b.plug (.borrowRes ℓ ty_bor)) ∧ vu = C_b.plug (.borrowMut ℓ v_bor)) ∨
        (∃ C_l, h_loan = .anonHole u C_l ∧ Ω.getAnon? u = some (C_l.plug (.loanShr ℓ v)) ∧ vu = C_l.plug (.loanMut ℓ ty_loan)) ∨
        ((∀ C_b, h_bor ≠ .anonHole u C_b) ∧ (∀ C_l, h_loan ≠ .anonHole u C_l) ∧ Ω.getAnon? u = some vu)) with
      ⟨C_b, rfl, hu_orig, rfl⟩ | ⟨C_l, rfl, hu_orig, rfl⟩ | ⟨hb_ne, hl_ne, hu_orig⟩
    · rw [hu_orig]; unfold AnonMutSlot
      cases hτ : wit.anonTy? u with
      | none =>
        ihave _ := hP_un (fun ⟨_, τ_u, _, _, hτ'⟩ => by rw [hτ] at hτ'; cases hτ') $$ HP
        itrivial
      | some τ_u =>
        cases ha : wit.anonApp? u with
        | some _ =>
          ihave _ := hP_un (fun ⟨_, _, _, ha', _⟩ => by rw [ha] at ha'; cases ha') $$ HP
          itrivial
        | none =>
          iapply hbor_slot u C_b τ_u rfl hτ ha $$ HP Hu Haddr
    · rw [hu_orig]; unfold AnonMutSlot
      have hnot_b : ¬ isBor u := fun ⟨C_b, _, hb, _, _⟩ => by
        subst hb; exact han_ne u u C_b C_l rfl rfl rfl
      ihave _ := hP_un hnot_b $$ HP
      cases hτ : wit.anonTy? u with | none => itrivial | some τ_u =>
        cases ha : wit.anonApp? u with | some _ => itrivial | none =>
          obtain ⟨hnom_v, hnb_C⟩ := hanon_mA_loan u C_l rfl ha
          obtain ⟨τ_sub, v_sub, repl, hsh, hll_eq⟩ := hloan_slot u C_l τ_u rfl hτ ha
          rw [hll_eq]
          have hbr_new : ∀ ℓ₀, (C_l.plug (.loanMut ℓ ty_loan)).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
            Or.inr (Or.inl ⟨u, C_l.plug (.loanMut ℓ ty_loan), hu, hc⟩)
          iapply (cs_anonValMutPayloads_plug_write sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig env_exec wit.placePin hev_congr (.loanMut (wit.L ℓ)) hnb_C hbr_new hsh
            iprop(emp) (by
              rw [cs_anonValMutPayloads_noMutBorrow_emp sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                sc.opaqueAdts sc.sglobSig Ω' env_exec wit.placePin (.loanMut ℓ ty_loan) (by simp [SymVal.hasMutBorrow]) τ_sub (.loanMut (wit.L ℓ)),
                cs_anonValMutPayloads_noMutBorrow_emp sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin (.loanShr ℓ v) (by simp [SymVal.hasMutBorrow, hnom_v]) τ_sub v_sub]
              iintro _; itrivial))
          isplitr; · itrivial
          · iapply Hu
    · rw [hu_orig, hll_ne u hb_ne hl_ne]; unfold AnonMutSlot
      have hnot_b : ¬ isBor u := fun ⟨C_b, _, hb, _, _⟩ => hb_ne C_b hb
      ihave _ := hP_un hnot_b $$ HP
      cases wit.anonTy? u with | none => itrivial | some τ_u =>
        cases wit.anonApp? u with | some _ => itrivial | none =>
          iapply (AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig τ_u (wit.llbcAnon u)
            (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
            (fun w τ' a' _ hsub hev => hev_congr w τ' a' (fun ℓ₀ hc =>
              Or.inr (Or.inl ⟨u, vu, hu, SubSymVal.containsBorrowShrRes hsub hc⟩)) hev)
            (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
          exact Hu
  -- Assemble `[∗list] p ∈ Ω'.anons.toList, AnonMutSlot ...` from `Ω.anons.toList` by partitioning keys:
  -- Every `p ∈ Ω'.anons.toList` maps back to a distinct key in `Ω.anons.toList` (since `(Ω'.anons.toList.map Prod.fst).Nodup` and `Ω.getAnon? p.1` is `some`)!
  iintro HP #Haddr Han
  unfold AnonMutPayloads
  have hkeys : ∀ k, (Ω'.anons[k]?.isSome = true → Ω.anons[k]?.isSome = true) := by
    intro k hk; obtain ⟨vk, hvk⟩ := Option.isSome_iff_exists.mp hk
    have hvk' : Ω'.getAnon? k = some vk := hvk
    by_cases hb : ∃ C_b, h_bor = .anonHole k C_b
    · obtain ⟨C_b, rfl⟩ := hb; simp only [SymHole.read?] at hbor
      cases hg : Ω.getAnon? k <;> simp [hg] at hbor; exact Option.isSome_iff_exists.mpr ⟨_, hg⟩
    · by_cases hl : ∃ C_l, h_loan = .anonHole k C_l
      · obtain ⟨C_l, rfl⟩ := hl; simp only [SymHole.read?] at hloan
        cases hg : Ω.getAnon? k <;> simp [hg] at hloan; exact Option.isSome_iff_exists.mpr ⟨_, hg⟩
      · have h1 : Ω_mid.getAnon? k = some vk := by
          cases h_bor with
          | localHole _ _ => rwa [SymState.getAnon?, SymHole.write?_anons_eq hupd_b] at hvk'
          | anonHole u_b C_b =>
            have hne : k ≠ u_b := fun h => hb ⟨C_b, h ▸ rfl⟩
            simp only [SymHole.write?] at hupd_b; cases hg_b : Ω_mid.getAnon? u_b <;> simp [hg_b] at hupd_b
            rwa [← hupd_b, SymState.getAnon?_setAnon_ne Ω_mid _ hne.symm] at hvk'
        have h0 : Ω.getAnon? k = some vk := by
          rcases han_m_eq with hm | ⟨u_l, C_l, _, hle, _, _, rfl⟩
          · rwa [← SymState.getAnon?, ← hm]
          · have hne : k ≠ u_l := fun h => hl ⟨C_l, h ▸ hle⟩
            rwa [SymState.getAnon?_setAnon_ne Ω _ hne.symm] at h1
        exact Option.isSome_iff_exists.mpr ⟨_, h0⟩
  -- Induction on `Ω'.anons.toList` keeping the remaining `Ω.anons` pieces via `ExtTreeMap` permutations:
  have hmem_map_orig : ∀ (l' : List (LLBC.Unnamed × SymVal)) (m_orig : Std.ExtTreeMap LLBC.Unnamed SymVal compare),
      (l'.map Prod.fst).Nodup →
      (∀ p ∈ l', (m_orig[p.1]?.isSome = true)) →
      ([∗list] p ∈ m_orig.toList, AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon p.1 p.2) ⊢@{IProp GF}
      [∗list] p ∈ l', match m_orig[p.1]? with
        | some v₀ => AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon p.1 v₀
        | none => emp := by
    intro l'; induction l' with
    | nil => intro _ _ _; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons p l' ih =>
      intro m_orig hnd hl'
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp (hl' p (.head _))
      have hperm := cntExtTreeMap_erase_cons_perm m_orig p.1 hvp
      iintro Hm
      icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1 $$ Hm with Hm'
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hm' with ⟨Hp, Hm_er⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hp]; · rw [hvp]; exact Hp
      · have hih := ih (m_orig.erase p.1) hnd.2 (fun q hq => by
          have hne : q.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hq)
          rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, hne.symm]; exact hl' q (.tail _ hq)) $$ Hm_er
        iapply (BigSepL.bigSepL_mono (fun {_} {q} hqm => ?_)) $$ hih
        have hne : q.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem (List.mem_of_getElem? hqm))
        rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, hne.symm]; exact .rfl
  ihave Hl' := hmem_map_orig Ω'.anons.toList Ω.anons
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (cntExtTreeMap_toList_pairwise_ne _)))
    (fun p hp => hkeys p.1 (Option.isSome_iff_exists.mpr ⟨p.2, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp⟩)) $$ Han
  have hlist_upd : ∀ (l : List (LLBC.Unnamed × SymVal)),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, Ω'.getAnon? p.1 = some p.2) →
      ((∀ p ∈ l, ¬ isBor p.1) → P_ctx ⊢@{IProp GF} emp) →
      P_ctx -∗
      ([∗list] p ∈ l, match Ω.getAnon? p.1 with
        | some v₀ => AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon p.1 v₀
        | none => emp) -∗
      ([∗list] p ∈ l, AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' p.1 p.2) := by
    intro l; induction l with
    | nil =>
      intro _ _ hP0; iintro HP Hl
      ihave _ := hP0 (fun _ hp => by cases hp) $$ HP
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons p ps ih =>
      intro hnd hgp hP_tail; rw [List.map_cons, List.nodup_cons] at hnd
      iintro HP Hl
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hl with ⟨Hp, Hps⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      by_cases hbp : isBor p.1
      · isplitl [HP Hp]
        · exact hslot_step P_ctx (fun hno => absurd hbp hno) (hgp p (.head _)) $$ HP Haddr Hp
        · refine (ih hnd.2 (fun q hq => hgp q (.tail _ hq)) (fun _ => .rfl)) $$ [Hps]
          · itrivial
          · exact Hps
      · isplitl [Hp]
        · refine (hslot_step iprop(emp) (fun _ => .rfl) (hgp p (.head _))) $$ [Hp]
          · itrivial
          · exact Haddr
          · exact Hp
        · exact ih hnd.2 (fun q hq => hgp q (.tail _ hq))
            (fun hno => hP_tail fun q hq => (List.mem_cons.mp hq).elim (fun rfl => hbp) (hno q)) $$ HP Hps
  exact hlist_upd Ω'.anons.toList
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (cntExtTreeMap_toList_pairwise_ne _)))
    (fun p hp => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
    (fun hnone => hP_emp fun u C τ_u hb ha hτ => by
      cases hu : Ω'.getAnon? u with
      | none => rfl
      | some vu =>
        exact False.elim (hnone (u, vu) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hu) ⟨C, τ_u, hb, ha, hτ⟩))
    $$ HP Hl'

theorem cs_valSymBShrFracSum_plug_split
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (m : SymVal) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug m) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug (.bot .never)) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p m
  | .hole, _ => by rw [SymValCtx.plug, SymValCtx.plug, valSymBShrFracSum.eq_def (v := .bot .never), Rat.zero_add]
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, hns | .borrowMut _ C_i, hns => by
    have ih := cs_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_p m C_i (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    first | rw [valSymBShrFracSum.eq_def (v := .box _), valSymBShrFracSum.eq_def (v := .box _)]
          | rw [valSymBShrFracSum.eq_def (v := .borrowMut _ _), valSymBShrFracSum.eq_def (v := .borrowMut _ _)]
    exact ih
  | .tuple pre C_i post, hns | .variant _ _ _ pre C_i post, hns
  | .array _ pre C_i post, hns | .slice _ pre C_i post, hns => by
    have ih := cs_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_p m C_i (by simpa [SymValCtx.insideLoanShr] using hns)
    have hlist : ∀ gs : List SymVal,
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (gs ++ C_i.plug m :: post) =
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (gs ++ C_i.plug (.bot .never) :: post) +
          valSymBShrFracSum ownsSnap Γ_symB L ℓ_p m := fun gs => by
      induction gs with
      | nil =>
        simp only [List.nil_append]
        rw [valSymBShrFracSumList.eq_def (fs := C_i.plug m :: post),
          valSymBShrFracSumList.eq_def (fs := C_i.plug (.bot .never) :: post), ih]; grind
      | cons g gs ihg =>
        simp only [List.cons_append]
        rw [valSymBShrFracSumList.eq_def (fs := g :: (gs ++ C_i.plug m :: post)),
          valSymBShrFracSumList.eq_def (fs := g :: (gs ++ C_i.plug (.bot .never) :: post)), ihg]; grind
    simp only [SymValCtx.plug]
    first | rw [valSymBShrFracSum.eq_def (v := .tuple _), valSymBShrFracSum.eq_def (v := .tuple _)]
          | rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ _), valSymBShrFracSum.eq_def (v := .variant _ _ _ _)]
          | rw [valSymBShrFracSum.eq_def (v := .array _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
          | rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .slice _ _)]
    exact hlist pre

theorem cs_activateResBor_repack_state
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω_mid Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v)) (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hns_l : h_loan.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hupd_l : h_loan.write? Ω (.loanMut ℓ ty_loan) = some Ω_mid)
    (hupd_b : h_bor.write? Ω_mid (.borrowMut ℓ v_bor) = some Ω')
    (hbor_mid : h_bor.read? Ω_mid = some (.borrowRes ℓ ty_bor))
    (hloc_ne : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → h_loan = .localHole y C₂ → x ≠ y)
    (han_ne : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → h_loan = .anonHole w C₂ → u ≠ w)
    (hact : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω) (hwf' : StateWF krate sc.opaqueAdts sc.ext Ω')
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L)
    (huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω')
    {e_in : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms}
    (he_mem : e_in ∈ wit.ledger.entries) (he_root : e_in.ℓ_root = ℓ) (hsnap_eq : e_in.snap = v)
    (hL_eq : wit.L ℓ = e_in.ℓ_phys) (hS_ℓ : wit.S.get? (wit.L ℓ) = some e_in.pin)
    (hv_nol : v.hasLoans = false) (hnoFin : ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ)
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hpin_all : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsSide : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsymBF : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsF : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (F_in : BorShrFracMap) (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hF_true : e_in.pin.ownsSnap = true → v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false)
    (hF_false : e_in.pin.ownsSnap = false →
      F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
      (∀ ℓ_p, valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
      (∀ ℓ_p, valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
      (∀ ℓ_p, valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_bor = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v))
    (rem_led : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms))
    (hsp_led : ∃ pre post, wit.ledger.entries = pre ++ e_in :: post ∧ rem_led = pre ++ post)
    (hnd_rem : (rem_led.map (·.ℓ_root)).Nodup)
    (hrem_ne : ∀ e ∈ rem_led, e.ℓ_root ≠ ℓ)
    (hrem_mem : ∀ e ∈ rem_led, e ∈ wit.ledger.entries)
    (hExt' : extPin₂ Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
    let F_loc' := match h_bor with | .localHole x C => fun y => if y = x then (wit.F_loc x).plugCtx C F_bor' else wit.F_loc y | .anonHole _ _ => wit.F_loc
    let F_anon' := match h_bor with | .localHole _ _ => wit.F_anon | .anonHole u C => fun w => if w = u then (wit.F_anon u).plugCtx C F_bor' else wit.F_anon w
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω' -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
      wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    ({ wit.callShrBag with } : CallShrWandsBag T GF Eff pc wit.S wit.L γt).inv -∗
    ([∗list] x ∈ rem_led, x.retTok) -∗
    wit.absLedger.inv -∗
    wit.statRes.inv -∗
    wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr Ω' env_exec extPin₂ := by
  intro F_bor' F_loc' F_anon'
  iintro #Hsglob Hloc' Han' Hpoly' HanonMut' #Hbdp' Hdag HshrDag Hbag' Hrem_tok HabsLed Hstat Hdyn Hcomp #Hlb Hret
  have hhost : SymHoleHostedLoanShr Ω ℓ := ⟨h_loan, v, hloan⟩
  obtain ⟨hv_loan, hv_lshr, hv_bsr, hv_bm, hv_sym, hv_symB,
    hv_symTy, hv_symBTy, hv_bsTy, hv_brTy, hv_lmAt, hv_proj, hv_bsLeaf,
    hv_eq_sbFrac, hv_eq_shrFrac, hv_eq_resFrac⟩ := cs_activateResBor_pure_v_vbor hact
  obtain ⟨habs', hstat', hsub_sym, _, _, hsub_symB, hsub_loans, hsub_lshr,
    hsub_host, _, hsub_lmAt, hsub_proj, _, _, _, _⟩ :=
    cs_activateResBor_back_sub hloan hbor hupd_l hupd_b hbor_mid hloc_ne han_ne hact
  have hno_shr_v : ∀ ℓ', v.containsLoanShr ℓ' = true → False := fun ℓ' h => by
    rw [SymVal.containsLoan_false_of_hasLoans hv_nol] at h; cases h
  have hF_prop_L : (wit.S.ownsSnapFn (wit.L ℓ) = true → v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false) ∧
      (wit.S.ownsSnapFn (wit.L ℓ) = false →
        F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
        (∀ ℓ_p, valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
        (∀ ℓ_p, valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
        (∀ ℓ_p, valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_bor = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v)) := by
    simp only [ShrLoanPin.ownsSnapFn, hS_ℓ]; exact ⟨hF_true, hF_false⟩
  have hF_prop_sym : ((fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) (id ℓ) = true → v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false) ∧
      ((fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) (id ℓ) = false →
        F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
        (∀ ℓ_p, valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_in ℓ_p v_bor = valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_in ℓ_p v) ∧
        (∀ ℓ_p, valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_in ℓ_p v_bor = valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_in ℓ_p v) ∧
        (∀ ℓ_p, valSymBShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB id ℓ_p v_bor = valSymBShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB id ℓ_p v)) := by
    simp only [id, ShrLoanPin.ownsSnapFn, hS_ℓ]
    refine ⟨hF_true, fun hf => ?_⟩; obtain ⟨h1, _⟩ := hF_false hf
    exact ⟨h1, hv_eq_shrFrac _ id F_in, hv_eq_resFrac _ id F_in, hv_eq_sbFrac _ wit.Γ_symB id⟩
  have ⟨hphys_eq, _⟩ := cs_activateResBor_fracSums wit.S.ownsSnapFn wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs wit.complSyms
    F_in hloan hupd_l hbor_mid hupd_b hns_l hns_b hloc_ne han_ne hF_prop_L
  have ⟨hsym_eq, hres_sym_eq⟩ := cs_activateResBor_fracSums (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs wit.complSyms
    F_in hloan hupd_l hbor_mid hupd_b hns_l hns_b hloc_ne han_ne hF_prop_sym
  -- Slot membership decomposition on `Ω'`:
  have hmem_loc_or : ∀ y vy, Ω'.getLocal? y = some (.live vy) →
      Ω.getLocal? y = some (.live vy) ∨
      (∃ C_b, h_bor = .localHole y C_b ∧ Ω.getLocal? y = some (.live (C_b.plug (.borrowRes ℓ ty_bor))) ∧ vy = C_b.plug (.borrowMut ℓ v_bor)) ∨
      (∃ C_l, h_loan = .localHole y C_l ∧ Ω.getLocal? y = some (.live (C_l.plug (.loanShr ℓ v))) ∧ vy = C_l.plug (.loanMut ℓ ty_loan)) := by
    intro y vy hy
    rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, vr_b, hbx, hxb, hb_root, rfl⟩ | ⟨u_b, vr_b, hbu, hub, hb_root, rfl⟩
    · by_cases hyb : y = x_b
      · subst hyb; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        right; left; rw [hbx] at hbor ⊢
        have hx_orig : Ω.getLocal? y = some (.live vr_b) := by
          rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, _, _, rfl⟩ | ⟨_, _, hlu, _, _, rfl⟩
          · simpa [SymState.getLocal?_setLocal_ne Ω _ (hloc_ne y x_l _ _ hbx hlx).symm] using hxb
          · exact hxb
        simp only [SymHole.read?, hx_orig, SymValCtx.extract?_eq_some_iff] at hbor
        exact ⟨_, rfl, by rw [← hbor]; exact hx_orig, rfl⟩
      · rw [SymState.getLocal?_setLocal_ne Ω_mid _ (Ne.symm hyb)] at hy
        rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, hxl, hl_root, rfl⟩ | ⟨_, _, hlu, _, _, rfl⟩
        · by_cases hyl : y = x_l
          · subst hyl; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
            right; right; rw [hlx]; exact ⟨_, rfl, by rw [← hl_root]; exact hxl, rfl⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyl)] at hy; exact Or.inl hy
        · exact Or.inl hy
    · rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, hxl, hl_root, rfl⟩ | ⟨_, _, hlu, _, _, rfl⟩
      · by_cases hyl : y = x_l
        · subst hyl; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy; right; right; rw [hlx]; exact ⟨_, rfl, by rw [← hl_root]; exact hxl, rfl⟩
        · exact Or.inl (by simpa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyl)] using hy)
      · exact Or.inl hy
  have hmem_an_or : ∀ u vu, Ω'.getAnon? u = some vu →
      Ω.getAnon? u = some vu ∨
      (∃ C_b, h_bor = .anonHole u C_b ∧ Ω.getAnon? u = some (C_b.plug (.borrowRes ℓ ty_bor)) ∧ vu = C_b.plug (.borrowMut ℓ v_bor)) ∨
      (∃ C_l, h_loan = .anonHole u C_l ∧ Ω.getAnon? u = some (C_l.plug (.loanShr ℓ v)) ∧ vu = C_l.plug (.loanMut ℓ ty_loan)) := by
    intro u vu hu
    rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨_, _, hbx, _, _, rfl⟩ | ⟨u_b, vr_b, hbu, hub, hb_root, rfl⟩
    · rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, hul, hl_root, rfl⟩
      · exact Or.inl hu
      · by_cases hul_eq : u = u_l
        · subst hul_eq; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          right; right; rw [hlu]; exact ⟨_, rfl, by rw [← hl_root]; exact hul, rfl⟩
        · exact Or.inl (by simpa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hul_eq)] using hu)
    · by_cases hub_eq : u = u_b
      · subst hub_eq; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
        right; left; rw [hbu] at hbor ⊢
        have hu_orig : Ω.getAnon? u = some vr_b := by
          rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, _, _, rfl⟩
          · exact hub
          · simpa [SymState.getAnon?_setAnon_ne Ω _ (han_ne u u_l _ _ hbu hlu).symm] using hub
        simp only [SymHole.read?, hu_orig, SymValCtx.extract?_eq_some_iff] at hbor
        exact ⟨_, rfl, by rw [← hbor]; exact hu_orig, rfl⟩
      · rw [SymState.getAnon?_setAnon_ne Ω_mid _ (Ne.symm hub_eq)] at hu
        rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, hul, hl_root, rfl⟩
        · exact Or.inl hu
        · by_cases hul_eq : u = u_l
          · subst hul_eq; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            right; right; rw [hlu]; exact ⟨_, rfl, by rw [← hl_root]; exact hul, rfl⟩
          · exact Or.inl (by simpa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hul_eq)] using hu)
  have hloan_src : ∀ {ℓ₀}, (v.containsLoanShr ℓ₀ = true ∨ v.containsBorrowShrRes ℓ₀ = true) →
      (wit.S.get? (wit.L ℓ₀)).isSome = true := fun {ℓ₀} hc => by
    cases h_loan with
    | localHole x_l C_l =>
      simp only [SymHole.read?] at hloan; cases hxl : Ω.getLocal? x_l <;> simp [hxl] at hloan
      rename_i sl; cases sl <;> simp at hloan; rw [SymValCtx.extract?_eq_some_iff] at hloan
      refine hpin_all.1 x_l _ hxl ℓ₀ ?_
      rw [hloan]; exact hc.elim
        (fun h => Or.inl ((mem_shrLoansInVal_iff ℓ₀ _).mp ((mem_shrLoansInVal_plug C_l (.loanShr ℓ v) ℓ₀).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ₀ _).mpr (by simp [SymVal.containsLoanShr, h]))))))
        (fun h => Or.inr (cs_plug_ind_sub (fun w => w.containsBorrowShrRes ℓ₀ = true)
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
          (fun h' => by simp [SymVal.containsBorrowShrRes, h']) C_l (by simp [SymVal.containsBorrowShrRes, h])))
    | anonHole u_l C_l =>
      simp only [SymHole.read?] at hloan; cases hul : Ω.getAnon? u_l <;> simp [hul] at hloan
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      refine hpin_all.2.1 u_l _ hul ℓ₀ ?_
      rw [hloan]; exact hc.elim
        (fun h => Or.inl ((mem_shrLoansInVal_iff ℓ₀ _).mp ((mem_shrLoansInVal_plug C_l (.loanShr ℓ v) ℓ₀).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ₀ _).mpr (by simp [SymVal.containsLoanShr, h]))))))
        (fun h => Or.inr (cs_plug_ind_sub (fun w => w.containsBorrowShrRes ℓ₀ = true)
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
          (fun h => by simpa [SymVal.containsBorrowShrRes] using h) cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
          (fun h' => by simp [SymVal.containsBorrowShrRes, h']) C_l (by simp [SymVal.containsBorrowShrRes, h])))
  have hhost_rem : ∀ e ∈ rem_led, ∃ h_e : SymHole, h_e.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e he => by
    have hne : e.ℓ_root ≠ ℓ := hrem_ne e he
    obtain ⟨sh, hr_sh⟩ := e.hosted
    have hno_in_v : ¬ v.containsLoanShr e.ℓ_root = true := hno_shr_v e.ℓ_root
    have hmid_host : ∃ sh_m : SymHole, sh_m.read? Ω_mid = some (.loanShr e.ℓ_root e.snap) := by
      rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, _, hx_l, hr_eq_l, rfl⟩ | ⟨u_l, _, _, hu_l, hr_eq_l, rfl⟩
      · cases sh with
        | anonHole _ _ => exact ⟨sh, hr_sh⟩
        | localHole y C_e =>
          by_cases hyx : y = x_l
          · subst hyx; simp only [SymHole.read?, hx_l, SymValCtx.extract?_eq_some_iff] at hr_sh; rw [hr_eq_l] at hr_sh
            have hc : (h_loan.ctx.plug (.loanMut ℓ ty_loan)).containsLoanShr e.ℓ_root = true := by
              have hm := (mem_shrLoansInVal_plug h_loan.ctx (.loanShr ℓ v) e.ℓ_root).mp
                ((mem_shrLoansInVal_iff e.ℓ_root _).mpr (hr_sh ▸ (mem_shrLoansInVal_iff e.ℓ_root _).mp
                  ((mem_shrLoansInVal_plug C_e (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))))
              rcases hm with hc_ctx | hc_in
              · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h_loan.ctx (.loanMut ℓ ty_loan) e.ℓ_root).mpr (Or.inl hc_ctx))
              · exfalso; have hc' := (mem_shrLoansInVal_iff e.ℓ_root (.loanShr ℓ v)).mp hc_in
                simp only [SymVal.containsLoanShr, beq_iff_eq] at hc'; exact hc'.elim (fun eq => hne eq.symm) hno_in_v
            obtain ⟨C_new, sn_new, hex_new⟩ := cs_exists_ctx_extract?_loanShr _ hc
            have hr_new : (SymHole.localHole y C_new).read? (Ω.setLocal y (.live (h_loan.ctx.plug (.loanMut ℓ ty_loan)))) = some (.loanShr e.ℓ_root sn_new) := by
              simp [SymHole.read?, SymState.getLocal?_setLocal_self, hex_new]
            have hsn_e : sn_new = e.snap := by
              have h_o := symHoleHostedLoanShr_of_local hx_l (by
                have hc_l := (mem_shrLoansInVal_plug h_loan.ctx (.loanMut ℓ ty_loan) e.ℓ_root).mp ((mem_shrLoansInVal_iff e.ℓ_root _).mpr hc)
                rcases hc_l with hctx | hin
                · rw [hr_eq_l]; exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h_loan.ctx (.loanShr ℓ v) e.ℓ_root).mpr (Or.inl hctx))
                · simp [shrLoansInVal] at hin)
              obtain ⟨_, _, hr_o⟩ := h_o; exact cs_symHole_read?_loanShr_unique hwf hr_o hr_sh
            exact ⟨.localHole y C_new, hsn_e ▸ hr_new⟩
          · exact ⟨.localHole y C_e, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr_sh⟩
      · cases sh with
        | localHole _ _ => exact ⟨sh, hr_sh⟩
        | anonHole w C_e =>
          by_cases hwu : w = u_l
          · subst hwu; simp only [SymHole.read?, hu_l, SymValCtx.extract?_eq_some_iff] at hr_sh; rw [hr_eq_l] at hr_sh
            have hc : (h_loan.ctx.plug (.loanMut ℓ ty_loan)).containsLoanShr e.ℓ_root = true := by
              have hm := (mem_shrLoansInVal_plug h_loan.ctx (.loanShr ℓ v) e.ℓ_root).mp
                ((mem_shrLoansInVal_iff e.ℓ_root _).mpr (hr_sh ▸ (mem_shrLoansInVal_iff e.ℓ_root _).mp
                  ((mem_shrLoansInVal_plug C_e (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))))
              rcases hm with hc_ctx | hc_in
              · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h_loan.ctx (.loanMut ℓ ty_loan) e.ℓ_root).mpr (Or.inl hc_ctx))
              · exfalso; have hc' := (mem_shrLoansInVal_iff e.ℓ_root (.loanShr ℓ v)).mp hc_in
                simp only [SymVal.containsLoanShr, beq_iff_eq] at hc'; exact hc'.elim (fun eq => hne eq.symm) hno_in_v
            obtain ⟨C_new, sn_new, hex_new⟩ := cs_exists_ctx_extract?_loanShr _ hc
            have hr_new : (SymHole.anonHole w C_new).read? (Ω.setAnon w (h_loan.ctx.plug (.loanMut ℓ ty_loan))) = some (.loanShr e.ℓ_root sn_new) := by
              simp [SymHole.read?, SymState.getAnon?_setAnon_self, hex_new]
            have hsn_e : sn_new = e.snap := by
              have h_o := symHoleHostedLoanShr_of_anon hu_l (by
                have hc_l := (mem_shrLoansInVal_plug h_loan.ctx (.loanMut ℓ ty_loan) e.ℓ_root).mp ((mem_shrLoansInVal_iff e.ℓ_root _).mpr hc)
                rcases hc_l with hctx | hin
                · rw [hr_eq_l]; exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h_loan.ctx (.loanShr ℓ v) e.ℓ_root).mpr (Or.inl hctx))
                · simp [shrLoansInVal] at hin)
              obtain ⟨_, _, hr_o⟩ := h_o; exact cs_symHole_read?_loanShr_unique hwf hr_o hr_sh
            exact ⟨.anonHole w C_new, hsn_e ▸ hr_new⟩
          · exact ⟨.anonHole w C_e, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr_sh⟩
    obtain ⟨sh_m, hr_m⟩ := hmid_host
    rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, _, _, hx_b, hr_eq_b, rfl⟩ | ⟨u_b, _, _, hu_b, hr_eq_b, rfl⟩
    · cases sh_m with
      | anonHole _ _ => exact ⟨sh_m, hr_m⟩
      | localHole y C_e =>
        by_cases hyx : y = x_b
        · subst hyx; simp only [SymHole.read?, hx_b, SymValCtx.extract?_eq_some_iff] at hr_m; rw [hr_eq_b] at hr_m
          have hc : (h_bor.ctx.plug (.borrowMut ℓ v_bor)).containsLoanShr e.ℓ_root = true := by
            have hm := (mem_shrLoansInVal_plug h_bor.ctx (.borrowRes ℓ ty_bor) e.ℓ_root).mp
              ((mem_shrLoansInVal_iff e.ℓ_root _).mpr (hr_m ▸ (mem_shrLoansInVal_iff e.ℓ_root _).mp
                ((mem_shrLoansInVal_plug C_e (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))))
            rcases hm with hc_ctx | hc_in
            · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h_bor.ctx (.borrowMut ℓ v_bor) e.ℓ_root).mpr (Or.inl hc_ctx))
            · simp [shrLoansInVal] at hc_in
          obtain ⟨C_new, sn_new, hex_new⟩ := cs_exists_ctx_extract?_loanShr _ hc
          have hr_new : (SymHole.localHole y C_new).read? (Ω_mid.setLocal y (.live (h_bor.ctx.plug (.borrowMut ℓ v_bor)))) = some (.loanShr e.ℓ_root sn_new) := by
            simp [SymHole.read?, SymState.getLocal?_setLocal_self, hex_new]
          have hsn_e : sn_new = e.snap := by
            obtain ⟨_, _, hr_o⟩ := hsub_host e.ℓ_root ⟨.localHole y C_new, sn_new, hr_new⟩
            exact cs_symHole_read?_loanShr_unique hwf hr_o hr_sh
          exact ⟨.localHole y C_new, hsn_e ▸ hr_new⟩
        · exact ⟨.localHole y C_e, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω_mid _ (Ne.symm hyx)] at hr_m⟩
    · cases sh_m with
      | localHole _ _ => exact ⟨sh_m, hr_m⟩
      | anonHole w C_e =>
        by_cases hwu : w = u_b
        · subst hwu; simp only [SymHole.read?, hu_b, SymValCtx.extract?_eq_some_iff] at hr_m; rw [hr_eq_b] at hr_m
          have hc : (h_bor.ctx.plug (.borrowMut ℓ v_bor)).containsLoanShr e.ℓ_root = true := by
            have hm := (mem_shrLoansInVal_plug h_bor.ctx (.borrowRes ℓ ty_bor) e.ℓ_root).mp
              ((mem_shrLoansInVal_iff e.ℓ_root _).mpr (hr_m ▸ (mem_shrLoansInVal_iff e.ℓ_root _).mp
                ((mem_shrLoansInVal_plug C_e (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))))
            rcases hm with hc_ctx | hc_in
            · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h_bor.ctx (.borrowMut ℓ v_bor) e.ℓ_root).mpr (Or.inl hc_ctx))
            · simp [shrLoansInVal] at hc_in
          obtain ⟨C_new, sn_new, hex_new⟩ := cs_exists_ctx_extract?_loanShr _ hc
          have hr_new : (SymHole.anonHole w C_new).read? (Ω_mid.setAnon w (h_bor.ctx.plug (.borrowMut ℓ v_bor))) = some (.loanShr e.ℓ_root sn_new) := by
            simp [SymHole.read?, SymState.getAnon?_setAnon_self, hex_new]
          have hsn_e : sn_new = e.snap := by
            obtain ⟨_, _, hr_o⟩ := hsub_host e.ℓ_root ⟨.anonHole w C_new, sn_new, hr_new⟩
            exact cs_symHole_read?_loanShr_unique hwf hr_o hr_sh
          exact ⟨.anonHole w C_new, hsn_e ▸ hr_new⟩
        · exact ⟨.anonHole w C_e, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω_mid _ (Ne.symm hwu)] at hr_m⟩
  have hcon_shr : ∀ ℓ_r, ℓ_r ≠ ℓ → SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω' ℓ_r := by
    intro ℓ_r _ hbr
    have hsplit_ls : ∀ C : SymValCtx, symValContainsBorrowShrLeaf ℓ_r (C.plug (.loanShr ℓ v)) →
        symValContainsBorrowShrLeaf ℓ_r (C.plug (.loanMut ℓ ty_loan)) ∨ symValContainsBorrowShrLeaf ℓ_r v := by
      intro C hc; induction C with
      | hole => cases hc with | loanShr h' => exact Or.inr h'
      | box _ ih => cases hc with | box h' => exact (ih h').imp .box id
      | borrowMut _ _ ih => cases hc with | borrowMut h' => exact (ih h').imp .borrowMut id
      | loanShr _ _ ih => cases hc with | loanShr h' => exact (ih h').imp .loanShr id
      | tuple pre _ post ih =>
        cases hc with | tuple hm h' => rcases List.mem_append.mp hm with h1 | h2
          · exact Or.inl (.tuple (List.mem_append_left _ h1) h')
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact (ih h').imp (.tuple (by simp)) id
            · exact Or.inl (.tuple (List.mem_append_right _ (.tail _ h3)) h')
      | variant _ _ _ pre _ post ih =>
        cases hc with | variant hm h' => rcases List.mem_append.mp hm with h1 | h2
          · exact Or.inl (.variant (List.mem_append_left _ h1) h')
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact (ih h').imp (.variant (by simp)) id
            · exact Or.inl (.variant (List.mem_append_right _ (.tail _ h3)) h')
      | array _ pre _ post ih =>
        cases hc with | array hm h' => rcases List.mem_append.mp hm with h1 | h2
          · exact Or.inl (.array (List.mem_append_left _ h1) h')
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact (ih h').imp (.array (by simp)) id
            · exact Or.inl (.array (List.mem_append_right _ (.tail _ h3)) h')
      | slice _ pre _ post ih =>
        cases hc with | slice hm h' => rcases List.mem_append.mp hm with h1 | h2
          · exact Or.inl (.slice (List.mem_append_left _ h1) h')
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact (ih h').imp (.slice (by simp)) id
            · exact Or.inl (.slice (List.mem_append_right _ (.tail _ h3)) h')
    have hput_vb : symValContainsBorrowShrLeaf ℓ_r v_bor → SymStateContainsBorrowShr Ω' ℓ_r := fun hvb => by
      have hmk : ∀ C : SymValCtx, symValContainsBorrowShrLeaf ℓ_r (C.plug (.borrowMut ℓ v_bor)) := fun C => by
        induction C with
        | hole => exact .borrowMut hvb | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih
        | loanShr _ _ ih => exact .loanShr ih | tuple _ _ _ ih => exact .tuple (by simp) ih
        | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih | array _ _ _ _ ih => exact .array (by simp) ih
        | slice _ _ _ _ ih => exact .slice (by simp) ih
      rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, _, _, _, _, rfl⟩ | ⟨u_b, _, _, _, _, rfl⟩
      · exact Or.inl ⟨x_b, _, SymState.getLocal?_setLocal_self _ _ _, hmk _⟩
      · exact Or.inr (Or.inl ⟨u_b, _, SymState.getAnon?_setAnon_self _ _ _, hmk _⟩)
    rcases hbr with ⟨y, vy, hy, hv⟩ | ⟨u, vu, hu, hv⟩ | ⟨A, hA, e_a, he_a, hm⟩
    · by_cases h_on_l : ∃ C_l, h_loan = .localHole y C_l
      · obtain ⟨C_l, h_eq⟩ := h_on_l
        simp only [h_eq, SymHole.read?, hy, SymValCtx.extract?_eq_some_iff] at hloan; subst hloan
        rcases hsplit_ls C_l hv with hl' | hv_leaf
        · rcases cntWrite?_root_replace hloan hupd_l with ⟨x₀, _, hlx, _, _, rfl⟩ | ⟨_, _, hlu, _, _, _⟩
          · rw [h_eq] at hlx; injection hlx with rfl rfl
            rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, _, hbx, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
            · exact Or.inl ⟨y, _, by rw [SymState.getLocal?_setLocal_ne _ _ (hloc_ne x_b y _ C_l hbx h_eq).symm, SymState.getLocal?_setLocal_self], hl'⟩
            · exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _, hl'⟩
          · cases h_eq ▸ hlu
        · exact hput_vb ((hv_sub_bsLeaf ℓ_r).mpr hv_leaf)
      · by_cases h_on_b : ∃ C_b, h_bor = .localHole y C_b
        · obtain ⟨C_b, h_eq⟩ := h_on_b
          simp only [h_eq, SymHole.read?, hy, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
          rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, _, hbx, _, _, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
          · rw [h_eq] at hbx; injection hbx with rfl rfl
            exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _, cs_plug_symValContainsBorrowShrLeaf_fwd_of_ne (fun h => by cases h) hv⟩
          · cases h_eq ▸ hbu
        · have hy' : Ω'.getLocal? y = some (.live vy) := by
            have hy_m : Ω_mid.getLocal? y = some (.live vy) := by
              rcases cntWrite?_root_replace hloan hupd_l with ⟨x_l, _, hlx, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
              · simpa [SymState.getLocal?_setLocal_ne Ω _ (fun h => h_on_l ⟨_, h ▸ hlx⟩).symm] using hy
              · exact hy
            rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨x_b, _, hbx, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
            · simpa [SymState.getLocal?_setLocal_ne Ω_mid _ (fun h => h_on_b ⟨_, h ▸ hbx⟩).symm] using hy_m
            · exact hy_m
          exact Or.inl ⟨y, vy, hy', hv⟩
    · by_cases h_on_l : ∃ C_l, h_loan = .anonHole u C_l
      · obtain ⟨C_l, h_eq⟩ := h_on_l
        simp only [h_eq, SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hloan; subst hloan
        rcases hsplit_ls C_l hv with hl' | hv_leaf
        · rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, hlx, _, _, _⟩ | ⟨u₀, _, hlu, _, _, rfl⟩
          · cases h_eq ▸ hlx
          · rw [h_eq] at hlu; injection hlu with rfl rfl
            rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, hbu, _, _, rfl⟩
            · exact Or.inr (Or.inl ⟨u, _, SymState.getAnon?_setAnon_self _ _ _, hl'⟩)
            · exact Or.inr (Or.inl ⟨u, _, by rw [SymState.getAnon?_setAnon_ne _ _ (han_ne u_b u _ C_l hbu h_eq).symm, SymState.getAnon?_setAnon_self], hl'⟩)
        · exact hput_vb ((hv_sub_bsLeaf ℓ_r).mpr hv_leaf)
      · by_cases h_on_b : ∃ C_b, h_bor = .anonHole u C_b
        · obtain ⟨C_b, h_eq⟩ := h_on_b
          simp only [h_eq, SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
          rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨_, _, hbx, _, _, _⟩ | ⟨u_b, _, hbu, _, _, rfl⟩
          · cases h_eq ▸ hbx
          · rw [h_eq] at hbu; injection hbu with rfl rfl
            exact Or.inr (Or.inl ⟨u, _, SymState.getAnon?_setAnon_self _ _ _, cs_plug_symValContainsBorrowShrLeaf_fwd_of_ne (fun h => by cases h) hv⟩)
        · have hu' : Ω'.getAnon? u = some vu := by
            have hu_m : Ω_mid.getAnon? u = some vu := by
              rcases cntWrite?_root_replace hloan hupd_l with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, _, _, rfl⟩
              · exact hu
              · simpa [SymState.getAnon?_setAnon_ne Ω _ (fun h => h_on_l ⟨_, h ▸ hlu⟩).symm] using hu
            rcases cntWrite?_root_replace hbor_mid hupd_b with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, hbu, _, _, rfl⟩
            · exact hu_m
            · simpa [SymState.getAnon?_setAnon_ne Ω_mid _ (fun h => h_on_b ⟨_, h ▸ hbu⟩).symm] using hu_m
          exact Or.inr (Or.inl ⟨u, vu, hu', hv⟩)
    · exact Or.inr (Or.inr ⟨A, habs' ▸ hA, e_a, he_a, hm⟩)
  let trLoc : ∀ e ∈ rem_led,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
        F_loc' F_anon' wit.F_abs wit.complSyms := fun e he =>
    have hne_r : e.ℓ_root ≠ ℓ := hrem_ne e he
    have hne_p : e.ℓ_phys ≠ wit.L ℓ := fun hEq =>
      hne_r (hinj.rootInj e.ℓ_root ℓ (Or.inl e.hostedShr) (Or.inl hhost) (e.hL.symm ▸ hEq))
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := hhost_rem e he
      hL := e.hL, hS := e.hS
      hsum := by rw [hphys_eq e.ℓ_phys hne_p]; exact e.hsum
      hshadow := by
        obtain ⟨⟨hs_loc, hs_an, hs_abs, hs_comp⟩, ⟨ha_shr, ha_res⟩⟩ := e.hshadow
        have hsb_zero_cb_cl :
            (∀ (C_b : SymValCtx), C_b.insideLoanShr = false →
              valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_b.plug (.borrowRes ℓ ty_bor)) = 0 →
              (valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_b.plug (.borrowMut ℓ v_bor)) = 0 ∨
                SymStateContainsBorrowShr Ω e.ℓ_root)) ∧
            (∀ (C_l : SymValCtx), C_l.insideLoanShr = false →
              valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_l.plug (.loanShr ℓ v)) = 0 →
              valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_l.plug (.loanMut ℓ ty_loan)) = 0) := by
          refine ⟨fun C_b hns_b hb0 => ?_, fun C_l hns_l hl0 => ?_⟩
          · have hl_or : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (h_loan.ctx.plug (.loanShr ℓ v)) = 0 ∨
                SymStateContainsBorrowShr Ω e.ℓ_root := by
              cases h_loan with
              | localHole x_l C_l =>
                simp only [SymHole.read?] at hloan; cases hxl : Ω.getLocal? x_l <;> simp [hxl] at hloan
                rename_i sl; cases sl <;> simp at hloan; rw [SymValCtx.extract?_eq_some_iff] at hloan
                exact (hs_loc x_l _ hxl).imp (fun h => hloan ▸ h) id
              | anonHole u_l C_l =>
                simp only [SymHole.read?] at hloan; cases hul : Ω.getAnon? u_l <;> simp [hul] at hloan
                rw [SymValCtx.extract?_eq_some_iff] at hloan
                exact (hs_an u_l _ hul).imp (fun h => hloan ▸ h) id
            rcases hl_or with hl0 | hsh_l
            · left
              have hsp := cs_valSymBShrFracSum_plug_split wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.loanShr ℓ v) h_loan.ctx
                (by cases h_loan <;> exact hns_l)
              have hnn1 := valSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (h_loan.ctx.plug (.bot .never))
              have hnn2 := valSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.loanShr ℓ v)
              have hls0 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.loanShr ℓ v) = 0 := by grind
              have hvb0 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.borrowMut ℓ v_bor) = 0 := by
                rw [valSymBShrFracSum.eq_def (v := .borrowMut ℓ v_bor)]
                cases hos : wit.S.ownsSnapFn (wit.L ℓ)
                · rw [valSymBShrFracSum.eq_def (v := .loanShr ℓ v), hos] at hls0
                  simp only [Bool.false_eq_true, ↓reduceIte] at hls0; rwa [hv_eq_sbFrac]
                · obtain ⟨_, _, hvbl, hvbb⟩ := hF_prop_L.1 hos
                  exact cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys v_bor hvbl hvbb
              have hsw := cs_valSymBShrFracSum_plug_swap wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.borrowRes ℓ ty_bor) (.borrowMut ℓ v_bor)
                (by rw [valSymBShrFracSum.eq_def (v := .borrowRes ℓ ty_bor), hvb0]) C_b hns_b
              rw [← hsw, hb0]
            · exact Or.inr hsh_l
          · have hsp1 := cs_valSymBShrFracSum_plug_split wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.loanShr ℓ v) C_l hns_l
            have hsp2 := cs_valSymBShrFracSum_plug_split wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.loanMut ℓ ty_loan) C_l hns_l
            have hnn1 := valSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_l.plug (.bot .never))
            have hnn2 := valSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (.loanShr ℓ v)
            rw [valSymBShrFracSum.eq_def (v := .loanMut ℓ ty_loan), Rat.add_zero] at hsp2; grind
        refine ⟨⟨fun y vy hy => ?_, fun u vu hu => ?_, fun A hA => (hs_abs A (habs' ▸ hA)).imp id (hcon_shr e.ℓ_root hne_r),
            hs_comp.imp id (hcon_shr e.ℓ_root hne_r)⟩,
          ⟨fun ℓ_v hne_v hLv => by
            have hne_vℓ : ℓ_v ≠ ℓ := fun hEq => by subst hEq; exact hne_p hLv.symm
            rw [hsym_eq ℓ_v hne_vℓ]; exact (ha_shr ℓ_v hne_v hLv).imp id (hcon_shr e.ℓ_root hne_r),
           fun ℓ_v hne_v hLv => by
            have hne_vℓ : ℓ_v ≠ ℓ := fun hEq => by subst hEq; exact hne_p hLv.symm
            rw [hres_sym_eq ℓ_v hne_vℓ]; exact ha_res ℓ_v hne_v hLv⟩⟩
        · rcases hmem_loc_or y vy hy with hy' | ⟨C_b, hb_eq, hy_b, rfl⟩ | ⟨C_l, hl_eq, hy_l, rfl⟩
          · exact (hs_loc y vy hy').imp id (hcon_shr e.ℓ_root hne_r)
          · rcases hs_loc y _ hy_b with hb0 | hb_sh
            · exact (hsb_zero_cb_cl.1 C_b (hb_eq ▸ hns_b) hb0).imp id (hcon_shr e.ℓ_root hne_r)
            · exact Or.inr (hcon_shr e.ℓ_root hne_r hb_sh)
          · rcases hs_loc y _ hy_l with hl0 | hl_sh
            · exact Or.inl (hsb_zero_cb_cl.2 C_l (hl_eq ▸ hns_l) hl0)
            · exact Or.inr (hcon_shr e.ℓ_root hne_r hl_sh)
        · rcases hmem_an_or u vu hu with hu' | ⟨C_b, hb_eq, hu_b, rfl⟩ | ⟨C_l, hl_eq, hu_l, rfl⟩
          · exact (hs_an u vu hu').imp id (hcon_shr e.ℓ_root hne_r)
          · rcases hs_an u _ hu_b with hb0 | hb_sh
            · exact (hsb_zero_cb_cl.1 C_b (hb_eq ▸ hns_b) hb0).imp id (hcon_shr e.ℓ_root hne_r)
            · exact Or.inr (hcon_shr e.ℓ_root hne_r hb_sh)
          · rcases hs_an u _ hu_l with hl0 | hl_sh
            · exact Or.inl (hsb_zero_cb_cl.2 C_l (hl_eq ▸ hns_l) hl0)
            · exact Or.inr (hcon_shr e.ℓ_root hne_r hl_sh)
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
      F_loc' F_anon' wit.F_abs wit.complSyms :=
    { entries := rem_led.attach.map fun p => trLoc p.1 p.2
      nodupRoot := by
        have hm : (rem_led.attach.map fun p => (trLoc p.1 p.2).ℓ_root) = rem_led.map (·.ℓ_root) := by
          refine List.ext_getElem (by simp) fun _ _ _ => rfl
        rw [hm]; exact hnd_rem
      covers := fun ℓ_r hhr => by
        have hne : ℓ_r ≠ ℓ := fun heq => by
          obtain ⟨sh, sn, hr⟩ := hhr; subst heq
          exact hnoFin.1 (by cases sh <;> simp [SymHole.read?] at hr <;> split at hr <;> cases hr <;>
            first | exact Or.inl ⟨_, _, ‹_›, (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug _ (.loanShr ℓ sn) ℓ).mpr (Or.inr (by simp [shrLoansInVal])))⟩
                  | (rename_i sl; cases sl <;> simp at hr; exact Or.inl ⟨_, _, ‹_›, (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug _ (.loanShr ℓ sn) ℓ).mpr (Or.inr (by simp [shrLoansInVal])))⟩))
        obtain ⟨e₀, he₀, hr₀⟩ := wit.ledger.covers ℓ_r (hsub_host ℓ_r hhr)
        obtain ⟨pre, post, hsp, hrem⟩ := hsp_led
        rw [hsp, List.mem_append, List.mem_cons] at he₀
        rcases he₀ with h1 | rfl | h2
        · have hm : e₀ ∈ rem_led := hrem ▸ List.mem_append_left _ h1
          exact ⟨trLoc e₀ hm, List.mem_map.mpr ⟨⟨e₀, hm⟩, List.mem_attach _ _, rfl⟩, hr₀⟩
        · exact absurd (he_root.trans hr₀) hne
        · have hm : e₀ ∈ rem_led := hrem ▸ List.mem_append_right _ h2
          exact ⟨trLoc e₀ hm, List.mem_map.mpr ⟨⟨e₀, hm⟩, List.mem_attach _ _, rfl⟩, hr₀⟩ }
  ihave Hled' : ledger'.inv $$ Hrem_tok
  · unfold LocalShrLoanLedger.inv; dsimp only [ledger']
    suffices h : ∀ xs : List { x // x ∈ rem_led },
        ([∗list] x ∈ xs, x.1.retTok) ⊢@{IProp GF} ([∗list] x ∈ xs.map (fun p => trLoc p.1 p.2), x.retTok) from
      by simpa only [List.map_map, Function.comp_def] using h rem_led.attach
    intro xs; induction xs with
    | nil => exact .rfl
    | cons x xs ih =>
      simp only [List.map_cons]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hx]; · exact Hx
      · exact ih $$ Hxs
  have hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true := fun e he => by
    simp only [ledger', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨e₀, he₀, rfl⟩; exact hqret e₀ (hrem_mem e₀ he₀)
  have hsn_led : ∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap) := fun sn hsn => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hsn
    simp only [ledger', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    rcases he' with ⟨e₀, he₀, rfl⟩; exact List.mem_map_of_mem (hrem_mem e₀ he₀)
  have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    LocalShrSidecar.Covers.of_addrPins (fun e' he' => by
      simp only [ledger', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
      rcases he' with ⟨e₀, he₀, rfl⟩; exact hlocSide.lookup (hrem_mem e₀ he₀)) hlocSide.2
  have hplug_pin : ∀ (C : SymValCtx) (m : SymVal) ℓ₀,
      ((C.plug m).containsLoanShr ℓ₀ = true ∨ (C.plug m).containsBorrowShrRes ℓ₀ = true) →
      (m.containsLoanShr ℓ₀ = true ∨ m.containsBorrowShrRes ℓ₀ = true) ∨
        ((C.plug (.bot .never)).containsLoanShr ℓ₀ = true ∨ (C.plug (.bot .never)).containsBorrowShrRes ℓ₀ = true) := fun C m ℓ₀ h => by
    induction C with
    | hole => exact Or.inl h
    | box _ ih =>
      rcases ih (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h2)
    | borrowMut _ _ ih =>
      rcases ih (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h2)
    | loanShr ℓ' _ ih =>
      simp only [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, Bool.or_eq_true] at h
      rcases h with (h0 | h1) | h2
      · exact Or.inr (Or.inl (by simp [SymValCtx.plug, SymVal.containsLoanShr, h0]))
      · rcases ih (Or.inl h1) with ha | hb
        · exact Or.inl ha
        · exact Or.inr (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using hb)
      · rcases ih (Or.inr h2) with ha | hb
        · exact Or.inl ha
        · exact Or.inr (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using hb)
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_cons] at h
      rcases h with ⟨f, (hf | rfl | hf), hcf⟩ | ⟨f, (hf | rfl | hf), hcf⟩
      · exact Or.inr (Or.inl (by
          simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, List.mem_append_left _ hf, hcf⟩))
      · rcases ih (Or.inl hcf) with ha | hb
        · exact Or.inl ha
        · rcases hb with h1 | h2
          · exact Or.inr (Or.inl (by
              simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h1⟩))
          · exact Or.inr (Or.inr (by
              simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h2⟩))
      · exact Or.inr (Or.inl (by
          simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, List.mem_append_right _ (.tail _ hf), hcf⟩))
      · exact Or.inr (Or.inr (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, List.mem_append_left _ hf, hcf⟩))
      · rcases ih (Or.inr hcf) with ha | hb
        · exact Or.inl ha
        · rcases hb with h1 | h2
          · exact Or.inr (Or.inl (by
              simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h1⟩))
          · exact Or.inr (Or.inr (by
              simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h2⟩))
      · exact Or.inr (Or.inr (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, List.mem_append_right _ (.tail _ hf), hcf⟩))
  have hplug_ctx_lift : ∀ {C : SymValCtx} {a b : SymVal} {ℓ₀},
      ((a.containsLoanShr ℓ₀ = true ∨ a.containsBorrowShrRes ℓ₀ = true) →
       (b.containsLoanShr ℓ₀ = true ∨ b.containsBorrowShrRes ℓ₀ = true)) →
      ((C.plug a).containsLoanShr ℓ₀ = true ∨ (C.plug a).containsBorrowShrRes ℓ₀ = true) →
      ((C.plug b).containsLoanShr ℓ₀ = true ∨ (C.plug b).containsBorrowShrRes ℓ₀ = true) := fun h C_a b_a =>
    cs_plug_ind_sub (fun w => w.containsLoanShr _ = true ∨ w.containsBorrowShrRes _ = true)
      (fun h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
      (fun h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
      (fun h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
      cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
      (fun h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
      (fun h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
      (fun h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
      cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨?_, ?_, fun A hA e he ℓ₀ hlr => hpin_all.2.2.1 A (habs' ▸ hA) e he ℓ₀ hlr,
      fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.imp (hsub_symB σ) id) hg,
      fun sn hsn => hpin_all.2.2.2.2 sn (hsn_led sn hsn)⟩
    · intro x vx hx ℓ₀ hc
      rcases hmem_loc_or x vx hx with hx' | ⟨C_b, _, hx_b, rfl⟩ | ⟨C_l, _, hx_l, rfl⟩
      · exact hpin_all.1 x vx hx' ℓ₀ hc
      · rcases hplug_pin C_b (.borrowMut ℓ v_bor) ℓ₀ hc with hin | hctx
        · exact hloan_src (hin.imp (fun h => by rw [hv_sub_lshr] at h; exact h) (fun h => by
            simp only [SymVal.containsBorrowShrRes] at h; rw [hv_sub_bsr] at h; exact h))
        · exact hpin_all.1 x _ hx_b ℓ₀ (hplug_ctx_lift (fun h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) hctx)
      · rcases hplug_pin C_l (.loanMut ℓ ty_loan) ℓ₀ hc with hin | hctx
        · simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at hin
        · exact hpin_all.1 x _ hx_l ℓ₀ (hplug_ctx_lift (fun h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) hctx)
    · intro u vu hu ℓ₀ hc
      rcases hmem_an_or u vu hu with hu' | ⟨C_b, _, hu_b, rfl⟩ | ⟨C_l, _, hu_l, rfl⟩
      · exact hpin_all.2.1 u vu hu' ℓ₀ hc
      · rcases hplug_pin C_b (.borrowMut ℓ v_bor) ℓ₀ hc with hin | hctx
        · exact hloan_src (hin.imp (fun h => by rw [hv_sub_lshr] at h; exact h) (fun h => by
            simp only [SymVal.containsBorrowShrRes] at h; rw [hv_sub_bsr] at h; exact h))
        · exact hpin_all.2.1 u _ hu_b ℓ₀ (hplug_ctx_lift (fun h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) hctx)
      · rcases hplug_pin C_l (.loanMut ℓ ty_loan) ℓ₀ hc with hin | hctx
        · simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at hin
        · exact hpin_all.2.1 u _ hu_l ℓ₀ (hplug_ctx_lift (fun h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) hctx)
  have hsbLeaf' := os_symBLeafCoherent_congr_merge rfl hsub_sym hsub_symB hsbLeaf
  have hstatRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ₀ τ₀ hs => by
        simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstat'] using wit.statRes.covers ℓ₀ τ₀ (by
          simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstat'] using hs) }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (fun ℓ₀ ty₀ hs _ => by simpa [SymState.getStaticLoan?, hstat'] using hs)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  have habs_cov' : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) := habsSide
  obtain ⟨absLedger', hAbsLed'⟩ := wit.absLedger.transport_congr
    (fun ℓ₀ ⟨A, hA, sn, hs⟩ => ⟨A, habs' ▸ hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ ⟨A, hA, sn, hs⟩ => ⟨A, habs' ▸ hA, sn, hs⟩)
    (fun e _ A hA hc q hq => e.hq_tot A (habs' ▸ hA) hc q hq)
    (fun e _ => by
      have hne_a : e.ℓ_root ≠ ℓ := fun heq =>
        have hLp : wit.L ℓ = e.ℓ_phys := heq ▸ e.hL
        hinj.symAbsPhysDisj ℓ e.ℓ_root hhost
          (let ⟨A, hA, _, sn, hs⟩ := e.hosted; ⟨A, hA, sn, hs⟩) (hL_eq.trans hLp.symm |>.trans (congrArg wit.L heq.symm) |>.symm |> fun _ => by rw [← hL_eq, ← e.hL, heq])
      rw [hsym_eq e.ℓ_root hne_a])
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' wit.F_abs wit.F_abs_free wit.callShrBag := by
    have hℓ_in_Ω : Ω.containsLoan ℓ := by
      cases h_loan with
      | localHole x_l C_l =>
        simp only [SymHole.read?] at hloan; cases hx : Ω.getLocal? x_l <;> simp [hx] at hloan
        rename_i sl; cases sl <;> simp at hloan; rw [SymValCtx.extract?_eq_some_iff] at hloan
        exact Or.inl ⟨x_l, _, hx, hloan ▸ (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C_l (.loanShr ℓ v) ℓ).mpr (Or.inr (by simp [loansInVal])))⟩
      | anonHole u_l C_l =>
        simp only [SymHole.read?] at hloan; cases hu : Ω.getAnon? u_l <;> simp [hu] at hloan
        rw [SymValCtx.extract?_eq_some_iff] at hloan
        exact Or.inr (Or.inl ⟨u_l, _, hu, hloan ▸ (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C_l (.loanShr ℓ v) ℓ).mpr (Or.inr (by simp [loansInVal])))⟩)
    refine ⟨fun w hw p hp hc => by
        obtain ⟨A, hA, hid, ty, hg⟩ := hfAbsF.1 w hw p hp hc; exact ⟨A, habs' ▸ hA, hid, ty, hg⟩,
      ⟨hfAbsF.2.1.1, fun r hr => let ⟨hno, hsum⟩ := hfAbsF.2.1.2 r hr; ⟨fun hc => by
        rcases (mem_allLoans_iff_containsLoan Ω' r.ℓ_root).mpr hc |> hsub_loans r.ℓ_root with rfl | h_in
        · exact hno hℓ_in_Ω
        · exact hno ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp h_in), hsum⟩⟩,
      fun B hB => hfAbsF.2.2.1 B (habs' ▸ hB),
      hfAbsF.2.2.2.mono_abs (by rw [habs'])⟩
  have hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx :=
    ⟨fun C hC => hwire.outerPipeIn_backed C (habs' ▸ hC) |> fun h => fun x hx =>
        let ⟨P, hP, hrest⟩ := h x hx; ⟨P, habs' ▸ hP, hrest⟩,
     fun C hC o r τ hm => let ⟨h1, h2, h3⟩ := hwire.innerIn_backed C (habs' ▸ hC) o r τ hm
        ⟨h1, h2, h3.imp (fun ⟨P, hP, hr⟩ => ⟨P, habs' ▸ hP, hr⟩) (fun ⟨M, hM, hr⟩ => ⟨M, habs' ▸ hM, hr⟩)⟩,
     fun P hP o r τ hm => let ⟨h1, h2, h3⟩ := hwire.innerOut_backed P (habs' ▸ hP) o r τ hm
        ⟨h1, h2, h3.imp (fun ⟨Al, hAl, hr⟩ => ⟨Al, habs' ▸ hAl, hr⟩) (fun ⟨M, hM, hr⟩ => ⟨M, habs' ▸ hM, hr⟩)⟩,
     fun A₁ hA₁ => hwire.loanMut_origin_ty_compat A₁ (habs' ▸ hA₁),
     fun B hB => hwire.borrowMut_origin_inj B (habs' ▸ hB),
     fun Ao hAo ℓ₀ ty he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0⟩ =>
       let ⟨Pt, hPt, hrest⟩ := hwire.innerOut_unsplit_complete_exact Ao (habs' ▸ hAo) ℓ₀ ty he htb r τ hne hcr hgb ⟨P₀, habs' ▸ hP₀, hp0⟩
       ⟨Pt, habs' ▸ hPt, hrest⟩,
     fun P hP hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0⟩ =>
       let ⟨Ct, hCt, hrest⟩ := hwire.innerIn_unreleased_complete_exact P (habs' ▸ hP) hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, habs' ▸ hC₀, hp0⟩
       ⟨Ct, habs' ▸ hCt, hrest⟩⟩
  have hℓ_in_allLoans : ℓ ∈ Ω.allLoans := by
    cases h_loan with
    | localHole x_l C_l =>
      simp only [SymHole.read?] at hloan; cases hx : Ω.getLocal? x_l <;> simp [hx] at hloan
      rename_i sl; cases sl <;> simp at hloan; rw [SymValCtx.extract?_eq_some_iff] at hloan
      exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x_l, _, hx, hloan ▸ (mem_loansInVal_iff ℓ _).mp
        ((mem_loansInVal_plug C_l (.loanShr ℓ v) ℓ).mpr (Or.inr (by simp [loansInVal])))⟩)
    | anonHole u_l C_l =>
      simp only [SymHole.read?] at hloan; cases hu : Ω.getAnon? u_l <;> simp [hu] at hloan
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u_l, _, hu, hloan ▸ (mem_loansInVal_iff ℓ _).mp
        ((mem_loansInVal_plug C_l (.loanShr ℓ v) ℓ).mpr (Or.inr (by simp [loansInVal])))⟩))
  have hsub_loans_strict : ∀ ℓ', ℓ' ∈ Ω'.allLoans → ℓ' ∈ Ω.allLoans := fun ℓ' hm =>
    (hsub_loans ℓ' hm).elim (fun he => he ▸ hℓ_in_allLoans) id
  have hcompat_plug : ∀ (ℓ₀ : LLBC.Loan) (τ₂ : SymTy) (C : SymValCtx) (a b : SymVal),
      (∀ t, b.containsLoanMut ℓ₀ = true → a.containsLoanMut ℓ₀ = true ∨ ℓ₀ = ℓ) →
      ℓ₀ ≠ ℓ →
      valLoanMutCompat ℓ₀ τ₂ (C.plug a) = true →
      (a = .borrowRes ℓ ty_bor ∧ b = .borrowMut ℓ v_bor ∨ a = .loanShr ℓ v ∧ b = .loanMut ℓ ty_loan) →
      valLoanMutCompat ℓ₀ τ₂ (C.plug b) = true := by
    intro ℓ₀ τ₂ C a b _ hne h0 hab
    induction C with
    | hole =>
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hno_loans : v_bor.hasLoans = false := by
          cases h : v_bor.hasLoans | false => rfl | true =>
            exfalso; obtain ⟨ℓ', hc⟩ := SymVal.exists_containsLoan_of_hasLoans h
            rw [hv_sub_loan, SymVal.containsLoan_false_of_hasLoans hv_nol] at hc; cases hc
        have hcompat_nol : ∀ (w : SymVal), w.hasLoans = false → valLoanMutCompat ℓ₀ τ₂ w = true := by
          intro w hw; induction w using SymVal.ind with
          | loanMut _ _ => simp [SymVal.hasLoans] at hw
          | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
            simpa [valLoanMutCompat] using ih (by simpa [SymVal.hasLoans] using hw)
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
              rw [SymVal.hasLoans, List.any_eq_false] at hw
              exact Bool.eq_false_iff.mpr fun ht => hw ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
            have hl : ∀ gs : List SymVal, (∀ g ∈ gs, valLoanMutCompat ℓ₀ τ₂ g = true) → valListLoanMutCompat ℓ₀ τ₂ gs = true := by
              intro gs hgs; induction gs with | nil => rfl | cons g gs' ihg => simp [valListLoanMutCompat, hgs g (.head _), ihg fun z hz => hgs z (.tail _ hz)]
            simpa [valLoanMutCompat] using hl fs fun f hf => ih f hf (hfl f hf)
          | _ => simp [valLoanMutCompat]
        exact hcompat_nol v_bor hno_loans
      · simp [valLoanMutCompat, beq_false_of_ne hne.symm]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, valLoanMutCompat] using ih (by simpa [SymValCtx.plug, valLoanMutCompat] using h0)
    | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
      have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
        intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
      simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
      intro f hf; simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hp | rfl | hp
      · exact h0 f (List.mem_append_left _ hp)
      · exact ih (h0 _ (by simp))
      · exact h0 f (List.mem_append_right _ (.tail _ hp))
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag' : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
      wit.ectx wit.edges wit.F_abs Ω' env_exec := by
    unfold InterpAbsDag; isplitr
    · ipureintro
      refine ⟨by simp only [EdgeResCtxWF, SymState.AbsIdFresh, habs'] at hwc ⊢; exact hwc,
        by simp only [HandoffEdgesWF, habs'] at hwe ⊢; exact hwe, hEnv,
        fun σ r τ₁ τ₂ h1 h2 => hcoh_d σ r τ₁ τ₂ (hsub_proj σ r τ₁ h1) (hsub_proj σ r τ₂ h2),
        fun A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv => ?_,
        hsr_d.mono_active hsub_loans_strict,
        fun aid haid => hfr_d aid (by simpa [SymState.AbsIdFresh, habs'] using haid),
        fun ℓ' hℓ' => hio_d ℓ' (hsub_loans_strict ℓ' hℓ'),
        by simpa [habs'] using hwu_d, by simpa [habs'] using hru_d⟩
      rw [habs'] at hA₁
      obtain ⟨τ₂, hpt, hcomp_d, hwf_sl, hmatch⟩ := hmut_d A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
      have hne_ℓ : ℓ₀ ≠ ℓ := fun heq_l => by
        subst heq_l
        have hcs : Ω.containsLoanShr ℓ₀ := by
          cases h_loan with
          | localHole x_l C_l =>
            simp only [SymHole.read?] at hloan; cases hx : Ω.getLocal? x_l <;> simp [hx] at hloan
            rename_i sl; cases sl <;> simp at hloan; rw [SymValCtx.extract?_eq_some_iff] at hloan
            exact Or.inl ⟨x_l, _, hx, hloan ▸ (mem_shrLoansInVal_iff ℓ₀ _).mp ((mem_shrLoansInVal_plug C_l (.loanShr ℓ₀ v) ℓ₀).mpr (Or.inr (by simp [shrLoansInVal])))⟩
          | anonHole u_l C_l =>
            simp only [SymHole.read?] at hloan; cases hu : Ω.getAnon? u_l <;> simp [hu] at hloan
            rw [SymValCtx.extract?_eq_some_iff] at hloan
            exact Or.inr (Or.inl ⟨u_l, _, hu, hloan ▸ (mem_shrLoansInVal_iff ℓ₀ _).mp ((mem_shrLoansInVal_plug C_l (.loanShr ℓ₀ v) ℓ₀).mpr (Or.inr (by simp [shrLoansInVal])))⟩)
        have hcb : Ω.containsBorrowMut ℓ₀ :=
          Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨e₁, he₁, by subst heq; simp [AbsProjEntry.containsBorrowMut]⟩⟩)
        exact (hwf.partialWF.noMixedLoans ℓ₀ hcs).2 hcb
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ((hsub_lmAt ℓ₀ ty hty).elim (fun ⟨heq', _⟩ => absurd heq' hne_ℓ) id)⟩
      unfold loanMutEraseTyCompat at hcomp_d ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp_d ⊢
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u', vu'⟩ hu' => ?_⟩, by simpa [habs'] using hcomp_d.2⟩
      · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
        cases sy with
        | dead _ => rfl
        | live vy =>
          rcases hmem_loc_or y vy hy with hy' | ⟨C_b, _, hy_b, rfl⟩ | ⟨C_l, _, hy_l, rfl⟩
          · exact hcomp_d.1.1 (y, .live vy) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live vy)).mp hy')
          · exact hcompat_plug ℓ₀ τ₂ C_b (.borrowRes ℓ ty_bor) (.borrowMut ℓ v_bor) (fun _ h => Or.inr hne_ℓ) hne_ℓ
              (hcomp_d.1.1 (y, .live _) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live _)).mp hy_b)) (Or.inl ⟨rfl, rfl⟩)
          · exact hcompat_plug ℓ₀ τ₂ C_l (.loanShr ℓ v) (.loanMut ℓ ty_loan) (fun _ h => Or.inr hne_ℓ) hne_ℓ
              (hcomp_d.1.1 (y, .live _) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live _)).mp hy_l)) (Or.inr ⟨rfl, rfl⟩)
      · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu'
        rcases hmem_an_or u' vu' hu' with hu₀ | ⟨C_b, _, hu_b, rfl⟩ | ⟨C_l, _, hu_l, rfl⟩
        · exact hcomp_d.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu₀)
        · exact hcompat_plug ℓ₀ τ₂ C_b (.borrowRes ℓ ty_bor) (.borrowMut ℓ v_bor) (fun _ h => Or.inr hne_ℓ) hne_ℓ
            (hcomp_d.1.2 (u', _) ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu_b)) (Or.inl ⟨rfl, rfl⟩)
        · exact hcompat_plug ℓ₀ τ₂ C_l (.loanShr ℓ v) (.loanMut ℓ ty_loan) (fun _ h => Or.inr hne_ℓ) hne_ℓ
            (hcomp_d.1.2 (u', _) ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu_l)) (Or.inr ⟨rfl, rfl⟩)
    · rw [habs']; iexact HdagL
  rw [CharonStateInterp_unfold]
  iexists { wit with F_loc := F_loc', F_anon := F_anon', llbcLoc := llbcLoc', llbcAnon := llbcAnon',
    ledger := ledger', absLedger := absLedger', statRes := hstatRes', dynStatRes := dynStatRes',
    localShrSide := wit.localShrSide.eraseRoot ℓ }
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habs_cov', hsymBF, hfAbsF', hExt'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc']; · iexact Hloc'
  isplitl [Han']; · iexact Han'
  isplitl [Hpoly']; · iexact Hpoly'
  isplitl [HanonMut']; · iexact HanonMut'
  isplitr; · iexact Hbdp'
  isplitl [hdag']; · iexact hdag'
  isplitl [HshrDag]; · unfold InterpAbsShrDagEager; rw [habs']; exact HshrDag
  isplitl [Hbag']; · exact Hbag'
  isplitl [Hled']; · exact Hled'
  isplitl [HabsLed]; · iapply hAbsLed'; exact HabsLed
  isplitl [Hstat]; · exact Hstat
  isplitl [Hdyn]; · iapply hDyn; exact Hdyn
  iframe Hcomp Hlb Hret

end ActivateResBorHelpers

end Aeneas.IrisWP
