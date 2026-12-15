/-
  Phase-2 Mutable-Loan Lifecycle Core Algebra, Two-Hole Repack, & Bridge Helpers
  (`Aeneas.IrisWP.CharonStateOpsBorrowsMutCore`, Milestone `M48`).

  Core companion module imported by `CharonStateOpsBorrowsMut` (so every Phase-2 borrow
  module stays strictly `≤ 3,450` LoC, `0` `sorry`, `0` banned tokens):
  - **Section 1.1 (`endMutLoan` Pure Disjointness, Back-Inclusion, Frac Sums, & `absHole` `C = .hole`)**:
      `cs_endMutLoanLocal_disjoint_roots`, `cs_endMutLoanLocal_back_sub`,
      `cs_endMutLoanLocal_fracSums`, `cs_endMutLoanAbs_pure_hole`.
  - **Section 1.2 (`BoxDerefPtrCoherence`, `AnonValMutPayloads` Focus, `ownPlace` / `.nestedShell` Bridges,
      & Unsize Coherence)**:
      `cs_boxDerefPtrCoherence_of_hole_write_mutBor_bot`,
      `cs_anonValMutPayloads_hole_focus_acc`,
      `cs_ownPlace_borrowMut_extract_and_bot`,
      `cs_nestedShell_to_ownPlace_unsized`,
      `cs_unsize_symCoherence_upd`, `cs_unsize_symBCoherence_upd`.
  - **Section 1.3 (`CharonMutWf` & Shared `cs_endMutLoanLocal_repack_state`)**:
      Strict `CharonStateInterpBody`-guarded runtime extraction (`CharonMutRuntimeInv`, ZERO
      bare `∀ wit` or `∀ Γ_symB`) + 20-conjunct `CharonStateInterp` repack for `#8/#9/#10`.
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

/-! ## Section 1.1: Pure Disjointness, Back-Inclusion, & `Rat` Frac-Sum Conservation -/

section MutPureHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cm_list_any_true {P : SymVal → Bool} {fs : List SymVal}
    (h : fs.attach.any (fun ⟨f, _⟩ => P f) = true) : ∃ f ∈ fs, P f = true := by
  rw [List.any_eq_true] at h
  obtain ⟨⟨f, hf⟩, _, hp⟩ := h
  exact ⟨f, hf, hp⟩

private theorem cm_list_any_mk {P : SymVal → Bool} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (hp : P f = true) :
    fs.attach.any (fun ⟨g, _⟩ => P g) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hp⟩

private theorem cm_plug_ind_sub (P : SymVal → Prop)
    (h_box : ∀ {inner}, P (.box inner) → P inner)
    (h_bm : ∀ {ℓ' inner}, P (.borrowMut ℓ' inner) → P inner)
    (h_ls : ∀ {ℓ' snap}, P (.loanShr ℓ' snap) → P snap)
    (h_tup : ∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f)
    (h_var : ∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f)
    (h_arr : ∀ {et es}, P (.array et es) → ∃ e ∈ es, P e)
    (h_sl : ∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e)
    (mk_box : ∀ {inner}, P inner → P (.box inner))
    (mk_bm : ∀ {ℓ' inner}, P inner → P (.borrowMut ℓ' inner))
    (mk_ls : ∀ {ℓ' snap}, P snap → P (.loanShr ℓ' snap))
    (mk_tup : ∀ {fs f}, f ∈ fs → P f → P (.tuple fs))
    (mk_var : ∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs))
    (mk_arr : ∀ {et es e}, e ∈ es → P e → P (.array et es))
    (mk_sl : ∀ {et es e}, e ∈ es → P e → P (.slice et es))
    {v₁ v₂ : SymVal} (hv : P v₁ → P v₂) :
    ∀ C : SymValCtx, P (C.plug v₁) → P (C.plug v₂)
  | .hole, hp => hv hp
  | .box C', hp => mk_box (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' (h_box hp))
  | .borrowMut _ C', hp => mk_bm (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' (h_bm hp))
  | .loanShr _ C', hp => mk_ls (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' (h_ls hp))
  | .tuple pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_tup hp
    rcases List.mem_append.mp hf with h1 | h2
    · exact mk_tup (List.mem_append_left _ h1) hpf
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact mk_tup (by simp) (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' hpf)
      · exact mk_tup (List.mem_append_right _ (.tail _ h3)) hpf
  | .variant tid vid disc pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_var hp
    rcases List.mem_append.mp hf with h1 | h2
    · exact mk_var (List.mem_append_left _ h1) hpf
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact mk_var (by simp) (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' hpf)
      · exact mk_var (List.mem_append_right _ (.tail _ h3)) hpf
  | .array et pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_arr hp
    rcases List.mem_append.mp hf with h1 | h2
    · exact mk_arr (List.mem_append_left _ h1) hpf
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact mk_arr (by simp) (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' hpf)
      · exact mk_arr (List.mem_append_right _ (.tail _ h3)) hpf
  | .slice et pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_sl hp
    rcases List.mem_append.mp hf with h1 | h2
    · exact mk_sl (List.mem_append_left _ h1) hpf
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact mk_sl (by simp) (cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hv C' hpf)
      · exact mk_sl (List.mem_append_right _ (.tail _ h3)) hpf

private theorem cm_ctx_plug_borrowMut_bot_ne_loanMut {ℓ : LLBC.Loan} {v_in w_old : SymVal}
    {ty ty_b : SymTy} :
    ∀ (C₁ C₂ : SymValCtx),
      C₁.plug (.borrowMut ℓ v_in) = C₂.plug (.loanMut ℓ ty) →
      C₁.plug (.bot ty_b) = C₂.plug w_old → False := by
  intro C₁; induction C₁ with
  | hole =>
    intro C₂ h1 h2
    cases C₂ with
    | hole => cases h1
    | _ => simp [SymValCtx.plug] at h2
  | box C₁' ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | box C₂' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at h1 h2
      exact ih C₂' h1 h2
    | _ => simp [SymValCtx.plug] at h1
  | borrowMut ℓ' C₁' ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | borrowMut ℓ'' C₂' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at h1 h2
      exact ih C₂' h1.2 h2.2
    | _ => simp [SymValCtx.plug] at h1
  | loanShr ℓ' C₁' ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | loanShr ℓ'' C₂' =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h1 h2
      exact ih C₂' h1.2 h2.2
    | _ => simp [SymValCtx.plug] at h1
  | tuple pre₁ C₁' post₁ ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | tuple pre₂ C₂' post₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at h1 h2
      by_cases hlt1 : pre₁.length < pre₂.length
      · have he1 : C₁'.plug (.borrowMut ℓ v_in) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h1
          simp [hlt1] at this; exact this
        have he2 : C₁'.plug (.bot ty_b) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h2
          simp [hlt1] at this; exact this
        have hEq := C₁'.plug_inj (he1.trans he2.symm); cases hEq
      · by_cases hlt2 : pre₂.length < pre₁.length
        · have h12 := congrArg (fun xs => xs[pre₁.length]?) h1
          have h22 := congrArg (fun xs => xs[pre₁.length]?) h2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h12 h22
          have hge : pre₂.length ≤ pre₁.length := Nat.le_of_lt hlt2
          rw [List.getElem?_append_right hge] at h12 h22
          cases hdiff : pre₁.length - pre₂.length with
          | zero => omega
          | succ k =>
            rw [hdiff] at h12 h22
            simp only [List.getElem?_cons_succ] at h12 h22
            have heq_p := Option.some.inj (h12.trans h22.symm)
            have hEq := C₁'.plug_inj heq_p; cases hEq
        · have hlen : pre₁.length = pre₂.length := by omega
          have hmid1 := congrArg (fun xs => xs[pre₁.length]?) h1
          have hmid2 := congrArg (fun xs => xs[pre₁.length]?) h2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            hlen, List.getElem?_append_right (Nat.le_refl _)] at hmid1 hmid2
          exact ih C₂' (Option.some.inj hmid1) (Option.some.inj hmid2)
    | _ => simp [SymValCtx.plug] at h1
  | variant tid vid disc pre₁ C₁' post₁ ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | variant tid' vid' disc' pre₂ C₂' post₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl, h1⟩; rcases h2 with ⟨_, _, _, h2⟩
      by_cases hlt1 : pre₁.length < pre₂.length
      · have he1 : C₁'.plug (.borrowMut ℓ v_in) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h1; simp [hlt1] at this; exact this
        have he2 : C₁'.plug (.bot ty_b) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h2; simp [hlt1] at this; exact this
        have hEq := C₁'.plug_inj (he1.trans he2.symm); cases hEq
      · by_cases hlt2 : pre₂.length < pre₁.length
        · have h12 := congrArg (fun xs => xs[pre₁.length]?) h1
          have h22 := congrArg (fun xs => xs[pre₁.length]?) h2
          have hge : pre₂.length ≤ pre₁.length := Nat.le_of_lt hlt2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h12 h22
          rw [List.getElem?_append_right hge] at h12 h22
          cases hdiff : pre₁.length - pre₂.length with
          | zero => omega
          | succ k =>
            rw [hdiff] at h12 h22; simp only [List.getElem?_cons_succ] at h12 h22
            have hEq := C₁'.plug_inj (Option.some.inj (h12.trans h22.symm)); cases hEq
        · have hlen : pre₁.length = pre₂.length := by omega
          have hmid1 := congrArg (fun xs => xs[pre₁.length]?) h1
          have hmid2 := congrArg (fun xs => xs[pre₁.length]?) h2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            hlen, List.getElem?_append_right (Nat.le_refl _)] at hmid1 hmid2
          exact ih C₂' (Option.some.inj hmid1) (Option.some.inj hmid2)
    | _ => simp [SymValCtx.plug] at h1
  | array et pre₁ C₁' post₁ ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | array et' pre₂ C₂' post₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at h1 h2
      rcases h1 with ⟨rfl, h1⟩; rcases h2 with ⟨_, h2⟩
      by_cases hlt1 : pre₁.length < pre₂.length
      · have he1 : C₁'.plug (.borrowMut ℓ v_in) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h1; simp [hlt1] at this; exact this
        have he2 : C₁'.plug (.bot ty_b) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h2; simp [hlt1] at this; exact this
        have hEq := C₁'.plug_inj (he1.trans he2.symm); cases hEq
      · by_cases hlt2 : pre₂.length < pre₁.length
        · have h12 := congrArg (fun xs => xs[pre₁.length]?) h1
          have h22 := congrArg (fun xs => xs[pre₁.length]?) h2
          have hge : pre₂.length ≤ pre₁.length := Nat.le_of_lt hlt2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h12 h22
          rw [List.getElem?_append_right hge] at h12 h22
          cases hdiff : pre₁.length - pre₂.length with
          | zero => omega
          | succ k =>
            rw [hdiff] at h12 h22; simp only [List.getElem?_cons_succ] at h12 h22
            have hEq := C₁'.plug_inj (Option.some.inj (h12.trans h22.symm)); cases hEq
        · have hlen : pre₁.length = pre₂.length := by omega
          have hmid1 := congrArg (fun xs => xs[pre₁.length]?) h1
          have hmid2 := congrArg (fun xs => xs[pre₁.length]?) h2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            hlen, List.getElem?_append_right (Nat.le_refl _)] at hmid1 hmid2
          exact ih C₂' (Option.some.inj hmid1) (Option.some.inj hmid2)
    | _ => simp [SymValCtx.plug] at h1
  | slice et pre₁ C₁' post₁ ih =>
    intro C₂ h1 h2; cases C₂ with
    | hole => simp [SymValCtx.plug] at h1
    | slice et' pre₂ C₂' post₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at h1 h2
      rcases h1 with ⟨rfl, h1⟩; rcases h2 with ⟨_, h2⟩
      by_cases hlt1 : pre₁.length < pre₂.length
      · have he1 : C₁'.plug (.borrowMut ℓ v_in) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h1; simp [hlt1] at this; exact this
        have he2 : C₁'.plug (.bot ty_b) = pre₂[pre₁.length] := by
          have := congrArg (fun xs => xs[pre₁.length]?) h2; simp [hlt1] at this; exact this
        have hEq := C₁'.plug_inj (he1.trans he2.symm); cases hEq
      · by_cases hlt2 : pre₂.length < pre₁.length
        · have h12 := congrArg (fun xs => xs[pre₁.length]?) h1
          have h22 := congrArg (fun xs => xs[pre₁.length]?) h2
          have hge : pre₂.length ≤ pre₁.length := Nat.le_of_lt hlt2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h12 h22
          rw [List.getElem?_append_right hge] at h12 h22
          cases hdiff : pre₁.length - pre₂.length with
          | zero => omega
          | succ k =>
            rw [hdiff] at h12 h22; simp only [List.getElem?_cons_succ] at h12 h22
            have hEq := C₁'.plug_inj (Option.some.inj (h12.trans h22.symm)); cases hEq
        · have hlen : pre₁.length = pre₂.length := by omega
          have hmid1 := congrArg (fun xs => xs[pre₁.length]?) h1
          have hmid2 := congrArg (fun xs => xs[pre₁.length]?) h2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            hlen, List.getElem?_append_right (Nat.le_refl _)] at hmid1 hmid2
          exact ih C₂' (Option.some.inj hmid1) (Option.some.inj hmid2)
    | _ => simp [SymValCtx.plug] at h1

/-- In `endMutLoanLocal`, `h_bor` and `h_loan = .symHole hl` never share a local `x` or anon `u` root. -/
theorem cs_endMutLoanLocal_disjoint_roots
    {Ω Ω₁ Ω' : SymState} {h_bor hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloan : hl.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : hl.write? Ω₁ v_out = some Ω') :
    (∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y) ∧
    (∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w) ∧
    hl.read? Ω₁ = some (.loanMut ℓ ty) := by
  have hdisj_loc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y := by
    intro x y C₁ C₂ hb hl_eq hxy; subst hb hl_eq hxy
    simp only [SymHole.read?, SymHole.write?] at hbor hloan hupd₁ hupd₂
    cases hx : Ω.getLocal? x <;> simp [hx] at hbor hloan hupd₁
    rename_i sl; cases sl <;> simp at hbor hloan hupd₁
    rw [SymValCtx.extract?_eq_some_iff] at hbor hloan
    rw [← hupd₁, SymState.getLocal?_setLocal_self] at hupd₂
    cases hext : C₂.extract? (C₁.plug (.bot (.ref .erased ty .Mut))) with
    | none => simp [hext] at hupd₂
    | some w_old =>
      rw [SymValCtx.extract?_eq_some_iff] at hext
      exact cm_ctx_plug_borrowMut_bot_ne_loanMut C₁ C₂ (hbor.symm.trans hloan) hext
  have hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w := by
    intro u w C₁ C₂ hb hl_eq huw; subst hb hl_eq huw
    simp only [SymHole.read?, SymHole.write?] at hbor hloan hupd₁ hupd₂
    cases hu : Ω.getAnon? u <;> simp [hu] at hbor hloan hupd₁
    rw [SymValCtx.extract?_eq_some_iff] at hbor hloan
    rw [← hupd₁, SymState.getAnon?_setAnon_self] at hupd₂
    cases hext : C₂.extract? (C₁.plug (.bot (.ref .erased ty .Mut))) with
    | none => simp [hext] at hupd₂
    | some w_old =>
      rw [SymValCtx.extract?_eq_some_iff] at hext
      exact cm_ctx_plug_borrowMut_bot_ne_loanMut C₁ C₂ (hbor.symm.trans hloan) hext
  have hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty) := by
    cases h_bor with
    | localHole x C₁ =>
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hx : Ω.getLocal? x <;> simp [hx] at hbor hupd₁
      rename_i sl; cases sl <;> simp at hbor hupd₁
      cases hl with
      | localHole y C₂ =>
        have hne := hdisj_loc x y C₁ C₂ rfl rfl
        rw [← hupd₁, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ hne.symm]; exact hloan
      | anonHole _ _ => rw [← hupd₁]; exact hloan
    | anonHole u C₁ =>
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hu : Ω.getAnon? u <;> simp [hu] at hbor hupd₁
      cases hl with
      | localHole _ _ => rw [← hupd₁]; exact hloan
      | anonHole w C₂ =>
        have hne := hdisj_an u w C₁ C₂ rfl rfl
        rw [← hupd₁, SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ hne.symm]; exact hloan
  exact ⟨hdisj_loc, hdisj_an, hloan_mid⟩

private theorem cm_coerce_containsSym_sub {ty : SymTy} {v_in v_out : SymVal}
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) :
    (∀ s, v_out.containsSym s = true → v_in.containsSym s = true) ∧
    (∀ σ, v_out.containsSymB σ = true → v_in.containsSymB σ = true) ∧
    (∀ ℓ, v_out.containsLoan ℓ = true → v_in.containsLoan ℓ = true) ∧
    (∀ ℓ, v_out.containsLoanShr ℓ = true → v_in.containsLoanShr ℓ = true) ∧
    (∀ ℓ, v_out.containsBorrowShrRes ℓ = true → v_in.containsBorrowShrRes ℓ = true) ∧
    (∀ s τ₀, symValContainsSymTy s τ₀ v_out → symValContainsSymTy s τ₀ v_in) ∧
    (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ v_out → symValContainsSymBTy σ₀ τ₀ v_in) ∧
    (∀ ℓ τ₀, symValContainsBorrowShrTy ℓ τ₀ v_out → symValContainsBorrowShrTy ℓ τ₀ v_in) ∧
    (∀ ℓ τ₀, symValContainsBorrowResTy ℓ τ₀ v_out → symValContainsBorrowResTy ℓ τ₀ v_in) ∧
    (∀ ℓ τ₀, SymValHasLoanMutAt ℓ τ₀ v_out → SymValHasLoanMutAt ℓ τ₀ v_in) ∧
    (∀ σ τ₀, SymValProjTyAt σ τ₀ v_out → SymValProjTyAt σ τ₀ v_in) := by
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  · refine ⟨fun s h => h, fun σ h => h, fun ℓ h => h, fun ℓ h => h, fun ℓ h => h,
      fun s τ₀ h => ?_, fun σ₀ τ₀ h => ?_, fun ℓ τ₀ h => ?_, fun ℓ τ₀ h => ?_, fun ℓ τ₀ h => ?_, fun σ τ₀ h => ?_⟩
    · cases h with | array hm h' => exact .slice hm h'
    · cases h with | array hm h' => exact .slice hm h'
    · cases h with | array hm h' => exact .slice hm h'
    · cases h with | array hm h' => exact .slice hm h'
    · cases h with | array hm h' => exact .slice hm h'
    · cases h with | array hm h' => exact .slice hm h'

private theorem cm_plug_val_borrowShr_mem {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan}
    (hc : v.containsBorrowShr ℓ = true) : (C.plug v).containsBorrowShr ℓ = true := by
  induction C with
  | hole => exact hc
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsBorrowShr] using ih
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, by simp, ih⟩

private theorem cm_coerce_containsBorrowShr_iff {ty : SymTy} {v_in v_out : SymVal}
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) (ℓ : LLBC.Loan) :
    v_out.containsBorrowShr ℓ = true ↔ v_in.containsBorrowShr ℓ = true := by
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · exact Iff.rfl
  · simp [SymVal.containsBorrowShr]

/-- Back-inclusion and preservation lemmas across 2-step `endMutLoanLocal` (`Ω → Ω₁ → Ω'`). -/
theorem cs_endMutLoanLocal_back_sub
    {Ω Ω₁ Ω' : SymState} {h_bor hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloan : hl.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : hl.insideLoanShr = false)
    (hnotInBorShr : h_bor.insideLoanShr = false)
    (hv_nol : v_in.hasLoans = false)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hdisj_loc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y)
    (hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w) :
    Ω'.abs = Ω.abs ∧
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ s, s ∈ Ω'.allSyms → s ∈ Ω.allSyms) ∧
    (∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) ∧
    (∀ s τ₀, SymStateContainsEnvSymTy Ω' s τ₀ → SymStateContainsEnvSymTy Ω s τ₀) ∧
    (∀ σ τ₀, SymStateContainsEnvSymBTy Ω' σ τ₀ → SymStateContainsEnvSymBTy Ω σ τ₀) ∧
    (∀ ℓ', ℓ' ∈ Ω'.allLoans → ℓ' ∈ Ω.allLoans) ∧
    (∀ ℓ', Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ') ∧
    (∀ ℓ', Ω'.containsBorrowShrRes ℓ' → Ω.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ') ∧
    (∀ ℓ', AbsHostedLoanShr Ω' ℓ' → AbsHostedLoanShr Ω ℓ') ∧
    (∀ ℓ' ty', hasLoanMutAt Ω' ℓ' ty' → hasLoanMutAt Ω ℓ' ty') ∧
    (∀ σ r τ', projTyAt Ω' σ r τ' → projTyAt Ω σ r τ') ∧
    (∀ ℓ' ty', SymStateContainsBorrowShrTy Ω' ℓ' ty' → SymStateContainsBorrowShrTy Ω ℓ' ty') ∧
    (∀ ℓ' ty', SymStateContainsBorrowResTy Ω' ℓ' ty' → SymStateContainsBorrowResTy Ω ℓ' ty') ∧
    (∀ ℓ', SymStateContainsBorrowShr Ω ℓ' → SymStateContainsBorrowShr Ω' ℓ') ∧
    (∀ ℓ' t₁ sn₁, findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁)) ∧
    (∀ ℓ' (C : SymValCtx) (τ₂ : SymTy),
      valLoanMutCompat ℓ' τ₂ (C.plug (.borrowMut ℓ v_in)) = true →
      valLoanMutCompat ℓ' τ₂ (C.plug (.bot (.ref .erased ty .Mut))) = true) := by
  have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
  have habs' : Ω'.abs = Ω.abs := (SymHole.write?_abs_eq hupd₂).trans habs₁
  have hstat₁ : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd₁
  have hstat' : Ω'.staticLoans = Ω.staticLoans := (SymHole.write?_staticLoans_eq hupd₂).trans hstat₁
  obtain ⟨hc_sym, hc_symB, hc_loan, hc_lshr, hc_bsr, hc_symTy, hc_symBTy, hc_bsTy, hc_brTy, hc_lmAt, hc_proj⟩ :=
    cm_coerce_containsSym_sub hcoerce
  have hv_out_nol : v_out.hasLoans = false := (coerceEndedMutVal_hasLoans hcoerce).trans hv_nol
  have hnol_vout : ∀ ℓ', v_out.containsLoan ℓ' = false := fun ℓ' => SymVal.containsLoan_false_of_hasLoans hv_out_nol
  have h_merge : ∀ {P : SymVal → Prop},
      (∀ {inner}, P (.box inner) → P inner) →
      (∀ {ℓ' inner}, P (.borrowMut ℓ' inner) → P inner) →
      (∀ {ℓ' snap}, P (.loanShr ℓ' snap) → P snap) →
      (∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f) →
      (∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f) →
      (∀ {et es}, P (.array et es) → ∃ e ∈ es, P e) →
      (∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e) →
      (∀ {inner}, P inner → P (.box inner)) →
      (∀ {ℓ' inner}, P inner → P (.borrowMut ℓ' inner)) →
      (∀ {ℓ' snap}, P snap → P (.loanShr ℓ' snap)) →
      (∀ {fs f}, f ∈ fs → P f → P (.tuple fs)) →
      (∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs)) →
      (∀ {et es e}, e ∈ es → P e → P (.array et es)) →
      (∀ {et es e}, e ∈ es → P e → P (.slice et es)) →
      (∀ P_abs : RegionAbs → Prop, ∀ P_st : Prop,
        (∀ A ∈ Ω'.abs, P_abs A → P_abs A) →
        ¬ P (.bot (.ref .erased ty .Mut)) →
        (P v_out → P (.borrowMut ℓ v_in)) →
        ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω'.getAnon? u = some vu ∧ P vu) ∨ P_st ∨ (∃ A ∈ Ω'.abs, P_abs A)) →
        ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω.getAnon? u = some vu ∧ P vu) ∨ P_st ∨ (∃ A ∈ Ω.abs, P_abs A))) := by
    intro P h_box h_bm h_ls h_tup h_var h_arr h_sl mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl
      P_abs P_st habs_p hnot_bot hvo_vin hm
    have hind := fun {v_a v_b} (hend : P v_a → P v_b) =>
      cm_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hend
    have hsplit_bot : ∀ (C : SymValCtx) (v_m : SymVal),
        P (C.plug v_m) → P v_m ∨ P (C.plug (.bot (.ref .erased ty .Mut))) := fun C v_m hpc => by
      induction C with
      | hole => exact Or.inl hpc
      | box _ ih => exact (ih (h_box hpc)).imp id mk_box
      | borrowMut _ _ ih => exact (ih (h_bm hpc)).imp id mk_bm
      | loanShr _ _ ih => exact (ih (h_ls hpc)).imp id mk_ls
      | tuple pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_tup hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inr (mk_tup (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp id (mk_tup (by simp))
          · exact Or.inr (mk_tup (List.mem_append_right _ (.tail _ h3)) hpf)
      | variant _ _ _ pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_var hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inr (mk_var (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp id (mk_var (by simp))
          · exact Or.inr (mk_var (List.mem_append_right _ (.tail _ h3)) hpf)
      | array _ pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_arr hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inr (mk_arr (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp id (mk_arr (by simp))
          · exact Or.inr (mk_arr (List.mem_append_right _ (.tail _ h3)) hpf)
      | slice _ pre _ post ih =>
        obtain ⟨f, hf, hpf⟩ := h_sl hpc; rcases List.mem_append.mp hf with h1 | h2
        · exact Or.inr (mk_sl (List.mem_append_left _ h1) hpf)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact (ih hpf).imp id (mk_sl (by simp))
          · exact Or.inr (mk_sl (List.mem_append_right _ (.tail _ h3)) hpf)
    have hput_bor : P v_out → (∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω.getAnon? u = some vu ∧ P vu) := fun hpv => by
      have hp_bm := mk_bm (hvo_vin hpv)
      cases h_bor with
      | localHole x_b C_b =>
        simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x_b <;> simp [hx] at hbor
        rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor
        exact Or.inl ⟨x_b, _, hx, hbor ▸ hind (fun _ => hp_bm) C_b hp_bm⟩
      | anonHole u_b C_b =>
        simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u_b <;> simp [hu] at hbor
        rw [SymValCtx.extract?_eq_some_iff] at hbor
        exact Or.inr ⟨u_b, _, hu, hbor ▸ hind (fun _ => hp_bm) C_b hp_bm⟩
    have hstep1 : ((∃ y vy, Ω₁.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u, ∃ vu, Ω₁.getAnon? u = some vu ∧ P vu) ∨ P_st ∨ (∃ A ∈ Ω₁.abs, P_abs A)) →
        ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω.getAnon? u = some vu ∧ P vu) ∨ P_st ∨ (∃ A ∈ Ω.abs, P_abs A)) := by
      rintro (⟨y, vy, hy, hpy⟩ | ⟨u, vu, hu, hpu⟩ | hst | ⟨A, hA, hpa⟩)
      · rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, hbx, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
        · by_cases hyx : y = x_b
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
            rcases hsplit_bot h_bor.ctx (.bot (.ref .erased ty .Mut)) hpy with hbot | hctx
            · exact absurd hbot hnot_bot
            · exact Or.inl ⟨y, _, hx, hroot ▸ hind (fun h => absurd h hnot_bot) h_bor.ctx hctx⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hpy⟩
        · exact Or.inl ⟨y, vy, hy, hpy⟩
      · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, hbu, hu, hroot, rfl⟩
        · exact Or.inr (Or.inl ⟨u, vu, hu, hpu⟩)
        · by_cases huu : u = u_b
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            rcases hsplit_bot h_bor.ctx (.bot (.ref .erased ty .Mut)) hpu with hbot | hctx
            · exact absurd hbot hnot_bot
            · exact Or.inr (Or.inl ⟨u, _, hu, hroot ▸ hind (fun h => absurd h hnot_bot) h_bor.ctx hctx⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu; exact Or.inr (Or.inl ⟨u, vu, hu, hpu⟩)
      · exact Or.inr (Or.inr (Or.inl hst))
      · exact Or.inr (Or.inr (Or.inr ⟨A, habs₁ ▸ hA, hpa⟩))
    rcases hm with ⟨y, vy, hy, hpy⟩ | ⟨u, vu, hu, hpu⟩ | hst | ⟨A, hA, hpa⟩
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, hlx, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hyx : y = x_l
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          rcases hsplit_bot hl.ctx v_out hpy with hvo | hctx
          · exact (hput_bor hvo).elim Or.inl (fun h => Or.inr (Or.inl h))
          · exact hstep1 (Or.inl ⟨y, _, hx, hroot ▸ hind (fun h => absurd h hnot_bot) hl.ctx hctx⟩)
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact hstep1 (Or.inl ⟨y, vy, hy, hpy⟩)
      · exact hstep1 (Or.inl ⟨y, vy, hy, hpy⟩)
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, hu, hroot, rfl⟩
      · exact hstep1 (Or.inr (Or.inl ⟨u, vu, hu, hpu⟩))
      · by_cases huu : u = u_l
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          rcases hsplit_bot hl.ctx v_out hpu with hvo | hctx
          · exact (hput_bor hvo).elim Or.inl (fun h => Or.inr (Or.inl h))
          · exact hstep1 (Or.inr (Or.inl ⟨u, _, hu, hroot ▸ hind (fun h => absurd h hnot_bot) hl.ctx hctx⟩))
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm huu)] at hu; exact hstep1 (Or.inr (Or.inl ⟨u, vu, hu, hpu⟩))
    · exact hstep1 (Or.inr (Or.inr (Or.inl hst)))
    · exact hstep1 (Or.inr (Or.inr (Or.inr ⟨A, (SymHole.write?_abs_eq hupd₂) ▸ hA, habs_p A hA hpa⟩)))
  refine ⟨habs', hstat', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mem_allSyms_iff_containsSym] at hs ⊢
    exact h_merge (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
      cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
      (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
      cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
      (fun A => A.containsSym s = true) False (fun _ _ h => h)
      (by simp [SymVal.containsSym])
      (fun h => by simpa [SymVal.containsSym] using hc_sym s h)
      (by rcases hs with h1 | h2 | ⟨A, hA, ha⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr ⟨A, hA, ha⟩))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ hc
    exact h_merge (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
      cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
      (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
      cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
      (fun A => A.entries.any (·.containsSymB σ) = true) False (fun _ _ h => h)
      (by simp [SymVal.containsSymB])
      (fun h => by simpa [SymVal.containsSymB] using hc_symB σ h)
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro s τ₀ hc
    exact h_merge (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h') (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsSymTy s τ₀ v₀ | _ => False) False
      (fun _ _ h => h) (fun h => by cases h) (fun h => .borrowMut (hc_symTy s τ₀ h))
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ τ₀ hc
    exact h_merge (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h') (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsSymBTy σ τ₀ v₀ | _ => False) False
      (fun _ _ h => h) (fun h => by cases h) (fun h => .borrowMut (hc_symBTy σ τ₀ h))
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' hℓ'; rw [mem_allLoans_iff_containsLoan] at hℓ' ⊢
    exact h_merge (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h)
      cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
      (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h) (fun h => by simpa [SymVal.containsLoan] using h)
      cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
      (fun A => A.containsLoan ℓ' = true) (∃ ty_s, Ω'.getStaticLoan? ℓ' = some ty_s) (fun _ _ h => h)
      (by simp [SymVal.containsLoan]) (fun h => by simpa [SymVal.containsLoan] using hc_loan ℓ' h) hℓ' |> fun hr => by
      rcases hr with h1 | h2 | ⟨ty_s, hst⟩ | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨ty_s, by simpa [SymState.getStaticLoan?, hstat'] using hst⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
  · intro ℓ' hℓ'
    exact h_merge (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
      cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
      (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
      cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
      (fun A => A.containsLoanShr ℓ' = true) (∃ ty_s, Ω'.getStaticLoan? ℓ' = some ty_s) (fun _ _ h => h)
      (by simp [SymVal.containsLoanShr]) (fun h => by simpa [SymVal.containsLoanShr] using hc_lshr ℓ' h) hℓ' |> fun hr => by
      rcases hr with h1 | h2 | ⟨ty_s, hst⟩ | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨ty_s, by simpa [SymState.getStaticLoan?, hstat'] using hst⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
  · intro ℓ' hℓ'
    exact h_merge (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
      cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
      (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
      cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
      (fun A => A.entries.any (·.containsBorrowShrRes ℓ') = true) False (fun _ _ h => h)
      (by simp [SymVal.containsBorrowShrRes]) (fun h => by simpa [SymVal.containsBorrowShrRes] using hc_bsr ℓ' h)
      (by rcases hℓ' with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' ⟨sh, sn, hr⟩
    have hcon : (∃ z vz, Ω.getLocal? z = some (.live vz) ∧ vz.containsLoanShr ℓ' = true) ∨
        (∃ w vw, Ω.getAnon? w = some vw ∧ vw.containsLoanShr ℓ' = true) := by
      have h1 : (∃ z vz, Ω'.getLocal? z = some (.live vz) ∧ vz.containsLoanShr ℓ' = true) ∨
          (∃ w vw, Ω'.getAnon? w = some vw ∧ vw.containsLoanShr ℓ' = true) := by
        cases sh with
        | localHole y C₁ =>
          simp only [SymHole.read?] at hr; cases hy : Ω'.getLocal? y <;> simp [hy] at hr
          rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
          exact Or.inl ⟨y, _, hy, hr ▸ (mem_shrLoansInVal_iff ℓ' _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ' sn) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))⟩
        | anonHole u C₁ =>
          simp only [SymHole.read?] at hr; cases hu : Ω'.getAnon? u <;> simp [hu] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr
          exact Or.inr ⟨u, _, hu, hr ▸ (mem_shrLoansInVal_iff ℓ' _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ' sn) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))⟩
      rcases h_merge (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
        cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
        (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h) (fun h => by simpa [SymVal.containsLoanShr] using h)
        cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
        (fun _ => False) False (fun _ _ h => h)
        (by simp [SymVal.containsLoanShr]) (fun h => by simpa [SymVal.containsLoanShr] using hc_lshr ℓ' h)
        (h1.elim Or.inl (Or.inr ∘ Or.inl)) with ha | hb | hf | ⟨_, _, hf⟩
      · exact Or.inl ha
      · exact Or.inr hb
      · cases hf
      · cases hf
    rcases hcon with ⟨z, vz, hz, hcz⟩ | ⟨w, vw, hw, hcw⟩
    · exact symHoleHostedLoanShr_of_local hz hcz
    · exact symHoleHostedLoanShr_of_anon hw hcw
  · intro ℓ' ⟨A, hA, sn, hs⟩; exact ⟨A, habs' ▸ hA, sn, hs⟩
  · intro ℓ' ty' hc
    exact h_merge (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h') (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, e = .loanMut ℓ' ty' ∨ (∃ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀) ∨ (∃ ℓ₀ v₀, e = .loanShr ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀))
      False (fun _ _ h => h) (fun h => by cases h) (fun h => .borrowMut (hc_lmAt ℓ' ty' h))
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro σ r τ' ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    exact h_merge (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h') (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => ∃ e ∈ A.entries, SymAbsProjTyAt σ τ' e) False (fun _ _ h => h)
      (fun h => by cases h) (fun h => .borrowMut (hc_proj σ τ' h))
      (by rcases h1 with ha | hb | hc; exact Or.inl ha; exact Or.inr (Or.inl hb); exact Or.inr (Or.inr (Or.inr hc))) |> fun hr => by
      rcases hr with ha | hb | hc | hd; exact Or.inl ha; exact Or.inr (Or.inl hb); cases hc; exact Or.inr hd
  · intro ℓ' ty' hc
    exact h_merge (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h') (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun A => (.borrowShr ℓ' ty' ∈ A.entries) ∨ (∃ ℓ₀ v₀, .loanShr ℓ₀ v₀ ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty' v₀) ∨
        (∃ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty' v₀))
      False (fun _ _ h => h) (fun h => by cases h) (fun h => .borrowMut (hc_bsTy ℓ' ty' h))
      (by rcases hc with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr h3))) |> fun hr => by
      rcases hr with h1 | h2 | h | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); cases h; exact Or.inr h4
  · intro ℓ' ty' hc
    exact h_merge (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h') (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩) (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
      (fun _ => False) False (fun _ _ h => h)
      (fun h => by cases h) (fun h => .borrowMut (hc_brTy ℓ' ty' h))
      (hc.elim Or.inl (Or.inr ∘ Or.inl)) |> fun hr => by
      rcases hr with h1 | h2 | h | ⟨_, _, h⟩; exact Or.inl h1; exact Or.inr h2; cases h; cases h
  · intro ℓ' hshr
    have hplug_bs : ∀ C a, a.containsBorrowShr ℓ' = true → (C.plug a).containsBorrowShr ℓ' = true := fun _ _ h =>
      cm_plug_val_borrowShr_mem h
    have hsplit_bs : ∀ (C : SymValCtx) (a : SymVal),
        (C.plug a).containsBorrowShr ℓ' = true → a.containsBorrowShr ℓ' = true ∨ (C.plug (.bot (.ref .erased ty .Mut))).containsBorrowShr ℓ' = true := by
      intro C a hc; induction C with
      | hole => exact Or.inl hc
      | box _ ih => exact (ih (by simpa [SymValCtx.plug, SymVal.containsBorrowShr] using hc)).imp id (by simpa [SymValCtx.plug, SymVal.containsBorrowShr])
      | borrowMut _ _ ih => exact (ih (by simpa [SymValCtx.plug, SymVal.containsBorrowShr] using hc)).imp id (by simpa [SymValCtx.plug, SymVal.containsBorrowShr])
      | loanShr _ _ ih =>
        simp only [SymValCtx.plug, SymVal.containsBorrowShr] at hc ⊢
        exact (ih hc).imp id id
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        simp only [SymValCtx.plug, SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
          List.mem_append, List.mem_cons] at hc
        rcases hc with ⟨f, hp | rfl | hp, hcf⟩
        · exact Or.inr (by simp only [SymValCtx.plug, SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, List.mem_append_left _ hp, hcf⟩)
        · exact (ih hcf).imp id (fun h => by simp only [SymValCtx.plug, SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨_, by simp, h⟩)
        · exact Or.inr (by simp only [SymValCtx.plug, SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, List.mem_append_right _ (.tail _ hp), hcf⟩)
    have hput_loan : v_out.containsBorrowShr ℓ' = true → SymStateContainsBorrowShr Ω' ℓ' := fun hvo => by
      rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, _, _, hroot, rfl⟩ | ⟨u_l, _, _, _, hroot, rfl⟩
      · exact Or.inl ⟨x_l, _, SymState.getLocal?_setLocal_self _ _ _, hplug_bs hl.ctx v_out hvo⟩
      · exact Or.inr (Or.inl ⟨u_l, _, SymState.getAnon?_setAnon_self _ _ _, hplug_bs hl.ctx v_out hvo⟩)
    have hput_mid_loc : ∀ y vy, Ω₁.getLocal? y = some (.live vy) → vy.containsBorrowShr ℓ' = true →
        SymStateContainsBorrowShr Ω' ℓ' := fun y vy hy hvy => by
      rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, hlx, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hyx : y = x_l
        · subst hyx; rw [hx] at hy; injection hy with hy'; subst hy'; rw [hroot] at hvy
          rcases hsplit_bs hl.ctx (.loanMut ℓ ty) hvy with hf | hctx
          · simp [SymVal.containsBorrowShr] at hf
          · rcases hsplit_bs hl.ctx v_out hctx with hvo | _
            · exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _, hplug_bs hl.ctx v_out hvo⟩
            · exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _, by
                have hc2 : ∀ C b, (C.plug (.bot (.ref .erased ty .Mut))).containsBorrowShr ℓ' = true → (C.plug b).containsBorrowShr ℓ' = true :=
                  fun C b h => cm_plug_ind_sub (fun w => w.containsBorrowShr ℓ' = true)
                    (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h)
                    cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
                    (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h)
                    cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk (fun hb => by simp [SymVal.containsBorrowShr] at hb) C h
                exact hc2 hl.ctx v_out hctx⟩
        · exact Or.inl ⟨y, vy, by rwa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)], hvy⟩
      · exact Or.inl ⟨y, vy, hy, hvy⟩
    have hput_mid_an : ∀ w vw, Ω₁.getAnon? w = some vw → vw.containsBorrowShr ℓ' = true →
        SymStateContainsBorrowShr Ω' ℓ' := fun w vw hw hvw => by
      rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, hlu, hu, hroot, rfl⟩
      · exact Or.inr (Or.inl ⟨w, vw, hw, hvw⟩)
      · by_cases hwu : w = u_l
        · subst hwu; rw [hu] at hw; injection hw with hw'; subst hw'; rw [hroot] at hvw
          rcases hsplit_bs hl.ctx (.loanMut ℓ ty) hvw with hf | hctx
          · simp [SymVal.containsBorrowShr] at hf
          · exact Or.inr (Or.inl ⟨w, _, SymState.getAnon?_setAnon_self _ _ _, cm_plug_ind_sub (fun z => z.containsBorrowShr ℓ' = true)
              (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h)
              cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
              (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h) (fun h => by simpa [SymVal.containsBorrowShr] using h)
              cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk (fun hb => by simp [SymVal.containsBorrowShr] at hb) hl.ctx hctx⟩)
        · exact Or.inr (Or.inl ⟨w, vw, by rwa [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)], hvw⟩)
    rcases hshr with ⟨y, vy, hy, hvy⟩ | ⟨w, vw, hw, hvw⟩ | ⟨A, hA, ha⟩
    · rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, _, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hyx : y = x_b
        · subst hyx; rw [hx] at hy; injection hy with hy'; subst hy'; rw [hroot] at hvy
          rcases hsplit_bs h_bor.ctx (.borrowMut ℓ v_in) hvy with hbm | hctx
          · have hvin : v_in.containsBorrowShr ℓ' = true := by simpa [SymVal.containsBorrowShr] using hbm
            exact hput_loan ((cm_coerce_containsBorrowShr_iff hcoerce ℓ').mpr hvin)
          · exact hput_mid_loc y _ (SymState.getLocal?_setLocal_self _ _ _) hctx
        · exact hput_mid_loc y vy (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)]) hvy
      · exact hput_mid_loc y vy hy hvy
    · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, _, hu, hroot, rfl⟩
      · exact hput_mid_an w vw hw hvw
      · by_cases hwu : w = u_b
        · subst hwu; rw [hu] at hw; injection hw with hw'; subst hw'; rw [hroot] at hvw
          rcases hsplit_bs h_bor.ctx (.borrowMut ℓ v_in) hvw with hbm | hctx
          · have hvin : v_in.containsBorrowShr ℓ' = true := by simpa [SymVal.containsBorrowShr] using hbm
            exact hput_loan ((cm_coerce_containsBorrowShr_iff hcoerce ℓ').mpr hvin)
          · exact hput_mid_an w _ (SymState.getAnon?_setAnon_self _ _ _) hctx
        · exact hput_mid_an w vw (by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)]) hvw
    · exact Or.inr (Or.inr ⟨A, habs' ▸ hA, ha⟩)
  · intro ℓ' t₁ sn₁ hf₁ ht₁ hr₁
    have hfl_v : findLoanShrInVal? ℓ' v_in = none := by
      cases h : findLoanShrInVal? ℓ' v_in with
      | none => rfl
      | some Cv =>
        exfalso; obtain ⟨sn₀, hex₀⟩ := findLoanShrInVal?_sound ℓ' v_in Cv h
        rw [SymValCtx.extract?_eq_some_iff] at hex₀
        have hc := (mem_shrLoansInVal_iff ℓ' v_in).mp (hex₀ ▸ (mem_shrLoansInVal_plug Cv (.loanShr ℓ' sn₀) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))
        rw [SymVal.containsLoan_false_of_hasLoans hv_nol] at hc; cases hc
    have hfl_vo : findLoanShrInVal? ℓ' v_out = none := by
      cases h : findLoanShrInVal? ℓ' v_out with
      | none => rfl
      | some Cv =>
        exfalso; obtain ⟨sn₀, hex₀⟩ := findLoanShrInVal?_sound ℓ' v_out Cv h
        rw [SymValCtx.extract?_eq_some_iff] at hex₀
        have hc := (mem_shrLoansInVal_iff ℓ' v_out).mp (hex₀ ▸ (mem_shrLoansInVal_plug Cv (.loanShr ℓ' sn₀) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))
        rw [hnol_vout ℓ'] at hc; cases hc
    obtain ⟨t_mid, hf_mid, ht_mid, hr_mid⟩ := cs_findLoanShr?_preserves_of_hole_write hnotInBorShr hbor hupd₁ ℓ' t₁ sn₁
      (Or.inl ⟨by simp [findLoanShrInVal?, hfl_v], by simp [findLoanShrInVal?]⟩) hf₁ ht₁ hr₁
    exact cs_findLoanShr?_preserves_of_hole_write hnotInShrLoan hloan_mid hupd₂ ℓ' t_mid sn₁
      (Or.inl ⟨by simp [findLoanShrInVal?], hfl_vo⟩) hf_mid ht_mid hr_mid
  · intro ℓ' C τ₂ h0
    induction C with
    | hole => simp [valLoanMutCompat]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, valLoanMutCompat] using ih (by simpa [SymValCtx.plug, valLoanMutCompat] using h0)
    | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
      have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ' τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ' τ₂ f = true := by
        intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
      simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
      intro f hf; simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hp | rfl | hp
      · exact h0 f (List.mem_append_left _ hp)
      · exact ih (h0 _ (by simp))
      · exact h0 f (List.mem_append_right _ (.tail _ hp))

private theorem cm_valShrFracSum_coerce_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (F : BorShrFracMap) {ty : SymTy} {v_in v_out : SymVal}
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) :
    valShrFracSum ownsSnap L F ℓ_p v_out = valShrFracSum ownsSnap L F ℓ_p v_in := by
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · rfl
  · rw [valShrFracSum.eq_def, valShrFracSum.eq_def]

private theorem cm_valResFracSum_coerce_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (F : BorShrFracMap) {ty : SymTy} {v_in v_out : SymVal}
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) :
    valResFracSum ownsSnap L F ℓ_p v_out = valResFracSum ownsSnap L F ℓ_p v_in := by
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · rfl
  · rw [valResFracSum.eq_def, valResFracSum.eq_def]

private theorem cm_valSymBShrFracSum_coerce_eq (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) {ty : SymTy} {v_in v_out : SymVal}
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) :
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_out = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_in := by
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · rfl
  · rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]

theorem cm_valSymBShrFracSum_plug_split
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (m : SymVal) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug m) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug (.bot .never)) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p m
  | .hole, _ => by rw [SymValCtx.plug, SymValCtx.plug, valSymBShrFracSum.eq_def (v := .bot .never), Rat.zero_add]
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, hns | .borrowMut _ C_i, hns => by
    have ih := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_p m C_i (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    first | rw [valSymBShrFracSum.eq_def (v := .box _), valSymBShrFracSum.eq_def (v := .box _)]
          | rw [valSymBShrFracSum.eq_def (v := .borrowMut _ _), valSymBShrFracSum.eq_def (v := .borrowMut _ _)]
    exact ih
  | .tuple pre C_i post, hns | .variant _ _ _ pre C_i post, hns
  | .array _ pre C_i post, hns | .slice _ pre C_i post, hns => by
    have ih := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_p m C_i (by simpa [SymValCtx.insideLoanShr] using hns)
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

private theorem cm_valSymBShrFracSum_plug_swap_delta
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (v₁ v₂ : SymVal) (C : SymValCtx) (hns : C.insideLoanShr = false) :
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v₂) - valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v₁) =
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v₂ - valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v₁ := by
  rw [cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_p v₂ C hns,
    cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_p v₁ C hns]; grind

private theorem cm_stateShrFracSumPhys_write_hole_delta
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal} (F_hole' : BorShrFracMap)
    (hlook : h.read? Ω = some v_old) (hns : h.insideLoanShr = false)
    (hupd : h.write? Ω v_new = some Ω') (ℓ_phys : LLBC.Loan) :
    let F_hole := match h with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    let F_loc' := match h with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y | .anonHole _ _ => F_loc
    let F_anon' := match h with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms +
      valShrFracSum ownsSnap L F_hole' ℓ_phys v_new + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_new =
    stateShrFracSumPhys ownsSnap krate Ω' Γ_symB L F_loc' F_anon' F_abs ℓ_phys complSyms +
      valShrFracSum ownsSnap L F_hole ℓ_phys v_old + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_old := by
  -- Use `v_old ↦ v_new` shift via `valSymBShrFracSum_plug_swap_delta` + `cs_stateShrFracSumPhys_write_hole` pattern:
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
    rename_i s; cases s <;> simp at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; subst hupd
    let F_loc' := fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y
    have hloc_er : ∀ y sy, (Ω.locals.erase x)[y]? = some sy →
        (match sy with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) =
        (match sy with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum ownsSnap L (F_loc y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) := by
      intro y sy hy; rw [Std.ExtTreeMap.getElem?_erase] at hy; split at hy
      · cases hy
      · rename_i hne; have hne' : y ≠ x := fun he => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm); simp [F_loc', hne']
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.locals hx (fun k sl =>
      match sl with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc k) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)
    have hplug_eq : (((Ω.setLocal x (.live (C.plug v_new))).locals).toList.map fun p =>
        match p.2 with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum ownsSnap L (F_loc' p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum =
        (((Ω.locals.insert x (.live (C.plug v_new))).toList.map fun p =>
        match p.2 with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum -
          valShrFracSum ownsSnap L (F_loc x) ℓ_phys (C.plug v_new) +
          valShrFracSum ownsSnap L ((F_loc x).plugCtx C F_hole') ℓ_phys (C.plug v_new)) := by
      have hp_new := cs_extTreeMap_insert_perm_cons_erase Ω.locals x (.live (C.plug v_new))
      have hs_a := congrArg List.sum (hp_new.map fun p : LocalId × LocalSlot =>
        match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc' p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).perm_sum
      have hs_b := congrArg List.sum (hp_new.map fun p : LocalId × LocalSlot =>
        match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).perm_sum
      have her_eq : ((Ω.locals.erase x).toList.map fun p =>
          match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc' p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) =
          ((Ω.locals.erase x).toList.map fun p =>
          match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) := by
        refine List.map_congr_left fun p hp => hloc_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
      simp only [List.map_cons, List.sum_cons, F_loc', ↓reduceIte, her_eq] at hs_a hs_b
      dsimp only [SymState.setLocal]; grind
    have hsw := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys v_old v_new C (F_loc x) F_hole' hns
    have hsb := cm_valSymBShrFracSum_plug_swap_delta ownsSnap Γ_symB L ℓ_phys v_old v_new C hns
    unfold stateShrFracSumPhys; dsimp only at hs1 hplug_eq ⊢
    change _ + _ + _ = (_ + _ + _ + _) + _ + _
    rw [hplug_eq]; dsimp only [SymState.setLocal] at hs1 ⊢
    have han_eq : (Ω.setLocal x (.live (C.plug v_new))).anons = Ω.anons := rfl
    have hab_eq : (Ω.setLocal x (.live (C.plug v_new))).abs = Ω.abs := rfl
    rw [han_eq, hab_eq]; grind
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; subst hupd
    let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    have han_er : ∀ w vw, (Ω.anons.erase u)[w]? = some vw →
        valShrFracSum ownsSnap L (F_anon' w) ℓ_phys vw + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys vw =
        valShrFracSum ownsSnap L (F_anon w) ℓ_phys vw + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys vw := by
      intro w vw hw; rw [Std.ExtTreeMap.getElem?_erase] at hw; split at hw
      · cases hw
      · rename_i hne; have hne' : w ≠ u := fun he => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm); simp [F_anon', hne']
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.anons hu (fun k v =>
      valShrFracSum ownsSnap L (F_anon k) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)
    have hplug_eq : (((Ω.setAnon u (C.plug v_new)).anons).toList.map fun p =>
        valShrFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2).sum =
        (((Ω.anons.insert u (C.plug v_new)).toList.map fun p =>
        valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2).sum -
          valShrFracSum ownsSnap L (F_anon u) ℓ_phys (C.plug v_new) +
          valShrFracSum ownsSnap L ((F_anon u).plugCtx C F_hole') ℓ_phys (C.plug v_new)) := by
      have hp_new := cs_extTreeMap_insert_perm_cons_erase Ω.anons u (C.plug v_new)
      have hs_a := congrArg List.sum (hp_new.map fun p : LLBC.Unnamed × SymVal =>
        valShrFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2).perm_sum
      have hs_b := congrArg List.sum (hp_new.map fun p : LLBC.Unnamed × SymVal =>
        valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2).perm_sum
      have her_eq : ((Ω.anons.erase u).toList.map fun p =>
          valShrFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2) =
          ((Ω.anons.erase u).toList.map fun p =>
          valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2) := by
        refine List.map_congr_left fun p hp => han_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
      simp only [List.map_cons, List.sum_cons, F_anon', ↓reduceIte, her_eq] at hs_a hs_b
      dsimp only [SymState.setAnon]; grind
    have hsw := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys v_old v_new C (F_anon u) F_hole' hns
    have hsb := cm_valSymBShrFracSum_plug_swap_delta ownsSnap Γ_symB L ℓ_phys v_old v_new C hns
    unfold stateShrFracSumPhys; dsimp only at hs1 hplug_eq ⊢
    change _ + _ + _ = (_ + _ + _ + _) + _ + _
    rw [hplug_eq]; dsimp only [SymState.setAnon] at hs1 ⊢
    have hloc_eq : (Ω.setAnon u (C.plug v_new)).locals = Ω.locals := rfl
    have hab_eq : (Ω.setAnon u (C.plug v_new)).abs = Ω.abs := rfl
    rw [hloc_eq, hab_eq]; grind

/-- Exact paired two-hole conservation of `stateShrFracSumPhys`, `stateShrFracSumSym`, and `stateResOnlyFracSum`
    across `endMutLoanLocal` (`Ω → Ω₁ → Ω'`) for `#8`, `#9`, and `#10`. -/
theorem cs_endMutLoanLocal_fracSums
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω₁ Ω' : SymState} {h_bor hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hns_l : hl.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hdisj_loc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y)
    (hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w)
    (hvs_sb : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valShrFracSum ownsS L_m ((match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).atInner) ℓ_p v_out =
      valShrFracSum ownsS L_m ((match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).atInner) ℓ_p v_in)
    (hvr_sb : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valResFracSum ownsS L_m ((match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).atInner) ℓ_p v_out =
      valResFracSum ownsS L_m ((match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).atInner) ℓ_p v_in)
    (hvsb_sb : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valSymBShrFracSum ownsS Γ_symB' L_m ℓ_p v_out = valSymBShrFracSum ownsS Γ_symB L_m ℓ_p v_in)
    (hcongr_Ω₁ : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
        (Fl : LocalId → BorShrFracMap) (Fa : LLBC.Unnamed → BorShrFracMap),
      stateShrFracSumPhys ownsS krate Ω₁ Γ_symB' L_m Fl Fa F_abs ℓ_p complSyms =
      stateShrFracSumPhys ownsS krate Ω₁ Γ_symB L_m Fl Fa F_abs ℓ_p complSyms) :
    let F_v_in := (match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C).atInner
    let F_loc₁ := match h_bor with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C .empty else F_loc y | .anonHole _ _ => F_loc
    let F_anon₁ := match h_bor with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C .empty else F_anon w
    let F_loc' := match hl with | .localHole x C => fun y => if y = x then (F_loc₁ x).plugCtx C F_v_in else F_loc₁ y | .anonHole _ _ => F_loc₁
    let F_anon' := match hl with | .localHole _ _ => F_anon₁ | .anonHole u C => fun w => if w = u then (F_anon₁ u).plugCtx C F_v_in else F_anon₁ w
    (∀ ℓ_p, stateShrFracSumPhys ownsSnap krate Ω' Γ_symB' L F_loc' F_anon' F_abs ℓ_p complSyms =
            stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ ℓ_r, stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω' Γ_symB' F_loc' F_anon' F_abs ℓ_r complSyms =
            stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms) ∧
    (∀ ℓ_p, stateResOnlyFracSum ownsSnap Ω' L F_loc' F_anon' F_abs ℓ_p =
            stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_p) := by
  intro F_v_in F_loc₁ F_anon₁ F_loc' F_anon'
  have hdisj_f_loc : ∀ x C, hl = .localHole x C → F_loc₁ x = F_loc x := fun x C hl_eq => by
    cases h_bor with
    | localHole y _ => simp only [F_loc₁, if_neg (hdisj_loc y x _ C rfl hl_eq).symm]
    | anonHole _ _ => rfl
  have hdisj_f_an : ∀ u C, hl = .anonHole u C → F_anon₁ u = F_anon u := fun u C hl_eq => by
    cases h_bor with
    | localHole _ _ => rfl
    | anonHole w _ => simp only [F_anon₁, if_neg (hdisj_an w u _ C rfl hl_eq).symm]
  have hphys_gen : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      stateShrFracSumPhys ownsS krate Ω' Γ_symB' L_m F_loc' F_anon' F_abs ℓ_p complSyms =
      stateShrFracSumPhys ownsS krate Ω Γ_symB L_m F_loc F_anon F_abs ℓ_p complSyms := fun ownsS L_m ℓ_p => by
    have hs1 := cm_stateShrFracSumPhys_write_hole_delta ownsS Γ_symB L_m F_loc F_anon F_abs complSyms
      .empty hbor hns_b hupd₁ ℓ_p
    have hs2 := cm_stateShrFracSumPhys_write_hole_delta ownsS Γ_symB' L_m F_loc₁ F_anon₁ F_abs complSyms
      F_v_in hloan_mid hns_l hupd₂ ℓ_p
    dsimp only at hs1 hs2
    have hf_bot : valShrFracSum ownsS L_m BorShrFracMap.empty ℓ_p (.bot (.ref .erased ty .Mut)) = 0 := by
      rw [valShrFracSum.eq_def]
    have hsb_bot : valSymBShrFracSum ownsS Γ_symB L_m ℓ_p (.bot (.ref .erased ty .Mut)) = 0 := by
      rw [valSymBShrFracSum.eq_def]
    have hf_bm : valShrFracSum ownsS L_m (match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.borrowMut ℓ v_in) =
        valShrFracSum ownsS L_m F_v_in ℓ_p v_in := by
      rw [valShrFracSum.eq_def]
    have hsb_bm : valSymBShrFracSum ownsS Γ_symB L_m ℓ_p (.borrowMut ℓ v_in) =
        valSymBShrFracSum ownsS Γ_symB L_m ℓ_p v_in := by
      rw [valSymBShrFracSum.eq_def]
    have hf_lm : valShrFracSum ownsS L_m (match hl with | .localHole x C => (F_loc₁ x).atCtx C | .anonHole u C => (F_anon₁ u).atCtx C) ℓ_p (.loanMut ℓ ty) = 0 := by
      rw [valShrFracSum.eq_def]
    have hsb_lm : valSymBShrFracSum ownsS Γ_symB' L_m ℓ_p (.loanMut ℓ ty) = 0 := by
      rw [valSymBShrFracSum.eq_def]
    have h1 := hcongr_Ω₁ ownsS L_m ℓ_p F_loc₁ F_anon₁
    have h2 := hvs_sb ownsS L_m ℓ_p
    have h3 := hvsb_sb ownsS L_m ℓ_p
    grind
  refine ⟨fun ℓ_p => hphys_gen ownsSnap L ℓ_p, fun ℓ_r => hphys_gen (fun ℓ' => ownsSnap (L ℓ')) id ℓ_r, fun ℓ_p => ?_⟩
  have hr1 := cs_stateResOnlyFracSum_write_hole ownsSnap L F_loc F_anon F_abs .empty hbor hns_b hupd₁ ℓ_p
  have hr2 := cs_stateResOnlyFracSum_write_hole ownsSnap L F_loc₁ F_anon₁ F_abs F_v_in hloan_mid hns_l hupd₂ ℓ_p
  dsimp only at hr1 hr2
  have hrb : valResFracSum ownsSnap L BorShrFracMap.empty ℓ_p (.bot (.ref .erased ty .Mut)) = 0 := by
    rw [valResFracSum.eq_def]
  have hrbm : valResFracSum ownsSnap L (match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) ℓ_p (.borrowMut ℓ v_in) =
      valResFracSum ownsSnap L F_v_in ℓ_p v_in := by
    rw [valResFracSum.eq_def]
  have hrlm : valResFracSum ownsSnap L (match hl with | .localHole x C => (F_loc₁ x).atCtx C | .anonHole u C => (F_anon₁ u).atCtx C) ℓ_p (.loanMut ℓ ty) = 0 := by
    rw [valResFracSum.eq_def]
  have hrv := hvr_sb ownsSnap L ℓ_p
  grind

private theorem cm_plug_hasLoans_true (C : SymValCtx) (v : SymVal) (hv : v.hasLoans = true) :
    (C.plug v).hasLoans = true := by
  induction C with
  | hole => exact hv
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, by simp, ih⟩

/-- Under `habs_flat` (no nested loans inside `A.entries`) and `C.insideLoanShr = false`,
    an `.absHole` reading `.loanMut ℓ ty` MUST have `C = .hole`. -/
theorem cs_endMutLoanAbs_pure_hole
    {Ω : SymState}
    (habs_flat : ∀ A ∈ Ω.abs, ∀ ℓ' v_b, .borrowMut ℓ' v_b ∈ A.entries → v_b.hasLoans = false)
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {ℓ : LLBC.Loan} {ty : SymTy}
    (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
    (hnotInShr : C.insideLoanShr = false) :
    C = .hole := by
  dsimp only [SymLoanTarget.read?] at hloan
  cases hfa : Ω.findAbs? aid with
  | none => rw [hfa] at hloan; simp at hloan
  | some A =>
    rw [hfa] at hloan
    cases he : A.entries[idx]? with
    | none => rw [he] at hloan; simp at hloan
    | some e =>
      rw [he] at hloan
      have hA_mem := List.mem_of_find?_eq_some hfa
      cases e with
      | loanMut ℓ' ty' =>
        dsimp only [AbsProjEntry.loanVal?] at hloan
        cases C with
        | hole => rfl
        | _ => simp [SymValCtx.extract?] at hloan
      | borrowMut ℓ' v_b =>
        dsimp only [AbsProjEntry.loanVal?] at hloan
        cases C with
        | hole => simp [SymValCtx.extract?] at hloan
        | borrowMut _ C_i =>
          simp only [Option.bind_some, SymValCtx.extract?] at hloan
          split at hloan <;> try contradiction
          rw [SymValCtx.extract?_eq_some_iff] at hloan
          have hno := habs_flat A hA_mem ℓ' v_b (List.mem_of_getElem? he)
          have hhl : v_b.hasLoans = true :=
            hloan ▸ cm_plug_hasLoans_true C_i (.loanMut ℓ ty) (by simp [SymVal.hasLoans])
          rw [hno] at hhl; cases hhl
        | _ => simp [SymValCtx.extract?] at hloan
      | loanShr ℓ' snap =>
        dsimp only [AbsProjEntry.loanVal?] at hloan
        cases C with
        | hole => simp [SymValCtx.extract?] at hloan
        | loanShr _ C_i => simp [SymValCtx.insideLoanShr] at hnotInShr
        | _ => simp [SymValCtx.extract?] at hloan
      | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        simp [AbsProjEntry.loanVal?] at hloan

/-- For any plain `v_out.isPlain = true`, `valToAbsEntries? v_out = some []`. -/
theorem cs_valToAbsEntries?_of_isPlain :
    ∀ v : SymVal, v.isPlain = true → valToAbsEntries? v = some []
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
  | .sym _ _, _ => by simp [valToAbsEntries?]
  | .symB _ _, h | .bot _, h | .loanMut _ _, h | .borrowMut _ _, h
  | .loanShr _ _, h | .borrowShr _ _, h | .borrowRes _ _, h
  | .borrowFake _, h | .ignored _, h => by simp [SymVal.isPlain] at h
  | .box inner, h => by
    simpa [valToAbsEntries?] using cs_valToAbsEntries?_of_isPlain inner (by simpa [SymVal.isPlain] using h)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [valToAbsEntries?]
    suffices hl : ∀ gs : List SymVal, (∀ g ∈ gs, valToAbsEntries? g = some []) →
        valListToAbsEntries? gs = some [] from
      hl fs fun f hf => cs_valToAbsEntries?_of_isPlain f (h ⟨f, hf⟩)
    intro gs hgs; induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp [valListToAbsEntries?, hgs g (.head _), ih fun z hz => hgs z (.tail _ hz)]

end MutPureHelpers

/-! ## Section 1.2: `ownNoAddr`/`.borrowMut` Bridges, Unsize `SymEnvCoherence`, & 2-Hole `AnonMutPayloads` -/

section MutBridgeHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem cm_ctxTargetTy?_eq_cb (krate : Crate) :
    ∀ C τ, csCtxTargetTy? krate C τ = cbCtxTargetTy? krate C τ
  | .hole, _ | .loanShr _ _, _ => rfl
  | .box C_i, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cm_ctxTargetTy?_eq_cb krate C_i]
  | .borrowMut _ C_i, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cm_ctxTargetTy?_eq_cb krate C_i]
  | .tuple pre C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cm_ctxTargetTy?_eq_cb krate C_i]
  | .variant tid vid disc pre C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cm_ctxTargetTy?_eq_cb krate C_i]
  | .array _ _ C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cm_ctxTargetTy?_eq_cb krate C_i]
  | .slice _ _ C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?]
    cases ovsStripPatternsCore τ <;> simp [cm_ctxTargetTy?_eq_cb krate C_i]

/-- `.loanMut ℓ` cannot satisfy `(evalTyAppPreds ... t).ownNoAddr` for any `SymTyAppCompat env τ t`. -/
theorem cs_ownNoAddr_loanMut_false
    {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {τ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ t) (ℓ : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt (.loanMut ℓ) ⊢@{IProp GF} ⌜False⌝ := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt (.loanMut ℓ)
    exact h1.1.trans ih
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hf _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt (.loanMut ℓ)
    iintro H; iapply ih; iapply (hf γt (.loanMut ℓ)).1; rw [← h1]; iexact H
  | patternPoly _ _ _ _ _ _ _ hf _ _ ih =>
    exact (hf γt (.loanMut ℓ)).1.trans ih
  | patternSym _ _ ih => exact ih
  | @hiResolved _ _ _ H rty _ _ _ hsz_hi hres_t hty hpt _ hna _ =>
    iintro Hn
    have H1 := (hna γt (.loanMut ℓ)).1 $$ Hn
    exact (H.semInterp.ownNoAddr_iff γt (.loanMut ℓ)).1.trans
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

private theorem cm_ownPlace_borrowMut_sized_extract_and_bot
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId) (p : MrPlace)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Mut)
    (hcomp : SymTyAppCompat env τ t) (ℓ_p : LLBC.Loan) (v_in_llbc : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.borrowMut ℓ_p v_in_llbc) ⊢@{IProp GF}
      ∃ (t_in : TyApp) (p_in : MrPlace),
        ⌜SymTyAppCompat env innerTy t_in⌝ ∗
        (ℓ_p ↦addr p_in) ∗
        (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_in v_in_llbc ∗
        (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p (.borrowMut ℓ_p v_in_llbc)
    have h2 := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p .bot
    refine h1.1.trans ((ih hstrip).trans ?_)
    iintro ⟨%t_in, %p_in, %hc, #Ha, Hpl, Hbot⟩
    iexists t_in, p_in; isplitr; · ipureintro; exact hc
    isplitr; · iexact Ha
    isplitl [Hpl]; · iexact Hpl
    · iapply h2.2; iexact Hbot
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p (.borrowMut ℓ_p v_in_llbc)
    have h2 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p .bot
    iintro H
    icases (ih hstrip) $$ [(hfOwn γt p (.borrowMut ℓ_p v_in_llbc)).1 $$ (h1 ▸ H)] with ⟨%t_in, %p_in, %hc, #Ha, Hpl, Hbot⟩
    iexists t_in, p_in; isplitr; · ipureintro; exact hc
    isplitr; · iexact Ha
    isplitl [Hpl]; · iexact Hpl
    · rw [h2]; iapply (hfOwn γt p .bot).2; iexact Hbot
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ ih =>
    iintro H
    icases (ih hstrip) $$ [(hfOwn γt p (.borrowMut ℓ_p v_in_llbc)).1 $$ H] with ⟨%t_in, %p_in, %hc, #Ha, Hpl, Hbot⟩
    iexists t_in, p_in; isplitr; · ipureintro; exact hc
    isplitr; · iexact Ha
    isplitl [Hpl]; · iexact Hpl
    · iapply (hfOwn γt p .bot).2; iexact Hbot
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refMut hres hrl htrs hgp _ hcomp_in =>
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl, rfl⟩
    rw [evalTyAppPreds_poly_ownPlace_refMut env.hκ.toInstCtx hres hrl htrs hgp γt p ℓ_p v_in_llbc]
    rw [evalTyAppPreds_poly_ownPlace_bot env.hκ.toInstCtx hres hrl htrs hgp γt p]
    iintro ⟨%p_in, Hpts, #Ha, Hpl_in⟩
    iexists _, p_in
    isplitr; · ipureintro; exact hcomp_in
    isplitr; · iexact Ha
    isplitl [Hpl_in]; · iexact Hpl_in
    · iapply cb_live_place_pts_to_uninit; iexact Hpts
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | refShr | structTuple | structAdt | enumAdt | array | box | adtBox | rawPtr | fnPtr | never | slice | unsafeCell =>
    cases hstrip

private theorem cm_ownNoAddr_borrowMut_sized_extract_and_bot
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Mut)
    (hcomp : SymTyAppCompat env τ t) (ℓ_p : LLBC.Loan) (v_in_llbc : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt (.borrowMut ℓ_p v_in_llbc) ⊢@{IProp GF}
      ∃ (t_in : TyApp) (p_in : MrPlace),
        ⌜SymTyAppCompat env innerTy t_in⌝ ∗
        (ℓ_p ↦addr p_in) ∗
        (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_in v_in_llbc ∗
        (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt .bot := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt (.borrowMut ℓ_p v_in_llbc)
    have h2 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt .bot
    refine h1.1.trans ((ih hstrip).trans ?_)
    iintro ⟨%t_in, %p_in, %hc, #Ha, Hpl, Hbot⟩
    iexists t_in, p_in; isplitr; · ipureintro; exact hc
    isplitr; · iexact Ha
    isplitl [Hpl]; · iexact Hpl
    · iapply h2.2; iexact Hbot
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfNa _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt (.borrowMut ℓ_p v_in_llbc)
    have h2 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt .bot
    iintro H
    icases (ih hstrip) $$ [(hfNa γt (.borrowMut ℓ_p v_in_llbc)).1 $$ (h1 ▸ H)] with ⟨%t_in, %p_in, %hc, #Ha, Hpl, Hbot⟩
    iexists t_in, p_in; isplitr; · ipureintro; exact hc
    isplitr; · iexact Ha
    isplitl [Hpl]; · iexact Hpl
    · rw [h2]; iapply (hfNa γt .bot).2; iexact Hbot
  | patternPoly _ _ _ _ _ _ _ hfNa _ _ ih =>
    iintro H
    icases (ih hstrip) $$ [(hfNa γt (.borrowMut ℓ_p v_in_llbc)).1 $$ H] with ⟨%t_in, %p_in, %hc, #Ha, Hpl, Hbot⟩
    iexists t_in, p_in; isplitr; · ipureintro; exact hc
    isplitr; · iexact Ha
    isplitl [Hpl]; · iexact Hpl
    · iapply (hfNa γt .bot).2; iexact Hbot
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refMut hres hrl htrs hgp _ hcomp_in =>
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl, rfl⟩
    rw [evalTyAppPreds_poly_ownNoAddr_refMut env.hκ.toInstCtx hres hrl htrs hgp γt ℓ_p v_in_llbc]
    have hbot : (evalTyAppPreds env.hκ.toInstCtx (.poly _ _ _ _)).ownNoAddr γt .bot ⊣⊢@{IProp GF} iprop(emp) := by
      rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
      conv => lhs; unfold evalOwnNoAddrPoly
      simp [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    iintro ⟨%p_in, #Ha, Hpl_in⟩
    iexists _, p_in
    isplitr; · ipureintro; exact hcomp_in
    isplitr; · iexact Ha
    isplitl [Hpl_in]; · iexact Hpl_in
    · iapply hbot.mpr; itrivial
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | refShr | structTuple | structAdt | enumAdt | array | box | adtBox | rawPtr | fnPtr | never | slice | unsafeCell =>
    cases hstrip

private theorem cm_ownNoAddr_borrowRes_to_bot
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Mut)
    (hcomp : SymTyAppCompat env τ t) (ℓ_w : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt (.borrowRes ℓ_w) ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt .bot := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt (.borrowRes ℓ_w)
    have h2 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt .bot
    exact h1.1.trans ((ih hstrip).trans h2.2)
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfNa _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt (.borrowRes ℓ_w)
    have h2 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt .bot
    iintro H; rw [h2]; iapply (hfNa γt .bot).2; iapply (ih hstrip); iapply (hfNa γt (.borrowRes ℓ_w)).1; rw [← h1]; iexact H
  | patternPoly _ _ _ _ _ _ _ hfNa _ _ ih =>
    exact (hfNa γt (.borrowRes ℓ_w)).1.trans ((ih hstrip).trans (hfNa γt .bot).2)
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refMut hres hrl htrs hgp _ _ =>
    have hbot : (evalTyAppPreds env.hκ.toInstCtx (.poly _ _ _ _)).ownNoAddr γt .bot ⊣⊢@{IProp GF} iprop(emp) := by
      rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; conv => lhs; unfold evalOwnNoAddrPoly
      simp [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    iintro _; iapply hbot.mpr; itrivial
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | refShr | structTuple | structAdt | enumAdt | array | box | adtBox | rawPtr | fnPtr | never | slice | unsafeCell =>
    cases hstrip

/-- Extract & weaken `.borrowMut ℓ v_in` at any `OwnValAtPlaceOrNoAddr` + `OwnValLoanFrac`,
    covering both sized inner types and unsized `.slice` inner types (`#8`, `#9`, `#10`). -/
theorem cs_ownPlace_borrowMut_extract_and_bot
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (ℓ : LLBC.Loan) (v_in : SymVal)
    (τ_sub : SymTy) (t' : TyApp) (p? : Option MrPlace) (v_sub : LLBCVal)
    (hcomp : SymTyAppCompat sc.env τ_sub t') :
    OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt t' p? v_sub ∗
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) τ_sub v_sub ⊢@{IProp GF}
      ∃ (ρ : RegionVar) (innerTy : SymTy),
        ⌜ovsStripPatternsCore τ_sub = .ref ρ innerTy .Mut⌝ ∗
        OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt t' p? .bot ∗
        ((⌜isUnsizedTarget sc.env innerTy = false⌝ ∗
            ∃ (t_in : TyApp) (p_in : MrPlace) (v_in_llbc : LLBCVal),
              ⌜SymTyAppCompat sc.env innerTy t_in⌝ ∗
              (L ℓ ↦addr p_in) ∗
              (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p_in v_in_llbc ∗
              OwnValLoanFrac sc.env L Γ Γ_symB S γt F.atInner v_in innerTy v_in_llbc) ∨
         (⌜isUnsizedTarget sc.env innerTy = true⌝ ∗
            ∃ (elemTy_s : SymTy) (I_slice : SemTyInterp T GF pc)
              (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (v_slice : LLBCVal),
              ⌜ovsStripPatternsCore innerTy = .slice elemTy_s ∧
                sc.env.resolveSem? innerTy = some I_slice ∧
                I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
              (ℓ_w ↦addr p_wide) ∗
              (⌜ℓ_w = L ℓ⌝ ∨
                ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
                    (id : AllocId) (off : Offset),
                  (L ℓ ↦addr p_thin) ∗
                  place_meta T p_thin arrMiniTy id off ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    (match v_in with | .slice _ es => es.length = N | _ => True) ∧
                    (∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
                      arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
              I_slice.ownPlace γt p_wide v_slice ∗
              OwnValLoanFrac sc.env L Γ Γ_symB S γt F.atInner v_in innerTy v_slice)) := by
  iintro ⟨Hown, Hfr⟩
  icases (cb_ownValLoanFrac_borrowMut_strip τ_sub) $$ Hfr with ⟨%⟨ρ, innerTy, hstrip⟩, Hfr⟩
  have hpeel : ∀ w_llbc,
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) τ_sub w_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) (.ref ρ innerTy .Mut) w_llbc := fun w_llbc => by
    suffices h : ∀ τ₀ : SymTy, ovsStripPatternsCore τ₀ = .ref ρ innerTy .Mut →
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) τ₀ w_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) (.ref ρ innerTy .Mut) w_llbc from
      h τ_sub hstrip
    intro τ₀ hs; induction τ₀ with
    | pattern base pat ih =>
      have hnot : ∀ t ℓ' σ sn, SymVal.borrowMut ℓ v_in ≠ .bot t ∧ SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧
          SymVal.borrowMut ℓ v_in ≠ .ignored t ∧ SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧
          SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' sn :=
        fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h,
                        by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      exact (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ _ hnot).1.trans (ih (by simpa [ovsStripPatternsCore] using hs))
    | ref _ _ _ => simp only [ovsStripPatternsCore] at hs; rw [hs]
    | _ => simp [ovsStripPatternsCore] at hs
  icases hpeel v_sub $$ Hfr with Hfr_ref
  iexists ρ, innerTy
  isplitr; · ipureintro; exact hstrip
  cases huns : isUnsizedTarget sc.env innerTy
  · icases (OwnValLoanFrac_borrowMut_sized_iff sc.env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_sub huns).mp $$ Hfr_ref with
      ⟨%v_in_llbc, %hv_eq, Hfr_in⟩
    subst hv_eq
    cases p? with
    | some p =>
      dsimp only [OwnValAtPlaceOrNoAddr] at Hown ⊢
      icases (cm_ownPlace_borrowMut_sized_extract_and_bot γt p hstrip hcomp (L ℓ) v_in_llbc) $$ Hown with
        ⟨%t_in, %p_in, %hc_in, #Ha, Hpl_in, Hbot⟩
      isplitl [Hbot]; · exact Hbot
      ileft; isplitr; · ipureintro; exact rfl
      iexists t_in, p_in, v_in_llbc; isplitr; · ipureintro; exact hc_in
      isplitr; · exact Ha
      iframe Hpl_in Hfr_in
    | none =>
      dsimp only [OwnValAtPlaceOrNoAddr] at Hown ⊢
      icases (cm_ownNoAddr_borrowMut_sized_extract_and_bot γt hstrip hcomp (L ℓ) v_in_llbc) $$ Hown with
        ⟨%t_in, %p_in, %hc_in, #Ha, Hpl_in, Hbot⟩
      isplitl [Hbot]; · exact Hbot
      ileft; isplitr; · ipureintro; exact rfl
      iexists t_in, p_in, v_in_llbc; isplitr; · ipureintro; exact hc_in
      isplitr; · exact Ha
      iframe Hpl_in Hfr_in
  · obtain ⟨elemTy_s, hs_el⟩ := bswf.huns_only_slice innerTy huns
    have hsem : ∃ I_slice : SemTyInterp T GF pc, sc.env.resolveSem? innerTy = some I_slice := by
      dsimp only [isUnsizedTarget] at huns
      cases hs : sc.env.resolveSem? innerTy with
      | some I => exact ⟨I, rfl⟩
      | none => simp [hs, hs_el] at huns; cases huns
    obtain ⟨I_slice, hsem⟩ := hsem
    have huns_I : I_slice.resolvedTy.pointee.layout.isSized = false := by
      simp only [isUnsizedTarget, hsem, Bool.not_eq_true'] at huns
      cases hb : I_slice.resolvedTy.pointee.layout.isSized <;> simp_all
    icases (OwnValLoanFrac_borrowMut_unsized_iff sc.env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_sub hsem huns_I).mp $$ Hfr_ref with
      ⟨%ℓ_w, %p_wide, %v_slice, %hv_eq, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
    subst hv_eq
    have Hbot : OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt t' p? .bot $$ [Hown]
    · cases p? with
      | some p => dsimp only [OwnValAtPlaceOrNoAddr] at Hown ⊢; exact borrows_ownPlace_borrowRes_to_bot γt p hstrip hcomp ℓ_w $$ Hown
      | none => dsimp only [OwnValAtPlaceOrNoAddr] at Hown ⊢; exact cm_ownNoAddr_borrowRes_to_bot γt hstrip hcomp ℓ_w $$ Hown
    isplitl [Hbot]; · exact Hbot
    iright; isplitr; · ipureintro; exact rfl
    iexists elemTy_s, I_slice, ℓ_w, p_wide, v_slice
    isplitr; · ipureintro; exact ⟨hs_el, hsem, huns_I⟩
    isplitr; · exact Ha_w
    iframe Hdisj Hpl_sl Hfr_in

private theorem cm_arrayHiTyRel_isSized
    {env : HiTypeEnv T GF Eff pc} {e : SymTy} {len : Nat} {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? (.array e len) = some H) :
    H.semInterp.resolvedTy.pointee.layout.isSized = true := by
  dsimp only [HiTypeEnv.resolve?] at hres
  rw [resolveSymHiTyRel?_array] at hres
  cases hr : resolveSymHiTyRel? env e with
  | none => rw [hr] at hres; cases hres
  | some H_el =>
    rw [hr] at hres; dsimp only at hres
    cases hl : H_el.semInterp.resolvedTy.ty.layout? T with
    | none => rw [hl] at hres; cases hres
    | some ls =>
      cases ls with
      | Sized sz al =>
        rw [hl] at hres; dsimp only at hres; split at hres
        · cases hres; rfl
        · cases hres
      | Unsized => rw [hl] at hres; cases hres

private theorem cm_sliceHiTyRel_isSized_false
    {env : HiTypeEnv T GF Eff pc} {e : SymTy} {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? (.slice e) = some H) :
    H.semInterp.resolvedTy.pointee.layout.isSized = false := by
  dsimp only [HiTypeEnv.resolve?] at hres
  rw [resolveSymHiTyRel?_slice] at hres
  cases hr : resolveSymHiTyRel? env e with
  | none => rw [hr] at hres; cases hres
  | some H_el =>
    rw [hr] at hres; dsimp only at hres; split at hres
    · cases hres; rfl
    · cases hres

private theorem cm_containsSym_of_symValContainsSymTy {σ₀ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ₀ τ₀ v) : v.containsSym σ₀ = true := by
  induction h with
  | sym => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

private theorem cm_containsSym_of_symValContainsSymBTy {σ₀ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : symValContainsSymBTy σ₀ τ₀ v) : v.containsSym σ₀ = true := by
  induction h with
  | symB => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

private theorem cm_split_pred_plug (P : SymVal → Prop)
    (h_box : ∀ {inner}, P (.box inner) → P inner)
    (h_bm : ∀ {ℓ' inner}, P (.borrowMut ℓ' inner) → P inner)
    (h_ls : ∀ {ℓ' snap}, P (.loanShr ℓ' snap) → P snap)
    (h_tup : ∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f)
    (h_var : ∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f)
    (h_arr : ∀ {et es}, P (.array et es) → ∃ e ∈ es, P e)
    (h_sl : ∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e)
    (mk_box : ∀ {inner}, P inner → P (.box inner))
    (mk_bm : ∀ {ℓ' inner}, P inner → P (.borrowMut ℓ' inner))
    (mk_ls : ∀ {ℓ' snap}, P snap → P (.loanShr ℓ' snap))
    (mk_tup : ∀ {fs f}, f ∈ fs → P f → P (.tuple fs))
    (mk_var : ∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs))
    (mk_arr : ∀ {et es e}, e ∈ es → P e → P (.array et es))
    (mk_sl : ∀ {et es e}, e ∈ es → P e → P (.slice et es))
    {v₁ v₂ : SymVal} (h1 : ¬ P v₁) :
    ∀ C : SymValCtx, P (C.plug v₂) → P v₂ ∨ P (C.plug v₁)
  | .hole, hp => Or.inl hp
  | .box C', hp => (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' (h_box hp)).imp id mk_box
  | .borrowMut _ C', hp => (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' (h_bm hp)).imp id mk_bm
  | .loanShr _ C', hp => (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' (h_ls hp)).imp id mk_ls
  | .tuple pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_tup hp
    rcases List.mem_append.mp hf with ha | hb
    · exact Or.inr (mk_tup (List.mem_append_left _ ha) hpf)
    · rcases List.mem_cons.mp hb with rfl | hc
      · exact (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' hpf).imp id (mk_tup (by simp))
      · exact Or.inr (mk_tup (List.mem_append_right _ (.tail _ hc)) hpf)
  | .variant _ _ _ pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_var hp
    rcases List.mem_append.mp hf with ha | hb
    · exact Or.inr (mk_var (List.mem_append_left _ ha) hpf)
    · rcases List.mem_cons.mp hb with rfl | hc
      · exact (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' hpf).imp id (mk_var (by simp))
      · exact Or.inr (mk_var (List.mem_append_right _ (.tail _ hc)) hpf)
  | .array _ pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_arr hp
    rcases List.mem_append.mp hf with ha | hb
    · exact Or.inr (mk_arr (List.mem_append_left _ ha) hpf)
    · rcases List.mem_cons.mp hb with rfl | hc
      · exact (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' hpf).imp id (mk_arr (by simp))
      · exact Or.inr (mk_arr (List.mem_append_right _ (.tail _ hc)) hpf)
  | .slice _ pre C' post, hp => by
    obtain ⟨f, hf, hpf⟩ := h_sl hp
    rcases List.mem_append.mp hf with ha | hb
    · exact Or.inr (mk_sl (List.mem_append_left _ ha) hpf)
    · rcases List.mem_cons.mp hb with rfl | hc
      · exact (cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h1 C' hpf).imp id (mk_sl (by simp))
      · exact Or.inr (mk_sl (List.mem_append_right _ (.tail _ hc)) hpf)

theorem cm_bot_write_vanish_sym
    {Ω Ω₁ : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in : SymVal} {σ : SymId}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hsub_old : v_in.containsSym σ = true) :
    ¬ Ω₁.containsSym σ := by
  have h1 := hwf.partialWF.atMostOneValSym σ
  obtain ⟨hloc, han, hloc_ne, han_ne, hloc_an, habs, hnot_loc_abs, hnot_an_abs⟩ := h1
  intro hc₁
  cases h_bor with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
    cases hx : Ω.getLocal? x <;> simp [hx] at hbor hupd₁
    rename_i sl; cases sl <;> simp at hbor hupd₁
    rename_i v_r
    rw [SymValCtx.extract?_eq_some_iff] at hbor
    have hc_vr : v_r.containsSym σ = true := by
      rw [hbor, SymVal.containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hsub_old))
    have hcnt_vr := hloc x v_r hx
    rw [hbor, ← SymVal.symsInVal_eq_allSyms, SymVal.countSym_eq_count_symsInVal] at hcnt_vr
    have hc_ctx : σ ∉ symsInCtx C := fun hmem => by
      have hp := (symsInVal_plug_perm C (.borrowMut ℓ v_in)).count_eq σ
      rw [List.count_append] at hp
      have hpos1 : 0 < (symsInCtx C).count σ := List.count_pos_iff.mpr hmem
      have hpos2 : 0 < (symsInVal (.borrowMut ℓ v_in)).count σ :=
        List.count_pos_iff.mpr ((mem_symsInVal_iff σ (.borrowMut ℓ v_in)).mpr (by simpa [SymVal.containsSym] using hsub_old))
      omega
    have hbot_no : (C.plug (.bot (.ref .erased ty .Mut))).containsSym σ = false := by
      rw [containsSym_plug]; simp [hc_ctx, SymVal.containsSym]
    subst hupd₁
    rcases hc₁ with ⟨y, vy, hy, hcy⟩ | ⟨u, vu, hu, hcu⟩ | ⟨A, hA, hcA⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        rw [hbot_no] at hcy; cases hcy
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
        rw [hloc_ne x y v_r vy (Ne.symm hyx) hx hy hc_vr] at hcy; cases hcy
    · rw [hloc_an x u v_r vu hx hu hc_vr] at hcu; cases hcu
    · refine hnot_loc_abs ⟨⟨x, v_r, hx, hc_vr⟩, ?_⟩
      exact SymState.absCountValSym_pos_of_containsSym A hA hcA
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
    cases hu : Ω.getAnon? u <;> simp [hu] at hbor hupd₁
    rename_i v_r
    rw [SymValCtx.extract?_eq_some_iff] at hbor
    have hc_vr : v_r.containsSym σ = true := by
      rw [hbor, SymVal.containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hsub_old))
    have hcnt_vr := han u v_r hu
    have hc_ctx : σ ∉ symsInCtx C := fun hmem => by
      have hp := (symsInVal_plug_perm C (.borrowMut ℓ v_in)).count_eq σ
      rw [← hbor, SymVal.countSym_eq_count_symsInVal, List.count_append] at hcnt_vr
      have hpos1 : 0 < (symsInCtx C).count σ := List.count_pos_iff.mpr hmem
      have hpos2 : 0 < (symsInVal (.borrowMut ℓ v_in)).count σ :=
        List.count_pos_iff.mpr ((mem_symsInVal_iff σ (.borrowMut ℓ v_in)).mpr (by simpa [SymVal.containsSym] using hsub_old))
      omega
    have hbot_no : (C.plug (.bot (.ref .erased ty .Mut))).containsSym σ = false := by
      rw [containsSym_plug]; simp [hc_ctx, SymVal.containsSym]
    subst hupd₁
    rcases hc₁ with ⟨y, vy, hy, hcy⟩ | ⟨w, vw, hw, hcw⟩ | ⟨A, hA, hcA⟩
    · have hne_an := hloc_an y u vy v_r hy hu
      cases hc_y : vy.containsSym σ
      · rw [hc_y] at hcy; cases hcy
      · rw [hne_an hc_y] at hc_vr; cases hc_vr
    · by_cases hwu : w = u
      · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw; subst hw
        rw [hbot_no] at hcw; cases hcw
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hw
        rw [han_ne u w v_r vw (Ne.symm hwu) hu hw hc_vr] at hcw; cases hcw
    · refine hnot_an_abs ⟨⟨u, v_r, hu, hc_vr⟩, ?_⟩
      exact SymState.absCountValSym_pos_of_containsSym A hA hcA

private theorem cm_symStateContainsEnvSymTy_containsSym {Ω : SymState} {s : SymId} {τ' : SymTy}
    (hc : SymStateContainsEnvSymTy Ω s τ') : Ω.containsSym s := by
  rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, _, hv⟩ | ⟨ℓ, sn, _, hv⟩⟩
  · exact Or.inl ⟨x, v, hx, cm_containsSym_of_symValContainsSymTy hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, cm_containsSym_of_symValContainsSymTy hv⟩)
  · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, ‹_›, by simpa [AbsProjEntry.containsSym] using cm_containsSym_of_symValContainsSymTy hv⟩⟩)
  · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, ‹_›, by simpa [AbsProjEntry.containsSym] using cm_containsSym_of_symValContainsSymTy hv⟩⟩)

private theorem cm_symStateContainsEnvSymBTy_containsSym {Ω : SymState} {s : SymId} {τ' : SymTy}
    (hc : SymStateContainsEnvSymBTy Ω s τ') : Ω.containsSym s := by
  rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, _, hv⟩ | ⟨ℓ, sn, _, hv⟩⟩
  · exact Or.inl ⟨x, v, hx, cm_containsSym_of_symValContainsSymBTy hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, cm_containsSym_of_symValContainsSymBTy hv⟩)
  · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, ‹_›, by simpa [AbsProjEntry.containsSym] using cm_containsSym_of_symValContainsSymBTy hv⟩⟩)
  · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, ‹_›, by simpa [AbsProjEntry.containsSym] using cm_containsSym_of_symValContainsSymBTy hv⟩⟩)

private theorem cm_list_mem_split_ne {α : Type _} (pre post : List α) (x : α)
    (pre_r post_r : List α) (y : α)
    (heq : pre ++ x :: post = pre_r ++ y :: post_r) (hne : pre.length ≠ pre_r.length) :
    y ∈ pre ∨ y ∈ post := by
  by_cases hlt : pre_r.length < pre.length
  · have hy : (pre_r ++ y :: post_r)[pre_r.length]? = some y := by simp
    rw [← heq, List.getElem?_append_left hlt] at hy
    obtain ⟨_, _, hk⟩ := List.getElem?_eq_some_iff.mp hy
    exact Or.inl (hk ▸ List.getElem_mem _)
  · have hgt : pre.length < pre_r.length := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne
    have hy : (pre_r ++ y :: post_r)[pre_r.length]? = some y := by simp
    rw [← heq, List.getElem?_append_right (Nat.le_of_lt hgt)] at hy
    cases hdiff : pre_r.length - pre.length with
    | zero => omega
    | succ _ =>
      rw [hdiff, List.getElem?_cons_succ] at hy
      obtain ⟨_, _, hk⟩ := List.getElem?_eq_some_iff.mp hy
      exact Or.inr (hk ▸ List.getElem_mem _)

private theorem cm_ctx_disj_loanShr_containsSym {σ : SymId} {v_old v_out : SymVal}
    (C_l C_r : SymValCtx) (ℓ' : LLBC.Loan) (sn : SymVal)
    (hns : C_l.insideLoanShr = false) (hvo : v_out.containsLoanShr ℓ' = false)
    (heq : C_l.plug v_out = C_r.plug (.loanShr ℓ' sn))
    (hsn : sn.containsSym σ = true) :
    (C_l.plug v_old).containsSym σ = true := by
  induction C_l generalizing C_r with
  | hole =>
    have hls := (mem_shrLoansInVal_iff ℓ' (C_r.plug (.loanShr ℓ' sn))).mp
      ((mem_shrLoansInVal_plug C_r (.loanShr ℓ' sn) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))
    rw [← heq] at hls; rw [hls] at hvo; cases hvo
  | box C' ih =>
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | box Cr' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      simpa [SymValCtx.plug, SymVal.containsSym] using ih Cr' hns heq
    | _ => simp [SymValCtx.plug] at heq
  | borrowMut _ C' ih =>
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | borrowMut _ Cr' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
      simpa [SymValCtx.plug, SymVal.containsSym] using ih Cr' hns heq.2
    | _ => simp [SymValCtx.plug] at heq
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | tuple pre C' post ih =>
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | tuple pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      by_cases hlen : pre.length = pre_r.length
      · obtain ⟨_, hmid, _⟩ := List.append_inj heq hlen
        injection hmid with hm _
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, by simp, ih Cr' hns hm⟩
      · have hcr : (Cr'.plug (.loanShr ℓ' sn)).containsSym σ = true := by
          rw [containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hsn))
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases cm_list_mem_split_ne pre post (C'.plug v_out) pre_r post_r (Cr'.plug (.loanShr ℓ' sn)) heq hlen with hp | hp
        · exact ⟨_, List.mem_append_left _ hp, hcr⟩
        · exact ⟨_, List.mem_append_right _ (.tail _ hp), hcr⟩
    | _ => simp [SymValCtx.plug] at heq
  | variant tid vid disc pre C' post ih =>
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | variant tid' vid' disc' pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩
      by_cases hlen : pre.length = pre_r.length
      · obtain ⟨_, hmid, _⟩ := List.append_inj heq hlen
        injection hmid with hm _
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, by simp, ih Cr' hns hm⟩
      · have hcr : (Cr'.plug (.loanShr ℓ' sn)).containsSym σ = true := by
          rw [containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hsn))
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases cm_list_mem_split_ne pre post (C'.plug v_out) pre_r post_r (Cr'.plug (.loanShr ℓ' sn)) heq hlen with hp | hp
        · exact ⟨_, List.mem_append_left _ hp, hcr⟩
        · exact ⟨_, List.mem_append_right _ (.tail _ hp), hcr⟩
    | _ => simp [SymValCtx.plug] at heq
  | array et pre C' post ih =>
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | array et' pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩
      by_cases hlen : pre.length = pre_r.length
      · obtain ⟨_, hmid, _⟩ := List.append_inj heq hlen
        injection hmid with hm _
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, by simp, ih Cr' hns hm⟩
      · have hcr : (Cr'.plug (.loanShr ℓ' sn)).containsSym σ = true := by
          rw [containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hsn))
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases cm_list_mem_split_ne pre post (C'.plug v_out) pre_r post_r (Cr'.plug (.loanShr ℓ' sn)) heq hlen with hp | hp
        · exact ⟨_, List.mem_append_left _ hp, hcr⟩
        · exact ⟨_, List.mem_append_right _ (.tail _ hp), hcr⟩
    | _ => simp [SymValCtx.plug] at heq
  | slice et pre C' post ih =>
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | slice et' pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩
      by_cases hlen : pre.length = pre_r.length
      · obtain ⟨_, hmid, _⟩ := List.append_inj heq hlen
        injection hmid with hm _
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, by simp, ih Cr' hns hm⟩
      · have hcr : (Cr'.plug (.loanShr ℓ' sn)).containsSym σ = true := by
          rw [containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hsn))
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases cm_list_mem_split_ne pre post (C'.plug v_out) pre_r post_r (Cr'.plug (.loanShr ℓ' sn)) heq hlen with hp | hp
        · exact ⟨_, List.mem_append_left _ hp, hcr⟩
        · exact ⟨_, List.mem_append_right _ (.tail _ hp), hcr⟩
    | _ => simp [SymValCtx.plug] at heq

theorem cm_write_loanShr_read?_not_containsSym
    {Ω Ω_after : SymState} {h_upd : SymHole} {v_old v_new : SymVal} {σ : SymId}
    (hvan : ¬ Ω_after.containsSym σ)
    (hread : h_upd.read? Ω = some v_old)
    (hupd : h_upd.write? Ω v_new = some Ω_after)
    (hns : h_upd.insideLoanShr = false)
    (hnls_old : ∀ ℓ', v_old.containsLoanShr ℓ' = false) :
    ∀ (t : SymReadTarget) ℓ' sn, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ' sn) →
      sn.containsSym σ = false := by
  intro t ℓ' sn ht hr
  cases hc_sn : sn.containsSym σ
  · rfl
  · exfalso; apply hvan
    cases t with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr
      rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr
      rename_i e; rcases hr with ⟨vr, hvr, hex⟩; rw [SymValCtx.extract?_eq_some_iff] at hex
      have hc_vr : vr.containsSym σ = true := by
        rw [hex, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))
      have hA : A ∈ Ω_after.abs := (SymHole.write?_abs_eq hupd) ▸ List.mem_of_find?_eq_some hfa
      have he_m := List.mem_of_getElem? he
      cases e with
      | borrowMut ℓ₀ v₀ =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hvr; subst hvr
        exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ vr, he_m, by simpa [AbsProjEntry.containsSym] using hc_vr⟩⟩)
      | loanShr ℓ₀ v₀ =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hvr; subst hvr
        exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₀ vr, he_m, by simpa [AbsProjEntry.containsSym] using hc_vr⟩⟩)
      | _ => simp [AbsProjEntry.val?] at hvr
    | symHole sh =>
      rcases cntWrite?_root_replace hread hupd with
        ⟨x_u, _, _, hx, hroot, rfl⟩ | ⟨u_u, _, _, hu, hroot, rfl⟩
      · cases sh with
        | anonHole w C_r =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr
          cases hw : Ω.getAnon? w <;> simp [hw] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr
          exact Or.inr (Or.inl ⟨w, _, hw, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩)
        | localHole y C_r =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr
          by_cases hyx : y = x_u
          · subst hyx; rw [hx] at hr; simp only at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
            exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _,
              cm_ctx_disj_loanShr_containsSym h_upd.ctx C_r ℓ' sn hns (hnls_old ℓ') (hroot.symm.trans hr) hc_sn⟩
          · rw [hx] at *; cases hy : Ω.getLocal? y <;> simp [hy] at hr
            rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
            exact Or.inl ⟨y, _, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)],
              by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩
      · cases sh with
        | localHole y C_r =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr
          cases hy : Ω.getLocal? y <;> simp [hy] at hr
          rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
          exact Or.inl ⟨y, _, hy, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩
        | anonHole w C_r =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr
          by_cases hwu : w = u_u
          · subst hwu; rw [hu] at hr; simp only at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
            exact Or.inr (Or.inl ⟨w, _, SymState.getAnon?_setAnon_self _ _ _,
              cm_ctx_disj_loanShr_containsSym h_upd.ctx C_r ℓ' sn hns (hnls_old ℓ') (hroot.symm.trans hr) hc_sn⟩)
          · cases hw : Ω.getAnon? w <;> simp [hw] at hr
            rw [SymValCtx.extract?_eq_some_iff] at hr
            exact Or.inr (Or.inl ⟨w, _, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)],
              by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩)

theorem cm_endMutLoanLocal_sym_disj
    {Ω Ω₁ Ω' : SymState} {hl h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy}
    {v_in v_out : SymVal} {σ : SymId}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hsub_old : v_in.containsSym σ = true) :
    (∀ s τ', SymStateContainsEnvSymTy Ω' s τ' →
      symValContainsSymTy s τ' v_out ∨ (s ≠ σ ∧ SymStateContainsEnvSymTy Ω s τ')) ∧
    (∀ s τ', SymStateContainsEnvSymBTy Ω' s τ' →
      symValContainsSymBTy s τ' v_out ∨ (s ≠ σ ∧ SymStateContainsEnvSymBTy Ω s τ')) ∧
    (∀ s, s ∈ Ω'.allSyms → v_out.containsSym s = true ∨ (s ≠ σ ∧ s ∈ Ω.allSyms)) ∧
    (∀ (t : SymReadTarget) ℓ' sn, t.isHoleTarget = true → t.read? Ω' = some (.loanShr ℓ' sn) →
      hl.insideLoanShr = false → h_bor.insideLoanShr = false → v_out.containsLoanShr ℓ' = false →
      sn.containsSym σ = false) := by
  have hvan : ¬ Ω₁.containsSym σ := cm_bot_write_vanish_sym hwf hbor hupd₁ hsub_old
  have hsub1 := cs_symHole_write?_sub hbor hupd₁ (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ h => .borrowMut h) (fun _ _ h => .borrowMut h)
    (fun _ _ h => .borrowMut h) (fun _ _ h => .borrowMut h) (fun _ _ h => .borrowMut h)
  have hlift₂ : ∀ (P : SymVal → Prop),
      (∀ {inner}, P (.box inner) → P inner) →
      (∀ {ℓ' inner}, P (.borrowMut ℓ' inner) → P inner) →
      (∀ {ℓ' snap}, P (.loanShr ℓ' snap) → P snap) →
      (∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f) →
      (∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f) →
      (∀ {et es}, P (.array et es) → ∃ e ∈ es, P e) →
      (∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e) →
      (∀ {inner}, P inner → P (.box inner)) →
      (∀ {ℓ' inner}, P inner → P (.borrowMut ℓ' inner)) →
      (∀ {ℓ' snap}, P snap → P (.loanShr ℓ' snap)) →
      (∀ {fs f}, f ∈ fs → P f → P (.tuple fs)) →
      (∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs)) →
      (∀ {et es e}, e ∈ es → P e → P (.array et es)) →
      (∀ {et es e}, e ∈ es → P e → P (.slice et es)) →
      ∀ P_abs : RegionAbs → Prop,
      ¬ P (.bot (.ref .erased ty .Mut)) → ¬ P (.loanMut ℓ ty) → ¬ P v_out →
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨
       (∃ u vu, Ω'.getAnon? u = some vu ∧ P vu) ∨
       (∃ A ∈ Ω'.abs, P_abs A)) →
      ((∃ y vy, Ω₁.getLocal? y = some (.live vy) ∧ P vy) ∨
       (∃ u vu, Ω₁.getAnon? u = some vu ∧ P vu) ∨
       (∃ A ∈ Ω₁.abs, P_abs A)) := by
    intro P h_box h_bm h_ls h_tup h_var h_arr h_sl mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl P_abs hbot hlm hvo hm
    rcases hm with ⟨y, vy, hy, hpy⟩ | ⟨w, vw, hw, hpw⟩ | ⟨A, hA, ha⟩
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, _, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hyx : y = x_l
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          rcases cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
              mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hlm hl.ctx hpy with hvo' | hctx
          · exact absurd hvo' hvo
          · exact Or.inl ⟨y, _, hx, hroot ▸ hctx⟩
        · exact Or.inl ⟨y, vy, by rwa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy, hpy⟩
      · exact Or.inl ⟨y, vy, hy, hpy⟩
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, _, hu, hroot, rfl⟩
      · exact Or.inr (Or.inl ⟨w, vw, hw, hpw⟩)
      · by_cases hwu : w = u_l
        · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw; subst hw
          rcases cm_split_pred_plug P h_box h_bm h_ls h_tup h_var h_arr h_sl
              mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hlm hl.ctx hpw with hvo' | hctx
          · exact absurd hvo' hvo
          · exact Or.inr (Or.inl ⟨w, _, hu, hroot ▸ hctx⟩)
        · exact Or.inr (Or.inl ⟨w, vw, by rwa [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw, hpw⟩)
    · exact Or.inr (Or.inr ⟨A, (SymHole.write?_abs_eq hupd₂) ▸ hA, ha⟩)
  refine ⟨fun s τ' hc' => ?_, fun s τ' hc' => ?_, fun s hs' => ?_, fun t ℓ' sn ht hr hns_l hns_b hvo_nl => ?_⟩
  · by_cases hvo : symValContainsSymTy s τ' v_out
    · exact Or.inl hvo
    · right
      have hc₁ := hlift₂ (symValContainsSymTy s τ')
        (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
        (fun h => by cases h with | loanShr h' => exact h')
        (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
        .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
        (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsSymTy s τ' v₀ | _ => False)
        (fun h => by cases h) (fun h => by cases h) hvo hc'
      exact ⟨fun hss => hvan (hss ▸ cm_symStateContainsEnvSymTy_containsSym hc₁), hsub1.2.2.2.1 s τ' hc₁⟩
  · by_cases hvo : symValContainsSymBTy s τ' v_out
    · exact Or.inl hvo
    · right
      have hc₁ := hlift₂ (symValContainsSymBTy s τ')
        (fun h => by cases h with | box h' => exact h') (fun h => by cases h with | borrowMut h' => exact h')
        (fun h => by cases h with | loanShr h' => exact h')
        (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
        (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
        .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
        (fun A => ∃ e ∈ A.entries, match e with | .borrowMut _ v₀ | .loanShr _ v₀ => symValContainsSymBTy s τ' v₀ | _ => False)
        (fun h => by cases h) (fun h => by cases h) hvo hc'
      exact ⟨fun hss => hvan (hss ▸ cm_symStateContainsEnvSymBTy_containsSym hc₁), hsub1.2.2.2.2.1 s τ' hc₁⟩
  · have hs_in' := hs'
    rw [mem_allSyms_iff_containsSym] at hs' ⊢
    by_cases hvo : v_out.containsSym s = true
    · exact Or.inl hvo
    · right
      have hc₁ : Ω₁.containsSym s := hlift₂ (fun v => v.containsSym s = true)
        (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
        (fun h => by simpa [SymVal.containsSym] using h)
        cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
        (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
        (fun h => by simpa [SymVal.containsSym] using h)
        cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk
        (fun A => A.containsSym s = true)
        (by simp [SymVal.containsSym]) (by simp [SymVal.containsSym]) hvo hs'
      exact ⟨fun hss => hvan (hss ▸ hc₁), (mem_allSyms_iff_containsSym Ω₁ s).mp (hsub1.2.2.1 s hs_in')⟩
  · cases hc_sn : sn.containsSym σ
    · rfl
    · exfalso; apply hvan
      cases t with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | absHole aid idx C =>
        rw [SymReadTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₂] at hr
        simp only [SymReadTarget.read?] at hr
        cases hfa : Ω₁.findAbs? aid with
        | none => rw [hfa] at hr; cases hr
        | some A =>
          rw [hfa] at hr; cases he : A.entries[idx]? with
          | none => rw [he] at hr; cases hr
          | some e =>
            rw [he] at hr; simp only [Option.bind_eq_some_iff] at hr
            rcases hr with ⟨vr, hvr, hex⟩; rw [SymValCtx.extract?_eq_some_iff] at hex
            have hc_vr : vr.containsSym σ = true := by
              rw [hex, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))
            have hA := List.mem_of_find?_eq_some hfa; have he_m := List.mem_of_getElem? he
            cases e with
            | borrowMut ℓ₀ v₀ =>
              simp only [AbsProjEntry.val?, Option.some.injEq] at hvr; subst hvr
              exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ vr, he_m, by simpa [AbsProjEntry.containsSym] using hc_vr⟩⟩)
            | loanShr ℓ₀ v₀ =>
              simp only [AbsProjEntry.val?, Option.some.injEq] at hvr; subst hvr
              exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₀ vr, he_m, by simpa [AbsProjEntry.containsSym] using hc_vr⟩⟩)
            | _ => simp [AbsProjEntry.val?] at hvr
      | symHole sh =>
        rcases cntWrite?_root_replace hloan_mid hupd₂ with
          ⟨x_l, _, _, hx, hroot, rfl⟩ | ⟨u_l, _, _, hu, hroot, rfl⟩
        · cases sh with
          | anonHole w C_r =>
            simp only [SymReadTarget.read?, SymHole.read?] at hr
            cases hw : Ω₁.getAnon? w <;> simp [hw] at hr
            rw [SymValCtx.extract?_eq_some_iff] at hr
            exact Or.inr (Or.inl ⟨w, _, hw, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩)
          | localHole y C_r =>
            simp only [SymReadTarget.read?, SymHole.read?] at hr
            by_cases hyx : y = x_l
            · subst hyx; simp only [SymState.getLocal?_setLocal_self] at hr
              rw [SymValCtx.extract?_eq_some_iff] at hr
              exact Or.inl ⟨y, _, hx, hroot ▸ cm_ctx_disj_loanShr_containsSym hl.ctx C_r ℓ' sn hns_l hvo_nl hr hc_sn⟩
            · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hr
              cases hy : Ω₁.getLocal? y <;> simp [hy] at hr
              rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
              exact Or.inl ⟨y, _, hy, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩
        · cases sh with
          | localHole y C_r =>
            simp only [SymReadTarget.read?, SymHole.read?] at hr
            cases hy : Ω₁.getLocal? y <;> simp [hy] at hr
            rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
            exact Or.inl ⟨y, _, hy, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩
          | anonHole w C_r =>
            simp only [SymReadTarget.read?, SymHole.read?] at hr
            by_cases hwu : w = u_l
            · subst hwu; simp only [SymState.getAnon?_setAnon_self] at hr
              rw [SymValCtx.extract?_eq_some_iff] at hr
              exact Or.inr (Or.inl ⟨w, _, hu, hroot ▸ cm_ctx_disj_loanShr_containsSym hl.ctx C_r ℓ' sn hns_l hvo_nl hr hc_sn⟩)
            · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hr
              cases hw : Ω₁.getAnon? w <;> simp [hw] at hr
              rw [SymValCtx.extract?_eq_some_iff] at hr
              exact Or.inr (Or.inl ⟨w, _, hw, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc_sn))⟩)

theorem cm_evalSymVal_hole_write_vals
    {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv sc.ctx} {σ_rm : SymId}
    (hstat : Ω'.staticLoans = Ω.staticLoans)
    (hvals : ∀ s τ₀, s ≠ σ_rm → Γ₂ s τ₀ = Γ₁ s τ₀)
    (hstat_v : Γ₂.stat = Γ₁.stat)
    (hsn_old : ∀ (t₁ : SymReadTarget) ℓ' sn₁,
      t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) → sn₁.containsSym σ_rm = false)
    (hsn_new : ∀ (t₂ : SymReadTarget) ℓ' sn₂,
      t₂.isHoleTarget = true → t₂.read? Ω' = some (.loanShr ℓ' sn₂) → sn₂.containsSym σ_rm = false)
    (hshr_pres : ∀ ℓ' (t₁ : SymReadTarget) sn₁,
      findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁)) :
    ∀ {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      v.containsSym σ_rm = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Γ₁ v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' Γ₂ v τ a := by
  intro v τ a hns hev
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => v.containsSym σ_rm = false → EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' Γ₂ v τ a)
    (motive_2 := fun vs el as' _ => (∀ f ∈ vs, f.containsSym σ_rm = false) → EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' Γ₂ vs el as')
    (motive_3 := fun vs τs tup _ => (∀ f ∈ vs, f.containsSym σ_rm = false) → EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' Γ₂ vs τs tup)
    (fun b _ => .bool b) (fun uty n u hu _ => .uint uty n u hu) (fun ity n i hi _ => .sint ity n i hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun {σ τ' τ} hg hty heq hc => by
      have hne : σ ≠ σ_rm := fun h => by subst h; simp [SymVal.containsSym] at hc
      exact .sym (by rwa [hvals σ τ' hne]) hty heq)
    (fun {σ τ' τ} hg hty heq hc => by
      have hne : σ ≠ σ_rm := fun h => by subst h; simp [SymVal.containsSym] at hc
      exact .symB (by rwa [hvals σ τ' hne]) hty heq)
    (fun {σ el τ len} hg hty heq hc => by
      have hne : σ ≠ σ_rm := fun h => by subst h; simp [SymVal.containsSym] at hc
      exact .symSliceAsArray (by rwa [hvals σ (.array el len) hne]) hty heq)
    (fun {σ el τ len} hg hty heq hc => by
      have hne : σ ≠ σ_rm := fun h => by subst h; simp [SymVal.containsSym] at hc
      exact .symBSliceAsArray (by rwa [hvals σ (.array el len) hne]) hty heq)
    (fun _ ih hc => .box (ih (by simpa [SymVal.containsSym] using hc)))
    (fun _ ih hc => .borrowMut (ih (by simpa [SymVal.containsSym] using hc)))
    (fun {ℓ} _ _ _ _ hf ht hr _ ih _ => by
      obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ _ _ hf ht hr
      exact .borrowShrLocal hf₂ ht₂ hr₂ (ih (hsn_new t₂ ℓ _ ht₂ hr₂)))
    (fun {ℓ} _ _ _ _ hf ht hr _ ih _ => by
      obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ _ _ hf ht hr
      exact .borrowRes hf₂ ht₂ hr₂ (ih (hsn_new t₂ ℓ _ ht₂ hr₂)))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq _ =>
      .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, hstat] using hs) hnot (by rw [hstat_v]; exact hget) hty heq)
    (fun _ ih hc => .loanShr (ih (by simpa [SymVal.containsSym] using hc)))
    (fun hty hlen _ ih hc => .array hty hlen (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)))
    (fun hty _ ih hc => .slice hty (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)))
    (fun hty _ ih hc => .arrayAsSlice hty (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)))
    (fun hty hlen _ ih hc => .sliceAsArray hty hlen (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)))
    (fun _ heq ha ih hc => .tuple (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)) heq ha)
    (fun _ heq ih hc => .pattern (ih hc) heq)
    (fun hfl _ hpk ih hc => .structAdt hfl (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hpk)
    (fun hfl _ hpk ih hc => .enumAdt hfl (ih fun f hf => by
      rw [SymVal.containsSym, List.any_eq_false] at hc
      exact Bool.eq_false_iff.mpr fun ht => hc ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hc => .cons (ih1 (hc _ (.head _))) (ih2 fun g hg => hc g (.tail _ hg)))
    (fun _ => .nil)
    (fun _ ih hc => .single (ih (hc _ (.head _))))
    (fun _ _ ih1 ih2 hc => .cons (ih1 (hc _ (.head _))) (ih2 fun g hg => hc g (.tail _ hg)))
    hev hns

private theorem cm_containsSym_false_of_not_plain
    {σ_rm : SymId} :
    ∀ {v : SymVal}, v.hasNoSymB = true → (∀ τ₀, ¬ symValContainsSymTy σ_rm τ₀ v) →
      v.containsSym σ_rm = false := by
  intro v; induction v using SymVal.ind with
  | sym s τ' =>
    intro _ hno; rw [SymVal.containsSym.eq_def]; simp only [beq_eq_false_iff_ne]
    intro heq; subst heq; exact hno τ' .sym
  | symB _ _ => intro hnb; simp [SymVal.hasNoSymB] at hnb
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro hnb hno
    exact ih (by simpa [SymVal.hasNoSymB] using hnb) fun τ₀ hm =>
      hno τ₀ (by first | exact .box hm | exact .borrowMut hm | exact .loanShr hm)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hnb hno
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hnb_f : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    have hno_f : ∀ τ₀, ¬ symValContainsSymTy σ_rm τ₀ f := fun τ₀ hm =>
      hno τ₀ (by first | exact .tuple hf hm | exact .variant hf hm | exact .array hf hm | exact .slice hf hm)
    simp [ih f hf hnb_f hno_f]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    intro _ _; simp [SymVal.containsSym]

mutual
  private theorem cm_symBInnerCoherent_hole_write_vals
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {σ_rm : SymId}
      (hev_tr : ∀ {v τ a}, v.containsSym σ_rm = false →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglob Ω' Γ₂ v τ a) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω Γ₁ snap v_sym τ →
        (∀ τ₀, ¬ snap.ContainsPlainSymTy σ_rm τ₀) →
        SymBInnerCoherent opaqueAdts ctx sglob Ω' Γ₂ snap v_sym τ
    | .none, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in r sub hns hnl hcm, _, τ, hc, hk => by
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases ovsStripPatternsCore τ with
      | ref _ innerTy kd =>
        cases kd with
        | Mut => trivial
        | Shared =>
          dsimp only at hc ⊢
          have hv_no : v_in.containsSym σ_rm = false :=
            cm_containsSym_false_of_not_plain hns fun τ₀ hm => hk τ₀ (Or.inl hm)
          exact ⟨⟨hc.1.choose, hev_tr hv_no hc.1.choose_spec⟩,
            cm_symBInnerCoherent_hole_write_vals hev_tr sub v_in innerTy hc.2 fun τ₀ h => hk τ₀ (Or.inr h)⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hc, hk => by
      have hk_ss : ∀ s ∈ ss, ∀ τ₀, ¬ s.ContainsPlainSymTy σ_rm τ₀ := fun s hs τ₀ h =>
        hk τ₀ ⟨s, hs, h⟩
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases v_sym with
      | tuple fs =>
        cases hs : ovsStripPatternsCore τ with
        | tuple τs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == fs.length && fs.length == τs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact cm_symBInnerCoherentList_hole_write_vals hev_tr ss fs τs hc hk_ss
        | adt id rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hst : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            rw [hst] at hc; dsimp only at hc ⊢
            cases hlen : (ss.length == fs.length && fs.length == fTys.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [hlen, ↓reduceIte] at hc ⊢
              exact cm_symBInnerCoherentList_hole_write_vals hev_tr ss fs fTys hc hk_ss
        | _ => trivial
      | variant tyId vid disc fs =>
        cases hs : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hty : (tyId == tyId')
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hty, ↓reduceIte] at hc ⊢
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              rw [hen] at hc; dsimp only at hc ⊢
              cases hlen : (ss.length == fs.length && fs.length == vTys.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [hlen, ↓reduceIte] at hc ⊢
                exact cm_symBInnerCoherentList_hole_write_vals hev_tr ss fs vTys hc hk_ss
        | _ => trivial
      | array _ es =>
        cases hs : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact cm_symBInnerCoherentList_hole_write_vals hev_tr ss es _ hc hk_ss
        | _ => trivial
      | slice _ es =>
        cases hs : ovsStripPatternsCore τ with
        | slice elemTy' =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact cm_symBInnerCoherentList_hole_write_vals hev_tr ss es _ hc hk_ss
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact cm_symBInnerCoherentList_hole_write_vals hev_tr ss es _ hc hk_ss
        | _ => trivial
      | box inner =>
        cases hs : ovsStripPatternsCore τ with
        | box innerTy =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases ss with
          | nil => trivial
          | cons s ss' =>
            cases ss' with
            | nil => exact cm_symBInnerCoherent_hole_write_vals hev_tr s inner innerTy hc (hk_ss s (.head _))
            | cons _ _ => trivial
        | _ => trivial
      | borrowMut _ inner =>
        cases hs : ovsStripPatternsCore τ with
        | ref _ innerTy rk =>
          cases rk with
          | Mut =>
            rw [hs] at hc; dsimp only at hc ⊢
            cases ss with
            | nil => trivial
            | cons s ss' =>
              cases ss' with
              | nil => exact cm_symBInnerCoherent_hole_write_vals hev_tr s inner innerTy hc (hk_ss s (.head _))
              | cons _ _ => trivial
          | Shared => trivial
        | _ => trivial
      | _ => trivial

  private theorem cm_symBInnerCoherentList_hole_write_vals
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {σ_rm : SymId}
      (hev_tr : ∀ {v τ a}, v.containsSym σ_rm = false →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglob Ω' Γ₂ v τ a) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω Γ₁ ss fs τs →
        (∀ s ∈ ss, ∀ τ₀, ¬ s.ContainsPlainSymTy σ_rm τ₀) →
        SymBInnerCoherentList opaqueAdts ctx sglob Ω' Γ₂ ss fs τs
    | [], [], [], _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hc, hk => by
      rw [SymBInnerCoherentList.eq_def] at hc ⊢
      exact ⟨cm_symBInnerCoherent_hole_write_vals hev_tr s f t hc.1 (hk s (.head _)),
        cm_symBInnerCoherentList_hole_write_vals hev_tr ss fs ts hc.2 fun z hz => hk z (.tail _ hz)⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
end

theorem cm_shrPres_withGhost {Ω Ω' : SymState} (ext : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hshr_pres : ∀ ℓ' t₁ sn₁, findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁)) :
    ∀ ℓ' t₁ sn₁, findLoanShr? (Ω.withGhostStaticLoans ext) ℓ' = some t₁ → t₁.isHoleTarget = true →
      t₁.read? (Ω.withGhostStaticLoans ext) = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? (Ω'.withGhostStaticLoans ext) ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? (Ω'.withGhostStaticLoans ext) = some (.loanShr ℓ' sn₁) := fun ℓ' t₁ sn₁ hf ht hr => by
  have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω ext ℓ' ht).mp hf
  have hr1 := (SymState.withGhostStaticLoans_readTarget_read? Ω ext ht).symm.trans hr
  obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t₁ sn₁ hf1 ht hr1
  exact ⟨t₂, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' ext ℓ' ht₂).mpr hf₂, ht₂,
    (SymState.withGhostStaticLoans_readTarget_read? Ω' ext ht₂).trans hr₂⟩

/-- `#9`: Build updated `(Γ', vals_symB')` and preserve `SymEnvCoherence` & `SymBLeafCoherent` after
    replacing `.borrowMut ℓ (.sym σ (.slice elemTy'))` with `.bot` and `.loanMut ℓ (.array elemTy len)`
    with `.sym σ (.slice elemTy')`. -/
theorem cs_unsize_symCoherence_upd
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    {Ω Ω₁ Ω' : SymState} {hl h_bor : SymHole} {ℓ : LLBC.Loan}
    {elemTy elemTy' : SymTy} {len : Nat} {σ : SymId}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {H_el : HiTyRel T GF Eff pc} {hsz_el : H_el.semInterp.resolvedTy.pointee.layout.isSized = true}
    {H_arr : HiTyRel T GF Eff pc}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ Γ_symB vals_symB env_exec)
    (hevac : ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀)
    (hloan : hl.read? Ω = some (.loanMut ℓ (.array elemTy len)))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))))
    (hns_l : hl.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
    (hupd₂ : hl.write? Ω₁ (.sym σ (.slice elemTy')) = some Ω')
    (heq_el : elemTy'.eqUpToErasedRegions elemTy = true)
    (hres_sl : sc.env.resolve? (.slice elemTy') = some (sliceHiTyRel H_el hsz_el))
    (hres_arr : sc.env.resolve? (.array elemTy len) = some H_arr)
    (a_sl : sc.ctx.carrier (.slice elemTy'))
    (hval_sl : env_exec.vals σ (.slice elemTy') = some a_sl)
    (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len)
    (xs_hi : List H_el.HiTy) (hlen_hi : xs_hi.length = len)
    (hbinds_sl : Γ.Binds σ (sliceHiTyRel H_el hsz_el) xs_hi) :
    let he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy := SymTy.eraseSlotTy_eq_of_eqUpToErasedRegions heq_el
    let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
    let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
    let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
    let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
    let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
    let vals_symB' := (vals_symB.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr
    ∃ (a_arr_hi : H_arr.HiTy),
      (∀ γt vs, H_arr.ownRel γt a_arr_hi (.array vs) ⊣⊢@{IProp GF}
        (sliceHiTyRel H_el hsz_el).ownRel γt xs_hi (.slice vs)) ∧
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω' (Γ.insert σ H_arr a_arr_hi) Γ_symB S L env' vals_symB' extShrLoans ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' (Γ.insert σ H_arr a_arr_hi) Γ_symB vals_symB' env' := by
  intro he xs xs' a_arr' a_arr env' vals_symB'
  have hmem_sl : SymStateContainsEnvSymTy Ω σ (.slice elemTy') := by
    cases h_bor with
    | localHole x C =>
      simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x <;> simp [hx] at hbor
      rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inl ⟨x, _, hx, symValContainsSymTy_plug_hole σ (.slice elemTy') (C.comp (.borrowMut ℓ .hole))⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u <;> simp [hu] at hbor
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymTy_plug_hole σ (.slice elemTy') (C.comp (.borrowMut ℓ .hole))⟩)
  have hrel_sl : sc.bridge.rel (.slice elemTy') (sliceHiTyRel H_el hsz_el) hres_sl a_sl xs_hi := by
    rcases hcoh.symCoherent σ (.slice elemTy') hmem_sl with
      ⟨H₀, hres₀, a₀, a_l0, hb₀, hv₀, hbr₀⟩ | ⟨e₀, len₀, H₀, hres₀, _, _, _, _, hb₀, _, _, _, _, _⟩
    · rw [hres_sl] at hres₀; cases hres₀
      rw [hval_sl] at hv₀; cases hv₀
      cases SymValTypedEnv.Binds.inj hb₀ hbinds_sl
      exact hbr₀
    · exfalso
      rcases hb₀ with ⟨b₁, hb₁, hH₁, _⟩; rcases hbinds_sl with ⟨b₂, hb₂, hH₂, _⟩
      rw [hb₁] at hb₂; injection hb₂ with rfl
      have hsz₁ := cm_arrayHiTyRel_isSized hres₀
      have hsz₂ := cm_sliceHiTyRel_isSized_false hres_sl
      rw [← hH₁, hH₂] at hsz₁; rw [hsz₁] at hsz₂; cases hsz₂
  have heq_arr : (SymTy.array elemTy' len).eqUpToErasedRegions (.array elemTy len) = true := by
    simpa [SymTy.eqUpToErasedRegions] using heq_el
  have hres_arr' : sc.env.resolve? (.array elemTy' len) = some H_arr :=
    (hwf_st.hiBridge.eraseRes heq_arr).trans hres_arr
  obtain ⟨a_arr_hi, hbr_arr', hown_eq⟩ := bswf.arraySliceBridgeRel elemTy' len H_el hsz_el H_arr
    hres_sl hres_arr' a_sl a_arr' xs_hi hlen_hi hlen rfl hrel_sl
  obtain ⟨hdisj_loc, hdisj_an, hloan_mid⟩ := cs_endMutLoanLocal_disjoint_roots hloan hbor hupd₁ hupd₂
  obtain ⟨habs', hstat', hsub_sym, hsub_symB, hsub_envSym, hsub_envSymB, _, _, _,
      hsub_host, _, _, _, hsub_bsTy, hsub_brTy, _, hshr_pres, _⟩ :=
    cs_endMutLoanLocal_back_sub hloan hbor hns_l hns_b (by simp [SymVal.hasLoans])
      (by simp [coerceEndedMutVal]) hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
  obtain ⟨hdisj_symTy, hdisj_symBTy, hdisj_all, hdisj_sn⟩ :=
    cm_endMutLoanLocal_sym_disj hwf hbor hupd₁ hloan_mid hupd₂ (by simp [SymVal.containsSym])
  have hsn_old : ∀ (t₁ : SymReadTarget) ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      sn₁.containsSym σ = false :=
    cm_write_loanShr_read?_not_containsSym (cm_bot_write_vanish_sym hwf hbor hupd₁ (by simp [SymVal.containsSym]))
      hbor hupd₁ hns_b (fun _ => by simp [SymVal.containsLoanShr])
  have hvals_ne : ∀ s τ₀, s ≠ σ → env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ hne => by
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne), SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
  have hvalsB_ne : ∀ s τ₀, s ≠ σ → vals_symB' s τ₀ = vals_symB s τ₀ := fun s τ₀ hne => by
    dsimp only [vals_symB']
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
    change (({ vals_symB with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB s' τ' }).insert σ _ _) s τ₀ = vals_symB s τ₀
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]; simp [beq_false_of_ne hne]
  have hvals_sl : env'.vals σ (.slice elemTy') = some a_sl := by
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h)),
        SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h))]
    exact hval_sl
  have hvals_arr' : env'.vals σ (.array elemTy' len) = some a_arr' := by
    dsimp only [env', SymExecEnv.insertVal]
    by_cases heq_sym : elemTy = elemTy'
    · subst heq_sym
      have hxs : xs' = xs := by simp [xs', xs]
      have ha : a_arr = a_arr' := by simp [a_arr, a_arr', hxs]
      rw [ha, SymValEnv.insert_self]
    · have hne : SymTy.array elemTy' len ≠ SymTy.array elemTy len := fun h => by cases h; exact heq_sym rfl
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hne), SymValEnv.insert_self]
  have hev_env : ∀ {v τ a}, v.containsSym σ = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v τ a := fun hv hev =>
    cm_evalSymVal_hole_write_vals hstat' hvals_ne rfl hsn_old
      (fun t₂ ℓ' sn₂ ht₂ hr₂ => hdisj_sn t₂ ℓ' sn₂ ht₂ hr₂ hns_l hns_b (by simp [SymVal.containsLoanShr]))
      (fun ℓ' t₁ sn₁ hf₁ ht₁ hr₁ => hshr_pres ℓ' t₁ sn₁ hf₁ ht₁ hr₁) hv hev
  have hev_valB : ∀ {v τ a}, v.containsSym σ = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' v τ a := fun hv hev =>
    cm_evalSymVal_hole_write_vals (by simpa [SymState.withGhostStaticLoans] using hstat') hvalsB_ne rfl
      (fun t₁ ℓ' sn₁ ht₁ hr₁ => hsn_old t₁ ℓ' sn₁ ht₁ ((SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht₁).symm.trans hr₁))
      (fun t₂ ℓ' sn₂ ht₂ hr₂ => hdisj_sn t₂ ℓ' sn₂ ht₂ ((SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht₂).symm.trans hr₂) hns_l hns_b (by simp [SymVal.containsLoanShr]))
      (cm_shrPres_withGhost extShrLoans hshr_pres) hv hev
  refine ⟨a_arr_hi, hown_eq, ?_, ?_⟩
  · refine
      { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat'] using hcoh.staticSigValid g e hs
        staticLoansWf := by simpa [hstat'] using hcoh.staticLoansWf
        symCoherent := fun s τ' hc => by
          rcases hdisj_symTy s τ' hc with hs | ⟨hne, hc₀⟩
          · cases hs; right
            exact ⟨elemTy', len, H_arr, hres_arr', a_arr_hi, a_sl, a_arr', rfl,
              SymValTypedEnv.binds_insert_self Γ σ H_arr a_arr_hi, hvals_sl, hvals_arr',
              hlen, by simp [a_arr', xs], hbr_arr'⟩
          · rcases hcoh.symCoherent s τ' hc₀ with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
            · left; exact ⟨H, hr, ah, al, (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
                (hvals_ne s τ' hne).trans hv, hbr⟩
            · right; exact ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
                (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
                (hvals_ne s (.slice el₀) hne).trans hsl, (hvals_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
        symBCoherent := fun σ₀ τ' hc => by
          have hσ : Ω'.containsSymB σ₀ := cm_symStateContainsEnvSymBTy_containsSym hc
          rcases hcoh.symBCoherent σ₀ τ' (hsub_envSymB σ₀ τ' hc) with
            ⟨e, al, heq, hg, hor, hv, hev⟩ | ⟨el₀, l₀, e, asl, aar, heq, rfl, her, hg, hsl, har, hl, hca, hev⟩
          · exact Or.inl ⟨e, al, heq, hg, hor, by
              have hne : σ₀ ≠ σ := by
                rcases hdisj_symBTy σ₀ τ' hc with hs | ⟨hne, _⟩; · cases hs; · exact hne
              exact (hvals_ne σ₀ τ' hne).trans hv,
              hev_valB (hevac σ₀ e hg).1 hev⟩
          · have hne : σ₀ ≠ σ := by
              rcases hdisj_symBTy σ₀ τ' hc with hs | ⟨hne, _⟩; · cases hs; · exact hne
            exact Or.inr ⟨el₀, l₀, e, asl, aar, heq, rfl, her, hg,
              (hvals_ne σ₀ (.slice el₀) hne).trans hsl, (hvals_ne σ₀ (.array el₀ l₀) hne).trans har, hl, hca,
              hev_valB (hevac σ₀ e hg).1 hev⟩
        symBPlainSymCoherent := fun σ_b e s τ₀ hΩ' hg hcs => by
          have hne : s ≠ σ := fun heq => by
            subst heq; rcases hcs with hv | hi
            · have := cm_containsSym_of_symValContainsSymTy hv; rw [(hevac σ_b e hg).1] at this; cases this
            · exact (hevac σ_b e hg).2 τ₀ hi
          rcases hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsub_symB σ_b hΩ') hg hcs with
            ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · exact Or.inl ⟨H, hr, ah, al, (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
              (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
          · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
              (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
              (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
        symBInnerCoherent := fun σ_b e hΩ' hg =>
          cm_symBInnerCoherent_hole_write_vals hev_valB e.inner e.valSym e.origTy
            (hcoh.symBInnerCoherent σ_b e (hsub_symB σ_b hΩ') hg) (hevac σ_b e hg).2
        pinCoherent := fun ℓ_root snap H ah w u ⟨sh, hr⟩ hpin => by
          obtain ⟨sh₀, sn₀, hr₀⟩ := hsub_host ℓ_root ⟨sh, snap, hr⟩
          obtain ⟨τ_s, hr_s, al, hbr, hev⟩ := hcoh.pinCoherent ℓ_root sn₀ H ah w u ⟨sh₀, hr₀⟩ hpin
          exact ⟨τ_s, hr_s, al, hbr, hev_env (hsn_old (.symHole sh₀) ℓ_root sn₀ rfl hr₀) hev⟩
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
          rcases hcoh.shrLoanSnapEval ℓ' ty_b τ (hsub_bsTy ℓ' ty_b hocc) heq hcar with
            ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
          · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
            exact Or.inl ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, hev_env (hsn_old t_loan ℓ' snap ht hr) hev⟩
          · exact Or.inr (Or.inl hglob)
          · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat'] using hs, hng, hgt, heqr, hcr⟩)
        resLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
          obtain ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ' ty_b τ (hsub_brTy ℓ' ty_b hocc) heq hcar
          obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
          exact ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, hev_env (hsn_old t_loan ℓ' snap ht hr) hev⟩ }
  · refine ⟨fun s hs τ₀ => ?_, fun ℓ' ty' hs => hsbLeaf.2.1 ℓ' ty' (by simpa [SymState.getStaticLoan?, hstat'] using hs),
      fun σ₀ e hΩ' hg => ?_⟩
    · rcases hdisj_all s hs with hc_v | ⟨hne, hs₀⟩
      · have hs_eq : s = σ := by simp [SymVal.containsSym] at hc_v; exact hc_v
        subst hs_eq
        dsimp only [vals_symB', env', SymExecEnv.insertVal]
        by_cases hτ : τ₀ = .array elemTy len
        · subst hτ; simp [SymValEnv.insert_self]
        · rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hτ), SymValEnv.insert_ne _ _ _ _ (Or.inr hτ)]
          by_cases hτ' : τ₀ = .array elemTy' len
          · subst hτ'; simp [SymValEnv.insert_self]
          · change (({ vals_symB with sym := fun s' t => if s' == s then env_exec.vals s' t else vals_symB s' t }).insert s (.array elemTy' len) a_arr') s τ₀ = _
            rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hτ'), SymValEnv.insert_ne _ _ _ _ (Or.inr hτ')]; simp
      · exact (hvalsB_ne s τ₀ hne).trans ((hsbLeaf.1 s hs₀ τ₀).trans (hvals_ne s τ₀ hne).symm)
    · have hb0 := hsbLeaf.2.2 σ₀ e (hsub_symB σ₀ hΩ') hg
      refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
      · have hne : s ≠ σ := fun heq => by
          subst heq; have hc := cm_containsSym_of_symValContainsSymTy hs
          rw [(hevac σ₀ e hg).1] at hc; cases hc
        rcases hb0.1 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
        · exact Or.inl ⟨H, hr, ah, al, (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
            (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
        · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
            (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
            (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
      · have hne : s ≠ σ := fun heq => by subst heq; exact (hevac σ₀ e hg).2 τ₀ hs
        rcases hb0.2 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
        · exact Or.inl ⟨H, hr, ah, al, (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
            (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
        · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
            (SymValTypedEnv.binds_insert_ne Γ hne H_arr a_arr_hi).mpr hb,
            (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩

/-- `#10`: Build updated `(Γ', vals_symB')` and preserve `SymEnvCoherence` & `SymBLeafCoherent`
    for `endMutLoanLocalUnsizeSymB`, supporting `.slice`, `.ignored`, and `.sym σ_e` payloads. -/
theorem cs_unsize_symBCoherence_upd
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω₁ Ω' : SymState} {hl h_bor : SymHole} {ℓ : LLBC.Loan}
    {elemTy elemTy' : SymTy} {len : Nat} {σ : SymId}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {Γ' : SymValTypedEnv T GF Eff pc} {vals_symB_base : SymValEnv sc.ctx}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ Γ_symB vals_symB env_exec)
    (hevac : ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀)
    (hloan : hl.read? Ω = some (.loanMut ℓ (.array elemTy len)))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))))
    (hns_l : hl.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
    (hupd₂ : hl.write? Ω₁ (.symB σ (.slice elemTy')) = some Ω')
    (heq_el : elemTy'.eqUpToErasedRegions elemTy = true)
    (a_sl : sc.ctx.carrier (.slice elemTy'))
    (hval_sl : env_exec.vals σ (.slice elemTy') = some a_sl)
    (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len)
    (hΓ'_Ω : ∀ s, Ω'.containsSym s → Γ'.get? s = Γ.get? s)
    (hvalB_Ω : ∀ s τ₀, Ω'.containsSym s → vals_symB_base s τ₀ = vals_symB s τ₀)
    (hstat_B : vals_symB_base.stat = vals_symB.stat)
    (hbind_other : ∀ σ₀ e, σ₀ ≠ σ → Ω'.containsSymB σ₀ → Γ_symB.get? σ₀ = some e →
      (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym →
        Γ'.get? s = Γ.get? s ∧ vals_symB_base s τ₀ = vals_symB s τ₀ ∧ s ≠ σ) ∧
      (∀ s τ₀, e.inner.ContainsPlainSymTy s τ₀ →
        Γ'.get? s = Γ.get? s ∧ vals_symB_base s τ₀ = vals_symB s τ₀ ∧ s ≠ σ) ∧
      (∀ {τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB e.valSym τ a →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB_base e.valSym τ a) ∧
      (SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB e.inner e.valSym e.origTy →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB_base e.inner e.valSym e.origTy))
    (hsym_σ : ∀ e, Γ_symB.get? σ = some e →
      (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym →
        SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB_base s τ₀) ∧
      (∀ s τ₀, e.inner.ContainsPlainSymTy s τ₀ →
        SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB_base s τ₀) ∧
      (∀ a_e, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB e.valSym e.origTy a_e →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB_base e.valSym e.origTy a_e) ∧
      (SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB e.inner e.valSym e.origTy →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB_base e.inner e.valSym e.origTy)) :
    let he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy := SymTy.eraseSlotTy_eq_of_eqUpToErasedRegions heq_el
    let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
    let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
    let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
    let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
    let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
    let vals_symB' := (vals_symB_base.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' Γ' Γ_symB S L env' vals_symB' extShrLoans ∧
    SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ' Γ_symB vals_symB' env' := by
  intro he xs xs' a_arr' a_arr env' vals_symB'
  obtain ⟨hdisj_loc, hdisj_an, hloan_mid⟩ := cs_endMutLoanLocal_disjoint_roots hloan hbor hupd₁ hupd₂
  obtain ⟨habs', hstat', hsub_sym, hsub_symB, hsub_envSym, hsub_envSymB, _, _, _,
      hsub_host, _, _, _, hsub_bsTy, hsub_brTy, _, hshr_pres, _⟩ :=
    cs_endMutLoanLocal_back_sub hloan hbor hns_l hns_b (by simp [SymVal.hasLoans])
      (by simp [coerceEndedMutVal]) hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
  obtain ⟨hdisj_symTy, hdisj_symBTy, hdisj_all, hdisj_sn⟩ :=
    cm_endMutLoanLocal_sym_disj hwf hbor hupd₁ hloan_mid hupd₂ (by simp [SymVal.containsSym])
  have hsn_old : ∀ (t₁ : SymReadTarget) ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      sn₁.containsSym σ = false :=
    cm_write_loanShr_read?_not_containsSym (cm_bot_write_vanish_sym hwf hbor hupd₁ (by simp [SymVal.containsSym]))
      hbor hupd₁ hns_b (fun _ => by simp [SymVal.containsLoanShr])
  have hvals_ne : ∀ s τ₀, s ≠ σ → env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ hne => by
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne), SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
  have hvalsB_ne : ∀ s τ₀, s ≠ σ → vals_symB' s τ₀ = vals_symB_base s τ₀ := fun s τ₀ hne => by
    dsimp only [vals_symB']
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
    change (({ vals_symB_base with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB_base s' τ' }).insert σ _ _) s τ₀ = vals_symB_base s τ₀
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]; simp [beq_false_of_ne hne]
  have hvals_sl : env'.vals σ (.slice elemTy') = some a_sl := by
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h)),
        SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h))]
    exact hval_sl
  have hvals_arr' : env'.vals σ (.array elemTy' len) = some a_arr' := by
    dsimp only [env', SymExecEnv.insertVal]
    by_cases heq_sym : elemTy = elemTy'
    · subst heq_sym; have hxs : xs' = xs := by simp [xs', xs]
      have ha : a_arr = a_arr' := by simp [a_arr, a_arr', hxs]
      rw [ha, SymValEnv.insert_self]
    · have hne : SymTy.array elemTy' len ≠ SymTy.array elemTy len := fun h => by cases h; exact heq_sym rfl
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hne), SymValEnv.insert_self]
  have hev_env : ∀ {v τ a}, v.containsSym σ = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v τ a := fun hv hev =>
    cm_evalSymVal_hole_write_vals hstat' hvals_ne rfl hsn_old
      (fun t₂ ℓ' sn₂ ht₂ hr₂ => hdisj_sn t₂ ℓ' sn₂ ht₂ hr₂ hns_l hns_b (by simp [SymVal.containsLoanShr]))
      (fun ℓ' t₁ sn₁ hf₁ ht₁ hr₁ => hshr_pres ℓ' t₁ sn₁ hf₁ ht₁ hr₁) hv hev
  have hev_valB : ∀ {v τ a}, v.containsSym σ = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB_base v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' v τ a := fun hv hev =>
    cm_evalSymVal_hole_write_vals (by simpa [SymState.withGhostStaticLoans] using hstat') hvalsB_ne rfl
      (fun t₁ ℓ' sn₁ ht₁ hr₁ => hsn_old t₁ ℓ' sn₁ ht₁ ((SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht₁).symm.trans hr₁))
      (fun t₂ ℓ' sn₂ ht₂ hr₂ => hdisj_sn t₂ ℓ' sn₂ ht₂ ((SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht₂).symm.trans hr₂) hns_l hns_b (by simp [SymVal.containsLoanShr]))
      (cm_shrPres_withGhost extShrLoans hshr_pres) hv hev
  refine ⟨?_, ?_⟩
  · refine
      { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat'] using hcoh.staticSigValid g e hs
        staticLoansWf := by simpa [hstat'] using hcoh.staticLoansWf
        symCoherent := fun s τ' hc => by
          have hs_ne : s ≠ σ := by
            rcases hdisj_symTy s τ' hc with hv | ⟨hne, _⟩; · cases hv; · exact hne
          have hΓ_s := hΓ'_Ω s (cm_symStateContainsEnvSymTy_containsSym hc)
          rcases hcoh.symCoherent s τ' (hsub_envSym s τ' hc) with
            ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · left; exact ⟨H, hr, ah, al, by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
              (hvals_ne s τ' hs_ne).trans hv, hbr⟩
          · right; exact ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
              (hvals_ne s (.slice el₀) hs_ne).trans hsl, (hvals_ne s (.array el₀ l₀) hs_ne).trans har, hl, hca, hbr⟩
        symBCoherent := fun σ₀ τ' hc => by
          have hσ' : Ω'.containsSymB σ₀ := cm_symStateContainsEnvSymBTy_containsSym hc
          by_cases hσ_eq : σ₀ = σ
          · subst hσ_eq
            have hτ : τ' = .slice elemTy' := by
              rcases hdisj_symBTy σ₀ τ' hc with hb | ⟨hne, _⟩; · cases hb; rfl; · exact absurd rfl hne
            subst hτ
            rcases hcoh.symBCoherent σ₀ (.slice elemTy') (hsub_envSymB σ₀ (.slice elemTy') hc) with
              ⟨e, al, heq, hg, hor, hv, hev⟩ | ⟨el₀, l₀, e, asl, aar, heq, hteq, her, hg, hsl, har, hl₀, hca, hev⟩
            · exact Or.inl ⟨e, al, heq, hg, hor, (by simpa [hor] using hvals_sl),
                hev_valB (hevac σ₀ e hg).1 ((hsym_σ e hg).2.2.1 (cast heq.symm al) hev)⟩
            · cases hteq
              have hl_eq : l₀ = len := by rw [hval_sl] at hsl; cases hsl; exact hl₀.symm.trans hlen
              subst hl_eq
              have ha_eq : aar = a_arr' := by
                rw [hval_sl] at hsl; cases hsl
                exact cast_inj (sc.ctx.carrier_array elemTy' l₀) (hca.trans (by simp [a_arr', xs]))
              subst ha_eq
              exact Or.inr ⟨elemTy', l₀, e, a_sl, a_arr', heq, rfl, her, hg, hvals_sl, hvals_arr',
                hlen, by simp [a_arr', xs],
                hev_valB (hevac σ₀ e hg).1 ((hsym_σ e hg).2.2.1 (cast heq.symm a_arr') hev)⟩
          · rcases hcoh.symBCoherent σ₀ τ' (hsub_envSymB σ₀ τ' hc) with
              ⟨e, al, heq, hg, hor, hv, hev⟩ | ⟨el₀, l₀, e, asl, aar, heq, rfl, her, hg, hsl, har, hl, hca, hev⟩
            · have hbo := (hbind_other σ₀ e hσ_eq hσ' hg).2.2.1
              refine Or.inl ⟨e, al, heq, hg, hor, (hvals_ne σ₀ τ' hσ_eq).trans hv,
                hev_valB (hevac σ₀ e hg).1 (hbo hev)⟩
            · have hbo := (hbind_other σ₀ e hσ_eq hσ' hg).2.2.1
              refine Or.inr ⟨el₀, l₀, e, asl, aar, heq, rfl, her, hg,
                (hvals_ne σ₀ (.slice el₀) hσ_eq).trans hsl, (hvals_ne σ₀ (.array el₀ l₀) hσ_eq).trans har, hl, hca,
                hev_valB (hevac σ₀ e hg).1 (hbo hev)⟩
        symBPlainSymCoherent := fun σ_b e s τ₀ hΩ' hg hcs => by
          by_cases hσ_eq : σ_b = σ
          · subst hσ_eq
            have hbc := hsym_σ e hg
            have hres : SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB_base s τ₀ :=
              hcs.elim (hbc.1 s τ₀) (hbc.2.1 s τ₀)
            have hne : s ≠ σ_b := fun heq => by
              subst heq; rcases hcs with hv | hi
              · have := cm_containsSym_of_symValContainsSymTy hv; rw [(hevac σ_b e hg).1] at this; cases this
              · exact (hevac σ_b e hg).2 τ₀ hi
            rcases hres with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
            · exact Or.inl ⟨H, hr, ah, al, hb, (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
            · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb,
                (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
          · have hbo := hbind_other σ_b e hσ_eq hΩ' hg
            obtain ⟨hΓ_s, hvb_s, hne⟩ := hcs.elim (hbo.1 s τ₀) (hbo.2.1 s τ₀)
            rcases hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsub_symB σ_b hΩ') hg hcs with
              ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
            · exact Or.inl ⟨H, hr, ah, al, by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
                (hvalsB_ne s τ₀ hne).trans (hvb_s.trans hv), hbr⟩
            · have ⟨_, hvb_sl, _⟩ := hcs.elim (hbo.1 s (.slice el₀)) (hbo.2.1 s (.slice el₀))
              have ⟨_, hvb_ar, _⟩ := hcs.elim (hbo.1 s (.array el₀ l₀)) (hbo.2.1 s (.array el₀ l₀))
              exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
                by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
                (hvalsB_ne s (.slice el₀) hne).trans (hvb_sl.trans hsl),
                (hvalsB_ne s (.array el₀ l₀) hne).trans (hvb_ar.trans har), hl, hca, hbr⟩
        symBInnerCoherent := fun σ_b e hΩ' hg => by
          by_cases hσ_eq : σ_b = σ
          · subst hσ_eq
            exact cm_symBInnerCoherent_hole_write_vals hev_valB e.inner e.valSym e.origTy
              ((hsym_σ e hg).2.2.2 (hcoh.symBInnerCoherent σ_b e (hsub_symB σ_b hΩ') hg)) (hevac σ_b e hg).2
          · exact cm_symBInnerCoherent_hole_write_vals hev_valB e.inner e.valSym e.origTy
              ((hbind_other σ_b e hσ_eq hΩ' hg).2.2.2 (hcoh.symBInnerCoherent σ_b e (hsub_symB σ_b hΩ') hg)) (hevac σ_b e hg).2
        pinCoherent := fun ℓ_root snap H ah w u ⟨sh, hr⟩ hpin => by
          obtain ⟨sh₀, sn₀, hr₀⟩ := hsub_host ℓ_root ⟨sh, snap, hr⟩
          obtain ⟨τ_s, hr_s, al, hbr, hev⟩ := hcoh.pinCoherent ℓ_root sn₀ H ah w u ⟨sh₀, hr₀⟩ hpin
          exact ⟨τ_s, hr_s, al, hbr, hev_env (hsn_old (.symHole sh₀) ℓ_root sn₀ rfl hr₀) hev⟩
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
          rcases hcoh.shrLoanSnapEval ℓ' ty_b τ (hsub_bsTy ℓ' ty_b hocc) heq hcar with
            ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
          · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
            exact Or.inl ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, hev_env (hsn_old t_loan ℓ' snap ht hr) hev⟩
          · exact Or.inr (Or.inl hglob)
          · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat'] using hs, hng, hgt, heqr, hcr⟩)
        resLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
          obtain ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ' ty_b τ (hsub_brTy ℓ' ty_b hocc) heq hcar
          obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
          exact ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, hev_env (hsn_old t_loan ℓ' snap ht hr) hev⟩ }
  · refine ⟨fun s hs τ₀ => ?_, fun ℓ' ty' hs => hstat_B ▸ hsbLeaf.2.1 ℓ' ty' (by simpa [SymState.getStaticLoan?, hstat'] using hs),
      fun σ₀ e hΩ' hg => ?_⟩
    · rcases hdisj_all s hs with hc_v | ⟨hne, hs₀⟩
      · have hs_eq : s = σ := by simp [SymVal.containsSym] at hc_v; exact hc_v
        subst hs_eq
        dsimp only [vals_symB', env', SymExecEnv.insertVal]
        by_cases hτ : τ₀ = .array elemTy len
        · subst hτ; simp [SymValEnv.insert_self]
        · rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hτ), SymValEnv.insert_ne _ _ _ _ (Or.inr hτ)]
          by_cases hτ' : τ₀ = .array elemTy' len
          · subst hτ'; simp [SymValEnv.insert_self]
          · change (({ vals_symB_base with sym := fun s' t => if s' == s then env_exec.vals s' t else vals_symB_base s' t }).insert s (.array elemTy' len) a_arr') s τ₀ = _
            rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hτ'), SymValEnv.insert_ne _ _ _ _ (Or.inr hτ')]; simp
      · have hc_s : Ω'.containsSym s := (mem_allSyms_iff_containsSym Ω' s).mp hs
        exact (hvalsB_ne s τ₀ hne).trans ((hvalB_Ω s τ₀ hc_s).trans ((hsbLeaf.1 s hs₀ τ₀).trans (hvals_ne s τ₀ hne).symm))
    · by_cases hσ_eq : σ₀ = σ
      · subst hσ_eq
        have hbc := hsym_σ e hg
        refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
        · have hne : s ≠ σ₀ := fun heq => by
            subst heq; have hc := cm_containsSym_of_symValContainsSymTy hs
            rw [(hevac σ₀ e hg).1] at hc; cases hc
          rcases hbc.1 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · exact Or.inl ⟨H, hr, ah, al, hb, (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
          · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb,
              (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
        · have hne : s ≠ σ₀ := fun heq => by subst heq; exact (hevac σ₀ e hg).2 τ₀ hs
          rcases hbc.2.1 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · exact Or.inl ⟨H, hr, ah, al, hb, (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
          · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb,
              (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
      · have hb0 := hsbLeaf.2.2 σ₀ e (hsub_symB σ₀ hΩ') hg
        have hbo := hbind_other σ₀ e hσ_eq hΩ' hg
        refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
        · obtain ⟨hΓ_s, hvb_s, hne⟩ := hbo.1 s τ₀ hs
          rcases hb0.1 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · exact Or.inl ⟨H, hr, ah, al, by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
              (hvalsB_ne s τ₀ hne).trans (hvb_s.trans hv), hbr⟩
          · obtain ⟨_, hvb_sl, _⟩ := hbo.1 s (.slice el₀) hs
            obtain ⟨_, hvb_ar, _⟩ := hbo.1 s (.array el₀ l₀) hs
            exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
              by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
              (hvalsB_ne s (.slice el₀) hne).trans (hvb_sl.trans hsl),
              (hvalsB_ne s (.array el₀ l₀) hne).trans (hvb_ar.trans har), hl, hca, hbr⟩
        · obtain ⟨hΓ_s, hvb_s, hne⟩ := hbo.2.1 s τ₀ hs
          rcases hb0.2 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · exact Or.inl ⟨H, hr, ah, al, by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
              (hvalsB_ne s τ₀ hne).trans (hvb_s.trans hv), hbr⟩
          · obtain ⟨_, hvb_sl, _⟩ := hbo.2.1 s (.slice el₀) hs
            obtain ⟨_, hvb_ar, _⟩ := hbo.2.1 s (.array el₀ l₀) hs
            exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl,
              by simpa [SymValTypedEnv.Binds, hΓ_s] using hb,
              (hvalsB_ne s (.slice el₀) hne).trans (hvb_sl.trans hsl),
              (hvalsB_ne s (.array el₀ l₀) hne).trans (hvb_ar.trans har), hl, hca, hbr⟩

/-- `#10`: Convert `ownValLoanFracCore ... false F v_sym (.slice elemTy') (.slice vs)`
    into `ownValLoanFracCore ... false F v_sym (.array elemTy len) (.array vs)` (plus `Γ'`
    binding for `.sym σ_e`), given `vs.length = len` and `elemTy'.eqUpToErasedRegions elemTy = true`. -/
theorem cs_ownValLoanFrac_slice_to_array
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {v_sym : SymVal} {elemTy elemTy' : SymTy} {len : Nat}
    {vs : List LLBCVal}
    (heq : elemTy'.eqUpToErasedRegions elemTy = true)
    (hlen : vs.length = len)
    (hres_sl : ∀ {H_sl : HiTyRel T GF Eff pc}, sc.env.resolve? (.slice elemTy') = some H_sl →
      ∃ (H_arr : HiTyRel T GF Eff pc), sc.env.resolve? (.array elemTy len) = some H_arr)
    (hΓ_sym : ∀ {σ_e : SymId} {τ_b : SymTy} {H_sl : HiTyRel T GF Eff pc} {H_arr : HiTyRel T GF Eff pc},
      v_sym = .sym σ_e τ_b →
      sc.env.resolve? (.slice elemTy') = some H_sl →
      sc.env.resolve? (.array elemTy len) = some H_arr →
      ∀ a_sl_hi : H_sl.HiTy, Γ.Binds σ_e H_sl a_sl_hi →
        ∃ a_arr_hi : H_arr.HiTy, Γ'.Binds σ_e H_arr a_arr_hi ∧
          (H_sl.ownRel γt a_sl_hi (.slice vs) ⊢@{IProp GF} H_arr.ownRel γt a_arr_hi (.array vs)))
    (hΓ_pres : ∀ s, v_sym.containsSym s = true → (∀ σ_e τ_b, v_sym ≠ .sym σ_e τ_b) → Γ'.get? s = Γ.get? s) :
    ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v_sym (.slice elemTy') (.slice vs) ⊢@{IProp GF}
      ownValLoanFracCore sc.env L Γ' Γ_symB S γt false F v_sym (.array elemTy len) (.array vs) := by
  cases v_sym with
  | ignored _ =>
    rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | sym σ_e τ_b =>
    rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    cases hs : sc.env.resolve? (.slice elemTy') with
    | none => rw [hs]; iintro %hf; exact False.elim hf
    | some H_sl =>
      obtain ⟨H_arr, harr⟩ := hres_sl hs
      rw [hs, harr]; dsimp only
      iintro ⟨%a_sl_hi, %hb_sl, Hown⟩
      obtain ⟨a_arr_hi, hb_arr, hconv⟩ := hΓ_sym rfl hs harr a_sl_hi hb_sl
      iexists a_arr_hi; isplitr; · ipureintro; exact hb_arr
      iapply hconv; iexact Hown
  | slice et es =>
    rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
    iintro H
    by_cases hvs_es : vs.length == es.length
    · simp only [hvs_es, ↓reduceIte] at H
      have hlen_es : es.length = len := (Nat.eq_of_beq_eq_true hvs_es).symm.trans hlen
      simp only [beq_iff_eq.mpr hlen_es, hvs_es, Bool.and_self, ↓reduceIte]
      have hl : ∀ (k : Nat) (gs : List SymVal) (ls : List LLBCVal),
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F k gs (List.replicate gs.length elemTy') ls ⊢@{IProp GF}
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F k gs (List.replicate gs.length elemTy) ls := by
        intro k gs; induction gs generalizing k with
        | nil => intro ls; cases ls <;> rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
        | cons g gs ih =>
          intro ls; cases ls with
          | nil => rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons l ls' =>
            rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; dsimp only [List.length_cons, List.replicate]
            exact BI.sep_mono
              (ownValLoanFracCore_eqUpToErasedRegions sc.env L Γ Γ_symB S γt
                hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem false (F.atIdx k) g elemTy' elemTy l heq)
              (ih (k + 1) ls')
      have hcon := (hl 0 es vs).trans (ownValLoanFracListCore_congr_ctx sc.env γt false
        (fun _ _ => rfl)
        (fun s hm => hΓ_pres s (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, hm⟩) (fun _ _ h => by cases h))
        (fun _ _ => rfl) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ _ => rfl))
      iapply hcon; iexact H
    · simp only [hvs_es, Bool.false_eq_true, ↓reduceIte] at H
      irevert H; iintro %hf; exact False.elim hf
  | bot _ | loanMut _ _ | symB _ _ | loanShr _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | tuple _ | variant _ _ _ _ | array _ _ | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
    rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem cm_coerce_containsBorrowMut {ty : SymTy} {v_in v_out : SymVal}
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) (ℓ₀ : LLBC.Loan) :
    v_out.containsBorrowMut ℓ₀ = true → (SymVal.borrowMut ℓ v_in).containsBorrowMut ℓ₀ = true := by
  intro hc
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · simpa [SymVal.containsBorrowMut] using Or.inr hc
  · simp [SymVal.containsBorrowMut] at hc

theorem cm_hasLoans_false_ne_plug_loanMut {v : SymVal} (hnl : v.hasLoans = false)
    {ℓ₀ : LLBC.Loan} {ty₀ : SymTy} : ∀ (K : SymValCtx), v ≠ K.plug (.loanMut ℓ₀ ty₀) := fun K heq => by
  have hc : v.containsLoan ℓ₀ = true := by
    rw [heq]; exact (mem_loansInVal_iff ℓ₀ _).mp ((mem_loansInVal_plug K (.loanMut ℓ₀ ty₀) ℓ₀).mpr (Or.inr (by simp [loansInVal])))
  rw [SymVal.containsLoan_false_of_hasLoans hnl] at hc; cases hc

theorem cm_hole_write_symHoleHostedLoanMut_back
    {Ω Ω_a : SymState} {h_w : SymHole} {v_old v_new : SymVal}
    (hread : h_w.read? Ω = some v_old) (hupd : h_w.write? Ω v_new = some Ω_a)
    (hnew_nl : v_new.hasLoans = false)
    (h_old_plug : ∀ (K : SymValCtx) (ℓ₀ : LLBC.Loan) (ty₀ : SymTy),
      v_old = K.plug (.loanMut ℓ₀ ty₀) → False) :
    ∀ {ℓ₀ : LLBC.Loan}, SymHoleHostedLoanMut Ω_a ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := by
  intro ℓ₀ ⟨sh, ty₀, hr⟩
  have hdisj : ∀ (C C_r : SymValCtx), C.plug v_new = C_r.plug (.loanMut ℓ₀ ty₀) →
      (cbCtxAdapt v_old C C_r).plug (.loanMut ℓ₀ ty₀) = C.plug v_old := by
    intro C; induction C with
    | hole => intro C_r heq; exfalso; exact cm_hasLoans_false_ne_plug_loanMut hnew_nl C_r heq
    | box C' ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | box Cr' => simp only [SymValCtx.plug, SymVal.box.injEq] at heq; simpa [cbCtxAdapt, SymValCtx.plug] using ih Cr' heq
      | _ => simp [SymValCtx.plug] at heq
    | borrowMut ℓ' C' ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | borrowMut ℓ'' Cr' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
        simpa [cbCtxAdapt, SymValCtx.plug] using ih Cr' heq'
      | _ => simp [SymValCtx.plug] at heq
    | loanShr ℓ' C' ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | loanShr ℓ'' Cr' =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
        simpa [cbCtxAdapt, SymValCtx.plug] using ih Cr' heq'
      | _ => simp [SymValCtx.plug] at heq
    | tuple pre C' post ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | tuple pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
        by_cases hlt1 : pre_r.length < pre.length
        · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
          have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
              pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r.set (pre.length - pre_r.length - 1) (C'.plug v_old) := by
            rw [List.set_append_right (by omega), List.set_cons_succ (by omega)]
          have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
            rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
          exact hset1.symm.trans (heq'.trans hset2)
        · by_cases hlt2 : pre.length < pre_r.length
          · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
            have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
                pre_r.set pre.length (C'.plug v_old) ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r :=
              List.set_append_left _ _ hlt2
            have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
              rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
            exact hset1.symm.trans (heq'.trans hset2)
          · obtain ⟨rfl, hmid⟩ := List.append_inj heq (by omega)
            injection hmid with hc hp; subst hp
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq, ih Cr' hc]
      | _ => simp [SymValCtx.plug] at heq
    | variant tid vid disc pre C' post ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | variant tid' vid' disc' pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩
        by_cases hlt1 : pre_r.length < pre.length
        · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
          have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
              pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r.set (pre.length - pre_r.length - 1) (C'.plug v_old) := by
            rw [List.set_append_right (by omega), List.set_cons_succ (by omega)]
          have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
            rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq]
          exact ⟨rfl, rfl, rfl, hset1.symm.trans (heq'.trans hset2)⟩
        · by_cases hlt2 : pre.length < pre_r.length
          · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
            have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
                pre_r.set pre.length (C'.plug v_old) ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r :=
              List.set_append_left _ _ hlt2
            have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
              rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq]
            exact ⟨rfl, rfl, rfl, hset1.symm.trans (heq'.trans hset2)⟩
          · obtain ⟨rfl, hmid⟩ := List.append_inj heq (by omega)
            injection hmid with hc hp; subst hp
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq, ih Cr' hc, true_and]
      | _ => simp [SymValCtx.plug] at heq
    | array et pre C' post ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | array et' pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        by_cases hlt1 : pre_r.length < pre.length
        · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
          have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
              pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r.set (pre.length - pre_r.length - 1) (C'.plug v_old) := by
            rw [List.set_append_right (by omega), List.set_cons_succ (by omega)]
          have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
            rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq]
          exact ⟨rfl, hset1.symm.trans (heq'.trans hset2)⟩
        · by_cases hlt2 : pre.length < pre_r.length
          · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
            have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
                pre_r.set pre.length (C'.plug v_old) ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r :=
              List.set_append_left _ _ hlt2
            have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
              rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq]
            exact ⟨rfl, hset1.symm.trans (heq'.trans hset2)⟩
          · obtain ⟨rfl, hmid⟩ := List.append_inj heq (by omega)
            injection hmid with hc hp; subst hp
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq, ih Cr' hc, true_and]
      | _ => simp [SymValCtx.plug] at heq
    | slice et pre C' post ih =>
      intro C_r heq; cases C_r with
      | hole => simp [SymValCtx.plug] at heq
      | slice et' pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        by_cases hlt1 : pre_r.length < pre.length
        · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
          have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
              pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r.set (pre.length - pre_r.length - 1) (C'.plug v_old) := by
            rw [List.set_append_right (by omega), List.set_cons_succ (by omega)]
          have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
            rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq]
          exact ⟨rfl, hset1.symm.trans (heq'.trans hset2)⟩
        · by_cases hlt2 : pre.length < pre_r.length
          · have heq' := congrArg (fun xs => xs.set pre.length (C'.plug v_old)) heq
            have hset1 : (pre_r ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r).set pre.length (C'.plug v_old) =
                pre_r.set pre.length (C'.plug v_old) ++ Cr'.plug (.loanMut ℓ₀ ty₀) :: post_r :=
              List.set_append_left _ _ hlt2
            have hset2 : (pre ++ C'.plug v_new :: post).set pre.length (C'.plug v_old) = pre ++ C'.plug v_old :: post := by
              rw [List.set_append_right (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq]
            exact ⟨rfl, hset1.symm.trans (heq'.trans hset2)⟩
          · obtain ⟨rfl, hmid⟩ := List.append_inj heq (by omega)
            injection hmid with hc hp; subst hp
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq, ih Cr' hc, true_and]
      | _ => simp [SymValCtx.plug] at heq
  rcases cntWrite?_root_replace hread hupd with ⟨x, _, hbx, hx, hroot, rfl⟩ | ⟨u, _, hbu, hu, hroot, rfl⟩
  · cases sh with
    | anonHole _ _ => rw [hbx]; exact ⟨_, ty₀, hr⟩
    | localHole y C_r =>
      rw [hbx]
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr
        refine ⟨.localHole y (cbCtxAdapt v_old h_w.ctx C_r), ty₀, ?_⟩
        simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff]; rw [hroot]; exact (hdisj h_w.ctx C_r hr).symm
      · simp only [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr ⊢
        exact ⟨.localHole y C_r, ty₀, hr⟩
  · cases sh with
    | localHole _ _ => rw [hbu]; exact ⟨_, ty₀, hr⟩
    | anonHole w C_r =>
      rw [hbu]
      by_cases hwu : w = u
      · subst hwu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        refine ⟨.anonHole w (cbCtxAdapt v_old h_w.ctx C_r), ty₀, ?_⟩
        simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff]; rw [hroot]; exact (hdisj h_w.ctx C_r hr).symm
      · simp only [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr ⊢
        exact ⟨.anonHole w C_r, ty₀, hr⟩

/-- `ExtRootLoanMapInj` preservation across two-step `endMutLoanLocal` (`#8`, `#9`, `#10`). -/
theorem cs_endMutLoanLocal_extRootLoanMapInj
    {ext : ExtSigEnv} {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Ω Ω₁ Ω' : SymState} {h_bor hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hloan : hl.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hns_l : hl.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hv_nol : v_in.hasLoans = false) (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hdisj_loc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y)
    (hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w) :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have hv_out_nol : v_out.hasLoans = false := (coerceEndedMutVal_hasLoans hcoerce).trans hv_nol
  have hsub := cs_endMutLoanLocal_back_sub hloan hbor hns_l hns_b hv_nol hcoerce hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
  have hsub_mut : ∀ ℓ₀, SymHoleHostedLoanMut Ω' ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := by
    intro ℓ₀ h
    have h1 := cm_hole_write_symHoleHostedLoanMut_back hloan_mid hupd₂ hv_out_nol
      (fun K ℓ₁ ty₁ heq => by cases K with | hole => cases heq | _ => simp [SymValCtx.plug] at heq) h
    exact cm_hole_write_symHoleHostedLoanMut_back hbor hupd₁ (by simp [SymVal.hasLoans])
      (fun K ℓ₁ ty₁ heq => by
        cases K with
        | hole => cases heq
        | borrowMut _ K' =>
          simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
          exact cm_hasLoans_false_ne_plug_loanMut hv_nol K' heq.2
        | _ => simp [SymValCtx.plug] at heq) h1
  have hsub_bm : ∀ ℓ₀, Ω'.containsBorrowMut ℓ₀ → Ω.containsBorrowMut ℓ₀ := fun ℓ₀ hc => by
    have hsplit_bm : ∀ {v₁ v₂ : SymVal}, ¬ v₁.containsBorrowMut ℓ₀ = true →
        ∀ C : SymValCtx, (C.plug v₂).containsBorrowMut ℓ₀ = true →
          v₂.containsBorrowMut ℓ₀ = true ∨ (C.plug v₁).containsBorrowMut ℓ₀ = true := fun h1 C hc =>
      cm_split_pred_plug (fun v => v.containsBorrowMut ℓ₀ = true)
        (fun h => by simpa [SymVal.containsBorrowMut] using h)
        (fun h => by simpa [SymVal.containsBorrowMut] using h)
        (fun h => by simpa [SymVal.containsBorrowMut] using h)
        cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
        (fun h => by simpa [SymVal.containsBorrowMut] using h)
        (fun h => by simpa [SymVal.containsBorrowMut] using h)
        (fun h => by simpa [SymVal.containsBorrowMut] using h)
        cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk (by simp [h1]) C hc
    have hind_bm : ∀ {v_a v_b : SymVal}, (v_a.containsBorrowMut ℓ₀ = true → v_b.containsBorrowMut ℓ₀ = true) →
        ∀ C : SymValCtx, (C.plug v_a).containsBorrowMut ℓ₀ = true → (C.plug v_b).containsBorrowMut ℓ₀ = true :=
      fun hab C h => cm_plug_ind_sub (fun v => v.containsBorrowMut ℓ₀ = true)
        (fun h => by simpa [SymVal.containsBorrowMut] using h) (fun h => by simpa [SymVal.containsBorrowMut] using h)
        (fun h => by simpa [SymVal.containsBorrowMut] using h) cm_list_any_true cm_list_any_true cm_list_any_true cm_list_any_true
        (fun h => by simpa [SymVal.containsBorrowMut] using h) (fun h => by simpa [SymVal.containsBorrowMut] using h)
        (fun h => by simpa [SymVal.containsBorrowMut] using h) cm_list_any_mk cm_list_any_mk cm_list_any_mk cm_list_any_mk hab C h
    have hput_vin : v_out.containsBorrowMut ℓ₀ = true → Ω.containsBorrowMut ℓ₀ := fun hvo => by
      have hbm := cm_coerce_containsBorrowMut hcoerce ℓ₀ hvo
      cases h_bor with
      | localHole x_b C_b =>
        simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x_b <;> simp [hx] at hbor
        rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor
        exact Or.inl ⟨x_b, _, hx, hbor ▸ hind_bm (fun _ => hbm) C_b hbm⟩
      | anonHole u_b C_b =>
        simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u_b <;> simp [hu] at hbor
        rw [SymValCtx.extract?_eq_some_iff] at hbor
        exact Or.inr (Or.inl ⟨u_b, _, hu, hbor ▸ hind_bm (fun _ => hbm) C_b hbm⟩)
    have hstep1 : Ω₁.containsBorrowMut ℓ₀ → Ω.containsBorrowMut ℓ₀ := by
      rintro (⟨y, vy, hy, hvy⟩ | ⟨u, vu, hu, hvu⟩ | ⟨A, hA, hcA⟩)
      · rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, _, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
        · by_cases hyx : y = x_b
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
            rcases hsplit_bm (by simp [SymVal.containsBorrowMut]) h_bor.ctx hvy with hb | hctx
            · cases hb
            · exact Or.inl ⟨y, _, hx, hroot ▸ hind_bm (fun h => absurd h (by simp [SymVal.containsBorrowMut])) h_bor.ctx hctx⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inl ⟨y, vy, hy, hvy⟩
      · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, _, hu, hroot, rfl⟩
        · exact Or.inr (Or.inl ⟨u, vu, hu, hvu⟩)
        · by_cases huu : u = u_b
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            rcases hsplit_bm (by simp [SymVal.containsBorrowMut]) h_bor.ctx hvu with hb | hctx
            · cases hb
            · exact Or.inr (Or.inl ⟨u, _, hu, hroot ▸ hind_bm (fun h => absurd h (by simp [SymVal.containsBorrowMut])) h_bor.ctx hctx⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu; exact Or.inr (Or.inl ⟨u, vu, hu, hvu⟩)
      · exact Or.inr (Or.inr ⟨A, (SymHole.write?_abs_eq hupd₁) ▸ hA, hcA⟩)
    rcases hc with ⟨y, vy, hy, hvy⟩ | ⟨u, vu, hu, hvu⟩ | ⟨A, hA, hcA⟩
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, _, hx, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hyx : y = x_l
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          rcases hsplit_bm (by simp [SymVal.containsBorrowMut]) hl.ctx hvy with hvo | hctx
          · exact hput_vin hvo
          · exact hstep1 (Or.inl ⟨y, _, hx, hroot ▸ hind_bm (fun h => absurd h (by simp [SymVal.containsBorrowMut])) hl.ctx hctx⟩)
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact hstep1 (Or.inl ⟨y, vy, hy, hvy⟩)
      · exact hstep1 (Or.inl ⟨y, vy, hy, hvy⟩)
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, _, hu, hroot, rfl⟩
      · exact hstep1 (Or.inr (Or.inl ⟨u, vu, hu, hvu⟩))
      · by_cases huu : u = u_l
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          rcases hsplit_bm (by simp [SymVal.containsBorrowMut]) hl.ctx hvu with hvo | hctx
          · exact hput_vin hvo
          · exact hstep1 (Or.inr (Or.inl ⟨u, _, hu, hroot ▸ hind_bm (fun h => absurd h (by simp [SymVal.containsBorrowMut])) hl.ctx hctx⟩))
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm huu)] at hu; exact hstep1 (Or.inr (Or.inl ⟨u, vu, hu, hvu⟩))
    · exact hstep1 (Or.inr (Or.inr ⟨A, (SymHole.write?_abs_eq hupd₂) ▸ hA, hcA⟩))
  exact hinj.mono (fun ℓ₀ ty₀ hs => by simpa [SymState.getStaticLoan?, hsub.2.1] using hs)
    (fun ℓ₀ hr => by
      rcases hr with h1 | ⟨e, he, hel, hst⟩ | h3 | ⟨hm, hbm⟩
      · exact Or.inl (hsub.2.2.2.2.2.2.2.2.2.1 ℓ₀ h1)
      · exact Or.inr (Or.inl ⟨e, he, hel, by simpa [SymState.getStaticLoan?, hsub.2.1] using hst⟩)
      · exact Or.inr (Or.inr (Or.inl (hsub_mut ℓ₀ h3)))
      · exact Or.inr (Or.inr (Or.inr ⟨hm, hsub_bm ℓ₀ hbm⟩)))
    (fun ℓ₀ hn => by
      rcases hn with h1 | h3 | ⟨hm, hbm⟩
      · exact Or.inl (hsub.2.2.2.2.2.2.2.2.2.1 ℓ₀ h1)
      · exact Or.inr (Or.inl (hsub_mut ℓ₀ h3))
      · exact Or.inr (Or.inr ⟨hm, hsub_bm ℓ₀ hbm⟩))
    (fun ℓ₀ ⟨_, hst⟩ => ⟨_, by simpa [SymState.getStaticLoan?, hsub.2.1] using hst⟩)
    (fun ℓ₀ ⟨A, hA, sn, hs⟩ => ⟨A, hsub.1 ▸ hA, sn, hs⟩)

end MutBridgeHelpers

end Aeneas.IrisWP


