/-
  Phase-2 `OwnState` Upgrade of Core Rvalue Evaluation Soundness
  (`Aeneas.IrisWP.EvalRvalSoundCore`, Milestone `M58` Part 1).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundCore`
  Upgrades `EvalRvalSoundCore` to the `[s₀, s₁)`-ranged `EvalRvalRange` operational semantics
  (`SemanticsITreeCore.lean:2080–2550`) and unified `CharonSimInv` / `CharonSimInvPending`
  (`pushPendingAnons`, `[P1-ERS-1..6]`, `[P2-ERS-1]`, `[P3-ERS-1]`, `[P1-5]`, `[P1-XMOD-1]`):
  - **Section 1**: `[s₀, s₁)` 23-constructor `evalRvalRange_freshSym_le`, concrete
    `SymPlaceFocusRel`, `CharonExtPinUnsizeMutStable`, `RvalWellTyped`, `RvalAggregateLayoutWf`,
    `CharonRvalStaticWf` (`Type 2`, zero `LValWP` bypass hooks), and `evalPlace_pending_focus_p2`.
  - **Section 2**: Core `[s₀, s₁)` `EvalRvalRange` soundness (`use`, `unaryScalar`, `binaryChecked`
    with `checkPatOp` `.Pattern` wrapper stepping).
  - **Section 3**: Aggregate `[s₀, s₁)` `EvalRvalRange` soundness (`Tuple`, `Struct` including
    2-field `Box<T, Global>` transmute evaluating tail ZST ops before `.adt` repack, `Enum`, `Array`).
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundArith
import Proofs.Aeneas.Std.AeneasStdBridge
import Proofs.LLBC.AstWP
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId TraitClauseId
  VariantId FieldId LocalId Disambiguator IntTy UIntTy IntegerTy FloatTy ScalarTy BorrowKind
  RefKind OverflowMode BinOp NullOp BuiltinTy ItemMeta)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `[s₀, s₁)` Fresh-Symbol Bounds, `SymEnvValsAgreeSymOn`, & `CharonRvalStaticWf` -/

section RvalFreshSymAndStaticWf

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem evalOperandsRange_freshSym_le
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} (ws : List SymVal)
      {ops : List MiniRust.LLBC.Reg.Operand} {vs : List SymVal} {τs : List SymTy}
      {it_ops : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))},
      (pushPendingAnons Ω ws).freshSym ≤ s₀ →
      EvalOperandsRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω ops vs τs Ω' it_ops →
      (pushPendingAnons Ω' (ws ++ vs)).freshSym ≤ s₁
  | _, _, _, _, ws, [], [], [], _, hs₀, .nil hle _ => by simpa using Nat.le_trans hs₀ hle
  | _, _, _, _, ws, [_], [_], [_], _, hs₀, .single hop _ _ => evalOperandRange_freshSym_le hs₀ hop
  | _, _, _, _, ws, _ :: _ :: _, v₁ :: _ :: _, _ :: _ :: _, _, hs₀, .cons hop₁ hrest _ _ => by
    have hs_mid := evalOperandRange_freshSym_le (vs := ws) hs₀ hop₁
    simpa [List.append_assoc] using evalOperandsRange_freshSym_le (ws ++ [v₁]) hs_mid hrest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_pushed_single_freshSym_le_of_lt
    {Ω : SymState} {v : SymVal} {s₁ : SymId}
    (hs₁_pos : 1 ≤ s₁)
    (hΩ : ∀ σ ∈ Ω.allSyms, σ < s₁)
    (hv : ∀ σ, v.containsSym σ = true → σ < s₁) :
    (pushPendingAnons Ω [v]).freshSym ≤ s₁ := by
  refine freshSym_le_of_all_lt hs₁_pos fun σ hσ => ?_
  rw [mem_allSyms_iff_containsSym] at hσ
  rcases hσ with ⟨x, w, hx, hwc⟩ | ⟨u, w, hu, hwc⟩ | ⟨A, hA, hAc⟩
  · rw [pushPendingAnons_getLocal?] at hx
    exact hΩ σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, w, hx, hwc⟩))
  · rcases (pushPendingAnons_exists_anon_iff Ω [v] w).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hw_mem
    · exact hΩ σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u₀, w, hu₀, hwc⟩)))
    · simp only [List.mem_singleton] at hw_mem; subst hw_mem; exact hv σ hwc
  · rw [pushPendingAnons_abs] at hA
    exact hΩ σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, hAc⟩)))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
def natToUsizeCarrier? (ctx : PolyTyCtx Eff krate fd) (n : Nat) :
    Option (ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) :=
  (_root_.Aeneas.Std.UScalar.ofNat? 64 .Usize n).map (cast (ctx.carrier_uint .Usize).symm)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_natToUsizeCarrier?_eq_int {ctx : PolyTyCtx Eff krate fd} {n : Nat}
    {a : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))}
    (h : natToUsizeCarrier? ctx n = some a) :
    intToIntegerCarrier? ctx (.Unsigned .Usize) (Int.ofNat n) = some a := by
  unfold natToUsizeCarrier? at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨u, hu, rfl⟩
  obtain ⟨hlt, hnat⟩ := (_root_.Aeneas.Std.UScalar.ofNat?_eq_some_iff n u).mp hu
  have hrep : _root_.Aeneas.Std.UScalar.canRepresent 64 .Usize (Int.ofNat n) = true := by
    rw [_root_.Aeneas.Std.UScalar.canRepresent_iff_lt]
    exact ⟨Int.natCast_nonneg n, by
      rw [← _root_.Aeneas.Std.int_ofNat_two_pow]; exact Int.ofNat_lt.mpr hlt⟩
  have hval : u.val = Int.ofNat n := by
    change Int.ofNat u.bv.toNat = Int.ofNat n
    rw [show u.bv.toNat = u.toNat from rfl, hnat]
  have hint : _root_.Aeneas.Std.UScalar.ofInt? 64 .Usize (Int.ofNat n) = some u :=
    (_root_.Aeneas.Std.UScalar.ofInt?_eq_some_iff (Int.ofNat n) u).mpr ⟨hrep, hval⟩
  simp [intToIntegerCarrier?, ← Int.ofNat_eq_natCast, hint]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem natToUsizeCarrierITree_of_some {ctx : PolyTyCtx Eff krate fd} {n : Nat}
    {a : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))}
    (h : natToUsizeCarrier? ctx n = some a) :
    natToUsizeCarrierITree ctx n = pure a := by
  unfold natToUsizeCarrier? natToUsizeCarrierITree at *
  cases hu : _root_.Aeneas.Std.UScalar.ofNat? 64 .Usize n <;> simp [hu] at h ⊢
  rw [h]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem natToUsizeCarrierITree_of_none {ctx : PolyTyCtx Eff krate fd} {n : Nat}
    (h : natToUsizeCarrier? ctx n = none) :
    natToUsizeCarrierITree ctx n = Aeneas.ITree.ub "natToUsize overflow" := by
  unfold natToUsizeCarrier? natToUsizeCarrierITree at *
  cases hu : _root_.Aeneas.Std.UScalar.ofNat? 64 .Usize n <;> simp [hu] at h ⊢

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_hole_write_allSyms_sub
    {Ω Ω' : SymState} {h : SymHole} {w_new : SymVal}
    (hw : h.write? Ω w_new = some Ω')
    (hw_sub : ∀ σ, w_new.containsSym σ = true → σ ∈ Ω.allSyms) :
    ∀ σ ∈ Ω'.allSyms, σ ∈ Ω.allSyms := by
  have hctx_sub : ∀ (C : SymValCtx) (v_old : SymVal) (σ : SymId),
      (C.plug w_new).containsSym σ = true →
      (C.plug v_old).containsSym σ = true ∨ w_new.containsSym σ = true := by
    intro C v_old σ; induction C with
    | hole => exact Or.inr
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro hc; simpa [SymValCtx.plug, SymVal.containsSym] using ih (by simpa [SymValCtx.plug, SymVal.containsSym] using hc)
    | tuple pre C' post ih | variant _ _ _ pre C' post ih
    | array _ pre C' post ih | slice _ pre C' post ih =>
      intro hc
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and,
        Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with ⟨f, hpre | rfl | hpost, hf⟩
      · exact Or.inl ⟨f, Or.inl hpre, hf⟩
      · exact (ih hf).imp (fun h1 => ⟨C'.plug v_old, Or.inr (Or.inl rfl), h1⟩) id
      · exact Or.inl ⟨f, Or.inr (Or.inr hpost), hf⟩
  intro σ hσ
  rw [mem_allSyms_iff_containsSym] at hσ
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hw
    cases hx : Ω.getLocal? x <;> simp [hx] at hw
    rename_i s; cases s <;> simp at hw; rename_i root
    cases hex : C.extract? root <;> simp [hex] at hw
    have hroot := SymValCtx.extract?_eq_some_iff.mp hex
    subst hw
    rcases hσ with ⟨y, wy, hy, hwy⟩ | ⟨u, wu, hu, hwu⟩ | ⟨A, hA, hAc⟩
    · by_cases hyx : y = x
      · subst hyx; rw [SymState.getLocal?_setLocal_self] at hy; cases hy
        rcases hctx_sub C _ σ hwy with h1 | h2
        · rw [mem_allSyms_iff_containsSym]; exact Or.inl ⟨y, root, hx, hroot ▸ h1⟩
        · exact hw_sub σ h2
      · rw [SymState.getLocal?_setLocal_ne] at hy
        · rw [mem_allSyms_iff_containsSym]; exact Or.inl ⟨y, wy, hy, hwy⟩
        · exact Ne.symm hyx
    · rw [SymState.getAnon?_setLocal] at hu
      rw [mem_allSyms_iff_containsSym]; exact Or.inr (Or.inl ⟨u, wu, hu, hwu⟩)
    · rw [mem_allSyms_iff_containsSym]; exact Or.inr (Or.inr ⟨A, hA, hAc⟩)
  | anonHole u C =>
    simp only [SymHole.write?] at hw
    cases hu : Ω.getAnon? u <;> simp [hu] at hw; rename_i root
    cases hex : C.extract? root <;> simp [hex] at hw
    have hroot := SymValCtx.extract?_eq_some_iff.mp hex
    subst hw
    rcases hσ with ⟨y, wy, hy, hwy⟩ | ⟨u', wu, hu', hwu⟩ | ⟨A, hA, hAc⟩
    · rw [SymState.getLocal?_setAnon] at hy
      rw [mem_allSyms_iff_containsSym]; exact Or.inl ⟨y, wy, hy, hwy⟩
    · by_cases huu : u' = u
      · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
        rcases hctx_sub C _ σ hwu with h1 | h2
        · rw [mem_allSyms_iff_containsSym]; exact Or.inr (Or.inl ⟨u', root, hu, hroot ▸ h1⟩)
        · exact hw_sub σ h2
      · rw [SymState.getAnon?_setAnon_ne] at hu'
        · rw [mem_allSyms_iff_containsSym]; exact Or.inr (Or.inl ⟨u', wu, hu', hwu⟩)
        · exact Ne.symm huu
    · rw [mem_allSyms_iff_containsSym]; exact Or.inr (Or.inr ⟨A, hA, hAc⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Complete 23-constructor `[s₀, s₁)` fresh-symbol bound for `EvalRvalRange`
    (matching `StmtSoundBasic.EvalRvalSoundHyp.evalRvalRange_freshSym_le` 1-for-1). -/
theorem evalRvalRange_freshSym_le
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {rv : MiniRust.LLBC.Reg.Rvalue}
    {v_new : SymVal} {τ_new : SymTy}
    {it_rv : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_new)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv) :
    (pushPendingAnons Ω₁ [v_new]).freshSym ≤ s₁ := by
  have hs₀_pos : 1 ≤ s₀ := Nat.le_trans (freshSym_pos Ω) hs₀
  cases hrv with
  | use hop => exact evalOperandRange_freshSym_le (vs := []) hs₀ hop
  | refSharedAlloc _ hexpr _ _ _ _ hread _ _ _ _ _ _ _ _ _ hwrite _ =>
    have hs_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
    have hv_sub := ers_hole_read_syms_sub_allSyms hread
    have hw_sub := ers_hole_write_allSyms_sub hwrite (fun σ hc => hv_sub σ (by simpa [SymVal.containsSym] using hc))
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_pl)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ (hw_sub σ hσ)) hs_pl)
      (fun _ hc => by simp [SymVal.containsSym] at hc)
  | refSharedReuse _ hexpr _ _ _ _ _ _ _ | refSharedStatic hexpr _ _ _ _ | refFake _ _ hexpr _ _ _ _ _ _ _ =>
    have hs_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_pl)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ) hs_pl)
      (fun _ hc => by simp [SymVal.containsSym] at hc)
  | refMut _ _ hexpr _ _ _ _ _ hread _ _ _ _ _ _ _ hwrite _ =>
    have hs_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
    have hv_sub := ers_hole_read_syms_sub_allSyms hread
    have hw_sub := ers_hole_write_allSyms_sub hwrite (fun _ hc => by simp [SymVal.containsSym] at hc)
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_pl)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ (hw_sub σ hσ)) hs_pl)
      (fun σ hc => Nat.lt_of_lt_of_le
        (SymState.freshSym_gt_allSyms _ σ (hv_sub σ (by simpa [SymVal.containsSym] using hc))) hs_pl)
  | refTwoPhase _ hexpr _ _ _ _ _ hread _ _ _ _ _ _ _ _ hwrite _ =>
    have hs_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
    have hv_sub := ers_hole_read_syms_sub_allSyms hread
    have hw_sub := ers_hole_write_allSyms_sub hwrite (fun σ hc => hv_sub σ (by simpa [SymVal.containsSym] using hc))
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_pl)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ (hw_sub σ hσ)) hs_pl)
      (fun _ hc => by simp [SymVal.containsSym] at hc)
  | unaryScalar hop _ _ _ hb =>
    have hs_op := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hop)
    exact ers_pushed_single_freshSym_le_of_lt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_op hb.1)) hb.2))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ)
        (Nat.le_trans hs_op (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
      (fun σ hc => by simp [SymVal.containsSym] at hc; subst hc; exact hb.2)
  | boxDerefTransmute hle _ _ _ _ _ _ =>
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans hs₀_pos hle)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ) (Nat.le_trans hs₀ hle))
      (fun _ hc => by simp [SymVal.containsSym] at hc)
  | unsizeArrayShr hop _ _ | unsizeArrayRes hop _ _ =>
    have hs_op := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hop)
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_op)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ) hs_op)
      (fun _ hc => by simp [SymVal.containsSym] at hc)
  | unsizeArrayMut hop _ _ =>
    have hs_op := evalOperandRange_freshSym_le (vs := []) hs₀ hop
    have helper : ∀ {op : MiniRust.LLBC.Reg.Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
        {es : List SymVal} {it_op},
        EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op
          (.borrowMut ℓ (.array elemTy es)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op →
        (pushPendingAnons Ω₁ [.borrowMut ℓ (.slice elemTy es)]).freshSym ≤ s₁ := fun {op ℓ ρ elemTy len es it_op} hop' => by
      have hs_op' := evalOperandRange_freshSym_le (vs := []) hs₀ hop'
      refine ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_op')
        (fun σ hσ => Nat.lt_of_lt_of_le
          (SymState.freshSym_gt_allSyms _ σ (pushPendingAnons_allSyms_allLoans_sub_base _ _ |>.1 σ hσ)) hs_op')
        (fun σ hc => ?_)
      have hc_arr : (SymVal.borrowMut ℓ (.array elemTy es)).containsSym σ = true := by
        simpa [SymVal.containsSym] using hc
      have hmem : σ ∈ (pushPendingAnons Ω₁ [.borrowMut ℓ (.array elemTy es)]).allSyms := by
        rw [mem_allSyms_iff_containsSym]
        exact Or.inr (Or.inl ⟨Ω₁.freshAnon, _, SymState.getAnon?_setAnon_self _ _ _, hc_arr⟩)
      exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hmem) hs_op'
    exact helper hop
  | binaryScalar hlhs hrhs _ _ hb =>
    have hs_l := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hlhs)
    have hs_r := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs_l hrhs)
    exact ers_pushed_single_freshSym_le_of_lt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_r hb.1)) hb.2))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ)
        (Nat.le_trans hs_r (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
      (fun σ hc => by simp [SymVal.containsSym] at hc; subst hc; exact hb.2)
  | binaryChecked _ hlhs hrhs _ _ hb_v hb_ov _ _ =>
    have hs_l := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hlhs)
    have hs_r := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs_l hrhs)
    refine ers_pushed_single_freshSym_le_of_lt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_r hb_v.1)) hb_v.2))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ)
        (Nat.le_trans hs_r (Nat.le_trans hb_v.1 (Nat.le_of_lt hb_v.2))))
      (fun σ hc => ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and,
      Subtype.exists, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨f, rfl | rfl, hf⟩
    · simp [SymVal.containsSym] at hf; subst hf; exact hb_v.2
    · simp [SymVal.containsSym] at hf; subst hf; exact hb_ov.2
  | aggregateTuple _ hops _ | aggregateStruct _ _ _ _ hops =>
    have hs_ops := evalOperandsRange_freshSym_le [] hs₀ hops
    simp only [List.nil_append] at hs_ops
    refine ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_ops)
      (fun σ hσ => Nat.lt_of_lt_of_le
        (SymState.freshSym_gt_allSyms _ σ (pushPendingAnons_allSyms_allLoans_sub_base _ _ |>.1 σ hσ)) hs_ops)
      (fun σ hc => ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩
    obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff Ω₁ _ f).mpr (Or.inr hf)
    exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ
      ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u, f, hu, hfc⟩)))) hs_ops
  | aggregateEnum _ _ _ _ hops =>
    have hs_ops := evalOperandsRange_freshSym_le [] hs₀ hops
    simp only [List.nil_append] at hs_ops
    refine ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_ops)
      (fun σ hσ => Nat.lt_of_lt_of_le
        (SymState.freshSym_gt_allSyms _ σ (pushPendingAnons_allSyms_allLoans_sub_base _ _ |>.1 σ hσ)) hs_ops)
      (fun σ hc => ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩
    obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff Ω₁ _ f).mpr (Or.inr hf)
    exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ
      ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u, f, hu, hfc⟩)))) hs_ops
  | aggregateArray _ hops =>
    have hs_ops := evalOperandsRange_freshSym_le [] hs₀ hops
    simp only [List.nil_append] at hs_ops
    refine ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_ops)
      (fun σ hσ => Nat.lt_of_lt_of_le
        (SymState.freshSym_gt_allSyms _ σ (pushPendingAnons_allSyms_allLoans_sub_base _ _ |>.1 σ hσ)) hs_ops)
      (fun σ hc => ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩
    obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff Ω₁ _ f).mpr (Or.inr hf)
    exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ
      ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u, f, hu, hfc⟩)))) hs_ops
  | discriminantConcrete hexpr _ _ _ _ | lenArray hexpr _ _ _ _ =>
    have hs_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
    exact ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) hs_pl)
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ) hs_pl)
      (fun _ hc => by simp [SymVal.containsSym] at hc)
  | discriminantSym hexpr _ _ _ _ _ hb | lenSlice _ hexpr _ _ _ _ hb _ _ =>
    have hs_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
    exact ers_pushed_single_freshSym_le_of_lt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_pl hb.1)) hb.2))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ)
        (Nat.le_trans hs_pl (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
      (fun σ hc => by simp [SymVal.containsSym] at hc; subst hc; exact hb.2)
  | repeatArray hop _ hcopy =>
    have helper_rep : ∀ {s_op : SymId} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {elemTy : SymTy} {n : Nat}
        {vs : List SymVal} {upd} {it_op},
        EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s_op Ω op v elemTy Ω₁ it_op →
        ((n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
          (elemTy.isCopyable krate opaqueAdts ctx = true ∧ op.isNonMoving = true ∧
            ∃ newSyms, RefreshCopyValListRange krate ctx Ω₁ s_op s₁ (List.replicate n v) vs newSyms upd)) →
        (pushPendingAnons Ω₁ [.array elemTy vs]).freshSym ≤ s₁ := fun {s_op op v elemTy n vs upd it_op} hop' hcopy' => by
      have hs_op := evalOperandRange_freshSym_le (vs := []) hs₀ hop'
      have hs_base := freshSym_base_le_of_pushed hs_op
      rcases hcopy' with ⟨_, rfl, _, hle⟩ | ⟨_, _, newSyms, href⟩
      · refine ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_op hle))
          (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ) (Nat.le_trans hs_base hle))
          (fun σ hc => ?_)
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
        rcases hc with ⟨f, hf, hfc⟩
        rw [(List.mem_singleton.mp hf)] at hfc
        have hm : σ ∈ (pushPendingAnons Ω₁ [v]).allSyms := by
          rw [mem_allSyms_iff_containsSym]
          exact Or.inr (Or.inl ⟨Ω₁.freshAnon, v,
            by simp [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, SymState.getAnon?_setAnon_self], hfc⟩)
        exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hm) (Nat.le_trans hs_op hle)
      · have hle_ref := href.le
        obtain ⟨hsy, _, hb, _⟩ := refreshCopyValListRange_props href
        refine ers_pushed_single_freshSym_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_op hle_ref))
          (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ hσ) (Nat.le_trans hs_base hle_ref))
          (fun σ hc => ?_)
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
        rcases hc with ⟨f, hf, hfc⟩
        have hm : σ ∈ newSyms := by
          rw [← hsy, List.mem_flatMap]; exact ⟨f, hf, (mem_symsInVal_iff σ f).mpr hfc⟩
        exact (hb σ hm).2.2
    exact helper_rep hop hcopy

/-- Stability of `extHook` across `unsizeArrayMut`'s `U' (L ℓ) := some len` update on an active
    array mutable loan `hasLoanMutAt Ω ℓ (.array e_arr len)` (`[P1-ERS-2]`, `[P1-XMOD-1]`). -/
def CharonExtPinUnsizeMutStable (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop :=
  ∀ (Ω₁ Ω₂ : SymState) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (sr : SlotResMap sc.ctx GF)
    (U : LLBC.Loan → Option Nat)
    (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc))
    (ℓ : LLBC.Loan) (len : Nat),
    Ω₂.abs = Ω₁.abs →
    (∀ ℓ' ty, Ω₁.getStaticLoan? ℓ' = some ty → Ω₂.getStaticLoan? ℓ' = some ty) →
    ExtRootLoanMapInj sc.ext Ω₁ sc.sglob L →
    UnsizeReadyInv sc.ctx sr L U Ω₁ →
    (∃ e_arr, hasLoanMutAt Ω₁ ℓ (.array e_arr len)) →
    extHook Ω₁ L S sr U edges ectx F_abs shrReqs extShrRetired →
    extHook Ω₂ L S sr (fun ℓp => if ℓp == L ℓ then some len else U ℓp)
      edges ectx F_abs shrReqs extShrRetired

theorem charonExtPinUnsizeMutStable_true (sc : CharonStateCtx T GF Eff pc krate fd) :
    CharonExtPinUnsizeMutStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- Pure LLBC typing predicate for unary/binary scalar, checked, & `.Len` rvalues (`checkRvalueLowers` alignment). -/
def RvalWellTyped (krate : TcbCrate) (_ptrSize : Nat)
    (rv : MiniRust.LLBC.Reg.Rvalue) (destTy : MiniRust.LLBC.Reg.Ty) (τ : SymTy) : Prop :=
  let _ := (krate, destTy)
  match rv with
  | .UnaryOp .Not op =>
    (operandTy op.erase = .Scalar .Bool ∧ τ = .scalar .Bool) ∨
    (∃ it, operandTy op.erase = .Scalar (.Integer it) ∧ τ = .scalar (.Integer it))
  | .UnaryOp (.Neg .UB) op =>
    ∃ it, unwrapPatternTy (operandTy op.erase) = .Scalar (.Integer it) ∧ τ = .scalar (.Integer it)
  | .UnaryOp (.Neg _) op =>
    ∃ it, operandTy op.erase = .Scalar (.Integer it) ∧ τ = .scalar (.Integer it)
  | .UnaryOp (.Cast (.Scalar dst)) op =>
    match dst with
    | .Bool | .Float _ => False
    | .Char =>
      (operandTy op.erase = .Scalar (.Integer (.Unsigned .U8)) ∨ operandTy op.erase = .Scalar .Char) ∧
      τ = .scalar .Char
    | .Integer dst_it =>
      (∃ s_in, operandTy op.erase = .Scalar s_in ∧ (∀ f, s_in ≠ .Float f)) ∧
      τ = .scalar (.Integer dst_it)
  | .BinaryOp .BitAnd l r | .BinaryOp .BitOr l r | .BinaryOp .BitXor l r =>
    (unwrapPatternTy (operandTy l.erase) = .Scalar .Bool ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar .Bool ∧ τ = .scalar .Bool) ∨
    (∃ it, unwrapPatternTy (operandTy l.erase) = .Scalar (.Integer it) ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar (.Integer it) ∧ τ = .scalar (.Integer it))
  | .BinaryOp (.Add _) l r | .BinaryOp (.Sub _) l r | .BinaryOp (.Mul _) l r
  | .BinaryOp (.Div _) l r | .BinaryOp (.Rem _) l r =>
    ∃ it, unwrapPatternTy (operandTy l.erase) = .Scalar (.Integer it) ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar (.Integer it) ∧ τ = .scalar (.Integer it)
  | .BinaryOp .AddChecked l r | .BinaryOp .SubChecked l r | .BinaryOp .MulChecked l r =>
    ∃ ity, unwrapPatternTy (operandTy l.erase) = .Scalar (.Integer ity) ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar (.Integer ity) ∧
      τ = .tuple [.scalar (.Integer ity), .scalar .Bool]
  | .BinaryOp (.Shl _) l r | .BinaryOp (.Shr _) l r =>
    ∃ it_l it_r, unwrapPatternTy (operandTy l.erase) = .Scalar (.Integer it_l) ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar (.Integer it_r) ∧ τ = .scalar (.Integer it_l)
  | .BinaryOp .Eq l r | .BinaryOp .Ne l r | .BinaryOp .Lt l r
  | .BinaryOp .Le l r | .BinaryOp .Gt l r | .BinaryOp .Ge l r =>
    ∃ s, (∀ f, s ≠ .Float f) ∧ unwrapPatternTy (operandTy l.erase) = .Scalar s ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar s ∧ τ = .scalar .Bool
  | .BinaryOp .Cmp l r =>
    ∃ s, (∀ f, s ≠ .Float f) ∧ unwrapPatternTy (operandTy l.erase) = .Scalar s ∧
      unwrapPatternTy (operandTy r.erase) = .Scalar s ∧ τ = .scalar (.Integer (.Signed .I8))
  | .Len _ _ (some c) => ∀ b, c.kind ≠ .Bool b
  | _ => True

/-- Pure layout shape well-formedness relating `Rvalue.Aggregate` / `Rvalue.Repeat` to `resolvePolyTy?`. -/
def RvalAggregateLayoutWf (T : Type) [Target T] (bundle : PolyBundle) (monoEnv : MonoEnv)
    (krate : TcbCrate) (ptrSize : Nat)
    (rv : MiniRust.LLBC.Reg.Rvalue) (destTy : MiniRust.LLBC.Reg.Ty) : Prop :=
  match rv with
  | .Aggregate (.Adt tref none none) ops =>
    ((isNonNullRef krate tref.erase = false ∧ isLoweredBoxTy krate destTy.erase = false ∧
      isDynMetadataTy krate destTy.erase = false) →
      ∀ tyId mTy, TyLowers krate ptrSize bundle destTy.erase tyId →
        resolvePolyTy? T bundle monoEnv tyId = .ok mTy →
        ∃ fields head uf, mTy = .Tuple fields head uf ∧
          fields.length + (if uf.isSome then 1 else 0) = ops.length) ∧
    (tref.builtin.isSome = true →
      isNonNullRef krate tref.erase = false ∧ isLoweredBoxTy krate destTy.erase = false ∧
      isDynMetadataTy krate destTy.erase = false)
  | .Aggregate (.Adt tref (some vid) none) ops =>
    ∀ tyId2 disc mEnumTy variants dt d sz al var,
      TyLowers krate ptrSize bundle destTy.erase tyId2 →
      variantDiscriminant? bundle tref.id vid = .ok disc →
      resolvePolyTy? T bundle monoEnv tyId2 = .ok mEnumTy →
      mEnumTy = .Enum variants dt d sz al →
      variants.get disc = some var →
      ∃ fields head, var.ty = .Tuple fields head none ∧ fields.length = ops.length
  | .Aggregate (.Array _ _) ops =>
    ∀ tyId mTy, TyLowers krate ptrSize bundle destTy.erase tyId →
      resolvePolyTy? T bundle monoEnv tyId = .ok mTy →
      ∃ elemMr, mTy = .Array elemMr (Int.ofNat ops.length)
  | .Repeat _ _ cnt =>
    ∀ tyId mTy len,
      _root_.Aeneas.Sym.constNatVal? cnt = some len →
      TyLowers krate ptrSize bundle destTy.erase tyId →
      resolvePolyTy? T bundle monoEnv tyId = .ok mTy →
      ∃ elemMr, mTy = .Array elemMr (Int.ofNat len)
  | _ => True

/-- Destination LLBC type `destTy` lowers to a `SymTy` equal up to regions to the evaluated `τ`
    (`placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest ∧ τ.eqUpToRegions τ_dest = true`, `[P1-ERS-4]`). -/
def RvalDestTyMatches (krate : Crate) (aliasFuel : Nat) (destTy : MiniRust.LLBC.Reg.Ty) (τ : SymTy) : Prop :=
  ∃ τ_dest,
    (SymTy.ofLLBCTy? krate aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest ∧
    τ.eqUpToRegions τ_dest = true

def _root_.Aeneas.Sym.SymVal.hasExactSymBinding (σ : SymId) (τ : SymTy) : SymVal → Bool
  | .sym σ' τ' | .symB σ' τ' => decide (σ = σ' ∧ τ = τ')
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.hasExactSymBinding σ τ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasExactSymBinding σ τ
  | _ => false
termination_by v => sizeOf v

/-- Phase-2 `EvalRvalRange` static & ghost-transition bundle (`Type 2`) extending
    `CharonEvalStaticWf sc ctx` (`M57`) with pure crate/lowering coherence and
    `CharonSimInvPending` / `CharonStateInterpBody` slot & post-focus operations
    (zero opaque `LValWP` bypass hooks, `[P1-ERS-1..6]`). -/
structure CharonRvalStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc SemCtx.empty) : Type 2 where
  base : CharonEvalStaticWf sc ctx
  evalOperandRange_scalar_ty :
    ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand}
      {v : SymVal} {s : ScalarTy} {mOp : PolyValueExpr}
      {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s))},
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v (.scalar s) Ω₁ it_op →
      checkOperandAstWf krate fd sc.ctx.aliasFuel op = true →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp →
      unwrapPatternTy (operandTy op.erase) = .Scalar s
  rvalWellTyped_of_lowers :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : MiniRust.LLBC.Reg.Rvalue}
      {v : SymVal} {τ : SymTy} {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr}
      {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier τ)},
      EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v τ Ω' it →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ →
      checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase destTy.erase mRval →
      RvalWellTyped ctx.krate ctx.ptrSize rv destTy τ
  rvalAggregateLayoutWf_of_lowers :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : MiniRust.LLBC.Reg.Rvalue}
      {v : SymVal} {τ : SymTy} {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr}
      {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier τ)},
      EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v τ Ω' it →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ →
      checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase destTy.erase mRval →
      RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize rv destTy
  pendingEntry_operandTy_resolves :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {fr : StackFrame (BasicMem T)} {Ω : SymState} {env : SymExecEnv sc.ctx}
      {s₀ s₁ : SymId} {Ω₀ : SymState} {ops : List MiniRust.LLBC.Reg.Operand}
      {vals : List PolyValueExpr} {mElems : List ValueExpr}
      {vs : List SymVal} {τs : List SymTy} {triples : List (PendingEntry T)}
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))}
      {destTy : MiniRust.LLBC.Reg.Ty} {tyId : PolyTyId} {mTy : _root_.MiniRust.Ty} {τ_agg : SymTy},
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω₀ ops vs τs Ω it_ops →
      checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) vals = true →
      ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv vals mElems →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok mTy →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ_agg →
      ((τ_agg = .tuple τs ∧ ∃ fields head uf, mTy = .Tuple fields head uf) ∨
       (∃ id rs ts cs trs, τ_agg = .adt id rs ts cs trs ∧
         structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, τs) ∧
         ∃ fields head uf, mTy = .Tuple fields head uf) ∨
       (∃ id vid vd rs ts cs trs disc variants dt d sz al var fields head,
         τ_agg = .adt id rs ts cs trs ∧
         enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid none sc.ctx.aliasFuel = some (vd, τs) ∧
         mTy = .Enum variants dt d sz al ∧
         variantDiscriminant? pc.bundle id vid = .ok disc ∧
         variants.get disc = some var ∧
         var.ty = .Tuple fields head none) ∨
       (∃ elemTy len elemMr, τ_agg = .array elemTy len ∧ τs = List.replicate len elemTy ∧
         mTy = .Array elemMr (Int.ofNat len))) →
      triples.map Prod.fst = vs → triples.map (fun e => e.2.1) = τs →
      triples.length = ops.length →
      CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook ⊢@{IProp GF}
        ⌜(∀ fields head uf,
            ((τ_agg = .tuple τs ∧ mTy = .Tuple fields head uf) ∨
             (∃ id rs ts cs trs, τ_agg = .adt id rs ts cs trs ∧
               structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, τs) ∧
               mTy = .Tuple fields head uf)) → uf = none) ∧
         (∀ (fields : List (Offset × _root_.MiniRust.Ty)) head,
            ((τ_agg = .tuple τs ∧ mTy = .Tuple fields head none) ∨
             (∃ id rs ts cs trs, τ_agg = .adt id rs ts cs trs ∧
               structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, τs) ∧
               mTy = .Tuple fields head none) ∨
             (∃ id vid vd rs ts cs trs disc variants dt d sz al var,
               τ_agg = .adt id rs ts cs trs ∧
               enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid none sc.ctx.aliasFuel = some (vd, τs) ∧
               mTy = .Enum variants dt d sz al ∧
               variantDiscriminant? pc.bundle id vid = .ok disc ∧
               variants.get disc = some var ∧
               var.ty = .Tuple fields head none)) →
            ∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) (ty_mr : _root_.MiniRust.Ty), fields[k]? = some f → (triples.map (fun e => e.2.2.2))[k]? = some ty_mr → f.2 = ty_mr) ∧
         (∀ elemTy len elemMr,
            τ_agg = .array elemTy len → τs = List.replicate len elemTy →
            mTy = .Array elemMr (Int.ofNat len) →
            ∀ ty_mr ∈ triples.map (fun e => e.2.2.2), elemMr = ty_mr)⌝ ∗
        CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook
  repeatEntry_operandTy_resolves :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {fr : StackFrame (BasicMem T)} {Ω : SymState} {env : SymExecEnv sc.ctx}
      {s₀ s_op s₁ : SymId} {Ω₀ : SymState} {op : MiniRust.LLBC.Reg.Operand}
      {v : SymVal} {elemTy : SymTy} {n : Nat} {vs : List SymVal}
      {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
      {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier elemTy)}
      {mOps : List PolyValueExpr} {mElems : List ValueExpr}
      {triples : List (PendingEntry T)}
      {destTy : MiniRust.LLBC.Reg.Ty} {tyId : PolyTyId} {elemMr : _root_.MiniRust.Ty},
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω₀ op v elemTy Ω it_op →
      ((n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
        (elemTy.isCopyable krate sc.opaqueAdts sc.ctx = true ∧ op.isNonMoving = true ∧
          ∃ newSyms, RefreshCopyValListRange krate sc.ctx Ω s_op s₁ (List.replicate n v) vs newSyms upd)) →
      mOps.length = n →
      (∀ mOp ∈ mOps, OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp) →
      ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOps mElems →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat n)) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy n) →
      triples.map Prod.fst = vs →
      triples.map (fun e => e.2.1) = List.replicate n elemTy →
      triples.length = n →
      CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook ⊢@{IProp GF}
        ⌜∀ ty_mr ∈ triples.map (fun e => e.2.2.2), elemMr = ty_mr⌝ ∗
        CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook
  scalarUnaryOut_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (v_in : SymVal) (s_in : ScalarTy) (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty)
      (σ_out : SymId) (s_out : ScalarTy) (a_out : sc.ctx.carrier (.scalar s_out))
      (mv_out : MrValue) (ty_out : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      v_in.hasLoans = false → v_in.hasBorrows = false →
      Ω₁.SymFresh σ_out →
      CharonEvalScalarRel sc s_out a_out mv_out ty_out →
      CharonSimInvPending sc ci TermPost extPin fr Ω₁ [(v_in, .scalar s_in, mv_in, ty_in)] env₁ extHook -∗
      val_valid T pc.env mv_out ty_out -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(.sym σ_out (.scalar s_out), .scalar s_out, mv_out, ty_out)]
        (env₁.insertVal σ_out (.scalar s_out) a_out) extHook
  scalarBinaryOut_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₂ : SymState) (env₂ : SymExecEnv sc.ctx)
      (v_l : SymVal) (s_l : ScalarTy) (mv_l : MrValue) (ty_l : _root_.MiniRust.Ty)
      (v_r : SymVal) (s_r : ScalarTy) (mv_r : MrValue) (ty_r : _root_.MiniRust.Ty)
      (σ_out : SymId) (s_out : ScalarTy) (a_out : sc.ctx.carrier (.scalar s_out))
      (mv_out : MrValue) (ty_out : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      v_l.hasLoans = false → v_l.hasBorrows = false →
      v_r.hasLoans = false → v_r.hasBorrows = false →
      Ω₂.SymFresh σ_out →
      CharonEvalScalarRel sc s_out a_out mv_out ty_out →
      CharonSimInvPending sc ci TermPost extPin fr Ω₂
        [(v_l, .scalar s_l, mv_l, ty_l), (v_r, .scalar s_r, mv_r, ty_r)] env₂ extHook -∗
      val_valid T pc.env mv_out ty_out -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₂
        [(.sym σ_out (.scalar s_out), .scalar s_out, mv_out, ty_out)]
        (env₂.insertVal σ_out (.scalar s_out) a_out) extHook
  scalarIntPush_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (it : IntegerTy) (n : Int) (a_n : sc.ctx.carrier (.scalar (.Integer it))),
      CharonExtPinExprStable sc extHook →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      intToIntegerCarrier? sc.ctx it n = some a_n →
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      val_valid T pc.env (.Int n) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)) -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(.int it n, .scalar (.Integer it), .Int n, .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it))]
        env₁ extHook
  orderingTransmute_ok_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand} {destTy : MiniRust.LLBC.Reg.Ty}
      {ordPty : PolyTyId} {binExpr : PolyValueExpr} {targetTy : _root_.MiniRust.Ty} (ord : Ordering),
      CharonExtPinExprStable sc extHook →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.BinaryOp .Cmp lhsOp rhsOp) destTy = true →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.BinaryOp .Cmp lhsOp.erase rhsOp.erase) destTy.erase
        (.UnOp (.Cast (.Transmute ordPty)) binExpr) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase ordPty →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ordPty = .ok targetTy →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer (.Signed .I8))) →
      let i8v := (@GlobalEnv.evalRelOp (BasicProvenance Unit) .Cmp ord).1
      ∃ oldAl newAl sz bytes raw_val,
        (_root_.MiniRust.Ty.Int IntType.I8).layout T = .ret (.Sized sz oldAl) ∧
        targetTy.layout T = .ret (.Sized sz newAl) ∧
        (_root_.MiniRust.Ty.Int IntType.I8).encode T i8v = .ret bytes ∧
        OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
        ((emp : IProp GF) ⊢@{IProp GF}
          val_valid T pc.env raw_val targetTy ∗
          WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
            langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => iprop(emp) }}) ∧
        (∀ fr Ω_out env_out σ_out,
          CharonSimInvPending sc ci TermPost extPin fr Ω_out
            [(.sym σ_out (.scalar (.Integer (.Signed .I8))), .scalar (.Integer (.Signed .I8)), i8v, .Int IntType.I8)] env_out extHook ⊢@{IProp GF}
          CharonSimInvPending sc ci TermPost extPin fr Ω_out
            [(.sym σ_out (.scalar (.Integer (.Signed .I8))), .scalar (.Integer (.Signed .I8)), raw_val, targetTy)] env_out extHook)
  checkedBinaryOut_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₂ : SymState) (env₂ : SymExecEnv sc.ctx)
      (v_l : SymVal) (mv_l : MrValue) (ty_l : _root_.MiniRust.Ty)
      (v_r : SymVal) (mv_r : MrValue) (ty_r : _root_.MiniRust.Ty)
      (ity : IntegerTy) (σ_v σ_ov : SymId)
      (a_v : sc.ctx.carrier (.scalar (.Integer ity))) (a_ov : sc.ctx.carrier (.scalar .Bool))
      (out_i : Int) (ov : Bool) (tupTy : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.tuple [.scalar (.Integer ity), .scalar .Bool]) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      v_l.hasLoans = false → v_l.hasBorrows = false →
      v_r.hasLoans = false → v_r.hasBorrows = false →
      Ω₂.SymFresh σ_v → Ω₂.SymFresh σ_ov → σ_v ≠ σ_ov →
      CharonEvalScalarRel sc (.Integer ity) a_v (.Int out_i) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity)) →
      CharonEvalScalarRel sc .Bool a_ov (.Bool ov) .Bool →
      (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).withOverflow T = .ret tupTy →
      CharonSimInvPending sc ci TermPost extPin fr Ω₂
        [(v_l, .scalar (.Integer ity), mv_l, ty_l), (v_r, .scalar (.Integer ity), mv_r, ty_r)] env₂ extHook -∗
      val_valid T pc.env (.Tuple [.Int out_i, .Bool ov]) tupTy -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₂
        [(.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)],
          .tuple [.scalar (.Integer ity), .scalar .Bool],
          .Tuple [.Int out_i, .Bool ov], tupTy)]
        ((env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool) a_ov)
        extHook
  aggregateTupleLike_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {s₀ s₁ : SymId} {Ω : SymState} {tref : TypeDeclRef}
      {ops : List MiniRust.LLBC.Reg.Operand} {τs : List SymTy}
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))}
      {destTy : MiniRust.LLBC.Reg.Ty} {vals : List PolyValueExpr}
      (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
      (triples : List (PendingEntry T)) (vs : List SymVal) (τ_agg : SymTy)
      (tyId : PolyTyId) (mTy : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs τs Ω' it_ops →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref none none) ops).erase) destTy.erase (.Tuple vals tyId) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ_agg →
      triples.map Prod.fst = vs → triples.map (fun e => e.2.1) = τs →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok mTy →
      ((τ_agg = .tuple τs ∧ ∃ ar, tref.builtin = some (.Tuple ar)) ∨
        ∃ rs ts cs trs, τ_agg = .adt tref.id rs ts cs trs ∧
          tref.builtin = none ∧ sc.opaqueAdts.contains tref.id = false ∧
          (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
            some (.adt tref.id rs ts cs trs) ∧
          structAdtFields? krate sc.opaqueAdts tref.id rs ts cs trs sc.ctx.aliasFuel = some (none, τs)) →
      CharonSimInvPending sc ci TermPost extPin fr Ω' triples env' extHook -∗
      val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) mTy -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω'
        [(.tuple vs, τ_agg, .Tuple (triples.map (fun e => e.2.2.1)), mTy)] env' extHook
  aggregateTransmuteStruct_prepare_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {s₀ s_op : SymId} {Ω Ω_mid : SymState} {o : MiniRust.LLBC.Reg.Operand}
      {ops_tl : List MiniRust.LLBC.Reg.Operand} {τ_op τ₀ : SymTy} {fieldTys_tl : List SymTy}
      {mOp : PolyValueExpr}
      {it₀ : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
      (fr : StackFrame (BasicMem T)) (env₁ : SymExecEnv sc.ctx)
      (tref : TypeDeclRef) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
      (trs : List SymTraitRef)
      (v₀ : SymVal) (mv₀ : MrValue) (oldTy targetTy : _root_.MiniRust.Ty)
      (destTy : MiniRust.LLBC.Reg.Ty) (tyId : PolyTyId),
      CharonExtPinExprStable sc extHook →
      tref.builtin = none → sc.opaqueAdts.contains tref.id = false →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) (o :: ops_tl)) destTy = true →
      ¬ (isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
         isDynMetadataTy ctx.krate destTy.erase = false) →
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω o v₀ τ_op Ω_mid it₀ →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle o.erase mOp →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref none none) (o :: ops_tl)).erase) destTy.erase
        (.UnOp (.Cast (.Transmute tyId)) mOp) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok targetTy →
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt tref.id rs ts cs trs) →
      structAdtFields? krate sc.opaqueAdts tref.id rs ts cs trs sc.ctx.aliasFuel =
        some (none, τ₀ :: fieldTys_tl) →
      CharonSimInvPending sc ci TermPost extPin fr Ω_mid [(v₀, τ_op, mv₀, oldTy)] env₁ extHook -∗
      iprop(∃ oldAl newAl sz bytes raw_val D,
        ⌜oldTy.layout T = .ret (.Sized sz oldAl) ∧
          targetTy.layout T = .ret (.Sized sz newAl) ∧
          oldTy.encode T mv₀ = .ret bytes ∧
          OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
          (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
            langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        val_valid T pc.env raw_val targetTy ∗ D ∗
        (D -∗ CharonSimInvPending sc ci TermPost extPin fr Ω_mid [(v₀, τ_op, mv₀, oldTy)] env₁ extHook))
  evalZstTailOps_lupd_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {s₀ s_mid s₁ : SymId} {Ω Ω_mid Ω' : SymState}
      {tref : TypeDeclRef} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {o₀ : MiniRust.LLBC.Reg.Operand} {ops_tl : List MiniRust.LLBC.Reg.Operand}
      {v₀ : SymVal} {vs_tl : List SymVal} {τ_op τ₀ : SymTy} {τs_tl : List SymTy}
      {mOp : PolyValueExpr}
      {it₀ : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
      {it_rest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs_tl.map sc.ctx.carrier))}
      {destTy : MiniRust.LLBC.Reg.Ty} {tyId : PolyTyId}
      (fr : StackFrame (BasicMem T)) (env₁ : SymExecEnv sc.ctx) (mv₀ : MrValue) (oldTy : _root_.MiniRust.Ty)
      (Ψ_rest : (SymExecEnv sc.ctx × rightProdType (τs_tl.map sc.ctx.carrier)) → IProp GF),
      CharonExtPinExprStable sc extHook →
      tref.builtin = none → sc.opaqueAdts.contains tref.id = false →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) (o₀ :: ops_tl)) destTy = true →
      ¬ (isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
         isDynMetadataTy ctx.krate destTy.erase = false) →
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs) →
      structAdtFields? krate sc.opaqueAdts tref.id rs ts cs trs sc.ctx.aliasFuel =
        some (none, τ₀ :: τs_tl) →
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_mid Ω o₀ v₀ τ_op Ω_mid it₀ →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref none none) (o₀ :: ops_tl)).erase) destTy.erase
        (.UnOp (.Cast (.Transmute tyId)) mOp) →
      (pushPendingAnons Ω_mid [v₀]).freshSym ≤ s_mid →
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_mid s₁ Ω_mid ops_tl vs_tl τs_tl Ω' it_rest →
      CharonSimInvPending sc ci TermPost extPin fr Ω_mid [(v₀, τ_op, mv₀, oldTy)] env₁ extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rest env₁) Ψ_rest -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (env_out : SymExecEnv sc.ctx) (tup_rest : rightProdType (τs_tl.map sc.ctx.carrier))
            (tail_triples : List (PendingEntry T)),
          ⌜SymEnvValsAgreeSymOn Ω' env₁ env_out ∧
            tail_triples.map Prod.fst = vs_tl ∧
            tail_triples.map (fun e => e.2.1) = τs_tl ∧
            tail_triples.length = vs_tl.length⌝ ∗
          Ψ_rest (env_out, tup_rest) ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω'
            ((v₀, τ_op, mv₀, oldTy) :: tail_triples) env_out extHook))
  aggregateTransmuteStruct_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {o : MiniRust.LLBC.Reg.Operand} {ops_tl : List MiniRust.LLBC.Reg.Operand}
      {τ_op τ₀ : SymTy} {fieldTys_tl : List SymTy} {mOp : PolyValueExpr}
      (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
      (tref : TypeDeclRef) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
      (trs : List SymTraitRef)
      (v₀ : SymVal) (vs_tl : List SymVal) (tail_triples : List (PendingEntry T))
      (mv₀ : MrValue) (oldTy targetTy : _root_.MiniRust.Ty)
      (destTy : MiniRust.LLBC.Reg.Ty) (tyId : PolyTyId)
      (raw_val : MrValue),
      CharonExtPinExprStable sc extHook →
      tref.builtin = none → sc.opaqueAdts.contains tref.id = false →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) (o :: ops_tl)) destTy = true →
      ¬ (isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
         isDynMetadataTy ctx.krate destTy.erase = false) →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle o.erase mOp →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref none none) (o :: ops_tl)).erase) destTy.erase
        (.UnOp (.Cast (.Transmute tyId)) mOp) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok targetTy →
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt tref.id rs ts cs trs) →
      structAdtFields? krate sc.opaqueAdts tref.id rs ts cs trs sc.ctx.aliasFuel =
        some (none, τ₀ :: fieldTys_tl) →
      tail_triples.map Prod.fst = vs_tl →
      tail_triples.map (fun e => e.2.1) = fieldTys_tl →
      (v₀ :: vs_tl).length = (τ₀ :: fieldTys_tl).length →
      CharonSimInvPending sc ci TermPost extPin fr Ω' ((v₀, τ_op, mv₀, oldTy) :: tail_triples) env' extHook -∗
      val_valid T pc.env raw_val targetTy -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω'
        [(.tuple (v₀ :: vs_tl), .adt tref.id rs ts cs trs, raw_val, targetTy)] env' extHook
  aggregateEnum_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {s₀ s₁ : SymId} {Ω : SymState} {ops : List MiniRust.LLBC.Reg.Operand}
      (vd : VariantDecl) (fieldTys : List SymTy)
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (fieldTys.map sc.ctx.carrier))}
      {destTy : MiniRust.LLBC.Reg.Ty} {vals : List PolyValueExpr} {tyId1 : PolyTyId}
      (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
      (triples : List (PendingEntry T)) (vs : List SymVal)
      (tref : TypeDeclRef) (vid : VariantId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tyId2 : PolyTyId) (disc : Int) (mEnumTy : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      tref.builtin = none → sc.opaqueAdts.contains tref.id = false →
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs) →
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs fieldTys Ω' it_ops →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref (some vid) none) ops).erase) destTy.erase
        (.Variant tref.id vid (.Tuple vals tyId1) tyId2) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId2 →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt tref.id rs ts cs trs) →
      triples.map Prod.fst = vs → triples.map (fun e => e.2.1) = fieldTys →
      enumAdtVariantFields? krate sc.opaqueAdts tref.id rs ts cs trs vid none sc.ctx.aliasFuel =
        some (vd, fieldTys) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId2 = .ok mEnumTy →
      variantDiscriminant? pc.bundle tref.id vid = .ok disc →
      CharonSimInvPending sc ci TermPost extPin fr Ω' triples env' extHook -∗
      val_valid T pc.env (.Variant disc (.Tuple (triples.map (fun e => e.2.2.1)))) mEnumTy -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω'
        [(.variant tref.id vid vd.discriminant.value vs, .adt tref.id rs ts cs trs,
          .Variant disc (.Tuple (triples.map (fun e => e.2.2.1))), mEnumTy)] env' extHook
  aggregateArray_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {s₀ s₁ : SymId} {Ω : SymState}
      {llbcElem : MiniRust.LLBC.Reg.Ty} {lenConst : MiniRust.LLBC.Reg.ConstExpr}
      {ops : List MiniRust.LLBC.Reg.Operand}
      (elemTy : SymTy) (len : Nat)
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType ((List.replicate len elemTy).map sc.ctx.carrier))}
      {destTy : MiniRust.LLBC.Reg.Ty} {vals : List PolyValueExpr}
      (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
      (triples : List (PendingEntry T)) (vs : List SymVal)
      (tyId : PolyTyId) (elemMr : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs
        (List.replicate len elemTy) Ω' it_ops →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Array llbcElem lenConst) ops).erase) destTy.erase
        (.Tuple vals tyId) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy len) →
      triples.map Prod.fst = vs → triples.map (fun e => e.2.1) = List.replicate len elemTy →
      vs.length = len →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat len)) →
      CharonSimInvPending sc ci TermPost extPin fr Ω' triples env' extHook -∗
      val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) (.Array elemMr (Int.ofNat len)) -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω'
        [(.array elemTy vs, .array elemTy len,
          .Tuple (triples.map (fun e => e.2.2.1)), .Array elemMr (Int.ofNat len))]
        env' extHook
  repeatArray_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {s₀ s_op s₁ : SymId} {Ω Ω' : SymState}
      {op : MiniRust.LLBC.Reg.Operand} {llbcElem : MiniRust.LLBC.Reg.Ty} {cnt : MiniRust.LLBC.Reg.ConstExpr}
      {v : SymVal} {elemTy : SymTy} {n : Nat}
      {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier elemTy)}
      {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr}
      (fr : StackFrame (BasicMem T)) (env_fin env_out : SymExecEnv sc.ctx)
      (triples : List (PendingEntry T)) (vs : List SymVal)
      (upd : SymValEnv sc.ctx → SymValEnv sc.ctx)
      (tyId : PolyTyId) (elemMr : _root_.MiniRust.Ty),
      CharonExtPinExprStable sc extHook →
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω op v elemTy Ω' it_op →
      _root_.Aeneas.Sym.constNatVal? cnt = some n →
      ((n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
        (elemTy.isCopyable krate sc.opaqueAdts sc.ctx = true ∧ op.isNonMoving = true ∧
          ∃ newSyms, RefreshCopyValListRange krate sc.ctx Ω' s_op s₁ (List.replicate n v) vs newSyms upd)) →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Repeat op llbcElem cnt).erase) destTy.erase mRval →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy n) →
      triples.map Prod.fst = vs → triples.map (fun e => e.2.1) = List.replicate n elemTy →
      vs.length = n →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat n)) →
      SymEnvValsAgreeOn Ω' env_fin env_out →
      (∀ σ τ', (∃ w ∈ vs, w.hasExactSymBinding σ τ' = true) →
        env_out.vals.sym σ τ' = env_fin.vals.sym σ τ') →
      (env_out = env_fin ∨
        (∀ w ∈ vs, (∀ σ, w.containsSymB σ = false) ∧
          ((∀ σ, w.containsSym σ = false) ∨ ∃ σ, w = .sym σ elemTy))) →
      env_out.vals.stat = env_fin.vals.stat →
      env_out.backs = env_fin.backs →
      env_out.innerOrigin = env_fin.innerOrigin →
      env_out.usedOrigins = env_fin.usedOrigins →
      CharonSimInvPending sc ci TermPost extPin fr Ω' triples env_fin extHook -∗
      val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) (.Array elemMr (Int.ofNat n)) -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω'
        [(.array elemTy vs, .array elemTy n,
          .Tuple (triples.map (fun e => e.2.2.1)), .Array elemMr (Int.ofNat n))]
        env_out extHook
  refSharedAlloc_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ Ω' : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (h : SymHole) (v : SymVal) (ty : SymTy)
      (ρ : RegionVar) (ℓ : LLBC.Loan) (a_val : sc.ctx.carrier ty)
      (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h →
      h.hasPhysicalPlace = true → h.insideLoanShr = false →
      h.read? Ω₁ = some v →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      noAliasedBoxDerefPtr Ω₁ sp = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      semValMatchesErasedTy krate sc.opaqueAdts v ty = true →
      v.isLoanShr = false → v.hasLoans = false → v.srHasNoBot = true →
      v.hasResBorrow = false → v.hasIgnored = false → v.hasNoSymB = true →
      Ω₁.LoanFresh ℓ → h.write? Ω₁ (.loanShr ℓ v) = some Ω' →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω'
                [(.borrowShr ℓ ty, .ref ρ ty .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                (env₁.mintFreshLoan Ω₁.allLoans ℓ) extHook))))
  refSharedReuse_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (ℓ : LLBC.Loan) (snap : SymVal) (ty : SymTy) (ρ : RegionVar)
      (a_val : sc.ctx.carrier ty) (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      valMatchesErasedTy krate sc.opaqueAdts snap ty = true →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals snap ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.borrowShr ℓ ty, .ref ρ ty .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                (env₁.mintFreshLoan Ω₁.allLoans ℓ) extHook))))
  refSharedStatic_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (gid : GlobalDeclId) (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx)
      (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp (.global gid []) →
      sc.sglobSig gid = some entry →
      Ω₁.getStaticLoan? entry.loanId = some entry.symTy →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.borrowShr entry.loanId entry.symTy, .ref .erased entry.symTy .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                env₁ extHook))))
  refMut_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ Ω' : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (h : SymHole) (v : SymVal) (ty : SymTy)
      (ρ : RegionVar) (ℓ : LLBC.Loan) (a_val : sc.ctx.carrier ty)
      (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h →
      noAliasedBoxDerefPtr Ω₁ sp = true →
      h.hasPhysicalPlace = true → h.insideLoanShr = false →
      h.read? Ω₁ = some v →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      semValMatchesErasedTy krate sc.opaqueAdts v ty = true →
      v.hasLoans = false → v.srHasNoBot = true →
      v.hasResBorrow = false → v.hasIgnored = false →
      Ω₁.LoanFresh ℓ → h.write? Ω₁ (.loanMut ℓ ty) = some Ω' →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Mutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Mutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω'
                [(.borrowMut ℓ v, .ref ρ ty .Mut, .Ptr p_sub.ptr, .Ptr pt)]
                (env₁.mintFreshLoan Ω₁.allLoans ℓ) extHook))))
  refTwoPhase_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ Ω' : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (h : SymHole) (v : SymVal) (ty : SymTy)
      (ρ : RegionVar) (ℓ : LLBC.Loan) (a_val : sc.ctx.carrier ty)
      (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h →
      noAliasedBoxDerefPtr Ω₁ sp = true →
      h.hasPhysicalPlace = true → h.insideLoanShr = false →
      h.read? Ω₁ = some v →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      semValMatchesErasedTy krate sc.opaqueAdts v ty = true →
      v.isLoanShr = false → v.hasLoans = false → v.srHasNoBot = true →
      v.hasResBorrow = false → v.hasIgnored = false →
      Ω₁.LoanFresh ℓ → h.write? Ω₁ (.loanShr ℓ v) = some Ω' →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Mutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Mutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω'
                [(.borrowRes ℓ ty, .ref ρ ty .Mut, .Ptr p_sub.ptr, .Ptr pt)]
                (env₁.mintFreshLoan Ω₁.allLoans ℓ) extHook))))
  refFake_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (v : SymVal) (ty : SymTy)
      (a_val : sc.ctx.carrier ty) (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v ty →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      semValMatchesErasedTy krate sc.opaqueAdts v ty = true →
      v.srHasNoBot = true →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.borrowFake ty, .ref .erased ty .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                env₁ extHook))))
  boxDerefTransmute_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (kind : CastKind) (op : MiniRust.LLBC.Reg.Operand) (boxPl : MiniRust.LLBC.Reg.Place)
      (boxSp : SymPlace) (innerTy : SymTy) (rk : RefKind) (h_box : SymHole) (inner : SymVal)
      (destTy : MiniRust.LLBC.Reg.Ty) (tgt : PolyTyId) (innerExpr : PolyValueExpr)
      (targetTy : _root_.MiniRust.Ty) (mInner : ValueExpr),
      CharonExtPinExprStable sc extHook →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast kind) op) destTy = true →
      (kind = .Other "BoxDerefTransmute" ∨ ∃ t, kind = .Transmute t ∧
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
          some (.rawPtr innerTy rk)) →
      extractBoxPlaceAndTy? krate sc.ctx.aliasFuel op = some (boxPl, boxSp, innerTy) →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel boxPl = true →
      PlaceBoundsOk Ω boxSp → ResolvePlace Ω boxSp h_box →
      h_box.read? Ω = some (.box inner) →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast kind) op).erase) destTy.erase
        (.UnOp (.Cast (.Transmute tgt)) innerExpr) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.rawPtr innerTy rk) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgt = .ok targetTy →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv innerExpr mInner →
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ⊢@{IProp GF}
      iprop(∃ (old_ty : _root_.MiniRust.Ty) (v_in : MrValue) (oldAl newAl : Align) (sz : Size)
          (bytes : List _root_.LLBC.ByteVal) (raw_val : MrValue) (D : IProp GF),
          ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
            targetTy.layout T = .ret (.Sized sz newAl) ∧
            old_ty.encode T v_in = .ret bytes ∧
            OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          val_valid T pc.env raw_val targetTy ∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
            mInner (fun v' ty' => iprop(⌜v' = v_in ∧ ty' = old_ty⌝ ∗ D)) ∗
          (val_valid T pc.env raw_val targetTy ∗ D -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω
              [(.boxDerefPtr boxSp innerTy, .rawPtr innerTy rk, raw_val, targetTy)] env_exec extHook))
  unsizeArray_lowers_inv :
    ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand}
      {v_op : SymVal} {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {rk : RefKind}
      {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.array elemTy len) rk))}
      {target destTy : MiniRust.LLBC.Reg.Ty} {umeta : UnsizingMetadata} {path : List Nat}
      {mRval : PolyValueExpr} {mmRval : ValueExpr},
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op
        v_op (.ref ρ (.array elemTy len) rk) Ω₁ it_op →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast (.Unsize target umeta path)) op) destTy = true →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) rk) →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle
        ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval →
      ∃ (tgtPty usizeId : PolyTyId) (pt : PtrType) (mOp : PolyValueExpr) (mLen : PolyConst) (mt : IntType),
        mRval = .BinOp (.ConstructWidePointer tgtPty false) (.UnOp .GetThinPointer mOp)
          (.Constant mLen usizeId) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty ∧
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp ∧
        resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt) ∧
        pt.metaKind = .ElementCount ∧
        (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
        (∃ ps, pc.bundle.polyTypes[usizeId]? = some (.Int mt ps)) ∧
        (∀ mv_r, ConstInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mLen (.Int mt) mv_r →
          mv_r = .Constant (.Int (Int.ofNat len)) (.Int mt))
  unsizeArrayShr_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat)
      (mv_op : MrValue) (ty_op : _root_.MiniRust.Ty) (tgtPty : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      elemTy.hasBorrows = false →
      Ω₁.hasLoanShrArray ℓ len = true →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Shared) →
      (IntType.usizeTy T).canRepresent (Int.ofNat len) = true →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt) →
      pt.metaKind = .ElementCount →
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(.borrowShr ℓ (.array elemTy len), .ref ρ (.array elemTy len) .Shared, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
          ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
            ty_op = .Ptr ptr_ty_in ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid
                (pc.env.checkPtrDerefLang
                  (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
          D ∗
          (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω₁
              [(.borrowShr ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Shared,
                .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
              env₁ extHook)))
  unsizeArrayMut_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat) (es : List SymVal)
      (mv_op : MrValue) (ty_op : _root_.MiniRust.Ty) (tgtPty : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      CharonExtPinUnsizeMutStable sc extHook →
      elemTy.hasBorrows = false →
      Ω₁.hasLoanMutArray ℓ len = true →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Mut) →
      (IntType.usizeTy T).canRepresent (Int.ofNat len) = true →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt) →
      pt.metaKind = .ElementCount →
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(.borrowMut ℓ (.array elemTy es), .ref ρ (.array elemTy len) .Mut, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
          ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
            ty_op = .Ptr ptr_ty_in ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid
                (pc.env.checkPtrDerefLang
                  (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
          D ∗
          (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω₁
              [(.borrowMut ℓ (.slice elemTy es), .ref ρ (.slice elemTy) .Mut,
                .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
              env₁ extHook)))
  unsizeArrayRes_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat)
      (mv_op : MrValue) (ty_op : _root_.MiniRust.Ty) (tgtPty : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      elemTy.hasBorrows = false →
      Ω₁.hasLoanShrArray ℓ len = true →
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Mut) →
      (IntType.usizeTy T).canRepresent (Int.ofNat len) = true →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt) →
      pt.metaKind = .ElementCount →
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(.borrowRes ℓ (.array elemTy len), .ref ρ (.array elemTy len) .Mut, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
          ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
            ty_op = .Ptr ptr_ty_in ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid
                (pc.env.checkPtrDerefLang
                  (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
          D ∗
          (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω₁
              [(.borrowRes ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Mut,
                .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
              env₁ extHook)))
  discriminantConcrete_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptId : PolyTyId} {variants : SpecMap Int Variant} {dt : IntType} {d_m : Discriminator}
      {sz : Size} {al : Align}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
      (fs : List SymVal) (adtTy : SymTy) (it : IntegerTy)
      (a_d : sc.ctx.carrier (.scalar (.Integer it)))
      (destTy : MiniRust.LLBC.Reg.Ty) (isBare : Bool),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true →
      (isBare = true → ∀ it_d, destTy ≠ .Scalar (.Integer it_d)) →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
      intToIntegerCarrier? sc.ctx it disc = some a_d →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok (.Enum variants dt d_m sz al) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (dq : DFrac) (d : Int) (data : MrValue),
          ⌜subTy = .Enum variants dt d_m sz al ∧
            (_root_.MiniRust.Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
            SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            (isBare = true → dt = integerTyToMini 8 it) ∧
            (if isBare then d else (integerTyToMini 8 it).bringInBounds d) = disc⌝ ∗
          live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
          live_place_inbounds T p_sub sz ∗
          (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (iprop(CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.int it disc, .scalar (.Integer it),
                  .Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d),
                  .Int (integerTyToMini 8 it))] env₁ extHook ∗
                val_valid T pc.env
                  (.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
                  (.Int (integerTyToMini 8 it)))))))
  discriminantConcrete_nonEnum_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptId : PolyTyId} {mPt : _root_.MiniRust.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (t : SymReadTarget) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
      (fs : List SymVal) (adtTy : SymTy) (it : IntegerTy)
      (a_d : sc.ctx.carrier (.scalar (.Integer it)))
      (destTy : MiniRust.LLBC.Reg.Ty) (isBare : Bool),
      CharonExtPinExprStable sc extHook →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
      intToIntegerCarrier? sc.ctx it disc = some a_d →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      (∀ variants dt d_m sz al, mPt ≠ .Enum variants dt d_m sz al) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)) →
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(
          ⌜(isBare = true → it = .Unsigned .U8) ∧
            (if isBare then (0 : Int) else (integerTyToMini 8 it).bringInBounds 0) = disc⌝ ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.int it disc, .scalar (.Integer it),
              .Int (if isBare then 0 else (integerTyToMini 8 it).bringInBounds 0),
              .Int (integerTyToMini 8 it))] env₁ extHook ∗
          val_valid T pc.env
            (.Int (if isBare then 0 else (integerTyToMini 8 it).bringInBounds 0))
            (.Int (integerTyToMini 8 it))))
  discriminantSym_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptId : PolyTyId} {variants : SpecMap Int Variant} {dt : IntType} {d_m : Discriminator}
      {sz : Size} {al : Align} {payload : (fieldTys : List SymTy) × rightProdType (fieldTys.map sc.ctx.carrier)}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (v : SymVal) (σ : SymId) (id : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (it : IntegerTy) (σ_d : SymId)
      (a_enum : sc.ctx.carrier (.adt id rs ts cs trs)) (vid : VariantId) (disc : Int)
      (a_d : sc.ctx.carrier (.scalar (.Integer it)))
      (destTy : MiniRust.LLBC.Reg.Ty) (isBare : Bool),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true →
      (isBare = true → ∀ it_d, destTy ≠ .Scalar (.Integer it_d)) →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.adt id rs ts cs trs) →
      (v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs)) →
      Ω₁.SymFresh σ_d →
      env₁.vals σ (.adt id rs ts cs trs) = some a_enum →
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, payload) →
      intToIntegerCarrier? sc.ctx it disc = some a_d →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok (.Enum variants dt d_m sz al) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (dq : DFrac) (d : Int) (data : MrValue),
          ⌜subTy = .Enum variants dt d_m sz al ∧
            (_root_.MiniRust.Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
            SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            (isBare = true → dt = integerTyToMini 8 it) ∧
            (if isBare then d else (integerTyToMini 8 it).bringInBounds d) = disc ∧
            CharonEvalScalarRel sc (.Integer it) a_d
              (.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
              (.Int (integerTyToMini 8 it))⌝ ∗
          live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
          live_place_inbounds T p_sub sz ∗
          (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (iprop(CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.sym σ_d (.scalar (.Integer it)), .scalar (.Integer it),
                  .Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d),
                  .Int (integerTyToMini 8 it))]
                (env₁.insertVal σ_d (.scalar (.Integer it)) a_d) extHook ∗
                val_valid T pc.env
                  (.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
                  (.Int (integerTyToMini 8 it)))))))
  discriminantSym_nonEnum_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptId : PolyTyId} {mPt : _root_.MiniRust.Ty} {payload : (fieldTys : List SymTy) × rightProdType (fieldTys.map sc.ctx.carrier)}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (t : SymReadTarget) (v : SymVal) (σ : SymId) (id : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (it : IntegerTy) (σ_d : SymId)
      (a_enum : sc.ctx.carrier (.adt id rs ts cs trs)) (vid : VariantId) (disc : Int)
      (a_d : sc.ctx.carrier (.scalar (.Integer it)))
      (destTy : MiniRust.LLBC.Reg.Ty) (isBare : Bool),
      CharonExtPinExprStable sc extHook →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.adt id rs ts cs trs) →
      (v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs)) →
      Ω₁.SymFresh σ_d →
      env₁.vals σ (.adt id rs ts cs trs) = some a_enum →
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, payload) →
      intToIntegerCarrier? sc.ctx it disc = some a_d →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      (∀ variants dt d_m sz al, mPt ≠ .Enum variants dt d_m sz al) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)) →
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(
          ⌜(isBare = true → it = .Unsigned .U8) ∧
            (if isBare then (0 : Int) else (integerTyToMini 8 it).bringInBounds 0) = disc ∧
            CharonEvalScalarRel sc (.Integer it) a_d
              (.Int (if isBare then 0 else (integerTyToMini 8 it).bringInBounds 0))
              (.Int (integerTyToMini 8 it))⌝ ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.sym σ_d (.scalar (.Integer it)), .scalar (.Integer it),
              .Int (if isBare then 0 else (integerTyToMini 8 it).bringInBounds 0),
              .Int (integerTyToMini 8 it))]
            (env₁.insertVal σ_d (.scalar (.Integer it)) a_d) extHook ∗
          val_valid T pc.env
            (.Int (if isBare then 0 else (integerTyToMini 8 it).bringInBounds 0))
            (.Int (integerTyToMini 8 it))))
  enumSwitchConcrete_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} {ptId : PolyTyId}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
      (fs : List SymVal) (adtTy : SymTy),
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (variants : SpecMap Int Variant) (dt : IntType) (d_m : Discriminator)
            (sz : Size) (al : Align) (dq : DFrac) (d : Int) (data : MrValue),
          ⌜subTy = .Enum variants dt d_m sz al ∧
            (_root_.MiniRust.Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
            SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            d = disc⌝ ∗
          live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
          live_place_inbounds T p_sub sz ∗
          (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook))))
  enumSwitchSym_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} {ptId : PolyTyId}
      {payload : (fieldTys : List SymTy) × rightProdType (fieldTys.map sc.ctx.carrier)}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (v : SymVal) (σ : SymId) (id : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (a_enum : sc.ctx.carrier (.adt id rs ts cs trs)) (vid : VariantId) (disc : Int),
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.adt id rs ts cs trs) →
      (v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs)) →
      env₁.vals σ (.adt id rs ts cs trs) = some a_enum →
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, payload) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId →
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (variants : SpecMap Int Variant) (dt : IntType) (d_m : Discriminator)
            (sz : Size) (al : Align) (dq : DFrac) (d : Int) (data : MrValue),
          ⌜subTy = .Enum variants dt d_m sz al ∧
            (_root_.MiniRust.Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
            SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            d = disc⌝ ∗
          live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
          live_place_inbounds T p_sub sz ∗
          (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook))))
  lenSlice_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptrTy innerPtId : PolyTyId} {destTy : MiniRust.LLBC.Reg.Ty}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sl : MrPlace) (subTy : _root_.MiniRust.Ty)
      (t : SymReadTarget) (v : SymVal)
      (elemTy : SymTy) (σ_len : SymId) (a_sl : sc.ctx.carrier (.slice elemTy))
      (mk : PointerMetaKind),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer (.Unsigned .Usize))) →
      (∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
        ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.slice elemTy) →
      Ω₁.SymFresh σ_len →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v (.slice elemTy) a_sl →
      (∃ mutbl, pc.bundle.polyTypes[ptrTy]? = some (.RawPtr mutbl innerPtId)) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase innerPtId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr (.Raw mk)) →
      let xs : List (sc.ctx.carrier elemTy) := cast (sc.ctx.carrier_slice elemTy) a_sl
      CharonSimInvFocused base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sl subTy -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (a_len : sc.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))),
          ⌜mk = .ElementCount ∧
            SpecInt.inBounds p_sl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            p_sl.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true ∧
            natToUsizeCarrier? sc.ctx xs.length = some a_len ∧
            CharonEvalScalarRel sc (.Integer (.Unsigned .Usize)) a_len
              (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T))⌝ ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.sym σ_len (.scalar (.Integer (.Unsigned .Usize))),
              .scalar (.Integer (.Unsigned .Usize)),
              .Int (Int.ofNat xs.length), .Int (IntType.usizeTy T))]
            (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len) extHook ∗
          val_valid T pc.env (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T))))

/-- Lockstep place evaluation into `CharonSimInvFocused` (`[P1-ERS-1]`, `[P0-PIN-WIT]`), derived directly
    from `hrwf.base.placeStep_lockstep_p2` at `pending = []`. -/
theorem evalPlace_pending_focus_p2
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) {s₀ s₁ : SymId} {Ω Ω₁ : SymState}
    (env_exec : SymExecEnv sc.ctx) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {mTarget : PolyPlaceExpr} {mmTarget : PlaceExpr} {isAddrOf : Bool}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mTarget)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mTarget mmTarget)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ p_sub subTy,
        ⌜SymEnvValsAgreeOn Ω₁ env_exec env₁⌝ -∗
        Ψ env₁ -∗
        CharonSimInvFocused hrwf.base.placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
        Φ p_sub subTy) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
        mmTarget Φ := by
  have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceRange hexpr
  iintro Hsim Hwp Hk
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim
  iapply (hrwf.base.placeStep_lockstep_p2 fr Ω Ω₁ [] env_exec pl sp it_pl mTarget mmTarget isAddrOf
    Φ Ψ hstab (checkPlaceAstWf_to_fd hplWf) hexpr (fun _ _ _ _ hw => by cases hw) hbnd hpl hpi) $$ HsimP Hwp
  iintro %env₁ %wit₁ %p_mr %ty_mr %hagr Hψ Hpin HsimP₁
  dsimp only [List.map, pushPendingAnons, List.foldl] at wit₁ hagr Hpin HsimP₁
  unfold CharonSimInvPendingAt at HsimP₁
  icases HsimP₁ with ⟨%hNoUb, ⟨Hbody, _Hpend⟩, Hpool, Hext⟩
  iapply Hk $$ %env₁ %p_mr %ty_mr [] Hψ [Hpin Hbody Hpool Hext]
  · ipureintro; exact hagr
  · unfold CharonSimInvFocused
    isplitr; · ipureintro; exact ⟨hmatch, hNoUb⟩
    isplitl [Hpin Hbody]; · { iexists wit₁; iframe Hpin Hbody }
    iframe Hpool Hext

theorem ers_lupd_ub_elim {α : Type} (MS : MagicSpecs GF Eff)
    {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (msg : String) (Ψ : α → IProp GF) {E F : CoPset} (hE : E = ⊤ := by rfl) {P : IProp GF} :
    wpWith MS ⊤ TermPost (Aeneas.ITree.ub msg) Ψ ⊢@{IProp GF} LUpd1 κ γt γf E F P := by
  subst hE
  iintro Hwp
  iapply LUpd_fupd κ γt γf ⊤ ⊤ F P
  imod wpWith_ub_elim_of_noUb MS TermPost hNoUb msg Ψ $$ Hwp with %hf
  exact False.elim hf

private theorem ers_pack3 {P₁ P₂ P₃ G : IProp GF}
    (h : iprop(P₁ ∗ P₂ ∗ P₃) ⊢@{IProp GF} G) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ P₃ -∗ G := by
  iintro H1 H2 H3; iapply h; iframe H1 H2 H3

private theorem ers_val_valid_int_of_canRepresent (env : GlobalEnv (BasicMem T))
    (x : Int) (it : IntType) (h : it.canRepresent x = true) :
    ⊢@{IProp GF} val_valid T env (.Int x) (.Int it) := by
  unfold val_valid; dsimp only; ipureintro; exact h

private theorem ers_val_valid_bool (env : GlobalEnv (BasicMem T)) (b : Bool) :
    ⊢@{IProp GF} val_valid T env (.Bool b) .Bool := by
  unfold val_valid; ipureintro; trivial

private theorem ers_fupd_lupd1 {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} {P : IProp GF} :
    (|={E}=> LUpd1 κ γt γf E F P) ⊢@{IProp GF} LUpd1 κ γt γf E F P := by
  unfold LUpd1 LUpd; iintro H Hfr Hp; imod H; iapply H $$ Hfr Hp

end RvalFreshSymAndStaticWf

/-! ## Section 2: Core `[s₀, s₁)` `EvalRvalRange` Soundness (`use`, `unaryScalar`, `binaryChecked`) -/

section CoreScalarRvalSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}


private theorem ers_unaryScalar_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (_th : Thread (BasicMem T))
    {s₀ s_op s₁ : SymId} {Ω Ω₁ : SymState} (env_exec env₁ : SymExecEnv sc.ctx) (_mmRval : ValueExpr)
    {op : MiniRust.LLBC.Reg.Operand} {v_in : SymVal} {s_in s_out : ScalarTy} {σ_out : SymId}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_in))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω op v_in (.scalar s_in) Ω₁ it_op)
    (hb : s_op ≤ σ_out ∧ σ_out < s₁)
    (hagr₀₁ : SymEnvValsAgreeOn Ω₁ env_exec env₁)
    {destTy : MiniRust.LLBC.Reg.Ty}
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty)
    (unop : _root_.MiniRust.LLBC.UnOp) (sv_in : _root_.Aeneas.Std.ScalarVal 64)
    (a_in : sc.ctx.carrier (.scalar s_in))
    (hcar_in : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_in a_in = some sv_in)
    (sv_out : _root_.Aeneas.Std.ScalarVal 64)
    (hev : _root_.Aeneas.Std.evalIntUnOp unop sv_in = .ok sv_out)
    (mv_out : MrValue) (ty_out : _root_.MiniRust.Ty)
    (hrel_out : ∀ a_out, _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out = some a_out →
      CharonEvalScalarRel sc s_out a_out mv_out ty_out)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_out)) → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₁ [(v_in, .scalar s_in, mv_in, ty_in)] env₁ extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_in a_in with
         | none => Aeneas.ITree.ub "unaryScalar input mismatch"
         | some sv_in =>
           do
           let sv_out ← _root_.Aeneas.Std.evalIntUnOpITree unop sv_in
           match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
           | none => Aeneas.ITree.ub "unaryScalar output mismatch"
           | some a_out => pure (env₁.insertVal σ_out (.scalar s_out) a_out, a_out)) Ψ -∗
      val_valid T pc.env mv_out ty_out -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.sym σ_out (.scalar s_out), .scalar s_out, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      |={⊤}=> Φ mv_out ty_out := by
  have hs_op : Ω₁.freshSym ≤ s_op :=
    freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hop)
  have hfr₁ : Ω₁.SymFresh σ_out := symFresh_of_freshSym_le (Nat.le_trans hs_op hb.1)
  have hs₁_out : (pushPendingAnons Ω₁ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁ :=
    ers_pushed_single_freshSym_le_of_lt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_op hb.1)) hb.2))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω₁ σ hσ)
        (Nat.le_trans hs_op (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
      (fun σ hc => by simp [SymVal.containsSym] at hc; subst hc; exact hb.2)
  iintro Hsim₁ Hwp #Hvv Hk
  icases CharonSimInvPending_stateWF $$ Hsim₁ with ⟨%hwfP, Hsim₁⟩
  have hv_wf : ValWF krate false v_in :=
    hwfP.partialWF.anonsWF Ω₁.freshAnon v_in (SymState.getAnon?_setAnon_self Ω₁ Ω₁.freshAnon v_in)
  obtain ⟨hnl_in, hnb_in⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hop hv_wf
  irevert Hwp
  rw [hcar_in]; dsimp only
  rw [_root_.Aeneas.Std.wpWith_evalIntUnOpITree_ok_bind_eq hev]; iintro Hwp'
  cases hsc : _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
  | none =>
    iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "unaryScalar output mismatch" Ψ); iexact Hwp'
  | some a_out =>
    irevert Hwp'; dsimp only; rw [wpWith_pure]; iintro Hψ
    imod Hψ
    imodintro
    ihave Hsim_out := hrwf.scalarUnaryOut_repack_p2 fr Ω₁ env₁ v_in s_in mv_in ty_in
      σ_out s_out a_out mv_out ty_out hstab hdestTy hdestCompat hnl_in hnb_in hfr₁ (hrel_out a_out hsc) $$ Hsim₁ Hvv
    have hagr_tot : SymEnvValsAgreeSymOn Ω₁ env_exec (env₁.insertVal σ_out (.scalar s_out) a_out) :=
      SymEnvValsAgreeSymOn_trans_sub (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁)
        (SymEnvValsAgreeSymOn_insertVal_fresh env₁ _ a_out hfr₁) (fun _ h => h)
    iapply Hk $$ %(env₁.insertVal σ_out (.scalar s_out) a_out) %a_out %mv_out %ty_out [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨hagr_tot, hs₁_out⟩

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.use` (delegates directly to `M57`'s
    `evalOperandRange_pending_sound` at `pending = []`). -/
theorem evalRval_use_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {wr : Bool} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v τ Ω' it)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Use op wr) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Use op wr).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [v]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' [(v, τ, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  iintro Hsim Hwp Hk
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim
  iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop (checkOperandAstWf_to_fd hrvWf) hrv hvi Φ Ψ)
    $$ HsimP Hwp
  iintro %env_out %a_out %mv %ty_mr %⟨hagr, hs₁_le, _⟩ Hψ Hsim_out #Hvv
  irevert Hsim_out; simp only [List.nil_append]; iintro Hsim_out
  iapply Hk $$ %env_out %a_out %mv %ty_mr [] Hψ Hsim_out Hvv
  ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_le⟩

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.unaryScalar`
    (`.Not`, `.Neg .Wrap`, `.Neg .UB`, `.Cast (.Scalar _)`). -/
theorem evalRval_unaryScalar_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_op s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {unop : MiniRust.LLBC.Reg.UnOp} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal}
    {s_in s_out : ScalarTy} {σ_out : SymId}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_in))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω op v (.scalar s_in) Ω₁ it_op)
    (hunop : unop = .Not ∨ (∃ m, unop = .Neg m) ∨ unop = .Cast (.Scalar s_out))
    (hs_eq : match unop with | .Cast (.Scalar dst) => s_out = dst | _ => s_out = s_in)
    (hb : s_op ≤ σ_out ∧ σ_out < s₁)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp unop op) destTy = true)
    (hwt : RvalWellTyped ctx.krate ctx.ptrSize (.UnaryOp unop op) destTy (.scalar s_out))
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.UnaryOp unop op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_out)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a_in) ← it_op env_exec
            match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_in a_in with
            | none => Aeneas.ITree.ub "unaryScalar input mismatch"
            | some sv_in =>
              do
              let sv_out ← _root_.Aeneas.Std.evalIntUnOpITree unop.erase sv_in
              match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
              | none => Aeneas.ITree.ub "unaryScalar output mismatch"
              | some a_out => pure (env₁.insertVal σ_out (.scalar s_out) a_out, a_out)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.sym σ_out (.scalar s_out), .scalar s_out, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hop_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel op = true := by
    dsimp only [checkRvalAstWf] at hrvWf
    simp only [Bool.and_eq_true] at hrvWf
    exact hrvWf.1
  have hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true := checkOperandAstWf_to_fd hop_wf
  have h8 : (Target.ptrSize T).bytesNat = 8 := hrwf.base.hPtrBytes8
  have hptr8 : ctx.ptrSize = 8 := hrwf.base.hptr8
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  rcases hunop with rfl | ⟨mode, rfl⟩ | rfl
  · subst s_out
    rcases hwt with ⟨ht_b, _⟩ | ⟨it, ht_i, _⟩
    · cases mRval with
      | UnOp u mOp =>
        cases u with
        | BoolNot =>
          dsimp only [RvalueLowers, checkRvalueLowers] at hrv; rw [ht_b] at hrv
          have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hrv
          obtain rfl : s_in = .Bool := by
            have hpat : unwrapPatternTy (operandTy op.erase) = .Scalar .Bool := by rw [ht_b]; rfl
            rw [hpat] at hmatch_in; cases hmatch_in; rfl
          irevert Hsim Hwp Hk
          refine ers_pack3 (lval_valueInst_unOp_boolNot ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            th hvi _ _ ?_)
          · intro mOp' hvi'; iintro ⟨Hsim', Hwp', Hk'⟩
            ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
            iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hrv hvi')
              $$ HsimP Hwp'
            iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
            irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
            obtain ⟨hmv, hty⟩ := hsc_rel .Bool rfl
            let b := cast sc.ctx.carrier_bool a₁
            iexists b; isplitr; · ipureintro; exact ⟨hmv, hty⟩
            iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mOp' hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
              .Not (.bool b) a₁ rfl (.bool (!b)) (by simp [_root_.Aeneas.Std.evalIntUnOp])
              (.Bool (!b)) .Bool
              (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc ⟨rfl, rfl⟩)
              Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk'
            iapply ers_val_valid_bool
        | _ => simp [RvalueLowers, checkRvalueLowers, ht_b] at hrv
      | _ => simp [RvalueLowers, checkRvalueLowers, ht_b] at hrv
    · cases mRval with
      | UnOp u mOp =>
        cases u with
        | Int iop =>
          cases iop with
          | BitNot =>
            dsimp only [RvalueLowers, checkRvalueLowers] at hrv; rw [ht_i] at hrv
            have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hrv
            obtain rfl : s_in = .Integer it := by
              have hpat : unwrapPatternTy (operandTy op.erase) = .Scalar (.Integer it) := by rw [ht_i]; rfl
              rw [hpat] at hmatch_in; cases hmatch_in; rfl
            irevert Hsim Hwp Hk
            refine ers_pack3 (lval_valueInst_unOp_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              th hvi _ _ ?_)
            · intro mOp' hvi'; iintro ⟨Hsim', Hwp', Hk'⟩
              ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
              iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hrv hvi')
                $$ HsimP Hwp'
              iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
              irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
              have hsr := hsc_rel (.Integer it) rfl
              let x : _root_.Aeneas.Std.IntScalar 64 it :=
                match it, a₁ with
                | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a
                | .Signed i, a => cast (sc.ctx.carrier_int i) a
              have hcar : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it) a₁ = some x.toScalarVal := by
                cases it <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x]
              have ⟨i, int_ty, hmv, hty⟩ : ∃ i int_ty, mv = .Int i ∧ ty_mr = .Int int_ty := by
                cases it with | Unsigned u => exact ⟨_, _, hsr.1, hsr.2⟩ | Signed i => exact ⟨_, _, hsr.1, hsr.2⟩
              obtain ⟨sv_out, a_out₀, res, hev, hsc₀, hmev, hrep, hrel₀⟩ :=
                ers_evalIntUnOp_not_agrees h8 sc a₁ x.toScalarVal hcar mv ty_mr hsr hmv hty
              iexists i, res, int_ty, int_ty
              isplitr; · ipureintro; exact ⟨hmv, hty, rfl, hmev, hrep⟩
              iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mOp' hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
                .Not x.toScalarVal a₁ hcar sv_out hev (.Int res) (.Int int_ty)
                (fun a_out hsc => by rw [hsc₀] at hsc; injection hsc with h; subst h; exact hrel₀)
                Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk'
              iapply (ers_val_valid_int_of_canRepresent pc.env res int_ty hrep)
          | _ => simp [RvalueLowers, checkRvalueLowers, ht_i] at hrv
        | _ => simp [RvalueLowers, checkRvalueLowers, ht_i] at hrv
      | _ => simp [RvalueLowers, checkRvalueLowers, ht_i] at hrv
  · subst s_out
    dsimp only [RvalueLowers, checkRvalueLowers] at hrv
    cases mode with
    | Panic => simp at hrv
    | Wrap =>
      rcases hwt with ⟨it, ht_i, _⟩
      cases mRval with
      | UnOp u mOp =>
        cases u with
        | Int iop =>
          cases iop with
          | Neg =>
            have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hrv
            obtain rfl : s_in = .Integer it := by
              have hpat : unwrapPatternTy (operandTy op.erase) = .Scalar (.Integer it) := by rw [ht_i]; rfl
              rw [hpat] at hmatch_in; cases hmatch_in; rfl
            irevert Hsim Hwp Hk
            refine ers_pack3 (lval_valueInst_unOp_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              th hvi _ _ ?_)
            · intro mOp' hvi'; iintro ⟨Hsim', Hwp', Hk'⟩
              ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
              iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hrv hvi')
                $$ HsimP Hwp'
              iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
              irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
              have hsr := hsc_rel (.Integer it) rfl
              let x : _root_.Aeneas.Std.IntScalar 64 it :=
                match it, a₁ with
                | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a
                | .Signed i, a => cast (sc.ctx.carrier_int i) a
              have hcar : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it) a₁ = some x.toScalarVal := by
                cases it <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x]
              obtain ⟨z, res, hev, hmev, hzx⟩ :=
                _root_.Aeneas.Std.evalIntUnOp_neg_wrap_agrees_with_miniRust (ptrSize := 8) (by decide) it x
              have hmv_eq : mv = .Int x.val := by cases it <;> exact hsr.1
              have hty_eq : ty_mr = .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it) := by
                cases it with
                | Unsigned u => exact hsr.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 u))
                | Signed i => exact hsr.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 i))
              have hrep : (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).canRepresent res = true := by
                rw [← hzx]
                cases it with
                | Unsigned u =>
                  rw [← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy (by decide) u]
                  exact _root_.Aeneas.Std.UScalar.canRepresent_val z
                | Signed i =>
                  rw [← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy (by decide) i]
                  exact _root_.Aeneas.Std.IScalar.canRepresent_val (_root_.Aeneas.Std.IntTy.numBits_64_pos i) z
              iexists x.val, res, (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it), (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)
              isplitr; · ipureintro; exact ⟨hmv_eq, hty_eq, rfl, hmev, hrep⟩
              iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mOp' hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
                (.Neg .Wrap) x.toScalarVal a₁ hcar z.toScalarVal hev
                (.Int res) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it))
                (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc (by
                  cases it <;> exact ⟨rfl, congrArg _root_.MiniRust.Value.Int hzx.symm, rfl⟩))
                Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk'
              iapply (ers_val_valid_int_of_canRepresent pc.env res (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it) hrep)
          | _ => simp at hrv
        | _ => simp at hrv
      | _ => simp at hrv
    | UB =>
      rcases hwt with ⟨it, ht_i, _⟩
      rw [ht_i] at hrv
      cases mRval with | BinOp b mZero mOp => ?_ | _ => simp at hrv
      cases b with | Int iop => ?_ | _ => simp at hrv
      cases iop with | SubUnchecked => ?_ | _ => simp at hrv
      cases mZero with | Constant pc0 ity => ?_ | _ => simp at hrv
      cases pc0 with | Int iv mt => ?_ | _ => simp at hrv
      have ⟨hb_mt, ⟨ps_ity, hb_ity⟩, hop_l, _⟩ : mt = integerTyToMini ctx.ptrSize it ∧
          (∃ ps, pc.bundle.polyTypes[ity]? = some (.Int mt ps)) ∧
          OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp ∧ iv = 0 := by
        cases hiv : iv with
        | ofNat n =>
          cases n with
          | zero =>
            rw [hiv] at hrv
            change (mt == integerTyToMini ctx.ptrSize it &&
              (match pc.bundle.polyTypes[ity]? with | some (.Int mt' _) => mt' == mt | _ => false) &&
              checkOperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp) = true at hrv
            simp only [Bool.and_eq_true, beq_iff_eq] at hrv
            have hpt : ∃ ps, pc.bundle.polyTypes[ity]? = some (.Int mt ps) := by
              cases hp : pc.bundle.polyTypes[ity]? with
              | none => simp [hp] at hrv
              | some d =>
                cases d <;> simp [hp] at hrv
                rename_i mt' ps'; subst hrv.1.2; exact ⟨ps', rfl⟩
            exact ⟨hrv.1.1, hpt, hrv.2, rfl⟩
          | succ n =>
            rw [hiv] at hrv; dsimp only at hrv
            exact False.elim (Bool.false_ne_true hrv)
        | negSucc _ => rw [hiv] at hrv; dsimp only at hrv; exact False.elim (Bool.false_ne_true hrv)
      rcases hb_mt with rfl
      rcases ‹iv = 0› with rfl
      have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hop_l
      obtain rfl : s_in = .Integer it := by rw [ht_i] at hmatch_in; cases hmatch_in; rfl
      irevert Hsim Hwp Hk
      refine ers_pack3 (lval_valueInst_binOp_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (F₂ := ci.entryMask) th hvi _ _ ?_)
      · intro mmZero mmOp hv_z hv_op; iintro ⟨Hsim', Hwp', Hk'⟩
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          (Φ := fun lv lty => iprop(⌜lv = _root_.MiniRust.Value.Int 0 ∧ lty = .Int (integerTyToMini ctx.ptrSize it)⌝)))
          $$ [Hsim' Hwp' Hk'] []
        · iintro %lv %lty ⟨%hlv, %hlty⟩
          iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
          ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hop_l hv_op)
            $$ HsimP Hwp'
          iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
          have hsr := hsc_rel (.Integer it) rfl
          let x : _root_.Aeneas.Std.IntScalar 64 it :=
            match it, a₁ with
            | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a
            | .Signed i, a => cast (sc.ctx.carrier_int i) a
          have hcar : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it) a₁ = some x.toScalarVal := by
            cases it <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x]
          have hm_ty : integerTyToMini ctx.ptrSize it = _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it := by
            rw [hptr8]; exact ers_integerTyToMini_eq it
          irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
          have hagr_ub :
              (∃ (z : _root_.Aeneas.Std.ScalarVal 64) (mv' : Int),
                _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) x.toScalarVal = .ok z ∧
                (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)).run = .ret (.ok mv') ∧
                z.scalarTy? = some (.Integer it) ∧ z.intVal? = some mv' ∧
                (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).bringInBounds mv' = mv') ∨
              (∃ msg, _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) x.toScalarVal = .error .undef ∧
                (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)).run = .ret (.error (.Ub msg))) := by
            cases it with
            | Unsigned u =>
              have h := ers_evalIntUnOp_neg_ub_agrees_u (T := T) h8 u x
              dsimp only at h
              split at h
              · rename_i z mv' hev' hr'
                exact Or.inl ⟨z, mv', hev', hr', h⟩
              · rename_i msg hev' hr'
                exact Or.inr ⟨msg, hev', hr'⟩
              · exact False.elim h
            | Signed i =>
              have h := ers_evalIntUnOp_neg_ub_agrees_i (T := T) h8 i x
              dsimp only at h
              split at h
              · rename_i z mv' hev' hr'
                exact Or.inl ⟨z, mv', hev', hr', h⟩
              · rename_i msg hev' hr'
                exact Or.inr ⟨msg, hev', hr'⟩
              · exact False.elim h
          rcases hagr_ub with ⟨sv_out, out, hev, hmev, hst_z, hiv_z, hbib⟩ | ⟨msg, hev, _⟩
          · have hmv_eq : mv = .Int x.val := by cases it <;> exact hsr.1
            have hrep : (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).canRepresent out = true := by
              rw [← hbib]
              exact ers_bringInBounds_canRepresent _
                (by cases it with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide) _
            iexists 0, x.val, out, (integerTyToMini ctx.ptrSize it)
            isplitr
            · ipureintro
              refine ⟨hlv, by rw [hlty, hm_ty], hmv_eq, ?_⟩
              rw [hm_ty]
              exact hmev
            rw [hm_ty, hbib]
            imodintro
            iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mmOp hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
              (.Neg .UB) x.toScalarVal a₁ hcar sv_out hev
              (.Int out) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it))
              (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc (by
                cases sv_out <;> simp [_root_.Aeneas.Std.ScalarVal.scalarTy?] at hst_z <;> subst hst_z <;>
                  simp [_root_.Aeneas.Std.ScalarVal.intVal?] at hiv_z <;> exact ⟨rfl, congrArg _root_.MiniRust.Value.Int hiv_z.symm, rfl⟩))
              Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk'
            iapply (ers_val_valid_int_of_canRepresent pc.env out (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it) hrep)
          · irevert Hcont; rw [hcar]; rw [wpWith_bind_eq]; iintro Hcont
            have hu : _root_.Aeneas.Std.evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Neg .UB) x.toScalarVal =
                Aeneas.ITree.ub "Aeneas undef" := by
              unfold _root_.Aeneas.Std.evalIntUnOpITree; rw [hev]; rfl
            irevert Hcont; rw [hu]; iintro Hc
            imod wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb "Aeneas undef" _ $$ Hc with %hf
            exact False.elim hf
        · exact ers_lval_constInt_poly hb_ity hv_z (self := th) (E := ⊤) (F := ci.entryMask)
  · clear hs_eq
    have hal32 : u32IntTy.align T = .ret (min ⟨2⟩ (Target.intMaxAlign T)) :=
      IntType.align_eq_ret_of_align? (by
        unfold IntType.align? u32IntTy Align.fromBytes
        have h4 : SpecInt.isPowerOfTwo (Size.fromBytesConst 4).bytes = true := by decide
        simp [h4]; rfl)
    have hrep_u32 : IntType.U32 = u32IntTy := rfl
    dsimp only [RvalueLowers, checkRvalueLowers, checkCastLowers] at hrv
    cases s_out with
    | Bool | Float _ => exact False.elim hwt
    | Char =>
      obtain ⟨hsrc_c, _⟩ := hwt
      cases mRval with | UnOp uc inner => ?_ | _ => simp at hrv
      cases uc with | Cast cc => ?_ | _ => simp at hrv
      cases cc with | Transmute charId => ?_ | _ => simp at hrv
      cases inner with | UnOp ui mOp => ?_ | _ => simp at hrv
      cases ui with | Cast ci2 => ?_ | _ => simp at hrv
      cases ci2 with | IntToInt mit => ?_ | _ => simp at hrv
      simp only [Bool.and_eq_true, beq_iff_eq] at hrv; obtain ⟨⟨hcId, rfl⟩, hop_l⟩ := hrv
      obtain ⟨mInner, charTy, hres_c, hvi_in, rfl⟩ := ers_valueInst_transmute_inv hvi
      have hchar_hb : pc.bundle.polyTypes[charId]? = some .Char := by
        unfold isCharPolyTy at hcId; split at hcId <;> simp_all
      obtain rfl : charTy = IntType.charType := ers_resolvePolyTy_of_char (T := T) hchar_hb hres_c
      have hchar_def : IntType.charType =
          .PatternedPrim (.Int u32IntTy) (.PatternedInt [(0xD800, 0xE000), (0x110000, 0x100000000)]) := rfl
      rw [hchar_def]
      irevert Hsim Hwp Hk
      refine ers_pack3 (lval_cast_transmute_int_to_patterned ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        th u32IntTy [(0xD800, 0xE000), (0x110000, 0x100000000)] mInner _ _ ?_)
      iintro ⟨Hsim', Hwp', Hk'⟩
      have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hop_l
      rcases hsrc_c with h_u8 | h_ch
      · obtain rfl : s_in = .Integer (.Unsigned .U8) := by
          have hp : unwrapPatternTy (operandTy op.erase) = .Scalar (.Integer (.Unsigned .U8)) := by rw [h_u8]; rfl
          rw [hp] at hmatch_in; cases hmatch_in; rfl
        irevert Hsim' Hwp' Hk'
        refine ers_pack3 (lval_valueInst_unOp_cast_intToInt ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          th hvi_in _ _ ?_)
        · intro mOp' hv_op; iintro ⟨Hsim'', Hwp'', Hk''⟩
          ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim''
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hop_l hv_op)
            $$ HsimP Hwp''
          iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
          irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
          have hsr := hsc_rel (.Integer (.Unsigned .U8)) rfl
          let u := cast (sc.ctx.carrier_uint .U8) a₁
          obtain ⟨hbib, hrep32, hniche⟩ := ers_u8_toChar_valid u
          iexists u.val; isplitr; · ipureintro; exact hsr.1
          iexists Int.ofNat (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat, (min ⟨2⟩ (Target.intMaxAlign T))
          isplitr
          · ipureintro; exact ⟨by rw [← hrep_u32, hbib], trivial, hal32, by simpa [← hrep_u32] using hrep32, hniche⟩
          iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mOp' hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
            (.Cast (.Scalar .Char)) (.unsigned .U8 u) a₁ rfl
            (.char (_root_.Aeneas.Std.UScalar.u8ToChar u)) rfl
            (.Int (Int.ofNat (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat))
            ((_root_.MiniRust.Ty.Int u32IntTy).PatternedPrim (.PatternedInt [(0xD800, 0xE000), (0x110000, 0x100000000)]))
            (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc ⟨rfl, rfl⟩)
            Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk''
          rw [← hchar_def]; iapply ers_val_valid_char
      · obtain rfl : s_in = .Char := by
          have hp : unwrapPatternTy (operandTy op.erase) = .Scalar .Char := by rw [h_ch]; rfl
          rw [hp] at hmatch_in; cases hmatch_in; rfl
        irevert Hsim' Hwp' Hk'
        refine ers_pack3 (lval_valueInst_unOp_cast_intToInt ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          th hvi_in _ _ ?_)
        · intro mOp' hv_op; iintro ⟨Hsim'', Hwp'', Hk''⟩
          ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim''
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hop_l hv_op)
            $$ HsimP Hwp''
          iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
          irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
          obtain ⟨hmv, _⟩ := hsc_rel .Char rfl
          let c := cast sc.ctx.carrier_char a₁
          obtain ⟨hrep32, hniche⟩ := ers_char_to_u32_valid c
          have hbib : IntType.U32.bringInBounds (Int.ofNat c.toNat) = Int.ofNat c.toNat := by
            have hc := hrep32; unfold IntType.canRepresent SpecInt.inBounds at hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2.symm
          iexists (Int.ofNat c.toNat); isplitr; · ipureintro; exact hmv
          iexists Int.ofNat c.toNat, (min ⟨2⟩ (Target.intMaxAlign T))
          isplitr
          · ipureintro; exact ⟨by rw [← hrep_u32, hbib], trivial, hal32, by simpa [← hrep_u32] using hrep32, hniche⟩
          iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mOp' hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
            (.Cast (.Scalar .Char)) (.char c) a₁ rfl (.char c) rfl
            (.Int (Int.ofNat c.toNat))
            ((_root_.MiniRust.Ty.Int u32IntTy).PatternedPrim (.PatternedInt [(0xD800, 0xE000), (0x110000, 0x100000000)]))
            (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc ⟨rfl, rfl⟩)
            Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk''
          rw [← hchar_def]; iapply ers_val_valid_char
    | Integer dst =>
      obtain ⟨⟨s_op_ty, ht_s, hs_nf⟩, _⟩ := hwt
      cases mRval with | UnOp u intOp => ?_ | _ => simp at hrv
      cases u with | Cast cc => ?_ | _ => simp at hrv
      cases cc with | IntToInt mit => ?_ | _ => simp at hrv
      simp only [Bool.and_eq_true, beq_iff_eq] at hrv; obtain ⟨rfl, hsrc_rv⟩ := hrv
      have hm_ty : integerTyToMini ctx.ptrSize dst = integerTyToMini 8 dst := by rw [hptr8]
      irevert Hsim Hwp Hk
      refine ers_pack3 (lval_valueInst_unOp_cast_intToInt ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        th hvi _ _ ?_)
      · intro mIntOp hv_in; iintro ⟨Hsim', Hwp', Hk'⟩
        cases s_op_ty with
        | Float f => exact absurd rfl (hs_nf f)
        | Char =>
          rw [ht_s] at hsrc_rv
          cases intOp with | UnOp u32 tr => ?_ | _ => simp at hsrc_rv
          cases u32 with | Cast c32 => ?_ | _ => simp at hsrc_rv
          cases c32 with | Transmute u32Id => ?_ | _ => simp at hsrc_rv
          simp only [Bool.and_eq_true] at hsrc_rv; obtain ⟨hu32, hop_l⟩ := hsrc_rv
          have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hop_l
          obtain rfl : s_in = .Char := by
            have hp : unwrapPatternTy (operandTy op.erase) = .Scalar .Char := by rw [ht_s]; rfl
            rw [hp] at hmatch_in; cases hmatch_in; rfl
          obtain ⟨mTr, trTy, hres32, hvi_tr, rfl⟩ := ers_valueInst_transmute_inv hv_in
          obtain rfl : trTy = .Int u32IntTy := ers_resolvePolyTy_of_int (T := T) (ers_isU32PolyTy_sound hu32) hres32
          irevert Hsim' Hwp' Hk'
          refine ers_pack3 (lval_cast_transmute_patterned_to_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            th u32IntTy [(0xD800, 0xE000), (0x110000, 0x100000000)] mTr _ _ ?_)
          iintro ⟨Hsim'', Hwp'', Hk''⟩
          ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim''
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hop_l hvi_tr)
            $$ HsimP Hwp''
          iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
          irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
          have hsr := hsc_rel .Char rfl
          have ⟨hmv, hty⟩ := hsr
          let c := cast sc.ctx.carrier_char a₁
          obtain ⟨sv_out, a_out₀, hev_c, hsc₀, hrel₀⟩ :=
            ers_castScalarVal_int_agrees h8 sc dst hs_nf a₁ (.char c) rfl mv ty_mr hsr (Int.ofNat c.toNat) hmv
          iexists (Int.ofNat c.toNat), (min ⟨2⟩ (Target.intMaxAlign T))
          isplitr; · ipureintro; exact ⟨hmv, hty, hal32, (ers_char_to_u32_valid c).1⟩
          iexists (Int.ofNat c.toNat); isplitr; · ipureintro; rfl
          iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mTr hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
            (.Cast (.Scalar (.Integer dst))) (.char c) a₁ rfl sv_out hev_c
            (.Int ((integerTyToMini ctx.ptrSize dst).bringInBounds (Int.ofNat c.toNat)))
            (.Int (integerTyToMini ctx.ptrSize dst))
            (fun a_out hsc => by rw [hsc₀] at hsc; injection hsc with h; subst h; simpa [hm_ty] using hrel₀)
            Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk''
          iapply (ers_val_valid_int_of_canRepresent pc.env _ (integerTyToMini ctx.ptrSize dst) (by
            rw [hm_ty, ers_integerTyToMini_eq]
            exact ers_bringInBounds_canRepresent _
              (by cases dst with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide) _))
        | Bool =>
          rw [ht_s] at hsrc_rv
          cases intOp with | UnOp u8 tr => ?_ | _ => simp at hsrc_rv
          cases u8 with | Cast cu8 => ?_ | _ => simp at hsrc_rv
          cases cu8 with | Transmute u8Id => ?_ | _ => simp at hsrc_rv
          simp only [Bool.and_eq_true] at hsrc_rv; obtain ⟨hu8, hop_l⟩ := hsrc_rv
          have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hop_l
          obtain rfl : s_in = .Bool := by
            have hp : unwrapPatternTy (operandTy op.erase) = .Scalar .Bool := by rw [ht_s]; rfl
            rw [hp] at hmatch_in; cases hmatch_in; rfl
          obtain ⟨mTr, trTy, hres8, hvi_tr, rfl⟩ := ers_valueInst_transmute_inv hv_in
          obtain rfl : trTy = .Int ⟨.Unsigned, Size.fromBytesConst 1⟩ :=
            ers_resolvePolyTy_of_int (T := T) (ers_isU8PolyTy_sound hu8) hres8
          irevert Hsim' Hwp' Hk'
          refine ers_pack3 (lval_cast_transmute_bool_to_u8 ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            th mTr _ _ ?_)
          iintro ⟨Hsim'', Hwp'', Hk''⟩
          ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim''
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hop_l hvi_tr)
            $$ HsimP Hwp''
          iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
          irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
          have hsr := hsc_rel .Bool rfl
          have ⟨hmv, hty⟩ := hsr
          let b := cast sc.ctx.carrier_bool a₁
          have hbool_val : cast sc.ctx.carrier_bool a₁ = b := rfl
          let i_raw : Int := if b then 1 else 0
          have hi_raw : mv = .Bool true ∧ i_raw = 1 ∨ mv = .Bool false ∧ i_raw = 0 := by
            cases hb' : b
            · right; exact ⟨by simp [hmv, hbool_val, hb'], by simp [i_raw, hb']⟩
            · left; exact ⟨by simp [hmv, hbool_val, hb'], by simp [i_raw, hb']⟩
          obtain ⟨sv_out, a_out₀, hev_b, hsc₀, hrel₀⟩ :=
            ers_castScalarVal_int_agrees h8 sc dst hs_nf a₁ (.bool b) rfl mv ty_mr hsr i_raw hi_raw
          iexists b; isplitr; · ipureintro; exact ⟨hmv, hty⟩
          iexists i_raw; isplitr; · ipureintro; rfl
          iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mTr hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
            (.Cast (.Scalar (.Integer dst))) (.bool b) a₁ rfl sv_out hev_b
            (.Int ((integerTyToMini ctx.ptrSize dst).bringInBounds i_raw))
            (.Int (integerTyToMini ctx.ptrSize dst))
            (fun a_out hsc => by rw [hsc₀] at hsc; injection hsc with h; subst h; simpa [hm_ty] using hrel₀)
            Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk''
          iapply (ers_val_valid_int_of_canRepresent pc.env _ (integerTyToMini ctx.ptrSize dst) (by
            rw [hm_ty, ers_integerTyToMini_eq]
            exact ers_bringInBounds_canRepresent _
              (by cases dst with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide) _))
        | Integer it_in =>
          rw [ht_s] at hsrc_rv
          have hmatch_in := hrwf.evalOperandRange_scalar_ty hop hop_wf hsrc_rv
          obtain rfl : s_in = .Integer it_in := by
            have hp : unwrapPatternTy (operandTy op.erase) = .Scalar (.Integer it_in) := by rw [ht_s]; rfl
            rw [hp] at hmatch_in; cases hmatch_in; rfl
          ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop hop_ast hsrc_rv hv_in)
            $$ HsimP Hwp'
          iintro %env₁ %a₁ %mv %ty_mr %⟨hagr, _, hsc_rel⟩ Hcont Hsim₁ #_
          irevert Hsim₁ Hcont; simp only [List.nil_append]; iintro Hsim₁ Hcont
          have hsr := hsc_rel (.Integer it_in) rfl
          have ⟨i_raw, hi_raw⟩ : ∃ i_raw, mv = .Int i_raw := by cases it_in <;> exact ⟨_, hsr.1⟩
          let x : _root_.Aeneas.Std.IntScalar 64 it_in :=
            match it_in, a₁ with
            | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a
            | .Signed i, a => cast (sc.ctx.carrier_int i) a
          have hcar : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_in) a₁ = some x.toScalarVal := by
            cases it_in <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x]
          obtain ⟨sv_out, a_out₀, hev_i, hsc₀, hrel₀⟩ :=
            ers_castScalarVal_int_agrees h8 sc dst hs_nf a₁ x.toScalarVal hcar mv ty_mr hsr i_raw hi_raw
          iexists i_raw; isplitr; · ipureintro; exact hi_raw
          iapply (ers_unaryScalar_step hrwf hstab fr th env_exec env₁ mIntOp hs₀ hop hb hagr hdestTy hdestCompat mv ty_mr
            (.Cast (.Scalar (.Integer dst))) x.toScalarVal a₁ hcar sv_out hev_i
            (.Int ((integerTyToMini ctx.ptrSize dst).bringInBounds i_raw))
            (.Int (integerTyToMini ctx.ptrSize dst))
            (fun a_out hsc => by rw [hsc₀] at hsc; injection hsc with h; subst h; simpa [hm_ty] using hrel₀)
            Φ Ψ hNoUb) $$ Hsim₁ Hcont [] Hk'
          iapply (ers_val_valid_int_of_canRepresent pc.env _ (integerTyToMini ctx.ptrSize dst) (by
            rw [hm_ty, ers_integerTyToMini_eq]
            exact ers_bringInBounds_canRepresent _
              (by cases dst with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide) _))

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.binaryChecked` (`AddChecked`, `SubChecked`, `MulChecked`). -/
theorem evalRval_binaryChecked_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    {binop : MiniRust.LLBC.BinOp} {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand}
    {v_l v_r : SymVal} {ity : IntegerTy} {σ_v σ_ov : SymId}
    {it_l : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity)))}
    {it_r : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity)))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hchk : binop = .AddChecked ∨ binop = .SubChecked ∨ binop = .MulChecked)
    (hlhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_l Ω lhsOp v_l (.scalar (.Integer ity)) Ω₁ it_l)
    (hrhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_l s_r Ω₁ rhsOp v_r (.scalar (.Integer ity)) Ω₂ it_r)
    (hb_v : s_r ≤ σ_v ∧ σ_v < s₁)
    (hb_ov : s_r ≤ σ_ov ∧ σ_ov < s₁)
    (hne : σ_v ≠ σ_ov)
    (heqProd : sc.ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool]) =
      (sc.ctx.carrier (.scalar (.Integer ity)) × sc.ctx.carrier (.scalar .Bool)))
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.BinaryOp binop lhsOp rhsOp) destTy = true)
    (hwt : RvalWellTyped ctx.krate ctx.ptrSize (.BinaryOp binop lhsOp rhsOp) destTy
      (.tuple [.scalar (.Integer ity), .scalar .Bool]))
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.BinaryOp binop lhsOp rhsOp).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.tuple [.scalar (.Integer ity), .scalar .Bool]))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool])) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a_l) ← it_l env_exec
            let (env₂, a_r) ← it_r env₁
            match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer ity) a_l,
                  _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer ity) a_r with
            | some sv_l, some sv_r =>
              do
              let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
              match sv_out with
              | .intWithOverflow _ity' val ov =>
                match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer ity) val.toScalarVal with
                | some a_v =>
                  let a_ov := cast sc.ctx.carrier_bool.symm ov
                  pure ((env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool) a_ov,
                        cast heqProd.symm (a_v, a_ov))
                | none => Aeneas.ITree.ub "binaryChecked output mismatch"
              | _ => Aeneas.ITree.ub "binaryChecked kind mismatch"
            | _, _ => Aeneas.ITree.ub "binaryChecked input mismatch") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)]]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)],
            .tuple [.scalar (.Integer ity), .scalar .Bool], mv, ty_mr)]
          env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have ⟨hlhs_wf, hrhs_wf⟩ :
      checkOperandAstWf krate fd sc.ctx.aliasFuel lhsOp = true ∧
      checkOperandAstWf krate fd sc.ctx.aliasFuel rhsOp = true := by
    dsimp only [checkRvalAstWf] at hrvWf
    simp only [Bool.and_eq_true] at hrvWf
    exact ⟨hrvWf.1.1, hrvWf.1.2⟩
  let _ := hwt
  have h8 : (Target.ptrSize T).bytesNat = 8 := hrwf.base.hPtrBytes8
  have hp8 : 0 < 8 := by decide
  have hs_nf : ∀ f, ScalarTy.Integer ity ≠ .Float f := fun _ h => by cases h
  have hs_l := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hlhs)
  have hs_r := freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs_l hrhs)
  have hfr_v : Ω₂.SymFresh σ_v := symFresh_of_freshSym_le (Nat.le_trans hs_r hb_v.1)
  have hfr_ov : Ω₂.SymFresh σ_ov := symFresh_of_freshSym_le (Nat.le_trans hs_r hb_ov.1)
  have hs₁_out : (pushPendingAnons Ω₂ [.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)]]).freshSym ≤ s₁ := by
    refine ers_pushed_single_freshSym_le_of_lt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_r hb_v.1)) hb_v.2))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω₂ σ hσ)
        (Nat.le_trans hs_r (Nat.le_trans hb_v.1 (Nat.le_of_lt hb_v.2))))
      (fun σ hc => ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and,
      Subtype.exists, List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
    rcases hc with ⟨f, rfl | rfl, hf⟩
    · simp [SymVal.containsSym] at hf; subst hf; exact hb_v.2
    · simp [SymVal.containsSym] at hf; subst hf; exact hb_ov.2
  have runChecked : ∀ (iop : IntBinOpWithOverflow),
      (∃ mL mR, mRval = .BinOp (.IntWithOverflow iop) mL mR ∧
        checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
        checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true) →
      ((binop = .AddChecked ∧ iop = .Add) ∨ (binop = .SubChecked ∧ iop = .Sub) ∨ (binop = .MulChecked ∧ iop = .Mul)) →
      ⊢@{IProp GF}
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let (env₁, a_l) ← it_l env_exec
                let (env₂, a_r) ← it_r env₁
                match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer ity) a_l,
                      _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer ity) a_r with
                | some sv_l, some sv_r =>
                  do
                  let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
                  match sv_out with
                  | .intWithOverflow _ity' val ov =>
                    match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer ity) val.toScalarVal with
                    | some a_v =>
                      let a_ov := cast sc.ctx.carrier_bool.symm ov
                      pure ((env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool) a_ov,
                            cast heqProd.symm (a_v, a_ov))
                    | none => Aeneas.ITree.ub "binaryChecked output mismatch"
                  | _ => Aeneas.ITree.ub "binaryChecked kind mismatch"
                | _, _ => Aeneas.ITree.ub "binaryChecked input mismatch") Ψ -∗
          (∀ env_out a_out mv ty_mr,
            ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
              (pushPendingAnons Ω₂ [.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)]]).freshSym ≤ s₁⌝ -∗
            Ψ (env_out, a_out) -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω₂
              [(.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)],
                .tuple [.scalar (.Integer ity), .scalar .Bool], mv, ty_mr)]
              env_out extHook -∗
            val_valid T pc.env mv ty_mr -∗
            Φ mv ty_mr) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmRval Φ :=
    fun iop h_ex hp => by
      obtain ⟨mL, mR, hm, hL, hR⟩ := h_ex
      subst hm
      obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
      obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
      have hpat_l : unwrapPatternTy (operandTy lhsOp.erase) = .Scalar (.Integer ity) :=
        hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0
      have hpat_r : unwrapPatternTy (operandTy rhsOp.erase) = .Scalar (.Integer ity) :=
        hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0
      iintro Hsim Hwp Hk
      irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
      iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      irevert Hsim Hwp Hk
      refine ers_pack3 (lval_valueInst_binOp_intWithOverflow ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (F₂ := ci.entryMask) th hvi _ _ ?_)
      · intro mL' mR' hvL hvR; iintro ⟨Hsim', Hwp', Hk'⟩
        ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
        iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
          hs₀ hlhs (checkOperandAstWf_to_fd hlhs_wf) hs_nf hpat_l hL hvL) $$ HsimP₀ Hwp'
        iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
        irevert Hsim₁ Hcont_l; simp only [List.nil_append]; rw [wpWith_bind_eq]; iintro Hsim₁ Hcont_l
        iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
          [(v_l, .scalar (.Integer ity), mv_l, ty_l)] fr th hth env₁
          hs_l_p hrhs (checkOperandAstWf_to_fd hrhs_wf) hs_nf hpat_r hR hvR) $$ Hsim₁ Hcont_l
        iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
        icases CharonSimInvPending_stateWF $$ Hsim₂ with ⟨%hwfP₂, Hsim₂⟩
        have hvwf_l : ValWF krate false v_l := by
          obtain ⟨u_l, hu_l⟩ := (pushPendingAnons_exists_anon_iff Ω₂ [v_l, v_r] v_l).mpr (Or.inr (.head _))
          exact hwfP₂.partialWF.anonsWF u_l v_l hu_l
        have hvwf_r : ValWF krate false v_r := by
          obtain ⟨u_r, hu_r⟩ := (pushPendingAnons_exists_anon_iff Ω₂ [v_l, v_r] v_r).mpr (Or.inr (.tail _ (.head _)))
          exact hwfP₂.partialWF.anonsWF u_r v_r hu_r
        obtain ⟨hnl_l, hnb_l⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hlhs hvwf_l
        obtain ⟨hnl_r, hnb_r⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hrhs hvwf_r
        let x_l : _root_.Aeneas.Std.IntScalar 64 ity :=
          match ity, a_l with | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a | .Signed i, a => cast (sc.ctx.carrier_int i) a
        let x_r : _root_.Aeneas.Std.IntScalar 64 ity :=
          match ity, a_r with | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a | .Signed i, a => cast (sc.ctx.carrier_int i) a
        have hcar_l : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer ity) a_l = some x_l.toScalarVal := by
          cases ity <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x_l]
        have hcar_r : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer ity) a_r = some x_r.toScalarVal := by
          cases ity <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x_r]
        have hmv_l : mv_l = .Int x_l.val := by cases ity <;> exact hsr_l.1
        have hty_l : ty_l = .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity) := by
          cases ity with
          | Unsigned u => exact hsr_l.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 u))
          | Signed i => exact hsr_l.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 i))
        have hmv_r : mv_r = .Int x_r.val := by cases ity <;> exact hsr_r.1
        obtain ⟨al, _, hwith⟩ := ers_integerTy_withOverflow_ret (T := T) h8 ity
        obtain ⟨z, hev, hz_val⟩ := ers_checkedArith_agrees hp8 binop iop hp ity x_l x_r
        let int_ty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity
        let raw := match iop with | .Add => x_l.val + x_r.val | .Sub => x_l.val - x_r.val | .Mul => x_l.val * x_r.val
        let tupTy : _root_.MiniRust.Ty := .Tuple [(Size.ZERO, .Int int_ty), (int_ty.size, .Bool)] ⟨int_ty.size + ⟨al.bytesNat⟩, al, none⟩ none
        iexists x_l.val, x_r.val, int_ty, tupTy
        isplitr; · ipureintro; exact ⟨hmv_l, hty_l, hmv_r, hwith⟩
        irevert Hcont_r; rw [hcar_l, hcar_r]; dsimp only
        rw [_root_.Aeneas.Std.wpWith_evalIntBinOpITree_ok_bind_eq hev]; dsimp only
        obtain ⟨a_v, hsc_v, _⟩ := ers_scalarValToCarrier?_toScalarVal (ctx' := sc.ctx) z
        rw [hsc_v, wpWith_pure]; iintro Hψ
        imod Hψ
        imodintro
        have hz' : z.val = int_ty.bringInBounds raw := by
          cases iop <;> simpa [raw, int_ty] using hz_val
        have hrel_v : CharonEvalScalarRel sc (.Integer ity) a_v (.Int (int_ty.bringInBounds raw)) (.Int int_ty) := by
          cases ity with
          | Unsigned u => exact ers_scalarValToCarrier?_rel h8 hsc_v ⟨rfl, congrArg _root_.MiniRust.Value.Int hz'.symm, rfl⟩
          | Signed i => exact ers_scalarValToCarrier?_rel h8 hsc_v ⟨rfl, congrArg _root_.MiniRust.Value.Int hz'.symm, rfl⟩
        have hrel_ov : CharonEvalScalarRel sc .Bool (cast sc.ctx.carrier_bool.symm (!int_ty.canRepresent raw))
            (.Bool (!int_ty.canRepresent raw)) .Bool := ⟨by simp, rfl⟩
        have hvv_ov : ⊢@{IProp GF}
            val_valid T pc.env (.Tuple [.Int (int_ty.bringInBounds raw), .Bool (!int_ty.canRepresent raw)]) tupTy := by
          conv => rhs; unfold val_valid tuple_fields_valid
          isplitr; · ipureintro; rfl
          isplitr
          · conv => rhs; unfold val_valid
            ipureintro
            exact ers_bringInBounds_canRepresent _
              (by cases ity with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide) _
          · conv => rhs; unfold tuple_fields_valid
            isplitr; · iapply ers_val_valid_bool
            · conv => rhs; unfold tuple_fields_valid
              itrivial
        ihave #Hvv := hvv_ov
        irevert Hsim₂; simp only [List.cons_append, List.nil_append]; iintro Hsim₂
        ihave Hsim_out := hrwf.checkedBinaryOut_repack_p2 fr Ω₂ env₂ v_l mv_l ty_l v_r mv_r ty_r
          ity σ_v σ_ov a_v (cast sc.ctx.carrier_bool.symm (!int_ty.canRepresent raw))
          (int_ty.bringInBounds raw) (!int_ty.canRepresent raw) tupTy
          hstab hdestTy hdestCompat hnl_l hnb_l hnl_r hnb_r hfr_v hfr_ov hne hrel_v hrel_ov hwith $$ Hsim₂ Hvv
        let env_fin := (env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool)
          (cast sc.ctx.carrier_bool.symm (!int_ty.canRepresent raw))
        let a_fin : sc.ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool]) :=
          cast heqProd.symm (a_v, cast sc.ctx.carrier_bool.symm (!int_ty.canRepresent raw))
        have hagr_tot : SymEnvValsAgreeSymOn Ω₂ env_exec env_fin := by
          have hsub₁₂ := evalOperandRange_allSyms_allLoans_sub_pushed hrhs []
          have hsub_base := pushPendingAnons_allSyms_allLoans_sub_base Ω₂ [v_l]
          have h02 := SymEnvValsAgreeSymOn_trans_sub
            (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁)
            (SymEnvValsAgreeSymOn_mono_state (SymEnvValsAgreeSymOn_of_agreeOn hagr₁₂) hsub_base.1)
            hsub₁₂.1
          have h23 := SymEnvValsAgreeSymOn_insertVal_fresh env₂ _ a_v hfr_v
          have h34 := SymEnvValsAgreeSymOn_insertVal_fresh
            (env₂.insertVal σ_v (.scalar (.Integer ity)) a_v) _
            (cast sc.ctx.carrier_bool.symm (!int_ty.canRepresent raw)) hfr_ov
          exact SymEnvValsAgreeSymOn_trans_sub h02
            (SymEnvValsAgreeSymOn_trans_sub h23 h34 (fun _ h => h)) (fun _ h => h)
        cases iop <;>
        ( dsimp only [int_ty, raw]
          iapply Hk' $$ %_ %_ %(.Tuple [.Int ((_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).bringInBounds _), .Bool !(_root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity).canRepresent _]) %tupTy
            [] Hψ Hsim_out Hvv
          ipureintro; exact ⟨hagr_tot, hs₁_out⟩ )
  have unpackChk : ∀ (iop : IntBinOpWithOverflow),
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.BinaryOp binop lhsOp rhsOp).erase) destTy.erase mRval →
      checkBinOpKind false binop (.IntWithOverflow iop) = true →
      ∃ mL mR, mRval = .BinOp (.IntWithOverflow iop) mL mR ∧
        checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
        checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := fun iop hrv' hk => by
    dsimp only [RvalueLowers, checkRvalueLowers] at hrv'
    rcases hchk with rfl | rfl | rfl <;> cases iop <;> simp [checkBinOpKind] at hk <;>
      cases mRval with
      | BinOp pop mL mR =>
        cases pop <;> simp [checkBinOpKind] at hrv' <;>
          rename_i iop' <;>
          cases iop' <;> simp [checkBinOpKind] at hrv' <;>
          exact ⟨mL, mR, rfl, hrv'.2.1, hrv'.2.2⟩
      | _ => simp at hrv'
  rcases hchk with rfl | rfl | rfl
  · exact runChecked .Add (unpackChk .Add hrv rfl) (Or.inl ⟨rfl, rfl⟩)
  · exact runChecked .Sub (unpackChk .Sub hrv rfl) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact runChecked .Mul (unpackChk .Mul hrv rfl) (Or.inr (Or.inr ⟨rfl, rfl⟩))

end CoreScalarRvalSound

/-! ## Section 3: Aggregate `[s₀, s₁)` `EvalRvalRange` Soundness (`Tuple`, `Struct`, `Enum`, `Array`) -/

section AggregateRvalSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

private theorem ers_val_valid_tuple_unfold {GF : BundledGFunctors} {T : Type} [Target T] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fs : List (Offset × _root_.MiniRust.Ty))
    (head : TupleHeadLayout) (mvs' : List MrValue) :
    val_valid (GF := GF) T env (.Tuple mvs') (.Tuple fs head none) ⊢@{IProp GF}
      iprop(⌜SpecList.len mvs' = SpecList.len fs⌝ ∗ tuple_fields_valid T env mvs' fs) := by
  unfold val_valid; exact .rfl

private theorem ers_val_valid_tuple_fold {GF : BundledGFunctors} {T : Type} [Target T] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (f : Offset × _root_.MiniRust.Ty)
    (fs : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (mv : MrValue) (mvs' : List MrValue) (ty₀ : _root_.MiniRust.Ty)
    (hft : f.2 = ty₀)
    (hlen : SpecList.len (mv :: mvs') = SpecList.len (f :: fs)) :
    val_valid (GF := GF) T env mv ty₀ ∗ tuple_fields_valid T env mvs' fs ⊢@{IProp GF}
      val_valid (GF := GF) T env (.Tuple (mv :: mvs')) (.Tuple (f :: fs) head none) := by
  rcases f with ⟨off, ty_f⟩
  dsimp only at hft
  subst hft
  conv => rhs; unfold val_valid tuple_fields_valid
  iintro ⟨Hv, Htf⟩
  isplitr; · ipureintro; exact hlen
  isplitl [Hv]; · iexact Hv
  iexact Htf

private theorem ers_val_valid_array_unfold {GF : BundledGFunctors} {T : Type} [Target T] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (elemMr : _root_.MiniRust.Ty) (n' : Nat) (mvs' : List MrValue) :
    val_valid (GF := GF) T env (.Tuple mvs') (.Array elemMr (Int.ofNat n')) ⊢@{IProp GF}
      iprop(⌜SpecList.len mvs' = Int.ofNat n'⌝ ∗ array_elems_valid T env elemMr mvs') := by
  unfold val_valid; exact .rfl

private theorem ers_val_valid_array_fold {GF : BundledGFunctors} {T : Type} [Target T] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (elemMr : _root_.MiniRust.Ty) (n' : Nat)
    (mv : MrValue) (mvs' : List MrValue) (ty₀ : _root_.MiniRust.Ty)
    (hty0 : elemMr = ty₀)
    (hlen : SpecList.len (mv :: mvs') = Int.ofNat (n' + 1)) :
    val_valid (GF := GF) T env mv ty₀ ∗ array_elems_valid T env elemMr mvs' ⊢@{IProp GF}
      val_valid (GF := GF) T env (.Tuple (mv :: mvs')) (.Array elemMr (Int.ofNat (n' + 1))) := by
  rw [hty0]
  conv => rhs; unfold val_valid array_elems_valid
  iintro ⟨Hv, Ha⟩
  isplitr; · ipureintro; exact hlen
  isplitl [Hv]; · iexact Hv
  iexact Ha

theorem ers_val_valid_tuple_of_bigSepL2 (env : GlobalEnv (BasicMem T))
    (fields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (mvs : List MrValue) (mvs_tys : List _root_.MiniRust.Ty)
    (hlen_f : fields.length = mvs.length)
    (hmatch : ∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) (ty_mr : _root_.MiniRust.Ty), fields[k]? = some f → mvs_tys[k]? = some ty_mr → f.2 = ty_mr) :
    ([∗list] mv; ty_mr ∈ mvs; mvs_tys, val_valid T env mv ty_mr) ⊢@{IProp GF}
      val_valid T env (.Tuple mvs) (.Tuple fields head none) := by
  induction fields generalizing mvs mvs_tys with
  | nil =>
    cases mvs with
    | cons _ _ => simp at hlen_f
    | nil =>
      cases mvs_tys with
      | cons _ _ => iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
      | nil => iintro _; unfold val_valid tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  | cons f fs ih =>
    cases mvs with
    | nil => simp at hlen_f
    | cons mv mvs' =>
      cases mvs_tys with
      | nil => iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
      | cons ty₀ tys' =>
        iintro H
        icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨Hv, Hvs⟩
        have hft : f.2 = ty₀ := hmatch 0 f ty₀ rfl rfl
        ihave Hrest := ih mvs' tys' (by simpa using hlen_f) (fun k => hmatch (k + 1)) $$ Hvs
        ihave Hrest' := ers_val_valid_tuple_unfold env fs head mvs' $$ Hrest
        icases Hrest' with ⟨%hlen_sl, Htf⟩
        iapply (ers_val_valid_tuple_fold env f fs head mv mvs' ty₀ hft (by simpa [SpecList.len] using hlen_sl))
        isplitl [Hv]; · iexact Hv
        iexact Htf

theorem ers_val_valid_array_of_bigSepL2 (env : GlobalEnv (BasicMem T))
    (elemMr : _root_.MiniRust.Ty) (n : Nat) (mvs : List MrValue) (mvs_tys : List _root_.MiniRust.Ty)
    (hlen_m : mvs.length = n)
    (hmatch : ∀ ty_mr ∈ mvs_tys, elemMr = ty_mr) :
    ([∗list] mv; ty_mr ∈ mvs; mvs_tys, val_valid T env mv ty_mr) ⊢@{IProp GF}
      val_valid T env (.Tuple mvs) (.Array elemMr (Int.ofNat n)) := by
  induction mvs generalizing n mvs_tys with
  | nil =>
    cases n with
    | succ _ => simp at hlen_m
    | zero =>
      cases mvs_tys with
      | cons _ _ => iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
      | nil => iintro _; unfold val_valid array_elems_valid; ipureintro; exact ⟨rfl, trivial⟩
  | cons mv mvs' ih =>
    cases n with
    | zero => simp at hlen_m
    | succ n' =>
      cases mvs_tys with
      | nil => iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
      | cons ty₀ tys' =>
        iintro H
        icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨Hv, Hvs⟩
        have hty0 : elemMr = ty₀ := hmatch ty₀ (.head _)
        ihave Hrest := ih n' tys' (by simpa using hlen_m) (fun t ht => hmatch t (.tail _ ht)) $$ Hvs
        ihave Hrest' := ers_val_valid_array_unfold env elemMr n' mvs' $$ Hrest
        icases Hrest' with ⟨%hlen_sl, Ha⟩
        iapply (ers_val_valid_array_fold env elemMr n' mv mvs' ty₀ hty0 (by simp [SpecList.len] at hlen_sl ⊢; omega))
        isplitl [Hv]; · iexact Hv
        iexact Ha

theorem ers_evalOperandsRange_pure_extra_zst
    {sc : CharonStateCtx T GF Eff pc krate fd} :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {ops : List MiniRust.LLBC.Reg.Operand}
      {vs : List SymVal} {τs : List SymTy}
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))},
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs τs Ω' it_ops →
      vs.length = ops.length ∧ τs.length = ops.length
  | _, _, _, _, [], [], [], _, .nil _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, [_], [_], [_], _, .single _ _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, _ :: _ :: _, _ :: _ :: _, _ :: _ :: _, _, .cons _ hrest _ _ =>
    let ih := ers_evalOperandsRange_pure_extra_zst hrest
    ⟨by simp [ih.1], by simp [ih.2]⟩

private theorem ers_evalOperandsRange_allSyms_sub
    {sc : CharonStateCtx T GF Eff pc krate fd} :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {ops : List MiniRust.LLBC.Reg.Operand}
      {vs : List SymVal} {τs : List SymTy}
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))},
      EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs τs Ω' it_ops →
      ∀ σ ∈ Ω'.allSyms, σ ∈ Ω.allSyms
  | _, _, _, _, [], [], [], _, .nil _ _ => fun _ h => h
  | _, _, _, _, [_], [_], [_], _, .single hop _ _ => (evalOperandRange_allSyms_allLoans_sub_pushed hop []).1
  | _, _, _, _, _ :: _ :: _, _ :: _ :: _, _ :: _ :: _, _, .cons hop₁ hrest _ _ =>
    let h1 := (evalOperandRange_allSyms_allLoans_sub_pushed hop₁ []).1
    let ih := ers_evalOperandsRange_allSyms_sub hrest
    fun σ h => h1 σ (ih σ h)

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.aggregateTuple`. -/
theorem evalRval_aggregateTuple_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {tref : TypeDeclRef} {ops : List MiniRust.LLBC.Reg.Operand}
    {vs : List SymVal} {τs : List SymTy}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (htup : ∃ ar, tref.builtin = some (.Tuple ar))
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs τs Ω' it_ops)
    (heq : sc.ctx.carrier (.tuple τs) = rightProdType (τs.map sc.ctx.carrier))
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) ops) destTy = true)
    (hagg : RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize
      (.Aggregate (.Adt tref none none) ops) destTy)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref none none) ops).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.tuple τs))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.tuple τs)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env', tup) ← it_ops env_exec; pure (env', cast heq.symm tup)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.tuple vs]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' [(.tuple vs, .tuple τs, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀ (EvalRvalRange.aggregateTuple htup hops heq)
  have hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true :=
    checkOperandListAstWf_to_fd ((Bool.and_eq_true _ _).mp hrvWf).1
  have htb : tref.builtin.isSome = true := by obtain ⟨ar, har⟩ := htup; simp [har]
  have hnorm := hagg.2 htb
  have hrv_orig := hrv
  dsimp only [RvalueLowers, checkRvalueLowers, MiniRust.LLBC.Reg.Rvalue.erase,
    MiniRust.LLBC.Reg.AggregateKind.erase] at hrv
  simp only [show (tref.erase).builtin = tref.builtin from rfl, hnorm.1, hnorm.2.1, hnorm.2.2] at hrv
  cases mRval with | Tuple vals tyId => ?_ | _ => simp at hrv
  by_cases hty : checkTyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId = true
  · have hops_l : checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) vals = true := by
      simpa [hty] using hrv
    iintro Hsim Hwp Hk; irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    irevert Hsim Hwp Hk
    refine ers_pack3 (lval_valueInst_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi _ _ ?_)
    · intro mElems mTy hres hvs; iintro ⟨Hsim', Hwp', Hk'⟩
      obtain ⟨fields, head, uf, rfl, hlen_f⟩ := hagg.1 hnorm tyId mTy hty hres
      ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
      iapply (evalOperandsRange_pending_sound hrwf.base hstab fr th hth [] env_exec hs₀ hops hops_ast hops_l hvs _
        (fun (e, t) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (e, cast heq.symm t)) Ψ)) $$ HsimP Hwp'
      iintro %env_out %tup_out %triples %⟨hmap_v, hmap_τ, hlen_t, hagr, _⟩ Hcont Hsim_triples #Hvv_list
      irevert Hsim_triples; simp only [List.nil_append]; iintro Hsim_triples
      icases hrwf.pendingEntry_operandTy_resolves hops hops_l hvs hty hres hdestTy
        (Or.inl ⟨rfl, fields, head, uf, rfl⟩) hmap_v hmap_τ hlen_t $$ Hsim_triples with
        ⟨⟨%huf_none, %hmatch_tup, _⟩, Hsim_triples⟩
      have rfl : uf = none := huf_none fields head uf (Or.inl ⟨rfl, rfl⟩)
      subst rfl
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen_f
      have hmatch_k : ∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) (ty_mr : _root_.MiniRust.Ty),
          fields[k]? = some f → (triples.map (fun e => e.2.2.2))[k]? = some ty_mr → f.2 = ty_mr :=
        hmatch_tup fields head (Or.inl ⟨rfl, rfl⟩)
      let mvs_out := triples.map (fun (e : PendingEntry T) => e.2.2.1)
      ihave #Hvv := ers_val_valid_tuple_of_bigSepL2 pc.env fields head
        mvs_out (triples.map (fun e => e.2.2.2))
        (by simp [mvs_out, hlen_f, hlen_t]) hmatch_k $$ Hvv_list
      ihave Hsim_out := hrwf.aggregateTupleLike_repack_p2 fr Ω' env_out triples vs (.tuple τs) tyId
        (.Tuple fields head none) hstab hops hrv_orig hty hdestTy hmap_v hmap_τ hres (Or.inl ⟨rfl, htup⟩)
        $$ Hsim_triples Hvv
      irevert Hcont; rw [wpWith_pure]; iintro Hψ
      imod Hψ; imodintro
      iapply Hk' $$ %env_out %(cast heq.symm tup_out) %(.Tuple mvs_out) %(.Tuple fields head none)
        [] Hψ Hsim_out Hvv
      ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_out⟩
  · simp [hty] at hrv

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.aggregateStruct` (covering both `.Tuple`
    structs and single-field `NonNull`/`Box`/`DynMetadata` `.Transmute` structs). -/
theorem evalRval_aggregateStruct_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {tref : TypeDeclRef} {ops : List MiniRust.LLBC.Reg.Operand}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {fieldTys : List SymTy} {vs : List SymVal}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (fieldTys.map sc.ctx.carrier))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hbuiltin : tref.builtin = none) (hnotOp : sc.opaqueAdts.contains tref.id = false)
    (hadtTy : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map
      (·.substRegion RegionVar.normalizeSig) = some (.adt tref.id rs ts cs trs))
    (hfields : structAdtFields? krate sc.opaqueAdts tref.id rs ts cs trs sc.ctx.aliasFuel =
      some (none, fieldTys))
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs fieldTys Ω' it_ops)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) ops) destTy = true)
    (hagg : RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize
      (.Aggregate (.Adt tref none none) ops) destTy)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref none none) ops).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt tref.id rs ts cs trs))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.adt tref.id rs ts cs trs)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env', tup) ← it_ops env_exec
            match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs fieldTys tup with
            | some a => pure (env', a)
            | none => Aeneas.ITree.ub "packStruct failed") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.tuple vs]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.tuple vs, .adt tref.id rs ts cs trs, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.aggregateStruct hbuiltin hnotOp hadtTy hfields hops)
  have hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true :=
    checkOperandListAstWf_to_fd ((Bool.and_eq_true _ _).mp hrvWf).1
  by_cases hnorm : isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
      isDynMetadataTy ctx.krate destTy.erase = false
  · have hrv' : _ := hrv
    dsimp only [RvalueLowers, checkRvalueLowers, MiniRust.LLBC.Reg.Rvalue.erase,
      MiniRust.LLBC.Reg.AggregateKind.erase] at hrv'
    simp only [hnorm.1, hnorm.2.1, hnorm.2.2] at hrv'
    cases mRval with | Tuple vals tyId => ?_ | _ => simp at hrv'
    by_cases hty : checkTyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId = true
    · have hops_l : checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) vals = true := by
        simpa [hty] using hrv'
      iintro Hsim Hwp Hk
      icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
      irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
      iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      irevert Hsim Hwp Hk
      refine ers_pack3 (lval_valueInst_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        th hvi _ _ ?_)
      · intro mElems mTy hres hvs; iintro ⟨Hsim', Hwp', Hk'⟩
        obtain ⟨fields, head, uf, rfl, hlen_f⟩ := hagg.1 hnorm tyId mTy hty hres
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
        iapply (evalOperandsRange_pending_sound hrwf.base hstab fr th hth [] env_exec hs₀ hops hops_ast hops_l hvs _
          (fun (e, t) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs fieldTys t with
             | some a => pure (e, a)
             | none => Aeneas.ITree.ub "packStruct failed") Ψ)) $$ HsimP Hwp'
        iintro %env_out %tup_out %triples %⟨hmap_v, hmap_τ, hlen_t, hagr, _⟩ Hcont Hsim_triples #Hvv_list
        irevert Hsim_triples; simp only [List.nil_append]; iintro Hsim_triples
        icases hrwf.pendingEntry_operandTy_resolves hops hops_l hvs hty hres hdestTy
          (Or.inr (Or.inl ⟨tref.id, rs, ts, cs, trs, rfl, hfields, fields, head, uf, rfl⟩))
          hmap_v hmap_τ hlen_t $$ Hsim_triples with
          ⟨⟨%huf_none, %hmatch_str, _⟩, Hsim_triples⟩
        have rfl : uf = none := huf_none fields head uf
          (Or.inr ⟨tref.id, rs, ts, cs, trs, rfl, hfields, rfl⟩)
        subst rfl
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen_f
        have hmatch_k : ∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) (ty_mr : _root_.MiniRust.Ty),
            fields[k]? = some f → (triples.map (fun e => e.2.2.2))[k]? = some ty_mr → f.2 = ty_mr :=
          hmatch_str fields head (Or.inr (Or.inl ⟨tref.id, rs, ts, cs, trs, rfl, hfields, rfl⟩))
        let mvs_out := triples.map (fun (e : PendingEntry T) => e.2.2.1)
        ihave #Hvv := ers_val_valid_tuple_of_bigSepL2 pc.env fields head
          mvs_out (triples.map (fun e => e.2.2.2))
          (by simp [mvs_out, hlen_f, hlen_t]) hmatch_k $$ Hvv_list
        ihave Hsim_out := hrwf.aggregateTupleLike_repack_p2 fr Ω' env_out triples vs
          (.adt tref.id rs ts cs trs) tyId (.Tuple fields head none) hstab hops hrv hty hdestTy hmap_v hmap_τ hres
          (Or.inr ⟨rs, ts, cs, trs, rfl, hbuiltin, hnotOp, hadtTy, hfields⟩) $$ Hsim_triples Hvv
        cases hpk : sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs fieldTys tup_out with
        | none =>
          iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "packStruct failed"); iexact Hcont
        | some a_out =>
          irevert Hcont; rw [wpWith_pure]; iintro Hψ
          imod Hψ; imodintro
          iapply Hk' $$ %env_out %a_out %(.Tuple mvs_out) %(.Tuple fields head none)
            [] Hψ Hsim_out Hvv
          ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_out⟩
    · simp [hty] at hrv'
  · -- Transmute struct (`NonNull<T>`, lowered 2-field `Box<T, Global>`, or `DynMetadata<T>`):
    have hunpack : ∃ o ops_tl tyId mOp,
        ops = o :: ops_tl ∧
        mRval = .UnOp (.Cast (.Transmute tyId)) mOp ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId ∧
        OperandLowers ctx.krate ctx.ptrSize pc.bundle o.erase mOp := by
      have hrv' : _ := hrv
      dsimp only [RvalueLowers, checkRvalueLowers, MiniRust.LLBC.Reg.Rvalue.erase,
        MiniRust.LLBC.Reg.AggregateKind.erase] at hrv'
      by_cases hnn : isNonNullRef ctx.krate tref.erase = true
      · simp only [hnn, ↓reduceIte] at hrv'
        cases ops with | nil => simp at hrv' | cons o tl =>
          cases tl with | cons _ _ => simp at hrv' | nil =>
            cases mRval with
            | UnOp u mOp =>
              cases u with
              | Cast c =>
                cases c with
                | Transmute tyId =>
                  simp only [List.map, Bool.and_eq_true] at hrv'
                  exact ⟨o, [], tyId, mOp, rfl, rfl, hrv'.1, hrv'.2⟩
                | _ => simp at hrv'
              | _ => simp at hrv'
            | _ => simp at hrv'
      · have hnn_f : isNonNullRef ctx.krate tref.erase = false := Bool.eq_false_iff.mpr hnn
        have hor : (isLoweredBoxTy ctx.krate destTy.erase || isDynMetadataTy ctx.krate destTy.erase) = true := by
          cases hb : isLoweredBoxTy ctx.krate destTy.erase <;> cases hd : isDynMetadataTy ctx.krate destTy.erase <;> simp_all
        simp only [hnn_f, Bool.false_eq_true, ↓reduceIte, hor] at hrv'
        cases ops with | nil => simp at hrv' | cons o tl =>
          cases mRval with
          | UnOp u mOp =>
            cases u with
            | Cast c =>
              cases c with
              | Transmute tyId =>
                simp only [List.map, Bool.and_eq_true] at hrv'
                exact ⟨o, tl, tyId, mOp, rfl, rfl, hrv'.1, hrv'.2⟩
              | _ => simp at hrv'
            | _ => simp at hrv'
          | _ => simp at hrv'
    obtain ⟨o, ops_tl, tyId, mOp, rfl, rfl, hty, hop_l⟩ := hunpack
    have ho_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel o = true :=
      ((Bool.and_eq_true _ _).mp hops_ast).1
    obtain ⟨mOperand, targetTy, hres_t, hv_op, _⟩ := ers_valueInst_transmute_inv hvi
    iintro Hsim Hwp Hk
    icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
    irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
    iapply (ers_LValWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    irevert Hsim Hwp Hk
    refine ers_pack3 (lval_valueInst_unOp_cast_transmute ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi hres_t _ _ ?_)
    · intro mOp' hv_op'; iintro ⟨Hsim', Hwp', Hk'⟩
      cases hops with
      | single hop₀ hreg hcar =>
        rename_i v₀ τ_op τ₀ it₀
        have runSingle : ∀ (g_cast : sc.ctx.carrier τ_op → sc.ctx.carrier τ₀),
            ⊢@{IProp GF}
              (CharonSimInvPending sc ci TermPost extPin fr Ω [] env_exec extHook -∗
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it₀ env_exec)
                (fun r => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                  (pure (r.1, g_cast r.2))
                  (fun r2 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                    (match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs [τ₀] r2.2 with
                     | some a_out => pure (r2.1, a_out)
                     | none => Aeneas.ITree.ub "packStruct failed") Ψ)) -∗
              (∀ env_out a_out mv ty_mr,
                ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
                  (pushPendingAnons Ω' [.tuple [v₀]]).freshSym ≤ s₁⌝ -∗
                Ψ (env_out, a_out) -∗
                CharonSimInvPending sc ci TermPost extPin fr Ω'
                  [(.tuple [v₀], .adt tref.id rs ts cs trs, mv, ty_mr)] env_out extHook -∗
                val_valid T pc.env mv ty_mr -∗ Φ mv ty_mr) -∗
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                ⊤ ci.entryMask ci.entryMask th mOp'
                fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val D,
                  ⌜_root_.MiniRust.Ty.layout T old_ty = .ret (.Sized sz oldAl) ∧
                    _root_.MiniRust.Ty.layout T targetTy = .ret (.Sized sz newAl) ∧
                    _root_.MiniRust.Ty.encode T old_ty v = .ret bytes ∧
                    OptionT.run (_root_.MiniRust.Ty.decode T targetTy bytes) = .ret (some raw_val) ∧
                    (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
                      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
                  val_valid T pc.env raw_val targetTy ∗ D ∗
                  (val_valid T pc.env raw_val targetTy ∗ D -∗ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ raw_val targetTy)))) := by
          intro g_cast
          iintro HsimP_in Hwp_in Hk_in
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop₀ ho_ast hop_l hv_op')
            $$ HsimP_in Hwp_in
          iintro %env_out %a₀' %mv₀ %oldTy %⟨hagr, _, _⟩ Hcont Hsim₁ #_
          irevert Hsim₁; simp only [List.nil_append]; iintro Hsim₁
          icases hrwf.aggregateTransmuteStruct_prepare_p2 fr env_out tref rs ts cs trs
            v₀ mv₀ oldTy targetTy destTy tyId hstab hbuiltin hnotOp hrvWf hnorm hop₀ hop_l hrv hty hres_t
            hadtTy hdestTy hfields $$ Hsim₁ with
            ⟨%oldAl, %newAl, %sz, %bytes, %raw_val, %D, %htrans, #Hvv_t, HD, Hrestore⟩
          iexists oldAl, newAl, sz, bytes, raw_val, D
          isplitr; · ipureintro; exact htrans
          isplitr; · iexact Hvv_t
          isplitl [HD]; · iexact HD
          iintro ⟨#Hvv_t', HD'⟩
          ihave Hsim_p := Hrestore $$ HD'
          ihave Hsim_out := hrwf.aggregateTransmuteStruct_repack_p2 fr Ω' env_out tref rs ts cs trs
            v₀ [] [] mv₀ oldTy targetTy destTy tyId raw_val hstab hbuiltin hnotOp hrvWf hnorm hop_l hrv hty hres_t
            hadtTy hdestTy hfields rfl rfl rfl $$ Hsim_p Hvv_t'
          iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask _)
          irevert Hcont; rw [wpWith_pure]; iintro Hcont; imod Hcont
          cases hpk : sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs [τ₀] (g_cast a₀') with
          | none =>
            iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "packStruct failed"); iexact Hcont
          | some a_out =>
            irevert Hcont; rw [wpWith_pure]; iintro Hψ
            imod Hψ; imodintro
            iapply Hk_in $$ %env_out %a_out %raw_val %targetTy [] Hψ Hsim_out Hvv_t'
            ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_out⟩
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
        by_cases heq_ty : τ_op = τ₀
        · subst heq_ty
          irevert Hwp'; rw [dif_pos rfl]; dsimp only [rightProdType, List.map]
          have hwrap_s :
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it₀ env_exec)
                (fun r => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                  (match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs [τ_op] r.2 with
                   | some a => pure (r.1, a)
                   | none => Aeneas.ITree.ub "packStruct failed") Ψ) ⊢@{IProp GF}
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it₀ env_exec)
                (fun r => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (r.1, id r.2))
                  (fun r2 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                    (match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs [τ_op] r2.2 with
                     | some a_out => pure (r2.1, a_out)
                     | none => Aeneas.ITree.ub "packStruct failed") Ψ)) :=
            wpWith_mono fun r => by rw [wpWith_pure]; dsimp only [id]; iintro H; imodintro; iexact H
          iintro Hwp'; ihave Hwp' := hwrap_s $$ Hwp'
          iapply (runSingle id) $$ HsimP Hwp' Hk'
        · irevert Hwp'; rw [dif_neg heq_ty]; dsimp only [rightProdType, List.map]; rw [wpWith_bind_eq]; iintro Hwp'
          iapply (runSingle (cast hcar)) $$ HsimP Hwp' Hk'
      | cons hop₀ hrest hreg hcar =>
        rename_i s_mid Ω_mid o₁ ops_rest v₀ v₁ vs_rest τ_op τ₀ τ₁ τs_rest it₀ it_rest
        have hlen_tl := ers_evalOperandsRange_pure_extra_zst hrest
        have runCons : ∀ (g_cast : sc.ctx.carrier τ_op → sc.ctx.carrier τ₀),
            ⊢@{IProp GF}
              (CharonSimInvPending sc ci TermPost extPin fr Ω [] env_exec extHook -∗
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it₀ env_exec)
                (fun r => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (r.1, g_cast r.2))
                  (fun r1 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rest r1.1)
                    (fun r2 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (r2.1, (r1.2, r2.2)))
                      (fun r3 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                        (match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs (τ₀ :: τ₁ :: τs_rest) r3.2 with
                         | some a => pure (r3.1, a)
                         | none => Aeneas.ITree.ub "packStruct failed") Ψ)))) -∗
              (∀ env_out a_out mv ty_mr,
                ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
                  (pushPendingAnons Ω' [.tuple (v₀ :: v₁ :: vs_rest)]).freshSym ≤ s₁⌝ -∗
                Ψ (env_out, a_out) -∗
                CharonSimInvPending sc ci TermPost extPin fr Ω'
                  [(.tuple (v₀ :: v₁ :: vs_rest), .adt tref.id rs ts cs trs, mv, ty_mr)] env_out extHook -∗
                val_valid T pc.env mv ty_mr -∗ Φ mv ty_mr) -∗
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                ⊤ ci.entryMask ci.entryMask th mOp'
                fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val D,
                  ⌜_root_.MiniRust.Ty.layout T old_ty = .ret (.Sized sz oldAl) ∧
                    _root_.MiniRust.Ty.layout T targetTy = .ret (.Sized sz newAl) ∧
                    _root_.MiniRust.Ty.encode T old_ty v = .ret bytes ∧
                    OptionT.run (_root_.MiniRust.Ty.decode T targetTy bytes) = .ret (some raw_val) ∧
                    (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
                      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
                  val_valid T pc.env raw_val targetTy ∗ D ∗
                  (val_valid T pc.env raw_val targetTy ∗ D -∗ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ raw_val targetTy)))) := by
          intro g_cast
          iintro HsimP_in Hwp_in Hk_in
          iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop₀ ho_ast hop_l hv_op')
            $$ HsimP_in Hwp_in
          iintro %env₁ %a₀' %mv₀ %oldTy %⟨hagr₀₁, hs_m, _⟩ Hwp_rest Hsim₁ #_
          irevert Hsim₁ Hwp_rest; simp only [List.nil_append]; rw [wpWith_pure]; dsimp only; iintro Hsim₁ Hwp_rest
          icases hrwf.aggregateTransmuteStruct_prepare_p2 fr env₁ tref rs ts cs trs
            v₀ mv₀ oldTy targetTy destTy tyId hstab hbuiltin hnotOp hrvWf hnorm hop₀ hop_l hrv hty hres_t
            hadtTy hdestTy hfields $$ Hsim₁ with
            ⟨%oldAl, %newAl, %sz, %bytes, %raw_val, %D, %htrans, #Hvv_t, HD, Hrestore⟩
          let D_wrap : IProp GF := iprop(D ∗ (D -∗
              CharonSimInvPending sc ci TermPost extPin fr Ω_mid [(v₀, τ_op, mv₀, oldTy)] env₁ extHook) ∗
            |={⊤}=> wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rest env₁)
              (fun r2 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (r2.1, (g_cast a₀', r2.2)))
                (fun r3 => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                  (match sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs (τ₀ :: τ₁ :: τs_rest) r3.2 with
                   | some a => pure (r3.1, a)
                   | none => Aeneas.ITree.ub "packStruct failed") Ψ)))
          have hwrap : D_wrap ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_wrap }} := by
            dsimp only [D_wrap]
            iintro ⟨HD_in, Hrest_in⟩
            ihave Hw := htrans.2.2.2.2 $$ HD_in
            iapply wpi_wand $$ Hw
            iintro %u HD_in'; cases u; iframe HD_in' Hrest_in
          iexists oldAl, newAl, sz, bytes, raw_val, D_wrap
          isplitr; · ipureintro; exact ⟨htrans.1, htrans.2.1, htrans.2.2.1, htrans.2.2.2.1, hwrap⟩
          isplitr; · iexact Hvv_t
          isplitl [HD Hrestore Hwp_rest]
          · dsimp only [D_wrap]
            isplitl [HD]; · iexact HD
            isplitl [Hrestore]; · iexact Hrestore
            iexact Hwp_rest
          iintro ⟨#Hvv_t', HD', Hrestore', Hwp_rest'⟩
          ihave Hsim_mid := Hrestore' $$ HD'
          iapply (ers_fupd_lupd1 ctx.κ ci.γt ci.γf)
          imod Hwp_rest'
          imodintro
          ihave Htail := hrwf.evalZstTailOps_lupd_p2 fr env₁ mv₀ oldTy _
            hstab hbuiltin hnotOp hrvWf hnorm hadtTy hfields hop₀ hrv hs_m hrest
            $$ Hsim_mid Hwp_rest'
          iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Htail
          iintro ⟨%env_out, %tup_rest, %tail_triples, %⟨hagr_rest, htail_v, htail_τ, htail_len⟩, Hcont, Hsim_tail⟩
          ihave Hsim_out := hrwf.aggregateTransmuteStruct_repack_p2 fr Ω' env_out tref rs ts cs trs
            v₀ (v₁ :: vs_rest) tail_triples mv₀ oldTy targetTy destTy tyId raw_val
            hstab hbuiltin hnotOp hrvWf hnorm hop_l hrv hty hres_t hadtTy hdestTy hfields
            htail_v htail_τ (by simp [hlen_tl.1, hlen_tl.2]) $$ Hsim_tail Hvv_t'
          iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask _)
          irevert Hcont; rw [wpWith_pure]; iintro Hcont; imod Hcont
          have hagr_tot : SymEnvValsAgreeSymOn Ω' env_exec env_out :=
            SymEnvValsAgreeSymOn_trans_sub (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁) hagr_rest
              (ers_evalOperandsRange_allSyms_sub hrest)
          cases hpk : sc.ctx.adtCodec.packStruct? tref.id rs ts cs trs (τ₀ :: τ₁ :: τs_rest) (g_cast a₀', tup_rest) with
          | none =>
            iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "packStruct failed"); iexact Hcont
          | some a_out =>
            irevert Hcont; rw [wpWith_pure]; iintro Hψ
            imod Hψ; imodintro
            iapply Hk_in $$ %env_out %a_out %raw_val %targetTy [] Hψ Hsim_out Hvv_t'
            ipureintro; exact ⟨hagr_tot, hs₁_out⟩
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
        by_cases heq_ty : τ_op = τ₀
        · subst heq_ty
          irevert Hwp'; simp only [↓reduceDIte]; dsimp only [rightProdType, List.map]; rw [wpWith_bind_eq]
          iintro Hwp'
          iapply (runCons id) $$ [HsimP] [Hwp'] [Hk']
          · iexact HsimP
          · iapply (wpWith_mono fun r => _) $$ Hwp'
            intro r; rw [wpWith_pure]; dsimp only [id]; iintro H; imodintro
            irevert H; rw [wpWith_bind_eq]; iintro H
            iapply (wpWith_mono fun r2 => _) $$ H
            intro r2; dsimp only [rightProdType, List.map]; iintro H2; iexact H2
          · iexact Hk'
        · irevert Hwp'; rw [dite_eq_right (fun h => absurd h heq_ty)]; dsimp only [rightProdType, List.map]; rw [wpWith_bind_eq, wpWith_bind_eq]
          iintro Hwp'
          iapply (runCons (cast hcar)) $$ [HsimP] [Hwp'] [Hk']
          · iexact HsimP
          · iapply (wpWith_mono fun r => _) $$ Hwp'
            intro r; iapply wpWith_mono
            intro r1
            rw [wpWith_bind_eq]; iintro H
            iapply (wpWith_mono fun r2 => _) $$ H
            intro r2; dsimp only [rightProdType, List.map]; iintro H2; iexact H2
          · iexact Hk'

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.aggregateEnum`. -/
theorem evalRval_aggregateEnum_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {tref : TypeDeclRef} {vid : VariantId} {ops : List MiniRust.LLBC.Reg.Operand}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vd : VariantDecl} {fieldTys : List SymTy} {vs : List SymVal}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (fieldTys.map sc.ctx.carrier))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hbuiltin : tref.builtin = none) (hnotOp : sc.opaqueAdts.contains tref.id = false)
    (hadtTy : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map
      (·.substRegion RegionVar.normalizeSig) = some (.adt tref.id rs ts cs trs))
    (hfields : enumAdtVariantFields? krate sc.opaqueAdts tref.id rs ts cs trs vid none sc.ctx.aliasFuel =
      some (vd, fieldTys))
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs fieldTys Ω' it_ops)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref (some vid) none) ops) destTy = true)
    (hagg : RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize
      (.Aggregate (.Adt tref (some vid) none) ops) destTy)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Adt tref (some vid) none) ops).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt tref.id rs ts cs trs))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.adt tref.id rs ts cs trs)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env', tup) ← it_ops env_exec
            match sc.ctx.adtCodec.packVariant? tref.id rs ts cs trs vid fieldTys tup with
            | some a => pure (env', a)
            | none => Aeneas.ITree.ub "packVariant failed") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.variant tref.id vid vd.discriminant.value vs]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.variant tref.id vid vd.discriminant.value vs, .adt tref.id rs ts cs trs, mv, ty_mr)]
          env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.aggregateEnum hbuiltin hnotOp hadtTy hfields hops)
  have hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true :=
    checkOperandListAstWf_to_fd ((Bool.and_eq_true _ _).mp hrvWf).1
  have hrv_orig := hrv
  dsimp only [RvalueLowers, checkRvalueLowers, MiniRust.LLBC.Reg.Rvalue.erase,
    MiniRust.LLBC.Reg.AggregateKind.erase] at hrv
  cases mRval with | Variant adtId mvid inner tyId2 => ?_ | _ => simp at hrv
  cases inner with | Tuple vals tyId1 => ?_ | _ => simp at hrv
  simp only [show (tref.erase).id = tref.id from rfl, Bool.and_eq_true, beq_iff_eq] at hrv
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hty⟩, hops_l⟩ := hrv
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  irevert Hsim Hwp Hk
  refine ers_pack3 (lval_valueInst_variantTuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    th hvi _ _ ?_)
  · intro mEnumTy variantTy disc mElems hres hdisc hex hvs; iintro ⟨Hsim', Hwp', Hk'⟩
    obtain ⟨variants, dt, d, sz, al, var, rfl, hvar, _⟩ := hex
    obtain ⟨fields, head, hvar_ty, hlen_f⟩ :=
      hagg tyId1 disc (.Enum variants dt d sz al) variants dt d sz al var hty hdisc hres rfl hvar
    ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
    iapply (evalOperandsRange_pending_sound hrwf.base hstab fr th hth [] env_exec hs₀ hops hops_ast hops_l hvs _
      (fun (e, t) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (match sc.ctx.adtCodec.packVariant? tref.id rs ts cs trs vid fieldTys t with
         | some a => pure (e, a)
         | none => Aeneas.ITree.ub "packVariant failed") Ψ)) $$ HsimP Hwp'
    iintro %env_out %tup_out %triples %⟨hmap_v, hmap_τ, hlen_t, hagr, _⟩ Hcont Hsim_triples #Hvv_list
    irevert Hsim_triples; simp only [List.nil_append]; iintro Hsim_triples
    icases hrwf.pendingEntry_operandTy_resolves hops hops_l hvs hty hres hdestTy
      (Or.inr (Or.inr (Or.inl ⟨tref.id, vid, vd, rs, ts, cs, trs, disc, variants, dt, d, sz, al, var, fields, head,
        rfl, hfields, rfl, hdisc, hvar, hvar_ty⟩)))
      hmap_v hmap_τ hlen_t $$ Hsim_triples with
      ⟨⟨_, %hmatch_enum, _⟩, Hsim_triples⟩
    have hmatch_k : ∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) (ty_mr : _root_.MiniRust.Ty),
        fields[k]? = some f → (triples.map (fun e => e.2.2.2))[k]? = some ty_mr → f.2 = ty_mr :=
      hmatch_enum fields head (Or.inr (Or.inr ⟨tref.id, vid, vd, rs, ts, cs, trs, disc, variants, dt, d, sz, al, var,
        rfl, hfields, rfl, hdisc, hvar, hvar_ty⟩))
    let mvs_out := triples.map (fun (e : PendingEntry T) => e.2.2.1)
    ihave #Hvv_tup := ers_val_valid_tuple_of_bigSepL2 pc.env fields head
      mvs_out (triples.map (fun e => e.2.2.2))
      (by simp [mvs_out, hlen_f, hlen_t]) hmatch_k $$ Hvv_list
    have hvv_enum : val_valid (GF := GF) T pc.env (.Tuple mvs_out) var.ty ⊢@{IProp GF}
        val_valid (GF := GF) T pc.env (.Variant disc (.Tuple mvs_out))
          (.Enum variants dt d sz al) := by
      rcases var with ⟨vty, tagger⟩; conv => rhs; unfold val_valid; dsimp only
      cases hvg : variants.get disc with
      | none => rw [hvar] at hvg; cases hvg
      | some var' => rw [hvar] at hvg; cases hvg; exact .rfl
    rw [hvar_ty] at hvv_enum
    ihave #Hvv := hvv_enum $$ Hvv_tup
    ihave Hsim_out := hrwf.aggregateEnum_repack_p2 vd fieldTys fr Ω' env_out triples vs tref vid rs ts cs trs
      tyId1 disc (.Enum variants dt d sz al) hstab hbuiltin hnotOp hadtTy hops hrv_orig hty
      hdestTy hmap_v hmap_τ hfields hres hdisc
      $$ Hsim_triples Hvv
    cases hpk : sc.ctx.adtCodec.packVariant? tref.id rs ts cs trs vid fieldTys tup_out with
    | none =>
      iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "packVariant failed"); iexact Hcont
    | some a_out =>
      irevert Hcont; rw [wpWith_pure]; iintro Hψ
      imod Hψ; imodintro
      iapply Hk' $$ %env_out %a_out %(.Variant disc (.Tuple mvs_out))
        %(.Enum variants dt d sz al) [] Hψ Hsim_out Hvv
      ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_out⟩

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.aggregateArray`. -/
theorem evalRval_aggregateArray_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {llbcElem : MiniRust.LLBC.Reg.Ty} {lenConst : MiniRust.LLBC.Reg.ConstExpr}
    {ops : List MiniRust.LLBC.Reg.Operand} {vs : List SymVal} {elemTy : SymTy} {len : Nat}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType ((List.replicate len elemTy).map sc.ctx.carrier))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hlen : ops.length = len)
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs
      (List.replicate len elemTy) Ω' it_ops)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Array llbcElem lenConst) ops) destTy = true)
    (hagg : RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize
      (.Aggregate (.Array llbcElem lenConst) ops) destTy)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Aggregate (.Array llbcElem lenConst) ops).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy len))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.array elemTy len)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env', tup) ← it_ops env_exec
            have heq : (List.replicate len elemTy).map sc.ctx.carrier =
              List.replicate len (sc.ctx.carrier elemTy) := List.map_replicate
            pure (env', cast (sc.ctx.carrier_array elemTy len).symm
              (listOfRightProdReplicate len (cast (congrArg rightProdType heq) tup)))) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.array elemTy vs]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.array elemTy vs, .array elemTy len, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (@EvalRvalRange.aggregateArray Eff krate sc.opaqueAdts fd sc.ctx sc.sglobSig s₀ s₁ Ω Ω'
      llbcElem lenConst ops vs elemTy len it_ops hlen hops)
  have hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true :=
    checkOperandListAstWf_to_fd ((Bool.and_eq_true _ _).mp hrvWf).1
  have hrv_orig := hrv
  dsimp only [RvalueLowers, checkRvalueLowers, MiniRust.LLBC.Reg.Rvalue.erase,
    MiniRust.LLBC.Reg.AggregateKind.erase] at hrv
  cases mRval with | Tuple vals tyId => ?_ | _ => simp at hrv
  simp only [Bool.and_eq_true] at hrv; obtain ⟨hty, hops_l⟩ := hrv
  iintro Hsim Hwp Hk; irevert Hwp; rw [wpWith_bind_eq]; iintro Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  irevert Hsim Hwp Hk
  refine ers_pack3 (lval_valueInst_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    th hvi _ _ ?_)
  · intro mElems mTy hres hvs; iintro ⟨Hsim', Hwp', Hk'⟩
    obtain ⟨elemMr, rfl⟩ := hagg tyId mTy hty hres
    ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
    iapply (evalOperandsRange_pending_sound hrwf.base hstab fr th hth [] env_exec hs₀ hops hops_ast hops_l hvs _
      (fun (e, t) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (pure (e, cast (sc.ctx.carrier_array elemTy len).symm
          (listOfRightProdReplicate len
            (cast (congrArg rightProdType (List.map_replicate (f := sc.ctx.carrier) (n := len) (a := elemTy))) t))))
        Ψ)) $$ HsimP Hwp'
    iintro %env_out %tup_out %triples %⟨hmap_v, hmap_τ, hlen_t, hagr, _⟩ Hcont Hsim_triples #Hvv_list
    irevert Hsim_triples; simp only [List.nil_append]; iintro Hsim_triples
    have hres_len : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat len)) :=
      hlen ▸ hres
    icases hrwf.pendingEntry_operandTy_resolves hops hops_l hvs hty hres_len hdestTy
      (Or.inr (Or.inr (Or.inr ⟨elemTy, len, elemMr, rfl, rfl, rfl⟩)))
      hmap_v (by simpa [hlen] using hmap_τ) hlen_t $$ Hsim_triples with
      ⟨⟨_, _, %hmatch_arr⟩, Hsim_triples⟩
    have hmatch_all : ∀ ty_mr ∈ triples.map (fun e => e.2.2.2), elemMr = ty_mr :=
      hmatch_arr elemTy len elemMr rfl rfl rfl
    have hvs_len : vs.length = len := (ers_evalOperandsRange_pure_extra_zst hops).1.trans hlen
    let mvs_out := triples.map (fun (e : PendingEntry T) => e.2.2.1)
    ihave #Hvv := ers_val_valid_array_of_bigSepL2 pc.env elemMr len
      mvs_out (triples.map (fun e => e.2.2.2))
      (by simp [mvs_out, hlen_t, hlen]) hmatch_all $$ Hvv_list
    ihave Hsim_out := hrwf.aggregateArray_repack_p2 elemTy len fr Ω' env_out triples vs tyId elemMr
      hstab hops hrv_orig hty hdestTy hmap_v hmap_τ hvs_len hres_len $$ Hsim_triples Hvv
    irevert Hcont; rw [wpWith_pure]; iintro Hψ
    imod Hψ; imodintro
    have hgoal_eq : Φ (.Tuple mvs_out) (.Array elemMr (Int.ofNat len)) =
        Φ (.Tuple mvs_out) (.Array elemMr (Int.ofNat ops.length)) := by rw [hlen]
    rw [← hgoal_eq]
    iapply Hk' $$ %env_out %(cast (sc.ctx.carrier_array elemTy len).symm
        (listOfRightProdReplicate len
          (cast (congrArg rightProdType (List.map_replicate (f := sc.ctx.carrier) (n := len) (a := elemTy))) tup_out)))
      %(.Tuple mvs_out) %(.Array elemMr (Int.ofNat len)) [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_out⟩

end AggregateRvalSound

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section Canaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} : True := by
  let _ := @evalRvalRange_freshSym_le Eff krate fd
  let _ := @evalRval_use_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_unaryScalar_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_binaryChecked_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_aggregateTuple_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_aggregateStruct_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_aggregateEnum_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_aggregateArray_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  trivial

private def canaryEmptyCrate : MiniRust.LLBC.Reg.Crate :=
  { crateName := "canary", targets := [], typeDecls := #[], funDecls := #[], globalDecls := #[],
    traitDecls := #[], traitImpls := #[] }

private def canaryU32Ty : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private def canaryArrU32Ty : MiniRust.LLBC.Reg.Ty :=
  .Array canaryU32Ty { kind := .Integer { ty := .Unsigned .Usize, value := 4 }, ty := .Scalar (.Integer (.Unsigned .Usize)) }
private def canaryLocal0 : MiniRust.LLBC.Reg.Place := { kind := .Local 0, ty := canaryU32Ty }

private def canaryFunDecl : MiniRust.LLBC.Reg.FunDecl :=
  { id := 0, itemMeta := { name := "canary", shortName := "canary", isLocal := true }, generics := {},
    signature := { inputs := [], output := canaryU32Ty },
    body := some {
      argCount := 0,
      locals := [
        { index := 0, ty := canaryU32Ty },
        { index := 2, ty := .Ref canaryU32Ty .erased .Mut },
        { index := 3, ty := .Ref canaryArrU32Ty .erased .Shared }
      ],
      body := { statements := [] } } }

private example :
    checkRvalAstWf canaryEmptyCrate canaryFunDecl 16
      (.BinaryOp (.Add .Wrap) (.Copy canaryLocal0)
        (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := canaryU32Ty }))
      canaryU32Ty = true := by cbv

private example :
    checkRvalAstWf canaryEmptyCrate canaryFunDecl 16 (.Ref canaryLocal0 .Shared) (.Ref canaryU32Ty .erased .Shared) = true := by cbv

private example :
    checkRvalAstWf canaryEmptyCrate canaryFunDecl 16
      (.Ref { kind := .Projection { kind := .Local 2, ty := .Ref canaryU32Ty .erased .Mut } .Deref, ty := canaryU32Ty } .Mut)
      (.Ref canaryU32Ty .erased .Mut) = true := by cbv

private example :
    checkRvalAstWf canaryEmptyCrate canaryFunDecl 16
      (.Repeat (.Copy canaryLocal0) canaryU32Ty
        { kind := .Integer { ty := .Unsigned .Usize, value := 4 }, ty := .Scalar (.Integer (.Unsigned .Usize)) })
      canaryArrU32Ty = true := by cbv

private example :
    checkRvalAstWf canaryEmptyCrate canaryFunDecl 16
      (.UnaryOp (.Cast (.Unsize (.Ref (.Slice canaryU32Ty) .erased .Shared) .Unknown []))
        (.Copy { kind := .Local 3, ty := .Ref canaryArrU32Ty .erased .Shared }))
      (.Ref (.Slice canaryU32Ty) .erased .Shared) = true := by cbv

private example :
    checkRvalAstWf canaryEmptyCrate canaryFunDecl 16
      (.BinaryOp (.Add .Wrap) (.Copy canaryLocal0)
        (.Const { kind := .Integer { ty := .Unsigned .U8, value := 1 }, ty := .Scalar .Bool }))
      canaryU32Ty = false := by cbv

end Canaries

end Aeneas.IrisWP
