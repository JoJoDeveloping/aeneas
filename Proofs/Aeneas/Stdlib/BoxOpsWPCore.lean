/-
  Core Layer-1 `ITree` Models & `wpWith`-Coupled MiniRust `LFnSpec` / `lfn_spec` Specs
  for `Box<T, Global>` (`Aeneas.Stdlib.BoxOpsWPCore`).

  Wave-4A module (`M67a`) matching `AENEAS_LLBC_PORT_PLAN.md` §3.4–3.6, §5.1 (`L598-606`),
  §5.2.4 (`L682-685`), and `R4-P1-3`, strictly isolated from `OwnVal*` / `OwnState*`:
  - **Section 1**: Layer-1 `ITree` models (`box_new_itree` with `R4-P1-3` ZST + `validBoxLayout`
      `TermE.term .Abort` guard, `box_deref_itree`, `box_deref_mut_itree`, `box_into_inner_itree`,
      `box_drop_itree`) and `wpWith` / `wp` rules.
  - **Section 2**: `NaPool γt (↑unsyncN)`-absorbing `lfn_spec` lifting combinators, `boxHiOwnVal`
      constructors/unpackers, and `&mut` non-null extraction helpers.
  - **Section 3**: `Box::new(x)` (`boxNewCoreSpec`, `boxNewExchangeMalloc_lfn_spec`,
      `boxNewAlloc_lfn_spec`) over `boxHiTyRelWithSem` / `boxHiTyRel` and `StaticGlobalEnv`
      4-cache promoted globals (`PromotedCache4`).
  - **Section 4**: Shallow `<Box<T, Global> as Drop>::drop(&mut self)` (`shallowBoxDropLiveSpec`,
      `shallowBoxDropCoreSpec`, `shallowBoxDropLive_lfn_spec`, `shallowBoxDropCore_lfn_spec`).
  - **Section 5**: Full `Box<T>` `drop_glue` (`boxDropGlueCoreSpec`, `boxDropGlueCore_pureDrop_lfn_spec`,
      `boxDropGlue_compose_step`).
  - **Section 6**: Layer-2 place-focus & give-back bridges (`box_deref_shr_bridge`,
      `box_deref_mut_give_back_bridge`, `box_into_inner_bridge`) over `boxHiTyRelWithSem`
      and `boxHiTyRel`.
  - **Section 7**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.Showcases.StdBoxAllocWP
import Proofs.LLBC.Showcases.StdBoxWP
import Proofs.LLBC.Showcases.GenericsAndContainersBoxShims

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.IrisWP
open _root_.Aeneas.ITree hiding box_new_itree

/-! ## Section 1: Layer-1 `Box<T, Global>` `ITree` Models & `wpWith` Specs (`R4-P1-3`) -/

section BoxITreeModels

/-- Valid Rust `Layout` predicate for `Box<T, Global>` allocation on 64-bit targets:
    `align` is a power of two (`2^k` for `k < 64`, `IsValidStdAlign`) and `size ≤ isize::MAX - (align - 1)`. -/
def validBoxLayout (lay : RustLayout) : Prop :=
  IsValidStdAlign (Int.ofNat lay.align) ∧
  lay.size ≤ (2 ^ 63 - 1) - (lay.align - 1)

theorem isValidStdAlign_iff_any_pow2 (n : Nat) :
    IsValidStdAlign (Int.ofNat n) ↔ (List.range 64).any (fun k => n == 2 ^ k) = true := by
  unfold IsValidStdAlign
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, hk, heq⟩
    refine ⟨k, hk, ?_⟩
    exact Int.ofNat.inj heq
  · rintro ⟨k, hk, heq⟩
    refine ⟨k, hk, ?_⟩
    exact congrArg Int.ofNat heq

instance instDecidableValidBoxLayout (lay : RustLayout) : Decidable (validBoxLayout lay) :=
  decidable_of_iff
    ((List.range 64).any (fun k => lay.align == 2 ^ k) = true ∧
      lay.size ≤ (2 ^ 63 - 1) - (lay.align - 1))
    ⟨fun ⟨h1, h2⟩ => ⟨(isValidStdAlign_iff_any_pow2 lay.align).mpr h1, h2⟩,
     fun ⟨h1, h2⟩ => ⟨(isValidStdAlign_iff_any_pow2 lay.align).mp h1, h2⟩⟩

/-- Computable check that `lay` is both non-ZST (`0 < lay.size`) and a valid `Box<T>` layout. -/
def validNonZstBoxLayout (lay : RustLayout) : Bool :=
  decide (0 < lay.size) && decide (validBoxLayout lay)

theorem validNonZstBoxLayout_iff (lay : RustLayout) :
    validNonZstBoxLayout lay = true ↔ lay.size ≠ 0 ∧ validBoxLayout lay := by
  unfold validNonZstBoxLayout
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hpos, hv⟩; exact ⟨Nat.ne_of_gt hpos, hv⟩
  · rintro ⟨hne, hv⟩; exact ⟨Nat.pos_of_ne_zero hne, hv⟩

theorem validNonZstBoxLayout_false_iff (lay : RustLayout) :
    validNonZstBoxLayout lay = false ↔ (lay.size == 0) = true ∨ ¬ validBoxLayout lay := by
  rw [Bool.eq_false_iff, ne_eq, validNonZstBoxLayout_iff]
  simp only [beq_iff_eq]
  constructor
  · intro h
    by_cases hz : lay.size = 0
    · exact Or.inl hz
    · exact Or.inr (fun hv => h ⟨hz, hv⟩)
  · rintro (hz | hnv) ⟨hne, hv⟩
    · exact hne hz
    · exact hnv hv

theorem validBoxLayout_of_sized_align (sz : Size) (al : Align)
    (hal_lt : al.log2 < 64)
    (hle : sz.bytesNat ≤ (2 ^ 63 - 1) - (al.bytesNat - 1)) :
    validBoxLayout { size := sz.bytesNat, align := al.bytesNat } := by
  refine ⟨⟨al.log2, hal_lt, rfl⟩, hle⟩

theorem validNonZstBoxLayout_of_sized_align (sz : Size) (al : Align)
    (hsz_pos : 0 < sz.bytes) (hal_lt : al.log2 < 64)
    (hle : sz.bytesNat ≤ (2 ^ 63 - 1) - (al.bytesNat - 1)) :
    validNonZstBoxLayout { size := sz.bytesNat, align := al.bytesNat } = true := by
  refine (validNonZstBoxLayout_iff _).mpr ⟨?_, validBoxLayout_of_sized_align sz al hal_lt hle⟩
  change sz.raw ≠ 0
  have hraw : (0 : Int) < Int.ofNat sz.raw := hsz_pos
  exact Nat.ne_of_gt (Int.ofNat_lt.mp hraw)

/-- Canonical `RustLayout` extracted from a sized `Size` and `Align`. -/
@[reducible] def boxRustLayoutOfSized (sz : Size) (al : Align) : RustLayout :=
  { size := sz.bytesNat, align := al.bytesNat }

/-- Layer-1 `ITree` model for `Box::new(x)` (`R4-P1-3`):
    aborts deterministically with `TermE.term .Abort` if `lay_T.size == 0` (ZST) or
    `¬ validBoxLayout lay_T`, and otherwise returns `pure x`. -/
def box_new_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  if lay_T.size == 0 ∨ ¬ validBoxLayout lay_T then
    MiniRust.Iris.TermE.term .Abort
  else
    pure x

theorem box_new_itree_eq_pure {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (x : α) (h : validNonZstBoxLayout lay_T = true) :
    box_new_itree (Eff := Eff) lay_T x = pure x := by
  obtain ⟨hnz, hv⟩ := (validNonZstBoxLayout_iff lay_T).mp h
  have hnot : ¬ ((lay_T.size == 0) = true ∨ ¬ validBoxLayout lay_T) := by
    rintro (hz | hnv)
    · exact hnz (beq_iff_eq.mp hz)
    · exact hnv hv
  unfold box_new_itree
  simp only [eq_false hnot, ↓reduceIte]

theorem box_new_itree_eq_abort {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (x : α) (h : validNonZstBoxLayout lay_T = false) :
    box_new_itree (Eff := Eff) lay_T x = MiniRust.Iris.TermE.term .Abort := by
  have hc := (validNonZstBoxLayout_false_iff lay_T).mp h
  unfold box_new_itree
  simp only [eq_true hc, ↓reduceIte]

theorem box_new_itree_zst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (x : α) (hz : lay_T.size = 0) :
    box_new_itree (Eff := Eff) lay_T x = MiniRust.Iris.TermE.term .Abort := by
  have hc : (lay_T.size == 0) = true ∨ ¬ validBoxLayout lay_T := Or.inl (beq_iff_eq.mpr hz)
  unfold box_new_itree
  simp only [eq_true hc, ↓reduceIte]

/-- Layer-1 `ITree` model for `Box::<T, Global>::deref(&b)`. -/
@[reducible] def box_deref_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  pure x

/-- Layer-1 `ITree` model for `Box::<T, Global>::deref_mut(&mut b)`, returning `(x, fun x' => pure x')`. -/
@[reducible] def box_deref_mut_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) α)) :=
  pure (x, fun x' => pure x')

/-- Layer-1 `ITree` model for moving out of a `Box` (`*b` / `Box::into_inner(b)`). -/
@[reducible] def box_into_inner_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  pure x

/-- Layer-1 `ITree` model for `<Box<T, Global> as Destruct>::drop_glue`, delegating to `H_T.dropItree x`. -/
@[reducible] def box_drop_itree {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (x : H_T.HiTy) : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit :=
  H_T.dropItree x

theorem box_drop_itree_pureDrop {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] (x : H_T.HiTy) :
    box_drop_itree H_T x = pure () :=
  hd.dropItree_eq x

section BoxITreeWpSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

theorem wpWith_box_new_itree_valid_eq {α : Type} {lay_T : RustLayout} (x : α)
    (h : validNonZstBoxLayout lay_T = true) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (box_new_itree (Eff := Eff) lay_T x) Φ = iprop(|={M}=> Φ x) := by
  rw [box_new_itree_eq_pure x h, wpWith_pure]

theorem wpWith_box_new_itree_valid {α : Type} {lay_T : RustLayout} (x : α)
    (h : validNonZstBoxLayout lay_T = true) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (box_new_itree (Eff := Eff) lay_T x) Φ := by
  rw [wpWith_box_new_itree_valid_eq x h]
  exact fupd_intro

theorem wp_box_new_itree_valid {α : Type} {lay_T : RustLayout} (x : α)
    (h : validNonZstBoxLayout lay_T = true) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wp MSpecs M (box_new_itree (Eff := Eff) lay_T x) Φ :=
  wpWith_box_new_itree_valid x h Φ

theorem wpWith_box_new_itree_abort_eq {α : Type} {lay_T : RustLayout} (x : α)
    (h : validNonZstBoxLayout lay_T = false) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (box_new_itree (Eff := Eff) lay_T x) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  rw [box_new_itree_eq_abort x h, wpWith_term_eq]

theorem wpWith_box_new_itree_abort {α : Type} {lay_T : RustLayout} (x : α)
    (h : validNonZstBoxLayout lay_T = false) (Φ : α → IProp GF) :
    TermPost .Abort ⊢@{IProp GF} wpWith MSpecs M TermPost (box_new_itree (Eff := Eff) lay_T x) Φ := by
  rw [wpWith_box_new_itree_abort_eq x h]
  exact fupd_intro

theorem wpWith_box_new_itree_panic {α : Type} (lay_T : RustLayout) (x : α) (Φ : α → IProp GF)
    (hpanic : ⊢@{IProp GF} TermPost .Abort) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (box_new_itree (Eff := Eff) lay_T x) Φ := by
  cases h : validNonZstBoxLayout lay_T
  · exact (affine.trans hpanic).trans (wpWith_box_new_itree_abort x h Φ)
  · exact wpWith_box_new_itree_valid x h Φ

theorem wpWith_box_new_itree_branch {α : Type} (lay_T : RustLayout) (x : α) (Φ : α → IProp GF) :
    iprop((⌜validNonZstBoxLayout lay_T = true⌝ -∗ Φ x) ∧ TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (box_new_itree (Eff := Eff) lay_T x) Φ := by
  cases h : validNonZstBoxLayout lay_T
  · exact and_elim_r.trans (wpWith_box_new_itree_abort x h Φ)
  · refine and_elim_l.trans (.trans ?_ (wpWith_box_new_itree_valid x h Φ))
    iintro H; iapply H; ipureintro; rfl

theorem wpWith_box_deref_itree {α : Type} (x : α) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (box_deref_itree (Eff := Eff) x) Φ := by
  rw [box_deref_itree, wpWith_pure]; exact fupd_intro

theorem wpWith_box_deref_mut_itree {α : Type} (x : α)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) α)) → IProp GF) :
    Φ (x, fun x' => pure x') ⊢@{IProp GF}
      wpWith MSpecs M TermPost (box_deref_mut_itree (Eff := Eff) x) Φ := by
  rw [box_deref_mut_itree, wpWith_pure]; exact fupd_intro

theorem wpWith_box_into_inner_itree {α : Type} (x : α) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (box_into_inner_itree (Eff := Eff) x) Φ := by
  rw [box_into_inner_itree, wpWith_pure]; exact fupd_intro

theorem wpWith_box_drop_itree_pureDrop {T : Type} [Target T]
    [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T] (x : H_T.HiTy) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (box_drop_itree H_T x) Φ := by
  rw [box_drop_itree_pureDrop H_T x, wpWith_pure]; exact fupd_intro

end BoxITreeWpSpecs

end BoxITreeModels

/-! ## Section 2: `NaPool`-Absorbing `lfn_spec` Lifting & `boxHiTyRel` Helpers -/

section BoxLiveHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF]

/-- Build `live_place_inbounds T (stackPlace id ba) sz` from `alloc_info id kind ba sz al`. -/
theorem live_place_inbounds_of_alloc_info (id : AllocId) (kind : AllocationKind)
    (ba : Address) (sz : Size) (al : Align) :
    alloc_info (T := T) id kind ba sz al ⊢@{IProp GF}
      live_place_inbounds T (stackPlace id ba) sz := by
  iintro #Hinfo
  unfold live_place_inbounds stackPlace
  split
  · itrivial
  · iexists id, kind, ba, sz, al
    isplitr; · ipureintro; exact ⟨rfl, by simp [ThinPointer.widen], by simp [ThinPointer.widen]⟩
    iexact Hinfo

/-- Extract `ptr.thin_pointer.addr ≠ 0` from `val_valid T env (.Ptr ptr) (.Ptr (.Ref rk pi))`. -/
theorem ptr_addr_ne_zero_of_val_valid_ref (env : GlobalEnv (BasicMem T))
    (rk : Mutability) (pi : PointeeInfo) (ptr : MrPtr) :
    val_valid T env (.Ptr ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜ptr.thin_pointer.addr ≠ 0⌝ := by
  unfold val_valid ptr_valid PtrType.safePointee
  iintro ⟨_, _, %sz, %al, %⟨_, _, _, hnz, _, _⟩⟩
  ipureintro; exact hnz

end BoxLiveHelpers

section LfnSpecAndBoxHiRelHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

/-- Lift `live_fn_spec` (whose `P`, `Q` have no `NaPool`) into `lfn_spec` with `NaPool γt (↑unsyncN)`
    and fancy-update `|={⊤}=>` entry/exit transformations framing an arbitrary linear `R`. -/
theorem boxCore_lfn_spec_of_live_fn_spec_fupd
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (spec : LFnSpec GF)
    (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hstep : ∀ (γt : LLBCThreadId) (args : SpecList (MrValue × Ty)),
      spec.Pre γt args ⊢@{IProp GF}
        |={⊤}=> ∃ R : IProp GF, P args ∗ R ∗ (∀ rv, Q rv ∗ R ={⊤}=∗ spec.Post γt rv)) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (hstep γt args) $$ Hpre with ⟨%R, HP, HR, Hback⟩
  imodintro
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] HP Hret Hargs Hdst [HR Hback Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp HQ Hpts
    iapply threadWP_fupd
    ihave Hupd := Hback $$ [HQ HR]
    · iframe HQ HR
    imod Hupd with Hpost
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]
      · iexact Hpost
      · iexact Hpool

/-- Convert `lfn_spec` whose `Pre`/`Post` are `γt`-independent (consuming no `NaPool`)
    into `live_fn_spec` using `NaPool_empty ⟨0⟩` and `threadWP_fupd`. -/
theorem live_fn_spec_of_lfn_spec_noPool
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF) :
    lfn_spec pc TermPost func { Pre := fun _ => P, Post := fun _ => Q } ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func P Q := by
  unfold lfn_spec lfn_wp live_fn_spec live_fn_wp
  iintro #Hspec
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp HP Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (NaPool_empty ⟨0⟩) with Hpool
  imodintro
  iapply Hspec $$ %⟨0⟩ %∅ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [HP Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · dsimp only; iframe HP Hpool
  · iintro %rv %cth %hjmp ⟨HQ, _⟩ Hpts
    iapply Hcont $$ %rv %cth [] HQ Hpts
    ipureintro; exact hjmp

/-- Construct `(boxHiTyRelWithSem H_T boxSem br).hiOwnVal γt x (.Ptr (ptr.widen none))`
    from heap allocation outputs (`stackSlotTok`, `live_place_pts`, `H_T.hiOwnVal`). -/
theorem boxHiOwnVal_of_heap_alloc {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (aid : AllocId)
    (ptr : ThinPointer (BasicProvenance Unit)) (sz : Size) (al : Align) (in_mv : MrValue)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hpos : 0 < ptr.addr) (hal : al.isAligned ptr.addr = true) (hprov : ptr.provenance = some (aid, ())) :
    stackSlotTok T aid .Heap ptr.addr sz al -∗
      live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) in_mv H_T.semInterp.resolvedTy.ty -∗
      H_T.hiOwnVal γt x in_mv -∗
      (boxHiTyRelWithSem H_T boxSem br).hiOwnVal γt x (.Ptr (ptr.widen none)) := by
  iintro Htok Hpts Hhi
  icases live_place_pts_extract_val_valid pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
      in_mv H_T.semInterp.resolvedTy.ty $$ Hpts with ⟨Hpts', #Hv⟩
  dsimp only [boxHiTyRelWithSem, boxHiOwnVal]
  iexists aid, sz, al, in_mv
  isplitr
  · ipureintro; exact ⟨hprov, rfl, hpos, hal, hlay⟩
  simp only [ThinPointer.widen]
  iframe Htok Hpts' Hv Hhi

end LfnSpecAndBoxHiRelHelpers

/-! ## Section 3: `Box::new(x)` `LFnSpec` & `lfn_spec` Over `boxHiTyRelWithSem` / `boxHiTyRel` -/

section BoxNewSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- High-level `LFnSpec` for `Box::<T, Global>::new(x)` over `H_box := boxHiTyRelWithSem H_T boxSem br`:
    - `Pre` absorbs `NaPool γt (↑unsyncN)` and `wpWith (MSpecs γt) ⊤ TermPost (box_new_itree lay_T x) Ψ`
      together with `(in_mv, H_T.semInterp.resolvedTy.ty)` and `H_T.hiOwnVal γt x in_mv`.
    - `Post` returns `H_box.hiOwnVal γt x rv ∗ NaPool γt (↑unsyncN) ∗ Ψ x`. -/
noncomputable def boxNewCoreSpec (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (x : H_T.HiTy) (lay_T : RustLayout) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ in_mv : MrValue,
    ⌜args = [(in_mv, H_T.semInterp.resolvedTy.ty)]⌝ ∗
    H_T.hiOwnVal γt x in_mv ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (box_new_itree lay_T x) Ψ)
  Post γt rv := iprop(
    (boxHiTyRelWithSem H_T boxSem br).hiOwnVal γt x rv ∗
    NaPool γt (↑unsyncN) ∗
    Ψ x)

theorem boxNewCoreSpec_mono (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (x : H_T.HiTy) (lay_T : RustLayout) (Ψ₁ Ψ₂ : H_T.HiTy → IProp GF)
    (hback : Ψ₂ x ⊢@{IProp GF} Ψ₁ x) (hfwd : Ψ₁ x ⊢@{IProp GF} Ψ₂ x) :
    lfn_spec pc TermPost func (boxNewCoreSpec H_T boxSem br MSpecs TermPost x lay_T Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func (boxNewCoreSpec H_T boxSem br MSpecs TermPost x lay_T Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args
    iunfold boxNewCoreSpec
    iintro ⟨%in_mv, %ha, Hhi, Hpool, Hwp⟩
    iexists in_mv
    isplitr; · ipureintro; exact ha
    isplitl [Hhi]; · iexact Hhi
    isplitl [Hpool]; · iexact Hpool
    cases h : validNonZstBoxLayout lay_T
    · rw [wpWith_box_new_itree_abort_eq x h, wpWith_box_new_itree_abort_eq x h]
      iexact Hwp
    · rw [wpWith_box_new_itree_valid_eq x h, wpWith_box_new_itree_valid_eq x h]
      imod Hwp with Hψ
      imodintro
      iapply hback; iexact Hψ
  · intro γt rv
    iunfold boxNewCoreSpec
    iintro ⟨Hbox, Hpool, Hψ⟩
    isplitl [Hbox]; · iexact Hbox
    isplitl [Hpool]; · iexact Hpool
    iapply hfwd; iexact Hψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem boxNewCore_step_of_inner
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (x : H_T.HiTy) (sz : Size) (al : Align) (Ψ : H_T.HiTy → IProp GF)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hvalid : validNonZstBoxLayout (boxRustLayoutOfSized sz al) = true)
    (γt : LLBCThreadId) (args : SpecList (MrValue × Ty)) :
    (boxNewCoreSpec H_T boxSem br MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ).Pre γt args ⊢@{IProp GF}
      |={⊤}=> ∃ (in_mv : MrValue) (R : IProp GF),
        ⌜args = [(in_mv, H_T.semInterp.resolvedTy.ty)]⌝ ∗ R ∗
        (∀ rv,
          (∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
            ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
              SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
              ptr.provenance = some (aid, ())⌝ ∗
            stackSlotTok T aid .Heap ptr.addr sz al ∗
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) in_mv H_T.semInterp.resolvedTy.ty) ∗
          R ={⊤}=∗
          (boxNewCoreSpec H_T boxSem br MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ).Post γt rv) := by
  iunfold boxNewCoreSpec
  iintro ⟨%in_mv, %harg, Hhi, Hpool, Hwp⟩
  have hwp_eq : wpWith (MSpecs γt) ⊤ TermPost
      (box_new_itree (Eff := Eff) (boxRustLayoutOfSized sz al) x) Ψ = iprop(|={⊤}=> Ψ x) :=
    wpWith_box_new_itree_valid_eq x hvalid Ψ
  rw [hwp_eq]
  imod Hwp with Hψ
  imodintro
  iexists in_mv, iprop(H_T.hiOwnVal γt x in_mv ∗ NaPool γt (↑unsyncN) ∗ Ψ x)
  isplitr; · ipureintro; exact harg
  isplitl [Hhi Hpool Hψ]; · iframe Hhi Hpool Hψ
  iintro %rv ⟨⟨%aid, %ptr, %⟨hrv, hpos, hal, _, _, hprov⟩, Htok, Hpts⟩, Hhi', Hpool', Hψ'⟩
  imodintro
  subst hrv
  isplitl [Htok Hpts Hhi']
  · iapply (boxHiOwnVal_of_heap_alloc H_T boxSem br γt x aid ptr sz al in_mv hlay_el hpos hal hprov)
      $$ Htok Hpts Hhi'
  · iframe Hpool' Hψ'

/-- **Primary `Box::new` via `exchange_malloc` `lfn_spec` over `StaticGlobalEnv` (`PromotedCache4`)**:
    proves `boxNewCoreSpec` against Charon `0.1.340`/`0.1.341` `Box::new` lowering
    (`std_live_fn_spec_boxNew_exchangeMalloc` + `std_live_fn_spec_exchangeMalloc`),
    discharging `LAYOUT` and `ZST` caches directly from `sglob.inv` (`sglob.prom4_layout_outer_lfn_spec`,
    `sglob.prom4_zst_outer_lfn_spec`) and returning `(boxHiTyRelWithSem H_T boxSem br).hiOwnVal`! -/
theorem boxNewExchangeMalloc_lfn_spec
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    (sglob : StaticGlobalEnv T GF Eff pc) {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (x : H_T.HiTy) (Ψ : H_T.HiTy → IProp GF)
    (func layoutFn layoutInnerFn emFn sizeFn zstConstFn zstInnerFn allocFn asMutPtrFn : Function)
    (layoutName layoutInnerName emName sizeName zstConstName zstInnerName allocName asMutPtrName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 c_em : LocalName)
    (b0 b1 b8 b9 : BbName) (layoutUb emUb : Option BbName)
    (b8_stmts b9_stmts : List MiniRust.Statement)
    (em_t2 em_t3 em_t4 em_t7 em_t8 em_t9 em_t10 em_t11 em_t12 em_t15 : LocalName)
    (em_b0 em_b1 em_b3 em_b4 em_b5 em_b7 em_b11 em_b12 em_b13 em_b16 em_b19 em_b20 em_b22 em_b23 em_b24 em_b28 : BbName)
    (em_ub0 em_ub1 em_ub2 : Option BbName) (em_b23_pre em_b24_stmts em_b28_stmts : List MiniRust.Statement)
    (lay_retLoc lay_flagLoc lay_unitLoc zst_retLoc zst_flagLoc zst_unitLoc : LocalName)
    (lay_postBb lay_unlockBb zst_postBb zst_unlockBb : BbName)
    (pointee : PointeeInfo) (retagDeref retagRet : Bool)
    (sz : Size) (al : Align) (d : Int)
    (hsz_eq : cfg.layout.elemSize = sz.bytes) (hal_eq : cfg.layout.elemAlign = d)
    (hal_bytes : d = al.bytes) (hal_lt : al.log2 < 64)
    (hle_bound : sz.bytesNat ≤ (2 ^ 63 - 1) - (al.bytesNat - 1))
    (hbox : boxSem.resolvedTy.ty = stdBoxTy pointee)
    (hmk : pointee.layout.metaKind = .None) (hlay_pt : pointee.layout = .Sized sz al)
    (hinh : pointee.inhabited = true) (hsz_pos : 0 < sz.bytes)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hno_el : H_T.semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8].Nodup)
    (hf0 : func.locals.get (ln 0) = some boxSem.resolvedTy.ty)
    (hf1 : func.locals.get (ln 1) = some H_T.semInterp.resolvedTy.ty)
    (hft2 : func.locals.get t2 = some stdThinRawTy) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some stdThinRawTy) (hft7 : func.locals.get t7 = some .Bool)
    (hft8 : func.locals.get t8 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t7, .Assign (.Local t7) (.Constant (.Bool false) .Bool),
       .Assign (.Local t7) (.Constant (.Bool true) .Bool), .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t8],
      .Call (.Constant (.FnPointer layoutName) stdFnPtrTy) func.calling_convention [] (.Local t8) (some b8) layoutUb, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨b8_stmts, .Call (.Constant (.FnPointer emName) stdFnPtrTy) func.calling_convention [.ByValue (.Load (.Local t8))] (.Local t4) (some b9) emUb, .Regular⟩)
    (hb8 : b8_stmts = [] ∨ b8_stmts = [.Validate (.Local t8) false])
    (hbb9 : func.blocks.get b9 = some ⟨b9_stmts, .Goto b1, .Regular⟩)
    (hb9 : b9_stmts = [.StorageDead t8] ∨ b9_stmts = [.Validate (.Local t4) false, .StorageDead t8])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.Assign (.Local t3) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t4))),
       .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .StorageDead t3,
       .StorageLive t5, .Assign (.Local t5) (.Load (.Local t2)), .Assign (.Local t7) (.Constant (.Bool false) .Bool),
       .Assign (.Deref (.Load (.Local t5)) H_T.semInterp.resolvedTy.ty) (.Load (.Local (ln 1)))] ++
        (if retagDeref then [.Validate (.Deref (.Load (.Local t5)) H_T.semInterp.resolvedTy.ty) false] else []) ++
      [.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2)),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute boxSem.resolvedTy.ty)) (.Load (.Local t6)))] ++
        (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead t6, .StorageDead t2], .Return, .Regular⟩)
    (layPtr layInPtr emPtr sizePtr zstConstPtr zstInPtr allocPtr asMutPtrPtr : ThinPointer (BasicProvenance Unit))
    (hLayPtr : pc.env.fn_ptrs.get layoutName = some layPtr)
    (hLayFrom : (pc.env.fnFromPtr (.Ptr (layPtr.widen none))).run = .ret (.ok layoutFn))
    (hLayWf : Function.Wf T layoutFn pc.env.prog) (hLayLoc : layoutFn.localsValidSize T = true)
    (hLayConv : func.calling_convention = layoutFn.calling_convention)
    (hLayRet : layoutFn.locals.get layoutFn.ret = some stdLayoutTy) (hLayArgs : layoutFn.args = [])
    (hLayCacheWf : PromotedCacheOuterWf layoutFn cfg.lockName cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      lay_retLoc lay_flagLoc lay_unitLoc (cacheBb 6) lay_postBb lay_unlockBb [cfg.layout.flagName])
    (hLayBb6 : layoutFn.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.layout.flagName] (.Local lay_flagLoc) (some (cacheBb 7)), .Regular⟩)
    (hLayBb7 : layoutFn.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local lay_flagLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 lay_postBb, .Regular⟩)
    (hLayBb8 : layoutFn.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer layoutInnerName) (.Ptr .FnPtr)) layoutFn.calling_convention [] (.Local lay_retLoc) (some lay_postBb) none, .Regular⟩)
    (hLayInPtr : pc.env.fn_ptrs.get layoutInnerName = some layInPtr)
    (hLayInFrom : (pc.env.fnFromPtr (.Ptr (layInPtr.widen none))).run = .ret (.ok layoutInnerFn))
    (hLayInWf : Function.Wf T layoutInnerFn pc.env.prog) (hLayInLoc : layoutInnerFn.localsValidSize T = true)
    (hLayInConv : layoutFn.calling_convention = layoutInnerFn.calling_convention)
    (hLayInRet : layoutInnerFn.locals.get layoutInnerFn.ret = some stdLayoutTy) (hLayInArgs : layoutInnerFn.args = [])
    (hEmPtr : pc.env.fn_ptrs.get emName = some emPtr)
    (hEmFrom : (pc.env.fnFromPtr (.Ptr (emPtr.widen none))).run = .ret (.ok emFn))
    (hEmWf : Function.Wf T emFn pc.env.prog) (hEmLoc : emFn.localsValidSize T = true)
    (hEmConv : func.calling_convention = emFn.calling_convention)
    (hEmRet : emFn.locals.get emFn.ret = some stdThinRawTy)
    (hEmArgs : emFn.args = [c_em]) (hEmA0 : emFn.locals.get c_em = some stdLayoutTy)
    (hEmStart : emFn.start = em_b0) (hEmArgs1 : emFn.args = [ln 1]) (hEmRet0 : emFn.ret = ln 0)
    (hEmGe : ∀ t ∈ [em_t2, em_t3, em_t4, em_t7, em_t8, em_t9, em_t10, em_t11, em_t12, em_t15], compare (ln 2) t ≠ .gt)
    (hEmNodup : [ln 0, ln 1, em_t2, em_t3, em_t4, em_t7, em_t8, em_t9, em_t10, em_t11, em_t12, em_t15].Nodup)
    (hEmf0 : emFn.locals.get (ln 0) = some stdThinRawTy) (hEmf1 : emFn.locals.get (ln 1) = some stdLayoutTy)
    (hEmft2 : emFn.locals.get em_t2 = some .Bool) (hEmft3 : emFn.locals.get em_t3 = some u64Ty)
    (hEmft4 : emFn.locals.get em_t4 = some stdLayoutRefTy) (hEmft7 : emFn.locals.get em_t7 = some stdResultSliceNonNullAllocErrorTy)
    (hEmft8 : emFn.locals.get em_t8 = some stdGlobalRefTy) (hEmft9 : emFn.locals.get em_t9 = some stdLayoutTy)
    (hEmft10 : emFn.locals.get em_t10 = some stdI64Ty) (hEmft11 : emFn.locals.get em_t11 = some stdNonNullSliceTy)
    (hEmft12 : emFn.locals.get em_t12 = some stdNonNullSliceTy) (hEmft15 : emFn.locals.get em_t15 = some stdGlobalRefTy)
    (hEmBb0 : emFn.blocks.get em_b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive em_t10, .StorageLive em_t15, .StorageLive em_t2,
       .StorageLive em_t3, .StorageLive em_t4,
       .Assign (.Local em_t4) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))],
      .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) emFn.calling_convention
        [.InPlace (.Local em_t4)] (.Local em_t3) (some em_b22) em_ub0, .Regular⟩)
    (hEmBb22 : emFn.blocks.get em_b22 = some ⟨[], .Goto em_b1, .Regular⟩)
    (hEmBb1 : emFn.blocks.get em_b1 = some ⟨[], .Goto em_b3, .Regular⟩)
    (hEmBb3 : emFn.blocks.get em_b3 = some ⟨
      [.StorageDead em_t4,
       .Assign (.Local em_t2) (.BinOp (.Rel .Eq) (.Load (.Local em_t3)) (.Constant (.Int 0) u64Ty))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local em_t2))) ⟨[(0, em_b5)]⟩ em_b4, .Regular⟩)
    (hEmBb5 : emFn.blocks.get em_b5 = some ⟨
      [.StorageDead em_t3, .StorageDead em_t2, .StorageLive em_t7, .StorageLive em_t8],
      .Call (.Constant (.FnPointer zstConstName) stdFnPtrTy) emFn.calling_convention
        [] (.Local em_t15) (some em_b23) none, .Regular⟩)
    (hEmBb23 : emFn.blocks.get em_b23 = some ⟨
      em_b23_pre ++
        [.Assign (.Local em_t8) (.AddrOf (.Deref (.Load (.Local em_t15)) _root_.MiniRust.unitTy) (.Ref .Immutable unitPointee)),
         .StorageLive em_t9, .Assign (.Local em_t9) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) emFn.calling_convention
        [.InPlace (.Local em_t8), .InPlace (.Local em_t9)] (.Local em_t7) (some em_b24) em_ub1, .Regular⟩)
    (hEmB23Pre : em_b23_pre = [] ∨ em_b23_pre = [.Validate (.Local em_t15) false])
    (hEmBb24 : emFn.blocks.get em_b24 = some ⟨em_b24_stmts, .Goto em_b7, .Regular⟩)
    (hEmB24 : em_b24_stmts = [] ∨ em_b24_stmts = [.Validate (.Local em_t7) false])
    (hEmBb7 : emFn.blocks.get em_b7 = some ⟨
      [.StorageDead em_t9, .StorageDead em_t8,
       .Assign (.Local em_t10) (.UnOp (.Cast (.IntToInt stdI64IntTy)) (.GetDiscriminant (.Local em_t7)))],
      .Switch (.Load (.Local em_t10)) ⟨[(0, em_b12), (1, em_b13)]⟩ em_b11, .Regular⟩)
    (hEmBb12 : emFn.blocks.get em_b12 = some ⟨[], .Goto em_b16, .Regular⟩)
    (hEmBb16 : emFn.blocks.get em_b16 = some ⟨
      [.StorageLive em_t11,
       .Assign (.Local em_t11) (.Load (.Field (.Downcast (.Local em_t7) 0) 0)),
       .StorageLive em_t12, .Assign (.Local em_t12) (.Load (.Local em_t11))],
      .Call (.Constant (.FnPointer asMutPtrName) stdFnPtrTy) emFn.calling_convention
        [.InPlace (.Local em_t12)] (.Local (ln 0)) (some em_b28) em_ub2, .Regular⟩)
    (hEmBb28 : emFn.blocks.get em_b28 = some ⟨em_b28_stmts, .Goto em_b20, .Regular⟩)
    (hEmB28 : em_b28_stmts = [] ∨ em_b28_stmts = [.Validate (.Local (ln 0)) false])
    (hEmBb20 : emFn.blocks.get em_b20 = some ⟨[.StorageDead em_t12, .StorageDead em_t11, .StorageDead em_t7], .Goto em_b19, .Regular⟩)
    (hEmBb19 : emFn.blocks.get em_b19 = some ⟨[], .Return, .Regular⟩)
    (hSzPtr : pc.env.fn_ptrs.get sizeName = some sizePtr) (hSzFrom : (pc.env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hSzWf : Function.Wf T sizeFn pc.env.prog) (hSzVsz : sizeFn.localsValidSize T = true)
    (hSzConv : emFn.calling_convention = sizeFn.calling_convention) (hSzRet : sizeFn.locals.get sizeFn.ret = some u64Ty)
    (hSzArgs : ∃ a, sizeFn.args = [a] ∧ sizeFn.locals.get a = some stdLayoutRefTy)
    (hZcPtr : pc.env.fn_ptrs.get zstConstName = some zstConstPtr) (hZcFrom : (pc.env.fnFromPtr (.Ptr (zstConstPtr.widen none))).run = .ret (.ok zstConstFn))
    (hZcWf : Function.Wf T zstConstFn pc.env.prog) (hZcVsz : zstConstFn.localsValidSize T = true)
    (hZcConv : emFn.calling_convention = zstConstFn.calling_convention)
    (hZcRet : zstConstFn.locals.get zstConstFn.ret = some stdGlobalRefTy) (hZcArgs : zstConstFn.args = [])
    (hZcCacheWf : PromotedCacheOuterWf zstConstFn cfg.lockName cfg.zst.flagName cfg.zst.retBufName (.Ptr (.Ref .Immutable cfg.zst.pointee))
      zst_retLoc zst_flagLoc zst_unitLoc (cacheBb 6) zst_postBb zst_unlockBb [cfg.zst.flagName])
    (hZcBb6 : zstConstFn.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.zst.flagName] (.Local zst_flagLoc) (some (cacheBb 7)), .Regular⟩)
    (hZcBb7 : zstConstFn.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local zst_flagLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 zst_postBb, .Regular⟩)
    (hZcBb8 : zstConstFn.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer zstInnerName) (.Ptr .FnPtr)) zstConstFn.calling_convention [] (.Local zst_retLoc) (some zst_postBb) none, .Regular⟩)
    (hZInPtr : pc.env.fn_ptrs.get zstInnerName = some zstInPtr) (hZInFrom : (pc.env.fnFromPtr (.Ptr (zstInPtr.widen none))).run = .ret (.ok zstInnerFn))
    (hZInWf : Function.Wf T zstInnerFn pc.env.prog) (hZInVsz : zstInnerFn.localsValidSize T = true)
    (hZInConv : zstConstFn.calling_convention = zstInnerFn.calling_convention)
    (hZInRet : zstInnerFn.locals.get zstInnerFn.ret = some (.Ptr (.Ref .Immutable cfg.zst.pointee))) (hZInArgs : zstInnerFn.args = [])
    (hAlPtr : pc.env.fn_ptrs.get allocName = some allocPtr) (hAlFrom : (pc.env.fnFromPtr (.Ptr (allocPtr.widen none))).run = .ret (.ok allocFn))
    (hAlWf : Function.Wf T allocFn pc.env.prog) (hAlVsz : allocFn.localsValidSize T = true)
    (hAlConv : emFn.calling_convention = allocFn.calling_convention) (hAlRet : allocFn.locals.get allocFn.ret = some stdResultSliceNonNullAllocErrorTy)
    (hAlArgs : ∃ a1 a2, allocFn.args = [a1, a2] ∧ allocFn.locals.get a1 = some stdGlobalRefTy ∧ allocFn.locals.get a2 = some stdLayoutTy)
    (hMpPtr : pc.env.fn_ptrs.get asMutPtrName = some asMutPtrPtr) (hMpFrom : (pc.env.fnFromPtr (.Ptr (asMutPtrPtr.widen none))).run = .ret (.ok asMutPtrFn))
    (hMpWf : Function.Wf T asMutPtrFn pc.env.prog) (hMpVsz : asMutPtrFn.localsValidSize T = true)
    (hMpConv : emFn.calling_convention = asMutPtrFn.calling_convention) (hMpRet : asMutPtrFn.locals.get asMutPtrFn.ret = some stdThinRawTy)
    (hMpArgs : ∃ a, asMutPtrFn.args = [a] ∧ asMutPtrFn.locals.get a = some stdNonNullSliceTy)
    (hLayRetWf : stdLayoutTy.Wf T pc.env.prog) (hZstRetWf : (Ty.Ptr (.Ref .Immutable cfg.zst.pointee)).Wf T pc.env.prog)
    (hU8Wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hUnitWf : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hMax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hAbiZst : checkAbiCompatibility (.Ptr (.Ref .Immutable cfg.zst.pointee)) (.Ptr (.Ref .Immutable cfg.zst.pointee)) = .ret true) :
    sglob.inv ∗
      lfn_spec pc TermPost layoutInnerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub) } ∗
      lfn_spec pc TermPost zstInnerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry 0)
          Post := fun _ rv => iprop(promotedZstConstPred pc.env cfg.zst.targetName rv ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry fPub) } ∗
      (∀ (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac),
        live_fn_spec pc.env TermPost sizeFn
          (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
              0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧
              IsValidStdAlign d⌝ ∗
            live_place_pts T pc.env { ptr := p_ptr, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
            live_place_inbounds T { ptr := p_ptr, aligned := true } ⟨16⟩))
          (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
            live_place_pts T pc.env { ptr := p_ptr, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
            live_place_inbounds T { ptr := p_ptr, aligned := true } ⟨16⟩))) ∗
      (∀ (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac),
        live_fn_spec pc.env TermPost allocFn
          (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
              p_g.metadata = none⌝ ∗
            live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) _root_.MiniRust.unitTy ∗
            live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
          (fun rv => iprop((∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
              ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧
                ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
                SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                ptr.provenance = some (aid, ())⌝ ∗
              stackSlotTok T aid .Heap ptr.addr sz al ∗
              live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty) ∗
            live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) _root_.MiniRust.unitTy ∗
            live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ∗
      (∀ (thin_ptr : ThinPointer (BasicProvenance Unit)) (cnt : Int),
        live_fn_spec pc.env TermPost asMutPtrFn
          (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
              SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
          (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (boxNewCoreSpec H_T boxSem br MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ) := by
  have hd : IsValidStdAlign d := by rw [hal_bytes]; exact ⟨al.log2, hal_lt, rfl⟩
  have hvalid : validNonZstBoxLayout (boxRustLayoutOfSized sz al) = true :=
    validNonZstBoxLayout_of_sized_align sz al hsz_pos hal_lt hle_bound
  iintro ⟨#Hsglob, #HlayIn, #HzstIn, #Hsz, #Hal, #Hmp⟩
  ihave #HlayLfn := sglob.prom4_layout_outer_lfn_spec hwide TermPost hcfg layoutFn layoutInnerFn
    layoutInnerName lay_retLoc lay_flagLoc lay_unitLoc lay_postBb lay_unlockBb
    hLayCacheWf hLayBb6 hLayBb7 hLayBb8 hLayRetWf hU8Wf hUnitWf hLayLoc hMax1
    layInPtr hLayInPtr hLayInFrom hLayInWf hLayInLoc hLayInConv hLayInRet std_abi_self_layout hLayInArgs $$ []
  · isplitr; · iexact Hsglob
    rw [← hsz_eq, ← hal_eq]
    iexact HlayIn
  ihave #HzstLfn := sglob.prom4_zst_outer_lfn_spec hwide TermPost hcfg zstConstFn zstInnerFn
    zstInnerName zst_retLoc zst_flagLoc zst_unitLoc zst_postBb zst_unlockBb
    hZcCacheWf hZcBb6 hZcBb7 hZcBb8 hZstRetWf hU8Wf hUnitWf hZcVsz hMax1
    zstInPtr hZInPtr hZInFrom hZInWf hZInVsz hZInConv hZInRet hAbiZst hZInArgs $$ []
  · isplitr; · iexact Hsglob
    iexact HzstIn
  ihave #HlayLive := live_fn_spec_of_lfn_spec_noPool pc TermPost layoutFn
    (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) $$
    [HlayLfn]
  · rw [← hsz_eq, ← hal_eq]; iexact HlayLfn
  ihave #HzstLive := live_fn_spec_of_lfn_spec_noPool pc TermPost zstConstFn
    (fun args => iprop(⌜args = []⌝)) (promotedZstConstPred pc.env cfg.zst.targetName) $$ HzstLfn
  ihave #HemLive := std_live_fn_spec_exchangeMalloc hwide hptrSize hptrAlign pc.env TermPost
    emFn sizeFn zstConstFn allocFn asMutPtrFn sizeName zstConstName allocName asMutPtrName cfg.zst.targetName
    sizePtr zstConstPtr allocPtr asMutPtrPtr
    em_t2 em_t3 em_t4 em_t7 em_t8 em_t9 em_t10 em_t11 em_t12 em_t15
    em_b0 em_b1 em_b3 em_b4 em_b5 em_b7 em_b11 em_b12 em_b13 em_b16 em_b19 em_b20 em_b22 em_b23 em_b24 em_b28
    em_ub0 em_ub1 em_ub2 em_b23_pre em_b24_stmts em_b28_stmts
    H_T.semInterp.resolvedTy.ty sz al d hd hsz_pos hEmWf hEmStart hEmArgs1 hEmRet0
    hEmGe hEmNodup hEmf0 hEmf1 hEmft2 hEmft3 hEmft4 hEmft7 hEmft8 hEmft9 hEmft10 hEmft11 hEmft12 hEmft15
    hEmBb0 hEmBb22 hEmBb1 hEmBb3 hEmBb5 hEmBb23 hEmB23Pre hEmBb24 hEmB24 hEmBb7 hEmBb12 hEmBb16 hEmBb28 hEmB28
    hEmBb20 hEmBb19 hSzPtr hSzFrom hSzWf hSzVsz hSzConv hSzRet hSzArgs
    hZcPtr hZcFrom hZcWf hZcVsz hZcConv hZcRet hZcArgs
    hAlPtr hAlFrom hAlWf hAlVsz hAlConv hAlRet hAlArgs
    hMpPtr hMpFrom hMpWf hMpVsz hMpConv hMpRet hMpArgs $$ [Hsz HzstLive Hal Hmp]
  · isplitr; · iexact Hsz
    isplitr; · iexact HzstLive
    isplitr; · iexact Hal
    iexact Hmp
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (boxNewCore_step_of_inner H_T boxSem br MSpecs TermPost x sz al Ψ hlay_el hvalid γt args) $$
    Hpre with ⟨%in_mv, %R, %harg, HR, Hback⟩
  imodintro
  ihave #HbnLive := std_live_fn_spec_boxNew_exchangeMalloc hwide pc.env TermPost func layoutFn emFn
    layoutName emName t2 t3 t4 t5 t6 t7 t8 c_em b0 b1 b8 b9 layoutUb emUb b8_stmts b9_stmts
    boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty pointee retagDeref retagRet sz al d in_mv
    hbox hmk hlay_pt hinh hsz_inb hlay_el hno_el hwf hargs hret hstart ht_ge ht_nodup
    hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hft8 hbb0 hbb8 hb8 hbb9 hb9 hbb1
    layPtr emPtr hLayPtr hLayFrom hLayWf hLayLoc hLayConv hLayRet hLayArgs
    hEmPtr hEmFrom hEmWf hEmLoc hEmConv hEmRet hEmArgs hEmA0 $$ [HlayLive HemLive]
  · isplitr; · iexact HlayLive
    iexact HemLive
  iunfold live_fn_spec at HbnLive
  iunfold live_fn_wp at HbnLive
  iapply HbnLive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [] Hret Hargs Hdst [HR Hback Hpool Hcont]
  · ipureintro; exact hp
  · ipureintro; exact harg
  · iintro %rv %cth %hjmp HQ Hpts
    iapply threadWP_fupd
    ihave Hupd := Hback $$ [HQ HR]
    · iframe HQ HR
    imod Hupd with Hpost
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]
      · iexact Hpost
      · iexact Hpool

/-- `Box::new` via `alloc::alloc::alloc` (`containers.llbc` / `std_live_fn_spec_boxNew_alloc`) `lfn_spec`
    over `StaticGlobalEnv` (`sglob.prom4_layout_outer_lfn_spec`), returning `(boxHiTyRelWithSem H_T boxSem br).hiOwnVal`. -/
theorem boxNewAlloc_lfn_spec
    (hwide : Target.WidePtrWf T)
    (sglob : StaticGlobalEnv T GF Eff pc) {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (x : H_T.HiTy) (Ψ : H_T.HiTy → IProp GF)
    (func layoutFn layoutInnerFn allocFn isNullFn writeFn fromFn : Function)
    (layoutName layoutInnerName allocName isNullName writeName fromName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 t11 t12 t13 t14 t15 c_al c_in c_w0 c_w1 c_fr : LocalName)
    (b0 b1 b3 b5 b7 b8 b10 b14 b16 b17 b18 b19 b21 : BbName)
    (layoutUb allocUb isNullUb writeUb fromUb : Option BbName)
    (b16_stmts b17_stmts b18_stmts b19_stmts b21_stmts : List MiniRust.Statement)
    (lay_retLoc lay_flagLoc lay_unitLoc : LocalName) (lay_postBb lay_unlockBb : BbName)
    (pointee : PointeeInfo) (sz : Size) (al : Align) (d : Int)
    (hsz_eq : cfg.layout.elemSize = sz.bytes) (hal_eq : cfg.layout.elemAlign = d)
    (_hal_bytes : d = al.bytes) (hal_lt : al.log2 < 64)
    (hle_bound : sz.bytesNat ≤ (2 ^ 63 - 1) - (al.bytesNat - 1))
    (hbox : boxSem.resolvedTy.ty = stdBoxTy pointee)
    (hmk : pointee.layout.metaKind = .None) (hlay_pt : pointee.layout = .Sized sz al)
    (hsz_pos : 0 < sz.bytes)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hno_el : H_T.semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (hcompat_el : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t11, t12, t13, t14, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t11, t12, t13, t14, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some boxSem.resolvedTy.ty)
    (hf1 : func.locals.get (ln 1) = some H_T.semInterp.resolvedTy.ty)
    (hft2 : func.locals.get t2 = some stdLayoutTy) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some stdLayoutTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some stdThinRawTy)
    (hft11 : func.locals.get t11 = some _root_.MiniRust.unitTy) (hft12 : func.locals.get t12 = some stdThinRawTy)
    (hft13 : func.locals.get t13 = some H_T.semInterp.resolvedTy.ty)
    (hft14 : func.locals.get t14 = some stdThinRawTy) (hft15 : func.locals.get t15 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t15, .Assign (.Local t15) (.Constant (.Bool false) .Bool),
       .Assign (.Local t15) (.Constant (.Bool true) .Bool), .StorageLive t2],
      .Call (.Constant (.FnPointer layoutName) stdFnPtrTy) func.calling_convention [] (.Local t2) (some b16) layoutUb, .Regular⟩)
    (hbb16 : func.blocks.get b16 = some ⟨b16_stmts, .Goto b1, .Regular⟩) (hb16 : b16_stmts = [] ∨ b16_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t6)] (.Local t5) (some b17) allocUb, .Regular⟩)
    (hbb17 : func.blocks.get b17 = some ⟨b17_stmts, .Goto b3, .Regular⟩) (hb17 : b17_stmts = [] ∨ b17_stmts = [.Validate (.Local t5) false])
    (hbb3 : func.blocks.get b3 = some ⟨
      [.StorageDead t6, .Assign (.Local t4) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t5))),
       .Assign (.Local t3) (.Load (.Local t4)), .StorageDead t5, .StorageDead t4, .StorageLive t7, .StorageLive t8,
       .Assign (.Local t8) (.Load (.Local t3))],
      .Call (.Constant (.FnPointer isNullName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t8)] (.Local t7) (some b18) isNullUb, .Regular⟩)
    (hbb18 : func.blocks.get b18 = some ⟨b18_stmts, .Goto b5, .Regular⟩) (hb18 : b18_stmts = [] ∨ b18_stmts = [.Validate (.Local t7) false])
    (hbb5 : func.blocks.get b5 = some ⟨[], .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t7))) ⟨[(0, b8)]⟩ b7, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨
      [.StorageDead t8, .StorageDead t7, .StorageLive t11, .StorageLive t12, .Assign (.Local t12) (.Load (.Local t3)),
       .StorageLive t13, .Assign (.Local t15) (.Constant (.Bool false) .Bool), .Assign (.Local t13) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer writeName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t12), .InPlace (.Local t13)] (.Local t11) (some b19) writeUb, .Regular⟩)
    (hbb19 : func.blocks.get b19 = some ⟨b19_stmts, .Goto b10, .Regular⟩) (hb19 : b19_stmts = [] ∨ b19_stmts = [.Validate (.Local t11) false])
    (hbb10 : func.blocks.get b10 = some ⟨
      [.StorageDead t13, .StorageDead t12, .StorageDead t11, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t3))],
      .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t14)] (.Local (ln 0)) (some b21) fromUb, .Regular⟩)
    (hbb21 : func.blocks.get b21 = some ⟨b21_stmts, .Goto b14, .Regular⟩) (hb21 : b21_stmts = [] ∨ b21_stmts = [.Validate (.Local (ln 0)) false])
    (hbb14 : func.blocks.get b14 = some ⟨[.StorageDead t14, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (layPtr layInPtr alPtr inPtr writePtr fromPtr : ThinPointer (BasicProvenance Unit))
    (hLPtr : pc.env.fn_ptrs.get layoutName = some layPtr) (hLFrom : (pc.env.fnFromPtr (.Ptr (layPtr.widen none))).run = .ret (.ok layoutFn))
    (hLWf : Function.Wf T layoutFn pc.env.prog) (hLLoc : layoutFn.localsValidSize T = true) (hLConv : func.calling_convention = layoutFn.calling_convention)
    (hLRet : layoutFn.locals.get layoutFn.ret = some stdLayoutTy) (hLArgs : layoutFn.args = [])
    (hLayCacheWf : PromotedCacheOuterWf layoutFn cfg.lockName cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      lay_retLoc lay_flagLoc lay_unitLoc (cacheBb 6) lay_postBb lay_unlockBb [cfg.layout.flagName])
    (hLayBb6 : layoutFn.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.layout.flagName] (.Local lay_flagLoc) (some (cacheBb 7)), .Regular⟩)
    (hLayBb7 : layoutFn.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local lay_flagLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 lay_postBb, .Regular⟩)
    (hLayBb8 : layoutFn.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer layoutInnerName) (.Ptr .FnPtr)) layoutFn.calling_convention [] (.Local lay_retLoc) (some lay_postBb) none, .Regular⟩)
    (hLayInPtr : pc.env.fn_ptrs.get layoutInnerName = some layInPtr)
    (hLayInFrom : (pc.env.fnFromPtr (.Ptr (layInPtr.widen none))).run = .ret (.ok layoutInnerFn))
    (hLayInWf : Function.Wf T layoutInnerFn pc.env.prog) (hLayInLoc : layoutInnerFn.localsValidSize T = true)
    (hLayInConv : layoutFn.calling_convention = layoutInnerFn.calling_convention)
    (hLayInRet : layoutInnerFn.locals.get layoutInnerFn.ret = some stdLayoutTy) (hLayInArgs : layoutInnerFn.args = [])
    (hAPtr : pc.env.fn_ptrs.get allocName = some alPtr) (hAFrom : (pc.env.fnFromPtr (.Ptr (alPtr.widen none))).run = .ret (.ok allocFn))
    (hAWf : Function.Wf T allocFn pc.env.prog) (hALoc : allocFn.localsValidSize T = true) (hAConv : func.calling_convention = allocFn.calling_convention)
    (hARet : allocFn.locals.get allocFn.ret = some stdThinRawTy) (hAArgs : allocFn.args = [c_al]) (hAA0 : allocFn.locals.get c_al = some stdLayoutTy)
    (hIPtr : pc.env.fn_ptrs.get isNullName = some inPtr) (hIFrom : (pc.env.fnFromPtr (.Ptr (inPtr.widen none))).run = .ret (.ok isNullFn))
    (hIWf : Function.Wf T isNullFn pc.env.prog) (hILoc : isNullFn.localsValidSize T = true) (hIConv : func.calling_convention = isNullFn.calling_convention)
    (hIRet : isNullFn.locals.get isNullFn.ret = some .Bool) (hIArgs : isNullFn.args = [c_in]) (hIA0 : isNullFn.locals.get c_in = some stdThinRawTy)
    (hWPtr : pc.env.fn_ptrs.get writeName = some writePtr) (hWFrom : (pc.env.fnFromPtr (.Ptr (writePtr.widen none))).run = .ret (.ok writeFn))
    (hWWf : Function.Wf T writeFn pc.env.prog) (hWLoc : writeFn.localsValidSize T = true) (hWConv : func.calling_convention = writeFn.calling_convention)
    (hWRet : writeFn.locals.get writeFn.ret = some _root_.MiniRust.unitTy) (hWArgs : writeFn.args = [c_w0, c_w1]) (hWA0 : writeFn.locals.get c_w0 = some stdThinRawTy) (hWA1 : writeFn.locals.get c_w1 = some H_T.semInterp.resolvedTy.ty)
    (hFPtr : pc.env.fn_ptrs.get fromName = some fromPtr) (hFFrom : (pc.env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hFWf : Function.Wf T fromFn pc.env.prog) (hFLoc : fromFn.localsValidSize T = true) (hFConv : func.calling_convention = fromFn.calling_convention)
    (hFRet : fromFn.locals.get fromFn.ret = some boxSem.resolvedTy.ty) (hFArgs : fromFn.args = [c_fr]) (hFA0 : fromFn.locals.get c_fr = some stdThinRawTy)
    (hLayRetWf : stdLayoutTy.Wf T pc.env.prog) (hU8Wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hUnitWf : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hMax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    sglob.inv ∗
      lfn_spec pc TermPost layoutInnerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub) } ∗
      live_fn_spec pc.env TermPost allocFn (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty)) ∗
      (∀ (thin_ptr : ThinPointer (BasicProvenance Unit)),
        live_fn_spec pc.env TermPost isNullFn
          (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
          (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝))) ∗
      (∀ (inVal : MrValue) (dst_ptr : ThinPointer (BasicProvenance Unit)),
        live_fn_spec pc.env TermPost writeFn
          (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (inVal, H_T.semInterp.resolvedTy.ty)] ∧ al.isAligned dst_ptr.addr = true⌝ ∗
            live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty))
          (fun rv => iprop(⌜rv = unitValue⌝ ∗ live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) inVal H_T.semInterp.resolvedTy.ty))) ∗
      (∀ (inVal : MrValue) (ptr : ThinPointer (BasicProvenance Unit)),
        live_fn_spec pc.env TermPost fromFn
          (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝ ∗
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) inVal H_T.semInterp.resolvedTy.ty ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz))
          (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) inVal H_T.semInterp.resolvedTy.ty ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (boxNewCoreSpec H_T boxSem br MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ) := by
  have hvalid : validNonZstBoxLayout (boxRustLayoutOfSized sz al) = true :=
    validNonZstBoxLayout_of_sized_align sz al hsz_pos hal_lt hle_bound
  iintro ⟨#Hsglob, #HlayIn, #Hal, #HisNull, #Hwrite, #Hfrom⟩
  ihave #HlayLfn := sglob.prom4_layout_outer_lfn_spec hwide TermPost hcfg layoutFn layoutInnerFn
    layoutInnerName lay_retLoc lay_flagLoc lay_unitLoc lay_postBb lay_unlockBb
    hLayCacheWf hLayBb6 hLayBb7 hLayBb8 hLayRetWf hU8Wf hUnitWf hLLoc hMax1
    layInPtr hLayInPtr hLayInFrom hLayInWf hLayInLoc hLayInConv hLayInRet std_abi_self_layout hLayInArgs $$ []
  · isplitr; · iexact Hsglob
    rw [← hsz_eq, ← hal_eq]
    iexact HlayIn
  ihave #HlayLive := live_fn_spec_of_lfn_spec_noPool pc TermPost layoutFn
    (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) $$
    [HlayLfn]
  · rw [← hsz_eq, ← hal_eq]; iexact HlayLfn
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (boxNewCore_step_of_inner H_T boxSem br MSpecs TermPost x sz al Ψ hlay_el hvalid γt args) $$
    Hpre with ⟨%in_mv, %R, %harg, HR, Hback⟩
  imodintro
  ihave #HbnLive := std_live_fn_spec_boxNew_alloc hwide pc.env TermPost func layoutFn allocFn isNullFn writeFn fromFn
    layoutName allocName isNullName writeName fromName t2 t3 t4 t5 t6 t7 t8 t11 t12 t13 t14 t15 c_al c_in c_w0 c_w1 c_fr
    b0 b1 b3 b5 b7 b8 b10 b14 b16 b17 b18 b19 b21 layoutUb allocUb isNullUb writeUb fromUb
    b16_stmts b17_stmts b18_stmts b19_stmts b21_stmts
    boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty pointee sz al d in_mv
    hbox hmk hlay_pt hlay_el hno_el hcompat_el hwf hargs hret hstart ht_ge ht_nodup
    hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hft8 hft11 hft12 hft13 hft14 hft15
    hbb0 hbb16 hb16 hbb1 hbb17 hb17 hbb3 hbb18 hb18 hbb5 hbb8 hbb19 hb19 hbb10 hbb21 hb21 hbb14
    layPtr alPtr inPtr writePtr fromPtr
    hLPtr hLFrom hLWf hLLoc hLConv hLRet hLArgs
    hAPtr hAFrom hAWf hALoc hAConv hARet hAArgs hAA0
    hIPtr hIFrom hIWf hILoc hIConv hIRet hIArgs hIA0
    hWPtr hWFrom hWWf hWLoc hWConv hWRet hWArgs hWA0 hWA1
    hFPtr hFFrom hFWf hFLoc hFConv hFRet hFArgs hFA0 $$ [HlayLive Hal HisNull Hwrite Hfrom]
  · isplitr; · iexact HlayLive
    isplitr; · iexact Hal
    isplitr; · iexact HisNull
    isplitr; · iapply Hwrite $$ %in_mv
    iapply Hfrom $$ %in_mv
  iunfold live_fn_spec at HbnLive
  iunfold live_fn_wp at HbnLive
  iapply HbnLive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [] Hret Hargs Hdst [HR Hback Hpool Hcont]
  · ipureintro; exact hp
  · ipureintro; exact harg
  · iintro %rv %cth %hjmp HQ Hpts
    iapply threadWP_fupd
    ihave Hupd := Hback $$ [HQ HR]
    · iframe HQ HR
    imod Hupd with Hpost
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]
      · iexact Hpost
      · iexact Hpool

/-- Specialization of `boxNewExchangeMalloc_lfn_spec` directly to `boxHiTyRel H_T hsized`. -/
noncomputable abbrev boxNewBoxHiTyRelSpec
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (x : H_T.HiTy) (lay_T : RustLayout) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF :=
  boxNewCoreSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
    (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps) MSpecs TermPost x lay_T Ψ

end BoxNewSpecs

/-! ## Section 4: Shallow `<Box<T, Global> as Drop>::drop(&mut self)` (`shallowBoxDropCoreSpec`) -/

section ShallowBoxDropSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {pc : ProgCtx T}

/-- Physical `liveMutRefD`-backed `LFnSpec` for shallow `<Box<T, Global> as Drop>::drop(&mut self)`:
    absorbs/returns `NaPool γt (↑unsyncN)` and preserves `live_place_pts` + `live_place_inbounds`
    on `p_b` while freeing the moved-out heap allocation `p_heap` (`stackSlotTok ∗ live_place_pts_uninit`). -/
def shallowBoxDropLiveSpec (pc : ProgCtx T) (boxPointee : PointeeInfo) (boxTy innerTy : Ty)
    (p_b p_heap : MrPlace) : LFnSpec GF where
  Pre γt args := iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
    ⌜args = [(.Ptr p_b.ptr, mutRefTy boxPointee)] ∧
      p_b.ptr.metadata = none ∧ p_b.aligned = true ∧
      p_heap.ptr.thin_pointer.provenance = some (aid, ()) ∧
      p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
      0 < p_heap.ptr.thin_pointer.addr ∧
      al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
      innerTy.layout? T = some (.Sized sz al)⌝ ∗
    live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗
    live_place_inbounds T p_b (Target.ptrSize T) ∗
    stackSlotTok T aid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
    live_place_pts_uninit T pc.env p_heap (.own 1) innerTy ∗
    NaPool γt (↑unsyncN))
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗
    live_place_inbounds T p_b (Target.ptrSize T) ∗
    NaPool γt (↑unsyncN))

/-- `Plan §5.2.4 L684` `shallowBoxDropFnSpec` (`LFnSpec GF`) for `<Box<T, Global> as Drop>::drop`:
    frees the moved-out heap block and weakens `p_b` to `live_place_pts_uninit T pc.env p_b (.own 1) boxTy`,
    absorbing/returning `NaPool γt (↑unsyncN)`. -/
def shallowBoxDropCoreSpec (pc : ProgCtx T) (boxPointee : PointeeInfo) (boxTy innerTy : Ty)
    (p_b : MrPlace) : LFnSpec GF where
  Pre γt args := iprop(∃ (p_heap : MrPlace) (aid : AllocId) (sz : Size) (al : Align),
    ⌜args = [(.Ptr p_b.ptr, mutRefTy boxPointee)] ∧
      p_b.ptr.metadata = none ∧ p_b.aligned = true ∧
      p_heap.ptr.thin_pointer.provenance = some (aid, ()) ∧
      p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
      0 < p_heap.ptr.thin_pointer.addr ∧
      al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
      innerTy.layout? T = some (.Sized sz al)⌝ ∗
    live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗
    live_place_inbounds T p_b (Target.ptrSize T) ∗
    stackSlotTok T aid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
    live_place_pts_uninit T pc.env p_heap (.own 1) innerTy ∗
    NaPool γt (↑unsyncN))
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    live_place_pts_uninit T pc.env p_b (.own 1) boxTy ∗
    NaPool γt (↑unsyncN))

theorem shallowBoxDropCoreSpec_of_liveSpec (TermPost : TerminationInfo → IProp GF)
    (func : Function) (boxPointee : PointeeInfo) (boxTy innerTy : Ty) (p_b : MrPlace) :
    (∀ p_heap : MrPlace,
      lfn_spec pc TermPost func (shallowBoxDropLiveSpec pc boxPointee boxTy innerTy p_b p_heap)) ⊢@{IProp GF}
      lfn_spec pc TermPost func (shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b) := by
  unfold lfn_spec lfn_wp live_fn_wp
  iintro #Hall
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold shallowBoxDropCoreSpec at Hpre
  icases Hpre with ⟨%p_heap, %aid, %sz, %al, %hpure, Hpts, #Hinb, Htok, Hun, Hpool_unsync⟩
  ihave #Hspec := Hall $$ %p_heap
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpts Htok Hun Hpool_unsync Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold shallowBoxDropLiveSpec
      iexists aid, sz, al
      isplitr; · ipureintro; exact hpure
      iframe Hpts Hinb Htok Hun Hpool_unsync
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts_ret
    iunfold shallowBoxDropLiveSpec at Hpost
    icases Hpost with ⟨%hrv, Hpts_b, _, Hpool_u'⟩
    iapply Hcont $$ %rv %cth [] [Hpts_b Hpool_u' Hpool'] Hpts_ret
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold shallowBoxDropCoreSpec
        isplitr; · ipureintro; exact hrv
        isplitl [Hpts_b]
        · iapply live_place_pts_to_uninit pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy $$ Hpts_b
        · iexact Hpool_u'
      · iexact Hpool'

/-- Prove `shallowBoxDropLiveSpec` against Charon `0.1.340`/`0.1.341` `Box::drop` (`std_live_fn_spec_boxDrop`)
    for non-ZST `elemTy` (`0 < sz.bytes`). -/
theorem shallowBoxDropLive_lfn_spec
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn forValFn sizeFn castFn fromFn deallocFn : Function)
    (asPtrName forValName sizeName castName fromName deallocName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 c_asPtr c_forVal c_cast c_from c_da1 c_da2 c_da3 : LocalName)
    (b0 w1 b_asPtr w2 b_lay w3 b_size b_loop b_zst b_nz b_join w4 b_cast w5 b_from w6 b_dealloc b_ret : BbName)
    (uw1 uw2 uw3 uw4 uw5 uw6 : Option BbName) (w1_stmts w2_stmts w3_stmts w4_stmts w5_stmts w6_stmts : List MiniRust.Statement)
    (retagLay : Bool)
    (boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 : Ty) (elemPointee boxPointee : PointeeInfo)
    (p_b p_heap : MrPlace)
    (hdLay hdLay_u8 allocHead allocHead_u8 : TupleHeadLayout) (off1 off_u8 : Offset)
    (sz : Size) (al : Align) (d : Int)
    (asPtrPtr forValPtr sizePtr castPtr fromPtr deallocPtr : ThinPointer (BasicProvenance Unit))
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hwf_bx : boxTy.Wf T pc.env.prog)
    (hlay_pt : elemPointee.layout = .Sized sz al) (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (hsz_pos : 0 < sz.bytes) (hd : IsValidStdAlign d)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hal_br : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hu8br : u8BoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_u8, allocTy_u8)] hdLay_u8 none) (hal_u8 : allocTy_u8 = .Tuple [] allocHead_u8 none)
    (hlay_u8br : u8BoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee))
    (hft2 : func.locals.get t2 = some boxRawTy) (hft3 : func.locals.get t3 = some stdLayoutTy) (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some boxRawTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some u64Ty) (hft9 : func.locals.get t9 = some stdLayoutRefTy)
    (hft10 : func.locals.get t10 = some _root_.MiniRust.unitTy) (hft11 : func.locals.get t11 = some stdGlobalRefTy) (hft12 : func.locals.get t12 = some stdNonNullThinTy)
    (hft13 : func.locals.get t13 = some u8BoxRawTy) (hft14 : func.locals.get t14 = some boxRawTy) (hft15 : func.locals.get t15 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Deref (boxRawAddrExpr (ln 1) boxTy) boxRawTy)), .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2))], .Call (.Constant (.FnPointer asPtrName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t6)] (.Local t5) (some w1) uw1, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b_asPtr, .Regular⟩) (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t5) false])
    (hbbAsPtr : func.blocks.get b_asPtr = some ⟨[.Assign (.Local t4) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t5))), .StorageDead t6, .StorageDead t5], .Call (.Constant (.FnPointer forValName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t4)] (.Local t3) (some w2) uw2, .Regular⟩)
    (hbbW2 : func.blocks.get w2 = some ⟨w2_stmts, .Goto b_lay, .Regular⟩) (hw2 : w2_stmts = [] ∨ w2_stmts = [.Validate (.Local t3) false])
    (hbbLay : func.blocks.get b_lay = some ⟨[.StorageDead t4, .StorageLive t7, .StorageLive t8, .StorageLive t9, .Assign (.Local t9) (.AddrOf (.Local t3) (.Ref .Immutable stdLayoutPointee))], .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t9)] (.Local t8) (some w3) uw3, .Regular⟩)
    (hbbW3 : func.blocks.get w3 = some ⟨w3_stmts, .Goto b_size, .Regular⟩) (hw3 : w3_stmts = [] ∨ w3_stmts = [.Validate (.Local t8) false])
    (hbbSize : func.blocks.get b_size = some ⟨[], .Goto b_loop, .Regular⟩)
    (hbbLoop : func.blocks.get b_loop = some ⟨[.StorageDead t9, .Assign (.Local t7) (.BinOp (.Rel .Ne) (.Load (.Local t8)) (.Constant (.Int 0) u64Ty))], .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t7))) ⟨[(0, b_zst)]⟩ b_nz, .Regular⟩)
    (hbbNz : func.blocks.get b_nz = some ⟨[], .Goto b_join, .Regular⟩)
    (hbbJoin : func.blocks.get b_join = some ⟨[.StorageDead t8, .StorageLive t10, .StorageLive t11, .Assign (.Local t11) (.AddrOf (.Deref (boxRawAddrExpr (ln 1) boxTy) _root_.MiniRust.unitTy) (.Ref .Immutable unitPointee)), .StorageLive t12, .StorageLive t13, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t2))], .Call (.Constant (.FnPointer castName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t14)] (.Local t13) (some w4) uw4, .Regular⟩)
    (hbbW4 : func.blocks.get w4 = some ⟨w4_stmts, .Goto b_cast, .Regular⟩) (hw4 : w4_stmts = [] ∨ w4_stmts = [.Validate (.Local t13) false])
    (hbbCast : func.blocks.get b_cast = some ⟨[.StorageDead t14], .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t13)] (.Local t12) (some w5) uw5, .Regular⟩)
    (hbbW5 : func.blocks.get w5 = some ⟨w5_stmts, .Goto b_from, .Regular⟩) (hw5 : w5_stmts = [] ∨ w5_stmts = [.Validate (.Local t12) false])
    (hbbFrom : func.blocks.get b_from = some ⟨[.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] ++ (if retagLay then [.Validate (.Local t15) false] else []), .Call (.Constant (.FnPointer deallocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t11), .InPlace (.Local t12), .InPlace (.Local t15)] (.Local t10) (some w6) uw6, .Regular⟩)
    (hbbW6 : func.blocks.get w6 = some ⟨w6_stmts, .Goto b_dealloc, .Regular⟩) (hw6 : w6_stmts = [] ∨ w6_stmts = [.Validate (.Local t10) false])
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[.StorageDead t15, .StorageDead t12, .StorageDead t11, .StorageDead t10, .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t7, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (ha_ptr : pc.env.fn_ptrs.get asPtrName = some asPtrPtr) (ha_from : (pc.env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (ha_wf : Function.Wf T asPtrFn pc.env.prog) (ha_vsz : asPtrFn.localsValidSize T = true) (ha_conv : func.calling_convention = asPtrFn.calling_convention)
    (ha_ret : asPtrFn.locals.get asPtrFn.ret = some stdThinRawTy) (ha_args : asPtrFn.args = [c_asPtr]) (ha_a0 : asPtrFn.locals.get c_asPtr = some boxRawTy)
    (hfv_ptr : pc.env.fn_ptrs.get forValName = some forValPtr) (hfv_from : (pc.env.fnFromPtr (.Ptr (forValPtr.widen none))).run = .ret (.ok forValFn))
    (hfv_wf : Function.Wf T forValFn pc.env.prog) (hfv_vsz : forValFn.localsValidSize T = true) (hfv_conv : func.calling_convention = forValFn.calling_convention)
    (hfv_ret : forValFn.locals.get forValFn.ret = some stdLayoutTy) (hfv_args : forValFn.args = [c_forVal]) (hfv_a0 : forValFn.locals.get c_forVal = some stdThinRawTy)
    (hsz_ptr : pc.env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (pc.env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn pc.env.prog) (hsz_vsz : sizeFn.localsValidSize T = true) (hsz_conv : func.calling_convention = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty) (hsz_args : ∃ a, sizeFn.args = [a] ∧ sizeFn.locals.get a = some stdLayoutRefTy)
    (hc_ptr : pc.env.fn_ptrs.get castName = some castPtr) (hc_from : (pc.env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hc_wf : Function.Wf T castFn pc.env.prog) (hc_vsz : castFn.localsValidSize T = true) (hc_conv : func.calling_convention = castFn.calling_convention)
    (hc_ret : castFn.locals.get castFn.ret = some u8BoxRawTy) (hc_args : castFn.args = [c_cast]) (hc_a0 : castFn.locals.get c_cast = some boxRawTy)
    (hf_ptr : pc.env.fn_ptrs.get fromName = some fromPtr) (hf_from : (pc.env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hf_wf : Function.Wf T fromFn pc.env.prog) (hf_vsz : fromFn.localsValidSize T = true) (hf_conv : func.calling_convention = fromFn.calling_convention)
    (hf_ret : fromFn.locals.get fromFn.ret = some stdNonNullThinTy) (hf_args : fromFn.args = [c_from]) (hf_a0 : fromFn.locals.get c_from = some u8BoxRawTy)
    (hda_ptr : pc.env.fn_ptrs.get deallocName = some deallocPtr) (hda_from : (pc.env.fnFromPtr (.Ptr (deallocPtr.widen none))).run = .ret (.ok deallocFn))
    (hda_wf : Function.Wf T deallocFn pc.env.prog) (hda_vsz : deallocFn.localsValidSize T = true) (hda_conv : func.calling_convention = deallocFn.calling_convention)
    (hda_ret : deallocFn.locals.get deallocFn.ret = some _root_.MiniRust.unitTy) (hda_args : deallocFn.args = [c_da1, c_da2, c_da3])
    (hda_a1 : deallocFn.locals.get c_da1 = some stdGlobalRefTy) (hda_a2 : deallocFn.locals.get c_da2 = some stdNonNullThinTy) (hda_a3 : deallocFn.locals.get c_da3 = some stdLayoutTy) :
    (∀ heapPtr : Pointer (BasicProvenance Unit),
      ⌜heapPtr.metadata = none ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝ -∗
      live_fn_spec pc.env TermPost asPtrFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)) ∗
      live_fn_spec pc.env TermPost forValFn (fun args => iprop(⌜args = [(.Ptr (heapPtr.thin_pointer.widen none), stdThinRawTy)]⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) ∗
      live_fn_spec pc.env TermPost castFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]⌝)) ∗
      live_fn_spec pc.env TermPost fromFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], u8BoxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝))) ∗
      (∀ p_lay, live_fn_spec pc.env TermPost sizeFn (fun args => iprop(⌜args = [(.Ptr p_lay, stdLayoutRefTy)] ∧ p_lay.metadata = none ∧ 0 < p_lay.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_lay.thin_pointer.addr = true ∧ SpecInt.inBounds (p_lay.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗ live_place_pts T pc.env { ptr := p_lay, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p_lay, aligned := true } ⟨16⟩)) (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗ live_place_pts T pc.env { ptr := p_lay, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p_lay, aligned := true } ⟨16⟩))) ∗
      (∀ (aid : AllocId) (heapPtr : Pointer (BasicProvenance Unit)) (p_g : Pointer (BasicProvenance Unit)),
        ⌜heapPtr.metadata = none ∧ heapPtr.thin_pointer.provenance = some (aid, ()) ∧ 0 < heapPtr.thin_pointer.addr ∧ al.isAligned heapPtr.thin_pointer.addr = true⌝ -∗
        live_fn_spec pc.env TermPost deallocFn (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (heapPtr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗ live_place_pts T pc.env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) _root_.MiniRust.unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T pc.env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)) (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts T pc.env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) _root_.MiniRust.unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ⊢@{IProp GF}
      lfn_spec pc TermPost func (shallowBoxDropLiveSpec pc boxPointee boxTy elemTy p_b p_heap) := by
  iintro ⟨#HheapFns, #Hsz, #Hda⟩
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold shallowBoxDropLiveSpec at Hpre
  icases Hpre with ⟨%aid, %sz', %al',
    %⟨harg, hpb_meta, hpb_al, hhp_prov, hhp_meta, hhp_al_b, hhp_pos, hhp_al, hlay'⟩,
    Hpts, #Hinb, Htok, Hun, Hpool_unsync⟩
  rw [hlay_el] at hlay'; cases hlay'
  icases live_place_pts_extract_val_valid pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy $$ Hpts with ⟨Hpts, #Hv_box⟩
  ihave %⟨hhp_inb, hhp_nz⟩ := (show val_valid T pc.env (.Ptr p_heap.ptr) boxTy ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_heap.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ p_heap.ptr.thin_pointer.addr ≠ 0⌝ by
    rw [hbox]
    unfold stdBoxTy val_valid ptr_valid PtrType.safePointee
    iintro ⟨%hinb, _, %_, %_, %⟨_, _, _, hnz, _, _⟩⟩
    ipureintro; exact ⟨hinb, hnz⟩) $$ Hv_box
  let Back : MrValue → IProp GF := fun v' =>
    iprop(live_place_pts T pc.env p_b (.own 1) v' boxTy ∗ live_place_inbounds T p_b (Target.ptrSize T))
  have hpb_eq : ({ ptr := p_b.ptr, aligned := true } : MrPlace) = p_b := by
    cases p_b; dsimp at hpb_al; subst hpb_al; rfl
  have hhp_eq : ({ ptr := p_heap.ptr, aligned := true } : MrPlace) = p_heap := by
    cases p_heap; dsimp at hhp_al_b; subst hhp_al_b; rfl
  ihave #Hbd := std_live_fn_spec_boxDrop hwide hptrSize pc.env TermPost func asPtrFn forValFn sizeFn castFn fromFn deallocFn
    asPtrName forValName sizeName castName fromName deallocName
    t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 c_asPtr c_forVal c_cast c_from c_da1 c_da2 c_da3
    b0 w1 b_asPtr w2 b_lay w3 b_size b_loop b_zst b_nz b_join w4 b_cast w5 b_from w6 b_dealloc b_ret
    uw1 uw2 uw3 uw4 uw5 uw6 w1_stmts w2_stmts w3_stmts w4_stmts w5_stmts w6_stmts retagLay
    boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 elemPointee boxPointee hdLay hdLay_u8 allocHead allocHead_u8 off1 off_u8
    p_b.ptr p_heap.ptr sz al d aid Back
    asPtrPtr forValPtr sizePtr castPtr fromPtr deallocPtr
    hbox hmk hbx_lay hwf_bx hlay_pt hsz_pos hd hbr hal_br hlay_al hoff1 hlay_br hu8br hal_u8 hlay_u8br
    hwf hargs hret hstart ht_ge ht_nodup hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hft8 hft9 hft10 hft11 hft12 hft13 hft14 hft15
    hbb0 hbbW1 hw1 hbbAsPtr hbbW2 hw2 hbbLay hbbW3 hw3 hbbSize hbbLoop hbbNz hbbJoin hbbW4 hw4 hbbCast hbbW5 hw5 hbbFrom hbbW6 hw6 hbbDealloc hbbRet
    ha_ptr ha_from ha_wf ha_vsz ha_conv ha_ret ha_args ha_a0
    hfv_ptr hfv_from hfv_wf hfv_vsz hfv_conv hfv_ret hfv_args hfv_a0
    hsz_ptr hsz_from hsz_wf hsz_vsz hsz_conv hsz_ret hsz_args
    hc_ptr hc_from hc_wf hc_vsz hc_conv hc_ret hc_args hc_a0
    hf_ptr hf_from hf_wf hf_vsz hf_conv hf_ret hf_args hf_a0
    hda_ptr hda_from hda_wf hda_vsz hda_conv hda_ret hda_args hda_a1 hda_a2 hda_a3 $$ []
  · ihave ⟨#Ha, #Hfv, #Hc, #Hf⟩ := HheapFns $$ %p_heap.ptr []
    · ipureintro; exact ⟨hhp_meta, hhp_inb, hhp_nz⟩
    isplitr; · iexact Ha
    isplitr; · iexact Hfv
    isplitr; · iexact Hsz
    isplitr; · iexact Hc
    isplitr; · iexact Hf
    iintro %p_g
    iapply Hda $$ %aid %p_heap.ptr %p_g []
    ipureintro; exact ⟨hhp_meta, hhp_prov, hhp_pos, hhp_al⟩
  iunfold live_fn_spec at Hbd
  iunfold live_fn_wp at Hbd
  have hmut : liveMutRefD T pc.env boxTy (Target.ptrSize T) p_b (.Ptr p_heap.ptr) Back ⊣⊢@{IProp GF}
      (live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗
        live_place_inbounds T p_b (Target.ptrSize T)) := by
    unfold liveMutRefD mutRefHandle Back
    isplit
    · iintro ⟨⟨Hp, #Hi⟩, _⟩; iframe Hp Hi
    · iintro ⟨Hp, #Hi⟩
      isplitl [Hp]
      · isplitl [Hp]
        · iexact Hp
        · iexact Hi
      · iintro %v' ⟨Hp', #Hi'⟩; imodintro; iframe Hp' Hi'
  ihave Hmut := hmut.mpr $$ [Hpts]
  · iframe Hpts Hinb
  iapply Hbd $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hmut Htok Hun] Hret Hargs Hdst
    [Hpool_unsync Hpool Hcont]
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact ⟨harg, hpb_meta⟩
    isplitl [Hmut]; · rw [hpb_eq]; iexact Hmut
    isplitl [Htok]; · iexact Htok
    rw [hhp_eq]; iexact Hun
  · iintro %rv %cth %hjmp ⟨%hrv, Hmut'⟩ Hpts_ret
    icases (show liveMutRefD T pc.env boxTy (Target.ptrSize T) { ptr := p_b.ptr, aligned := true }
        (.Ptr p_heap.ptr) Back ⊢@{IProp GF}
        live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗
        live_place_inbounds T p_b (Target.ptrSize T) from by
      rw [hpb_eq]; exact hmut.mp) $$ Hmut' with ⟨Hpts', #Hinb'⟩
    iapply Hcont $$ %rv %cth [] [Hpts' Hpool_unsync Hpool] Hpts_ret
    · ipureintro; exact hjmp
    · isplitl [Hpts' Hpool_unsync]
      · iunfold shallowBoxDropLiveSpec
        isplitr; · ipureintro; exact hrv
        iframe Hpts' Hinb' Hpool_unsync
      · iexact Hpool

/-- Prove `shallowBoxDropCoreSpec` (`Plan §5.2.4 L684`) directly from `shallowBoxDropLive_lfn_spec`. -/
theorem shallowBoxDropCore_lfn_spec
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn forValFn sizeFn castFn fromFn deallocFn : Function)
    (asPtrName forValName sizeName castName fromName deallocName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 c_asPtr c_forVal c_cast c_from c_da1 c_da2 c_da3 : LocalName)
    (b0 w1 b_asPtr w2 b_lay w3 b_size b_loop b_zst b_nz b_join w4 b_cast w5 b_from w6 b_dealloc b_ret : BbName)
    (uw1 uw2 uw3 uw4 uw5 uw6 : Option BbName) (w1_stmts w2_stmts w3_stmts w4_stmts w5_stmts w6_stmts : List MiniRust.Statement)
    (retagLay : Bool)
    (boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 : Ty) (elemPointee boxPointee : PointeeInfo)
    (p_b : MrPlace)
    (hdLay hdLay_u8 allocHead allocHead_u8 : TupleHeadLayout) (off1 off_u8 : Offset)
    (sz : Size) (al : Align) (d : Int)
    (asPtrPtr forValPtr sizePtr castPtr fromPtr deallocPtr : ThinPointer (BasicProvenance Unit))
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hwf_bx : boxTy.Wf T pc.env.prog)
    (hlay_pt : elemPointee.layout = .Sized sz al) (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (hsz_pos : 0 < sz.bytes) (hd : IsValidStdAlign d)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hal_br : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hu8br : u8BoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_u8, allocTy_u8)] hdLay_u8 none) (hal_u8 : allocTy_u8 = .Tuple [] allocHead_u8 none)
    (hlay_u8br : u8BoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee))
    (hft2 : func.locals.get t2 = some boxRawTy) (hft3 : func.locals.get t3 = some stdLayoutTy) (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some boxRawTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some u64Ty) (hft9 : func.locals.get t9 = some stdLayoutRefTy)
    (hft10 : func.locals.get t10 = some _root_.MiniRust.unitTy) (hft11 : func.locals.get t11 = some stdGlobalRefTy) (hft12 : func.locals.get t12 = some stdNonNullThinTy)
    (hft13 : func.locals.get t13 = some u8BoxRawTy) (hft14 : func.locals.get t14 = some boxRawTy) (hft15 : func.locals.get t15 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Deref (boxRawAddrExpr (ln 1) boxTy) boxRawTy)), .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2))], .Call (.Constant (.FnPointer asPtrName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t6)] (.Local t5) (some w1) uw1, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b_asPtr, .Regular⟩) (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t5) false])
    (hbbAsPtr : func.blocks.get b_asPtr = some ⟨[.Assign (.Local t4) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t5))), .StorageDead t6, .StorageDead t5], .Call (.Constant (.FnPointer forValName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t4)] (.Local t3) (some w2) uw2, .Regular⟩)
    (hbbW2 : func.blocks.get w2 = some ⟨w2_stmts, .Goto b_lay, .Regular⟩) (hw2 : w2_stmts = [] ∨ w2_stmts = [.Validate (.Local t3) false])
    (hbbLay : func.blocks.get b_lay = some ⟨[.StorageDead t4, .StorageLive t7, .StorageLive t8, .StorageLive t9, .Assign (.Local t9) (.AddrOf (.Local t3) (.Ref .Immutable stdLayoutPointee))], .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t9)] (.Local t8) (some w3) uw3, .Regular⟩)
    (hbbW3 : func.blocks.get w3 = some ⟨w3_stmts, .Goto b_size, .Regular⟩) (hw3 : w3_stmts = [] ∨ w3_stmts = [.Validate (.Local t8) false])
    (hbbSize : func.blocks.get b_size = some ⟨[], .Goto b_loop, .Regular⟩)
    (hbbLoop : func.blocks.get b_loop = some ⟨[.StorageDead t9, .Assign (.Local t7) (.BinOp (.Rel .Ne) (.Load (.Local t8)) (.Constant (.Int 0) u64Ty))], .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t7))) ⟨[(0, b_zst)]⟩ b_nz, .Regular⟩)
    (hbbNz : func.blocks.get b_nz = some ⟨[], .Goto b_join, .Regular⟩)
    (hbbJoin : func.blocks.get b_join = some ⟨[.StorageDead t8, .StorageLive t10, .StorageLive t11, .Assign (.Local t11) (.AddrOf (.Deref (boxRawAddrExpr (ln 1) boxTy) _root_.MiniRust.unitTy) (.Ref .Immutable unitPointee)), .StorageLive t12, .StorageLive t13, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t2))], .Call (.Constant (.FnPointer castName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t14)] (.Local t13) (some w4) uw4, .Regular⟩)
    (hbbW4 : func.blocks.get w4 = some ⟨w4_stmts, .Goto b_cast, .Regular⟩) (hw4 : w4_stmts = [] ∨ w4_stmts = [.Validate (.Local t13) false])
    (hbbCast : func.blocks.get b_cast = some ⟨[.StorageDead t14], .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t13)] (.Local t12) (some w5) uw5, .Regular⟩)
    (hbbW5 : func.blocks.get w5 = some ⟨w5_stmts, .Goto b_from, .Regular⟩) (hw5 : w5_stmts = [] ∨ w5_stmts = [.Validate (.Local t12) false])
    (hbbFrom : func.blocks.get b_from = some ⟨[.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] ++ (if retagLay then [.Validate (.Local t15) false] else []), .Call (.Constant (.FnPointer deallocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t11), .InPlace (.Local t12), .InPlace (.Local t15)] (.Local t10) (some w6) uw6, .Regular⟩)
    (hbbW6 : func.blocks.get w6 = some ⟨w6_stmts, .Goto b_dealloc, .Regular⟩) (hw6 : w6_stmts = [] ∨ w6_stmts = [.Validate (.Local t10) false])
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[.StorageDead t15, .StorageDead t12, .StorageDead t11, .StorageDead t10, .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t7, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (ha_ptr : pc.env.fn_ptrs.get asPtrName = some asPtrPtr) (ha_from : (pc.env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (ha_wf : Function.Wf T asPtrFn pc.env.prog) (ha_vsz : asPtrFn.localsValidSize T = true) (ha_conv : func.calling_convention = asPtrFn.calling_convention)
    (ha_ret : asPtrFn.locals.get asPtrFn.ret = some stdThinRawTy) (ha_args : asPtrFn.args = [c_asPtr]) (ha_a0 : asPtrFn.locals.get c_asPtr = some boxRawTy)
    (hfv_ptr : pc.env.fn_ptrs.get forValName = some forValPtr) (hfv_from : (pc.env.fnFromPtr (.Ptr (forValPtr.widen none))).run = .ret (.ok forValFn))
    (hfv_wf : Function.Wf T forValFn pc.env.prog) (hfv_vsz : forValFn.localsValidSize T = true) (hfv_conv : func.calling_convention = forValFn.calling_convention)
    (hfv_ret : forValFn.locals.get forValFn.ret = some stdLayoutTy) (hfv_args : forValFn.args = [c_forVal]) (hfv_a0 : forValFn.locals.get c_forVal = some stdThinRawTy)
    (hsz_ptr : pc.env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (pc.env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn pc.env.prog) (hsz_vsz : sizeFn.localsValidSize T = true) (hsz_conv : func.calling_convention = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty) (hsz_args : ∃ a, sizeFn.args = [a] ∧ sizeFn.locals.get a = some stdLayoutRefTy)
    (hc_ptr : pc.env.fn_ptrs.get castName = some castPtr) (hc_from : (pc.env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hc_wf : Function.Wf T castFn pc.env.prog) (hc_vsz : castFn.localsValidSize T = true) (hc_conv : func.calling_convention = castFn.calling_convention)
    (hc_ret : castFn.locals.get castFn.ret = some u8BoxRawTy) (hc_args : castFn.args = [c_cast]) (hc_a0 : castFn.locals.get c_cast = some boxRawTy)
    (hf_ptr : pc.env.fn_ptrs.get fromName = some fromPtr) (hf_from : (pc.env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hf_wf : Function.Wf T fromFn pc.env.prog) (hf_vsz : fromFn.localsValidSize T = true) (hf_conv : func.calling_convention = fromFn.calling_convention)
    (hf_ret : fromFn.locals.get fromFn.ret = some stdNonNullThinTy) (hf_args : fromFn.args = [c_from]) (hf_a0 : fromFn.locals.get c_from = some u8BoxRawTy)
    (hda_ptr : pc.env.fn_ptrs.get deallocName = some deallocPtr) (hda_from : (pc.env.fnFromPtr (.Ptr (deallocPtr.widen none))).run = .ret (.ok deallocFn))
    (hda_wf : Function.Wf T deallocFn pc.env.prog) (hda_vsz : deallocFn.localsValidSize T = true) (hda_conv : func.calling_convention = deallocFn.calling_convention)
    (hda_ret : deallocFn.locals.get deallocFn.ret = some _root_.MiniRust.unitTy) (hda_args : deallocFn.args = [c_da1, c_da2, c_da3])
    (hda_a1 : deallocFn.locals.get c_da1 = some stdGlobalRefTy) (hda_a2 : deallocFn.locals.get c_da2 = some stdNonNullThinTy) (hda_a3 : deallocFn.locals.get c_da3 = some stdLayoutTy) :
    (∀ heapPtr : Pointer (BasicProvenance Unit),
      ⌜heapPtr.metadata = none ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝ -∗
      live_fn_spec pc.env TermPost asPtrFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)) ∗
      live_fn_spec pc.env TermPost forValFn (fun args => iprop(⌜args = [(.Ptr (heapPtr.thin_pointer.widen none), stdThinRawTy)]⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) ∗
      live_fn_spec pc.env TermPost castFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]⌝)) ∗
      live_fn_spec pc.env TermPost fromFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], u8BoxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝))) ∗
      (∀ p_lay, live_fn_spec pc.env TermPost sizeFn (fun args => iprop(⌜args = [(.Ptr p_lay, stdLayoutRefTy)] ∧ p_lay.metadata = none ∧ 0 < p_lay.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_lay.thin_pointer.addr = true ∧ SpecInt.inBounds (p_lay.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗ live_place_pts T pc.env { ptr := p_lay, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p_lay, aligned := true } ⟨16⟩)) (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗ live_place_pts T pc.env { ptr := p_lay, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p_lay, aligned := true } ⟨16⟩))) ∗
      (∀ (aid : AllocId) (heapPtr : Pointer (BasicProvenance Unit)) (p_g : Pointer (BasicProvenance Unit)),
        ⌜heapPtr.metadata = none ∧ heapPtr.thin_pointer.provenance = some (aid, ()) ∧ 0 < heapPtr.thin_pointer.addr ∧ al.isAligned heapPtr.thin_pointer.addr = true⌝ -∗
        live_fn_spec pc.env TermPost deallocFn (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (heapPtr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗ live_place_pts T pc.env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) _root_.MiniRust.unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T pc.env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)) (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts T pc.env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) _root_.MiniRust.unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ⊢@{IProp GF}
      lfn_spec pc TermPost func (shallowBoxDropCoreSpec pc boxPointee boxTy elemTy p_b) := by
  iintro #Hpre
  iapply shallowBoxDropCoreSpec_of_liveSpec TermPost func boxPointee boxTy elemTy p_b
  iintro %p_heap
  iapply (shallowBoxDropLive_lfn_spec hwide hptrSize TermPost func asPtrFn forValFn sizeFn castFn fromFn deallocFn
    asPtrName forValName sizeName castName fromName deallocName
    t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 c_asPtr c_forVal c_cast c_from c_da1 c_da2 c_da3
    b0 w1 b_asPtr w2 b_lay w3 b_size b_loop b_zst b_nz b_join w4 b_cast w5 b_from w6 b_dealloc b_ret
    uw1 uw2 uw3 uw4 uw5 uw6 w1_stmts w2_stmts w3_stmts w4_stmts w5_stmts w6_stmts retagLay
    boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 elemPointee boxPointee p_b p_heap hdLay hdLay_u8 allocHead allocHead_u8 off1 off_u8
    sz al d asPtrPtr forValPtr sizePtr castPtr fromPtr deallocPtr
    hbox hmk hbx_lay hwf_bx hlay_pt hlay_el hsz_pos hd hbr hal_br hlay_al hoff1 hlay_br hu8br hal_u8 hlay_u8br
    hwf hargs hret hstart ht_ge ht_nodup hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hft8 hft9 hft10 hft11 hft12 hft13 hft14 hft15
    hbb0 hbbW1 hw1 hbbAsPtr hbbW2 hw2 hbbLay hbbW3 hw3 hbbSize hbbLoop hbbNz hbbJoin hbbW4 hw4 hbbCast hbbW5 hw5 hbbFrom hbbW6 hw6 hbbDealloc hbbRet
    ha_ptr ha_from ha_wf ha_vsz ha_conv ha_ret ha_args ha_a0
    hfv_ptr hfv_from hfv_wf hfv_vsz hfv_conv hfv_ret hfv_args hfv_a0
    hsz_ptr hsz_from hsz_wf hsz_vsz hsz_conv hsz_ret hsz_args
    hc_ptr hc_from hc_wf hc_vsz hc_conv hc_ret hc_args hc_a0
    hf_ptr hf_from hf_wf hf_vsz hf_conv hf_ret hf_args hf_a0
    hda_ptr hda_from hda_wf hda_vsz hda_conv hda_ret hda_args hda_a1 hda_a2 hda_a3) $$ Hpre

end ShallowBoxDropSpecs

/-! ## Section 5: Full `Box<T>` `drop_glue` (`boxDropGlueCoreSpec`) -/

section BoxDropGlueUnpack

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- High-level `LFnSpec` for `<Box<T, Global> as Destruct>::drop_glue` over
    `H_box := boxHiTyRelWithSem H_T boxSem br`:
    - `Pre` takes `H_box.ownHiPlace γt p_b x v_box`, `live_place_inbounds T p_b (Target.ptrSize T)`,
      `NaPool γt (↑unsyncN)`, and `wpWith (MSpecs γt) ⊤ TermPost (H_box.dropItree x) Ψ`.
    - `Post` returns `H_box.deinitPlace p_b ∗ NaPool γt (↑unsyncN) ∗ Ψ ()`. -/
noncomputable def boxDropGlueCoreSpec (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ (v_box : LLBCVal),
    ⌜args = [(.Ptr p_b.ptr, .Ptr callerPtrTy)] ∧
      p_b.ptr.metadata = none ∧ p_b.aligned = true ∧
      p_b.ptr.thin_pointer.addr ≠ 0⌝ ∗
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ∗
    live_place_inbounds T p_b (Target.ptrSize T) ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost ((boxHiTyRelWithSem H_T boxSem br).dropItree x) Ψ)
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    (boxHiTyRelWithSem H_T boxSem br).deinitPlace p_b ∗
    NaPool γt (↑unsyncN) ∗
    Ψ ())

/-- Specialization of `boxDropGlueCoreSpec` to `boxHiTyRel H_T hsized`. -/
noncomputable abbrev boxDropGlueBoxHiTyRelSpec
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF) : LFnSpec GF :=
  boxDropGlueCoreSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
    (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps) callerPtrTy MSpecs TermPost p_b x Ψ

/-- Compositional unpacker for `boxDropGlueCoreSpec.Pre`: splits `(boxHiTyRelWithSem ...).ownHiPlace`
    into `(p_heap, aid, sz, al, v_in, box_pts, stackSlotTok, H_T.ownHiPlace)` ready either for
    `H_T.drop_glue` + `shallowBoxDropCoreSpec` or for `[HiPureDrop H_T]` `std_live_fn_spec_boxDropGlue`. -/
theorem boxDropGlue_unpack_ownHiPlace
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (aid : AllocId) (sz : Size) (al : Align) (v_in : LLBCVal),
        ⌜v_box = .box p_heap v_in ∧
          p_heap.ptr.thin_pointer.provenance = some (aid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧ al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        stackSlotTok T aid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        H_T.ownHiPlace γt p_heap x v_in := by
  unfold HiTyRel.ownHiPlace
  dsimp only [boxHiTyRelWithSem, boxOwnRel]
  cases v_box with
  | box p_heap v_in =>
    iintro ⟨Hown, Hpl⟩
    icases (br.ownPlace_iff γt p_b (.box p_heap v_in)).mp $$ Hpl with Hpl'
    iunfold boxOwnPlace at Hpl'; iunfold boxInnerSlot at Hpl'
    icases Hpl' with ⟨Hpts, %aid, %sz, %al, %⟨hprov, hmeta, hal_b, hpos, hal_p, hlay⟩, Htok, Hpl_in⟩
    iexists p_heap, aid, sz, al, v_in
    isplitr; · ipureintro; exact ⟨rfl, hprov, hmeta, hal_b, hpos, hal_p, hlay⟩
    isplitl [Hpts]; · iexact Hpts
    isplitl [Htok]; · iexact Htok
    iframe Hown Hpl_in
  | _ =>
    iintro ⟨%hf, _⟩; exact False.elim hf

end BoxDropGlueUnpack

section BoxDropGlueSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Prove `boxDropGlueCoreSpec` for any `[HiPureDrop H_T]` leaf element type against Charon
    `Box<T>::DropGlue` (`std_live_fn_spec_boxDropGlue`), taking the `live_fn_spec` for `Box::drop`
    (`std_live_fn_spec_boxDrop`) and framing `NaPool γt (↑unsyncN)` + `Ψ ()` across the call! -/
theorem boxDropGlueCore_pureDrop_lfn_spec
    (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T]
    (boxSem : SemTyInterp T GF pc) (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF)
    (func boxDropFn : Function) (boxDropName : FnName)
    (t2 t3 t4 t5 t6 c_bd : LocalName) (b0 b1 b_after6 w1 b_afterCall b_ret : BbName)
    (uw_call : Option BbName) (w1_stmts : List MiniRust.Statement)
    (boxRawTy allocTy : Ty) (elemPointee boxPointee : PointeeInfo) (callerPtrTy : PtrType)
    (hdLay allocHead : TupleHeadLayout) (off1 : Offset) (sz : Size) (al : Align)
    (boxDropPtr : ThinPointer (BasicProvenance Unit))
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (hbx_inh : boxPointee.inhabited = true) (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hbox : boxSem.resolvedTy.ty = stdBoxTy elemPointee)
    (hmk : elemPointee.layout.metaKind = .None)
    (hwf_bx : boxSem.resolvedTy.ty.Wf T pc.env.prog)
    (hwf_br : boxRawTy.Wf T pc.env.prog) (hwf_nn : (nonNullTy .None).Wf T pc.env.prog)
    (hlay_pt : elemPointee.layout = .Sized sz al)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hal_br : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6], compare (ln 2) t ≠ .gt) (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6].Nodup)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee)) (hft2 : func.locals.get t2 = some (mutRefTy boxPointee))
    (hft3 : func.locals.get t3 = some _root_.MiniRust.unitTy) (hft4 : func.locals.get t4 = some (mutRefTy boxPointee)) (hft5 : func.locals.get t5 = some _root_.MiniRust.unitTy) (hft6 : func.locals.get t6 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Field (.Deref (boxRawAddrExpr (ln 1) boxSem.resolvedTy.ty) boxRawTy) 0))), .PlaceMention (.Deref (.Load (.Local t6)) H_T.semInterp.resolvedTy.ty)], .Goto b_after6, .Regular⟩)
    (hbbAfter6 : func.blocks.get b_after6 = some ⟨[.Assign (.Local t2) (.AddrOf (.Deref (.Load (.Local (ln 1))) boxSem.resolvedTy.ty) (.Ref .Mutable boxPointee))], .Call (.Constant (.FnPointer boxDropName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t2)] (.Local t3) (some w1) uw_call, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b_afterCall, .Regular⟩) (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t3) false])
    (hbbAfterCall : func.blocks.get b_afterCall = some ⟨[.PlaceMention (.Deref (boxRawAddrExpr (ln 1) boxSem.resolvedTy.ty) _root_.MiniRust.unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Return, .Regular⟩)
    (hbd_ptr : pc.env.fn_ptrs.get boxDropName = some boxDropPtr) (hbd_from : (pc.env.fnFromPtr (.Ptr (boxDropPtr.widen none))).run = .ret (.ok boxDropFn))
    (hbd_wf : Function.Wf T boxDropFn pc.env.prog) (hbd_vsz : boxDropFn.localsValidSize T = true) (hbd_conv : func.calling_convention = boxDropFn.calling_convention)
    (hbd_ret : boxDropFn.locals.get boxDropFn.ret = some _root_.MiniRust.unitTy) (hbd_args : boxDropFn.args = [c_bd]) (hbd_a0 : boxDropFn.locals.get c_bd = some (mutRefTy boxPointee)) :
    (∀ (p_box heapPtr : Pointer (BasicProvenance Unit)) (aid : AllocId) (Back : MrValue → IProp GF),
      ⌜p_box.metadata = none ∧ p_box.thin_pointer.addr ≠ 0 ∧
        (Target.ptrAlign T).isAligned p_box.thin_pointer.addr = true ∧
        heapPtr.metadata = none ∧ 0 < heapPtr.thin_pointer.addr ∧
        al.isAligned heapPtr.thin_pointer.addr = true ∧
        heapPtr.thin_pointer.provenance = some (aid, ())⌝ -∗
      live_fn_spec pc.env TermPost boxDropFn
        (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy boxPointee)] ∧ p_box.metadata = none⌝ ∗
          liveMutRefD T pc.env boxSem.resolvedTy.ty (Target.ptrSize T) { ptr := p_box, aligned := true } (.Ptr heapPtr) Back ∗
          stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := heapPtr, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          liveMutRefD T pc.env boxSem.resolvedTy.ty (Target.ptrSize T) { ptr := p_box, aligned := true } (.Ptr heapPtr) Back))) ⊢@{IProp GF}
      lfn_spec pc TermPost func (boxDropGlueCoreSpec H_T boxSem br callerPtrTy MSpecs TermPost p_b x Ψ) := by
  iintro #HdropLive
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold boxDropGlueCoreSpec at Hpre
  icases Hpre with ⟨%v_box, %⟨harg, hpb_meta, hpb_al, hpb_nz⟩, Hhi_box, #Hinb_b, Hpool_unsync, Hwp⟩
  icases (boxDropGlue_unpack_ownHiPlace H_T boxSem br γt p_b x v_box) $$ Hhi_box with
    ⟨%p_heap, %aid, %sz', %al', %v_in, %⟨_, hhp_prov, hhp_meta, hhp_al, hhp_pos, hhp_al_ok, hlay'⟩,
      Hpts_b, Htok_heap, Hhi_in⟩
  rw [hlay_el] at hlay'; cases hlay'
  icases (H_T.hi_load_val_hiPlace γt p_heap x v_in br.innerSized) $$ Hhi_in with
    ⟨%inner_mv, Hpts_in, _, _⟩
  icases live_place_pts_extract_layout pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty $$ Hpts_b with
    ⟨%bsz, %bal, %⟨hlay_bx_eq, _, hpb_al_ok, _⟩, Hpts_b⟩
  have hbx_al_eq : bal = Target.ptrAlign T := by
    have hbx_lay0 : boxSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
      rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
    rw [hbx_lay0] at hlay_bx_eq; cases hlay_bx_eq; rfl
  have hpb_ptr_al : (Target.ptrAlign T).isAligned p_b.ptr.thin_pointer.addr = true := hbx_al_eq ▸ hpb_al_ok
  iapply threadWP_fupd
  ihave Hwp' :=
    (show wpWith (MSpecs γt) ⊤ TermPost ((boxHiTyRelWithSem H_T boxSem br).dropItree x) Ψ ⊢@{IProp GF}
        |={⊤}=> Ψ () by
      change wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Ψ ⊢@{IProp GF} |={⊤}=> Ψ ()
      rw [hd.dropItree_eq x, wpWith_pure]) $$ Hwp
  imod Hwp' with Hψ
  imodintro
  let Back0 : MrValue → IProp GF := fun v' =>
    iprop(live_place_pts T pc.env p_b (.own 1) v' boxSem.resolvedTy.ty ∗ live_place_inbounds T p_b (Target.ptrSize T))
  have hpb_eq : ({ ptr := p_b.ptr, aligned := true } : MrPlace) = p_b := by
    cases p_b; dsimp at hpb_al; subst hpb_al; rfl
  have hhp_eq : ({ ptr := p_heap.ptr, aligned := true } : MrPlace) = p_heap := by
    cases p_heap; dsimp at hhp_al; subst hhp_al; rfl
  ihave #Hbd := HdropLive $$ %p_b.ptr %p_heap.ptr %aid
    %(fun w => liveMutRefD T pc.env boxSem.resolvedTy.ty (Target.ptrSize T) { ptr := p_b.ptr, aligned := true } w Back0) []
  · ipureintro; exact ⟨hpb_meta, hpb_nz, hpb_ptr_al, hhp_meta, hhp_pos, hhp_al_ok, hhp_prov⟩
  ihave #Hdg := std_live_fn_spec_boxDropGlue hwide pc.env TermPost func boxDropFn boxDropName
    t2 t3 t4 t5 t6 c_bd b0 b1 b_after6 w1 b_afterCall b_ret uw_call w1_stmts
    boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty boxRawTy allocTy elemPointee boxPointee callerPtrTy
    hdLay allocHead off1 p_b.ptr p_heap.ptr sz al aid inner_mv Back0 boxDropPtr
    hcaller_mk hpb_nz hpb_ptr_al hbx_inh hbox hmk hbx_lay hwf_bx hwf_br hwf_nn hlay_pt hlay_el
    hbr hal_br hlay_al hoff1 hlay_br hwf hargs hret hstart ht_ge ht_nodup
    hf0 hf1 hft2 hft3 hft4 hft5 hft6 hbb0 hbb1 hbbAfter6 hbbW1 hw1 hbbAfterCall hbbRet
    hbd_ptr hbd_from hbd_wf hbd_vsz hbd_conv hbd_ret hbd_args hbd_a0 $$ Hbd
  have hmut : liveMutRefD T pc.env boxSem.resolvedTy.ty (Target.ptrSize T) p_b (.Ptr p_heap.ptr) Back0 ⊣⊢@{IProp GF}
      (live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        live_place_inbounds T p_b (Target.ptrSize T)) := by
    unfold liveMutRefD mutRefHandle Back0
    isplit
    · iintro ⟨⟨Hp, #Hi⟩, _⟩; iframe Hp Hi
    · iintro ⟨Hp, #Hi⟩
      isplitl [Hp]
      · isplitl [Hp]
        · iexact Hp
        · iexact Hi
      · iintro %v' ⟨Hp', #Hi'⟩; imodintro; iframe Hp' Hi'
  ihave Hmut := hmut.mpr $$ [Hpts_b]
  · iframe Hpts_b Hinb_b
  iunfold live_fn_spec at Hdg
  iunfold live_fn_wp at Hdg
  iapply Hdg $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hmut Htok_heap Hpts_in] Hret Hargs Hdst
    [Hpool_unsync Hψ Hpool Hcont]
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact ⟨harg, hpb_meta⟩
    isplitl [Hmut]; · rw [hpb_eq]; iexact Hmut
    isplitl [Htok_heap]; · iexact Htok_heap
    rw [hhp_eq]; iexact Hpts_in
  · iintro %rv %cth %hjmp ⟨%hrv, Hmut'⟩ Hpts_ret
    icases (show liveMutRefD T pc.env boxSem.resolvedTy.ty (Target.ptrSize T) { ptr := p_b.ptr, aligned := true }
        (.Ptr p_heap.ptr) Back0 ⊢@{IProp GF}
        live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        live_place_inbounds T p_b (Target.ptrSize T) from by
      rw [hpb_eq]; exact hmut.mp) $$ Hmut' with ⟨Hpts_b', _⟩
    iapply Hcont $$ %rv %cth [] [Hpts_b' Hpool_unsync Hψ Hpool] Hpts_ret
    · ipureintro; exact hjmp
    · isplitl [Hpts_b' Hpool_unsync Hψ]
      · iunfold boxDropGlueCoreSpec
        isplitr; · ipureintro; exact hrv
        isplitl [Hpts_b']
        · dsimp only [HiTyRel.deinitPlace, boxHiTyRelWithSem]
          iapply live_place_pts_to_uninit pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty $$ Hpts_b'
        · iframe Hpool_unsync Hψ
      · iexact Hpool

end BoxDropGlueSpecs

section BoxDropGlueCompose

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Compositional helper for non-pure-drop `T` (`Box<T>::drop_glue` invoking `T::drop_glue`
    then `Box::drop`): feeds `boxDropGlueCoreSpec.Pre` into an element destructor wand on
    `p_heap`, producing `shallowBoxDropCoreSpec.Pre` + `Ψ ()` ready for `shallowBoxDropCore_lfn_spec`! -/
theorem boxDropGlue_compose_step
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF)
    (boxPointee : PointeeInfo) (γt : LLBCThreadId) (args : SpecList (MrValue × Ty))
    (hElemDrop : ∀ (p_heap : MrPlace) (v_in : LLBCVal),
      H_T.ownHiPlace γt p_heap x v_in ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Ψ ⊢@{IProp GF}
        |={⊤}=>
          live_place_pts_uninit T pc.env p_heap (.own 1) H_T.semInterp.resolvedTy.ty ∗
          NaPool γt (↑unsyncN) ∗ Ψ ()) :
    (boxDropGlueCoreSpec H_T boxSem br callerPtrTy MSpecs TermPost p_b x Ψ).Pre γt args ⊢@{IProp GF}
      |={⊤}=>
        (shallowBoxDropCoreSpec pc boxPointee boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty p_b).Pre
          γt [(.Ptr p_b.ptr, mutRefTy boxPointee)] ∗ Ψ () := by
  iunfold boxDropGlueCoreSpec
  iintro ⟨%v_box, %⟨_, hpb_meta, hpb_al, _⟩, Hhi_box, #Hinb_b, Hpool, Hwp⟩
  icases (boxDropGlue_unpack_ownHiPlace H_T boxSem br γt p_b x v_box) $$ Hhi_box with
    ⟨%p_heap, %aid, %sz, %al, %v_in, %⟨_, hhp_prov, hhp_meta, hhp_al, hhp_pos, hhp_al_ok, hlay⟩,
      Hpts_b, Htok_heap, Hhi_in⟩
  have hElem' : H_T.ownHiPlace γt p_heap x v_in ∗ NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost ((boxHiTyRelWithSem H_T boxSem br).dropItree x) Ψ ⊢@{IProp GF}
      |={⊤}=> live_place_pts_uninit T pc.env p_heap (.own 1) H_T.semInterp.resolvedTy.ty ∗
        NaPool γt (↑unsyncN) ∗ Ψ () := hElemDrop p_heap v_in
  ihave Hupd := hElem' $$ [Hhi_in Hpool Hwp]
  · iframe Hhi_in Hpool Hwp
  imod Hupd with ⟨Hun_heap, Hpool', Hψ⟩
  imodintro
  isplitl [Hpts_b Htok_heap Hun_heap Hpool']
  · iunfold shallowBoxDropCoreSpec
    iexists p_heap, aid, sz, al
    isplitr
    · ipureintro; exact ⟨rfl, hpb_meta, hpb_al, hhp_prov, hhp_meta, hhp_al, hhp_pos, hhp_al_ok, hlay⟩
    iframe Hpts_b Hinb_b Htok_heap Hun_heap Hpool'
  · iexact Hψ

end BoxDropGlueCompose

section BoxDropGlueMono

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem boxDropGlueCoreSpec_mono
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_b : MrPlace) (x : H_T.HiTy) (Ψ₁ Ψ₂ : Unit → IProp GF)
    (hback : Ψ₂ () ⊢@{IProp GF} Ψ₁ ()) (hfwd : Ψ₁ () ⊢@{IProp GF} Ψ₂ ()) :
    lfn_spec pc TermPost func (boxDropGlueCoreSpec H_T boxSem br callerPtrTy MSpecs TermPost p_b x Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func (boxDropGlueCoreSpec H_T boxSem br callerPtrTy MSpecs TermPost p_b x Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args
    iunfold boxDropGlueCoreSpec
    iintro ⟨%v_box, %ha, Hhi, #Hinb, Hpool, Hwp⟩
    iexists v_box
    isplitr; · ipureintro; exact ha
    isplitl [Hhi]; · iexact Hhi
    isplitr; · iexact Hinb
    isplitl [Hpool]; · iexact Hpool
    iapply (wpWith_wand (MSpecs := MSpecs γt)) $$ [] Hwp
    iintro %u Hu; cases u; iapply hback; iexact Hu
  · intro γt rv
    iunfold boxDropGlueCoreSpec
    iintro ⟨%hrv, Hdeinit, Hpool, Hψ⟩
    isplitr; · ipureintro; exact hrv
    isplitl [Hdeinit]; · iexact Hdeinit
    isplitl [Hpool]; · iexact Hpool
    iapply hfwd; iexact Hψ

end BoxDropGlueMono

/-! ## Section 6: `Box<T>` Deref, Borrow, & Into-Inner Layer-2 Bridges -/

section BoxDerefAndIntoInnerBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- **Shared Deref Bridge (`box_deref_shr_bridge`)**:
    unwraps `(boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box`
    (matching `.box p_heap u_in`), exposing `H_T.shrHiPlace γt q p_heap x w u_in` together with
    the exact 0-step restoration wand. -/
theorem box_deref_shr_bridge
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (q : Qp) (p_b : MrPlace)
    (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (u_in : LLBCVal),
        ⌜u_box = .box p_heap u_in⌝ ∗
        H_T.shrHiPlace γt q p_heap x w u_in ∗
        (H_T.shrHiPlace γt q p_heap x w u_in -∗
          (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box) := by
  cases u_box with
  | box p_heap u_in =>
    iintro Hshr
    iexists p_heap, u_in
    isplitr; · ipureintro; rfl
    exact box_shrHiPlace_acc_withSem H_T boxSem br γt q p_b p_heap x w u_in
  | _ =>
    unfold HiTyRel.shrHiPlace
    dsimp only [boxHiTyRelWithSem, boxShrRel]
    iintro ⟨%hf, _⟩; exact False.elim hf

/-- `wpWith`-coupled shared deref bridge (`box_deref_itree x` -> `|={M}=> Ψ x`). -/
theorem box_deref_shr_wpWith_bridge
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (q : Qp) (p_b : MrPlace)
    (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal) (Ψ : H_T.HiTy → IProp GF) :
    (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box ∗
      wpWith MSpecs M TermPost (box_deref_itree (Eff := Eff) x) Ψ ⊢@{IProp GF}
      |={M}=> ∃ (p_heap : MrPlace) (u_in : LLBCVal),
        ⌜u_box = .box p_heap u_in⌝ ∗
        H_T.shrHiPlace γt q p_heap x w u_in ∗
        (H_T.shrHiPlace γt q p_heap x w u_in -∗
          (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box) ∗
        Ψ x := by
  iintro ⟨Hshr, Hwp⟩
  ihave Hwp' :=
    (show wpWith MSpecs M TermPost (box_deref_itree (Eff := Eff) x) Ψ ⊢@{IProp GF} |={M}=> Ψ x by
      rw [box_deref_itree, wpWith_pure]) $$ Hwp
  imod Hwp' with Hψ
  icases (box_deref_shr_bridge H_T boxSem br γt q p_b x w u_box) $$ Hshr with
    ⟨%p_heap, %u_in, %heq, Hshr_in, Hback⟩
  imodintro
  iexists p_heap, u_in
  isplitr; · ipureintro; exact heq
  iframe Hshr_in Hback Hψ

/-- **Mutable Deref + Give-Back Bridge (`box_deref_mut_give_back_bridge`)**:
    unwraps `(boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box` into
    `H_T.ownHiPlace γt p_heap x v_in` and a polymorphic give-back wand
    `∀ x' v_in', H_T.ownHiPlace γt p_heap x' v_in' -∗ (boxHiTyRelWithSem ...).ownHiPlace γt p_b x' (.box p_heap v_in')`. -/
theorem box_deref_mut_give_back_bridge
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (v_in : LLBCVal),
        ⌜v_box = .box p_heap v_in⌝ ∗
        H_T.ownHiPlace γt p_heap x v_in ∗
        (∀ (x' : H_T.HiTy) (v_in' : LLBCVal),
          H_T.ownHiPlace γt p_heap x' v_in' -∗
          (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x' (.box p_heap v_in')) := by
  cases v_box with
  | box p_heap v_in =>
    iintro Hown
    iexists p_heap, v_in
    isplitr; · ipureintro; rfl
    exact box_ownHiPlace_acc_withSem H_T boxSem br γt p_b p_heap x v_in
  | _ =>
    unfold HiTyRel.ownHiPlace
    dsimp only [boxHiTyRelWithSem, boxOwnRel]
    iintro ⟨%hf, _⟩; exact False.elim hf

/-- `wpWith`-coupled mutable deref + give-back bridge over `box_deref_mut_itree x`. -/
theorem box_deref_mut_wpWith_give_back
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) H_T.HiTy)) → IProp GF) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ∗
      wpWith MSpecs M TermPost (box_deref_mut_itree (Eff := Eff) x) Ψ ⊢@{IProp GF}
      |={M}=> ∃ (p_heap : MrPlace) (v_in : LLBCVal),
        ⌜v_box = .box p_heap v_in⌝ ∗
        H_T.ownHiPlace γt p_heap x v_in ∗
        (∀ (x' : H_T.HiTy) (v_in' : LLBCVal),
          H_T.ownHiPlace γt p_heap x' v_in' -∗
          wpWith MSpecs M TermPost (pure x') (fun x'' =>
            (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x'' (.box p_heap v_in'))) ∗
        Ψ (x, fun x' => pure x') := by
  iintro ⟨Hown, Hwp⟩
  ihave Hwp' :=
    (show wpWith MSpecs M TermPost (box_deref_mut_itree (Eff := Eff) x) Ψ ⊢@{IProp GF}
        |={M}=> Ψ (x, fun x' => pure x') by
      rw [box_deref_mut_itree, wpWith_pure]) $$ Hwp
  imod Hwp' with Hψ
  icases (box_deref_mut_give_back_bridge H_T boxSem br γt p_b x v_box) $$ Hown with
    ⟨%p_heap, %v_in, %heq, Hown_in, Hback⟩
  imodintro
  iexists p_heap, v_in
  isplitr; · ipureintro; exact heq
  isplitl [Hown_in]; · iexact Hown_in
  isplitl [Hback]
  · iintro %x' %v_in' Hown_in'
    rw [wpWith_pure]
    imodintro
    iapply Hback $$ %x' %v_in' Hown_in'
  · iexact Hψ

/-- **Move-Out / `into_inner` Bridge (`box_into_inner_bridge`)**:
    unwraps `(boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box` into:
    - the moved-out inner `H_T.hiOwnVal γt x inner_mv ∗ val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty`,
    - outer `Box` pointer `live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty`, and
    - deinitialized heap backing `stackSlotTok T aid .Heap ... ∗ live_place_pts_uninit T pc.env p_heap (.own 1) ...`
      ready for `shallowBoxDropCoreSpec`! -/
theorem box_into_inner_bridge
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (aid : AllocId) (sz : Size) (al : Align) (inner_mv : MrValue),
        ⌜p_heap.ptr.thin_pointer.provenance = some (aid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧
          al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        H_T.hiOwnVal γt x inner_mv ∗
        val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
        live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        stackSlotTok T aid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        live_place_pts_uninit T pc.env p_heap (.own 1) H_T.semInterp.resolvedTy.ty := by
  iintro Hhi_box
  icases (boxDropGlue_unpack_ownHiPlace H_T boxSem br γt p_b x v_box) $$ Hhi_box with
    ⟨%p_heap, %aid, %sz, %al, %v_in, %⟨_, hprov, hmeta, hal_b, hpos, hal_p, hlay⟩,
      Hpts_b, Htok, Hhi_in⟩
  icases (H_T.hi_load_val_hiPlace γt p_heap x v_in br.innerSized) $$ Hhi_in with
    ⟨%inner_mv, Hpts_in, #Hv_in, Hown_val⟩
  iexists p_heap, aid, sz, al, inner_mv
  isplitr; · ipureintro; exact ⟨hprov, hmeta, hal_b, hpos, hal_p, hlay⟩
  isplitl [Hown_val]; · iexact Hown_val
  isplitr; · iexact Hv_in
  isplitl [Hpts_b]; · iexact Hpts_b
  isplitl [Htok]; · iexact Htok
  iapply live_place_pts_to_uninit pc.env p_heap (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ Hpts_in

/-- `wpWith`-coupled move-out bridge over `box_into_inner_itree x`, producing `shallowBoxDropCoreSpec.Pre`
    alongside the moved-out `H_T.hiOwnVal γt x inner_mv ∗ Ψ x`. -/
theorem box_into_inner_wpWith_shallowDrop_bridge
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (boxPointee : PointeeInfo)
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal)
    (Ψ : H_T.HiTy → IProp GF)
    (hpb_meta : p_b.ptr.metadata = none) (hpb_al : p_b.aligned = true) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ∗
      live_place_inbounds T p_b (Target.ptrSize T) ∗
      NaPool γt (↑unsyncN) ∗
      wpWith MSpecs M TermPost (box_into_inner_itree (Eff := Eff) x) Ψ ⊢@{IProp GF}
      |={M}=> ∃ (inner_mv : MrValue),
        H_T.hiOwnVal γt x inner_mv ∗
        val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
        (shallowBoxDropCoreSpec pc boxPointee boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty p_b).Pre
          γt [(.Ptr p_b.ptr, mutRefTy boxPointee)] ∗
        Ψ x := by
  iintro ⟨Hhi_box, #Hinb_b, Hpool, Hwp⟩
  ihave Hwp' :=
    (show wpWith MSpecs M TermPost (box_into_inner_itree (Eff := Eff) x) Ψ ⊢@{IProp GF} |={M}=> Ψ x by
      rw [box_into_inner_itree, wpWith_pure]) $$ Hwp
  imod Hwp' with Hψ
  icases (box_into_inner_bridge H_T boxSem br γt p_b x v_box) $$ Hhi_box with
    ⟨%p_heap, %aid, %sz, %al, %inner_mv, %⟨hprov, hmeta, hal_b, hpos, hal_p, hlay⟩,
      Hown_val, #Hv_in, Hpts_b, Htok, Hun⟩
  imodintro
  iexists inner_mv
  isplitl [Hown_val]; · iexact Hown_val
  isplitr; · iexact Hv_in
  isplitl [Hpts_b Htok Hun Hpool]
  · iunfold shallowBoxDropCoreSpec
    iexists p_heap, aid, sz, al
    isplitr; · ipureintro; exact ⟨rfl, hpb_meta, hpb_al, hprov, hmeta, hal_b, hpos, hal_p, hlay⟩
    iframe Hpts_b Hinb_b Htok Hun Hpool
  · iexact Hψ

/-- Specialization of `box_deref_shr_bridge` to `boxHiTyRel H_T hsized`. -/
theorem boxHiTyRel_deref_shr_bridge
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p_b : MrPlace) (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal) :
    (boxHiTyRel H_T hsized).shrHiPlace γt q p_b x w u_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (u_in : LLBCVal),
        ⌜u_box = .box p_heap u_in⌝ ∗
        H_T.shrHiPlace γt q p_heap x w u_in ∗
        (H_T.shrHiPlace γt q p_heap x w u_in -∗
          (boxHiTyRel H_T hsized).shrHiPlace γt q p_b x w u_box) :=
  box_deref_shr_bridge H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt q p_b x w u_box

/-- Specialization of `box_deref_mut_give_back_bridge` to `boxHiTyRel H_T hsized`. -/
theorem boxHiTyRel_deref_mut_give_back_bridge
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal) :
    (boxHiTyRel H_T hsized).ownHiPlace γt p_b x v_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (v_in : LLBCVal),
        ⌜v_box = .box p_heap v_in⌝ ∗
        H_T.ownHiPlace γt p_heap x v_in ∗
        (∀ (x' : H_T.HiTy) (v_in' : LLBCVal),
          H_T.ownHiPlace γt p_heap x' v_in' -∗
          (boxHiTyRel H_T hsized).ownHiPlace γt p_b x' (.box p_heap v_in')) :=
  box_deref_mut_give_back_bridge H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt p_b x v_box

/-- Specialization of `box_into_inner_bridge` to `boxHiTyRel H_T hsized`. -/
theorem boxHiTyRel_into_inner_bridge
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal) :
    (boxHiTyRel H_T hsized).ownHiPlace γt p_b x v_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (aid : AllocId) (sz : Size) (al : Align) (inner_mv : MrValue),
        ⌜p_heap.ptr.thin_pointer.provenance = some (aid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧
          al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        H_T.hiOwnVal γt x inner_mv ∗
        val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
        live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) (boxHiTyRel H_T hsized).semInterp.resolvedTy.ty ∗
        stackSlotTok T aid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        live_place_pts_uninit T pc.env p_heap (.own 1) H_T.semInterp.resolvedTy.ty :=
  box_into_inner_bridge H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt p_b x v_box

end BoxDerefAndIntoInnerBridges

/-! ## Section 7: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section SurfaceCanaries

private example : validNonZstBoxLayout { size := 8, align := 8 } = true := by decide

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff}
    {TermPost : TerminationInfo → IProp GF} (x : Nat) (Φ : Nat → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (box_new_itree { size := 8, align := 8 } x) Φ :=
  wpWith_box_new_itree_valid x (by decide) Φ

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff}
    {TermPost : TerminationInfo → IProp GF} (x : Unit) (Φ : Unit → IProp GF) :
    TermPost .Abort ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (box_new_itree { size := 0, align := 1 } x) Φ :=
  wpWith_box_new_itree_abort x rfl Φ

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (x : H_T.HiTy) (lay_T : RustLayout) (Ψ₁ Ψ₂ : H_T.HiTy → IProp GF)
    (hback : Ψ₂ x ⊢@{IProp GF} Ψ₁ x) (hfwd : Ψ₁ x ⊢@{IProp GF} Ψ₂ x) :
    lfn_spec pc TermPost func (boxNewBoxHiTyRelSpec H_T hsized MSpecs TermPost x lay_T Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func (boxNewBoxHiTyRelSpec H_T hsized MSpecs TermPost x lay_T Ψ₂) :=
  boxNewCoreSpec_mono H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    MSpecs TermPost func x lay_T Ψ₁ Ψ₂ hback hfwd

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T}
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (boxPointee : PointeeInfo) (boxTy innerTy : Ty) (p_b : MrPlace) :
    (∀ p_heap : MrPlace,
      lfn_spec pc TermPost func (shallowBoxDropLiveSpec pc boxPointee boxTy innerTy p_b p_heap)) ⊢@{IProp GF}
      lfn_spec pc TermPost func (shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b) :=
  shallowBoxDropCoreSpec_of_liveSpec TermPost func boxPointee boxTy innerTy p_b

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p_b : MrPlace) (x : H_T.HiTy) (v_box : LLBCVal) :
    (boxHiTyRel H_T hsized).ownHiPlace γt p_b x v_box ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (v_in : LLBCVal),
        ⌜v_box = .box p_heap v_in⌝ ∗
        H_T.ownHiPlace γt p_heap x v_in ∗
        (∀ (x' : H_T.HiTy) (v_in' : LLBCVal),
          H_T.ownHiPlace γt p_heap x' v_in' -∗
          (boxHiTyRel H_T hsized).ownHiPlace γt p_b x' (.box p_heap v_in')) :=
  boxHiTyRel_deref_mut_give_back_bridge H_T hsized γt p_b x v_box

end SurfaceCanaries

end Aeneas.Stdlib
