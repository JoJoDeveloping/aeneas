/-
  Crate-Independent 3-Field `std::sync::Arc<u64>` Layer-2 `HiTyRel`, `--consts bytes` Global Invariant,
  CAS-Loop View-Shifts, and `OwnStateSpecs` `ExternFunCharon` / `dropGlueFnSpec` Bridges (`StdArcU64WP`).
  Models real Charon `0.1.341` `std::sync::Arc<u64, Global>` (`[(0, strong), (8, weak), (16, data)]`, `24` B)
  on `X86_64` with pure erasure `HiTy := UScalar 64 .U64` over `[ArcLibGS GF]`. -/
import Proofs.Aeneas.Stdlib.CellAndArcOpsWP
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.LLBC.Showcases.StdBoxAllocWP
import Proofs.LLBC.Showcases.StdAllocLayoutWP
import Proofs.LLBC.Showcases.StdAllocPtrExtWP
import Proofs.LLBC.Showcases.StdCoreAtomicWP
import Proofs.LLBC.Showcases.StdCoreShimsWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Lib _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.IrisWP
open _root_.Aeneas.ITree hiding NoErrPost
open _root_.Aeneas.Sym

private abbrev ByteVal := _root_.LLBC.ByteVal

/-! ## Section 1: 3-Field `std::sync::Arc<u64>` Types, Layout, Ghost Updates, & `HiTyRel` -/

section StdArcU64TypesAndHiRel

/-- `UScalar 64 .U64` (`HiTy` of `u64` and pure-erased `Arc<u64>` on `X86_64`). -/
abbrev StdU64 := _root_.Aeneas.Std.UScalar 64 .U64

/-- Concrete `u64` Layer-2 `HiTyRel` on `X86_64`, matching `resolveUScalarHiTyRel?_x86_64`. -/
noncomputable def stdU64HiTyRel {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc :=
  uScalarHiTyRel pc .U64
    ⟨(UIntTy.toMiniIntType X86_64 .U64).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 .U64)
    (UIntTy.toMiniIntType_align?_x86_64 .U64)

/-- `TupleHeadLayout` for 8-byte, 8-byte-aligned structs on `X86_64`. -/
@[reducible] def stdHead8Align8 : TupleHeadLayout :=
  { «end» := Size.fromBytesConst 8, align := ⟨3⟩, packed_align := none }

/-- `TupleHeadLayout` for 16-byte, 8-byte-aligned structs on `X86_64`. -/
@[reducible] def stdHead16Align8 : TupleHeadLayout :=
  { «end» := Size.fromBytesConst 16, align := ⟨3⟩, packed_align := none }

/-- `TupleHeadLayout` for 24-byte, 8-byte-aligned `ArcInner<u64>` on `X86_64`. -/
@[reducible] def stdHead24Align8 : TupleHeadLayout :=
  { «end» := Size.fromBytesConst 24, align := ⟨3⟩, packed_align := none }

/-- Lowered MiniRust `Ty` for outer `std::sync::Arc<u64, Global>` (`TD[14]`):
    `[(0, NonNull<u8>), (8, ()), (8, ())]` (`8` bytes, align `8`). -/
@[reducible] def stdArcOuterTy : MiniRust.Ty :=
  .Tuple
    [(Size.ZERO, stdNonNullThinTy),
     (Size.fromBytesConst 8, _root_.MiniRust.unitTy),
     (Size.fromBytesConst 8, _root_.MiniRust.unitTy)]
    stdHead8Align8 none

/-- `PointeeInfo` for outer `Arc<u64, Global>` (`8` bytes, align `8`, freeze). -/
@[reducible] def stdArcOuterPointee : PointeeInfo :=
  { layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true,
    unsafe_cells := .Sized [], freeze := true, unpin := true }

/-- Layer-3 `ResolvedTy` for outer `Arc<u64, Global>`. -/
@[reducible] def stdArcOuterResolvedTy : ResolvedTy := { ty := stdArcOuterTy, pointee := stdArcOuterPointee }

@[reducible] def stdAtomicInner1Ty : MiniRust.Ty := .Tuple [(Size.ZERO, u64Ty)] stdHead8Align8 none
@[reducible] def stdAtomicInner2Ty : MiniRust.Ty := .Tuple [(Size.ZERO, stdAtomicInner1Ty)] stdHead8Align8 none
@[reducible] def stdAtomicUsizeTy : MiniRust.Ty := .Tuple [(Size.ZERO, stdAtomicInner2Ty)] stdHead8Align8 none

@[reducible] def stdAtomicUsizePointee : PointeeInfo :=
  { layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true,
    unsafe_cells := .Sized [(Size.ZERO, Size.fromBytesConst 8)], freeze := false, unpin := true }

@[reducible] def stdU64Pointee : PointeeInfo :=
  { layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true,
    unsafe_cells := .Sized [], freeze := true, unpin := true }

@[reducible] def stdArcInnerU64Fields : List (Offset × MiniRust.Ty) :=
  [(Size.ZERO, stdAtomicUsizeTy), (Size.fromBytesConst 8, stdAtomicUsizeTy), (Size.fromBytesConst 16, u64Ty)]

@[reducible] def stdArcInnerU64Ty : MiniRust.Ty := .Tuple stdArcInnerU64Fields stdHead24Align8 none

@[reducible] def stdArcInnerU64Pointee : PointeeInfo :=
  { layout := .Sized (Size.fromBytesConst 24) ⟨3⟩, inhabited := true,
    unsafe_cells := .Sized [(Size.ZERO, Size.fromBytesConst 16)], freeze := false, unpin := true }

@[reducible] def stdAtomicUsizeMrVal (z : Int) : MrValue := .Tuple [.Tuple [.Tuple [.Int z]]]
@[reducible] def stdArcOuterMrVal (ptr : MrThinPtr) : MrValue := .Tuple [.Ptr (ptr.widen none), .Tuple [], .Tuple []]
@[reducible] def stdArcOuterLLBCVal (ptr : MrThinPtr) : LLBCVal := .tuple [.rawPtr (ptr.widen none), .unit, .unit]

@[reducible] def stdArcInnerPlace (ptr : MrThinPtr) : MrPlace := { ptr := ptr.widen none, aligned := true }
@[reducible] def stdArcStrongPtr (ptr : MrThinPtr) : MrThinPtr :=
  { addr := ptr.addr + (Size.ZERO : Offset).bytes, provenance := ptr.provenance }
@[reducible] def stdArcWeakPtr (ptr : MrThinPtr) : MrThinPtr :=
  { addr := ptr.addr + (Size.fromBytesConst 8).bytes, provenance := ptr.provenance }
@[reducible] def stdArcDataPtr (ptr : MrThinPtr) : MrThinPtr :=
  { addr := ptr.addr + (Size.fromBytesConst 16).bytes, provenance := ptr.provenance }
@[reducible] def stdArcStrongPlace (ptr : MrThinPtr) : MrPlace := placeOffset (stdArcInnerPlace ptr) Size.ZERO
@[reducible] def stdArcWeakPlace (ptr : MrThinPtr) : MrPlace := placeOffset (stdArcInnerPlace ptr) (Size.fromBytesConst 8)
@[reducible] def stdArcDataPlace (ptr : MrThinPtr) : MrPlace := placeOffset (stdArcInnerPlace ptr) (Size.fromBytesConst 16)

theorem stdArcStrongPtr_eq (ptr : MrThinPtr) : stdArcStrongPtr ptr = ptr := by
  cases ptr; simp [stdArcStrongPtr, Size.ZERO, Size.bytes]
theorem stdArcStrongPlace_eq (ptr : MrThinPtr) : stdArcStrongPlace ptr = stdArcInnerPlace ptr := by
  simp [stdArcStrongPlace, stdArcInnerPlace, placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
theorem stdArcWeakPlace_eq (ptr : MrThinPtr) :
    stdArcWeakPlace ptr = { ptr := (stdArcWeakPtr ptr).widen none, aligned := true } := rfl
theorem stdArcDataPlace_eq (ptr : MrThinPtr) :
    stdArcDataPlace ptr = { ptr := (stdArcDataPtr ptr).widen none, aligned := true } := rfl
theorem stdArcOuterTy_layout? : stdArcOuterTy.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) ⟨3⟩) := rfl
theorem stdArcOuterTy_hasNoSafePtrs : stdArcOuterTy.hasNoSafePtrs = true := by
  simp [stdArcOuterTy, stdNonNullThinTy, _root_.MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, PtrType.safePointee]
theorem stdArcOuterTy_wf (prog : Program) : stdArcOuterTy.Wf X86_64 prog := rfl
theorem stdAtomicInner1Ty_wf (prog : Program) : stdAtomicInner1Ty.Wf X86_64 prog := rfl
theorem stdAtomicInner2Ty_wf (prog : Program) : stdAtomicInner2Ty.Wf X86_64 prog := rfl
theorem stdAtomicUsizeTy_wf (prog : Program) : stdAtomicUsizeTy.Wf X86_64 prog := rfl
theorem stdAtomicUsizeTy_layout? : stdAtomicUsizeTy.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) ⟨3⟩) := rfl
theorem stdAtomicUsizeTy_hasNoSafePtrs : stdAtomicUsizeTy.hasNoSafePtrs = true := by
  simp [stdAtomicUsizeTy, stdAtomicInner2Ty, stdAtomicInner1Ty, u64Ty, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
theorem stdArcInnerU64Ty_wf (prog : Program) : stdArcInnerU64Ty.Wf X86_64 prog := rfl
theorem stdArcInnerU64Ty_layout? : stdArcInnerU64Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 24) ⟨3⟩) := rfl
theorem stdArcInnerU64Ty_hasNoSafePtrs : stdArcInnerU64Ty.hasNoSafePtrs = true := by
  simp [stdArcInnerU64Ty, stdArcInnerU64Fields, stdAtomicUsizeTy, stdAtomicInner2Ty,
    stdAtomicInner1Ty, u64Ty, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]

theorem stdArcOuterResolvedTy_wf {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog stdArcOuterResolvedTy :=
  ⟨stdArcOuterTy_wf pc.env.prog, rfl, rfl, trivial⟩

/-- 3-nested 1-field `AtomicUsize` `live_place_pts` equivalence with `u64Ty` at the same place. -/
theorem stdAtomicUsize_pts_iff {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac) (z : Int)
    (hal : (⟨3⟩ : Align).isAligned p.ptr.thin_pointer.addr = true)
    (hmeta : p.ptr.metadata = none) :
    live_place_pts X86_64 env p dq (stdAtomicUsizeMrVal z) stdAtomicUsizeTy ⊣⊢@{IProp GF}
      live_place_pts X86_64 env p dq (.Int z) u64Ty := by
  have h1 := arc_tuple1_zero_pts_iff (T := X86_64) (GF := GF) env p dq
    (.Tuple [.Tuple [.Int z]]) stdAtomicInner2Ty stdAtomicUsizeTy stdHead8Align8
    (Size.fromBytesConst 8) ⟨3⟩ rfl rfl rfl hal hmeta
  have h2 := arc_tuple1_zero_pts_iff (T := X86_64) (GF := GF) env p dq
    (.Tuple [.Int z]) stdAtomicInner1Ty stdAtomicInner2Ty stdHead8Align8
    (Size.fromBytesConst 8) ⟨3⟩ rfl rfl rfl hal hmeta
  have h3 := arc_tuple1_zero_pts_iff (T := X86_64) (GF := GF) env p dq
    (.Int z) u64Ty stdAtomicInner1Ty stdHead8Align8
    (Size.fromBytesConst 8) ⟨3⟩ rfl rfl rfl hal hmeta
  exact h1.trans (h2.trans h3)

private theorem stdArcInnerU64_fields_aligned (ptr : MrThinPtr)
    (hal : (⟨3⟩ : Align).isAligned ptr.addr = true) :
    ∀ f ∈ stdArcInnerU64Fields, ∀ fsz fal,
      f.2.layout? X86_64 = some (.Sized fsz fal) →
      fal.isAligned ((stdArcInnerPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := by
  intro f hf fsz fal hlay
  simp only [stdArcInnerU64Fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · cases hlay; simpa [stdArcInnerPlace, ThinPointer.widen, Size.ZERO, Size.bytes] using hal
  · cases hlay
    exact std_align_isAligned_add ⟨3⟩ ⟨3⟩ ptr.addr 8 hal (Nat.le_refl _) (by decide)
  · cases hlay
    exact std_align_isAligned_add ⟨3⟩ ⟨3⟩ ptr.addr 16 hal (Nat.le_refl _) (by decide)

/-- Padding slice invariant for `ArcInner<u64>`. -/
def stdArcInnerU64Pad {GF : BundledGFunctors} [BasicMemGS X86_64 GF] (id : AllocId) : IProp GF :=
  iprop([∗list] g ∈ tuplePaddingGaps X86_64 stdHead24Align8 stdArcInnerU64Fields,
    ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
      live_slice_pts (T := X86_64) id g.1 (.own 1) pad_bs)

instance instTimelessStdArcInnerU64Pad {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (id : AllocId) : Timeless (PROP := IProp GF) (stdArcInnerU64Pad id) := by
  unfold stdArcInnerU64Pad; infer_instance

/-- Split `live_place_pts` on 3-field `ArcInner<u64>` into `alloc_info`, `place_meta`,
    `stdArcInnerU64Pad`, and three `u64Ty` field points-tos at `+0`, `+8`, and `+16`. -/
theorem stdArcInnerU64_pts_split {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr) (id : AllocId)
    (hprov : ptr.provenance = some (id, ()))
    (hal : (⟨3⟩ : Align).isAligned ptr.addr = true)
    (s w d : Int) :
    stackSlotTok X86_64 id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
      live_place_pts X86_64 env (stdArcInnerPlace ptr) (.own 1)
        (.Tuple [stdAtomicUsizeMrVal s, stdAtomicUsizeMrVal w, .Int d]) stdArcInnerU64Ty
      ⊢@{IProp GF}
      alloc_info (T := X86_64) id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
      stackSlotTok X86_64 id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
      place_meta X86_64 (stdArcInnerPlace ptr) stdArcInnerU64Ty id Size.ZERO ∗
      stdArcInnerU64Pad id ∗
      live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1) (.Int s) u64Ty ∗
      live_place_pts X86_64 env (stdArcWeakPlace ptr) (.own 1) (.Int w) u64Ty ∗
      live_place_pts X86_64 env (stdArcDataPlace ptr) (.own 1) (.Int d) u64Ty := by
  iintro ⟨Hslot, Htup⟩
  icases stackSlotTok_extract_info id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ $$ Hslot with
    ⟨Hslot, #Hinfo⟩
  icases (live_place_pts_tuple_split env (stdArcInnerPlace ptr) (.own 1)
      [stdAtomicUsizeMrVal s, stdAtomicUsizeMrVal w, .Int d]
      stdArcInnerU64Fields stdHead24Align8 (stdArcInnerU64Ty_wf env.prog)
      (stdArcInnerU64_fields_aligned ptr hal)).mp $$ Htup with
    ⟨%id', %off', Hmeta', %_, Hflds, Hpad⟩
  icases Hflds with ⟨Hs0, Hw0, Hd, _⟩
  iunfold place_meta at Hmeta'
  icases Hmeta' with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp', #Hi'⟩
  have hid : id = id' := by
    have h1 : (stdArcInnerPlace ptr).ptr.thin_pointer.provenance = some (id', ()) := hp'.2.1
    change ptr.provenance = some (id', ()) at h1
    rw [hprov] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
  subst id'
  ihave %heq := alloc_info_agree (T := X86_64) id .Heap k' ptr.addr ba' (Size.fromBytesConst 24) asz' ⟨3⟩ aal' $$ Hinfo Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hoff : off' = Size.ZERO := by
    cases off' with | mk r =>
    have hb : (r : Int) = ptr.addr - ptr.addr := hp'.2.2.1
    rw [Int.sub_self] at hb; congr 1; omega
  subst off'
  have hal_s : (⟨3⟩ : Align).isAligned (stdArcStrongPlace ptr).ptr.thin_pointer.addr = true := by
    simpa [stdArcStrongPlace, stdArcInnerPlace, placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes] using hal
  have hal_w : (⟨3⟩ : Align).isAligned (stdArcWeakPlace ptr).ptr.thin_pointer.addr = true :=
    std_align_isAligned_add ⟨3⟩ ⟨3⟩ ptr.addr 8 hal (Nat.le_refl _) (by decide)
  icases (stdAtomicUsize_pts_iff env (stdArcStrongPlace ptr) (.own 1) s hal_s rfl).mp $$ Hs0 with Hs
  icases (stdAtomicUsize_pts_iff env (stdArcWeakPlace ptr) (.own 1) w hal_w rfl).mp $$ Hw0 with Hw
  have hpad_shift :
      ([∗list] g ∈ tuplePaddingGaps X86_64 stdHead24Align8 stdArcInnerU64Fields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := X86_64) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) ⊢@{IProp GF}
      stdArcInnerU64Pad id := by
    unfold stdArcInnerU64Pad
    simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]; exact .rfl
  ihave Hpad' := hpad_shift $$ Hpad
  isplitr; · iexact Hinfo
  isplitl [Hslot]; · iexact Hslot
  isplitr
  · unfold place_meta; iexists .Heap, ptr.addr, (Size.fromBytesConst 24), ⟨3⟩, sz', al'
    isplitr; { ipureintro; exact hp' }; iexact Hi'
  iframe Hpad' Hs Hw Hd

/-- Reassemble `live_place_pts_uninit` (`24` B) on `ArcInner<u64>` from `place_meta`,
    `stdArcInnerU64Pad`, and the three exclusive `.own 1` `u64Ty` fields (`strong`, `weak`, `data`). -/
theorem stdArcInnerU64_fields_to_uninit {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr) (id : AllocId)
    (hal : (⟨3⟩ : Align).isAligned ptr.addr = true)
    (s w d : Int) :
    place_meta X86_64 (stdArcInnerPlace ptr) stdArcInnerU64Ty id Size.ZERO ∗
      stdArcInnerU64Pad id ∗
      live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1) (.Int s) u64Ty ∗
      live_place_pts X86_64 env (stdArcWeakPlace ptr) (.own 1) (.Int w) u64Ty ∗
      live_place_pts X86_64 env (stdArcDataPlace ptr) (.own 1) (.Int d) u64Ty
      ⊢@{IProp GF}
      live_place_pts_uninit X86_64 env (stdArcInnerPlace ptr) (.own 1) stdArcInnerU64Ty := by
  iintro ⟨Hmeta, Hpad, Hs, Hw, Hd⟩
  have hal_s : (⟨3⟩ : Align).isAligned (stdArcStrongPlace ptr).ptr.thin_pointer.addr = true := by
    simpa [stdArcStrongPlace, stdArcInnerPlace, placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes] using hal
  have hal_w : (⟨3⟩ : Align).isAligned (stdArcWeakPlace ptr).ptr.thin_pointer.addr = true :=
    std_align_isAligned_add ⟨3⟩ ⟨3⟩ ptr.addr 8 hal (Nat.le_refl _) (by decide)
  icases (stdAtomicUsize_pts_iff env (stdArcStrongPlace ptr) (.own 1) s hal_s rfl).mpr $$ Hs with Hs0
  icases (stdAtomicUsize_pts_iff env (stdArcWeakPlace ptr) (.own 1) w hal_w rfl).mpr $$ Hw with Hw0
  ihave Hus := live_place_pts_to_uninit env (stdArcStrongPlace ptr) (.own 1) _ stdAtomicUsizeTy $$ Hs0
  ihave Huw := live_place_pts_to_uninit env (stdArcWeakPlace ptr) (.own 1) _ stdAtomicUsizeTy $$ Hw0
  ihave Hud := live_place_pts_to_uninit env (stdArcDataPlace ptr) (.own 1) _ u64Ty $$ Hd
  iapply (live_place_pts_uninit_tuple_split env (stdArcInnerPlace ptr) (.own 1)
    stdArcInnerU64Fields stdHead24Align8 (stdArcInnerU64Ty_wf env.prog)
    (stdArcInnerU64_fields_aligned ptr hal)).mpr
  iexists id, Size.ZERO
  isplitl [Hmeta]; · iexact Hmeta
  isplitl [Hus Huw Hud]
  · isplitl [Hus]; · iexact Hus
    isplitl [Huw]; · iexact Huw
    isplitl [Hud]; · iexact Hud
    iempintro
  · have hpad_shift :
      stdArcInnerU64Pad id ⊢@{IProp GF}
      ([∗list] g ∈ tuplePaddingGaps X86_64 stdHead24Align8 stdArcInnerU64Fields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := X86_64) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) := by
      unfold stdArcInnerU64Pad
      simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]
      exact .rfl
    iapply hpad_shift
    iexact Hpad

/-! ### Layer-3 `SemTyInterp` & `StdArcOuterBridge` for 3-Field Outer `Arc<u64, Global>` -/

private def stdArcOuterPred (pc : ProgCtx X86_64) (v : LLBCVal) (mv : MrValue) : Prop :=
  ∃ ptr : MrThinPtr,
    v = stdArcOuterLLBCVal ptr ∧
    mv = stdArcOuterMrVal ptr ∧
    ptr.addr ≠ 0 ∧
    RawPtrValid X86_64 pc.env .None (ptr.widen none)

private theorem stdNonNullThin_val_valid {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hnz : ptr.addr ≠ 0) :
    ⊢@{IProp GF} val_valid X86_64 env (.Ptr (ptr.widen none)) stdNonNullThinTy := by
  have hrw : (val_valid X86_64 env (.Ptr (ptr.widen none)) stdNonNullThinTy : IProp GF) =
      iprop(val_valid X86_64 env (.Ptr (ptr.widen none)) (.Ptr (.Raw .None)) ∗
        ⌜(ptr.widen none).thin_pointer.addr ≠ 0⌝) := by
    conv => lhs; unfold val_valid; dsimp only [stdNonNullThinTy]
  rw [hrw]
  isplitr
  · unfold val_valid ptr_valid
    dsimp only [PtrType.safePointee, PtrType.metaKind, ThinPointer.widen]
    isplitr; { ipureintro; exact hinb }
    isplitr; { ipureintro; trivial }
    itrivial
  · ipureintro; simpa [ThinPointer.widen] using hnz

private theorem stdUnit_val_valid {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    ⊢@{IProp GF} val_valid X86_64 env (.Tuple []) _root_.MiniRust.unitTy := by
  unfold _root_.MiniRust.unitTy val_valid tuple_fields_valid
  ipureintro; exact ⟨rfl, trivial⟩

private theorem stdArcOuterPred_valid {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (h : stdArcOuterPred pc v mv) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv stdArcOuterResolvedTy.ty := by
  rcases h with ⟨ptr, rfl, rfl, hnz, hraw⟩
  have hv_nn := stdNonNullThin_val_valid (GF := GF) pc.env ptr hraw.1 hnz
  have hv_u := stdUnit_val_valid (GF := GF) pc.env
  dsimp only [stdArcOuterResolvedTy, stdArcOuterTy, stdArcOuterMrVal]
  unfold val_valid
  simp only [tuple_fields_valid]
  isplitr; · ipureintro; rfl
  isplitr; · iapply hv_nn
  isplitr; · iapply hv_u
  isplitr; · iapply hv_u
  ipureintro; trivial

private theorem stdArcOuterPred_share (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (h : stdArcOuterPred pc v mv) : ShareRel v v := by
  rcases h with ⟨ptr, rfl, rfl, _, _⟩
  exact ShareRel.tuple (.cons (.rawPtr (ptr.widen none)) (.cons (.tuple .nil) (.cons (.tuple .nil) .nil)))

/-- Canonical Layer-3 `SemTyInterp` for 3-field outer `std::sync::Arc<u64, Global>`. -/
def stdArcOuterSemTyInterp {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc stdArcOuterResolvedTy (stdArcOuterResolvedTy_wf (GF := GF) pc) rfl
    (stdArcOuterPred pc) (stdArcOuterPred_valid (GF := GF) pc) (stdArcOuterPred_share pc)

theorem stdArcOuterSemTyInterp_send {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) :
    IsSemSend (stdArcOuterSemTyInterp (GF := GF) pc) :=
  mkPrimSemTyInterp_send pc stdArcOuterResolvedTy (stdArcOuterResolvedTy_wf (GF := GF) pc) rfl
    (stdArcOuterPred pc) (stdArcOuterPred_valid (GF := GF) pc) (stdArcOuterPred_share pc)

theorem stdArcOuterSemTyInterp_sync {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) :
    IsSemSync (stdArcOuterSemTyInterp (GF := GF) pc) :=
  mkPrimSemTyInterp_sync pc stdArcOuterResolvedTy (stdArcOuterResolvedTy_wf (GF := GF) pc) rfl
    (stdArcOuterPred pc) (stdArcOuterPred_valid (GF := GF) pc) (stdArcOuterPred_share pc)

theorem stdArcOuterSemTyInterp_shrPlace_split_timeless {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, (stdArcOuterSemTyInterp (GF := GF) pc).shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) :=
  mkPrimSemTyInterp_shrPlace_split_timeless pc stdArcOuterResolvedTy (stdArcOuterResolvedTy_wf (GF := GF) pc) rfl
    (stdArcOuterPred pc) (stdArcOuterPred_valid (GF := GF) pc) (stdArcOuterPred_share pc) p u

/-- Bridge packaging any Layer-3 `arcSem : SemTyInterp X86_64 GF pc` for 3-field non-null
    `Arc<u64, Global>` (either `stdArcOuterSemTyInterp` or Charon `evalPolyTySem`). -/
structure StdArcOuterBridge {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (arcSem : SemTyInterp X86_64 GF pc) where
  mkVal : MrThinPtr → LLBCVal
  mkMrVal : MrThinPtr → MrValue
  mkVal_inj : Function.Injective mkVal
  mkVal_wf : ∀ ptr,
    (mkVal ptr).isUnshared = true ∧ (mkVal ptr).hasNoLoans = true ∧
    (mkVal ptr).hasNoBot = true ∧ (mkVal ptr).hasNoOuterAdt = true ∧
    (mkVal ptr).hasNoOuterUnsafeCell = true ∧ (mkVal ptr).isDeepFreezeVal = true
  noSafePtrs : arcSem.resolvedTy.ty.hasNoSafePtrs = true
  zeroShareSteps : ∀ v, arcSem.shareSteps v = 0 ∧ arcSem.unshareSteps v = 0
  unshareMask_empty : ∀ u, arcSem.unshareMask u = ∅
  concretizes_iff : ∀ v mv,
    arcSem.concretizes v mv ⊣⊢@{IProp GF}
      ⌜∃ ptr : MrThinPtr, v = mkVal ptr ∧ mv = mkMrVal ptr ∧
        ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (ptr.widen none)⌝
  ownNoAddr_iff : ∀ γt v,
    arcSem.ownNoAddr γt v ⊣⊢@{IProp GF}
      ⌜∃ ptr : MrThinPtr, v = mkVal ptr ∧
        ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (ptr.widen none)⌝

/-- Direct `StdArcOuterBridge` for `stdArcOuterSemTyInterp pc`. -/
def stdArcOuterBridge_direct {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : StdArcOuterBridge pc (stdArcOuterSemTyInterp (GF := GF) pc) where
  mkVal := stdArcOuterLLBCVal
  mkMrVal := stdArcOuterMrVal
  mkVal_inj ptr₁ ptr₂ h := by
    unfold stdArcOuterLLBCVal at h
    injection h with h1; injection h1 with h2
    cases ptr₁; cases ptr₂; simp only [ThinPointer.widen] at h2; cases h2; rfl
  mkVal_wf ptr := by
    simp [stdArcOuterLLBCVal, LLBCVal.unit, LLBCVal.hasNoOuterAdt,
      LLBCVal.hasNoOuterUnsafeCell, LLBCVal.isDeepFreezeVal]
  noSafePtrs := by
    unfold stdArcOuterSemTyInterp; dsimp only [mkPrimSemTyInterp]
    exact stdArcOuterTy_hasNoSafePtrs
  zeroShareSteps _ := ⟨rfl, rfl⟩
  unshareMask_empty _ := rfl
  concretizes_iff _ _ := by
    unfold stdArcOuterSemTyInterp; dsimp only [mkPrimSemTyInterp, stdArcOuterPred]; exact .rfl
  ownNoAddr_iff _ _ := by
    unfold stdArcOuterSemTyInterp; dsimp only [mkPrimSemTyInterp, stdArcOuterPred]
    isplit
    · iintro ⟨%mv, %ptr, %hv, _, %hnz, %hraw⟩; ipureintro; exact ⟨ptr, hv, hnz, hraw⟩
    · iintro ⟨%ptr, %hv, %hnz, %hraw⟩
      ipureintro; exact ⟨stdArcOuterMrVal ptr, ptr, hv, rfl, hnz, hraw⟩

/-! ### `ArcLibGS` Ghost Refcount Updates for 3-Field `std::sync::Arc<u64>` -/

section StdArcGhostUpdates

variable {GF : BundledGFunctors} [A : ArcLibGS GF]

private abbrev StdArcCountAuth := Auth (Option (PosNat × Qp))
private abbrev StdArcCapAuth := Auth ArcNat
private abbrev stdArcPosOne : PosNat := ⟨1, Nat.zero_lt_one⟩
private abbrev stdArcPosTwo : PosNat := ⟨2, by decide⟩

private def stdArcAuthElem (n : PosNat) (q_live : Qp) : ArcGhostF.ap (IProp GF) :=
  ((Auth.auth (.own 1) (some (n, q_live)) : StdArcCountAuth), (UORA.unit : StdArcCapAuth), none)

private def stdArcZeroElem : ArcGhostF.ap (IProp GF) :=
  ((Auth.auth (.own 1) none : StdArcCountAuth), (UORA.unit : StdArcCapAuth), none)

private def stdArcFragElem (q : Qp) : ArcGhostF.ap (IProp GF) :=
  ((Auth.frag (some (stdArcPosOne, q)) : StdArcCountAuth), (UORA.unit : StdArcCapAuth), none)

theorem stdArcU64_clone_mint_upd {γ : GName} {n : PosNat} {q_live q_h q_new : Qp}
    (hv_sum : (q_live + q_new).val ≤ 1) :
    ⊢@{IProp GF} arcHiAuthPos (GF := GF) γ n q_live -∗ arcHiFrag γ q_h ==∗
      arcHiAuthPos γ ⟨n.val + 1, Nat.succ_pos n.val⟩ (q_live + q_new) ∗
      arcHiFrag γ q_h ∗ arcHiFrag γ q_new := by
  change ⊢ iOwn (E := A.arcElem) γ (stdArcAuthElem n q_live) -∗
    iOwn (E := A.arcElem) γ (stdArcFragElem q_h) ==∗
    iOwn (E := A.arcElem) γ (stdArcAuthElem ⟨n.val + 1, Nat.succ_pos n.val⟩ (q_live + q_new)) ∗
    iOwn (E := A.arcElem) γ (stdArcFragElem q_h) ∗ iOwn (E := A.arcElem) γ (stdArcFragElem q_new)
  iintro Ha Hf
  have hloc :
      (some (n, q_live), some (stdArcPosOne, q_h)) ~l~>
        (some (⟨n.val + 1, Nat.succ_pos n.val⟩, q_live + q_new), some (stdArcPosTwo, q_h + q_new)) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (stdArcPosOne, q_h) •? mz := OFE.discrete hn
    cases mz with
    | none =>
      cases hn
      exact ⟨⟨trivial, hv_sum⟩, OFE.Dist.of_eq (congrArg some (Prod.ext (by ext; rfl) rfl))⟩
    | some z =>
      cases z with
      | none =>
        cases hn
        exact ⟨⟨trivial, hv_sum⟩, OFE.Dist.of_eq (congrArg some (Prod.ext (by ext; rfl) rfl))⟩
      | some c =>
        cases hn
        refine ⟨⟨trivial, hv_sum⟩, OFE.Dist.of_eq (congrArg some (Prod.ext ?_ ?_))⟩
        · ext; change (stdArcPosOne.val + c.1.val) + 1 = stdArcPosTwo.val + c.1.val
          have hp1 : stdArcPosOne.val = 1 := rfl; have hp2 : stdArcPosTwo.val = 2 := rfl; omega
        · exact Subtype.ext (by change q_h.val + c.2.val + q_new.val = q_h.val + q_new.val + c.2.val; grind)
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : StdArcCountAuth) • Auth.frag (some (stdArcPosOne, q_h))) ~~>
      ((Auth.auth (.own 1) (some (⟨n.val + 1, Nat.succ_pos n.val⟩, q_live + q_new)) : StdArcCountAuth) •
        Auth.frag (some (stdArcPosTwo, q_h + q_new))) := Auth.auth_update hloc
  have hunit2 : (UORA.unit : StdArcCapAuth) = (UORA.unit : StdArcCapAuth) • (UORA.unit : StdArcCapAuth) :=
    UORA.unit_left_id.symm
  have hupd :
      (stdArcAuthElem (GF := GF) n q_live • stdArcFragElem (GF := GF) q_h) ~~>
      (stdArcAuthElem (GF := GF) ⟨n.val + 1, Nat.succ_pos n.val⟩ (q_live + q_new) •
        ((Auth.frag (some (stdArcPosTwo, q_h + q_new)) : StdArcCountAuth), (UORA.unit : StdArcCapAuth), none)) :=
    Update.prod _ hupd1 (Update.prod _ .id .id)
  imod (iOwn_update_op (E := A.arcElem) (γ := γ) hupd) $$ [Ha Hf] with H'
  · iframe
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf2⟩
  have hfrag_eq :
      (((Auth.frag (some (stdArcPosTwo, q_h + q_new)) : StdArcCountAuth), (UORA.unit : StdArcCapAuth),
          (none : Option (Agree (DiscreteO MrValue)))) : ArcGhostF.ap (IProp GF)) =
      stdArcFragElem (GF := GF) q_h • stdArcFragElem (GF := GF) q_new := by
    have hop : (some (stdArcPosTwo, q_h + q_new) : Option (PosNat × Qp)) =
        some (stdArcPosOne, q_h) • some (stdArcPosOne, q_new) :=
      congrArg some (Prod.ext (by ext; rfl) rfl)
    refine Prod.ext ?_ (Prod.ext hunit2 rfl)
    exact (congrArg Auth.frag hop).trans Auth.frag_op
  rw [hfrag_eq]
  icases iOwn_op.mp $$ Hf2 with ⟨Hf_a, Hf_b⟩
  iframe

theorem stdArcU64_drop_gt1_upd {γ : GName} {n : PosNat} {q_live q_h : Qp} (hgt : 1 < n.val) :
    ⊢@{IProp GF} arcHiAuthPos (GF := GF) γ n q_live -∗ arcHiFrag γ q_h ==∗
      ∃ q_rem : Qp, ⌜q_live = q_h + q_rem⌝ ∗
        arcHiAuthPos γ ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem := by
  change ⊢ iOwn (E := A.arcElem) γ (stdArcAuthElem n q_live) -∗
    iOwn (E := A.arcElem) γ (stdArcFragElem q_h) ==∗
    ∃ q_rem : Qp, ⌜q_live = q_h + q_rem⌝ ∗
      iOwn (E := A.arcElem) γ (stdArcAuthElem ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem)
  iintro Ha Hf; icombine Ha Hf as Hcomb; ihave %hv := iOwn_cmraValid $$ Hcomb
  have hv1 : ✓ ((Auth.auth (.own 1) (some (n, q_live)) : StdArcCountAuth) •
      (Auth.frag (some (stdArcPosOne, q_h)) : StdArcCountAuth)) := hv.1
  have ⟨⟨c, hc⟩, hv_auth⟩ := Auth.auth_both_valid_discrete.mp hv1
  have hq_rem : ∃ q_rem : Qp, q_live = q_h + q_rem := by
    cases c with
    | none => cases hc; have hp1 : stdArcPosOne.val = 1 := rfl; omega
    | some p => cases hc; exact ⟨p.2, rfl⟩
  obtain ⟨q_rem, hq_eq⟩ := hq_rem
  have hloc :
      (some (n, q_live), some (stdArcPosOne, q_h)) ~l~>
        (some (⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem), (none : Option (PosNat × Qp))) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (stdArcPosOne, q_h) •? mz := OFE.discrete hn
    have hqv : q_rem.val ≤ 1 := by
      have hqv' : q_live.val ≤ 1 := hv_auth.2; rw [hq_eq] at hqv'
      have := q_h.2; have := q_rem.2; simp [Qp.val_add] at hqv'; grind
    have hp1 : stdArcPosOne.val = 1 := rfl
    cases mz with
    | none => cases hn; omega
    | some z =>
      cases z with
      | none => cases hn; omega
      | some p =>
        cases hn
        refine ⟨⟨trivial, hqv⟩, OFE.Dist.of_eq (congrArg some (Prod.ext ?_ ?_))⟩
        · ext; change (stdArcPosOne.val + p.1.val) - 1 = p.1.val; omega
        · exact Subtype.ext (Rat.add_left_cancel q_h.val (congrArg Subtype.val hq_eq.symm))
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : StdArcCountAuth) • Auth.frag (some (stdArcPosOne, q_h))) ~~>
      (Auth.auth (.own 1) (some (⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem)) : StdArcCountAuth) :=
    Auth.auth_update_dealloc hloc
  have hupd2 : ((UORA.unit : StdArcCapAuth) • (UORA.unit : StdArcCapAuth)) ~~> (UORA.unit : StdArcCapAuth) :=
    (UORA.unit_left_id (α := StdArcCapAuth) (x := UORA.unit)) ▸ .id
  have hupd :
      (stdArcAuthElem (GF := GF) n q_live • stdArcFragElem (GF := GF) q_h) ~~>
      stdArcAuthElem (GF := GF) ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem :=
    Update.prod _ hupd1 (Update.prod _ hupd2 .id)
  imod (iOwn_update (E := A.arcElem) (γ := γ) hupd) $$ Hcomb with Ha'
  imodintro; iexists q_rem; isplitr; · ipureintro; exact hq_eq
  iexact Ha'

theorem stdArcU64_drop_eq1_upd {γ : GName} {n : PosNat} {q_live q_h : Qp} (heq1 : n.val = 1) :
    ⊢@{IProp GF} arcHiAuthPos (GF := GF) γ n q_live -∗ arcHiFrag γ q_h ==∗
      ⌜q_h = q_live⌝ ∗ arcHiAuthZero γ := by
  change ⊢ iOwn (E := A.arcElem) γ (stdArcAuthElem n q_live) -∗
    iOwn (E := A.arcElem) γ (stdArcFragElem q_h) ==∗
    ⌜q_h = q_live⌝ ∗ iOwn (E := A.arcElem) γ stdArcZeroElem
  iintro Ha Hf; icombine Ha Hf as Hcomb; ihave %hv := iOwn_cmraValid $$ Hcomb
  have hv1 : ✓ ((Auth.auth (.own 1) (some (n, q_live)) : StdArcCountAuth) •
      (Auth.frag (some (stdArcPosOne, q_h)) : StdArcCountAuth)) := hv.1
  have ⟨⟨c, hc⟩, _⟩ := Auth.auth_both_valid_discrete.mp hv1
  have hp1 : stdArcPosOne.val = 1 := rfl
  have hq_eq : q_h = q_live := by
    cases c with
    | none => cases hc; rfl
    | some p => cases hc; have := p.1.pos; change (stdArcPosOne.val + p.1.val) = 1 at heq1; omega
  have hloc :
      (some (n, q_live), some (stdArcPosOne, q_h)) ~l~>
        ((none : Option (PosNat × Qp)), (none : Option (PosNat × Qp))) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (stdArcPosOne, q_h) •? mz := OFE.discrete hn
    cases mz with
    | none => exact ⟨trivial, OFE.Dist.of_eq rfl⟩
    | some z =>
      cases z with
      | none => exact ⟨trivial, OFE.Dist.of_eq rfl⟩
      | some p => cases hn; have := p.1.pos; change (stdArcPosOne.val + p.1.val) = 1 at heq1; omega
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : StdArcCountAuth) • Auth.frag (some (stdArcPosOne, q_h))) ~~>
      (Auth.auth (.own 1) (none : Option (PosNat × Qp)) : StdArcCountAuth) :=
    Auth.auth_update_dealloc hloc
  have hupd2 : ((UORA.unit : StdArcCapAuth) • (UORA.unit : StdArcCapAuth)) ~~> (UORA.unit : StdArcCapAuth) :=
    (UORA.unit_left_id (α := StdArcCapAuth) (x := UORA.unit)) ▸ .id
  have hupd :
      (stdArcAuthElem (GF := GF) n q_live • stdArcFragElem (GF := GF) q_h) ~~>
      stdArcZeroElem (GF := GF) :=
    Update.prod _ hupd1 (Update.prod _ hupd2 .id)
  imod (iOwn_update (E := A.arcElem) (γ := γ) hupd) $$ Hcomb with Hz
  imodintro; isplitr; · ipureintro; exact hq_eq
  iexact Hz

end StdArcGhostUpdates

/-! ### 3-Field `ArcInner<u64>` Control-Block Invariant & `stdArcU64HiTyRel` -/

section StdArcU64HiRelSection

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Global overflow-credit cap (`2^63 - 2`) bounding simultaneous doomed-to-abort `Arc::clone`
    threads above `MAX_REFCOUNT = 2^63 - 1`, guaranteeing `n.val + 1 ≤ 2^64 - 2 < 2^64`. -/
@[reducible] def stdArcOvCap : Nat := 2 ^ 63 - 2

instance instInhabitedStdU64 : Inhabited StdU64 :=
  ⟨⟨0, by decide⟩⟩

/-- Shared witness for `&Arc<u64>` (`Fractional` in `q` via `CancelableInvariant`). -/
structure StdArcU64ShrWit where
  ptr   : MrThinPtr
  id    : AllocId
  γ     : GName
  γ_sh  : GName
  q_arc : Qp

/-- Optional overflow credit fragment (`emp` when `over = 0`, `arcCredit γ_ov over` when `over > 0`). -/
def stdArcOvCred {GF : BundledGFunctors} [ArcLibGS GF] (γ_ov : GName) (over : Nat) : IProp GF :=
  if over = 0 then emp else arcCredit (GF := GF) γ_ov over

instance instTimelessStdArcOvCred {GF : BundledGFunctors} [ArcLibGS GF] (γ_ov : GName) (over : Nat) :
    Timeless (PROP := IProp GF) (stdArcOvCred γ_ov over) := by
  unfold stdArcOvCred
  by_cases h : over = 0 <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- `Timeless` live control-block core for 3-field `ArcInner<u64>`:
    owns `strong @ 0 = n ≥ 1`, `weak @ 8 = 1`, `data @ 16 = x.val` (fraction `q_vault`),
    `place_meta`, `stdArcInnerU64Pad`, `stackSlotTok (24, 8)`, and overflow credits `over`
    satisfying `n.val ≤ 2^63 + over ∧ over ≤ stdArcOvCap`. -/
def stdArcU64InvLiveCore (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (x : StdU64)
    (n : PosNat) (q_live q_vault : Qp) (over : Nat) : IProp GF :=
  iprop(⌜q_live + q_vault = 1 ∧
      n.val ≤ 2 ^ 63 + over ∧
      over ≤ stdArcOvCap ∧
      (IntType.usizeTy X86_64).canRepresent (Int.ofNat n.val) = true⌝ ∗
    arcHiAuthPos (GF := GF) γ n q_live ∗
    stdArcOvCred γ_ov over ∗
    stackSlotTok X86_64 id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
    place_meta X86_64 (stdArcInnerPlace ptr) stdArcInnerU64Ty id Size.ZERO ∗
    stdArcInnerU64Pad id ∗
    live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1) (.Int (Int.ofNat n.val)) u64Ty ∗
    live_place_pts X86_64 env (stdArcWeakPlace ptr) (.own 1) (.Int 1) u64Ty ∗
    live_place_pts X86_64 env (stdArcDataPlace ptr) (.own q_vault) (.Int x.val) u64Ty)

instance instTimelessStdArcU64InvLiveCore (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (x : StdU64)
    (n : PosNat) (q_live q_vault : Qp) (over : Nat) :
    Timeless (PROP := IProp GF) (stdArcU64InvLiveCore env γ_ov ptr id γ x n q_live q_vault over) := by
  unfold stdArcU64InvLiveCore; infer_instance

/-- Control-block invariant body for 3-field `ArcInner<u64>` (`Timeless`!). -/
def stdArcU64InvBody (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (x : StdU64) : IProp GF :=
  iprop((∃ (n : PosNat) (q_live q_vault : Qp) (over : Nat),
      stdArcU64InvLiveCore env γ_ov ptr id γ x n q_live q_vault over) ∨
    arcHiAuthZero (GF := GF) γ)

instance instTimelessStdArcU64InvBody (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (x : StdU64) :
    Timeless (PROP := IProp GF) (stdArcU64InvBody env γ_ov ptr id γ x) := by
  unfold stdArcU64InvBody; infer_instance

/-- Persistent control-block invariant for 3-field `std::sync::Arc<u64>`. -/
def stdArcU64Inv (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (x : StdU64) : IProp GF :=
  iprop(⌜ptr.provenance = some (id, ()) ∧
      0 < ptr.addr ∧
      (⟨3⟩ : Align).isAligned ptr.addr = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds (ptr.addr + 24) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    arcCapMax (GF := GF) γ_ov stdArcOvCap ∗
    alloc_info (T := X86_64) id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
    inv (arcHiInvN γ) (stdArcU64InvBody env γ_ov ptr id γ x))

instance instPersistentStdArcU64Inv (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (x : StdU64) :
    Persistent (PROP := IProp GF) (stdArcU64Inv env γ_ov ptr id γ x) := by
  unfold stdArcU64Inv; infer_instance

/-- Owned Layer-2 relation for 3-field `Arc<u64>` (thread-independent, `Send`!). -/
def stdArcU64OwnRel (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (_γt : LLBCThreadId) (x : StdU64) (v : LLBCVal) : IProp GF :=
  iprop(∃ (ptr : MrThinPtr) (id : AllocId) (γ : GName) (q : Qp),
    ⌜v = br.mkVal ptr ∧ ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (ptr.widen none)⌝ ∗
    stdArcU64Inv pc.env γ_ov ptr id γ x ∗
    arcHiFrag (GF := GF) γ q ∗
    live_place_pts X86_64 pc.env (stdArcDataPlace ptr) (.own q) (.Int x.val) u64Ty)

/-- Shared Layer-2 relation for `&Arc<u64>` (`Fractional` in `q` and `Sync`!). -/
def stdArcU64ShrRel (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (_γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) : IProp GF :=
  iprop(⌜u = br.mkVal w.ptr ∧ w.ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (w.ptr.widen none)⌝ ∗
    stdArcU64Inv pc.env γ_ov w.ptr w.id w.γ x ∗
    CancelableInvariant.cinv arcShrInvN w.γ_sh (arcHiFrag (GF := GF) w.γ w.q_arc) ∗
    CancelableInvariant.own w.γ_sh q ∗
    live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own (q * w.q_arc)) (.Int x.val) u64Ty)

theorem stdArcU64ShrRel_fractional (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => stdArcU64ShrRel γ_ov arcSem br γt q x w u) := by
  constructor; intro q₁ q₂
  have hmul : (q₁ + q₂) * w.q_arc = q₁ * w.q_arc + q₂ * w.q_arc :=
    Subtype.ext (Rat.add_mul q₁.val q₂.val w.q_arc.val)
  unfold stdArcU64ShrRel
  isplit
  · iintro ⟨%hp, #Hinv, #Hcinv, Hown, Hpts⟩
    icases (CancelableInvariant.instFractionalOwn w.γ_sh).fractional q₁ q₂ |>.mp $$ Hown with ⟨Ho1, Ho2⟩
    rw [hmul]
    icases live_place_pts_split pc.env (stdArcDataPlace w.ptr) (q₁ * w.q_arc) (q₂ * w.q_arc) (.Int x.val) u64Ty $$ Hpts with
      ⟨Hp1, Hp2⟩
    isplitl [Ho1 Hp1]
    · isplitr; · ipureintro; exact hp
      iframe Hinv Hcinv Ho1 Hp1
    · isplitr; · ipureintro; exact hp
      iframe Hinv Hcinv Ho2 Hp2
  · iintro ⟨⟨%hp, #Hinv, #Hcinv, Ho1, Hp1⟩, ⟨_, _, _, Ho2, Hp2⟩⟩
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hinv
    isplitr; · iexact Hcinv
    isplitl [Ho1 Ho2]
    · iapply (CancelableInvariant.instFractionalOwn w.γ_sh).fractional q₁ q₂ |>.mpr; iframe Ho1 Ho2
    · rw [hmul]
      iapply (live_place_pts_split_iff pc.env (stdArcDataPlace w.ptr) (q₁ * w.q_arc) (q₂ * w.q_arc) (.Int x.val) u64Ty).mpr
      iframe Hp1 Hp2

private theorem stdArcU64OwnRel_wf (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (v : LLBCVal) :
    stdArcU64OwnRel γ_ov arcSem br γt x v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝ := by
  unfold stdArcU64OwnRel; iintro ⟨%ptr, %_, %_, %_, ⟨%hv, _⟩, _⟩
  subst hv; have hw := br.mkVal_wf ptr
  ipureintro; exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩

private theorem stdArcU64ShrRel_wf (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝ := by
  unfold stdArcU64ShrRel; iintro ⟨⟨%hu, _⟩, _⟩
  subst hu; have hw := br.mkVal_wf w.ptr
  ipureintro; exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1⟩

omit [ArcLibGS GF] in
private theorem stdArcU64_semUnshareMask_sub
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (_x : StdU64) (_w : StdArcU64ShrWit) (u : LLBCVal) :
    arcSem.unshareMask u ⊆ ↑arcShrInvN := by rw [br.unshareMask_empty u]; exact LawfulSet.empty_subset

private theorem stdArcU64_share_step (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (v u : LLBCVal) (E F : CoPset)
    (_hsub : ↑syncN ⊆ E) (hsh : ShareRel v u) :
    stdArcU64OwnRel γ_ov arcSem br γt x v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ w : StdArcU64ShrWit, stdArcU64ShrRel γ_ov arcSem br γt 1 x w u ∗ NaPool γt F := by
  unfold stdArcU64OwnRel
  iintro ⟨⟨%ptr, %id, %γ, %q_arc, ⟨%hv, %hnz, %hraw⟩, #Hinv, Hfrag, Hpts⟩, Hpool⟩
  have hdf : v.isDeepFreezeVal = true := by rw [hv]; exact (br.mkVal_wf ptr).2.2.2.2.2
  have hu : u = v := ShareRel.eq_of_isDeepFreezeVal_left hsh hdf; subst hu
  imod (CancelableInvariant.alloc E arcShrInvN (arcHiFrag (GF := GF) γ q_arc)) $$
    [Hfrag] with ⟨%γ_sh, #Hcinv, Hown⟩
  · inext; iexact Hfrag
  imodintro; iexists ⟨ptr, id, γ, γ_sh, q_arc⟩
  isplitl [Hown Hpts]
  · unfold stdArcU64ShrRel
    isplitr; { ipureintro; exact ⟨hv, hnz, hraw⟩ }; isplitr; { iexact Hinv }; isplitr; { iexact Hcinv }
    isplitl [Hown]; { iexact Hown }
    rw [show (1 : Qp) * q_arc = q_arc from Subtype.ext (Rat.one_mul q_arc.val)]; iexact Hpts
  · iexact Hpool

private theorem stdArcU64_unshare_step (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (w : StdArcU64ShrWit) (u v' : LLBCVal) (E F : CoPset)
    (hsub : (↑arcShrInvN : CoPset) ⊆ E) (hsh : ShareRel v' u) :
    stdArcU64ShrRel γ_ov arcSem br γt 1 x w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> stdArcU64OwnRel γ_ov arcSem br γt x v' ∗ NaPool γt F := by
  unfold stdArcU64ShrRel
  iintro ⟨⟨⟨%hu, %hnz, %hraw⟩, #Hinv, #Hcinv, Hown, Hpts⟩, Hpool⟩
  have hdf : u.isDeepFreezeVal = true := by rw [hu]; exact (br.mkVal_wf w.ptr).2.2.2.2.2
  have hv' : v' = u := ShareRel.eq_of_isDeepFreezeVal_right hsh hdf; subst hv'
  imod (CancelableInvariant.cancel E hsub) $$ Hcinv Hown with >Hfrag
  imodintro
  have hq1 : (1 : Qp) * w.q_arc = w.q_arc := Subtype.ext (Rat.one_mul w.q_arc.val)
  ihave Hpts' := (show live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own ((1 : Qp) * w.q_arc)) (.Int x.val) u64Ty ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own w.q_arc) (.Int x.val) u64Ty
    from by rw [hq1]) $$ Hpts
  isplitl [Hfrag Hpts']
  · unfold stdArcU64OwnRel; iexists w.ptr, w.id, w.γ, w.q_arc
    isplitr; { ipureintro; exact ⟨hu, hnz, hraw⟩ }; isplitr; { iexact Hinv }; iframe Hfrag Hpts'
  · iexact Hpool

/-- Pure-erased Layer-2 `HiTyRel` (`HiTy := StdU64`) for 3-field `std::sync::Arc<u64, Global>`
    over any `StdArcOuterBridge`. -/
noncomputable def stdArcU64HiTyRelWithSem (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem) :
    HiTyRel X86_64 GF Eff pc :=
  mkNoSafePtrHiTyRel StdU64 StdArcU64ShrWit arcSem br.zeroShareSteps br.noSafePtrs
    (stdArcU64OwnRel γ_ov arcSem br) (stdArcU64ShrRel γ_ov arcSem br)
    (stdArcU64OwnRel_wf γ_ov arcSem br) (stdArcU64ShrRel_wf γ_ov arcSem br)
    (stdArcU64ShrRel_fractional γ_ov arcSem br)
    (fun _ _ _ => ↑arcShrInvN) (fun _ _ _ => arcShrInvN_sub_syncN)
    (stdArcU64_semUnshareMask_sub arcSem br)
    (stdArcU64_share_step γ_ov arcSem br) (stdArcU64_unshare_step γ_ov arcSem br)
    (fun _ => pure ())

/-- Canonical Layer-2 `HiTyRel` for 3-field `std::sync::Arc<u64, Global>`. -/
noncomputable def stdArcU64HiTyRel (γ_ov : GName) (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc :=
  stdArcU64HiTyRelWithSem γ_ov (stdArcOuterSemTyInterp pc) (stdArcOuterBridge_direct pc)

instance instHiPureDropStdArcU64WithSem (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem) :
    HiPureDrop (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) :=
  ⟨fun _ => rfl⟩

instance instHiPureDropStdArcU64 (γ_ov : GName) (pc : ProgCtx X86_64) :
    HiPureDrop (stdArcU64HiTyRel (GF := GF) (Eff := Eff) γ_ov pc) :=
  ⟨fun _ => rfl⟩

theorem stdArcU64HiTyRelWithSem_hiSend (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (hSemSend : IsSemSend arcSem) :
    HiSend (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) := by
  unfold stdArcU64HiTyRelWithSem
  exact mkNoSafePtrHiTyRel_hiSend StdU64 StdArcU64ShrWit arcSem br.zeroShareSteps br.noSafePtrs
    (stdArcU64OwnRel γ_ov arcSem br) (stdArcU64ShrRel γ_ov arcSem br)
    _ _ _ _ _ _ _ _ (fun _ => pure ()) _ hSemSend
    (fun _ _ _ _ => .rfl)

instance instHiSendStdArcU64 (γ_ov : GName) (pc : ProgCtx X86_64) :
    HiSend (stdArcU64HiTyRel (GF := GF) (Eff := Eff) γ_ov pc) :=
  stdArcU64HiTyRelWithSem_hiSend γ_ov _ _ (stdArcOuterSemTyInterp_send pc)

theorem stdArcU64HiTyRelWithSem_hiSync (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (hSemSync : IsSemSync arcSem)
    (hShrPlaceSplit : ∀ p u, ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, arcSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q)) :
    HiSync (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) where
  sem_sync := hSemSync
  shrRel_sync _ _ _ _ _ _ := .rfl
  shrRel_split_timeless x w u := by
    let x' : StdU64 := x
    let w' : StdArcU64ShrWit := w
    let Spine : IProp GF := iprop(
      ⌜u = br.mkVal w'.ptr ∧ w'.ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (w'.ptr.widen none)⌝ ∗
      stdArcU64Inv pc.env γ_ov w'.ptr w'.id w'.γ x' ∗
      CancelableInvariant.cinv arcShrInvN w'.γ_sh (arcHiFrag (GF := GF) w'.γ w'.q_arc))
    let Core : Qp → IProp GF := fun q => iprop(
      CancelableInvariant.own w'.γ_sh q ∗
      live_place_pts X86_64 pc.env (stdArcDataPlace w'.ptr) (.own (q * w'.q_arc)) (.Int x'.val) u64Ty)
    have hP : Persistent (PROP := IProp GF) Spine := by dsimp only [Spine]; infer_instance
    have hF : Fractional (PROP := IProp GF) Core := by
      constructor; intro q₁ q₂
      have hmul : (q₁ + q₂) * w'.q_arc = q₁ * w'.q_arc + q₂ * w'.q_arc :=
        Subtype.ext (Rat.add_mul q₁.val q₂.val w'.q_arc.val)
      isplit
      · iintro ⟨Ho, Hp⟩
        icases (CancelableInvariant.instFractionalOwn w'.γ_sh).fractional q₁ q₂ |>.mp $$ Ho with ⟨Ho1, Ho2⟩
        rw [hmul]
        icases live_place_pts_split pc.env (stdArcDataPlace w'.ptr) (q₁ * w'.q_arc) (q₂ * w'.q_arc) (.Int x'.val) u64Ty $$ Hp with
          ⟨Hp1, Hp2⟩
        isplitl [Ho1 Hp1]; · dsimp only [Core]; iframe Ho1 Hp1
        · dsimp only [Core]; iframe Ho2 Hp2
      · iintro ⟨⟨Ho1, Hp1⟩, ⟨Ho2, Hp2⟩⟩
        isplitl [Ho1 Ho2]
        · iapply (CancelableInvariant.instFractionalOwn w'.γ_sh).fractional q₁ q₂ |>.mpr; iframe Ho1 Ho2
        · rw [hmul]
          iapply (live_place_pts_split_iff pc.env (stdArcDataPlace w'.ptr) (q₁ * w'.q_arc) (q₂ * w'.q_arc) (.Int x'.val) u64Ty).mpr
          iframe Hp1 Hp2
    refine ⟨Spine, Core, hP, hF, fun q => by dsimp only [Core]; infer_instance, fun γt q => ?_⟩
    change stdArcU64ShrRel γ_ov arcSem br γt q x' w' u ⊣⊢@{IProp GF} Spine ∗ Core q
    dsimp only [stdArcU64ShrRel, Spine, Core]
    isplit
    · iintro ⟨%hp, #Hinv, #Hcinv, Ho, Hp⟩
      isplitr; · isplitr; { ipureintro; exact hp }; iframe Hinv Hcinv
      · iframe Ho Hp
    · iintro ⟨⟨%hp, #Hinv, #Hcinv⟩, ⟨Ho, Hp⟩⟩
      isplitr; · ipureintro; exact hp
      iframe Hinv Hcinv Ho Hp
  shrPlace_split_timeless := hShrPlaceSplit

instance instHiSyncStdArcU64 (γ_ov : GName) (pc : ProgCtx X86_64) :
    HiSync (stdArcU64HiTyRel (GF := GF) (Eff := Eff) γ_ov pc) :=
  stdArcU64HiTyRelWithSem_hiSync γ_ov _ _
    (stdArcOuterSemTyInterp_sync pc) (stdArcOuterSemTyInterp_shrPlace_split_timeless pc)

omit [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem u64_pts_val_agree (p : MrPlace) (q₁ q₂ : Qp) (x₁ x₂ : StdU64) :
    live_place_pts X86_64 pc.env p (.own q₁) (.Int x₁.val) u64Ty -∗
      live_place_pts X86_64 pc.env p (.own q₂) (.Int x₂.val) u64Ty -∗
      (⌜x₁ = x₂⌝ : IProp GF) := by
  iintro H1 H2
  iunfold live_place_pts at H1 H2
  icases H1 with ⟨%bs1, %hdec1, Hr1, _⟩
  icases H2 with ⟨%bs2, %hdec2, Hr2, _⟩
  ihave %hbs := live_place_pts_raw_agree pc.env p (.own q₁) (.own q₂) bs1 bs2 u64Ty $$ Hr1 Hr2
  subst hbs
  have hmv : (Value.Int x₁.val : MrValue) = Value.Int x₂.val :=
    Option.some.inj (ITree.ret.inj (hdec1.symm.trans hdec2))
  ipureintro
  exact (_root_.Aeneas.Std.UScalar.eq_iff_val_eq x₁ x₂).mpr (Value.Int.inj hmv)

theorem stdArcU64HiTyRelWithSem_hiAgree (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem) :
    HiAgree (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) := by
  unfold stdArcU64HiTyRelWithSem
  exact mkNoSafePtrHiTyRel_hiAgree StdU64 StdArcU64ShrWit arcSem br.zeroShareSteps br.noSafePtrs
    (stdArcU64OwnRel γ_ov arcSem br) (stdArcU64ShrRel γ_ov arcSem br)
    _ _ _ _ _ _ _ _ (fun _ => pure ()) _
    (fun _ x₁ x₂ _ => by
      unfold stdArcU64OwnRel
      iintro ⟨%ptr₁, %_, %_, %q₁, ⟨%hv₁, _⟩, _, _, Hp1⟩ ⟨%ptr₂, %_, %_, %q₂, ⟨%hv₂, _⟩, _, _, Hp2⟩
      have hptr : ptr₁ = ptr₂ := br.mkVal_inj (hv₁.symm.trans hv₂)
      subst hptr
      iapply u64_pts_val_agree (stdArcDataPlace ptr₁) q₁ q₂ x₁ x₂ $$ Hp1 Hp2)
    (fun _ q₁ q₂ x₁ x₂ w₁ w₂ _ => by
      unfold stdArcU64ShrRel
      iintro ⟨⟨%hu₁, _⟩, _, _, _, Hp1⟩ ⟨⟨%hu₂, _⟩, _, _, _, Hp2⟩
      have hptr : w₁.ptr = w₂.ptr := br.mkVal_inj (hu₁.symm.trans hu₂)
      rw [hptr]
      iapply u64_pts_val_agree (stdArcDataPlace w₂.ptr) (q₁ * w₁.q_arc) (q₂ * w₂.q_arc) x₁ x₂ $$ Hp1 Hp2)

instance instHiAgreeStdArcU64 (γ_ov : GName) (pc : ProgCtx X86_64) :
    HiAgree (stdArcU64HiTyRel (GF := GF) (Eff := Eff) γ_ov pc) :=
  stdArcU64HiTyRelWithSem_hiAgree γ_ov _ _

/-! ### Operational Pack / Unpack & Inbounds Accessors on `stdArcU64HiTyRelWithSem` -/

theorem stdArcU64_hiOwnVal_pack (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (ptr : MrThinPtr) :
    stdArcU64OwnRel γ_ov arcSem br γt x (br.mkVal ptr) ⊢@{IProp GF}
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).hiOwnVal γt x (br.mkMrVal ptr) := by
  dsimp only [stdArcU64HiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro Hown
  iunfold stdArcU64OwnRel at Hown
  icases Hown with ⟨%ptr', %id, %γ, %q, ⟨%hv, %hnz, %hraw⟩, #Hinv, Hfrag, Hpts⟩
  have hptr : ptr' = ptr := br.mkVal_inj hv.symm; subst hptr
  iexists (br.mkVal ptr')
  isplitr; · iapply (br.concretizes_iff _ _).mpr; ipureintro; exact ⟨ptr', rfl, rfl, hnz, hraw⟩
  isplitr; · iapply (br.ownNoAddr_iff _ _).mpr; ipureintro; exact ⟨ptr', rfl, hnz, hraw⟩
  unfold stdArcU64OwnRel
  iexists ptr', id, γ, q
  isplitr; · ipureintro; exact ⟨rfl, hnz, hraw⟩
  iframe Hinv Hfrag Hpts

/-- Allocate `stdArcU64Inv` in `|={⊤}=>` from a freshly allocated `24`-byte heap `ArcInner<u64>`
    initialized to `(strong = 1, weak = 1, data = x.val)` and persistent `arcCapMax γ_ov stdArcOvCap`,
    producing `hiOwnVal`. -/
theorem stdArcU64_alloc_hiOwnVal (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (id : AllocId) (ptr : MrThinPtr)
    (hprov : ptr.provenance = some (id, ()))
    (hpos : 0 < ptr.addr)
    (hal : (⟨3⟩ : Align).isAligned ptr.addr = true)
    (hinb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hinb24 : SpecInt.inBounds (ptr.addr + 24) .Unsigned (Target.ptrSize X86_64) = true) :
    arcCapMax (GF := GF) γ_ov stdArcOvCap ∗
      stackSlotTok X86_64 id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
      live_place_pts X86_64 pc.env (stdArcInnerPlace ptr) (.own 1)
        (.Tuple [stdAtomicUsizeMrVal 1, stdAtomicUsizeMrVal 1, .Int x.val]) stdArcInnerU64Ty
      ⊢@{IProp GF}
      |={⊤}=> (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).hiOwnVal γt x (br.mkMrVal ptr) := by
  iintro ⟨#Hmax_ov, Hslot, Htup⟩
  icases stdArcInnerU64_pts_split pc.env ptr id hprov hal 1 1 x.val $$ [Hslot Htup] with
    ⟨#Hinfo, Hslot, Hmeta, Hpad, Hs, Hw, Hd⟩
  · iframe Hslot Htup
  have hhalf : (1 : Qp).half + (1 : Qp).half = 1 := Qp.half_add_half 1
  ihave Hd' := (show live_place_pts X86_64 pc.env (stdArcDataPlace ptr) (.own 1) (.Int x.val) u64Ty ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (stdArcDataPlace ptr) (.own ((1 : Qp).half + (1 : Qp).half)) (.Int x.val) u64Ty
    from by rw [hhalf]) $$ Hd
  icases live_place_pts_split pc.env (stdArcDataPlace ptr) (1 : Qp).half (1 : Qp).half (.Int x.val) u64Ty $$ Hd' with
    ⟨Hd_vault, Hd_handle⟩
  imod (arcHi_ghost_alloc_half (GF := GF)) with ⟨%γ, Hauth, Hfrag⟩
  have hrep1 : (IntType.usizeTy X86_64).canRepresent (Int.ofNat (⟨1, Nat.zero_lt_one⟩ : PosNat).val) = true := by
    decide
  imod (inv_alloc (arcHiInvN γ) ⊤ (stdArcU64InvBody pc.env γ_ov ptr id γ x)) $$
    [Hauth Hslot Hmeta Hpad Hs Hw Hd_vault] with #Hinv_core
  · inext; unfold stdArcU64InvBody; ileft
    iexists ⟨1, Nat.zero_lt_one⟩, (1 : Qp).half, (1 : Qp).half, 0
    unfold stdArcU64InvLiveCore stdArcOvCred
    simp only [↓reduceIte]
    isplitr; · ipureintro; exact ⟨hhalf, by decide, Nat.zero_le _, hrep1⟩
    isplitl [Hauth]; · iexact Hauth
    isplitr; · itrivial
    iframe Hslot Hmeta Hpad Hs Hw Hd_vault
  imodintro
  iapply (stdArcU64_hiOwnVal_pack γ_ov arcSem br γt x ptr)
  unfold stdArcU64OwnRel
  iexists ptr, id, γ, (1 : Qp).half
  have hraw : RawPtrValid X86_64 pc.env .None (ptr.widen none) := ⟨hinb0, trivial⟩
  isplitr; · ipureintro; exact ⟨rfl, Int.ne_of_gt hpos, hraw⟩
  isplitr
  · unfold stdArcU64Inv
    isplitr; · ipureintro; exact ⟨hprov, hpos, hal, hinb0, hinb24⟩
    iframe Hmax_ov Hinfo Hinv_core
  iframe Hfrag Hd_handle

private theorem arcHiInvN_sub_top_diff_shr (γ : GName) :
    (↑(arcHiInvN γ) : CoPset) ⊆ ⊤ \ ↑arcShrInvN := by
  intro z hz
  rw [LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun hsh => (arcHiInvN_disj_arcShrInvN γ) z ⟨hz, hsh⟩⟩

private theorem stdArcData_live_place_inbounds {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (ptr : MrThinPtr) (id : AllocId) (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ⊢@{IProp GF}
      live_place_inbounds X86_64 { ptr := (stdArcDataPtr ptr).widen none, aligned := true } (Size.fromBytesConst 8) := by
  unfold live_place_inbounds
  dsimp only [Size.fromBytesConst, Size.bytesNat]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  iintro #Hi
  iexists id, .Heap, ptr.addr, ⟨24⟩, ⟨3⟩
  isplitr
  · ipureintro
    refine ⟨by simpa [stdArcDataPtr, ThinPointer.widen] using hprov, ?_, ?_⟩
    · let a : Int := ptr.addr
      change (0 : Int) ≤ (a + 16) - a
      omega
    · let a : Int := ptr.addr
      change ((a + 16) - a) + 8 ≤ (24 : Int)
      omega
  · iexact Hi

/-- Direct (`|={⊤, ⊤}=>`, 0 invariant openings!) `ptr_inbounds_alive` (`8` B on `data @ 16`)
    from `stdArcU64ShrRel` via its fractional `live_place_pts` on `stdArcDataPlace w.ptr`. -/
theorem stdArcU64_shrRel_data_inbounds_vs (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤, ⊤}=>
        ∃ dq : DFrac,
          ptr_inbounds_alive X86_64 (stdArcDataPtr w.ptr) 8 dq ∗
          (ptr_inbounds_alive X86_64 (stdArcDataPtr w.ptr) 8 dq ={⊤, ⊤}=∗
            stdArcU64ShrRel γ_ov arcSem br γt q x w u) := by
  unfold stdArcU64ShrRel
  iintro ⟨%hp, #Hinv, #Hcinv, Hown, Hpts⟩
  ihave #Hinv_c := Hinv
  iunfold stdArcU64Inv at Hinv_c
  icases Hinv_c with ⟨%hp_ptr, _, #Hinfo, _⟩
  ihave #Hinb_d := stdArcData_live_place_inbounds w.ptr w.id hp_ptr.1 $$ Hinfo
  ihave Hpts0 := (show live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own (q * w.q_arc)) (.Int x.val) u64Ty ⊢@{IProp GF}
      live_place_pts X86_64 pc.env { ptr := (stdArcDataPtr w.ptr).widen none, aligned := true } (.own (q * w.q_arc)) (.Int x.val) u64Ty
    from by rw [stdArcDataPlace_eq]) $$ Hpts
  icases ptr_inbounds_alive_of_live_place_pts_sized pc.env
    { ptr := (stdArcDataPtr w.ptr).widen none, aligned := true }
    (.own (q * w.q_arc)) (.Int x.val) u64Ty (Size.fromBytesConst 8) ⟨3⟩ rfl $$ [Hpts0] with
    ⟨%dq_d, Hpa, Hback⟩
  · iframe Hpts0 Hinb_d
  imodintro
  iexists dq_d
  have hpa_eq :
      ptr_inbounds_alive (GF := GF) X86_64
        ({ ptr := (stdArcDataPtr w.ptr).widen none, aligned := true } : MrPlace).ptr.thin_pointer
        (Size.fromBytesConst 8).bytes dq_d =
      ptr_inbounds_alive (GF := GF) X86_64 (stdArcDataPtr w.ptr) 8 dq_d := rfl
  isplitl [Hpa]; · rw [← hpa_eq]; iexact Hpa
  iintro Hpa'
  ihave Hpa'' := (show ptr_inbounds_alive X86_64 (stdArcDataPtr w.ptr) 8 dq_d ⊢@{IProp GF} _ from by
    rw [← hpa_eq]) $$ Hpa'
  ihave Hpts' := Hback $$ Hpa''
  imodintro
  isplitr; · ipureintro; exact hp
  rw [stdArcDataPlace_eq]
  iframe Hinv Hcinv Hown Hpts'

/-- Direct (`|={⊤, ⊤}=>`, 0 invariant openings!) `ptr_inbounds_alive` (`24` B on `ArcInner<u64>`)
    from `stdArcU64ShrRel` via `arc_ptr_inbounds_alive_of_inbounds_transfer`. -/
theorem stdArcU64_shrRel_inner_inbounds_vs (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤, ⊤}=>
        ∃ dq : DFrac,
          ptr_inbounds_alive X86_64 w.ptr 24 dq ∗
          (ptr_inbounds_alive X86_64 w.ptr 24 dq ={⊤, ⊤}=∗
            stdArcU64ShrRel γ_ov arcSem br γt q x w u) := by
  iintro Hshr
  ihave #Hinfo := (show stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      ⌜w.ptr.provenance = some (w.id, ())⌝ ∗
      alloc_info (T := X86_64) w.id .Heap w.ptr.addr (Size.fromBytesConst 24) ⟨3⟩ from by
    unfold stdArcU64ShrRel stdArcU64Inv
    iintro ⟨_, ⟨%hp_p, _, #Hi, _⟩, _⟩
    isplitr; { ipureintro; exact hp_p.1 }; iexact Hi) $$ Hshr
  icases Hinfo with ⟨%hprov, #Hi⟩
  ihave #Hinb_d := stdArcData_live_place_inbounds w.ptr w.id hprov $$ Hi
  ihave #Hinb_in := (show alloc_info (T := X86_64) w.id .Heap w.ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ⊢@{IProp GF}
      live_place_inbounds X86_64 (stdArcInnerPlace w.ptr) (Size.fromBytesConst 24) from by
    unfold live_place_inbounds; dsimp only [Size.fromBytesConst, Size.bytesNat]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; iintro #H0
    iexists w.id, .Heap, w.ptr.addr, ⟨24⟩, ⟨3⟩
    isplitr
    · ipureintro; refine ⟨by simpa [ThinPointer.widen] using hprov,
        by simp [ThinPointer.widen], by simp [ThinPointer.widen, Size.bytes]⟩
    · iexact H0) $$ Hi
  imod (stdArcU64_shrRel_data_inbounds_vs γ_ov arcSem br γt q x w u) $$ Hshr with ⟨%dq_d, Hpa_d, Hclose_d⟩
  icases arc_ptr_inbounds_alive_of_inbounds_transfer (T := X86_64)
      { ptr := (stdArcDataPtr w.ptr).widen none, aligned := true }
      (stdArcInnerPlace w.ptr) (Size.fromBytesConst 8) (Size.fromBytesConst 24) dq_d
      (by decide) rfl $$ [Hpa_d] with ⟨%dq_in, Hpa_in, Htr_back⟩
  · dsimp only [ThinPointer.widen, Size.fromBytesConst, Size.bytes]; iframe Hinb_d Hinb_in Hpa_d
  imodintro; iexists dq_in
  have hpa_in_eq : ptr_inbounds_alive (GF := GF) X86_64 (stdArcInnerPlace w.ptr).ptr.thin_pointer
      (Size.fromBytesConst 24).bytes dq_in = ptr_inbounds_alive (GF := GF) X86_64 w.ptr 24 dq_in := rfl
  isplitl [Hpa_in]; · rw [← hpa_in_eq]; iexact Hpa_in
  iintro Hpa_in'
  ihave Hpa_in'' := (show ptr_inbounds_alive X86_64 w.ptr 24 dq_in ⊢@{IProp GF} _ from by rw [← hpa_in_eq]) $$ Hpa_in'
  ihave Hpa_d' := Htr_back $$ Hpa_in''
  have hpa_d_eq : ptr_inbounds_alive (GF := GF) X86_64
      ({ ptr := (stdArcDataPtr w.ptr).widen none, aligned := true } : MrPlace).ptr.thin_pointer
      (Size.fromBytesConst 8).bytes dq_d = ptr_inbounds_alive (GF := GF) X86_64 (stdArcDataPtr w.ptr) 8 dq_d := rfl
  ihave Hpa_d'' := (show _ ⊢@{IProp GF} ptr_inbounds_alive X86_64 (stdArcDataPtr w.ptr) 8 dq_d from by rw [hpa_d_eq]) $$ Hpa_d'
  iapply Hclose_d; iexact Hpa_d''

/-- Direct (`|={⊤, ⊤}=>`, 0 invariant openings!) `ptr_inbounds_alive` (`8` B on `strong @ 0`)
    from `stdArcU64ShrRel` via `arc_ptr_inbounds_alive_of_inbounds_transfer`. -/
theorem stdArcU64_shrRel_strong_inbounds_vs (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤, ⊤}=> ∃ dq : DFrac, ptr_inbounds_alive X86_64 w.ptr 8 dq ∗
        (ptr_inbounds_alive X86_64 w.ptr 8 dq ={⊤, ⊤}=∗ stdArcU64ShrRel γ_ov arcSem br γt q x w u) := by
  iintro Hshr
  ihave #Hinfo := (show stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      ⌜w.ptr.provenance = some (w.id, ())⌝ ∗ alloc_info (T := X86_64) w.id .Heap w.ptr.addr (Size.fromBytesConst 24) ⟨3⟩ from by
    unfold stdArcU64ShrRel stdArcU64Inv; iintro ⟨_, ⟨%hp_p, _, #Hi, _⟩, _⟩
    isplitr; { ipureintro; exact hp_p.1 }; iexact Hi) $$ Hshr
  icases Hinfo with ⟨%hprov, #Hi⟩
  ihave #Hinb_d := stdArcData_live_place_inbounds w.ptr w.id hprov $$ Hi
  ihave #Hinb_s := (show alloc_info (T := X86_64) w.id .Heap w.ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ⊢@{IProp GF}
      live_place_inbounds X86_64 (stdArcInnerPlace w.ptr) (Size.fromBytesConst 8) from by
    unfold live_place_inbounds; dsimp only [Size.fromBytesConst, Size.bytesNat]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; iintro #H0; iexists w.id, .Heap, w.ptr.addr, ⟨24⟩, ⟨3⟩
    isplitr; { ipureintro; refine ⟨by simpa [ThinPointer.widen] using hprov,
      by simp [ThinPointer.widen], by simp [ThinPointer.widen, Size.bytes]⟩ }; iexact H0) $$ Hi
  imod (stdArcU64_shrRel_data_inbounds_vs γ_ov arcSem br γt q x w u) $$ Hshr with ⟨%dq_d, Hpa_d, Hclose_d⟩
  icases arc_ptr_inbounds_alive_of_inbounds_transfer (T := X86_64)
      { ptr := (stdArcDataPtr w.ptr).widen none, aligned := true }
      (stdArcInnerPlace w.ptr) (Size.fromBytesConst 8) (Size.fromBytesConst 8) dq_d
      (by decide) rfl $$ [Hpa_d] with ⟨%dq_s, Hpa_s, Htr_back⟩
  · dsimp only [ThinPointer.widen, Size.fromBytesConst, Size.bytes]; iframe Hinb_d Hinb_s Hpa_d
  imodintro; iexists dq_s
  have hpa_s_eq : ptr_inbounds_alive (GF := GF) X86_64 (stdArcInnerPlace w.ptr).ptr.thin_pointer
      (Size.fromBytesConst 8).bytes dq_s = ptr_inbounds_alive (GF := GF) X86_64 w.ptr 8 dq_s := rfl
  isplitl [Hpa_s]; · rw [← hpa_s_eq]; iexact Hpa_s
  iintro Hpa_s'
  ihave Hpa_s'' := (show ptr_inbounds_alive X86_64 w.ptr 8 dq_s ⊢@{IProp GF} _ from by rw [← hpa_s_eq]) $$ Hpa_s'
  ihave Hpa_d' := Htr_back $$ Hpa_s''
  have hpa_d_eq : ptr_inbounds_alive (GF := GF) X86_64
      ({ ptr := (stdArcDataPtr w.ptr).widen none, aligned := true } : MrPlace).ptr.thin_pointer
      (Size.fromBytesConst 8).bytes dq_d = ptr_inbounds_alive (GF := GF) X86_64 (stdArcDataPtr w.ptr) 8 dq_d := rfl
  ihave Hpa_d'' := (show _ ⊢@{IProp GF} ptr_inbounds_alive X86_64 (stdArcDataPtr w.ptr) 8 dq_d from by rw [hpa_d_eq]) $$ Hpa_d'
  iapply Hclose_d; iexact Hpa_d''

/-- Split `stdArcU64ShrRel` for `Arc<u64>::deref`: yields `stdArcU64ShrRel ... q.half`,
    `(stdU64HiTyRel Eff pc).shrHiPlace ... (stdArcDataPlace w.ptr) x`, `PlaceInboundsFor`,
    and a restoring wand back to `stdArcU64ShrRel ... q`. -/
theorem stdArcU64_shrRel_split_data_shrHiPlace (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ⊢@{IProp GF}
      ⌜0 < (stdArcDataPtr w.ptr).addr ∧
        (⟨3⟩ : Align).isAligned (stdArcDataPtr w.ptr).addr = true ∧
        SpecInt.inBounds (stdArcDataPtr w.ptr).addr .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ((stdArcDataPtr w.ptr).addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
      stdArcU64ShrRel γ_ov arcSem br γt q.half x w u ∗
      (stdU64HiTyRel Eff pc).shrHiPlace γt (q.half * w.q_arc) (stdArcDataPlace w.ptr) x () (.int x.val) ∗
      PlaceInboundsFor (stdU64HiTyRel Eff pc) (stdArcDataPlace w.ptr) ∗
      ((stdU64HiTyRel Eff pc).shrHiPlace γt (q.half * w.q_arc) (stdArcDataPlace w.ptr) x () (.int x.val) -∗
        stdArcU64ShrRel γ_ov arcSem br γt q.half x w u -∗
        stdArcU64ShrRel γ_ov arcSem br γt q x w u) := by
  iintro Hshr
  have hq : q = q.half + q.half := (Qp.half_add_half q).symm
  have hfrac := (stdArcU64ShrRel_fractional γ_ov arcSem br γt x w u).fractional q.half q.half
  rw [← hq] at hfrac
  icases hfrac.mp $$ Hshr with ⟨Hshr1, Hshr2⟩
  iunfold stdArcU64ShrRel at Hshr2
  icases Hshr2 with ⟨%hp, #Hinv, #Hcinv, Ho2, Hpts2⟩
  iunfold stdArcU64Inv at Hinv
  icases Hinv with ⟨%⟨hprov, hpos, hal, _, hinb24⟩, #Hmax_ov, #Hinfo, #Hinv_core⟩
  let wa : Int := w.ptr.addr; let da : Int := (stdArcDataPtr w.ptr).addr
  have hpos_int : (0 : Int) < wa := hpos
  have hd_addr : da = wa + 16 := rfl
  have hd_pos : 0 < (stdArcDataPtr w.ptr).addr := by change (0 : Int) < da; omega
  have hd_al : (⟨3⟩ : Align).isAligned (stdArcDataPtr w.ptr).addr = true :=
    std_align_isAligned_add ⟨3⟩ ⟨3⟩ w.ptr.addr 16 hal (Nat.le_refl _) (by decide)
  have hd_end : (stdArcDataPtr w.ptr).addr + 8 = w.ptr.addr + 24 := by change da + 8 = wa + 24; omega
  have hd_inb8 : SpecInt.inBounds ((stdArcDataPtr w.ptr).addr + 8) .Unsigned (Target.ptrSize X86_64) = true := by
    rw [hd_end]; exact hinb24
  have hd_inb0 : SpecInt.inBounds (stdArcDataPtr w.ptr).addr .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le_sg (Int.le_of_lt hd_pos) (by change da ≤ da + 8; omega) hd_inb8
  have hu64_ty_eq : Ty.Int (UIntTy.toMiniIntType X86_64 .U64) = u64Ty := rfl
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) ⟨3⟩) := rfl
  ihave #Hinb_d := (show alloc_info (T := X86_64) w.id .Heap w.ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ⊢@{IProp GF}
      PlaceInboundsFor (stdU64HiTyRel Eff pc) (stdArcDataPlace w.ptr) from by
    unfold PlaceInboundsFor PlaceInboundsForTy
    dsimp only [stdU64HiTyRel, uScalarHiTyRel, mkPrimHiTyRel, mkPrimHiTyRelOfSpec,
      mkPureLeafHiTyRel, mkNoSafePtrHiTyRel, mkPrimSemTyInterp, intResolvedTy]
    rw [hu64_ty_eq, hlay_u64]
    dsimp only
    have hp_eq : stdArcDataPlace w.ptr = { ptr := (stdArcDataPtr w.ptr).widen none, aligned := true } :=
      stdArcDataPlace_eq w.ptr
    rw [hp_eq]
    iintro #Hi0
    isplitr
    · ipureintro
      exact ⟨hd_pos, hd_al, hd_inb8⟩
    · iapply stdArcData_live_place_inbounds w.ptr w.id hprov; iexact Hi0) $$ Hinfo
  have hspl_iff :
      (stdU64HiTyRel Eff pc).shrHiPlace γt (q.half * w.q_arc) (stdArcDataPlace w.ptr) x () (.int x.val) ⊣⊢@{IProp GF}
        live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own (q.half * w.q_arc)) (.Int x.val) u64Ty := by
    unfold HiTyRel.shrHiPlace
    dsimp only [stdU64HiTyRel, uScalarHiTyRel, mkPrimHiTyRel, mkPrimHiTyRelOfSpec,
      mkPureLeafHiTyRel, mkNoSafePtrHiTyRel, mkPrimSemTyInterp, intResolvedTy]
    rw [show (LLBCVal.int x.val).hasOuterLoan = false from rfl, hu64_ty_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro ⟨_, %mv', Hpts, %h1, _⟩
      rcases h1 with ⟨n', hn', rfl, _⟩
      cases LLBCVal.int.inj hn'
      iexact Hpts
    · iintro Hpts
      isplitr
      · change ⊢@{IProp GF} ⌜LLBCVal.int x.val = .int x.val⌝
        ipureintro; rfl
      · iexists (.Int x.val)
        isplitl [Hpts]; · iexact Hpts
        have hrep : (UIntTy.toMiniIntType X86_64 .U64).canRepresent x.val = true :=
          UScalar.toMiniIntType_canRepresent (T := X86_64) (UIntTy.toMiniIntType_align?_x86_64 .U64) x
        isplitr
        · ipureintro; exact ⟨x.val, rfl, rfl, hrep⟩
        · ipureintro; exact ⟨.Int x.val, x.val, rfl, rfl, hrep⟩
  isplitr; · ipureintro; exact ⟨hd_pos, hd_al, hd_inb0, hd_inb8⟩
  isplitl [Hshr1]; · iexact Hshr1
  isplitl [Hpts2]; · iapply hspl_iff.mpr; iexact Hpts2
  isplitr; · iexact Hinb_d
  iintro Hspl Hshr1'
  ihave Hpts2' := hspl_iff.mp $$ Hspl
  iapply hfrac.mpr
  isplitl [Hshr1']; · iexact Hshr1'
  unfold stdArcU64ShrRel
  isplitr; · ipureintro; exact hp
  isplitr
  · unfold stdArcU64Inv; isplitr; { ipureintro; exact ⟨hprov, hpos, hal,
      specInt_inBounds_unsigned_le_sg (Int.le_of_lt hpos) (by omega) hinb24, hinb24⟩ }
    iframe Hmax_ov Hinfo Hinv_core
  iframe Hcinv Ho2 Hpts2'

end StdArcU64HiRelSection

end StdArcU64TypesAndHiRel

/-! ## Section 2: `--consts bytes` Global Invariant, Allocation, & `StaticGlobalEnv.withExtraInv` -/

section StdArcU64GlobalsAndExtraInv

/-- Map `Option UInt8` initial global bytes to `AbstractByte`, matching `initGlobalBytes`. -/
def optU8ToAbstractByte : Option UInt8 → AbstractByte (BasicProvenance Unit)
  | some x => .Init x none
  | none => .Uninit

/-- Relocation-aware decidable syntactic equality on `(GlobalName × Global)` entries
    (supporting both relocation-free byte globals and `&Global` pointer globals like `GD[18]`). -/
def relocEntryEq (a b : Offset × Relocation) : Bool :=
  a.1 == b.1 && a.2.name == b.2.name && a.2.offset == b.2.offset

theorem relocEntryEq_eq {a b : Offset × Relocation} (h : relocEntryEq a b = true) : a = b := by
  rcases a with ⟨ao, an, af⟩; rcases b with ⟨bo, bn, bf⟩
  simp only [relocEntryEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

def relocListEq : List (Offset × Relocation) → List (Offset × Relocation) → Bool
  | [], [] => true
  | x :: xs, y :: ys => relocEntryEq x y && relocListEq xs ys
  | _, _ => false

theorem relocListEq_eq : ∀ {xs ys}, relocListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [relocListEq, Bool.and_eq_true] at h
    rw [relocEntryEq_eq h.1, relocListEq_eq h.2]

def globEntryFullEq (a b : GlobalName × Global) : Bool :=
  a.1 == b.1 && a.2.bytes == b.2.bytes &&
    relocListEq a.2.relocations b.2.relocations && a.2.align == b.2.align

theorem globEntryFullEq_eq {a b : GlobalName × Global} (h : globEntryFullEq a b = true) : a = b := by
  rcases a with ⟨an, ab, ar, aa⟩; rcases b with ⟨bn, bb, br, ba⟩
  simp only [globEntryFullEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, hr⟩, rfl⟩
  rw [relocListEq_eq hr]

def matchFullGlobals (entries reqs : List (GlobalName × Global)) : Bool :=
  match reqs with
  | [] => true
  | r :: rs =>
      entries.any (globEntryFullEq · r) &&
        matchFullGlobals (entries.filter (!globEntryFullEq · r)) rs

def remainingFullGlobals (entries reqs : List (GlobalName × Global)) : List (GlobalName × Global) :=
  match reqs with
  | [] => entries
  | r :: rs => remainingFullGlobals (entries.filter (!globEntryFullEq · r)) rs

theorem listSep_extract_fullGlob {GF : BundledGFunctors} (Φ : (GlobalName × Global) → IProp GF) :
    ∀ (l : List (GlobalName × Global)) (r : GlobalName × Global),
      l.any (globEntryFullEq · r) = true →
      listSep Φ l ⊢@{IProp GF} Φ r ∗ listSep Φ (l.filter (!globEntryFullEq · r))
  | [], _, h => by simp at h
  | x :: xs, r, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    cases hxr : globEntryFullEq x r
    · have hxs : xs.any (globEntryFullEq · r) = true := by
        rcases h with h1 | h2; { rw [hxr] at h1; cases h1 }; exact h2
      simp only [List.filter_cons, hxr, Bool.not_false, ↓reduceIte, listSep]
      iintro ⟨Hx, Hxs⟩
      icases listSep_extract_fullGlob Φ xs r hxs $$ Hxs with ⟨Hr, Hrem⟩
      isplitl [Hr]; · iexact Hr
      isplitl [Hx]; · iexact Hx
      iexact Hrem
    · have hxeq : x = r := globEntryFullEq_eq hxr
      subst hxeq
      simp only [List.filter_cons, hxr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, listSep]
      iintro ⟨Hr, Hxs⟩
      isplitl [Hr]; · iexact Hr
      iapply (show listSep Φ xs ⊢@{IProp GF} listSep Φ (xs.filter fun y => !globEntryFullEq y x) from by
        clear h hxr
        induction xs with
        | nil => dsimp only [List.filter, listSep]; exact .rfl
        | cons y ys ih =>
          dsimp only [List.filter]
          cases globEntryFullEq y x
          · simp only [Bool.not_false, listSep]
            iintro ⟨Hy, Hys⟩; isplitl [Hy]; { iexact Hy }; iapply ih $$ Hys
          · simp only [Bool.not_true, listSep]
            iintro ⟨_, Hys⟩; iapply ih $$ Hys) $$ Hxs

theorem listSep_extract_fullGlobals {GF : BundledGFunctors} (Φ : (GlobalName × Global) → IProp GF) :
    ∀ (entries reqs : List (GlobalName × Global)),
      matchFullGlobals entries reqs = true →
      listSep Φ entries ⊢@{IProp GF}
        listSep Φ reqs ∗ listSep Φ (remainingFullGlobals entries reqs)
  | entries, [], _ => by
    dsimp only [listSep, remainingFullGlobals]; iintro H; isplitr; { itrivial }; iexact H
  | entries, r :: rs, h => by
    simp only [matchFullGlobals, Bool.and_eq_true] at h
    dsimp only [listSep, remainingFullGlobals]
    iintro H
    icases listSep_extract_fullGlob Φ entries r h.1 $$ H with ⟨Hr, Hfilt⟩
    icases listSep_extract_fullGlobals Φ _ rs h.2 $$ Hfilt with ⟨Hrs, Hrem⟩
    isplitl [Hr Hrs]; · iframe Hr Hrs
    · iexact Hrem

/-- Persistent read-only global points-to + inbounds bundle for `--consts bytes` globals. -/
def roGlobalPts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (gName : GlobalName)
    (v : MrValue) (ty : MiniRust.Ty) (sz : Size) : IProp GF :=
  iprop(∃ ptr : MrThinPtr,
    ⌜env.global_ptrs.get gName = some ptr ∧
      ptr.addr ≠ 0 ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    live_place_pts X86_64 env (cachePlace ptr) .discard v ty ∗
    live_place_inbounds X86_64 (cachePlace ptr) sz)

instance instPersistentRoGlobalPts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (gName : GlobalName)
    (v : MrValue) (ty : MiniRust.Ty) (sz : Size) :
    Persistent (PROP := IProp GF) (roGlobalPts env gName v ty sz) := by
  unfold roGlobalPts; infer_instance

/-- Global configuration for `--consts bytes` `std::sync::Arc<u64>` (`GD[7, 18, 30, 36, 37, 541, 539, 540]`). -/
structure StdArcU64GlobalCfg where
  maxRefcountGlob : GlobalName
  globalRefGlob   : GlobalName
  globalZstGlob   : GlobalName
  usizeMaxGlob    : GlobalName
  isizeMaxGlob    : GlobalName
  lockGlob        : GlobalName
  layoutFlagGlob  : GlobalName
  layoutBufGlob   : GlobalName

def stdI64MaxBytes : List (Option UInt8) := [some 255, some 255, some 255, some 255, some 255, some 255, some 255, some 127]
def stdU64MaxBytes : List (Option UInt8) := [some 255, some 255, some 255, some 255, some 255, some 255, some 255, some 255]
def stdI64MaxGlobal : Global := { bytes := stdI64MaxBytes, relocations := [], align := ⟨3⟩ }
def stdU64MaxGlobal : Global := { bytes := stdU64MaxBytes, relocations := [], align := ⟨3⟩ }
def stdRelocPtrGlobal (target : GlobalName) : Global :=
  { bytes := [none, none, none, none, none, none, none, none],
    relocations := [(Size.ZERO, { name := target, offset := Size.ZERO })], align := ⟨3⟩ }

/-- Single `PromotedEntryHi` for `SizedTypeProperties::LAYOUT::<ArcInner<u64>> = stdLayoutVal 24 8`. -/
@[reducible] def StdArcU64GlobalCfg.arcInnerLayoutEntryHi
    {GF : BundledGFunctors} (cfg : StdArcU64GlobalCfg) : PromotedEntryHi X86_64 GF :=
  { flagName := cfg.layoutFlagGlob, retBufName := cfg.layoutBufGlob, retTy := stdLayoutTy,
    retSize := ⟨16⟩, retAlign := ⟨3⟩, hlay := stdLayoutTy_layout? X86_64,
    InitRes := iprop(emp), P := fun rv => iprop(⌜rv = stdLayoutVal 24 8⌝), hP_pers := fun _ => inferInstance }

/-- All 8 `Global` entries required in `prog.globals.entries` for `StdArcU64GlobalCfg`. -/
def StdArcU64GlobalCfg.requiredGlobals (cfg : StdArcU64GlobalCfg) : List (GlobalName × Global) :=
  [ (cfg.maxRefcountGlob, stdI64MaxGlobal), (cfg.usizeMaxGlob, stdU64MaxGlobal),
    (cfg.isizeMaxGlob, stdI64MaxGlobal), (cfg.globalZstGlob, cacheUninitBufGlobal Size.ZERO Align.ONE),
    (cfg.globalRefGlob, stdRelocPtrGlobal cfg.globalZstGlob), (cfg.lockGlob, cacheZeroFlagGlobal),
    (cfg.layoutFlagGlob, cacheZeroFlagGlobal), (cfg.layoutBufGlob, cacheUninitBufGlobal ⟨16⟩ ⟨3⟩) ]

/-- Persistent `--consts bytes` global invariant for 3-field `std::sync::Arc<u64>`,
    including the persistent overflow-credit cap `arcCapMax γ_ov stdArcOvCap`. -/
def stdArcU64GlobalInv {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (γ_ov : GName) (N_lock : Namespace) (env : GlobalEnv (BasicMem X86_64))
    (cfg : StdArcU64GlobalCfg) : IProp GF :=
  iprop(
    arcCapMax (GF := GF) γ_ov stdArcOvCap ∗
    roGlobalPts env cfg.maxRefcountGlob (.Int stdIsizeMax) u64Ty (Size.fromBytesConst 8) ∗
    roGlobalPts env cfg.usizeMaxGlob (.Int stdUsizeMax) u64Ty (Size.fromBytesConst 8) ∗
    roGlobalPts env cfg.isizeMaxGlob (.Int stdIsizeMax) stdI64Ty (Size.fromBytesConst 8) ∗
    (∃ zstPtr : MrThinPtr,
      promotedZstConstPred env cfg.globalZstGlob (.Ptr (zstPtr.widen none)) ∗
      roGlobalPts env cfg.globalRefGlob (.Ptr (zstPtr.widen none)) stdGlobalRefTy (Size.fromBytesConst 8)) ∗
    promotedCacheNInv X86_64 N_lock env cfg.lockGlob [cfg.arcInnerLayoutEntryHi])

instance instPersistentStdArcU64GlobalInv {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (γ_ov : GName) (N_lock : Namespace) (env : GlobalEnv (BasicMem X86_64))
    (cfg : StdArcU64GlobalCfg) :
    Persistent (PROP := IProp GF) (stdArcU64GlobalInv γ_ov N_lock env cfg) := by
  unfold stdArcU64GlobalInv; infer_instance

private theorem alloc_roGlobal_int8 {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (gName : GlobalName) (g : Global)
    (ty : MiniRust.Ty) (z : Int)
    (hlay : ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) ⟨3⟩))
    (hsz : (Size.fromBytesConst 8).bytesNat = g.bytes.length)
    (hal : (⟨3⟩ : Align) ≤ g.align)
    (hrel : g.relocations = [])
    (hdec : OptionT.run (ty.decode X86_64 (g.bytes.map optU8ToAbstractByte)) = .ret (some (.Int z)))
    (hval : ⊢@{IProp GF} val_valid X86_64 env (.Int z) ty) :
    global_init_res X86_64 env (gName, g) ⊢@{IProp GF}
      |={⊤}=> roGlobalPts env gName (.Int z) ty (Size.fromBytesConst 8) := by
  iintro Hinit
  icases global_init_res_to_live_place_pts_raw env gName g ty (Size.fromBytesConst 8) ⟨3⟩
      hlay hsz hal $$ Hinit with
    ⟨%ptr, %id, %bs, %⟨hget, hprov, hpos, _, _, _, hinb0, hinitBs, _⟩, #Hinfo, Hraw, _⟩
  have hbs_eq : bs = g.bytes.map optU8ToAbstractByte := by
    unfold initGlobalBytes at hinitBs
    rw [hrel] at hinitBs
    have h1 : bs = g.bytes.map (fun b => match b with
        | some x => AbstractByte.Init x none
        | none => AbstractByte.Uninit) := by
      simp only [List.forIn_nil, Pure.pure, ITree.pure, bind, ITree.bind, ITree.ret.injEq] at hinitBs
      exact hinitBs.symm
    refine h1.trans (congrArg (fun f => List.map f g.bytes) (funext fun b => ?_))
    cases b <;> rfl
  subst hbs_eq
  ihave #Hv := hval
  ihave Hpts := live_place_pts_of_decode env (cachePlace ptr) (.own 1) (.Int z) _ ty hdec $$ Hraw Hv
  imod (live_place_pts_persist env (cachePlace ptr) (.own 1) (.Int z) ty) $$ Hpts with #Hpts_d
  imodintro
  unfold roGlobalPts
  iexists ptr
  isplitr; · ipureintro; exact ⟨hget, Int.ne_of_gt hpos, hinb0⟩
  isplitr; · iexact Hpts_d
  unfold live_place_inbounds
  dsimp only [Size.fromBytesConst, Size.bytesNat]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  iexists id, .Global, ptr.addr, ⟨8⟩, g.align
  isplitr
  · ipureintro
    refine ⟨by simpa [ThinPointer.widen] using hprov,
      by simp [ThinPointer.widen],
      by simp [ThinPointer.widen, Size.bytes]⟩
  · iexact Hinfo

private theorem alloc_roGlobal_globalRef {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (zstGlob refGlob : GlobalName) :
    global_init_res X86_64 env (zstGlob, cacheUninitBufGlobal Size.ZERO Align.ONE) ∗
      global_init_res X86_64 env (refGlob, stdRelocPtrGlobal zstGlob)
      ⊢@{IProp GF}
      |={⊤}=> ∃ zstPtr : MrThinPtr,
        promotedZstConstPred env zstGlob (.Ptr (zstPtr.widen none)) ∗
        roGlobalPts env refGlob (.Ptr (zstPtr.widen none)) stdGlobalRefTy (Size.fromBytesConst 8) := by
  iintro ⟨Hzst, Href⟩
  icases global_init_res_to_live_place_pts_raw env zstGlob (cacheUninitBufGlobal Size.ZERO Align.ONE)
      _root_.MiniRust.unitTy Size.ZERO Align.ONE rfl rfl (Nat.le_refl _) $$ Hzst with
    ⟨%zstPtr, %zstId, %zstBs, %⟨hgetZ, hprovZ, hposZ, _, _, _, hinbZ, _, hlenZ⟩, #HinfoZ, HrawZ, HaliveZ⟩
  have hzstBs : zstBs = [] := List.length_eq_zero_iff.mp hlenZ
  subst hzstBs
  have hdecZ : OptionT.run (_root_.MiniRust.unitTy.decode X86_64 ([] : SpecList ByteVal)) =
      .ret (some unitValue) := by cbv
  have hvalZ : ⊢@{IProp GF} val_valid X86_64 env unitValue _root_.MiniRust.unitTy :=
    stdUnit_val_valid env
  ihave #HvZ := hvalZ
  ihave HptsZ := live_place_pts_of_decode env (cachePlace zstPtr) (.own 1) unitValue [] _root_.MiniRust.unitTy hdecZ $$ HrawZ HvZ
  imod (live_place_pts_persist env (cachePlace zstPtr) (.own 1) unitValue _root_.MiniRust.unitTy) $$ HptsZ with #HptsZ_d
  ihave HaliveZ' := (show (if Size.ZERO.bytesNat = 0 then alloc_alive (T := X86_64) zstId .Global Size.ZERO (.own 1) else emp) ⊢@{IProp GF}
      alloc_alive (T := X86_64) zstId .Global Size.ZERO (.own 1)
    from by dsimp only [Size.ZERO, Size.bytesNat, ↓reduceIte]; exact .rfl) $$ HaliveZ
  imod (alloc_alive_persist zstId .Global Size.ZERO (.own 1)) $$ HaliveZ' with #HaliveZ_d
  have hinbPlaceZ : ⊢@{IProp GF} live_place_inbounds X86_64 (cachePlace zstPtr) Size.ZERO := by
    unfold live_place_inbounds; dsimp only [Size.ZERO, Size.bytesNat]; simp only [↓reduceIte]; itrivial
  ihave #HinbZ := hinbPlaceZ
  icases global_init_res_to_live_place_pts_raw env refGlob (stdRelocPtrGlobal zstGlob)
      stdGlobalRefTy (Size.fromBytesConst 8) ⟨3⟩ rfl rfl (Nat.le_refl _) $$ Href with
    ⟨%refPtr, %refId, %refBs, %⟨hgetR, hprovR, hposR, _, _, _, hinbR, hinitR, _⟩, #HinfoR, HrawR, _⟩
  have hidxZ : env.global_ptrs.indexAtM zstGlob = .ret zstPtr := by
    unfold SpecMap.indexAtM; simp [hgetZ]; rfl
  have hwrap0 : zstPtr.wrappingOffset X86_64 Size.ZERO.bytes = zstPtr := by
    unfold ThinPointer.wrappingOffset
    cases zstPtr with | mk a pr =>
    have ha0 : a + Size.ZERO.bytes = a := Int.add_zero a
    have hbring : SpecInt.bringInBounds a .Unsigned (Target.ptrSize X86_64) = a := by
      unfold SpecInt.inBounds at hinbZ
      simp only [Bool.and_eq_true, beq_iff_eq] at hinbZ
      exact hinbZ.2.symm
    rw [ha0, hbring]
  have henc_dec : OptionT.run (stdGlobalRefTy.decode X86_64 refBs) = .ret (some (.Ptr (zstPtr.widen none))) := by
    unfold initGlobalBytes stdRelocPtrGlobal at hinitR
    simp only [List.forIn_cons, List.forIn_nil, List.map, bind, ITree.bind, hidxZ, hwrap0] at hinitR
    cases henc : encodePtr X86_64 zstPtr with
    | vis e k => rw [henc] at hinitR; cases hinitR
    | ret enc =>
      rw [henc] at hinitR
      have hlen_enc : enc.length = 8 :=
        encodePtr_length X86_64 zstPtr enc ((runPanic_eq_ok_iff _ _).mpr henc)
      let base0 : List ByteVal :=
        [.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit]
      have hw : SpecList.writeSubsliceAtIndexM base0 Size.ZERO.bytes enc = .ret enc := by
        have hw0 := writeSubsliceAtIndexM_eq_ret base0 enc 0 (Int.le_refl 0)
          (by simp [base0, hlen_enc])
        have hdrop : base0.drop (Int.toNat 0 + enc.length) = [] := by
          simp [base0, hlen_enc]
        have htake : base0.take (Int.toNat 0) = [] := rfl
        rw [htake, hdrop, List.nil_append, List.append_nil] at hw0
        exact hw0
      dsimp only [ITree.bind] at hinitR
      rw [hw] at hinitR
      simp only [ITree.bind, Pure.pure, ITree.pure, ITree.ret.injEq] at hinitR
      subst hinitR
      rw [box_decode_ptr_none (T := X86_64) (.Ref .Immutable unitPointee) enc rfl]
      have hpair_raw : (PtrType.Raw .None).asWidePair X86_64 = .ret none := rfl
      unfold Ty.decode
      dsimp only [OptionT.lift, OptionT.mk, liftM, monadLift,
        MonadLift.monadLift, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
      rw [hpair_raw]
      have hdec_ptr : OptionT.run (decodePtr X86_64 enc) = .ret (some zstPtr) :=
        decodePtr_encodePtr_ret X86_64 zstPtr enc ((runPanic_eq_ok_iff _ _).mpr henc)
      dsimp only [OptionT.run] at hdec_ptr
      dsimp only [OptionT.run, OptionT.mk, OptionT.bind, OptionT.pure, Bind.bind,
        ITree.bind, Pure.pure, ITree.pure, Option.elimM]
      rw [hdec_ptr]
      rfl
  have hvalR : ⊢@{IProp GF} val_valid X86_64 env (.Ptr (zstPtr.widen none)) stdGlobalRefTy := by
    unfold stdGlobalRefTy val_valid ptr_valid
    isplitr; · ipureintro; simpa [ThinPointer.widen] using hinbZ
    isplitr; · ipureintro; trivial
    dsimp only [PtrType.safePointee, unitPointee]
    iexists Size.ZERO, Align.ONE
    isplitr; · ipureintro; rfl
    ipureintro
    refine ⟨rfl, by decide, by simpa [ThinPointer.widen] using Int.ne_of_gt hposZ,
      by
        simp only [Align.ONE, Align.isAligned, Align.bytes, Align.bytesNat, beq_iff_eq]
        exact Int.emod_eq_zero_of_dvd (Int.one_dvd _), rfl⟩
  ihave #HvR := hvalR
  ihave HptsR := live_place_pts_of_decode env (cachePlace refPtr) (.own 1) (.Ptr (zstPtr.widen none)) refBs
    stdGlobalRefTy henc_dec $$ HrawR HvR
  imod (live_place_pts_persist env (cachePlace refPtr) (.own 1) (.Ptr (zstPtr.widen none)) stdGlobalRefTy) $$ HptsR with #HptsR_d
  imodintro
  iexists zstPtr
  isplitr
  · unfold promotedZstConstPred
    iexists zstPtr
    isplitr; · ipureintro; exact ⟨rfl, hgetZ, hinbZ, Int.ne_of_gt hposZ⟩
    iframe HptsZ_d HinbZ
  · unfold roGlobalPts
    iexists refPtr
    isplitr; · ipureintro; exact ⟨hgetR, Int.ne_of_gt hposR, hinbR⟩
    isplitr; · iexact HptsR_d
    unfold live_place_inbounds
    dsimp only [Size.fromBytesConst, Size.bytesNat]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    iexists refId, .Global, refPtr.addr, ⟨8⟩, (stdRelocPtrGlobal zstGlob).align
    isplitr
    · ipureintro
      refine ⟨by simpa [ThinPointer.widen] using hprovR,
        by simp [ThinPointer.widen],
        by simp [ThinPointer.widen, Size.bytes]⟩
    · iexact HinfoR

/-- Allocate `stdArcU64GlobalInv` + `arcCredit γ_ov 1` (reusable sequential/per-thread clone permit!)
    in `|={⊤}=>` (`0` `▷` laters) directly from `listSep (global_init_res ...) globals`
    when `matchFullGlobals globals cfg.requiredGlobals = true`. -/
theorem stdArcU64GlobalInv_alloc {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (N_lock : Namespace) (env : GlobalEnv (BasicMem X86_64))
    (globals : List (GlobalName × Global)) (cfg : StdArcU64GlobalCfg)
    (hmatch : matchFullGlobals globals cfg.requiredGlobals = true) :
    listSep (global_init_res X86_64 env) globals ⊢@{IProp GF}
      |={⊤}=> ∃ γ_ov : GName,
        stdArcU64GlobalInv γ_ov N_lock env cfg ∗
        arcCredit (GF := GF) γ_ov 1 ∗
        arcCredit (GF := GF) γ_ov (stdArcOvCap - 1) ∗
        listSep (global_init_res X86_64 env) (remainingFullGlobals globals cfg.requiredGlobals) := by
  iintro Hglobs
  icases listSep_extract_fullGlobals (global_init_res X86_64 env) globals cfg.requiredGlobals hmatch $$ Hglobs with
    ⟨Hreq, Hrem⟩
  have hreq_def :
      listSep (global_init_res X86_64 env) cfg.requiredGlobals ⊣⊢@{IProp GF}
        global_init_res X86_64 env (cfg.maxRefcountGlob, stdI64MaxGlobal) ∗
        global_init_res X86_64 env (cfg.usizeMaxGlob, stdU64MaxGlobal) ∗
        global_init_res X86_64 env (cfg.isizeMaxGlob, stdI64MaxGlobal) ∗
        global_init_res X86_64 env (cfg.globalZstGlob, cacheUninitBufGlobal Size.ZERO Align.ONE) ∗
        global_init_res X86_64 env (cfg.globalRefGlob, stdRelocPtrGlobal cfg.globalZstGlob) ∗
        global_init_res X86_64 env (cfg.lockGlob, cacheZeroFlagGlobal) ∗
        global_init_res X86_64 env (cfg.layoutFlagGlob, cacheZeroFlagGlobal) ∗
        global_init_res X86_64 env (cfg.layoutBufGlob, cacheUninitBufGlobal ⟨16⟩ ⟨3⟩) ∗ emp := .rfl
  icases hreq_def.mp $$ Hreq with ⟨Hmax, Husize, Hisize, Hzst, Href, Hlock, HlayF, HlayB, _⟩
  imod (arc_ghost_alloc (GF := GF) stdArcOvCap (by decide) (.Tuple [])) with
    ⟨%γ_ov, _, _, #Hmax_ov, Hcred1, HcredRest, _⟩
  imod (alloc_roGlobal_int8 env cfg.maxRefcountGlob stdI64MaxGlobal u64Ty stdIsizeMax
      rfl rfl (Nat.le_refl _) rfl (by cbv)
      (by simp only [u64Ty, val_valid]; ipureintro; decide)) $$ Hmax with #Hro_max
  imod (alloc_roGlobal_int8 env cfg.usizeMaxGlob stdU64MaxGlobal u64Ty stdUsizeMax
      rfl rfl (Nat.le_refl _) rfl (by cbv)
      (by simp only [u64Ty, val_valid]; ipureintro; decide)) $$ Husize with #Hro_usize
  imod (alloc_roGlobal_int8 env cfg.isizeMaxGlob stdI64MaxGlobal stdI64Ty stdIsizeMax
      rfl rfl (Nat.le_refl _) rfl (by cbv)
      (by simp only [stdI64Ty, val_valid]; ipureintro; decide)) $$ Hisize with #Hro_isize
  imod (alloc_roGlobal_globalRef env cfg.globalZstGlob cfg.globalRefGlob) $$ [Hzst Href] with
    ⟨%zstPtr, #Hzst_pred, #Hro_ref⟩
  · iframe Hzst Href
  imod (promotedCacheN_alloc_exact N_lock ⊤ env cfg.lockGlob [cfg.arcInnerLayoutEntryHi]) $$
    [Hlock HlayF HlayB] with ⟨#Hcache, _, _⟩
  · simp only [promotedCacheNRequiredGlobals, PromotedEntryHi.requiredGlobals,
      StdArcU64GlobalCfg.arcInnerLayoutEntryHi, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, listSep]
    isplitl [Hlock HlayF HlayB]
    · iframe Hlock HlayF HlayB
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr; { itrivial }
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  imodintro; iexists γ_ov
  isplitr [Hcred1 HcredRest Hrem]
  · unfold stdArcU64GlobalInv
    isplitr; { iexact Hmax_ov }; isplitr; { iexact Hro_max }; isplitr; { iexact Hro_usize }
    isplitr; { iexact Hro_isize }; isplitr; { iexists zstPtr; iframe Hzst_pred Hro_ref }; iexact Hcache
  · iframe Hcred1 HcredRest Hrem

/-! ### `StaticGlobalEnv.alloc_withExtraInv` & `lfn_wp_of_fupd`: Embedding Persistent Globals into `sglob.inv` -/

section StaticGlobalWithExtraInv

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Strip a leading `|={⊤}=>` update from `lfn_wp` via `threadWP_fupd`. -/
theorem lfn_wp_of_fupd [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) :
    (|={⊤}=> lfn_wp pc TermPost func spec) ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  unfold lfn_wp live_fn_wp
  iintro Hupd %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod Hupd with Hwp; imodintro
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst Hcont
  ipureintro; exact hp

omit [LLBCBaseGS GF] in
private theorem extraUnitValid (pc : ProgCtx T) {v : LLBCVal} {mv : MrValue}
    (h : v = .unit ∧ mv = .Tuple []) : ⊢@{IProp GF} val_valid T pc.env mv unitResolvedTy.ty := by
  rcases h with ⟨rfl, rfl⟩; unfold unitResolvedTy MiniRust.Poly.unitTy val_valid tuple_fields_valid
  ipureintro; exact ⟨rfl, trivial⟩

private theorem extraUnitShare {v : LLBCVal} {mv : MrValue} (h : v = .unit ∧ mv = .Tuple []) : ShareRel v v := by
  rcases h with ⟨rfl, rfl⟩; exact ShareRel.tuple .nil

/-- Pure-leaf `HiTyRel` over `Unit` whose `ownRel` / `shrRel` carries an arbitrary persistent `P`. -/
def extraInvHiTyRel (pc : ProgCtx T) (P : IProp GF) [Persistent (PROP := IProp GF) P] : HiTyRel T GF Eff pc :=
  mkPrimHiTyRel Unit unitResolvedTy (unitResolvedTy_wf pc) rfl
    (by simp [unitResolvedTy, MiniRust.Poly.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields])
    (fun v mv => v = .unit ∧ mv = .Tuple []) (extraUnitValid pc) extraUnitShare
    (fun () v => iprop(⌜v = .unit⌝ ∗ P))
    (fun () v => by iintro ⟨%hv, _⟩; subst hv; ipureintro; simp [LLBCVal.unit, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell])
    (fun () _ => inferInstance)

instance instHiSyncExtraInvHiTyRel (pc : ProgCtx T) (P : IProp GF) [Persistent (PROP := IProp GF) P] :
    HiSync (extraInvHiTyRel (GF := GF) (Eff := Eff) pc P) :=
  mkPrimHiTyRel_hiSync Unit unitResolvedTy (unitResolvedTy_wf pc) rfl
    (by simp [unitResolvedTy, MiniRust.Poly.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields])
    (fun v mv => v = .unit ∧ mv = .Tuple [])
    (extraUnitValid pc)
    extraUnitShare
    (fun () v => iprop(⌜v = .unit⌝ ∗ P))
    _
    (fun () _ => inferInstance)

/-- Allocate a synthetic `.literal` `StaticGlobalEntry` appended to `sglob₀` carrying persistent `P`
    (anchored at any valid global pointer `anchorGlob`/`anchorPtr`, e.g., `cfg.maxRefcountGlob`),
    so `sglob.inv ⊢ |={⊤}=> P` holds with **0 `▷` laters** while preserving all existing lookups
    and `LoansNodup`! -/
theorem StaticGlobalEnv.alloc_withExtraInv
    (sglob₀ : StaticGlobalEnv T GF Eff pc) (γt₀ : LLBCThreadId)
    (P : IProp GF) [Persistent (PROP := IProp GF) P]
    (extraGid : MiniRust.LLBC.GlobalDeclId)
    (anchorGlob : GlobalName) (anchorPtr : ThinPointer (BasicProvenance Unit))
    (anchorSz : Size)
    (vaultN : Namespace := staticLitN extraGid)
    (hNotMem : ∀ e ∈ sglob₀.entries, e.gid ≠ extraGid)
    (hNodup₀ : sglob₀.LoansNodup)
    (hAnchor : pc.env.global_ptrs.get anchorGlob = some anchorPtr) (hPos : 0 < anchorPtr.addr)
    (hInb : SpecInt.inBounds anchorPtr.addr .Unsigned (Target.ptrSize T) = true) (hAnchorSz : anchorSz.bytesNat ≠ 0) :
    live_place_inbounds T (cachePlace anchorPtr) anchorSz ∗ sglob₀.inv ∗ P ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv T GF Eff pc),
        ⌜(∀ gid, gid ≠ extraGid → sglob.lookup? gid = sglob₀.lookup? gid) ∧
          sglob.LoansNodup ∧
          sglob.lockN = sglob₀.lockN ∧
          sglob.lockName? = sglob₀.lockName? ∧
          sglob.prom4Cfg? = sglob₀.prom4Cfg? ∧
          (sglob.inv ⊢@{IProp GF} |={⊤}=> P)⌝ ∗
        sglob.inv := by
  iintro ⟨#Hinb_anch, #Hinv₀, #HP⟩
  have hinb_unfold :
      live_place_inbounds (GF := GF) T (cachePlace anchorPtr) anchorSz =
        iprop(∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al,
          ⌜(cachePlace anchorPtr).ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ (cachePlace anchorPtr).ptr.thin_pointer.addr - base_addr ∧
            ((cachePlace anchorPtr).ptr.thin_pointer.addr - base_addr) + anchorSz.bytes ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al) := by
    unfold live_place_inbounds
    simp [hAnchorSz]
  ihave #Hinb_anch' := (show live_place_inbounds T (cachePlace anchorPtr) anchorSz ⊢@{IProp GF} _ from by
    rw [hinb_unfold]) $$ Hinb_anch
  icases Hinb_anch' with ⟨%anchId, %anchKind, %anchBase, %anchAllocSz, %anchAllocAl,
    %⟨hprov_anch, hge0_anch, _⟩, #Hinfo_anch⟩
  ihave Hshr := (show alloc_info (T := T) anchId anchKind anchBase anchAllocSz anchAllocAl ∗ P ⊢@{IProp GF}
      (extraInvHiTyRel (Eff := Eff) pc P).shrHiPlace γt₀ 1 (cachePlace anchorPtr) () () .unit from by
    iintro ⟨#Hinfo0, #HP0⟩
    unfold HiTyRel.shrHiPlace
    isplitr
    · dsimp only [extraInvHiTyRel, mkPrimHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
        mkNoSafePtrHiTyRel]
      isplitr; { ipureintro; rfl }; iexact HP0
    · dsimp only [extraInvHiTyRel, mkPrimHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
        mkNoSafePtrHiTyRel, mkPrimSemTyInterp, unitResolvedTy]
      rw [show LLBCVal.unit.hasOuterLoan = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [LLBCVal.unit]
      iexists (.Tuple [])
      isplitr
      · unfold live_place_pts
        iexists []
        isplitr; · ipureintro; cbv
        isplitr
        · unfold live_place_pts_raw
          let off : Offset := ⟨((cachePlace anchorPtr).ptr.thin_pointer.addr - anchBase).toNat⟩
          have hoff : off.bytes = (cachePlace anchorPtr).ptr.thin_pointer.addr - anchBase := by
            change Int.ofNat ((cachePlace anchorPtr).ptr.thin_pointer.addr - anchBase).toNat = _
            exact Int.toNat_of_nonneg hge0_anch
          iexists anchId, anchKind, anchBase, anchAllocSz, anchAllocAl, off, Size.ZERO, Align.ONE
          isplitr
          · ipureintro
            refine ⟨rfl, hprov_anch, hoff, rfl, rfl,
              by
                simp only [Align.ONE, Align.isAligned, Align.bytes, Align.bytesNat, beq_iff_eq]
                exact Int.emod_eq_zero_of_dvd (Int.one_dvd _), rfl⟩
          isplitr; · iexact Hinfo0
          iapply (live_slice_pts_nil (T := T) anchId off (.own 1)).mpr; itrivial
        · unfold MiniRust.Poly.unitTy val_valid tuple_fields_valid
          ipureintro; exact ⟨rfl, trivial⟩
      isplitr
      · ipureintro; exact ⟨trivial, rfl⟩
      · ipureintro; exact ⟨.Tuple [], trivial, rfl⟩) $$ [Hinfo_anch HP]
  · iframe Hinfo_anch HP
  haveI : Persistent (PROP := IProp GF)
      (lazyHiSyncPayload (extraInvHiTyRel (Eff := Eff) pc P) (cachePlace anchorPtr) () vaultN) :=
    instPersistentLazyHiSyncPayload (extraInvHiTyRel (Eff := Eff) pc P) (cachePlace anchorPtr) () vaultN
  imod (lazyHiSyncPayload_of_shrHiPlace (extraInvHiTyRel (Eff := Eff) pc P)
      (cachePlace anchorPtr) () vaultN ⊤ γt₀ 1 () .unit) $$ Hshr with #Hpay
  imod (loanAddrTok_alloc_cofinite (GF := GF) (sglob₀.entries.map (·.staticLoan)) (cachePlace anchorPtr))
      with ⟨%ℓ, %hfresh, #Haddr⟩
  imodintro
  let eExtra : StaticGlobalEntry T GF Eff pc :=
    { gid := extraGid, symTy := .unit, H := extraInvHiTyRel (Eff := Eff) pc P, hiVal := (),
      place := cachePlace anchorPtr, staticLoan := ℓ, backing := .literal anchorGlob vaultN }
  let sglob : StaticGlobalEnv T GF Eff pc := { sglob₀ with entries := sglob₀.entries ++ [eExtra] }
  have hlook : ∀ gid, gid ≠ extraGid → sglob.lookup? gid = sglob₀.lookup? gid := by
    intro gid hne; unfold StaticGlobalEnv.lookup?; dsimp only [sglob, eExtra]; rw [List.find?_append]
    cases sglob₀.entries.find? (·.gid == gid) with
    | some _ => rfl
    | none => simp [beq_false_of_ne (Ne.symm hne)]
  have hnodup : sglob.LoansNodup := by
    unfold StaticGlobalEnv.LoansNodup at hNodup₀ ⊢; dsimp only [sglob, eExtra]
    rw [List.map_append, List.nodup_append]
    refine ⟨hNodup₀, List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil, fun a ha b hb heq => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb; exact hfresh (heq ▸ ha)
  have hextract : sglob.inv ⊢@{IProp GF} |={⊤}=> P := by
    have hmem : eExtra ∈ sglob.entries := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    iintro #Hinv
    imod (sglob.access_literal hmem (gName := anchorGlob) (vaultN := vaultN) rfl γt₀) $$ Hinv
        with ⟨%q, %w, %u, _, Hshr_out⟩
    iunfold HiTyRel.shrHiPlace at Hshr_out; irevert Hshr_out
    dsimp only [eExtra, extraInvHiTyRel, mkPrimHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel]
    iintro ⟨⟨_, #HP_out⟩, _⟩; imodintro; iexact HP_out
  have _ := hNotMem; iexists sglob; isplitr
  · ipureintro; exact ⟨hlook, hnodup, rfl, rfl, rfl, hextract⟩
  · ihave #Hinv₀' := (show sglob₀.inv ⊢@{IProp GF} ([∗list] e ∈ sglob₀.entries, e.entryInv) ∗ sglob₀.cacheInv from .rfl) $$ Hinv₀
    icases Hinv₀' with ⟨#Hentries₀, #Hcache₀⟩; dsimp only [StaticGlobalEnv.inv]; isplitr
    · dsimp only [sglob]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitr; { iexact Hentries₀ }; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
      unfold StaticGlobalEntry.entryInv; dsimp only [eExtra]
      isplitr; { iexact Haddr }; isplitr; { ipureintro; exact ⟨hAnchor, rfl, rfl, hInb⟩ }; isplitr
      · unfold StaticPlaceInboundsFor StaticPlaceInboundsForTy
        dsimp only [extraInvHiTyRel, mkPrimHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel, mkPrimSemTyInterp, unitResolvedTy]
        rw [show MiniRust.Poly.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) from rfl]; dsimp only; isplitr
        · ipureintro; refine ⟨hPos, ?_, by simpa [cachePlace, ThinPointer.widen, Size.ZERO, Size.bytes] using hInb⟩
          simp only [ThinPointer.widen, Align.ONE, Align.isAligned, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_eq_zero_of_dvd (Int.one_dvd _)
        · unfold live_place_inbounds; dsimp only [Size.ZERO, Size.bytesNat]; simp only [↓reduceIte]; itrivial
      · iexact Hpay
    · have hprom_eq : sglob.allPromEntries = sglob₀.allPromEntries := by
        simp [sglob, eExtra, StaticGlobalEnv.allPromEntries, StaticGlobalEnv.prom4Entries,
          StaticGlobalEnv.lazyEntries, List.filterMap_append, StaticGlobalEntry.toPromotedEntryHi?]
      have hcache_eq : sglob.cacheInv = sglob₀.cacheInv := by
        unfold StaticGlobalEnv.cacheInv
        have hln : sglob.lockName? = sglob₀.lockName? := rfl
        have hlnN : sglob.lockN = sglob₀.lockN := rfl
        rw [hln, hlnN, hprom_eq]
      rw [hcache_eq]; iexact Hcache₀

end StaticGlobalWithExtraInv

/-- Embed `stdArcU64GlobalInv γ_ov N_lock pc.env cfg` directly into `sglob₀` (anchored at
    `cfg.maxRefcountGlob`), yielding `sglob` with `sglob.inv ⊢ |={⊤}=> stdArcU64GlobalInv ...`
    in **0 `▷` laters** while preserving all existing `sglob₀` lookups and `LoansNodup`. -/
theorem stdArcU64GlobalInv_embed_into_sglob {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [ArcLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (sglob₀ : StaticGlobalEnv X86_64 GF Eff pc) (γt₀ : LLBCThreadId)
    (γ_ov : GName) (N_lock : Namespace) (cfg : StdArcU64GlobalCfg)
    (extraGid : MiniRust.LLBC.GlobalDeclId)
    (hNotMem : ∀ e ∈ sglob₀.entries, e.gid ≠ extraGid)
    (hNodup₀ : sglob₀.LoansNodup) :
    sglob₀.inv ∗ stdArcU64GlobalInv γ_ov N_lock pc.env cfg ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv X86_64 GF Eff pc),
        ⌜(∀ gid, gid ≠ extraGid → sglob.lookup? gid = sglob₀.lookup? gid) ∧
          sglob.LoansNodup ∧
          sglob.lockN = sglob₀.lockN ∧
          sglob.lockName? = sglob₀.lockName? ∧
          sglob.prom4Cfg? = sglob₀.prom4Cfg? ∧
          (sglob.inv ⊢@{IProp GF} |={⊤}=> stdArcU64GlobalInv γ_ov N_lock pc.env cfg)⌝ ∗
        sglob.inv := by
  iintro ⟨#Hinv₀, #Hg⟩
  ihave #Hanch := (show stdArcU64GlobalInv γ_ov N_lock pc.env cfg ⊢@{IProp GF}
      roGlobalPts pc.env cfg.maxRefcountGlob (.Int stdIsizeMax) u64Ty (Size.fromBytesConst 8) from by
    unfold stdArcU64GlobalInv; iintro ⟨_, #Hmax, _⟩; iexact Hmax) $$ Hg
  iunfold roGlobalPts at Hanch
  icases Hanch with ⟨%anchorPtr, %⟨hAnchor, hNz, hInb⟩, _, #Hinb_anch⟩
  have hPos : 0 < anchorPtr.addr :=
    Or.elim (Int.lt_or_eq_of_le ((u64_canRepresent_iff anchorPtr.addr).mp hInb).1) id (fun h => False.elim (hNz h.symm))
  iapply (StaticGlobalEnv.alloc_withExtraInv sglob₀ γt₀
    (stdArcU64GlobalInv γ_ov N_lock pc.env cfg) extraGid cfg.maxRefcountGlob anchorPtr
    (Size.fromBytesConst 8) (staticLitN extraGid) hNotMem hNodup₀ hAnchor hPos hInb (by decide))
  iframe Hinb_anch Hinv₀ Hg

end StdArcU64GlobalsAndExtraInv

/-! ## Section 3: `ArcCloneCreditE`, `--consts bytes` Load Helpers, CAS-Loop View-Shifts, & Core `LFnSpec`s -/

section StdArcU64CoreSpecs

/-! ### 3.1 Unpack & `PlaceInboundsFor` Helpers on `stdArcU64HiTyRelWithSem` -/

section UnpackHelpers

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

theorem stdArcU64_hiOwnVal_unpack (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (x : StdU64) (mv : MrValue) :
    (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).hiOwnVal γt x mv ⊢@{IProp GF}
      ∃ ptr : MrThinPtr,
        ⌜mv = br.mkMrVal ptr ∧ ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (ptr.widen none)⌝ ∗
        stdArcU64OwnRel γ_ov arcSem br γt x (br.mkVal ptr) := by
  dsimp only [stdArcU64HiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨%v, Hc, _, Hown⟩
  icases (br.concretizes_iff v mv).mp $$ Hc with %⟨ptr, hv, hmv, hnz, hraw⟩
  subst hv
  iexists ptr
  isplitr; · ipureintro; exact ⟨hmv, hnz, hraw⟩
  iexact Hown

theorem stdArcU64_ownHiPlace_unpack (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (hsized : arcSem.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (x : StdU64) (v_arc : LLBCVal) :
    (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).ownHiPlace γt p x v_arc ⊢@{IProp GF}
      ∃ ptr : MrThinPtr,
        ⌜ptr.addr ≠ 0 ∧ RawPtrValid X86_64 pc.env .None (ptr.widen none)⌝ ∗
        live_place_pts X86_64 pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗
        stdArcU64OwnRel γ_ov arcSem br γt x (br.mkVal ptr) := by
  iintro Hown
  icases (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).hi_load_val_hiPlace γt p x v_arc hsized $$ Hown with
    ⟨%mv, Hpts, _, Hval⟩
  icases stdArcU64_hiOwnVal_unpack γ_ov arcSem br γt x mv $$ Hval with ⟨%ptr, %⟨hmv, hnz, hraw⟩, Hown'⟩
  subst hmv
  irevert Hpts; dsimp only [stdArcU64HiTyRelWithSem, mkNoSafePtrHiTyRel]; iintro Hpts
  iexists ptr
  isplitr; · ipureintro; exact ⟨hnz, hraw⟩
  iframe Hpts Hown'

theorem stdArcU64_shrHiPlace_unpack (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q p x w u ⊢@{IProp GF}
      stdArcU64ShrRel γ_ov arcSem br γt q x w u ∗ arcSem.shrPlace γt q p u := .rfl

theorem stdArcU64_shrHiPlace_pack (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ∗ arcSem.shrPlace γt q p u ⊢@{IProp GF}
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q p x w u := .rfl

theorem placeInboundsFor_stdArcU64HiTyRelWithSem_live (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (harc_lay : arcSem.resolvedTy.ty.layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)))
    (p : MrPlace) :
    PlaceInboundsFor (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) p ⊢@{IProp GF}
      live_place_inbounds X86_64 p (Target.ptrSize X86_64) :=
  PlaceInboundsFor_sized_live (H := stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) harc_lay

end UnpackHelpers

/-! ### 3.2 `ArcCloneCreditE` Overflow-Permit Effect & `arcCloneCreditMagicSpecs` -/

/-- Request type checking/framing a reusable per-thread `Arc::clone` overflow permit (`arcCredit γ_ov 1`). -/
inductive ArcCloneCreditReq : Type where
  | checkClonePermit
  deriving DecidableEq, Repr, BEq

@[reducible] def ArcCloneCreditResp : ArcCloneCreditReq → Type
  | .checkClonePermit => Unit

/-- `ITree.Effect` for `Arc::clone` overflow-credit permits. -/
@[implicit_reducible] def ArcCloneCreditE : _root_.ITree.Effect.{0} where
  I := ArcCloneCreditReq
  O := ArcCloneCreditResp

unif_hint where
  |- ArcCloneCreditE.O .checkClonePermit ≟ Unit

/-- Trigger `ArcCloneCreditReq.checkClonePermit` inside any `[ArcCloneCreditE -< E]`. -/
def ArcCloneCreditE.checkClonePermit {E : _root_.ITree.Effect.{0}} [ArcCloneCreditE -< E] :
    _root_.ITree.ITree E Unit :=
  ArcCloneCreditE.trigger .checkClonePermit

/-- `MagicSpecs` backing `ArcCloneCreditE` with `arcCredit γ_ov 1` (reusable across arbitrarily many
    normal `Arc::clone` calls; consumed only on a `MAX_REFCOUNT` overflow abort!). -/
noncomputable def arcCloneCreditMagicSpecs {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [ArcLibGS GF] (γ_ov : GName) : MagicSpecs GF ArcCloneCreditE :=
  MagicSpecs.ofHoare fun q =>
    match q with
    | .checkClonePermit =>
      some (_root_.Aeneas.ITree.HoareMagicSpec.mkSimple
        (arcCredit (GF := GF) γ_ov 1) (fun () => arcCredit (GF := GF) γ_ov 1))

/-- Layer-1 `ITree` model for `std::sync::Arc<u64>::clone(&self) -> Arc<u64>` over `[ArcCloneCreditE -< Eff]`. -/
noncomputable def stdArcClone_itree {Eff : _root_.ITree.Effect.{0}} [ArcCloneCreditE -< Eff]
    {α : Type} (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := do
  ArcCloneCreditE.checkClonePermit (E := termE ⊕ₑ Eff)
  pure x

theorem stdArcClone_itree_eq {Eff : _root_.ITree.Effect.{0}} [sub : ArcCloneCreditE -< Eff]
    {α : Type} (x : α) :
    (stdArcClone_itree (Eff := Eff) x : _root_.ITree.ITree (termE ⊕ₑ Eff) α) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map .checkClonePermit).1)
        (fun _ => _root_.ITree.ITree.ret x) := by
  have hc : (ArcCloneCreditE.checkClonePermit : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map .checkClonePermit).1)
        (fun o => _root_.ITree.ITree.ret ((sub.map .checkClonePermit).2 o)) := rfl
  unfold stdArcClone_itree; rw [hc, _root_.ITree.vis_bind]; congr 1; funext o
  exact @pure_bind (_root_.ITree.ITree (termE ⊕ₑ Eff)) _ _ _ _
    ((sub.map .checkClonePermit).2 o) (fun _ => _root_.Pure.pure x)

/-- Step rule for `stdArcClone_itree x` in functional `wpWith` proofs: frames `arcCredit γ_ov 1`
    and immediately returns `arcCredit γ_ov 1` to the continuation! -/
theorem wpWith_stdArcClone_itree {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [ArcLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} [sub : ArcCloneCreditE -< Eff]
    {MSpecs : MagicSpecs GF Eff} {TermPost : TerminationInfo → IProp GF} (γ_ov : GName)
    (hsub : ∀ (M : CoPset) (Ψ : Unit → IProp GF),
      (arcCloneCreditMagicSpecs (GF := GF) γ_ov).run .checkClonePermit M Ψ ⊢@{IProp GF}
        MSpecs.run (sub.map .checkClonePermit).1 M (fun o => Ψ ((sub.map .checkClonePermit).2 o)))
    {α : Type} (x : α) (Φ : α → IProp GF) :
    arcCredit (GF := GF) γ_ov 1 ∗ (arcCredit (GF := GF) γ_ov 1 -∗ Φ x) ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost (stdArcClone_itree (Eff := Eff) x) Φ := by
  iintro ⟨Hcred, Hk⟩
  rw [stdArcClone_itree_eq x, wpWith_vis_eff]; simp only [wpWith_ret, MagicSpecs.run_fupd]
  iapply (hsub ⊤ (fun _ => Φ x))
  unfold arcCloneCreditMagicSpecs MagicSpecs.ofHoare _root_.Aeneas.ITree.HoareMagicSpec.mkSimple
  dsimp only; imodintro
  isplitr; · ipureintro; exact LawfulSet.empty_subset
  iexists (); isplitl [Hcred]; { iexact Hcred }
  iintro %_ Hcred'; imodintro; iapply Hk; iexact Hcred'

/-- Consuming-polarity elimination coupling for `arcCloneCreditMagicSpecs γ_ov` (composes with `MagicSpecs.sum`). -/
theorem arcCloneCreditMagicSpecs_elim {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [ArcLibGS GF] (γ_ov : GName) (M : CoPset) (Ψ : Unit → IProp GF) :
    (arcCloneCreditMagicSpecs (GF := GF) γ_ov).run .checkClonePermit M Ψ ⊢@{IProp GF}
      |={M}=> arcCredit (GF := GF) γ_ov 1 ∗ (arcCredit (GF := GF) γ_ov 1 ={M}=∗ Ψ ()) := by
  unfold arcCloneCreditMagicSpecs MagicSpecs.ofHoare _root_.Aeneas.ITree.HoareMagicSpec.mkSimple
  dsimp only; iintro H; imod H with ⟨%_, %_, Hcred, Hk⟩; imodintro
  isplitl [Hcred]; { iexact Hcred }
  iintro Hcred'; imod Hk $$ %() Hcred' with HΨ; imodintro; iexact HΨ

/-! ### 3.3 `--consts bytes` Read-Only Global Load Helper -/

/-- Evaluate `.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) gTy)`
    directly from persistent `roGlobalPts env gName gv gTy gSz`. -/
theorem iwp_evalValue_load_roGlobalPts {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (th : Thread (BasicMem X86_64))
    (gName : GlobalName) (gv : MrValue) (gTy : MiniRust.Ty) (gSz : Size)
    (R : IProp GF)
    (hwf : gTy.Wf X86_64 env.prog)
    (hderef : val_valid X86_64 env gv gTy ∗ R ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang gv gTy).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(val_valid X86_64 env gv gTy ∗ R) }}) :
    roGlobalPts env gName gv gTy gSz ∗ R ⊢@{IProp GF}
      WPi (embedLangStep tid (th.evalValueLang env
          (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) gTy))).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun res => iprop(⌜res = ((gv, gTy), th)⌝ ∗ val_valid X86_64 env gv gTy ∗ R) }} := by
  iintro ⟨#Hro, HR⟩
  iunfold roGlobalPts at Hro
  icases Hro with ⟨%gPtr, %⟨hgetG, _, hinbG⟩, #Hpts_live, _⟩
  ihave #Hpts := live_place_pts_to_place_pts env (cachePlace gPtr) .discard gv gTy $$ Hpts_live
  icases place_pts_decode (GF := GF) X86_64 env (cachePlace gPtr) .discard gv gTy $$ Hpts with
    ⟨%_, %_, #Hraw_g, #Hv_g⟩
  iunfold place_pts_raw at Hraw_g
  icases Hraw_g with ⟨%_, %_, %_, %_, %_, %_, %sz_g, %al_g,
    ⟨%_, %_, %_, %_, %hlay_g, %hal_g, %_⟩, #_, _⟩
  let Frame0 : IProp GF := iprop(place_pts X86_64 env (cachePlace gPtr) .discard gv gTy ∗
    val_valid X86_64 env gv gTy ∗ R)
  iapply (iwp_evalValue_load (threadWP env TermPost) NoErrPost tid th env _ _ Frame0)
  · iintro ⟨#Hp1, #Hv1, HR1⟩
    iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env _ gTy _ Frame0)
    · iintro ⟨#Hp2, #Hv2, HR2⟩
      have hinb0 : SpecInt.inBounds (gPtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
        simpa [Size.bytes, Size.ZERO] using hinbG
      iapply (wpi_apply_frame_emp Frame0
        (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env
          { name := gName, offset := Size.ZERO } cacheRawPtrTy gPtr hgetG hinb0))
      · intro ((p_val, p_ty), th1)
        iintro ⟨%hpval, #Hp3, #Hv3, HR3⟩
        rcases Prod.mk.inj hpval with ⟨hpvt, rfl⟩
        rcases Prod.mk.inj hpvt with ⟨rfl, rfl⟩
        let p0 : MrThinPtr := { addr := gPtr.addr + Size.ZERO.bytes, provenance := gPtr.provenance }
        have hptr0 : p0 = gPtr := by
          dsimp [p0]; rcases gPtr with ⟨a, pr⟩; simp [Size.bytes, Size.ZERO]
        iexists p0.widen none, .Raw .None, (.Sized sz_g al_g), al_g
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hlay_g, rfl⟩
        have hplace_eq : ({ ptr := p0.widen none, aligned := al_g.isAligned (p0.widen none).thin_pointer.addr } :
            MrPlace) = cachePlace gPtr := by
          rw [hptr0]; simp only [cachePlace, ThinPointer.widen] at hal_g ⊢; simp [hal_g]
        rw [hplace_eq]
        iexists .discard, gv, iprop(val_valid X86_64 env gv gTy ∗ R)
        isplitr; · ipureintro; exact ⟨hwf, hderef⟩
        isplitr; · iexact Hp3
        isplitl [HR3]; · isplitr [HR3]; { iexact Hv3 }; iexact HR3
        iintro ⟨_, ⟨#Hv4, HR4⟩⟩
        isplitr; · ipureintro; rfl
        isplitr [HR4]; { iexact Hv4 }; iexact HR4
      · isplitr [Hv2 HR2]; { iexact Hp2 }; isplitr [HR2]; { iexact Hv2 }; iexact HR2
    · isplitr [Hv1 HR1]; { iexact Hp1 }; isplitr [HR1]; { iexact Hv1 }; iexact HR1
  · isplitr [Hv_g HR]; { iexact Hpts }; isplitr [HR]; { iexact Hv_g }; iexact HR

/-! ### 3.4 3-Field `Arc<u64>` CAS-Loop Read & Compare-Exchange View-Shifts (`FN[69]` & `FN[95]`) -/

section CasLoopViewShifts

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Postcondition resource of `Arc<u64>::clone`'s `atomic_xadd(1)` CAS loop (`FN[69]`). -/
def stdArcU64CloneCasPost (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal)
    (oldVal : Int) : IProp GF :=
  iprop(∃ prev : Nat,
    ⌜oldVal = Int.ofNat prev ∧ 1 ≤ prev ∧
      (IntType.usizeTy X86_64).canRepresent (Int.ofNat prev) = true⌝ ∗
    stdArcU64ShrRel γ_ov arcSem br γt q x w u ∗
    if prev ≤ 2 ^ 63 - 1 then
      arcCredit (GF := GF) γ_ov 1 ∗ stdArcU64OwnRel γ_ov arcSem br γt x (br.mkVal w.ptr)
    else emp)

abbrev stdArcU64CloneCasInv (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) : IProp GF :=
  iprop(stdArcU64ShrRel γ_ov arcSem br γt q x w u ∗ arcCredit (GF := GF) γ_ov 1)

private theorem stdArc_usize_canRepresent_iff (z : Int) :
    (IntType.usizeTy X86_64).canRepresent z = true ↔ 0 ≤ z ∧ z < (2 : Int) ^ 64 := by
  change u64IntTy.canRepresent z = true ↔ 0 ≤ z ∧ z < (2 : Int) ^ 64
  simpa using (u64_canRepresent_iff z)

private theorem stdArc_usize_canRepresent_ofNat {k : Nat} (hk : k < 2 ^ 64) :
    (IntType.usizeTy X86_64).canRepresent (Int.ofNat k) = true :=
  (stdArc_usize_canRepresent_iff (Int.ofNat k)).mpr ⟨Int.natCast_nonneg k, by simpa using Int.ofNat_lt.mpr hk⟩

/-- Persistent read + CAS view-shifts for `Arc<u64>::clone`'s 5-block `atomic_xadd(1)` loop (`FN[69]`),
    plugging directly into `live_fn_spec_specialOp_atomicCasLoop`. -/
theorem stdArcU64_clone_casLoop_vs (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) :
    ⊢@{IProp GF}
      (□ (stdArcU64CloneCasInv γ_ov arcSem br γt q x w u -∗ ∃ (E : CoPset), |={⊤, E}=>
        ∃ dq c0,
          live_place_pts X86_64 pc.env { ptr := w.ptr.widen none, aligned := true } dq (.Int c0) (.Int (IntType.usizeTy X86_64)) ∗
          (live_place_pts X86_64 pc.env { ptr := w.ptr.widen none, aligned := true } dq (.Int c0) (.Int (IntType.usizeTy X86_64))
            ={E, ⊤}=∗ stdArcU64CloneCasInv γ_ov arcSem br γt q x w u))) ∗
      (□ (∀ curVal : Int, stdArcU64CloneCasInv γ_ov arcSem br γt q x w u -∗ ∃ (E : CoPset), |={⊤, E}=>
        ∃ dq oldVal,
          ⌜curVal = oldVal → dq = .own 1⌝ ∗
          live_place_pts X86_64 pc.env { ptr := w.ptr.widen none, aligned := true } dq (.Int oldVal) (.Int (IntType.usizeTy X86_64)) ∗
          (live_place_pts X86_64 pc.env { ptr := w.ptr.widen none, aligned := true } dq
            (.Int (if curVal = oldVal then evalCasLoopOp .Add curVal 1 (IntType.usizeTy X86_64) else oldVal))
            (.Int (IntType.usizeTy X86_64))
            ={E, ⊤}=∗ if curVal = oldVal then stdArcU64CloneCasPost γ_ov arcSem br γt q x w u oldVal
              else stdArcU64CloneCasInv γ_ov arcSem br γt q x w u))) := by
  have hs_eq : stdArcStrongPlace w.ptr = { ptr := w.ptr.widen none, aligned := true } :=
    stdArcStrongPlace_eq w.ptr
  have hu64_eq : u64Ty = .Int (IntType.usizeTy X86_64) := rfl
  isplitr
  · imodintro; iintro ⟨Hshr, Hcred1⟩
    iunfold stdArcU64ShrRel at Hshr; icases Hshr with ⟨%hp, #Hinv, #Hcinv, Hown_sh, Hpts_sh⟩
    iunfold stdArcU64Inv at Hinv; icases Hinv with ⟨%hp_inv, #Hmax_ov, #Hinfo, #Hinv_core⟩
    iexists ((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ))
    imod (CancelableInvariant.acc (E := ⊤) (fun _ _ => CoPset.mem_full)) $$ Hcinv Hown_sh with ⟨>Hfrag, Hown_sh, Hclose_sh⟩
    imod (inv_acc (E := ⊤ \ ↑arcShrInvN) (N := arcHiInvN w.γ) (arcHiInvN_sub_top_diff_shr w.γ)) $$ Hinv_core with
      ⟨>Hbody, Hclose_inv⟩
    iunfold stdArcU64InvBody at Hbody; icases Hbody with (⟨%n, %q_live, %q_vault, %over, Hcore⟩ | Hz)
    · iunfold stdArcU64InvLiveCore at Hcore
      icases Hcore with ⟨%hcore_p, Hauth, Hov, Hslot, Hmeta, Hpad, Hs, Hw, Hd⟩
      imodintro; iexists (.own 1), (Int.ofNat n.val); rw [← hs_eq, ← hu64_eq]; isplitl [Hs]; { iexact Hs }
      iintro Hs'
      imod Hclose_inv $$ [Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd] with _
      · inext; unfold stdArcU64InvBody; ileft; iexists n, q_live, q_vault, over
        unfold stdArcU64InvLiveCore; isplitr; { ipureintro; exact hcore_p }
        iframe Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd
      imod Hclose_sh $$ [Hfrag] with _; { inext; iexact Hfrag }
      imodintro; isplitr [Hcred1]
      · unfold stdArcU64ShrRel; isplitr; { ipureintro; exact hp }
        isplitr; { unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core }
        iframe Hcinv Hown_sh Hpts_sh
      · iexact Hcred1
    · icases arcHiAuthZero_frag_false (GF := GF) $$ Hz Hfrag with %hf; exact False.elim hf
  · imodintro; iintro %curVal ⟨Hshr, Hcred1⟩
    iunfold stdArcU64ShrRel at Hshr; icases Hshr with ⟨%hp, #Hinv, #Hcinv, Hown_sh, Hpts_sh⟩
    iunfold stdArcU64Inv at Hinv; icases Hinv with ⟨%hp_inv, #Hmax_ov, #Hinfo, #Hinv_core⟩
    iexists ((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ))
    imod (CancelableInvariant.acc (E := ⊤) (fun _ _ => CoPset.mem_full)) $$ Hcinv Hown_sh with ⟨>Hfrag, Hown_sh, Hclose_sh⟩
    imod (inv_acc (E := ⊤ \ ↑arcShrInvN) (N := arcHiInvN w.γ) (arcHiInvN_sub_top_diff_shr w.γ)) $$ Hinv_core with
      ⟨>Hbody, Hclose_inv⟩
    iunfold stdArcU64InvBody at Hbody; icases Hbody with (⟨%n, %q_live, %q_vault, %over, Hcore⟩ | Hz)
    · iunfold stdArcU64InvLiveCore at Hcore
      icases Hcore with ⟨%⟨hq_sum, hn_over, hover_cap, hnRep⟩, Hauth, Hov, Hslot, Hmeta, Hpad, Hs, Hw, Hd⟩
      imodintro; iexists (.own 1), (Int.ofNat n.val); isplitr; { ipureintro; intro _; rfl }
      rw [← hs_eq, ← hu64_eq]; isplitl [Hs]; { iexact Hs }; iintro Hs'
      by_cases hhit : curVal = Int.ofNat n.val
      · simp only [hhit, ↓reduceIte]
        have hqv_half : q_vault = q_vault.half + q_vault.half := (Qp.half_add_half q_vault).symm
        have hsum_new : (q_live + q_vault.half) + q_vault.half = 1 := by
          apply Subtype.ext; have h1 := congrArg Subtype.val hq_sum; have h2 := congrArg Subtype.val hqv_half
          simp only [Qp.val_add] at h1 h2 ⊢; grind
        have hv_sum : (q_live + q_vault.half).val ≤ 1 := by
          have h1 := congrArg Subtype.val hsum_new; have h2 := q_vault.half.2
          simp only [Qp.val_add] at h1; grind
        imod (stdArcU64_clone_mint_upd (q_new := q_vault.half) hv_sum) $$ Hauth Hfrag with ⟨Hauth', Hfrag, Hfrag_new⟩
        ihave Hd_split_in := (show live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own q_vault) (.Int x.val) u64Ty ⊢@{IProp GF}
            live_place_pts X86_64 pc.env (stdArcDataPlace w.ptr) (.own (q_vault.half + q_vault.half)) (.Int x.val) u64Ty
          from by rw [← hqv_half]) $$ Hd
        icases live_place_pts_split pc.env (stdArcDataPlace w.ptr) q_vault.half q_vault.half (.Int x.val) u64Ty $$ Hd_split_in with
          ⟨Hd_vault', Hd_new⟩
        by_cases hle_max : n.val ≤ 2 ^ 63 - 1
        · have hn1_le : n.val + 1 ≤ 2 ^ 63 + over := by omega
          have hn1_rep := stdArc_usize_canRepresent_ofNat (k := n.val + 1) (by omega)
          have heval : evalCasLoopOp .Add (Int.ofNat n.val) 1 (IntType.usizeTy X86_64) = Int.ofNat (n.val + 1) :=
            bringInBounds_eq_of_canRepresent (IntType.usizeTy X86_64) (Int.ofNat (n.val + 1)) hn1_rep
          ihave Hs'' := (show live_place_pts X86_64 pc.env (stdArcStrongPlace w.ptr) (.own 1)
                (.Int (evalCasLoopOp .Add (Int.ofNat n.val) 1 (IntType.usizeTy X86_64))) u64Ty ⊢@{IProp GF}
              live_place_pts X86_64 pc.env (stdArcStrongPlace w.ptr) (.own 1) (.Int (Int.ofNat (n.val + 1))) u64Ty
            from by rw [heval]) $$ Hs'
          imod Hclose_inv $$ [Hauth' Hov Hslot Hmeta Hpad Hs'' Hw Hd_vault'] with _
          · inext; unfold stdArcU64InvBody; ileft
            iexists ⟨n.val + 1, Nat.succ_pos n.val⟩, (q_live + q_vault.half), q_vault.half, over
            unfold stdArcU64InvLiveCore; isplitr; { ipureintro; exact ⟨hsum_new, hn1_le, hover_cap, hn1_rep⟩ }
            iframe Hauth' Hov Hslot Hmeta Hpad Hs'' Hw Hd_vault'
          imod Hclose_sh $$ [Hfrag] with _; { inext; iexact Hfrag }
          imodintro; unfold stdArcU64CloneCasPost; iexists n.val
          isplitr; { ipureintro; exact ⟨rfl, n.pos, hnRep⟩ }; simp only [hle_max, ↓reduceIte]
          isplitl [Hown_sh Hpts_sh]
          · unfold stdArcU64ShrRel; isplitr; { ipureintro; exact hp }
            isplitr; { unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core }
            iframe Hcinv Hown_sh Hpts_sh
          isplitl [Hcred1]; { iexact Hcred1 }
          unfold stdArcU64OwnRel; iexists w.ptr, w.id, w.γ, q_vault.half
          isplitr; { ipureintro; exact ⟨rfl, hp.2.1, hp.2.2⟩ }
          isplitr; { unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core }
          iframe Hfrag_new Hd_new
        · ihave Hov_plus := (show stdArcOvCred γ_ov over ∗ arcCredit γ_ov 1 ⊢@{IProp GF}
              arcCredit (GF := GF) γ_ov (over + 1) from by
            unfold stdArcOvCred
            by_cases ho0 : over = 0
            · subst ho0; simp only [↓reduceIte, Nat.zero_add]; iintro ⟨_, H1⟩; iexact H1
            · simp only [ho0, ↓reduceIte]; iintro ⟨Ho, H1⟩
              iapply (arcCredit_op (GF := GF) γ_ov over 1).mpr; iframe Ho H1) $$ [Hov Hcred1]
          · iframe Hov Hcred1
          ihave %hover1_cap := arcCap_valid $$ Hmax_ov Hov_plus
          have hn1_le : n.val + 1 ≤ 2 ^ 63 + (over + 1) := by omega
          have hn1_rep := stdArc_usize_canRepresent_ofNat (k := n.val + 1) (by
            have hc : stdArcOvCap = 2 ^ 63 - 2 := rfl; omega)
          have heval : evalCasLoopOp .Add (Int.ofNat n.val) 1 (IntType.usizeTy X86_64) = Int.ofNat (n.val + 1) :=
            bringInBounds_eq_of_canRepresent (IntType.usizeTy X86_64) (Int.ofNat (n.val + 1)) hn1_rep
          ihave Hs'' := (show live_place_pts X86_64 pc.env (stdArcStrongPlace w.ptr) (.own 1)
                (.Int (evalCasLoopOp .Add (Int.ofNat n.val) 1 (IntType.usizeTy X86_64))) u64Ty ⊢@{IProp GF}
              live_place_pts X86_64 pc.env (stdArcStrongPlace w.ptr) (.own 1) (.Int (Int.ofNat (n.val + 1))) u64Ty
            from by rw [heval]) $$ Hs'
          imod Hclose_inv $$ [Hauth' Hov_plus Hslot Hmeta Hpad Hs'' Hw Hd_vault'] with _
          · inext; unfold stdArcU64InvBody; ileft
            iexists ⟨n.val + 1, Nat.succ_pos n.val⟩, (q_live + q_vault.half), q_vault.half, (over + 1)
            unfold stdArcU64InvLiveCore stdArcOvCred; simp only [Nat.succ_ne_zero, ↓reduceIte]
            isplitr; { ipureintro; exact ⟨hsum_new, hn1_le, hover1_cap, hn1_rep⟩ }
            iframe Hauth' Hov_plus Hslot Hmeta Hpad Hs'' Hw Hd_vault'
          imod Hclose_sh $$ [Hfrag] with _; { inext; iexact Hfrag }
          imodintro; unfold stdArcU64CloneCasPost; iexists n.val
          isplitr; { ipureintro; exact ⟨rfl, n.pos, hnRep⟩ }; simp only [hle_max, ↓reduceIte]
          isplitl [Hown_sh Hpts_sh]
          · unfold stdArcU64ShrRel; isplitr; { ipureintro; exact hp }
            isplitr; { unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core }
            iframe Hcinv Hown_sh Hpts_sh
          · itrivial
      · simp only [hhit, ↓reduceIte]
        imod Hclose_inv $$ [Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd] with _
        · inext; unfold stdArcU64InvBody; ileft; iexists n, q_live, q_vault, over
          unfold stdArcU64InvLiveCore; isplitr; { ipureintro; exact ⟨hq_sum, hn_over, hover_cap, hnRep⟩ }
          iframe Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd
        imod Hclose_sh $$ [Hfrag] with _; { inext; iexact Hfrag }
        imodintro; isplitr [Hcred1]
        · unfold stdArcU64ShrRel; isplitr; { ipureintro; exact hp }
          isplitr; { unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core }
          iframe Hcinv Hown_sh Hpts_sh
        · iexact Hcred1
    · icases arcHiAuthZero_frag_false (GF := GF) $$ Hz Hfrag with %hf; exact False.elim hf

/-- Postcondition resource of `Arc<u64>::drop`'s `atomic_xsub(1)` CAS loop (`FN[95]` on `strong @ 0`). -/
def stdArcU64DropCasPost (env : GlobalEnv (BasicMem X86_64))
    (ptr : MrThinPtr) (id : AllocId) (x : StdU64) (oldVal : Int) : IProp GF :=
  iprop(∃ prev : Nat,
    ⌜oldVal = Int.ofNat prev ∧ 1 ≤ prev ∧
      (IntType.usizeTy X86_64).canRepresent (Int.ofNat prev) = true⌝ ∗
    if prev = 1 then
      stackSlotTok X86_64 id .Heap ptr.addr (Size.fromBytesConst 24) ⟨3⟩ ∗
      place_meta X86_64 (stdArcInnerPlace ptr) stdArcInnerU64Ty id Size.ZERO ∗
      stdArcInnerU64Pad id ∗
      live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1) (.Int 0) u64Ty ∗
      live_place_pts X86_64 env (stdArcWeakPlace ptr) (.own 1) (.Int 1) u64Ty ∗
      live_place_pts X86_64 env (stdArcDataPlace ptr) (.own 1) (.Int x.val) u64Ty
    else emp)

abbrev stdArcU64DropCasInv (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (q : Qp) (x : StdU64) : IProp GF :=
  iprop(stdArcU64Inv env γ_ov ptr id γ x ∗ arcHiFrag (GF := GF) γ q ∗
    live_place_pts X86_64 env (stdArcDataPlace ptr) (.own q) (.Int x.val) u64Ty)

omit [LLBCBaseGS GF] in
/-- Persistent read + CAS view-shifts for `Arc<u64>::drop`'s 5-block `atomic_xsub(1)` loop (`FN[95]`
    on `strong @ 0`), plugging directly into `live_fn_spec_specialOp_atomicCasLoop`. -/
theorem stdArcU64_drop_casLoop_vs (env : GlobalEnv (BasicMem X86_64))
    (γ_ov : GName) (ptr : MrThinPtr) (id : AllocId) (γ : GName) (q : Qp) (x : StdU64) :
    ⊢@{IProp GF}
      (□ (stdArcU64DropCasInv env γ_ov ptr id γ q x -∗ ∃ (E : CoPset), |={⊤, E}=>
        ∃ dq c0,
          live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int (IntType.usizeTy X86_64)) ∗
          (live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int (IntType.usizeTy X86_64))
            ={E, ⊤}=∗ stdArcU64DropCasInv env γ_ov ptr id γ q x))) ∗
      (□ (∀ curVal : Int, stdArcU64DropCasInv env γ_ov ptr id γ q x -∗ ∃ (E : CoPset), |={⊤, E}=>
        ∃ dq oldVal,
          ⌜curVal = oldVal → dq = .own 1⌝ ∗
          live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int (IntType.usizeTy X86_64)) ∗
          (live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq
            (.Int (if curVal = oldVal then evalCasLoopOp .Sub curVal 1 (IntType.usizeTy X86_64) else oldVal))
            (.Int (IntType.usizeTy X86_64))
            ={E, ⊤}=∗ if curVal = oldVal then stdArcU64DropCasPost env ptr id x oldVal
              else stdArcU64DropCasInv env γ_ov ptr id γ q x))) := by
  have hs_eq : stdArcStrongPlace ptr = { ptr := ptr.widen none, aligned := true } :=
    stdArcStrongPlace_eq ptr
  have hu64_eq : u64Ty = .Int (IntType.usizeTy X86_64) := rfl
  isplitr
  · imodintro; iintro ⟨#Hinv, Hfrag, Hd_h⟩
    iunfold stdArcU64Inv at Hinv; icases Hinv with ⟨%hp_inv, #Hmax_ov, #Hinfo, #Hinv_core⟩
    iexists (⊤ \ ↑(arcHiInvN γ))
    imod (inv_acc (E := ⊤) (N := arcHiInvN γ) (fun _ _ => CoPset.mem_full)) $$ Hinv_core with ⟨>Hbody, Hclose_inv⟩
    iunfold stdArcU64InvBody at Hbody; icases Hbody with (⟨%n, %q_live, %q_vault, %over, Hcore⟩ | Hz)
    · iunfold stdArcU64InvLiveCore at Hcore
      icases Hcore with ⟨%hcore_p, Hauth, Hov, Hslot, Hmeta, Hpad, Hs, Hw, Hd⟩
      imodintro; iexists (.own 1), (Int.ofNat n.val); rw [← hs_eq, ← hu64_eq]; isplitl [Hs]; { iexact Hs }
      iintro Hs'
      imod Hclose_inv $$ [Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd] with _
      · inext; unfold stdArcU64InvBody; ileft; iexists n, q_live, q_vault, over
        unfold stdArcU64InvLiveCore; isplitr; { ipureintro; exact hcore_p }
        iframe Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd
      imodintro; isplitr
      · unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core
      iframe Hfrag Hd_h
    · icases arcHiAuthZero_frag_false (GF := GF) $$ Hz Hfrag with %hf; exact False.elim hf
  · imodintro; iintro %curVal ⟨#Hinv, Hfrag, Hd_h⟩
    iunfold stdArcU64Inv at Hinv; icases Hinv with ⟨%hp_inv, #Hmax_ov, #Hinfo, #Hinv_core⟩
    iexists (⊤ \ ↑(arcHiInvN γ))
    imod (inv_acc (E := ⊤) (N := arcHiInvN γ) (fun _ _ => CoPset.mem_full)) $$ Hinv_core with ⟨>Hbody, Hclose_inv⟩
    iunfold stdArcU64InvBody at Hbody; icases Hbody with (⟨%n, %q_live, %q_vault, %over, Hcore⟩ | Hz)
    · iunfold stdArcU64InvLiveCore at Hcore
      icases Hcore with ⟨%⟨hq_sum, hn_over, hover_cap, hnRep⟩, Hauth, Hov, Hslot, Hmeta, Hpad, Hs, Hw, Hd⟩
      imodintro; iexists (.own 1), (Int.ofNat n.val); isplitr; { ipureintro; intro _; rfl }
      rw [← hs_eq, ← hu64_eq]; isplitl [Hs]; { iexact Hs }; iintro Hs'
      by_cases hhit : curVal = Int.ofNat n.val
      · simp only [hhit, ↓reduceIte]
        have hpredRep := stdArc_usize_canRepresent_ofNat (k := n.val - 1) (by
          have hc : stdArcOvCap = 2 ^ 63 - 2 := rfl; omega)
        have heval : evalCasLoopOp .Sub (Int.ofNat n.val) 1 (IntType.usizeTy X86_64) = Int.ofNat (n.val - 1) := by
          have hsub : Int.ofNat n.val - 1 = Int.ofNat (n.val - 1) := (Int.ofNat_sub n.pos).symm
          dsimp only [evalCasLoopOp]; rw [hsub]
          exact bringInBounds_eq_of_canRepresent (IntType.usizeTy X86_64) (Int.ofNat (n.val - 1)) hpredRep
        ihave Hs'' := (show live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1)
              (.Int (evalCasLoopOp .Sub (Int.ofNat n.val) 1 (IntType.usizeTy X86_64))) u64Ty ⊢@{IProp GF}
            live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1) (.Int (Int.ofNat (n.val - 1))) u64Ty
          from by rw [heval]) $$ Hs'
        by_cases hgt : 1 < n.val
        · have hneq1 : n.val ≠ 1 := by omega
          imod (stdArcU64_drop_gt1_upd (n := n) (q_live := q_live) (q_h := q) hgt) $$ Hauth Hfrag with
            ⟨%q_rem, %hq_split, Hauth'⟩
          have hq_rem_match : q_rem + (q + q_vault) = 1 := by
            apply Subtype.ext; have h1 := congrArg Subtype.val hq_sum; have h2 := congrArg Subtype.val hq_split
            simp only [Qp.val_add] at h1 h2 ⊢; grind
          icases live_place_pts_combine env (stdArcDataPlace ptr) (.own q) (.own q_vault)
              (.Int x.val) (.Int x.val) u64Ty $$ Hd_h Hd with ⟨Hd_comb, _⟩
          have hdq_eq : (DFrac.own q • DFrac.own q_vault) = DFrac.own (q + q_vault) := rfl
          ihave Hd_comb' := (show live_place_pts X86_64 env (stdArcDataPlace ptr) (DFrac.own q • DFrac.own q_vault) (.Int x.val) u64Ty ⊢@{IProp GF}
              live_place_pts X86_64 env (stdArcDataPlace ptr) (.own (q + q_vault)) (.Int x.val) u64Ty
            from by rw [hdq_eq]) $$ Hd_comb
          imod Hclose_inv $$ [Hauth' Hov Hslot Hmeta Hpad Hs'' Hw Hd_comb'] with _
          · inext; unfold stdArcU64InvBody; ileft
            iexists ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem, (q + q_vault), over
            unfold stdArcU64InvLiveCore
            isplitr; { ipureintro; exact ⟨hq_rem_match, show n.val - 1 ≤ 2 ^ 63 + over from by omega, hover_cap, hpredRep⟩ }
            iframe Hauth' Hov Hslot Hmeta Hpad Hs'' Hw Hd_comb'
          imodintro; unfold stdArcU64DropCasPost; iexists n.val
          isplitr; { ipureintro; exact ⟨rfl, n.pos, hnRep⟩ }; simp only [hneq1, ↓reduceIte]; itrivial
        · have heq1 : n.val = 1 := by have := n.pos; omega
          imod (stdArcU64_drop_eq1_upd (n := n) (q_live := q_live) (q_h := q) heq1) $$ Hauth Hfrag with ⟨%hq_eq_live, Hz⟩
          imod Hclose_inv $$ [Hz] with _; { inext; unfold stdArcU64InvBody; iright; iexact Hz }
          imodintro
          have h0 : n.val - 1 = 0 := by omega
          ihave Hs0 := (show live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1)
                (.Int (Int.ofNat (n.val - 1))) u64Ty ⊢@{IProp GF}
              live_place_pts X86_64 env (stdArcStrongPlace ptr) (.own 1) (.Int 0) u64Ty
            from by rw [h0]; exact .rfl) $$ Hs''
          icases live_place_pts_combine env (stdArcDataPlace ptr) (.own q) (.own q_vault)
              (.Int x.val) (.Int x.val) u64Ty $$ Hd_h Hd with ⟨Hd_comb, _⟩
          have hdq1 : (DFrac.own q • DFrac.own q_vault) = DFrac.own 1 := by
            show DFrac.own (q + q_vault) = DFrac.own 1; rw [hq_eq_live, hq_sum]
          ihave Hd1 := (show live_place_pts X86_64 env (stdArcDataPlace ptr) (DFrac.own q • DFrac.own q_vault) (.Int x.val) u64Ty ⊢@{IProp GF}
              live_place_pts X86_64 env (stdArcDataPlace ptr) (.own 1) (.Int x.val) u64Ty
            from by rw [hdq1]) $$ Hd_comb
          unfold stdArcU64DropCasPost; iexists n.val
          isplitr; { ipureintro; exact ⟨rfl, n.pos, hnRep⟩ }; simp only [heq1, ↓reduceIte]
          iframe Hslot Hmeta Hpad Hs0 Hw Hd1
      · simp only [hhit, ↓reduceIte]
        imod Hclose_inv $$ [Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd] with _
        · inext; unfold stdArcU64InvBody; ileft; iexists n, q_live, q_vault, over
          unfold stdArcU64InvLiveCore; isplitr; { ipureintro; exact ⟨hq_sum, hn_over, hover_cap, hnRep⟩ }
          iframe Hauth Hov Hslot Hmeta Hpad Hs' Hw Hd
        imodintro; isplitr
        · unfold stdArcU64Inv; isplitr; { ipureintro; exact hp_inv }; iframe Hmax_ov Hinfo Hinv_core
        iframe Hfrag Hd_h
    · icases arcHiAuthZero_frag_false (GF := GF) $$ Hz Hfrag with %hf; exact False.elim hf

end CasLoopViewShifts

/-! ### 3.5 Core `LFnSpec` Definitions for 3-Field `std::sync::Arc<u64>` -/

section CoreLFnSpecs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Core `LFnSpec` for `std::sync::Arc<u64>::new(x : u64) -> Arc<u64>`. -/
noncomputable def stdArcNewWpSpec (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (Φ : StdU64 → IProp GF) (x : StdU64) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun _ args => iprop(⌜args = [(.Int x.val, u64Ty)]⌝ ∗ Φ x))
    (fun γt rv => iprop(
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).hiOwnVal γt x rv ∗ Φ x))

/-- Core `LFnSpec` for `<std::sync::Arc<u64> as Clone>::clone(&self) -> Arc<u64>`,
    accepting `arcCredit γ_ov 1` and `TermPost .Abort` and returning `arcCredit γ_ov 1`
    on normal return (`oldCount ≤ 2^63 - 1`). -/
noncomputable def stdArcCloneWpSpec (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (arcPointee : PointeeInfo) (TermPost : TerminationInfo → IProp GF)
    (p : MrPlace) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable arcPointee))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds X86_64 p (Target.ptrSize X86_64) ∗
      arcCredit (GF := GF) γ_ov 1 ∗
      TermPost .Abort))
    (fun γt rv => iprop(
      ⌜rv = br.mkMrVal w.ptr⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).hiOwnVal γt x rv ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q p x w u ∗
      arcCredit (GF := GF) γ_ov 1))

/-- Core `LFnSpec` for `<std::sync::Arc<u64> as Deref>::deref(&self) -> &u64` (lock-free!). -/
noncomputable def stdArcDerefWpSpec (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (arcPointee : PointeeInfo)
    (p : MrPlace) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable arcPointee))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds X86_64 p (Target.ptrSize X86_64)))
    (fun γt rv => iprop(
      ⌜rv = .Ptr (stdArcDataPlace w.ptr).ptr⌝ ∗
      (stdU64HiTyRel Eff pc).shrHiPlace γt (q.half * w.q_arc) (stdArcDataPlace w.ptr) x () (.int x.val) ∗
      PlaceInboundsFor (stdU64HiTyRel Eff pc) (stdArcDataPlace w.ptr) ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q.half p x w u ∗
      ((stdU64HiTyRel Eff pc).shrHiPlace γt (q.half * w.q_arc) (stdArcDataPlace w.ptr) x () (.int x.val) -∗
        (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q.half p x w u -∗
        (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt q p x w u)))

/-- Core `LFnSpec` for `std::sync::Arc<u64>` `drop_glue(&mut self)`. -/
noncomputable def stdArcDropGlueSpec (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (callerPtrTy : PtrType) (p : MrPlace) (x : StdU64) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(∃ v_arc : LLBCVal,
      ⌜args = [(.Ptr p.ptr, .Ptr callerPtrTy)] ∧ p.ptr.metadata = none ∧
        p.aligned = true ∧ p.ptr.thin_pointer.addr ≠ 0⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).ownHiPlace γt p x v_arc ∗
      live_place_inbounds X86_64 p (Target.ptrSize X86_64)))
    (fun _ rv => iprop(
      ⌜rv = .Tuple []⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).deinitPlace p))

/-- `wpWith`-coupled `LFnSpec` for `std::sync::Arc<u64>` `drop_glue(&mut self)`. -/
noncomputable def stdArcDropGlueWpSpec (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (callerPtrTy : PtrType) (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : Unit → IProp GF)
    (p : MrPlace) (x : StdU64) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(∃ v_arc : LLBCVal,
      ⌜args = [(.Ptr p.ptr, .Ptr callerPtrTy)] ∧ p.ptr.metadata = none ∧
        p.aligned = true ∧ p.ptr.thin_pointer.addr ≠ 0⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).ownHiPlace γt p x v_arc ∗
      live_place_inbounds X86_64 p (Target.ptrSize X86_64) ∗
      wpWith MSpecs ⊤ TermPost ((stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).dropItree x) Φ))
    (fun _ rv => iprop(
      ⌜rv = .Tuple []⌝ ∗
      (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).deinitPlace p ∗
      Φ ()))

theorem stdArcDropGlue_wp_lfn_wp_of_spec [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (γ_ov : GName) (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (callerPtrTy : PtrType) (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : Unit → IProp GF)
    (p : MrPlace) (x : StdU64) :
    lfn_wp pc TermPost func (stdArcDropGlueSpec (Eff := Eff) γ_ov arcSem br callerPtrTy p x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (stdArcDropGlueWpSpec γ_ov arcSem br callerPtrTy MSpecs TermPost Φ p x) := by
  refine arc_lfn_wp_frame_fupd pc TermPost func _ _ (fun _ => Φ ()) ?_ ?_
  · intro γt args; dsimp only [stdArcDropGlueWpSpec, stdArcDropGlueSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨%v_arc, %ha, Hhi, #Hinb, Hwp⟩, Hpool⟩
    have hdrop_pure : (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).dropItree x = pure () := rfl
    irevert Hwp; rw [hdrop_pure, wpWith_pure]; iintro >HΦ; imodintro
    isplitl [Hhi Hpool]
    · isplitr [Hpool]; { iexists v_arc; isplitr; { ipureintro; exact ha }; iframe Hhi Hinb }; iexact Hpool
    · iexact HΦ
  · intro γt rv; dsimp only [stdArcDropGlueWpSpec, stdArcDropGlueSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨⟨%hrv, Hd⟩, Hpool⟩, HΦ⟩; imodintro
    isplitr [Hpool]; { isplitr; { ipureintro; exact hrv }; iframe Hd HΦ }; iexact Hpool

end CoreLFnSpecs

end StdArcU64CoreSpecs

/-! ## Section 4: `OwnStateSpecs`, `ExternFunCharon`, & `dropGlueFnSpec` Bridges for `std::sync::Arc<u64>` -/

section StdArcU64CharonBridges

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem stdArc_evalHiCarrier_ref {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem stdArc_cast_itree_eq_pure {α β : Type} (a : α)
    (h : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β) (h' : α = β) :
    cast h (pure a : _root_.ITree.ITree (termE ⊕ₑ Eff) α) = pure (cast h' a) := by
  subst h'; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] in
private theorem stdArc_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv X86_64 GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds X86_64 GF Eff pc ctx info)
    (retCur : CallBindCursor X86_64 GF Eff pc) (wirePreds : DagWirePreds X86_64 GF Eff pc ctx)
    (γt : LLBCThreadId) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (res :
      if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
    (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt
          (cast (by rw [hnoMut]; rfl) res : ctx.carrier info.sig.output) rv ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · rename_i ht; rw [hnoMut] at ht; contradiction
  · rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] in
private theorem stdArc_popShrBind1_pure {krate : Crate} {fd : FunDecl} {info : InferredSigSlots}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc)
    (binds : AeneasCallBinds X86_64 GF Eff pc ctx info)
    (γt : LLBCThreadId) (ρ : RegionVar) (arcTy : SymTy) (harc_nb : arcTy.hasBorrows = false)
    (a_arg : ctx.carrier (.ref ρ arcTy .Shared)) (b : ShrPlaceBind X86_64 GF Eff pc)
    (cur₁ : CallBindCursor X86_64 GF Eff pc)
    (hpop : popCallShrBind binds.toCursor ρ = (some b, cur₁))
    (hrem_pop : (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).1 = true ∧
      ∀ r, (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).2.mutBinds r = [] ∧
        (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).2.nestedMutBinds r = [] ∧
        (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).2.shrBinds r = [] ∧
        (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).2.compoundShrBinds r = [] ∧
        (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).2.projMutBinds r = [] ∧
        (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ arcTy .Shared) a_arg binds.toCursor).2.nestedProjMutBinds r = []) :
    binds.compoundShrBinds ρ = [] ∧ binds.shrBinds ρ = [b] := by
  have hrem := by
    rw [popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false ρ arcTy _ binds.toCursor harc_nb, hpop] at hrem_pop
    exact hrem_pop.2
  refine ⟨?_, ?_⟩
  · have h1 := (hrem ρ).2.2.2.1
    unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
    cases hlist : binds.shrBinds ρ <;> rw [hlist] at hpop <;> cases hpop; exact h1
  · unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
    cases hlist : binds.shrBinds ρ with
    | nil => rw [hlist] at hpop; cases hpop
    | cons b' tl =>
      rw [hlist] at hpop; injection hpop with hb' hcur₁
      have htl : tl = [] := by have := (hrem ρ).2.2.1; rw [← hcur₁] at this; simpa using this
      cases hb'; subst htl; rfl

omit [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem stdArc_wpWith_cast_eq {α β : Type} (h : α = β)
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs ⊤ TermPost (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) t) Ψ =
      wpWith MSpecs ⊤ TermPost t (fun a => Ψ (cast h a)) := by
  subst h; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] in
private theorem stdArc_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) (τ : SymTy) :
    evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ adtMap 64 =
      hvalid.ctx.carrier τ := by
  unfold PolyTyCtx.carrier; rw [hadt]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem stdArcU64HiTyRelWithSem_hiTy (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem) :
    (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).HiTy = StdU64 := rfl

/-- Per-instantiation resolution witness bundle for 3-field `std::sync::Arc<u64>`
    (pure erasure `Arc<u64> ↦ StdU64`, abstract over `H_T` so both `stdU64HiTyRel` and `u64HiTyRel`
    instantiate with zero kernel `uScalarHiTyRel` unfolding). -/
structure StdArcU64InstResolved (γ_ov : GName)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (elemTy arcTy : SymTy)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  H_T      : HiTyRel X86_64 GF Eff pc
  H_arc    : HiTyRel X86_64 GF Eff pc
  arcSem   : SemTyInterp X86_64 GF pc
  br       : StdArcOuterBridge pc arcSem
  hres_T   : hvalid.env.resolve? elemTy = some H_T
  hres_arc : hvalid.env.resolve? arcTy = some H_arc
  hH_arc   : H_arc = stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br
  hT_hiTy  : H_T.HiTy = StdU64
  hT_wit   : H_T.ShrWit = Unit
  hT_ty    : H_T.semInterp.resolvedTy.ty = u64Ty
  hT_val   : ∀ γt (a : H_T.HiTy) mv, H_T.hiOwnVal γt a mv ⊢@{IProp GF} ⌜mv = .Int (cast hT_hiTy a).val⌝
  hT_shr   : ∀ γt q p (x : StdU64),
    (stdU64HiTyRel Eff pc).shrHiPlace γt q p x () (.int x.val) ⊣⊢@{IProp GF}
      H_T.shrHiPlace γt q p (cast hT_hiTy.symm x) (cast hT_wit.symm ()) (.int x.val)
  hT_inb   : ∀ p, PlaceInboundsFor (stdU64HiTyRel Eff pc) p ⊢@{IProp GF} PlaceInboundsFor H_T p
  harc_lay : arcSem.resolvedTy.ty.layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64))
  hbr_arc  : ∀ (a_l1 : hvalid.ctx.carrier arcTy) (a_hi : H_arc.HiTy),
    hvalid.bridge.rel arcTy H_arc hres_arc a_l1 a_hi ↔
      hvalid.bridge.rel elemTy H_T hres_T
        (cast ((stdArc_carrier_adtMap_eq hvalid hadt arcTy).symm.trans
          ((harc_elem_car _ _ _ _).trans (stdArc_carrier_adtMap_eq hvalid hadt elemTy))) a_l1)
        (cast ((hH_arc ▸ stdArcU64HiTyRelWithSem_hiTy γ_ov arcSem br).trans hT_hiTy.symm) a_hi)

/-! ### 4.1 `std::sync::Arc<u64>::new(data : u64) -> Arc<u64>` -/

noncomputable def stdArcNewPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x : evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64 :=
      cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]) param
    pure (cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
      exact (harc_elem_car tyCarriers constVals layouts dicts).symm) x)

theorem stdArcNew_aeneasPolyFnSpec_of_core (γ_ov : GName)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (rw : StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt)
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (x : StdU64) (Φ : StdU64 → IProp GF),
      lfn_wp pc TermPost func (stdArcNewWpSpec (Eff := Eff) γ_ov rw.arcSem rw.br Φ x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (stdArcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car)
          binds hadt opaqueSpec) := by
  rcases rw with ⟨H_T, H_arc, arcSem, br, hres_T, hres_arc, hH_arc, hT_hiTy, _, hT_ty, hT_val, _, _, _, hbr_arc⟩
  dsimp only
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args elemTy hsigIn) $$ HownArgs with
    ⟨%mv_in, %ty_in, %hargs_eq, %_, Harg_hd⟩; subst hargs_eq
  irevert Harg_hd
  rw [cell_ownCallValCore_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt false elemTy _ mv_in ty_in binds.toCursor helem_nb]
  iintro Harg_hd
  icases (cell_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt elemTy _ mv_in ty_in hres_T) $$ Harg_hd with
    ⟨%a_hi, %⟨hty_in, hrel_x⟩, Hval_x⟩
  let x_hi : StdU64 := cast hT_hiTy a_hi
  icases (hT_val γt a_hi mv_in) $$ Hval_x with %hmv_in; subst hmv_in
  have hty_mr : ty_in = u64Ty := hty_in.trans hT_ty; subst hty_mr
  let res_val :
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) :=
    cast (by
      have hc := harc_elem_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
      simp only [hnoMut, hsigIn, hsigOut, Bool.false_eq_true, ↓reduceIte]
      exact (stdArc_carrier_adtMap_eq hvalid hadt elemTy).symm.trans
        (hc.symm.trans (stdArc_carrier_adtMap_eq hvalid hadt arcTy))) binds.a_args
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (stdArcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
        binds.Ψ =
      iprop(|={⊤}=> binds.Ψ res_val) := by
    have h_it :
        cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (stdArcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
          pure res_val := by
      unfold stdArcNewPolyITreeModel; dsimp only
      rw [stdArc_cast_itree_eq_pure _ (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
        (by
          simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
          exact stdArc_carrier_adtMap_eq hvalid hadt arcTy)]
      refine congrArg _root_.Pure.pure ?_
      apply eq_of_heq; dsimp only [res_val]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
    rw [h_it, wpWith_pure]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  iapply threadWP_fupd; imod Hwp with Hψ; imodintro
  ihave Hnew := Hcore $$ %x_hi %(fun _ => binds.Ψ res_val)
  iapply Hnew $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(.Int x_hi.val, u64Ty)]) %callee_ret_ty []
    [Hψ Hpool_u Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold stdArcNewWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
      · isplitr; { ipureintro; rfl }; iexact Hψ
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold stdArcNewWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨Hhi_arc, HΦ⟩, Hpool_u'⟩
    iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_arc Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
        iexists res_val, {}, ({} : DagWirePreds X86_64 GF Eff pc hvalid.ctx)
        isplitl [HΦ]; { iexact HΦ }; isplitl [Hpool_u']; { iexact Hpool_u' }
        rw [stdArc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hhi_arc]
        · subst hH_arc
          have hrel_a : hvalid.bridge.rel arcTy (stdArcU64HiTyRelWithSem γ_ov arcSem br) hres_arc
              (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) x_hi := by
            apply (hbr_arc _ x_hi).mpr
            have ha_eq : cast ((stdArc_carrier_adtMap_eq hvalid hadt arcTy).symm.trans
                ((harc_elem_car _ _ _ _).trans (stdArc_carrier_adtMap_eq hvalid hadt elemTy)))
                (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) =
                cast (by rw [hsigIn]; rfl) binds.a_args := by
              apply eq_of_heq; dsimp only [res_val]
              exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
            have hb_eq : cast ((stdArcU64HiTyRelWithSem_hiTy (Eff := Eff) γ_ov arcSem br).trans hT_hiTy.symm)
                (x_hi : (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).HiTy) = a_hi := by
              apply eq_of_heq; dsimp only [x_hi]; exact (cast_heq _ _).trans (cast_heq _ _)
            rw [ha_eq, hb_eq]; exact hrel_x
          iapply (cell_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info _ rv arcTy hsigOut harc_nb hres_arc x_hi hrel_a)
          iexact Hhi_arc
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Package `std::sync::Arc<u64>::new(data : u64) -> Arc<u64>` as an `ExternFunCharon`. -/
noncomputable def mkStdArcNewExternFunCharon (γ_ov : GName)
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (x : StdU64) (Φ : StdU64 → IProp GF),
            lfn_wp pc TermPost mfn (stdArcNewWpSpec (Eff := Eff) γ_ov rw.arcSem rw.br Φ x))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := stdArcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (stdArcNew_aeneasPolyFnSpec_of_core γ_ov MSpecs TermPost hvalid info hinf
      elemTy arcTy hsigIn hsigOut hnoMut hact helem_nb harc_nb hadt harc_elem_car
      rw binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-! ### 4.2 `<std::sync::Arc<u64> as Clone>::clone(&self) -> Arc<u64>` (`[ArcCloneCreditE -< Eff]`) -/

noncomputable def stdArcClonePolyITreeModel [ArcCloneCreditE -< Eff]
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x : evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 :=
      cast (by
        simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]
        rw [stdArc_evalHiCarrier_ref]) param
    cast (by simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte])
      (stdArcClone_itree (Eff := Eff) x)

theorem stdArcClone_aeneasPolyFnSpec_of_core [sub : ArcCloneCreditE -< Eff]
    (γ_ov : GName)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hallow : TermPost .Abort = iprop(⌜True⌝))
    (hCloneElim : ∀ (γt : LLBCThreadId) (M : CoPset) (Ψ : Unit → IProp GF),
      (MSpecs γt).run (sub.map .checkClonePermit).1 M
        (fun o => Ψ ((sub.map .checkClonePermit).2 o)) ⊢@{IProp GF}
        |={M}=> arcCredit (GF := GF) γ_ov 1 ∗ (arcCredit (GF := GF) γ_ov 1 ={M}=∗ Ψ ()))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (harc_nb : arcTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    {H_arc : HiTyRel X86_64 GF Eff pc}
    (hres_arc : hvalid.env.resolve? arcTy = some H_arc)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (hH_arc : H_arc = stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br)
    (harc_lay : arcSem.resolvedTy.ty.layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)))
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p : MrPlace) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal),
      lfn_wp pc TermPost func
        (stdArcCloneWpSpec (Eff := Eff) γ_ov arcSem br arcSem.resolvedTy.pointee TermPost p q x w u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (stdArcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut)
          binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args (.ref ρ arcTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩; subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ harc_nb hpop) $$ Harg_hd with %hf; exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ b harc_nb hpop hres_arc) $$ Harg_hd with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, _, _, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      obtain ⟨hcomp_nil, hshr_eq⟩ := stdArc_popShrBind1_pure hvalid.ctx opaqueSpec binds γt ρ arcTy harc_nb _ b cur₁ hpop hrem_pop
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_arc : H_arc.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_arc]; dsimp only [stdArcU64HiTyRelWithSem, mkNoSafePtrHiTyRel]; exact arcSem_metaKind_none arcSem harc_lay
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩; irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args1 .Immutable H_arc.semInterp.resolvedTy.pointee hmk_arc
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, _⟩, Hargs⟩
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let x_c : StdU64 := cast (hH_arc ▸ stdArcU64HiTyRelWithSem_hiTy γ_ov arcSem br) (hH ▸ b.a_hi)
      let w_c : StdArcU64ShrWit := cast (by rw [hH_arc]; rfl) (hH ▸ b.w)
      have hshr_conv : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
          (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by cases hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hshr_back : (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u ⊢@{IProp GF}
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by cases hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds X86_64 b.place (Target.ptrSize X86_64) := by
        rw [hH, hH_arc]; exact placeInboundsFor_stdArcU64HiTyRelWithSem_live γ_ov arcSem br harc_lay b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'
      icases hinb_conv $$ Hinb_b with #Hinb_b'
      let x_param : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts arcTy adtMap 64 :=
        cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]; rw [stdArc_evalHiCarrier_ref])
          (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hT_out : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts arcTy adtMap 64 =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        simp only [hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]; exact stdArc_carrier_adtMap_eq hvalid hadt arcTy
      let res_val := cast hT_out x_param
      have hit_eq : cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (stdArcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
          cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hT_out) (stdArcClone_itree (Eff := Eff) x_param) := by
        unfold stdArcClonePolyITreeModel; dsimp only [x_param]; apply eq_of_heq
        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      have hwp_eq : wpWith (MSpecs γt) ⊤ TermPost
          (cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (stdArcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) binds.Ψ =
          (MSpecs γt).run (sub.map .checkClonePermit).1 ⊤
            (fun o => (fun _ : Unit => iprop(|={⊤}=> binds.Ψ res_val)) ((sub.map .checkClonePermit).2 o)) := by
        rw [hit_eq, stdArc_wpWith_cast_eq hT_out (MSpecs γt) TermPost, stdArcClone_itree_eq x_param, wpWith_vis_eff]
        simp only [wpWith_ret]; rfl
      irevert Hwp; rw [hwp_eq]; iintro Hrun
      imod (hCloneElim γt ⊤ (fun _ => iprop(|={⊤}=> binds.Ψ res_val))) $$ Hrun with ⟨Hcred1, Hk_cred⟩
      imodintro
      have hterm_ab : ⊢@{IProp GF} TermPost .Abort := by rw [hallow]; ipureintro; trivial
      ihave Hterm_ab := hterm_ab
      ihave Hcl := Hcore $$ %b.place %b.q %x_c %w_c %b.u
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_arc.semInterp.resolvedTy.pointee) =
          .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee) := by
        rw [hH_arc]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hcl $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee))])
        %callee_ret_ty [] [Hshr_b' Hcred1 Hterm_ab Hpool_u Hpool] Hret Hargs Hdst [Hcont Hk_cred]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold stdArcCloneWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_b'
            iframe Hcred1 Hterm_ab
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold stdArcCloneWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%_, Hhi_arc, Hshr', Hcred1'⟩, Hpool_u'⟩
        iapply threadWP_fupd
        imod Hk_cred $$ Hcred1' with >HΦ
        imodintro
        iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_arc Hshr' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, {}, ({} : DagWirePreds X86_64 GF Eff pc hvalid.ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [stdArc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hhi_arc]
            · subst hH_arc
              have h_x_eq : x_c = ((hH ▸ b.a_hi) : (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).HiTy) := by
                apply eq_of_heq; dsimp only [x_c]; exact cast_heq _ _
              have hrel_out : hvalid.bridge.rel arcTy (stdArcU64HiTyRelWithSem γ_ov arcSem br) hres_arc
                  (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) x_c := by
                have h_a_eq : cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output) =
                    cast (hvalid.ctx.carrier_ref ρ arcTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args) := by
                  apply eq_of_heq; dsimp only [res_val, x_param]
                  exact ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
                    ((cast_heq _ _).trans (cast_heq _ _))))).trans
                    ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                rw [h_a_eq, h_x_eq]
                exact hrel_b
              iapply (cell_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info _ rv arcTy hsigOut harc_nb hres_arc x_c hrel_out)
              iexact Hhi_arc
            · iapply (ShrReturnWands_of_noCompound binds _ γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              iapply hshr_back; iexact Hshr'
          · iexact Hpool'

/-- Package `<std::sync::Arc<u64> as Clone>::clone(&self) -> Arc<u64>` as an `ExternFunCharon`. -/
noncomputable def mkStdArcCloneExternFunCharon [sub : ArcCloneCreditE -< Eff]
    (γ_ov : GName)
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hallow : TermPost .Abort = iprop(⌜True⌝))
    (hCloneElim : ∀ (γt : LLBCThreadId) (M : CoPset) (Ψ : Unit → IProp GF),
      (MSpecs γt).run (sub.map .checkClonePermit).1 M
        (fun o => Ψ ((sub.map .checkClonePermit).2 o)) ⊢@{IProp GF}
        |={M}=> arcCredit (GF := GF) γ_ov 1 ∗ (arcCredit (GF := GF) γ_ov 1 ={M}=∗ Ψ ()))
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p : MrPlace) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal),
            lfn_wp pc TermPost mfn
              (stdArcCloneWpSpec (Eff := Eff) γ_ov rw.arcSem rw.br rw.arcSem.resolvedTy.pointee TermPost p q x w u))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt ×
          { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := stdArcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨argLoc, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (stdArcClone_aeneasPolyFnSpec_of_core γ_ov MSpecs TermPost hallow hCloneElim hvalid info hinf
      ρ arcTy hsigIn hsigOut hnoMut hact harc_nb hadt rw.hres_arc rw.arcSem rw.br rw.hH_arc rw.harc_lay
      binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-! ### 4.3 `<std::sync::Arc<u64> as Deref>::deref(&self) -> &u64` -/

theorem stdArcDeref_aeneasPolyFnSpec_of_core (γ_ov : GName)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = .ref ρ elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (rw : StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt)
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p : MrPlace) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal),
      lfn_wp pc TermPost func
        (stdArcDerefWpSpec (Eff := Eff) γ_ov rw.arcSem rw.br rw.arcSem.resolvedTy.pointee p q x w u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car)
          binds hadt opaqueSpec) := by
  rcases rw with ⟨H_T, H_arc, arcSem, br, hres_T, hres_arc, hH_arc, hT_hiTy, hT_wit, _, _, hT_shr, hT_inb, harc_lay, hbr_arc⟩
  dsimp only
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args (.ref ρ arcTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩; subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ harc_nb hpop) $$ Harg_hd with %hf; exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ b harc_nb hpop hres_arc) $$ Harg_hd with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, _, _, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      obtain ⟨hcomp_nil, hshr_eq⟩ := stdArc_popShrBind1_pure hvalid.ctx opaqueSpec binds γt ρ arcTy harc_nb _ b cur₁ hpop hrem_pop
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_arc : H_arc.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_arc]; dsimp only [stdArcU64HiTyRelWithSem, mkNoSafePtrHiTyRel]; exact arcSem_metaKind_none arcSem harc_lay
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩; irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args1 .Immutable H_arc.semInterp.resolvedTy.pointee hmk_arc
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, _⟩, Hargs⟩
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let x_c : StdU64 := cast (hH_arc ▸ stdArcU64HiTyRelWithSem_hiTy γ_ov arcSem br) (hH ▸ b.a_hi)
      let w_c : StdArcU64ShrWit := cast (by rw [hH_arc]; rfl) (hH ▸ b.w)
      have hshr_conv : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
          (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by cases hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hshr_back : (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u ⊢@{IProp GF}
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by cases hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds X86_64 b.place (Target.ptrSize X86_64) := by
        rw [hH, hH_arc]; exact placeInboundsFor_stdArcU64HiTyRelWithSem_live γ_ov arcSem br harc_lay b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'
      icases hinb_conv $$ Hinb_b with #Hinb_b'
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by
          have hc := harc_elem_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          simp only [hnoMut, hsigIn, hsigOut, List.map, rightProdType, Bool.false_eq_true, ↓reduceIte]
          rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_ref]
          exact (stdArc_carrier_adtMap_eq hvalid hadt arcTy).symm.trans
            (hc.trans (stdArc_carrier_adtMap_eq hvalid hadt elemTy))) binds.a_args
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          iprop(|={⊤}=> binds.Ψ res_val) := by
        have h_it :
            cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
              pure res_val := by
          unfold arcDerefPolyITreeModel arc_deref_itree; dsimp only
          have hT0 :
              evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 =
                ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
            simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
            rw [stdArc_evalHiCarrier_ref]
          rw [stdArc_cast_itree_eq_pure _
                (by
                  simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
                  rw [stdArc_evalHiCarrier_ref]
                  exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (harc_elem_car _ _ _ _))
                (by rw [← hT0]; exact harc_elem_car _ _ _ _),
              stdArc_cast_itree_eq_pure _ (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (by
                  rw [← hT0]; simp only [hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
                  exact (stdArc_carrier_adtMap_eq hvalid hadt elemTy).trans
                    (hvalid.ctx.carrier_ref ρ elemTy .Shared).symm)]
          refine congrArg _root_.Pure.pure ?_
          apply eq_of_heq; dsimp only [res_val]
          exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
        rw [h_it, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imod Hwp with HΦ; imodintro
      ihave Hdr := Hcore $$ %b.place %b.q %x_c %w_c %b.u
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_arc.semInterp.resolvedTy.pointee) =
          .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee) := by
        rw [hH_arc]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hdr $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee))])
        %callee_ret_ty [] [Hshr_b' Hpool_u Hpool] Hret Hargs Hdst [Hcont HΦ]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold stdArcDerefWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            iframe Hshr_b' Hinb_b'
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold stdArcDerefWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%hrv, Hshr_in, #Hinb_d, Hspl, Hwand⟩, Hpool_u'⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc (stdArcDataPlace w_c.ptr)) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : ShrPlaceBind X86_64 GF Eff pc :=
          { innerTy := elemTy, H_in := H_T, place := stdArcDataPlace w_c.ptr,
            loan := ℓ_ret, q := b.q.half * w_c.q_arc,
            a_hi := cast hT_hiTy.symm x_c, w := cast hT_wit.symm (), u := .int x_c.val }
        let retCur : CallBindCursor X86_64 GF Eff pc :=
          { shrBinds := fun r => if r == ρ then [b_ret] else [] }
        icases (hT_shr γt (b.q.half * w_c.q_arc) (stdArcDataPlace w_c.ptr) x_c).mp $$ Hshr_in with Hshr_in_T
        icases (hT_inb (stdArcDataPlace w_c.ptr)) $$ Hinb_d with #Hinb_d_T
        iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hshr_in_T Hspl Hwand Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds X86_64 GF Eff pc hvalid.ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [stdArc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hshr_in_T]
            · have hrel_out : hvalid.bridge.rel elemTy H_T hres_T
                  (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref ρ elemTy .Shared)
                    (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output))
                  (cast hT_hiTy.symm x_c) := by
                have h_x_eq :
                    cast hT_hiTy.symm x_c =
                      cast ((hH_arc ▸ stdArcU64HiTyRelWithSem_hiTy γ_ov arcSem br).trans hT_hiTy.symm) (hH ▸ b.a_hi) := by
                  apply eq_of_heq; dsimp only [x_c]
                  exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                have h_a_eq :
                    cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref ρ elemTy .Shared)
                      (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output) =
                    cast ((stdArc_carrier_adtMap_eq hvalid hadt arcTy).symm.trans
                      ((harc_elem_car _ _ _ _).trans (stdArc_carrier_adtMap_eq hvalid hadt elemTy)))
                      (cast (hvalid.ctx.carrier_ref ρ arcTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)) := by
                  apply eq_of_heq; dsimp only [res_val]
                  exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
                    ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
                rw [h_a_eq, h_x_eq]
                exact (hbr_arc _ (hH ▸ b.a_hi)).mp hrel_b
              have hd_al : (stdArcDataPlace w_c.ptr).aligned = true := rfl
              iapply (arc_ownCallRet_ref_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                _ rv b_ret elemTy helem_nb H_T hres_T ρ hsigOut rfl rfl ⟨hrv, hd_al, hrel_out⟩)
              isplitr; · iexact Haddr_ret
              isplitl [Hshr_in_T]; · iexact Hshr_in_T
              iexact Hinb_d_T
            · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hlist
              have hlist_ret : retCur.shrBinds ρ = [b_ret] := by simp [retCur]
              rw [hlist_ret, hshr_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret_T⟩
              icases (hT_shr γt (b.q.half * w_c.q_arc) (stdArcDataPlace w_c.ptr) x_c).mpr $$ Hshr_ret_T with Hshr_ret
              isplitr; · iexact Haddr_b
              iapply hshr_back
              iapply Hwand $$ Hshr_ret Hspl
          · iexact Hpool'

/-- Package `<std::sync::Arc<u64> as Deref>::deref(&self) -> &u64` as an `ExternFunCharon`. -/
noncomputable def mkStdArcDerefExternFunCharon (γ_ov : GName)
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = .ref ρ elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p : MrPlace) (q : Qp) (x : StdU64) (w : StdArcU64ShrWit) (u : LLBCVal),
            lfn_wp pc TermPost mfn
              (stdArcDerefWpSpec (Eff := Eff) γ_ov rw.arcSem rw.br rw.arcSem.resolvedTy.pointee p q x w u))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        StdArcU64InstResolved γ_ov elemTy arcTy harc_elem_car hvalid hadt ×
          { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨argLoc, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (stdArcDeref_aeneasPolyFnSpec_of_core γ_ov MSpecs TermPost hvalid info hinf ρ
      elemTy arcTy hsigIn hsigOut hnoMut hact helem_nb harc_nb hadt harc_elem_car
      rw binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-! ### 4.4 `std::sync::Arc<u64>` `drop_glue` (`stdArcDropGlueWpSpec` → `OwnStateSpecs.dropGlueFnSpec`) -/

theorem stdArcDropGlue_dropGlueFnSpec_of_core (γ_ov : GName)
    (arcSem : SemTyInterp X86_64 GF pc) (br : StdArcOuterBridge pc arcSem)
    (harc_lay : arcSem.resolvedTy.ty.layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p : MrPlace) (a : StdU64) (Ψ : Unit → IProp GF) :
    (∀ (γt_call : LLBCThreadId),
      lfn_wp pc TermPost func
        (stdArcDropGlueWpSpec (Eff := Eff) γ_ov arcSem br (.Raw .None) (MSpecs γt_call) TermPost Ψ p a)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (stdArcU64HiTyRelWithSem (Eff := Eff) γ_ov arcSem br) .None p a Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p.ptr.metadata = none := (placeMetaOkFor_none_iff p).mp hmeta
  icases placeInboundsFor_stdArcU64HiTyRelWithSem_live γ_ov arcSem br harc_lay p $$ Hinb with #Hinb'
  ihave Hcore' := Hcore $$ %γt
  iapply Hcore' $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold stdArcDropGlueWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
      · iexists v; isplitr; { ipureintro; exact ⟨ha, hmeta', hal, hnz⟩ }; iframe Hown Hinb' Hwp_it
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold stdArcDropGlueWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost; icases Hpost with ⟨⟨%hrv, Hde, Hψ⟩, Hpool_u'⟩
    iapply Hcont $$ %rv %cth [] [Hde Hpool_u' Hψ Hpool'] Hpts; { ipureintro; exact hjmp }
    isplitr [Hpool']; { iunfold dropGlueFnSpec; isplitr; { ipureintro; exact hrv }; iframe Hde Hpool_u' Hψ }; iexact Hpool'

/-- Specialization of `stdArcDropGlue_dropGlueFnSpec_of_core` directly to `stdArcU64HiTyRel γ_ov pc`
    and un-coupled `stdArcDropGlueSpec`. -/
theorem stdArcDropGlue_dropGlueFnSpec_of_stdArcU64HiTyRel (γ_ov : GName)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p : MrPlace) (a : StdU64) (Ψ : Unit → IProp GF) :
    lfn_wp pc TermPost func
        (stdArcDropGlueSpec (Eff := Eff) γ_ov (stdArcOuterSemTyInterp pc) (stdArcOuterBridge_direct pc) (.Raw .None) p a) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (stdArcU64HiTyRel (GF := GF) (Eff := Eff) γ_ov pc) .None p a Ψ) := by
  iintro Hspec; unfold stdArcU64HiTyRel
  iapply (stdArcDropGlue_dropGlueFnSpec_of_core γ_ov (stdArcOuterSemTyInterp pc)
    (stdArcOuterBridge_direct pc) stdArcOuterTy_layout? MSpecs TermPost func p a Ψ)
  iintro %γt_call
  iapply (stdArcDropGlue_wp_lfn_wp_of_spec γ_ov (stdArcOuterSemTyInterp pc)
    (stdArcOuterBridge_direct pc) (.Raw .None) (MSpecs γt_call) TermPost func Ψ p a) $$ Hspec

end StdArcU64CharonBridges

end Aeneas.Showcases
