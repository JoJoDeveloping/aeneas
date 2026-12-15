import Proofs.Aeneas.Elab.GenTypesCore
import Proofs.Aeneas.HiRel.StructuralAdts
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.CellAndArcHiRel
import Proofs.Aeneas.Stdlib.SpinMutexHiRel

/-!
# `#aeneas_gen_types` Re-Export & Layer-2 `HiTyRel` Synthesis (`Aeneas.Elab.GenTypes`)

Re-exports `Proofs.Aeneas.Elab.GenTypesCore` (pure Layer-1 `#aeneas_gen_types` command elaborator)
and provides Layer-2 `HiTyRel` & typeclass (`HiCopy`, `HiSend`, `HiSync`, `HiPureDrop`) synthesis
combinators over `structHiTyRel`, `enumHiTyRel`, `HiTyRel.iso`, and stdlib containers
(`Box`, `Slice`, `Vec`, `Cell`, `Arc`, `SpinMutex`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

section Layer2HiTyRelSynthesis

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Synthesize a Layer-2 `HiTyRel` for any transparent `Struct` via `structHiTyRel`. -/
def genStructHiTyRel (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true) :
    HiTyRel T GF Eff pc :=
  structHiTyRel fs sizedFields head hwf htys hnp

/-- Synthesize a Layer-2 `HiTyRel` transported via `toHi`/`ofHi` onto a generated `structure`. -/
def genStructHiTyRelIso {β : Type} (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true)
    (toHi : fs.HiTy → β) (ofHi : β → fs.HiTy)
    (h1 : ∀ a, ofHi (toHi a) = a) (h2 : ∀ b, toHi (ofHi b) = b) :
    HiTyRel T GF Eff pc :=
  (structHiTyRel fs sizedFields head hwf htys hnp).iso toHi ofHi h1 h2

/-- Synthesize a Layer-2 `HiTyRel` for any transparent `Enum` via `enumHiTyRel`. -/
def genEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (_root_.MiniRust.Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Enum vmap dt disc size align) = true) :
    HiTyRel T GF Eff pc :=
  enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp

/-- Synthesize a Layer-2 `HiTyRel` transported via `toHi`/`ofHi` onto a generated `inductive`. -/
def genEnumHiTyRelIso {β : Type} (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (_root_.MiniRust.Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Enum vmap dt disc size align) = true)
    (toHi : EnumHiCarrier vars → β) (ofHi : β → EnumHiCarrier vars)
    (h1 : ∀ a, ofHi (toHi a) = a) (h2 : ∀ b, toHi (ofHi b) = b) :
    HiTyRel T GF Eff pc :=
  (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp).iso toHi ofHi h1 h2

/-- Synthesize `HiTyRel` for stdlib `Box<T>`. -/
def genBoxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : HiTyRel T GF Eff pc :=
  boxHiTyRel H_T hsized

/-- Synthesize `HiTyRel` for stdlib `[T]` slice. -/
noncomputable def genSliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : HiTyRel T GF Eff pc :=
  sliceHiTyRel H_T hsized

/-- Synthesize `HiTyRel` for `alloc::vec::Vec<T>` on `X86_64`. -/
def genVecHiTyRel [BasicMemGS X86_64 GF] {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    HiTyRel X86_64 GF Eff pc :=
  vecHiTyRel H_T elemSz elemAl hZst

/-- Synthesize `HiTyRel` for `core::cell::Cell<T>`. -/
def genCellHiTyRel [_root_.LLBC.Lib.CellLibGS GF] (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (sz : Size) (al : Align) (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    HiTyRel T GF Eff pc :=
  cellHiTyRel H_T sz al hpl

/-- Synthesize `HiTyRel` for `alloc::sync::Arc<T>`. -/
noncomputable def genArcHiTyRel [_root_.LLBC.Lib.ArcLibGS GF] (H_T : HiTyRel T GF Eff pc)
    (L : _root_.LLBC.Lib.ArcInnerLayout T) : HiTyRel T GF Eff pc :=
  arcHiTyRel H_T L

/-- Synthesize `HiTyRel` for `SpinMutex<T>`. -/
def genSpinMutexHiTyRel {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) : HiTyRel T GF Eff pc :=
  spinMutexHiTyRel cfg Inv γt_canon

end Layer2HiTyRelSynthesis

end Aeneas.Elab
