import Iris.BI
import Iris.ProofMode
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.Invariants
import IrisITree.Core.Handler
import IrisITree.Core.Wpi
import MiniRustSpec.Mem.Basic
import MiniRustSpec.Lang.LangStep
import Proofs.MiniRust.Iris.ITreeBase
import Proofs.MiniRust.Iris.BasicMemHeap

/-!
# MiniRust Memory, Split-Step Race, and Cast `IrisITree` Layer (`MiniRust.Iris.BasicMemITree`)

Connects MiniRust's memory, split-step race, and integer-pointer cast operations to upstream
`IrisITree`:
1. `memCastE M` and `raceMemCastE M` effects (with `unif_hint`s and `triggerMemCast` /
   `triggerRaceMemCast` helpers mapping `.error info` to `TermE.term info`).
2. `[Memory M]`-generic dual operational `SEHandler` (`raceMemCastEH M`) via
   `specTreeMemDualExec` over `SharedMem.handleRaceMemCastReq`.
3. Mask-native `IrisITree.IHandler`s (`basicMemH T` and `raceMemH T`) with mask-free
   atomic specs (`basicMem_store_spec`, `basicMem_load_spec`, `basicMem_atomicRmw_spec`,
   `raceMem_beginNaStore_spec`, `raceMem_beginNaLoad_spec`) and `|={∅, ⊤}=>`/`|={⊤, ∅}=>`
   brackets around yielding non-atomic accesses.
4. `SEHandlerAdequate (raceMemH T) (raceMemCastEH (BasicMem T))` proved directly against
   `BasicMemHeap.lean`'s step lemmas for all 17 requests.
5. Split-step non-atomic expansion (`expandNonAtomicEvent`, `wpi_expandNonAtomic`) via
   `IrisITree.wpi_translation` and mask-polymorphic `WPi` rules for all 13 `memCastE` ops.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.ITree (Effect Subeffect)
open Specr MiniRust

/-! ## 1. Effects (`memCastE M`, `raceMemCastE M`) & Trigger Helpers -/

section MemEffects

/-- `ITree.Effect` for MiniRust memory and provenance-cast operations (`MemReq ⊕ CastReq`),
returning `Except TerminationInfo` so abnormal termination (e.g. `.MemoryLeak`) flows into `termE`. -/
@[implicit_reducible]
def memCastE (M : Type) [inst : Memory M] : ITree.Effect.{0} where
  I := MemReq inst.Provenance inst.FrameExtra ⊕ CastReq inst.Provenance
  O
    | .inl mq => Except TerminationInfo (MemResp inst.Provenance inst.FrameExtra mq)
    | .inr cq => Except TerminationInfo (CastResp inst.Provenance cq)

unif_hint (M : Type) [inst : Memory M] (T : Type)
    (mq : MemReq inst.Provenance inst.FrameExtra) where
  Except TerminationInfo (MemResp inst.Provenance inst.FrameExtra mq) ≟ T |-
    (memCastE M).O (.inl mq) ≟ T

unif_hint (M : Type) [inst : Memory M] (T : Type) (cq : CastReq inst.Provenance) where
  Except TerminationInfo (CastResp inst.Provenance cq) ≟ T |-
    (memCastE M).O (.inr cq) ≟ T

/-- `ITree.Effect` for split-step race-checking memory and provenance-cast operations
(`RaceMemReq ⊕ CastReq`). -/
@[implicit_reducible]
def raceMemCastE (M : Type) [inst : Memory M] : ITree.Effect.{0} where
  I := RaceMemReq inst.Provenance inst.FrameExtra ⊕ CastReq inst.Provenance
  O
    | .inl rq => Except TerminationInfo (RaceMemResp inst.Provenance inst.FrameExtra rq)
    | .inr cq => Except TerminationInfo (CastResp inst.Provenance cq)

unif_hint (M : Type) [inst : Memory M] (T : Type)
    (rq : RaceMemReq inst.Provenance inst.FrameExtra) where
  Except TerminationInfo (RaceMemResp inst.Provenance inst.FrameExtra rq) ≟ T |-
    (raceMemCastE M).O (.inl rq) ≟ T

unif_hint (M : Type) [inst : Memory M] (T : Type) (cq : CastReq inst.Provenance) where
  Except TerminationInfo (CastResp inst.Provenance cq) ≟ T |-
    (raceMemCastE M).O (.inr cq) ≟ T

unif_hint (Prov FrameExtra R : Type) (mq : MemReq Prov FrameExtra) where
  MemResp Prov FrameExtra mq ≟ R |- (MemSig Prov FrameExtra).Resp mq ≟ R

unif_hint (Prov FrameExtra R : Type) (rq : RaceMemReq Prov FrameExtra) where
  RaceMemResp Prov FrameExtra rq ≟ R |- (RaceMemSig Prov FrameExtra).Resp rq ≟ R

unif_hint (Prov R : Type) (cq : CastReq Prov) where
  CastResp Prov cq ≟ R |- (CastSig Prov).Resp cq ≟ R

/-- Route a `memCastE M` response into `pure r` on `.ok r` and `TermE.term info` on `.error info`,
preserving `(memCastE M).O q` as the domain type so `wpi_trigger_bind` unifies syntactically. -/
def unwrapMemCast {M : Type} [inst : Memory M] {GE : ITree.Effect.{0}} [termE -< GE] :
    (q : (memCastE M).I) → (memCastE M).O q → ITree.ITree GE ((MemCastSig M).Resp q)
  | .inl _, .ok r => pure r
  | .inl _, .error info => TermE.term info
  | .inr _, .ok r => pure r
  | .inr _, .error info => TermE.term info

/-- Trigger a `MemCastSig M` request inside any effect stack containing `termE` and `memCastE M`,
routing `.error info` to `TermE.term info` and returning the payload directly. -/
def triggerMemCast {M : Type} [inst : Memory M] {GE : ITree.Effect.{0}}
    [termE -< GE] [memCastE M -< GE]
    (q : (memCastE M).I) : ITree.ITree GE ((MemCastSig M).Resp q) :=
  (memCastE M).trigger q >>= unwrapMemCast q

/-- Route a `raceMemCastE M` response into `pure r` on `.ok r` and `TermE.term info` on `.error info`,
preserving `(raceMemCastE M).O q` as the domain type so `wpi_trigger_bind` unifies syntactically. -/
def unwrapRaceMemCast {M : Type} [inst : Memory M] {GE : ITree.Effect.{0}} [termE -< GE] :
    (q : (raceMemCastE M).I) → (raceMemCastE M).O q → ITree.ITree GE ((RaceMemCastSig M).Resp q)
  | .inl _, .ok r => pure r
  | .inl _, .error info => TermE.term info
  | .inr _, .ok r => pure r
  | .inr _, .error info => TermE.term info

/-- Trigger a `RaceMemCastSig M` request inside any effect stack containing `termE` and
`raceMemCastE M`, routing `.error info` to `TermE.term info` and returning the payload directly. -/
def triggerRaceMemCast {M : Type} [inst : Memory M] {GE : ITree.Effect.{0}}
    [termE -< GE] [raceMemCastE M -< GE]
    (q : (raceMemCastE M).I) : ITree.ITree GE ((RaceMemCastSig M).Resp q) :=
  (raceMemCastE M).trigger q >>= unwrapRaceMemCast q

end MemEffects

/-! ## 2. `[Memory M]`-Generic Dual Operational `SEHandler` (`raceMemCastEH M`) -/

section OperationalHandler

/-- Pure dual (adversarial / safety-violation witnessing) evaluation of a finite `SpecTree`
producing `Except TerminationInfo (α × σ)` against initial state `sh₀ : σ`. -/
def specTreeMemDualExec {Prov α σ : Type} (sh₀ : σ) :
    Specr.SpecTree Prov (Except TerminationInfo (α × σ)) →
    (Except TerminationInfo α → σ → Prop) → Prop
  | .ret (.ok (a, sh')), p => p (.ok a) sh'
  | .ret (.error info), p => p (.error info) sh₀
  | .vis (.panic _) _, _ => True
  | .vis (.write _ _) k, p => specTreeMemDualExec sh₀ (k ()) p
  | .vis (.pick _ _ _) k, p => ∃ x, specTreeMemDualExec sh₀ (k x) p
  | .vis (.predict _ _) k, p => ∀ x, specTreeMemDualExec sh₀ (k x) p

theorem specTreeMemDualExec_mono {Prov α σ : Type} (sh₀ : σ)
    (t : Specr.SpecTree Prov (Except TerminationInfo (α × σ)))
    {p q : Except TerminationInfo α → σ → Prop}
    (hp : specTreeMemDualExec sh₀ t p)
    (hpq : ∀ r s, p r s → q r s) :
    specTreeMemDualExec sh₀ t q := by
  induction t with
  | ret res =>
    cases res with
    | ok pair => exact hpq (.ok pair.1) pair.2 hp
    | error info => exact hpq (.error info) sh₀ hp
  | vis req k ih =>
    cases req with
    | panic _ => trivial
    | write _ _ => exact ih () hp
    | pick _ _ _ =>
      rcases hp with ⟨x, hx⟩
      exact ⟨x, ih x hx⟩
    | predict _ _ =>
      intro x
      exact ih x (hp x)

/-- Generic dual operational `SEHandler` for `raceMemCastE M` over `SharedMem M`,
valid for any `[Memory M]` implementation (`BasicMem`, `TreeBorrowsMemory`, etc.). -/
def raceMemCastEH (M : Type) [inst : Memory M] :
    ITree.Exec.SEHandler (raceMemCastE M) (SharedMem M) where
  handle
    | .inl rq, sh, p => specTreeMemDualExec sh (SharedMem.handleRaceMemReq sh rq).run p
    | .inr cq, sh, p => specTreeMemDualExec sh (SharedMem.handleCastReq sh cq).run p
  handle_mono {q sh _ _} hp hpq := by
    cases q with
    | inl rq => exact specTreeMemDualExec_mono sh (SharedMem.handleRaceMemReq sh rq).run hp hpq
    | inr cq => exact specTreeMemDualExec_mono sh (SharedMem.handleCastReq sh cq).run hp hpq

end OperationalHandler

/-! ## 3. Mask-Native Logical Handlers (`basicMemH T`, `raceMemH T`) -/

section LogicalHandlers

/-- Mask-free logical specification for a memory store (`store` / `storeUnwrap`). -/
def basicMem_store_spec (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜bytes = []⌝ ∗ Φ ()) ∨
     (⌜bytes ≠ []⌝ ∗
       ∃ id kind base_addr alloc_sz alloc_al off old_bs,
         ⌜ptr.provenance = some (id, ()) ∧
           off.bytes = ptr.addr - base_addr ∧
           old_bs.length = bytes.length⌝ ∗
         alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
         alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
         (alloc_slice_pts (T := T) id off (.own 1) bytes -∗ Φ ()))))

/-- Mask-free logical specification for a memory load (`load`). -/
def basicMem_load_spec (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜len.isZero = true⌝ ∗ Φ []) ∨
     (⌜len.isZero = false⌝ ∗
       ∃ id kind base_addr alloc_sz alloc_al off dq bs,
         ⌜ptr.provenance = some (id, ()) ∧
           off.bytes = ptr.addr - base_addr ∧
           bs.length = len.bytesNat⌝ ∗
         alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
         alloc_slice_pts (T := T) id off dq bs ∗
         (alloc_slice_pts (T := T) id off dq bs -∗ Φ bs))))

/-- Mask-free logical specification for an atomic read-modify-write (`atomicRmw`). -/
def basicMem_atomicRmw_spec (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true ∧ len.isZero = false⌝ ∗
    ∃ id kind base_addr alloc_sz alloc_al off dq old_bs nextOpt,
      ⌜ptr.provenance = some (id, ()) ∧
        off.bytes = ptr.addr - base_addr ∧
        old_bs.length = len.bytesNat ∧
        (f old_bs).run = .ret (.ok nextOpt) ∧
        (match nextOpt with
         | none => True
         | some new_bs => dq = .own 1 ∧ new_bs.length = old_bs.length)⌝ ∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_slice_pts (T := T) id off dq old_bs ∗
      (alloc_slice_pts (T := T) id off dq (nextOpt.getD old_bs) -∗ Φ old_bs))

/-- Mask-free logical specification for beginning a split-step non-atomic store
(`beginNaStore` / `beginNaStoreUnwrap`). -/
def raceMem_beginNaStore_spec (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜bytes = []⌝ ∗ Φ none) ∨
     (⌜bytes ≠ []⌝ ∗
       ∃ id kind base_addr alloc_sz alloc_al off old_bs,
         ⌜ptr.provenance = some (id, ()) ∧
           off.bytes = ptr.addr - base_addr ∧
           old_bs.length = bytes.length⌝ ∗
         alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
         alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
         (∀ tok, access_ticket (T := T) tok ⟨id, off, .own 1, bytes, .Store⟩ -∗ Φ (some tok)))))

/-- Mask-free logical specification for beginning a split-step non-atomic load (`beginNaLoad`). -/
def raceMem_beginNaLoad_spec (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) × Option AccessId → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜len.isZero = true⌝ ∗ Φ ([], none)) ∨
     (⌜len.isZero = false⌝ ∗
       ∃ id kind base_addr alloc_sz alloc_al off dq bs,
         ⌜ptr.provenance = some (id, ()) ∧
           off.bytes = ptr.addr - base_addr ∧
           bs.length = len.bytesNat⌝ ∗
         alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
         alloc_slice_pts (T := T) id off dq bs ∗
         (∀ tok, access_ticket (T := T) tok ⟨id, off, dq, bs, .Load⟩ -∗ Φ (bs, some tok)))))

theorem basicMem_store_spec_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ Φ' : Unit → IProp GF) :
    (∀ u, Φ u -∗ Φ' u) -∗
    basicMem_store_spec T ptr bytes align Φ -∗
    basicMem_store_spec T ptr bytes align Φ' := by
  unfold basicMem_store_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; · ipureintro; exact hal
  icases Hdisj with (⟨%hnil, Hφ⟩ | ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %hp, #Hi, Hsl, Hk⟩)
  · ileft; isplitr; · ipureintro; exact hnil
    iapply Hw $$ %() Hφ
  · iright; isplitr; · ipureintro; exact hne
    iexists id, kind, ba, asz, aal, off, obs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl'
    iapply Hw $$ %() (Hk $$ Hsl')

theorem basicMem_load_spec_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ Φ' : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    (∀ bs, Φ bs -∗ Φ' bs) -∗
    basicMem_load_spec T ptr len align Φ -∗
    basicMem_load_spec T ptr len align Φ' := by
  unfold basicMem_load_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; · ipureintro; exact hal
  icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %hp, #Hi, Hsl, Hk⟩)
  · ileft; isplitr; · ipureintro; exact hz
    iapply Hw $$ %([]) Hφ
  · iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, ba, asz, aal, off, dq, bs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl'
    iapply Hw $$ %bs (Hk $$ Hsl')

theorem basicMem_atomicRmw_spec_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (Φ Φ' : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    (∀ bs, Φ bs -∗ Φ' bs) -∗
    basicMem_atomicRmw_spec T ptr len align f Φ -∗
    basicMem_atomicRmw_spec T ptr len align f Φ' := by
  unfold basicMem_atomicRmw_spec
  iintro Hw ⟨%hcond, %id, %kind, %ba, %asz, %aal, %off, %dq, %obs, %nextOpt, %hp, #Hi, Hsl, Hk⟩
  isplitr; · ipureintro; exact hcond
  iexists id, kind, ba, asz, aal, off, dq, obs, nextOpt
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hi
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hw $$ %obs (Hk $$ Hsl')

theorem raceMem_beginNaStore_spec_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ Φ' : Option AccessId → IProp GF) :
    (∀ tokOpt, Φ tokOpt -∗ Φ' tokOpt) -∗
    raceMem_beginNaStore_spec T ptr bytes align Φ -∗
    raceMem_beginNaStore_spec T ptr bytes align Φ' := by
  unfold raceMem_beginNaStore_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; · ipureintro; exact hal
  icases Hdisj with (⟨%hnil, Hφ⟩ | ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %hp, #Hi, Hsl, Hk⟩)
  · ileft; isplitr; · ipureintro; exact hnil
    iapply Hw $$ %none Hφ
  · iright; isplitr; · ipureintro; exact hne
    iexists id, kind, ba, asz, aal, off, obs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hsl]; · iexact Hsl
    iintro %tok Htok
    iapply Hw $$ %(some tok) (Hk $$ %tok Htok)

theorem raceMem_beginNaLoad_spec_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ Φ' : SpecList (AbstractByte (BasicProvenance Unit)) × Option AccessId → IProp GF) :
    (∀ res, Φ res -∗ Φ' res) -∗
    raceMem_beginNaLoad_spec T ptr len align Φ -∗
    raceMem_beginNaLoad_spec T ptr len align Φ' := by
  unfold raceMem_beginNaLoad_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; · ipureintro; exact hal
  icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %hp, #Hi, Hsl, Hk⟩)
  · ileft; isplitr; · ipureintro; exact hz
    iapply Hw $$ %([], none) Hφ
  · iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, ba, asz, aal, off, dq, bs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hsl]; · iexact Hsl
    iintro %tok Htok
    iapply Hw $$ %(bs, some tok) (Hk $$ %tok Htok)

/-- Mask-native logical `IrisITree.IHandler` for `memCastE (BasicMem T)`.
- Atomic accesses (`.store ... .Atomic`, `.storeUnwrap ... .Atomic`, `.load ... .Atomic`,
  `.atomicRmw`) and single-step ops (`allocate`, `deallocate`, `dereferenceable`,
  `isDereferenceable`, `retagPtr`, `endCall`, `leakCheck`, `expose`, `int2ptr`) are
  completely mask-free so `WPi` opens/closes invariants natively via `ElimAcc`/`iinv`.
- Non-atomic accesses (`.store ... .None`, `.storeUnwrap ... .None`, `.load ... .None`)
  bracket the access with `|={∅, ⊤}=>` / `|={⊤, ∅}=>` so all invariants are closed before
  `expandNonAtomic` yields to other threads.
- `.leakCheck` requires `Φ (.ok ()) ∧ Φ (.error .MemoryLeak)` so `triggerMemCast` routes
  `.error .MemoryLeak` to `TermE.term .MemoryLeak` automatically. -/
def basicMemH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    IrisITree.IHandler (IProp GF) (memCastE (BasicMem T)) where
  ihandle
    | .inl (.allocate kind size align), Φ, _ =>
      iprop(⌜Target.validSize T size = true⌝ ∗
        ∃ (ids : List AllocId),
          ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
          ∀ (id : AllocId) (addr : Address),
            ⌜id ∉ ids ∧ 0 < addr ∧ align.isAligned addr = true ∧
              SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
            alloc_info (T := T) id kind addr size align -∗
            alloc_alive (T := T) id kind size (.own 1) -∗
            alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) -∗
            Φ (.ok { addr := addr, provenance := some (id, ()) }))
    | .inl (.deallocate ptr kind size align), Φ, _ =>
      iprop(∃ (id : AllocId) (bs : List ByteVal),
        ⌜ptr.provenance = some (id, ()) ∧ bs.length = size.bytesNat⌝ ∗
        alloc_info (T := T) id kind ptr.addr size align ∗
        alloc_alive (T := T) id kind size (.own 1) ∗
        alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ∗
        Φ (.ok ()))
    | .inl (.store ptr bytes align .Atomic), Φ, _ =>
      basicMem_store_spec T ptr bytes align (fun () => Φ (.ok ()))
    | .inl (.store ptr bytes align .None), Φ, _ =>
      iprop(|={∅, ⊤}=> basicMem_store_spec T ptr bytes align (fun () => iprop(|={⊤, ∅}=> Φ (.ok ()))))
    | .inl (.storeUnwrap ptr bytes align .Atomic), Φ, _ =>
      basicMem_store_spec T ptr bytes align (fun () => Φ (.ok ()))
    | .inl (.storeUnwrap ptr bytes align .None), Φ, _ =>
      iprop(|={∅, ⊤}=> basicMem_store_spec T ptr bytes align (fun () => iprop(|={⊤, ∅}=> Φ (.ok ()))))
    | .inl (.load ptr len align .Atomic), Φ, _ =>
      basicMem_load_spec T ptr len align (fun bs => Φ (.ok bs))
    | .inl (.load ptr len align .None), Φ, _ =>
      iprop(|={∅, ⊤}=> basicMem_load_spec T ptr len align (fun bs => iprop(|={⊤, ∅}=> Φ (.ok bs))))
    | .inl (.atomicRmw ptr len align f), Φ, _ =>
      basicMem_atomicRmw_spec T ptr len align f (fun bs => Φ (.ok bs))
    | .inl (.isDereferenceable ptr len), Φ, _ =>
      iprop((⌜len.isZero = true⌝ ∗ Φ (.ok true)) ∨
        (⌜len.isZero = false ∧ ptr.provenance = none⌝ ∗ Φ (.ok false)) ∨
        (⌜len.isZero = false⌝ ∗
          ∃ id kind base_addr alloc_sz alloc_al,
            ⌜ptr.provenance = some (id, ())⌝ ∗
            alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
            ((∃ dq,
                ⌜0 ≤ ptr.addr - base_addr ∧ (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ ∗
                alloc_alive (T := T) id kind alloc_sz dq ∗
                (alloc_alive (T := T) id kind alloc_sz dq -∗ Φ (.ok true))) ∨
             (∀ b : Bool,
                ⌜b = true → 0 ≤ ptr.addr - base_addr ∧ (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ -∗
                Φ (.ok b)))))
    | .inl (.dereferenceable ptr len), Φ, _ =>
      iprop((⌜len.isZero = true⌝ ∗ Φ (.ok ())) ∨
        (⌜len.isZero = false⌝ ∗
          ∃ id kind base_addr alloc_sz alloc_al dq,
            ⌜ptr.provenance = some (id, ()) ∧
              0 ≤ ptr.addr - base_addr ∧
              (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ ∗
            alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
            alloc_alive (T := T) id kind alloc_sz dq ∗
            (alloc_alive (T := T) id kind alloc_sz dq -∗ Φ (.ok ()))))
    | .inl (.retagPtr _ ptr _ _ _ _), Φ, _ => Φ (.ok (ptr, ()))
    | .inl (.endCall _), Φ, _ => Φ (.ok ())
    | .inl .leakCheck, Φ, _ => iprop(Φ (.ok ()) ∧ Φ (.error .MemoryLeak))
    | .inr (.expose ptr), Φ, _ =>
      match ptr.provenance with
      | none => Φ (.ok ())
      | some p => iprop(is_exposed (T := T) p -∗ Φ (.ok ()))
    | .inr (.int2ptr addr), Φ, _ =>
      iprop(Φ (.ok { addr := addr, provenance := none }) ∨
        (∃ p : BasicProvenance Unit,
          is_exposed (T := T) p ∗
          (is_exposed (T := T) p -∗ Φ (.ok { addr := addr, provenance := some p }))))
  ihandle_mono i Φ Φ' _ _ := by
    cases i with
    | inl mq =>
      cases mq with
      | allocate kind size align =>
        iintro HΦ _ ⟨%hsz, %ids, Hinfos, Hk⟩
        isplitr; · ipureintro; exact hsz
        iexists ids
        isplitl [Hinfos]; · iexact Hinfos
        iintro %id %addr %hb Hi Ha Hs
        iapply HΦ $$ (Hk $$ %id %addr %hb Hi Ha Hs)
      | deallocate ptr kind size align =>
        iintro HΦ _ ⟨%id, %bs, %hp, #Hi, Ha, Hs, Hφ⟩
        iexists id, bs
        isplitr; · ipureintro; exact hp
        isplitr; · iexact Hi
        isplitl [Ha]; · iexact Ha
        isplitl [Hs]; · iexact Hs
        iapply HΦ $$ Hφ
      | store ptr bytes align atomicity =>
        cases atomicity with
        | Atomic =>
          iintro HΦ _ H
          iapply basicMem_store_spec_mono $$ [HΦ] H
          iintro %u Hu; cases u; iapply HΦ $$ Hu
        | None =>
          iintro HΦ _ >H
          imodintro
          iapply basicMem_store_spec_mono $$ [HΦ] H
          iintro %u >Hu; cases u; imodintro; iapply HΦ $$ Hu
      | storeUnwrap ptr bytes align atomicity =>
        cases atomicity with
        | Atomic =>
          iintro HΦ _ H
          iapply basicMem_store_spec_mono $$ [HΦ] H
          iintro %u Hu; cases u; iapply HΦ $$ Hu
        | None =>
          iintro HΦ _ >H
          imodintro
          iapply basicMem_store_spec_mono $$ [HΦ] H
          iintro %u >Hu; cases u; imodintro; iapply HΦ $$ Hu
      | load ptr len align atomicity =>
        cases atomicity with
        | Atomic =>
          iintro HΦ _ H
          iapply basicMem_load_spec_mono $$ [HΦ] H
          iintro %bs Hbs; iapply HΦ $$ Hbs
        | None =>
          iintro HΦ _ >H
          imodintro
          iapply basicMem_load_spec_mono $$ [HΦ] H
          iintro %bs >Hbs; imodintro; iapply HΦ $$ Hbs
      | atomicRmw ptr len align f =>
        iintro HΦ _ H
        iapply basicMem_atomicRmw_spec_mono $$ [HΦ] H
        iintro %bs Hbs; iapply HΦ $$ Hbs
      | isDereferenceable ptr len =>
        iintro HΦ _ H
        icases H with (⟨%hz, Hφ⟩ | ⟨%hnone, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %hprov, #Hi, Hcase⟩)
        · ileft; isplitr; · ipureintro; exact hz
          iapply HΦ $$ Hφ
        · iright; ileft; isplitr; · ipureintro; exact hnone
          iapply HΦ $$ Hφ
        · iright; iright; isplitr; · ipureintro; exact hnz
          iexists id, kind, ba, asz, aal
          isplitr; · ipureintro; exact hprov
          isplitr; · iexact Hi
          icases Hcase with (⟨%dq, %hb, Ha, Hk⟩ | Hpure)
          · ileft; iexists dq
            isplitr; · ipureintro; exact hb
            isplitl [Ha]; · iexact Ha
            iintro Ha'; iapply HΦ $$ (Hk $$ Ha')
          · iright; iintro %b %hb
            iapply HΦ $$ (Hpure $$ %b %hb)
      | dereferenceable ptr len =>
        iintro HΦ _ H
        icases H with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %dq, %hp, #Hi, Ha, Hk⟩)
        · ileft; isplitr; · ipureintro; exact hz
          iapply HΦ $$ Hφ
        · iright; isplitr; · ipureintro; exact hnz
          iexists id, kind, ba, asz, aal, dq
          isplitr; · ipureintro; exact hp
          isplitr; · iexact Hi
          isplitl [Ha]; · iexact Ha
          iintro Ha'; iapply HΦ $$ (Hk $$ Ha')
      | retagPtr _ _ _ _ _ _ =>
        iintro HΦ _ Hφ; iapply HΦ $$ Hφ
      | endCall _ =>
        iintro HΦ _ Hφ; iapply HΦ $$ Hφ
      | leakCheck =>
        iintro HΦ _ Hand
        isplit
        · ihave Hok := and_elim_l $$ Hand
          iapply HΦ $$ Hok
        · ihave Hleak := and_elim_r $$ Hand
          iapply HΦ $$ Hleak
    | inr cq =>
      cases cq with
      | expose ptr =>
        dsimp only
        cases ptr.provenance with
        | none => iintro HΦ _ Hφ; iapply HΦ $$ Hφ
        | some p => iintro HΦ _ Hk Hexp; iapply HΦ $$ (Hk $$ Hexp)
      | int2ptr addr =>
        iintro HΦ _ H
        icases H with (Hnone | ⟨%p, #Hexp, Hk⟩)
        · ileft; iapply HΦ $$ Hnone
        · iright; iexists p; isplitr; · iexact Hexp
          iintro Hexp'; iapply HΦ $$ (Hk $$ Hexp')

instance basicMemH_sequential (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    Sequential (basicMemH T (hlc := hlc) (GF := GF)) where
  is_seq := by
    unfold basicMemH
    iintro %i %Φ %s H
    cases i with
    | inl mq =>
      cases mq with
      | store _ _ _ atom => cases atom <;> iexact H
      | storeUnwrap _ _ _ atom => cases atom <;> iexact H
      | load _ _ _ atom => cases atom <;> iexact H
      | _ => iexact H
    | inr cq => cases cq <;> iexact H

/-- Mask-native logical `IrisITree.IHandler` for `raceMemCastE (BasicMem T)`,
extending `basicMemH T` with split-step `beginNaStore`, `beginNaStoreUnwrap`, `beginNaLoad`,
and `endAccess`. -/
def raceMemH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    IrisITree.IHandler (IProp GF) (raceMemCastE (BasicMem T)) where
  ihandle
    | .inl (.beginNaStore ptr bytes align), Φ, _ =>
      raceMem_beginNaStore_spec T ptr bytes align (fun tokOpt => Φ (.ok tokOpt))
    | .inl (.beginNaStoreUnwrap ptr bytes align), Φ, _ =>
      raceMem_beginNaStore_spec T ptr bytes align (fun tokOpt => Φ (.ok tokOpt))
    | .inl (.beginNaLoad ptr len align), Φ, _ =>
      raceMem_beginNaLoad_spec T ptr len align (fun res => Φ (.ok res))
    | .inl (.endAccess tok), Φ, _ =>
      iprop(∃ e : AccessTicket,
        access_ticket (T := T) tok e ∗
        (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗ Φ (.ok ())))
    | .inl (.base mq), Φ, s => (basicMemH T).ihandle (.inl mq) Φ s
    | .inr cq, Φ, s => (basicMemH T).ihandle (.inr cq) Φ s
  ihandle_mono i Φ Φ' s s' := by
    cases i with
    | inl rq =>
      cases rq with
      | beginNaStore ptr bytes align =>
        iintro HΦ _ H
        iapply raceMem_beginNaStore_spec_mono $$ [HΦ] H
        iintro %tokOpt Htok; iapply HΦ $$ Htok
      | beginNaStoreUnwrap ptr bytes align =>
        iintro HΦ _ H
        iapply raceMem_beginNaStore_spec_mono $$ [HΦ] H
        iintro %tokOpt Htok; iapply HΦ $$ Htok
      | beginNaLoad ptr len align =>
        iintro HΦ _ H
        iapply raceMem_beginNaLoad_spec_mono $$ [HΦ] H
        iintro %res Hres; iapply HΦ $$ Hres
      | endAccess tok =>
        iintro HΦ _ ⟨%e, Htok, Hk⟩
        iexists e
        isplitl [Htok]; · iexact Htok
        iintro Hsl; iapply HΦ $$ (Hk $$ Hsl)
      | base mq => exact (basicMemH T).ihandle_mono (.inl mq) Φ Φ' s s'
    | inr cq => exact (basicMemH T).ihandle_mono (.inr cq) Φ Φ' s s'

instance raceMemH_sequential (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    Sequential (raceMemH T (hlc := hlc) (GF := GF)) where
  is_seq := by
    unfold raceMemH
    iintro %i %Φ %s H
    cases i with
    | inl rq =>
      cases rq with
      | base mq => iapply (basicMemH_sequential T).is_seq (.inl mq) $$ H
      | _ => iexact H
    | inr cq => iapply (basicMemH_sequential T).is_seq (.inr cq) $$ H

end LogicalHandlers

/-! ## 4. `SEHandlerAdequate (raceMemH T) (raceMemCastEH (BasicMem T))` -/

section Adequacy

private theorem size_ne_nil_of_isZero_false {len : Size} {α : Type} {bs : List α}
    (hnz : len.isZero = false) (hlen : bs.length = len.bytesNat) : bs ≠ [] := by
  intro h; rw [h, List.length_nil] at hlen
  have hz : len.isZero = true := by
    unfold Size.isZero; unfold Size.bytesNat at hlen; simp [← hlen]
  simp [hz] at hnz

private theorem list_indexAtM_eq_ret {α : Type} (l : List α) (i : Int)
    (h0 : 0 ≤ i) (hlt : i.toNat < l.length) :
    SpecList.indexAtM l i = .ret (l[i.toNat]'hlt) := by
  unfold SpecList.indexAtM assertM Option.unwrapM
  have hge : decide (i ≥ 0) = true := decide_eq_true h0
  rw [List.getElem?_eq_getElem hlt]
  simp only [hge, ↓reduceIte, Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure]

private theorem handleMemReq_allocate_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align)
    (hsz : Target.validSize T size = true) :
    let distr : IntDistribution :=
      { start := 1, «end» := (2 : Int) ^ (Target.ptrSize T).bits.toNat, divisor := align.bytes }
    let pred : Int → Bool := fun addr =>
      if addr ≤ 0 then false
      else if !(align.isAligned addr) then false
      else if !(SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T)) then false
      else if shared.mem.memory.allocations.any (fun a => a.live && a.overlaps addr size) then false
      else true
    let id : AllocId := ⟨shared.mem.memory.allocations.len⟩
    (SharedMem.handleMemReq shared (.allocate kind size align)).run =
      .vis (.pick .int (some distr) pred) (fun x =>
        let alloc : Allocation Unit Unit :=
          { data := List.replicate size.bytesNat .Uninit, addr := x.val, align := align,
            kind := kind, live := true, extra := () }
        let mem' : BasicMem T := BasicMemory.mk (shared.mem.memory.allocations.push alloc)
        .ret (.ok ({ addr := x.val, provenance := some (id, ()) },
          { shared with mem := ConcurrentMemory.mk mem' shared.mem.active_accesses shared.mem.next_access_id }))) := by
  unfold SharedMem.handleMemReq
    ConcurrentMemory.allocate Memory.allocate instMemoryBasicMemOfTarget BasicMemory.allocate
  simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pickInt,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Functor.map, Function.comp, Specr.ITree.pure, Specr.ITree.bind]

private theorem handleMemReq_deallocate_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (kind : AllocationKind) (size : Size) (align : Align)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hdealloc : (shared.mem.deallocate ptr kind size align).run = .ret (.ok mem')) :
    (SharedMem.handleMemReq shared (.deallocate ptr kind size align)).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.deallocate ptr kind size align).run)
    (ExceptT.bindCont fun m => Specr.ITree.ret (Except.ok ((), { shared with mem := m }))) = _
  rw [hdealloc]; rfl

private theorem handleMemReq_store_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.atomicStore ptr bytes align).run = .ret (.ok mem')) :
    (SharedMem.handleMemReq shared (.store ptr bytes align atomicity)).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.atomicStore ptr bytes align).run)
    (ExceptT.bindCont fun m => Specr.ITree.ret (Except.ok ((), { shared with mem := m }))) = _
  rw [hstore]; rfl

private theorem handleMemReq_storeUnwrap_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.atomicStore ptr bytes align).run = .ret (.ok mem')) :
    (SharedMem.handleMemReq shared (.storeUnwrap ptr bytes align atomicity)).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  have hunw : ResultPanicM.unwrapM (shared.mem.atomicStore ptr bytes align) = Specr.ITree.ret mem' := by
    unfold ResultPanicM.unwrapM
    change Specr.ITree.bind (shared.mem.atomicStore ptr bytes align).run _ = _
    rw [hstore]; rfl
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure, Functor.map]
  rw [hunw]; rfl

private theorem handleMemReq_load_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align) (atomicity : Atomicity)
    {bs : SpecList (AbstractByte (BasicProvenance Unit))} {mem' : ConcurrentMemory (BasicMem T)}
    (hload : (shared.mem.atomicLoad ptr len align).run = .ret (.ok (bs, mem'))) :
    (SharedMem.handleMemReq shared (.load ptr len align atomicity)).run =
      .ret (.ok (bs, { shared with mem := mem' })) := by
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.atomicLoad ptr len align).run)
    (ExceptT.bindCont fun p => Specr.ITree.ret (Except.ok (p.1, { shared with mem := p.2 }))) = _
  rw [hload]; rfl

private theorem handleMemReq_atomicRmw_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    {bs : SpecList (AbstractByte (BasicProvenance Unit))} {mem' : ConcurrentMemory (BasicMem T)}
    (hrmw : (shared.mem.atomicRmw ptr len align f).run = .ret (.ok (bs, mem'))) :
    (SharedMem.handleMemReq shared (.atomicRmw ptr len align f)).run =
      .ret (.ok (bs, { shared with mem := mem' })) := by
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.atomicRmw ptr len align f).run)
    (ExceptT.bindCont fun p => Specr.ITree.ret (Except.ok (p.1, { shared with mem := p.2 }))) = _
  rw [hrmw]; rfl

private theorem handleMemReq_isDeref_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    {b : Bool} (hb : shared.mem.isDereferenceable ptr len = .ret b) :
    (SharedMem.handleMemReq shared (.isDereferenceable ptr len)).run =
      .ret (.ok (b, shared)) := by
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure, Functor.map]
  change Specr.ITree.bind (Specr.ITree.liftPanic (Specr.ITree.bind (shared.mem.isDereferenceable ptr len) _)) _ = _
  rw [hb]; rfl

private theorem handleMemReq_deref_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (hd : (shared.mem.dereferenceable ptr len).run = .ret (.ok ())) :
    (SharedMem.handleMemReq shared (.dereferenceable ptr len)).run =
      .ret (.ok ((), shared)) := by
  unfold SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.dereferenceable ptr len).run) _ = _
  rw [hd]; rfl

private theorem handleRaceMemReq_beginNaStore_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    {tokOpt : Option AccessId} {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.beginNaStore ptr bytes align).run = .ret (.ok (tokOpt, mem'))) :
    (SharedMem.handleRaceMemReq shared (.beginNaStore ptr bytes align)).run =
      .ret (.ok (tokOpt, { shared with mem := mem' })) := by
  unfold SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.beginNaStore ptr bytes align).run)
    (ExceptT.bindCont fun p => Specr.ITree.ret (Except.ok (p.1, { shared with mem := p.2 }))) = _
  rw [hstore]; rfl

private theorem handleRaceMemReq_beginNaStoreUnwrap_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    {tokOpt : Option AccessId} {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.beginNaStore ptr bytes align).run = .ret (.ok (tokOpt, mem'))) :
    (SharedMem.handleRaceMemReq shared (.beginNaStoreUnwrap ptr bytes align)).run =
      .ret (.ok (tokOpt, { shared with mem := mem' })) := by
  have hunw : ResultPanicM.unwrapM (shared.mem.beginNaStore ptr bytes align) =
      Specr.ITree.ret (tokOpt, mem') := by
    unfold ResultPanicM.unwrapM
    change Specr.ITree.bind (shared.mem.beginNaStore ptr bytes align).run _ = _
    rw [hstore]; rfl
  unfold SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure, Functor.map]
  rw [hunw]; rfl

private theorem handleRaceMemReq_beginNaLoad_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    {bs : SpecList (AbstractByte (BasicProvenance Unit))} {tokOpt : Option AccessId}
    {mem' : ConcurrentMemory (BasicMem T)}
    (hload : (shared.mem.beginNaLoad ptr len align).run = .ret (.ok (bs, tokOpt, mem'))) :
    (SharedMem.handleRaceMemReq shared (.beginNaLoad ptr len align)).run =
      .ret (.ok ((bs, tokOpt), { shared with mem := mem' })) := by
  unfold SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.beginNaLoad ptr len align).run)
    (ExceptT.bindCont fun p => Specr.ITree.ret (Except.ok ((p.1, p.2.1), { shared with mem := p.2.2 }))) = _
  rw [hload]; rfl

private theorem handleRaceMemReq_endAccess_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (tok : AccessId)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hend : (shared.mem.endAccess tok).run = .ret (.ok mem')) :
    (SharedMem.handleRaceMemReq shared (.endAccess tok)).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  unfold SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure]
  change Specr.ITree.bind (Specr.ITree.liftPanic (shared.mem.endAccess tok).run)
    (ExceptT.bindCont fun m => Specr.ITree.ret (Except.ok ((), { shared with mem := m }))) = _
  rw [hend]; rfl

private theorem basicMem_store_spec_step (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ basicMem_store_spec T ptr bytes align Φ ==∗
      ∃ mem' : ConcurrentMemory (BasicMem T),
        ⌜(shared.mem.atomicStore ptr bytes align).run = .ret (.ok mem')⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗ Φ () := by
  unfold basicMem_store_spec
  iintro Hi ⟨%hal, Hdisj⟩
  icases Hdisj with (⟨%hnil, Hφ⟩ | ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %⟨hprov, hoff, hlen⟩, #Hinfo, Hslice, Hk⟩)
  · subst hnil
    imodintro
    iexists shared.mem
    isplitr; · ipureintro; exact basicMem_atomicStore_zero T shared ptr align hal
    isplitl [Hi]; · unfold basicMemInterp; dsimp only; iexact Hi
    iexact Hφ
  · imod basicMem_atomicStore_step T shared ptr bytes align id kind ba asz aal off obs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
      with ⟨%mem', %hstore, Hi', Hslice'⟩
    imodintro
    iexists mem'
    isplitr; · ipureintro; exact hstore
    isplitl [Hi']; · iexact Hi'
    iapply Hk $$ Hslice'

private theorem basicMem_load_spec_step (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ basicMem_load_spec T ptr len align Φ -∗
      ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
        ⌜(shared.mem.atomicLoad ptr len align).run = .ret (.ok (bs, shared.mem))⌝ ∗
        basicMemInterp T shared ∗ Φ bs := by
  unfold basicMem_load_spec
  iintro Hi ⟨%hal, Hdisj⟩
  icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %⟨hprov, hoff, hlen⟩, #Hinfo, Hslice, Hk⟩)
  · iexists []
    isplitr; · ipureintro; exact basicMem_atomicLoad_zero T shared ptr len align hal hz
    iframe Hi Hφ
  · have hne := size_ne_nil_of_isZero_false hnz hlen
    ihave ⟨%hload, Hi', Hslice'⟩ :=
      basicMem_atomicLoad_step T shared ptr len align id kind ba asz aal off dq bs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
    iexists bs
    isplitr; · ipureintro; exact hload
    isplitl [Hi']; · iexact Hi'
    iapply Hk $$ Hslice'

private theorem raceMem_beginNaStore_spec_step (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ raceMem_beginNaStore_spec T ptr bytes align Φ ==∗
      ∃ (tokOpt : Option AccessId) (mem' : ConcurrentMemory (BasicMem T)),
        ⌜(shared.mem.beginNaStore ptr bytes align).run = .ret (.ok (tokOpt, mem'))⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗ Φ tokOpt := by
  unfold raceMem_beginNaStore_spec
  iintro Hi ⟨%hal, Hdisj⟩
  icases Hdisj with (⟨%hnil, Hφ⟩ | ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %⟨hprov, hoff, hlen⟩, #Hinfo, Hslice, Hk⟩)
  · subst hnil
    imodintro
    iexists none, shared.mem
    isplitr; · ipureintro; exact basicMem_beginNaStore_zero T shared ptr align hal
    isplitl [Hi]; · unfold basicMemInterp; dsimp only; iexact Hi
    iexact Hφ
  · imod basicMem_beginNaStore_step T shared ptr bytes align id kind ba asz aal off obs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
      with ⟨%tok, %mem', %hstore, Hi', Htok⟩
    imodintro
    iexists (some tok), mem'
    isplitr; · ipureintro; exact hstore
    isplitl [Hi']; · iexact Hi'
    iapply Hk $$ %tok Htok

private theorem basicMem_alloc_info_fresh_list (T : Type) [Target T] {GF : BundledGFunctors}
    [G : BasicMemGS T GF] (shared : SharedMem (BasicMem T)) (ids : List AllocId) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') -∗
      ⌜⟨shared.mem.memory.allocations.length⟩ ∉ ids⌝ := by
  induction ids with
  | nil =>
    iintro _ _
    ipureintro
    simp
  | cons id' ids ih =>
    iintro Hi ⟨⟨%k', %ba', %sz', %al', Hinfo⟩, Hrest⟩
    ihave %hlk := basicMem_lookup_info T shared id' k' ba' sz' al' $$ Hi Hinfo
    ihave %hnot := ih $$ Hi Hrest
    ipureintro
    rcases hlk with ⟨h0, hlt, _⟩
    intro hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · have hid : (⟨(shared.mem.memory.allocations.length : Int)⟩ : AllocId).id = id'.id :=
        congrArg AllocId.id heq
      dsimp only at hid
      omega
    · exact hnot htail

private theorem basicMem_adequate_memReq (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (mq : MemReq (BasicProvenance Unit) Unit) (shared : SharedMem (BasicMem T))
    (C : Except TerminationInfo (MemResp (BasicProvenance Unit) Unit mq) → SharedMem (BasicMem T) → Prop)
    (Φ₁ Φ₂ : Except TerminationInfo (MemResp (BasicProvenance Unit) Unit mq) → IProp GF)
    (Hhandle : specTreeMemDualExec shared (SharedMem.handleMemReq shared mq).run C) :
    (basicMemH T).ihandle (.inl mq) Φ₁ Φ₂ -∗
    basicMemInterp T shared -∗
    |={∅}=> ∃ a s', <affine> ⌜C a s'⌝ ∗ basicMemInterp T s' ∗ Φ₁ a := by
  cases mq with
  | allocate kind size align =>
    dsimp only [basicMemH]
    iintro ⟨%hsz, %ids, Hinfos, Hk⟩ Hi
    ihave %hfresh := basicMem_alloc_info_fresh_list T shared ids $$ Hi Hinfos
    rw [handleMemReq_allocate_ret shared kind size align hsz] at Hhandle
    dsimp only [specTreeMemDualExec] at Hhandle
    rcases Hhandle with ⟨x, hCx⟩
    have hx := x.2
    dsimp only at hx
    have hpos : 0 < x.1 := by
      by_cases hle : x.1 ≤ 0
      · simp [hle] at hx
      · exact Int.not_le.mp hle
    have hal : align.isAligned x.1 = true := by
      by_cases hle : x.1 ≤ 0
      · simp [hle] at hx
      · cases ha : align.isAligned x.1
        · simp [hle, ha] at hx
        · rfl
    have hib : SpecInt.inBounds (x.1 + size.bytes) .Unsigned (Target.ptrSize T) = true := by
      by_cases hle : x.1 ≤ 0
      · simp [hle] at hx
      · cases ha : align.isAligned x.1
        · simp [hle, ha] at hx
        · cases hi : SpecInt.inBounds (x.1 + size.bytes) .Unsigned (Target.ptrSize T)
          · simp [hle, ha, hi] at hx
          · rfl
    ihave Hup := basicMem_alloc_step T shared kind size align x.1 hpos hal hib $$ Hi
    imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨Hi', #Hinfo, Hfree, Hslice⟩
    imodintro
    iexists (.ok { addr := x.1, provenance := some (⟨shared.mem.memory.allocations.length⟩, ()) }), _
    isplit
    · ipureintro; exact hCx
    isplitl [Hi']; · iexact Hi'
    iapply Hk $$ %⟨shared.mem.memory.allocations.length⟩ %x.1 %⟨hfresh, hpos, hal, hib⟩ Hinfo Hfree Hslice
  | deallocate ptr kind size align =>
    dsimp only [basicMemH]
    iintro ⟨%id, %bs, %⟨hprov, hbs⟩, #Hinfo, Hfree, Hslice, Hφ⟩ Hi
    ihave Hup := basicMem_dealloc_step T shared ptr kind size align id bs hprov hbs $$ Hi Hinfo Hfree Hslice
    imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨%mem', %hdealloc, Hi'⟩
    rw [handleMemReq_deallocate_ret shared ptr kind size align hdealloc] at Hhandle
    dsimp only [specTreeMemDualExec] at Hhandle
    imodintro
    iexists (.ok ()), { shared with mem := mem' }
    isplit
    · ipureintro; exact Hhandle
    iframe Hi' Hφ
  | store ptr bytes align atomicity =>
    cases atomicity with
    | Atomic =>
      dsimp only [basicMemH]
      iintro Hs Hi
      ihave Hup := basicMem_store_spec_step T shared ptr bytes align (fun () => Φ₁ (.ok ())) $$ Hi Hs
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨%mem', %hstore, Hi', Hφ⟩
      rw [handleMemReq_store_ret shared ptr bytes align .Atomic hstore] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok ()), { shared with mem := mem' }
      isplit
      · ipureintro; exact Hhandle
      iframe Hi' Hφ
    | None =>
      dsimp only [basicMemH]
      iintro >Hs Hi
      ihave Hup := basicMem_store_spec_step T shared ptr bytes align (fun () => iprop(|={⊤, ∅}=> Φ₁ (.ok ()))) $$ Hi Hs
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ⊤) (P := _)) $$ Hup with ⟨%mem', %hstore, Hi', Hcont⟩
      imod Hcont with Hφ
      rw [handleMemReq_store_ret shared ptr bytes align .None hstore] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok ()), { shared with mem := mem' }
      isplit
      · ipureintro; exact Hhandle
      iframe Hi' Hφ
  | storeUnwrap ptr bytes align atomicity =>
    cases atomicity with
    | Atomic =>
      dsimp only [basicMemH]
      iintro Hs Hi
      ihave Hup := basicMem_store_spec_step T shared ptr bytes align (fun () => Φ₁ (.ok ())) $$ Hi Hs
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨%mem', %hstore, Hi', Hφ⟩
      rw [handleMemReq_storeUnwrap_ret shared ptr bytes align .Atomic hstore] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok ()), { shared with mem := mem' }
      isplit
      · ipureintro; exact Hhandle
      iframe Hi' Hφ
    | None =>
      dsimp only [basicMemH]
      iintro >Hs Hi
      ihave Hup := basicMem_store_spec_step T shared ptr bytes align (fun () => iprop(|={⊤, ∅}=> Φ₁ (.ok ()))) $$ Hi Hs
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ⊤) (P := _)) $$ Hup with ⟨%mem', %hstore, Hi', Hcont⟩
      imod Hcont with Hφ
      rw [handleMemReq_storeUnwrap_ret shared ptr bytes align .None hstore] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok ()), { shared with mem := mem' }
      isplit
      · ipureintro; exact Hhandle
      iframe Hi' Hφ
  | load ptr len align atomicity =>
    cases atomicity with
    | Atomic =>
      dsimp only [basicMemH]
      iintro Hl Hi
      icases basicMem_load_spec_step T shared ptr len align (fun bs => Φ₁ (.ok bs)) $$ Hi Hl
        with ⟨%bs, %hload, Hi', Hφ⟩
      rw [handleMemReq_load_ret shared ptr len align .Atomic hload] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok bs), shared
      isplit
      · ipureintro; exact Hhandle
      iframe Hi' Hφ
    | None =>
      dsimp only [basicMemH]
      iintro >Hl Hi
      icases basicMem_load_spec_step T shared ptr len align (fun bs => iprop(|={⊤, ∅}=> Φ₁ (.ok bs))) $$ Hi Hl
        with ⟨%bs, %hload, Hi', Hcont⟩
      imod Hcont with Hφ
      rw [handleMemReq_load_ret shared ptr len align .None hload] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok bs), shared
      isplit
      · ipureintro; exact Hhandle
      iframe Hi' Hφ
  | atomicRmw ptr len align f =>
    dsimp only [basicMemH, basicMem_atomicRmw_spec]
    iintro ⟨⟨%hal, %hnz⟩, %id, %kind, %ba, %asz, %aal, %off, %dq, %obs, %nextOpt,
      ⟨%hprov, %hoff, %hlen, %hf, %hcond⟩, #Hinfo, Hslice, Hk⟩ Hi
    have hne := size_ne_nil_of_isZero_false hnz hlen
    ihave ⟨%hload, Hi', Hslice'⟩ :=
      basicMem_atomicLoad_step T shared ptr len align id kind ba asz aal off dq obs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
    cases nextOpt with
    | none =>
      have hrmw : (shared.mem.atomicRmw ptr len align f).run = .ret (.ok (obs, shared.mem)) := by
        unfold ConcurrentMemory.atomicRmw
        simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, Specr.ITree.pure]
        change Specr.ITree.bind (shared.mem.atomicLoad ptr len align).run _ = _
        rw [hload]
        simp only [Specr.ITree.bind, ExceptT.bindCont]
        change Specr.ITree.bind (f obs).run _ = _
        rw [hf]; rfl
      rw [handleMemReq_atomicRmw_ret shared ptr len align f hrmw] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      dsimp only [Option.getD]
      imodintro
      iexists (.ok obs), shared
      isplit
      · ipureintro; exact Hhandle
      isplitl [Hi']; · iexact Hi'
      iapply Hk $$ Hslice'
    | some new_bs =>
      obtain ⟨hdq, hnew_len⟩ := hcond
      subst hdq
      have hne_new : new_bs ≠ [] := by
        intro h; rw [h, List.length_nil] at hnew_len
        exact hne (List.eq_nil_of_length_eq_zero hnew_len.symm)
      ihave Hup := basicMem_atomicStore_step T shared ptr new_bs align id kind ba asz aal off obs
        hal hprov hoff hnew_len hne_new $$ Hi' Hinfo Hslice'
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
        with ⟨%mem', %hstore, Hi'', Hslice''⟩
      have hrmw : (shared.mem.atomicRmw ptr len align f).run = .ret (.ok (obs, mem')) := by
        unfold ConcurrentMemory.atomicRmw
        simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, Specr.ITree.pure]
        change Specr.ITree.bind (shared.mem.atomicLoad ptr len align).run _ = _
        rw [hload]
        simp only [Specr.ITree.bind, ExceptT.bindCont]
        change Specr.ITree.bind (f obs).run _ = _
        rw [hf]
        simp only [Specr.ITree.bind, ExceptT.bindCont]
        change Specr.ITree.bind (shared.mem.atomicStore ptr new_bs align).run _ = _
        rw [hstore]; rfl
      rw [handleMemReq_atomicRmw_ret shared ptr len align f hrmw] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      dsimp only [Option.getD]
      imodintro
      iexists (.ok obs), { shared with mem := mem' }
      isplit
      · ipureintro; exact Hhandle
      isplitl [Hi'']; · iexact Hi''
      iapply Hk $$ Hslice''
  | isDereferenceable ptr len =>
    dsimp only [basicMemH]
    iintro Hdisj Hi
    icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%⟨hnz, hnone⟩, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %hprov, #Hinfo, Hcase⟩)
    · rw [handleMemReq_isDeref_ret shared ptr len (basicMem_deref_zero T shared ptr len hz).2] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok true), shared
      isplit; · ipureintro; exact Hhandle
      iframe Hi Hφ
    · have hisd : shared.mem.isDereferenceable ptr len = .ret false := by
        change shared.mem.memory.isDereferenceable ptr len = .ret false
        unfold BasicMemory.isDereferenceable; simp [hnz, hnone]; rfl
      rw [handleMemReq_isDeref_ret shared ptr len hisd] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok false), shared
      isplit; · ipureintro; exact Hhandle
      iframe Hi Hφ
    · icases Hcase with (⟨%dq, %⟨hge, hle⟩, Halive, Hk⟩ | Hpure)
      · ihave %hd := basicMem_deref_alive_step T shared ptr len id kind ba asz aal dq hprov hge hle $$ Hi Hinfo Halive
        rw [handleMemReq_isDeref_ret shared ptr len hd.1] at Hhandle
        dsimp only [specTreeMemDualExec] at Hhandle
        imodintro
        iexists (.ok true), shared
        isplit; · ipureintro; exact Hhandle
        isplitl [Hi]; · iexact Hi
        iapply Hk $$ Halive
      · ihave %hinfo := basicMem_lookup_info T shared id kind ba asz aal $$ Hi Hinfo
        obtain ⟨h0, hlt, _, haddr, hsz, _⟩ := hinfo
        have hidx := list_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
        let alloc := shared.mem.memory.allocations[id.id.toNat]'hlt
        have hisd_base : shared.mem.isDereferenceable ptr len =
            (if !alloc.live then .ret false
             else if Bool.or (decide (ptr.addr - alloc.addr < 0))
                (decide (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes)) then .ret false
             else ((Size.fromBytes (ptr.addr - alloc.addr)).unwrapM
                "BasicMemory.checkPtr: negative offset" >>= fun _ => .ret true)) := by
          change shared.mem.memory.isDereferenceable ptr len = _
          unfold BasicMemory.isDereferenceable
          simp only [hnz, Bool.false_eq_true, ↓reduceIte, hprov, Bind.bind]
          rw [hidx]; rfl
        cases hlive : alloc.live
        · have hisd : shared.mem.isDereferenceable ptr len = .ret false := by rw [hisd_base, hlive]; rfl
          rw [handleMemReq_isDeref_ret shared ptr len hisd] at Hhandle
          dsimp only [specTreeMemDualExec] at Hhandle
          imodintro
          iexists (.ok false), shared
          isplit; · ipureintro; exact Hhandle
          isplitl [Hi]; · iexact Hi
          iapply Hpure $$ %false
          ipureintro; intro hf; cases hf
        · by_cases hb : Bool.or (decide (ptr.addr - alloc.addr < 0))
              (decide (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes)) = true
          · have hisd : shared.mem.isDereferenceable ptr len = .ret false := by
              rw [hisd_base, hlive, hb]; rfl
            rw [handleMemReq_isDeref_ret shared ptr len hisd] at Hhandle
            dsimp only [specTreeMemDualExec] at Hhandle
            imodintro
            iexists (.ok false), shared
            isplit; · ipureintro; exact Hhandle
            isplitl [Hi]; · iexact Hi
            iapply Hpure $$ %false
            ipureintro; intro hf; cases hf
          · have hbF : Bool.or (decide (ptr.addr - alloc.addr < 0))
                (decide (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes)) = false :=
              Bool.eq_false_iff.mpr hb
            have hnb : ¬ (ptr.addr - alloc.addr < 0) ∧
                ¬ (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes) := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbF; exact hbF
            have hge0 : 0 ≤ ptr.addr - alloc.addr := Int.not_lt.mp hnb.1
            have hle_sz : ptr.addr - alloc.addr + len.bytes ≤ alloc.size.bytes := Int.not_lt.mp hnb.2
            have hfrom : Size.fromBytes (ptr.addr - alloc.addr) = some ⟨(ptr.addr - alloc.addr).toNat⟩ := by
              unfold Size.fromBytes; simp only [Int.not_lt.mpr hge0, ↓reduceIte]
            have hisd : shared.mem.isDereferenceable ptr len = .ret true := by
              rw [hisd_base, hlive, hbF]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.unwrapM, hfrom]; rfl
            rw [handleMemReq_isDeref_ret shared ptr len hisd] at Hhandle
            dsimp only [specTreeMemDualExec] at Hhandle
            imodintro
            iexists (.ok true), shared
            isplit; · ipureintro; exact Hhandle
            isplitl [Hi]; · iexact Hi
            iapply Hpure $$ %true
            ipureintro; intro _; rw [← haddr, ← hsz]; exact ⟨hge0, hle_sz⟩
  | dereferenceable ptr len =>
    dsimp only [basicMemH]
    iintro Hdisj Hi
    icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %dq, %⟨hprov, hge, hle⟩, #Hinfo, Halive, Hk⟩)
    · have hd0 : (shared.mem.dereferenceable ptr len).run = .ret (.ok ()) := by
        unfold ConcurrentMemory.dereferenceable Memory.dereferenceable
        dsimp only [ExceptT.run]
        change Specr.ITree.bind (shared.mem.memory.checkPtr ptr len).run _ = _
        rw [(basicMem_deref_zero T shared ptr len hz).1]; rfl
      rw [handleMemReq_deref_ret shared ptr len hd0] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok ()), shared
      isplit; · ipureintro; exact Hhandle
      iframe Hi Hφ
    · ihave %hd := basicMem_deref_alive_step T shared ptr len id kind ba asz aal dq hprov hge hle $$ Hi Hinfo Halive
      rw [handleMemReq_deref_ret shared ptr len hd.2] at Hhandle
      dsimp only [specTreeMemDualExec] at Hhandle
      imodintro
      iexists (.ok ()), shared
      isplit; · ipureintro; exact Hhandle
      isplitl [Hi]; · iexact Hi
      iapply Hk $$ Halive
  | retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup =>
    dsimp only [basicMemH]
    have hret : (SharedMem.handleMemReq shared (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup)).run =
        .ret (.ok ((ptr, ()), shared)) := rfl
    rw [hret] at Hhandle
    dsimp only [specTreeMemDualExec] at Hhandle
    iintro Hφ Hi
    imodintro
    iexists (.ok (ptr, ())), shared
    isplit; · ipureintro; exact Hhandle
    iframe Hi Hφ
  | endCall fe =>
    dsimp only [basicMemH]
    have hret : (SharedMem.handleMemReq shared (.endCall fe)).run = .ret (.ok ((), shared)) := rfl
    rw [hret] at Hhandle
    dsimp only [specTreeMemDualExec] at Hhandle
    iintro Hφ Hi
    imodintro
    iexists (.ok ()), shared
    isplit; · ipureintro; exact Hhandle
    iframe Hi Hφ
  | leakCheck =>
    dsimp only [basicMemH]
    have hrun : (SharedMem.handleMemReq shared .leakCheck).run =
        Specr.ITree.bind (Specr.ITree.liftPanic shared.mem.leakCheck.run)
          (ExceptT.bindCont fun _ => Pure.pure ((), shared)) := rfl
    rw [hrun] at Hhandle
    rcases basicMem_leakCheck_cases T shared with hok | hleak
    · rw [hok] at Hhandle
      dsimp only [Specr.ITree.liftPanic, Specr.ITree.bind, ExceptT.bindCont, Pure.pure,
        ExceptT.pure, Specr.ITree.pure, specTreeMemDualExec] at Hhandle
      iintro Hand Hi
      imodintro
      iexists (.ok ()), shared
      isplit; · ipureintro; exact Hhandle
      isplitl [Hi]; · iexact Hi
      iapply and_elim_l $$ Hand
    · rw [hleak] at Hhandle
      dsimp only [Specr.ITree.liftPanic, Specr.ITree.bind, ExceptT.bindCont, Pure.pure,
        ExceptT.pure, Specr.ITree.pure, specTreeMemDualExec] at Hhandle
      iintro Hand Hi
      imodintro
      iexists (.error .MemoryLeak), shared
      isplit; · ipureintro; exact Hhandle
      isplitl [Hi]; · iexact Hi
      iapply and_elim_r $$ Hand

private theorem basicMem_adequate_castReq (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (cq : CastReq (BasicProvenance Unit)) (shared : SharedMem (BasicMem T))
    (C : Except TerminationInfo (CastResp (BasicProvenance Unit) cq) → SharedMem (BasicMem T) → Prop)
    (Φ₁ Φ₂ : Except TerminationInfo (CastResp (BasicProvenance Unit) cq) → IProp GF)
    (Hhandle : specTreeMemDualExec shared (SharedMem.handleCastReq shared cq).run C) :
    (basicMemH T).ihandle (.inr cq) Φ₁ Φ₂ -∗
    basicMemInterp T shared -∗
    |={∅}=> ∃ a s', <affine> ⌜C a s'⌝ ∗ basicMemInterp T s' ∗ Φ₁ a := by
  cases cq with
  | expose ptr =>
    dsimp only [SharedMem.handleCastReq, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
      Specr.ITree.pure, specTreeMemDualExec] at Hhandle
    dsimp only [basicMemH]
    have hstep := basicMem_expose_step T (GF := GF) shared ptr
    cases hprov : ptr.provenance with
    | none =>
      rw [hprov] at hstep
      iintro Hφ Hi
      ihave Hup := hstep $$ Hi
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨Hi', _⟩
      imodintro
      iexists (.ok ()), { shared with intptrcast := shared.intptrcast.expose ptr }
      isplit; · ipureintro; exact Hhandle
      iframe Hi' Hφ
    | some p =>
      rw [hprov] at hstep
      iintro Hk Hi
      ihave Hup := hstep $$ Hi
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨Hi', Hexp⟩
      imodintro
      iexists (.ok ()), { shared with intptrcast := shared.intptrcast.expose ptr }
      isplit; · ipureintro; exact Hhandle
      isplitl [Hi']; · iexact Hi'
      iapply Hk $$ Hexp
  | int2ptr addr =>
    unfold SharedMem.handleCastReq IntPtrCast.int2ptr at Hhandle
    simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, Pure.pure,
      ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind, Functor.map, Function.comp,
      predictOptProv, specTreeMemDualExec] at Hhandle
    dsimp only [basicMemH]
    iintro Hdisj Hi
    icases Hdisj with (Hnone | ⟨%p, #Hexp, Hk⟩)
    · imodintro
      iexists (.ok { addr := addr, provenance := none }), shared
      isplit; · ipureintro; exact Hhandle ⟨none, rfl⟩
      iframe Hi Hnone
    · ihave %hcont := basicMem_exposed_lookup T shared p $$ Hi Hexp
      imodintro
      iexists (.ok { addr := addr, provenance := some p }), shared
      isplit; · ipureintro; exact Hhandle ⟨some p, hcont⟩
      isplitl [Hi]; · iexact Hi
      iapply Hk $$ Hexp

/-- `SEHandlerAdequate` linking `raceMemH T` to `raceMemCastEH (BasicMem T)` with state
invariant `basicMemInterp T`, covering all 17 memory, split-step race, and cast requests. -/
instance raceMemCastEH_adequate (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    SEHandlerAdequate (raceMemH T (hlc := hlc) (GF := GF)) (raceMemCastEH (BasicMem T)) where
  inv sh := basicMemInterp T sh
  adequate := by
    intro q shared C Φ₁ Φ₂ Hhandle
    dsimp only [raceMemCastEH] at Hhandle
    cases q with
    | inl rq =>
      dsimp only at Hhandle
      cases rq with
      | beginNaStore ptr bytes align =>
        dsimp only [raceMemH]
        iintro Hs Hi
        ihave Hup := raceMem_beginNaStore_spec_step T shared ptr bytes align (fun tokOpt => Φ₁ (.ok tokOpt)) $$ Hi Hs
        imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
          with ⟨%tokOpt, %mem', %hstore, Hi', Hφ⟩
        rw [handleRaceMemReq_beginNaStore_ret shared ptr bytes align hstore] at Hhandle
        dsimp only [specTreeMemDualExec] at Hhandle
        imodintro
        iexists (.ok tokOpt), { shared with mem := mem' }
        isplit; · ipureintro; exact Hhandle
        iframe Hi' Hφ
      | beginNaStoreUnwrap ptr bytes align =>
        dsimp only [raceMemH]
        iintro Hs Hi
        ihave Hup := raceMem_beginNaStore_spec_step T shared ptr bytes align (fun tokOpt => Φ₁ (.ok tokOpt)) $$ Hi Hs
        imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
          with ⟨%tokOpt, %mem', %hstore, Hi', Hφ⟩
        rw [handleRaceMemReq_beginNaStoreUnwrap_ret shared ptr bytes align hstore] at Hhandle
        dsimp only [specTreeMemDualExec] at Hhandle
        imodintro
        iexists (.ok tokOpt), { shared with mem := mem' }
        isplit; · ipureintro; exact Hhandle
        iframe Hi' Hφ
      | beginNaLoad ptr len align =>
        dsimp only [raceMemH, raceMem_beginNaLoad_spec]
        iintro ⟨%hal, Hdisj⟩ Hi
        icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %⟨hprov, hoff, hlen⟩, #Hinfo, Hslice, Hk⟩)
        · rw [handleRaceMemReq_beginNaLoad_ret shared ptr len align
              (basicMem_beginNaLoad_zero T shared ptr len align hal hz)] at Hhandle
          dsimp only [specTreeMemDualExec] at Hhandle
          imodintro
          iexists (.ok ([], none)), shared
          isplit; · ipureintro; exact Hhandle
          iframe Hi Hφ
        · have hne := size_ne_nil_of_isZero_false hnz hlen
          ihave Hup := basicMem_beginNaLoad_step T shared ptr len align id kind ba asz aal off dq bs
            hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
          imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
            with ⟨%hload, Hi', Htok⟩
          rw [handleRaceMemReq_beginNaLoad_ret shared ptr len align hload] at Hhandle
          dsimp only [specTreeMemDualExec] at Hhandle
          imodintro
          iexists (.ok (bs, some shared.mem.next_access_id)), _
          isplit; · ipureintro; exact Hhandle
          isplitl [Hi']; · iexact Hi'
          iapply Hk $$ %shared.mem.next_access_id Htok
      | endAccess tok =>
        dsimp only [raceMemH]
        iintro ⟨%e, Htok, Hk⟩ Hi
        ihave Hup := basicMem_endAccess_step T shared tok e $$ Hi Htok
        imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
          with ⟨%mem', %hend, Hi', Hslice⟩
        rw [handleRaceMemReq_endAccess_ret shared tok hend] at Hhandle
        dsimp only [specTreeMemDualExec] at Hhandle
        imodintro
        iexists (.ok ()), { shared with mem := mem' }
        isplit; · ipureintro; exact Hhandle
        isplitl [Hi']; · iexact Hi'
        iapply Hk $$ Hslice
      | base mq =>
        exact basicMem_adequate_memReq T mq shared C Φ₁ Φ₂ Hhandle
    | inr cq =>
      exact basicMem_adequate_castReq T cq shared C Φ₁ Φ₂ Hhandle

end Adequacy

/-! ## 5. Split-Step Non-Atomic Translation (`wpi_expandNonAtomic`) -/

section ExpandNonAtomic

/-- Body shared by non-atomic `store` and `storeUnwrap` split-step expansion. -/
private def expandNaStoreBody {M : Type} [inst : Memory M] {GE : ITree.Effect.{0}}
    [raceMemCastE M -< GE]
    (yield : ITree.ITree GE Unit)
    (beginTree : ITree.ITree GE (Except TerminationInfo (Option AccessId))) :
    ITree.ITree GE (Except TerminationInfo Unit) :=
  beginTree >>= fun
    | .error info => pure (.error info)
    | .ok none => pure (.ok ())
    | .ok (some tok) =>
      yield >>= fun () =>
        (raceMemCastE M).trigger (.inl (.endAccess tok))

/-- Single-event split-step expansion turning non-atomic `store`/`storeUnwrap`/`load` in
`memCastE M` into `beginNa* → yield → endAccess` in any target stack `GE` containing
`raceMemCastE M` (matching `tcb`'s `MiniRust.expandNonAtomic`). -/
def expandNonAtomicEvent {M : Type} [inst : Memory M] {GE : ITree.Effect.{0}}
    [raceMemCastE M -< GE]
    (yield : ITree.ITree GE Unit) :
    (q : (memCastE M).I) → ITree.ITree GE ((memCastE M).O q)
  | .inl (.store ptr bytes align .None) =>
    expandNaStoreBody (M := M) yield ((raceMemCastE M).trigger (.inl (.beginNaStore ptr bytes align)))
  | .inl (.storeUnwrap ptr bytes align .None) =>
    expandNaStoreBody (M := M) yield ((raceMemCastE M).trigger (.inl (.beginNaStoreUnwrap ptr bytes align)))
  | .inl (.load ptr len align .None) =>
    (raceMemCastE M).trigger (.inl (.beginNaLoad ptr len align)) >>= fun
      | .error info => pure (.error info)
      | .ok (bytes, none) => pure (.ok bytes)
      | .ok (bytes, some tok) =>
        yield >>= fun () =>
          (raceMemCastE M).trigger (.inl (.endAccess tok)) >>= fun
            | .error info => pure (.error info)
            | .ok () => pure (.ok bytes)
  | .inl mq =>
    (raceMemCastE M).trigger (.inl (.base mq))
  | .inr cq =>
    (raceMemCastE M).trigger (.inr cq)

/-- Sum-effect expansion preserving `E_other` via `E_other.trigger` and expanding
`memCastE M` via `expandNonAtomicEvent yield`. -/
def expandNonAtomicSum {M : Type} [inst : Memory M]
    {E_other GE : ITree.Effect.{0}}
    [E_other -< GE] [raceMemCastE M -< GE]
    (yield : ITree.ITree GE Unit) :
    (i : (E_other ⊕ₑ memCastE M).I) → ITree.ITree GE ((E_other ⊕ₑ memCastE M).O i)
  | .inl i => E_other.trigger i
  | .inr i => expandNonAtomicEvent yield i

private theorem wpi_expandNaStore_aux {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    {GE : ITree.Effect.{0}} {R : Type}
    [raceMemCastE (BasicMem T) -< GE]
    {H2 : IrisITree.IHandler (IProp GF) GE}
    [InH (raceMemH T (hlc := hlc) (GF := GF)) H2]
    (yield : ITree.ITree GE Unit)
    (hyield : ∀ (Φy : Unit → IProp GF), Φy () -∗ WPi yield @> H2; ⊤ {{ Φy }})
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (beginTree : ITree.ITree GE (Except TerminationInfo (Option AccessId)))
    (hbegin : ∀ (kb : Except TerminationInfo (Option AccessId) → ITree.ITree GE R)
      (Me : CoPset) (Ψ : R → IProp GF),
      (|={⊤, ∅}=> raceMem_beginNaStore_spec T ptr bytes align
        (fun tokOpt => WPi (kb (.ok tokOpt)) @> H2; ∅, Me {{ Ψ }})) -∗
      WPi (beginTree >>= kb) @> H2; ⊤, Me {{ Ψ }})
    (k : Except TerminationInfo Unit → ITree.ITree GE R)
    (Me : CoPset) (Ψ : R → IProp GF) :
    (|={∅, ⊤}=> basicMem_store_spec T ptr bytes align
      (fun () => iprop(|={⊤, ∅}=> WPi (k (.ok ())) @> H2; ∅, Me {{ Ψ }}))) -∗
    WPi (expandNaStoreBody (M := BasicMem T) yield beginTree >>= k) @> H2; ∅, Me {{ Ψ }} := by
  iintro >Hspec
  unfold expandNaStoreBody
  rw [LawfulMonad.bind_assoc]
  iapply hbegin
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  unfold basicMem_store_spec raceMem_beginNaStore_spec
  icases Hspec with ⟨%hal, Hdisj⟩
  isplitr; · ipureintro; exact hal
  icases Hdisj with (⟨%hnil, Hcont⟩ | ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %hp, #Hi, Hsl, Hcont⟩)
  · ileft; isplitr; · ipureintro; exact hnil
    dsimp only
    rw [LawfulMonad.pure_bind]
    imod Hclose with _
    imod Hcont
    iexact Hcont
  · iright; isplitr; · ipureintro; exact hne
    iexists id, kind, ba, asz, aal, off, obs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hsl]; · iexact Hsl
    iintro %tok Htok
    dsimp only
    imod Hclose with _
    rw [LawfulMonad.bind_assoc]
    iapply wpi_bind
    iapply hyield
    iapply (wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF)))
    iapply fupd_mask_intro (by simp)
    iintro Hclose2
    dsimp only [raceMemH]
    iexists ⟨id, off, .own 1, bytes, .Store⟩
    isplitl [Htok]; · iexact Htok
    iintro Hsl'
    imod Hclose2 with _
    ihave Hk := Hcont $$ Hsl'
    imod Hk
    iexact Hk

/-- Single-event `wpi_translation` step for `expandNonAtomicEvent yield`: justifies translating
any `memCastE (BasicMem T)` event under `basicMemH T` into `raceMemCastE (BasicMem T)` + `yield`
under `H2`. -/
theorem wpi_expandNonAtomicEvent {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    {GE : ITree.Effect.{0}} {R : Type}
    [raceMemCastE (BasicMem T) -< GE]
    {H2 : IrisITree.IHandler (IProp GF) GE}
    [InH (raceMemH T (hlc := hlc) (GF := GF)) H2]
    (yield : ITree.ITree GE Unit)
    (hyield : ∀ (Φy : Unit → IProp GF), Φy () -∗ WPi yield @> H2; ⊤ {{ Φy }})
    (i : (memCastE (BasicMem T)).I)
    (k : (memCastE (BasicMem T)).O i → ITree.ITree GE R)
    (Me : CoPset) (Ψ : R → IProp GF) :
    (basicMemH T (hlc := hlc) (GF := GF)).ihandle i
      (fun a => WPi (k a) @> H2; ∅, Me {{ Ψ }})
      (fun a => WPi (k a) @> H2; ∅, Me {{ _v, False }}) -∗
    WPi (expandNonAtomicEvent yield i >>= k) @> H2; ∅, Me {{ Ψ }} := by
  have hBase : ∀ (mq : MemReq (BasicProvenance Unit) Unit)
      (k' : (memCastE (BasicMem T)).O (.inl mq) → ITree.ITree GE R),
      (basicMemH T (hlc := hlc) (GF := GF)).ihandle (.inl mq)
        (fun a => WPi (k' a) @> H2; ∅, Me {{ Ψ }})
        (fun a => WPi (k' a) @> H2; ∅, Me {{ _v, False }}) -∗
      WPi ((raceMemCastE (BasicMem T)).trigger (.inl (.base mq)) >>= k') @> H2; ∅, Me {{ Ψ }} := by
    intro mq k'
    iintro Hh
    iapply (wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF)))
    imodintro
    dsimp only [raceMemH]
    iexact Hh
  cases i with
  | inl mq =>
    cases mq with
    | store ptr bytes align atomicity =>
      cases atomicity with
      | Atomic => exact hBase (.store ptr bytes align .Atomic) k
      | None =>
        dsimp only [basicMemH, expandNonAtomicEvent]
        exact wpi_expandNaStore_aux yield hyield ptr bytes align
          ((raceMemCastE (BasicMem T)).trigger (.inl (.beginNaStore ptr bytes align)))
          (fun kb Me' Ψ' => wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF))
            (.inl (.beginNaStore ptr bytes align)) kb Ψ')
          k Me Ψ
    | storeUnwrap ptr bytes align atomicity =>
      cases atomicity with
      | Atomic => exact hBase (.storeUnwrap ptr bytes align .Atomic) k
      | None =>
        dsimp only [basicMemH, expandNonAtomicEvent]
        exact wpi_expandNaStore_aux yield hyield ptr bytes align
          ((raceMemCastE (BasicMem T)).trigger (.inl (.beginNaStoreUnwrap ptr bytes align)))
          (fun kb Me' Ψ' => wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF))
            (.inl (.beginNaStoreUnwrap ptr bytes align)) kb Ψ')
          k Me Ψ
    | load ptr len align atomicity =>
      cases atomicity with
      | Atomic => exact hBase (.load ptr len align .Atomic) k
      | None =>
        dsimp only [basicMemH, expandNonAtomicEvent]
        iintro >Hspec
        rw [LawfulMonad.bind_assoc]
        iapply (wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF)))
        iapply fupd_mask_intro (by simp)
        iintro Hclose
        dsimp only [raceMemH, raceMem_beginNaLoad_spec]
        unfold basicMem_load_spec
        icases Hspec with ⟨%hal, Hdisj⟩
        isplitr; · ipureintro; exact hal
        icases Hdisj with (⟨%hz, Hcont⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %hp, #Hi, Hsl, Hcont⟩)
        · ileft; isplitr; · ipureintro; exact hz
          rw [LawfulMonad.pure_bind]
          imod Hclose with _
          imod Hcont
          iexact Hcont
        · iright; isplitr; · ipureintro; exact hnz
          iexists id, kind, ba, asz, aal, off, dq, bs
          isplitr; · ipureintro; exact hp
          isplitr; · iexact Hi
          isplitl [Hsl]; · iexact Hsl
          iintro %tok Htok
          imod Hclose with _
          rw [LawfulMonad.bind_assoc]
          iapply wpi_bind
          iapply hyield
          rw [LawfulMonad.bind_assoc]
          iapply (wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF)))
          iapply fupd_mask_intro (by simp)
          iintro Hclose2
          dsimp only [raceMemH]
          iexists ⟨id, off, dq, bs, .Load⟩
          isplitl [Htok]; · iexact Htok
          iintro Hsl'
          rw [LawfulMonad.pure_bind]
          imod Hclose2 with _
          ihave Hk := Hcont $$ Hsl'
          imod Hk
          iexact Hk
    | allocate kind size align => exact hBase (.allocate kind size align) k
    | deallocate ptr kind size align => exact hBase (.deallocate ptr kind size align) k
    | atomicRmw ptr len align f => exact hBase (.atomicRmw ptr len align f) k
    | isDereferenceable ptr len => exact hBase (.isDereferenceable ptr len) k
    | dereferenceable ptr len => exact hBase (.dereferenceable ptr len) k
    | retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup =>
      exact hBase (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup) k
    | endCall fe => exact hBase (.endCall fe) k
    | leakCheck => exact hBase .leakCheck k
  | inr cq =>
    iintro Hh
    dsimp only [expandNonAtomicEvent]
    iapply (wpi_trigger_bind (H' := raceMemH T (hlc := hlc) (GF := GF)))
    imodintro
    dsimp only [raceMemH]
    iexact Hh

/-- Split-step non-atomic expansion over pure `memCastE (BasicMem T)` trees via
`IrisITree.wpi_translation`. -/
theorem wpi_expandNonAtomic_mem {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    {GE : ITree.Effect.{0}} {R : Type}
    [raceMemCastE (BasicMem T) -< GE]
    {H2 : IrisITree.IHandler (IProp GF) GE}
    [InH (raceMemH T (hlc := hlc) (GF := GF)) H2]
    (yield : ITree.ITree GE Unit)
    (hyield : ∀ (Φy : Unit → IProp GF), Φy () -∗ WPi yield @> H2; ⊤ {{ Φy }})
    (Ms Me : CoPset)
    (t : ITree.ITree (memCastE (BasicMem T)) R) (Φ : R → IProp GF) :
    WPi t @> basicMemH T (hlc := hlc) (GF := GF); Ms, Me {{ Φ }} -∗
    WPi (ITree.ITree.interp (expandNonAtomicEvent yield) t) @> H2; Ms, Me {{ Φ }} := by
  iintro Hwp
  iapply IrisITree.wpi_translation $$ Hwp
  iintro !> %i %k %Ψ Hh
  iapply (wpi_expandNonAtomicEvent yield hyield i
    (fun a => ITree.ITree.interp (expandNonAtomicEvent yield) (k a)) Me Ψ) $$ Hh

/-- General split-step non-atomic expansion over `E_other ⊕ₑ memCastE (BasicMem T)` allowing
an arbitrary companion translation `f_other` on `E_other` (e.g., embedding `ConcReq` into
`RaceConcReq.base`). -/
theorem wpi_expandNonAtomic_with {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    {E_other GE : ITree.Effect.{0}} {R : Type}
    [raceMemCastE (BasicMem T) -< GE]
    {H_other : IrisITree.IHandler (IProp GF) E_other}
    {H2 : IrisITree.IHandler (IProp GF) GE}
    [InH (raceMemH T (hlc := hlc) (GF := GF)) H2]
    (f_other : (i : E_other.I) → ITree.ITree GE (E_other.O i))
    (yield : ITree.ITree GE Unit)
    (hyield : ∀ (Φy : Unit → IProp GF), Φy () -∗ WPi yield @> H2; ⊤ {{ Φy }})
    (Ms Me : CoPset)
    (t : ITree.ITree (E_other ⊕ₑ memCastE (BasicMem T)) R) (Φ : R → IProp GF) :
    let f : (i : (E_other ⊕ₑ memCastE (BasicMem T)).I) →
        ITree.ITree GE ((E_other ⊕ₑ memCastE (BasicMem T)).O i) :=
      fun | .inl i => f_other i | .inr i => expandNonAtomicEvent yield i
    WPi t @> (H_other ⊕ₕ basicMemH T (hlc := hlc) (GF := GF)); Ms, Me {{ Φ }} -∗
    □ (∀ (i : E_other.I) (k : E_other.O i → ITree.ITree GE R) (Ψ : R → IProp GF),
      H_other.ihandle i
        (fun a => WPi (k a) @> H2; ∅, Me {{ Ψ }})
        (fun a => WPi (k a) @> H2; ∅, Me {{ _v, False }}) -∗
      WPi (f_other i >>= k) @> H2; ∅, Me {{ Ψ }}) -∗
    WPi (ITree.ITree.interp f t) @> H2; Ms, Me {{ Φ }} := by
  intro f
  iintro Hwp #Hother
  iapply IrisITree.wpi_translation $$ Hwp
  iintro !> %i %k %Ψ Hh
  cases i with
  | inl i_other =>
    dsimp only [f, sumH]
    iapply Hother $$ Hh
  | inr i_mem =>
    dsimp only [f, sumH]
    iapply (wpi_expandNonAtomicEvent yield hyield i_mem
      (fun a => ITree.ITree.interp f (k a)) Me Ψ) $$ Hh

/-- Split-step non-atomic expansion (`wpi_expandNonAtomic`) over `E_other ⊕ₑ memCastE (BasicMem T)`
via `IrisITree.wpi_translation`, preserving `E_other` directly via `[E_other -< GE]` and
`[InH H_other H2]`. -/
theorem wpi_expandNonAtomic {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    {E_other GE : ITree.Effect.{0}} {R : Type}
    [E_other -< GE] [raceMemCastE (BasicMem T) -< GE]
    {H_other : IrisITree.IHandler (IProp GF) E_other}
    {H2 : IrisITree.IHandler (IProp GF) GE}
    [InH H_other H2] [InH (raceMemH T (hlc := hlc) (GF := GF)) H2]
    (yield : ITree.ITree GE Unit)
    (hyield : ∀ (Φy : Unit → IProp GF), Φy () -∗ WPi yield @> H2; ⊤ {{ Φy }})
    (Ms Me : CoPset)
    (t : ITree.ITree (E_other ⊕ₑ memCastE (BasicMem T)) R) (Φ : R → IProp GF) :
    WPi t @> (H_other ⊕ₕ basicMemH T (hlc := hlc) (GF := GF)); Ms, Me {{ Φ }} -∗
    WPi (ITree.ITree.interp (expandNonAtomicSum yield) t) @> H2; Ms, Me {{ Φ }} := by
  have heq : (expandNonAtomicSum (M := BasicMem T) (E_other := E_other) yield) =
      (fun | .inl i => E_other.trigger i | .inr i => expandNonAtomicEvent yield i) := by
    funext x; cases x <;> rfl
  rw [heq]
  iintro Hwp
  iapply (wpi_expandNonAtomic_with (fun i => E_other.trigger i) yield hyield Ms Me t Φ) $$ Hwp
  iintro !> %i %k %Ψ Hh
  iapply (wpi_trigger_bind (H' := H_other))
  imodintro
  iexact Hh

/-- `ITree.interp` distributes over `E₁.trigger q >>= k` in one step. -/
theorem itree_interp_trigger_bind {E₁ E₂ GE : ITree.Effect.{0}} [E₁ -< E₂] {A : Type}
    (f : (i : E₂.I) → ITree.ITree GE (E₂.O i))
    (q : E₁.I) (k : E₁.O q → ITree.ITree E₂ A) :
    ITree.ITree.interp f (E₁.trigger q >>= k) =
      ITree.ITree.interp f (E₁.trigger q) >>= fun r => ITree.ITree.interp f (k r) := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, ITree.interp_vis, ITree.interp_pure,
    LawfulMonad.pure_bind, LawfulMonad.bind_assoc]

/-- Equational bridge showing `ITree.interp` with `expandNonAtomicEvent` expands
`triggerMemCast (.inl (.store ptr bytes align .None))` into `beginNaStore → yield → endAccess`
using `triggerRaceMemCast`. -/
theorem interp_triggerMemCast_naStore {M : Type} [inst : Memory M]
    {E₁ GE : ITree.Effect.{0}} [termE -< E₁] [memCastE M -< E₁]
    [termE -< GE] [raceMemCastE M -< GE]
    (f : (i : E₁.I) → ITree.ITree GE (E₁.O i))
    (yield : ITree.ITree GE Unit)
    (hterm : ∀ (info : TerminationInfo) {α : Type},
      ITree.ITree.interp f (TermE.term info : ITree.ITree E₁ α) = TermE.term info)
    (hmem : ∀ (q : (memCastE M).I),
      ITree.ITree.interp f ((memCastE M).trigger q : ITree.ITree E₁ ((memCastE M).O q)) =
        expandNonAtomicEvent yield q)
    (ptr : ThinPointer inst.Provenance)
    (bytes : SpecList (AbstractByte inst.Provenance)) (align : Align) :
    ITree.ITree.interp f (triggerMemCast (M := M) (.inl (.store ptr bytes align .None))) =
      (triggerRaceMemCast (M := M) (.inl (.beginNaStore ptr bytes align)) >>= fun
        | none => pure ()
        | some tok => yield >>= fun () => triggerRaceMemCast (M := M) (.inl (.endAccess tok))) := by
  unfold triggerMemCast triggerRaceMemCast
  rw [itree_interp_trigger_bind, hmem]
  dsimp only [expandNonAtomicEvent, expandNaStoreBody]
  simp only [LawfulMonad.bind_assoc]
  congr 1; funext res
  cases res with
  | error info =>
    simp only [LawfulMonad.pure_bind, unwrapMemCast, unwrapRaceMemCast, hterm, TermE.term_bind]
  | ok tokOpt =>
    cases tokOpt with
    | none =>
      simp only [LawfulMonad.pure_bind, unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
    | some tok =>
      simp only [LawfulMonad.pure_bind, LawfulMonad.bind_assoc, unwrapRaceMemCast]
      congr 1; funext u; cases u
      congr 1; funext res2
      cases res2 with
      | ok u2 => cases u2; simp only [unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
      | error info => simp only [unwrapMemCast, unwrapRaceMemCast, hterm]

/-- Equational bridge for `triggerMemCast (.inl (.storeUnwrap ptr bytes align .None))`. -/
theorem interp_triggerMemCast_naStoreUnwrap {M : Type} [inst : Memory M]
    {E₁ GE : ITree.Effect.{0}} [termE -< E₁] [memCastE M -< E₁]
    [termE -< GE] [raceMemCastE M -< GE]
    (f : (i : E₁.I) → ITree.ITree GE (E₁.O i))
    (yield : ITree.ITree GE Unit)
    (hterm : ∀ (info : TerminationInfo) {α : Type},
      ITree.ITree.interp f (TermE.term info : ITree.ITree E₁ α) = TermE.term info)
    (hmem : ∀ (q : (memCastE M).I),
      ITree.ITree.interp f ((memCastE M).trigger q : ITree.ITree E₁ ((memCastE M).O q)) =
        expandNonAtomicEvent yield q)
    (ptr : ThinPointer inst.Provenance)
    (bytes : SpecList (AbstractByte inst.Provenance)) (align : Align) :
    ITree.ITree.interp f (triggerMemCast (M := M) (.inl (.storeUnwrap ptr bytes align .None))) =
      (triggerRaceMemCast (M := M) (.inl (.beginNaStoreUnwrap ptr bytes align)) >>= fun
        | none => pure ()
        | some tok => yield >>= fun () => triggerRaceMemCast (M := M) (.inl (.endAccess tok))) := by
  unfold triggerMemCast triggerRaceMemCast
  rw [itree_interp_trigger_bind, hmem]
  dsimp only [expandNonAtomicEvent, expandNaStoreBody]
  simp only [LawfulMonad.bind_assoc]
  congr 1; funext res
  cases res with
  | error info =>
    simp only [LawfulMonad.pure_bind, unwrapMemCast, unwrapRaceMemCast, hterm, TermE.term_bind]
  | ok tokOpt =>
    cases tokOpt with
    | none =>
      simp only [LawfulMonad.pure_bind, unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
    | some tok =>
      simp only [LawfulMonad.pure_bind, LawfulMonad.bind_assoc, unwrapRaceMemCast]
      congr 1; funext u; cases u
      congr 1; funext res2
      cases res2 with
      | ok u2 => cases u2; simp only [unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
      | error info => simp only [unwrapMemCast, unwrapRaceMemCast, hterm]

/-- Equational bridge for `triggerMemCast (.inl (.load ptr len align .None))`. -/
theorem interp_triggerMemCast_naLoad {M : Type} [inst : Memory M]
    {E₁ GE : ITree.Effect.{0}} [termE -< E₁] [memCastE M -< E₁]
    [termE -< GE] [raceMemCastE M -< GE]
    (f : (i : E₁.I) → ITree.ITree GE (E₁.O i))
    (yield : ITree.ITree GE Unit)
    (hterm : ∀ (info : TerminationInfo) {α : Type},
      ITree.ITree.interp f (TermE.term info : ITree.ITree E₁ α) = TermE.term info)
    (hmem : ∀ (q : (memCastE M).I),
      ITree.ITree.interp f ((memCastE M).trigger q : ITree.ITree E₁ ((memCastE M).O q)) =
        expandNonAtomicEvent yield q)
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    ITree.ITree.interp f (triggerMemCast (M := M) (.inl (.load ptr len align .None))) =
      (triggerRaceMemCast (M := M) (.inl (.beginNaLoad ptr len align)) >>= fun (bytes, tokOpt) =>
        match tokOpt with
        | none => pure bytes
        | some tok =>
          yield >>= fun () =>
            triggerRaceMemCast (M := M) (.inl (.endAccess tok)) >>= fun () =>
              pure bytes) := by
  unfold triggerMemCast triggerRaceMemCast
  rw [itree_interp_trigger_bind, hmem]
  dsimp only [expandNonAtomicEvent]
  simp only [LawfulMonad.bind_assoc]
  congr 1; funext res
  cases res with
  | error info =>
    simp only [LawfulMonad.pure_bind, unwrapMemCast, unwrapRaceMemCast, hterm, TermE.term_bind]
  | ok pair =>
    rcases pair with ⟨bytes, tokOpt⟩
    cases tokOpt with
    | none =>
      simp only [LawfulMonad.pure_bind, unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
    | some tok =>
      simp only [LawfulMonad.pure_bind, LawfulMonad.bind_assoc, unwrapRaceMemCast]
      congr 1; funext u; cases u
      congr 1; funext res2
      cases res2 with
      | ok u2 => cases u2; simp only [LawfulMonad.pure_bind, unwrapMemCast, ITree.interp_pure]
      | error info => simp only [LawfulMonad.pure_bind, unwrapMemCast, hterm, TermE.term_bind]

/-- Equational bridge for non-split `MemReq` operations (`expandNonAtomicEvent` maps `.inl mq` to `.base mq`). -/
theorem interp_triggerMemCast_base {M : Type} [inst : Memory M]
    {E₁ GE : ITree.Effect.{0}} [termE -< E₁] [memCastE M -< E₁]
    [termE -< GE] [raceMemCastE M -< GE]
    (f : (i : E₁.I) → ITree.ITree GE (E₁.O i))
    (yield : ITree.ITree GE Unit)
    (hterm : ∀ (info : TerminationInfo) {α : Type},
      ITree.ITree.interp f (TermE.term info : ITree.ITree E₁ α) = TermE.term info)
    (hmem : ∀ (q : (memCastE M).I),
      ITree.ITree.interp f ((memCastE M).trigger q : ITree.ITree E₁ ((memCastE M).O q)) =
        expandNonAtomicEvent yield q)
    (mq : MemReq inst.Provenance inst.FrameExtra)
    (hbase : expandNonAtomicEvent yield (.inl mq) = (raceMemCastE M).trigger (.inl (.base mq))) :
    ITree.ITree.interp f (triggerMemCast (M := M) (.inl mq)) =
      triggerRaceMemCast (M := M) (.inl (.base mq)) := by
  unfold triggerMemCast triggerRaceMemCast
  rw [itree_interp_trigger_bind, hmem, hbase]
  congr 1; funext res
  cases res with
  | ok r => simp only [unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
  | error info => simp only [unwrapMemCast, unwrapRaceMemCast, hterm]

/-- Equational bridge for `CastReq` operations. -/
theorem interp_triggerMemCast_cast {M : Type} [inst : Memory M]
    {E₁ GE : ITree.Effect.{0}} [termE -< E₁] [memCastE M -< E₁]
    [termE -< GE] [raceMemCastE M -< GE]
    (f : (i : E₁.I) → ITree.ITree GE (E₁.O i))
    (yield : ITree.ITree GE Unit)
    (hterm : ∀ (info : TerminationInfo) {α : Type},
      ITree.ITree.interp f (TermE.term info : ITree.ITree E₁ α) = TermE.term info)
    (hmem : ∀ (q : (memCastE M).I),
      ITree.ITree.interp f ((memCastE M).trigger q : ITree.ITree E₁ ((memCastE M).O q)) =
        expandNonAtomicEvent yield q)
    (cq : CastReq inst.Provenance) :
    ITree.ITree.interp f (triggerMemCast (M := M) (.inr cq)) =
      triggerRaceMemCast (M := M) (.inr cq) := by
  unfold triggerMemCast triggerRaceMemCast
  rw [itree_interp_trigger_bind, hmem]
  dsimp only [expandNonAtomicEvent]
  congr 1; funext res
  cases res with
  | ok r => simp only [unwrapMemCast, unwrapRaceMemCast, ITree.interp_pure]
  | error info => simp only [unwrapMemCast, unwrapRaceMemCast, hterm]

end ExpandNonAtomic

/-! ## 6. High-Level Mask-Polymorphic `WPi` Rules (`wpi_mem_*`, `wpi_cast_*`, `wpi_raceMem_*`) -/

section MemWpiRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF]
  {E : ITree.Effect.{0}} {H : IrisITree.IHandler (IProp GF) E}
  [termE -< E] [memCastE (BasicMem T) -< E]
  [InH (basicMemH T (hlc := hlc) (GF := GF)) H]

theorem wpi_triggerMemCast (Ms Me : CoPset)
    (q : (memCastE (BasicMem T)).I)
    (Φ : (MemCastSig (BasicMem T)).Resp q → IProp GF) :
    (|={Ms, ∅}=> (basicMemH T (hlc := hlc) (GF := GF)).ihandle q
      (fun a => WPi (unwrapMemCast (M := BasicMem T) q a) @> H; ∅, Me {{ Φ }})
      (fun a => WPi (unwrapMemCast (M := BasicMem T) q a) @> H; ∅, Me {{ _v, False }})) -∗
    WPi (triggerMemCast (M := BasicMem T) q) @> H; Ms, Me {{ Φ }} :=
  wpi_trigger_bind (basicMemH T (hlc := hlc) (GF := GF)) q (unwrapMemCast (M := BasicMem T) q) Φ

theorem wpi_mem_allocate (Ms Me : CoPset)
    (kind : AllocationKind) (size : Size) (align : Align)
    (hsz : Target.validSize T size = true)
    (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    (∀ (id : AllocId) (addr : Address),
      ⌜0 < addr ∧ align.isAligned addr = true ∧
        SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
      alloc_info (T := T) id kind addr size align -∗
      alloc_alive (T := T) id kind size (.own 1) -∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) ={Ms, Me}=∗
      Φ { addr := addr, provenance := some (id, ()) }) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.allocate kind size align))) @> H; Ms, Me {{ Φ }} := by
  iintro Hk
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.allocate kind size align)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  isplitr; · ipureintro; exact hsz
  iexists []
  isplitr; · simp only [bigSepL, Iris.Algebra.bigOpL]; itrivial
  iintro %id %addr %hb Hinfo Halive Hslice
  iapply wpi_pure_fupd
  imod Hclose with _
  iapply Hk $$ %id %addr %hb.2 Hinfo Halive Hslice

theorem wpi_mem_allocate_fresh (Ms Me : CoPset)
    (kind : AllocationKind) (size : Size) (align : Align)
    (hsz : Target.validSize T size = true)
    (ids : List AllocId)
    (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') -∗
    (∀ (id : AllocId) (addr : Address),
      ⌜id ∉ ids ∧ 0 < addr ∧ align.isAligned addr = true ∧
        SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
      alloc_info (T := T) id kind addr size align -∗
      alloc_alive (T := T) id kind size (.own 1) -∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) ={Ms, Me}=∗
      Φ { addr := addr, provenance := some (id, ()) }) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.allocate kind size align))) @> H; Ms, Me {{ Φ }} := by
  iintro Hinfos Hk
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.allocate kind size align)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  isplitr; · ipureintro; exact hsz
  iexists ids
  isplitl [Hinfos]; · iexact Hinfos
  iintro %id %addr %hb Hinfo Halive Hslice
  iapply wpi_pure_fupd
  imod Hclose with _
  iapply Hk $$ %id %addr %hb Hinfo Halive Hslice

theorem wpi_mem_deallocate (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (kind : AllocationKind) (size : Size) (align : Align)
    (id : AllocId) (bs : List ByteVal)
    (hprov : ptr.provenance = some (id, ())) (hbs : bs.length = size.bytesNat)
    (Φ : Unit → IProp GF) :
    alloc_info (T := T) id kind ptr.addr size align -∗
    alloc_alive (T := T) id kind size (.own 1) -∗
    alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs -∗
    (|={Ms, Me}=> Φ ()) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.deallocate ptr kind size align))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Halive Hslice Hφ
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.deallocate ptr kind size align)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iexists id, bs
  isplitr; · ipureintro; exact ⟨hprov, hbs⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hslice]; · iexact Hslice
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_store_atomic (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) :
    basicMem_store_spec T ptr bytes align (fun () => iprop(|={Ms, Me}=> Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.store ptr bytes align .Atomic))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.store ptr bytes align .Atomic)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iapply basicMem_store_spec_mono $$ [Hclose] Hspec
  iintro %u Hφ; cases u
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_store_na (Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) :
    basicMem_store_spec T ptr bytes align (fun () => iprop(|={⊤, Me}=> Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.store ptr bytes align .None))) @> H; ⊤, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) ⊤ Me (.inl (.store ptr bytes align .None)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  imod Hclose with _
  imodintro
  iapply basicMem_store_spec_mono $$ [] Hspec
  iintro %u Hφ; cases u
  iapply fupd_mask_intro (by simp)
  iintro Hclose2
  iapply wpi_pure_fupd
  imod Hclose2 with _
  iexact Hφ

theorem wpi_mem_store (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (atomicity : Atomicity) (hmask : atomicity = .None → Ms = ⊤)
    (Φ : Unit → IProp GF) :
    basicMem_store_spec T ptr bytes align (fun () => iprop(|={Ms, Me}=> Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.store ptr bytes align atomicity))) @> H; Ms, Me {{ Φ }} := by
  cases atomicity with
  | Atomic => exact wpi_mem_store_atomic Ms Me ptr bytes align Φ
  | None =>
    cases hmask rfl
    exact wpi_mem_store_na Me ptr bytes align Φ

theorem wpi_mem_store_slice (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (atomicity : Atomicity) (hmask : atomicity = .None → Ms = ⊤)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (old_bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hne : bytes ≠ [])
    (hprov : ptr.provenance = some (id, ())) (hoff : off.bytes = ptr.addr - base_addr)
    (hlen : old_bs.length = bytes.length)
    (Φ : Unit → IProp GF) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
    alloc_slice_pts (T := T) id off (.own 1) old_bs -∗
    (alloc_slice_pts (T := T) id off (.own 1) bytes ={Ms, Me}=∗ Φ ()) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.store ptr bytes align atomicity))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Hsl Hk
  iapply (wpi_mem_store Ms Me ptr bytes align atomicity hmask Φ)
  unfold basicMem_store_spec
  isplitr; · ipureintro; exact hal
  iright; isplitr; · ipureintro; exact hne
  iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
  isplitr; · ipureintro; exact ⟨hprov, hoff, hlen⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iexact Hk

theorem wpi_mem_storeUnwrap_atomic (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) :
    basicMem_store_spec T ptr bytes align (fun () => iprop(|={Ms, Me}=> Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.storeUnwrap ptr bytes align .Atomic))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.storeUnwrap ptr bytes align .Atomic)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iapply basicMem_store_spec_mono $$ [Hclose] Hspec
  iintro %u Hφ; cases u
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_storeUnwrap_na (Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) :
    basicMem_store_spec T ptr bytes align (fun () => iprop(|={⊤, Me}=> Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.storeUnwrap ptr bytes align .None))) @> H; ⊤, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) ⊤ Me (.inl (.storeUnwrap ptr bytes align .None)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  imod Hclose with _
  imodintro
  iapply basicMem_store_spec_mono $$ [] Hspec
  iintro %u Hφ; cases u
  iapply fupd_mask_intro (by simp)
  iintro Hclose2
  iapply wpi_pure_fupd
  imod Hclose2 with _
  iexact Hφ

theorem wpi_mem_storeUnwrap (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (atomicity : Atomicity) (hmask : atomicity = .None → Ms = ⊤)
    (Φ : Unit → IProp GF) :
    basicMem_store_spec T ptr bytes align (fun () => iprop(|={Ms, Me}=> Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.storeUnwrap ptr bytes align atomicity))) @> H; Ms, Me {{ Φ }} := by
  cases atomicity with
  | Atomic => exact wpi_mem_storeUnwrap_atomic Ms Me ptr bytes align Φ
  | None =>
    cases hmask rfl
    exact wpi_mem_storeUnwrap_na Me ptr bytes align Φ

theorem wpi_mem_storeUnwrap_slice (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (atomicity : Atomicity) (hmask : atomicity = .None → Ms = ⊤)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (old_bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hne : bytes ≠ [])
    (hprov : ptr.provenance = some (id, ())) (hoff : off.bytes = ptr.addr - base_addr)
    (hlen : old_bs.length = bytes.length)
    (Φ : Unit → IProp GF) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
    alloc_slice_pts (T := T) id off (.own 1) old_bs -∗
    (alloc_slice_pts (T := T) id off (.own 1) bytes ={Ms, Me}=∗ Φ ()) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.storeUnwrap ptr bytes align atomicity))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Hsl Hk
  iapply (wpi_mem_storeUnwrap Ms Me ptr bytes align atomicity hmask Φ)
  unfold basicMem_store_spec
  isplitr; · ipureintro; exact hal
  iright; isplitr; · ipureintro; exact hne
  iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
  isplitr; · ipureintro; exact ⟨hprov, hoff, hlen⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iexact Hk

theorem wpi_mem_load_atomic (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    basicMem_load_spec T ptr len align (fun bs => iprop(|={Ms, Me}=> Φ bs)) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.load ptr len align .Atomic))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.load ptr len align .Atomic)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iapply basicMem_load_spec_mono $$ [Hclose] Hspec
  iintro %bs Hφ
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_load_na (Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    basicMem_load_spec T ptr len align (fun bs => iprop(|={⊤, Me}=> Φ bs)) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.load ptr len align .None))) @> H; ⊤, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) ⊤ Me (.inl (.load ptr len align .None)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  imod Hclose with _
  imodintro
  iapply basicMem_load_spec_mono $$ [] Hspec
  iintro %bs Hφ
  iapply fupd_mask_intro (by simp)
  iintro Hclose2
  iapply wpi_pure_fupd
  imod Hclose2 with _
  iexact Hφ

theorem wpi_mem_load (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (atomicity : Atomicity) (hmask : atomicity = .None → Ms = ⊤)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    basicMem_load_spec T ptr len align (fun bs => iprop(|={Ms, Me}=> Φ bs)) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.load ptr len align atomicity))) @> H; Ms, Me {{ Φ }} := by
  cases atomicity with
  | Atomic => exact wpi_mem_load_atomic Ms Me ptr len align Φ
  | None =>
    cases hmask rfl
    exact wpi_mem_load_na Me ptr len align Φ

theorem wpi_mem_load_slice (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (atomicity : Atomicity) (hmask : atomicity = .None → Ms = ⊤)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hnz : len.isZero = false)
    (hprov : ptr.provenance = some (id, ())) (hoff : off.bytes = ptr.addr - base_addr)
    (hlen : bs.length = len.bytesNat)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
    alloc_slice_pts (T := T) id off dq bs -∗
    (alloc_slice_pts (T := T) id off dq bs ={Ms, Me}=∗ Φ bs) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.load ptr len align atomicity))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Hsl Hk
  iapply (wpi_mem_load Ms Me ptr len align atomicity hmask Φ)
  unfold basicMem_load_spec
  isplitr; · ipureintro; exact hal
  iright; isplitr; · ipureintro; exact hnz
  iexists id, kind, base_addr, alloc_sz, alloc_al, off, dq, bs
  isplitr; · ipureintro; exact ⟨hprov, hoff, hlen⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iexact Hk

theorem wpi_mem_atomicRmw (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    basicMem_atomicRmw_spec T ptr len align f (fun bs => iprop(|={Ms, Me}=> Φ bs)) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.atomicRmw ptr len align f))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.atomicRmw ptr len align f)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iapply basicMem_atomicRmw_spec_mono $$ [Hclose] Hspec
  iintro %bs Hφ
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_atomicRmw_slice (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (old_bs : List ByteVal)
    (nextOpt : Option (SpecList (AbstractByte (BasicProvenance Unit))))
    (hal : align.isAligned ptr.addr = true) (hnz : len.isZero = false)
    (hprov : ptr.provenance = some (id, ())) (hoff : off.bytes = ptr.addr - base_addr)
    (hlen : old_bs.length = len.bytesNat)
    (hf : (f old_bs).run = .ret (.ok nextOpt))
    (hcond : match nextOpt with
      | none => True
      | some new_bs => dq = .own 1 ∧ new_bs.length = old_bs.length)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
    alloc_slice_pts (T := T) id off dq old_bs -∗
    (alloc_slice_pts (T := T) id off dq (nextOpt.getD old_bs) ={Ms, Me}=∗ Φ old_bs) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.atomicRmw ptr len align f))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Hsl Hk
  iapply (wpi_mem_atomicRmw Ms Me ptr len align f Φ)
  unfold basicMem_atomicRmw_spec
  isplitr; · ipureintro; exact ⟨hal, hnz⟩
  iexists id, kind, base_addr, alloc_sz, alloc_al, off, dq, old_bs, nextOpt
  isplitr; · ipureintro; cases nextOpt <;> exact ⟨hprov, hoff, hlen, hf, hcond⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iexact Hk

theorem wpi_mem_isDereferenceable (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (Φ : Bool → IProp GF) :
    ((⌜len.isZero = true⌝ ∗ |={Ms, Me}=> Φ true) ∨
     (⌜len.isZero = false ∧ ptr.provenance = none⌝ ∗ |={Ms, Me}=> Φ false) ∨
     (⌜len.isZero = false⌝ ∗
       ∃ id kind base_addr alloc_sz alloc_al,
         ⌜ptr.provenance = some (id, ())⌝ ∗
         alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
         ((∃ dq,
             ⌜0 ≤ ptr.addr - base_addr ∧ (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ ∗
             alloc_alive (T := T) id kind alloc_sz dq ∗
             (alloc_alive (T := T) id kind alloc_sz dq ={Ms, Me}=∗ Φ true)) ∨
          (∀ b : Bool,
             ⌜b = true → 0 ≤ ptr.addr - base_addr ∧ (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ -∗
             |={Ms, Me}=> Φ b)))) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.isDereferenceable ptr len))) @> H; Ms, Me {{ Φ }} := by
  iintro Hdisj
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.isDereferenceable ptr len)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnone, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %hprov, #Hinfo, Hcase⟩)
  · ileft; isplitr; · ipureintro; exact hz
    iapply wpi_pure_fupd; imod Hclose with _; iexact Hφ
  · iright; ileft; isplitr; · ipureintro; exact hnone
    iapply wpi_pure_fupd; imod Hclose with _; iexact Hφ
  · iright; iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hprov
    isplitr; · iexact Hinfo
    icases Hcase with (⟨%dq, %hb, Halive, Hk⟩ | Hpure)
    · ileft; iexists dq
      isplitr; · ipureintro; exact hb
      isplitl [Halive]; · iexact Halive
      iintro Halive'
      iapply wpi_pure_fupd; imod Hclose with _; iapply Hk $$ Halive'
    · iright; iintro %b %hb
      iapply wpi_pure_fupd; imod Hclose with _; iapply Hpure $$ %b %hb

theorem wpi_mem_isDereferenceable_zero (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (hz : len.isZero = true)
    (Φ : Bool → IProp GF) :
    (|={Ms, Me}=> Φ true) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.isDereferenceable ptr len))) @> H; Ms, Me {{ Φ }} := by
  iintro Hφ
  iapply wpi_mem_isDereferenceable
  ileft; isplitr; · ipureintro; exact hz
  iexact Hφ

theorem wpi_mem_isDereferenceable_alive (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (dq : DFrac)
    (hnz : len.isZero = false) (hprov : ptr.provenance = some (id, ()))
    (hge : 0 ≤ ptr.addr - base_addr) (hle : (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes)
    (Φ : Bool → IProp GF) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
    alloc_alive (T := T) id kind alloc_sz dq -∗
    (alloc_alive (T := T) id kind alloc_sz dq ={Ms, Me}=∗ Φ true) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.isDereferenceable ptr len))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Halive Hk
  iapply wpi_mem_isDereferenceable
  iright; iright; isplitr; · ipureintro; exact hnz
  iexists id, kind, base_addr, alloc_sz, alloc_al
  isplitr; · ipureintro; exact hprov
  isplitr; · iexact Hinfo
  ileft; iexists dq
  isplitr; · ipureintro; exact ⟨hge, hle⟩
  isplitl [Halive]; · iexact Halive
  iexact Hk

theorem wpi_mem_dereferenceable (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (Φ : Unit → IProp GF) :
    ((⌜len.isZero = true⌝ ∗ |={Ms, Me}=> Φ ()) ∨
     (⌜len.isZero = false⌝ ∗
       ∃ id kind base_addr alloc_sz alloc_al dq,
         ⌜ptr.provenance = some (id, ()) ∧
           0 ≤ ptr.addr - base_addr ∧
           (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ ∗
         alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
         alloc_alive (T := T) id kind alloc_sz dq ∗
         (alloc_alive (T := T) id kind alloc_sz dq ={Ms, Me}=∗ Φ ()))) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.dereferenceable ptr len))) @> H; Ms, Me {{ Φ }} := by
  iintro Hdisj
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.dereferenceable ptr len)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  icases Hdisj with (⟨%hz, Hφ⟩ | ⟨%hnz, %id, %kind, %ba, %asz, %aal, %dq, %hp, #Hinfo, Halive, Hk⟩)
  · ileft; isplitr; · ipureintro; exact hz
    iapply wpi_pure_fupd; imod Hclose with _; iexact Hφ
  · iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, ba, asz, aal, dq
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iintro Halive'
    iapply wpi_pure_fupd; imod Hclose with _; iapply Hk $$ Halive'

theorem wpi_mem_dereferenceable_zero (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (hz : len.isZero = true)
    (Φ : Unit → IProp GF) :
    (|={Ms, Me}=> Φ ()) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.dereferenceable ptr len))) @> H; Ms, Me {{ Φ }} := by
  iintro Hφ
  iapply wpi_mem_dereferenceable
  ileft; isplitr; · ipureintro; exact hz
  iexact Hφ

theorem wpi_mem_dereferenceable_alive (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (dq : DFrac)
    (hnz : len.isZero = false) (hprov : ptr.provenance = some (id, ()))
    (hge : 0 ≤ ptr.addr - base_addr) (hle : (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes)
    (Φ : Unit → IProp GF) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
    alloc_alive (T := T) id kind alloc_sz dq -∗
    (alloc_alive (T := T) id kind alloc_sz dq ={Ms, Me}=∗ Φ ()) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.dereferenceable ptr len))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hinfo Halive Hk
  iapply wpi_mem_dereferenceable
  iright; isplitr; · ipureintro; exact hnz
  iexists id, kind, base_addr, alloc_sz, alloc_al, dq
  isplitr; · ipureintro; exact ⟨hprov, hge, hle⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hk

theorem wpi_mem_retagPtr (Ms Me : CoPset)
    (fe : Unit) (ptr : Pointer (BasicProvenance Unit)) (ptrTy : PtrType)
    (fnEntry implicitWrites : Bool)
    (vtableLookup : ThinPointer (BasicProvenance Unit) → PanicM VTable)
    (Φ : Pointer (BasicProvenance Unit) × Unit → IProp GF) :
    (|={Ms, Me}=> Φ (ptr, ())) -∗
    WPi (triggerMemCast (M := BasicMem T)
      (.inl (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup))) @> H; Ms, Me {{ Φ }} := by
  iintro Hφ
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me
    (.inl (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_endCall (Ms Me : CoPset) (fe : Unit) (Φ : Unit → IProp GF) :
    (|={Ms, Me}=> Φ ()) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl (.endCall fe))) @> H; Ms, Me {{ Φ }} := by
  iintro Hφ
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl (.endCall fe)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_mem_leakCheck {TermPost : TerminationInfo → IProp GF}
    [InH (termH TermPost) H]
    (Ms Me : CoPset) (Φ : Unit → IProp GF) :
    ((|={Ms, Me}=> Φ ()) ∧ (|={Ms, ⊤}=> TermPost .MemoryLeak)) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inl .leakCheck)) @> H; Ms, Me {{ Φ }} := by
  iintro Hand
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inl .leakCheck))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  isplit
  · iapply wpi_pure_fupd
    imod Hclose with _
    iapply and_elim_l $$ Hand
  · imod Hclose with _
    ihave Hleak := and_elim_r $$ Hand
    imod Hleak
    iapply wpi_term $$ Hleak

theorem wpi_cast_expose (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (Φ : Unit → IProp GF) :
    (match ptr.provenance with
     | none => iprop(|={Ms, Me}=> Φ ())
     | some p => iprop(is_exposed (T := T) p ={Ms, Me}=∗ Φ ())) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inr (.expose ptr))) @> H; Ms, Me {{ Φ }} := by
  iintro Hpre
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inr (.expose ptr)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  cases ptr.provenance with
  | none =>
    iapply wpi_pure_fupd
    imod Hclose with _
    iexact Hpre
  | some p =>
    iintro Hexp
    iapply wpi_pure_fupd
    imod Hclose with _
    iapply Hpre $$ Hexp

theorem wpi_cast_int2ptr (Ms Me : CoPset)
    (addr : Int) (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    ((|={Ms, Me}=> Φ { addr := addr, provenance := none }) ∨
     (∃ p : BasicProvenance Unit,
       is_exposed (T := T) p ∗
       (is_exposed (T := T) p ={Ms, Me}=∗ Φ { addr := addr, provenance := some p }))) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inr (.int2ptr addr))) @> H; Ms, Me {{ Φ }} := by
  iintro Hdisj
  iapply (wpi_triggerMemCast (T := T) (H := H) Ms Me (.inr (.int2ptr addr)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [basicMemH, unwrapMemCast]
  icases Hdisj with (Hnone | ⟨%p, #Hexp, Hk⟩)
  · ileft
    iapply wpi_pure_fupd
    imod Hclose with _
    iexact Hnone
  · iright
    iexists p
    isplitr; · iexact Hexp
    iintro Hexp'
    iapply wpi_pure_fupd
    imod Hclose with _
    iapply Hk $$ Hexp'

theorem wpi_cast_int2ptr_none (Ms Me : CoPset)
    (addr : Int) (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    (|={Ms, Me}=> Φ { addr := addr, provenance := none }) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inr (.int2ptr addr))) @> H; Ms, Me {{ Φ }} := by
  iintro Hφ
  iapply wpi_cast_int2ptr
  ileft; iexact Hφ

theorem wpi_cast_int2ptr_exposed (Ms Me : CoPset)
    (addr : Int) (p : BasicProvenance Unit) (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    is_exposed (T := T) p -∗
    (is_exposed (T := T) p ={Ms, Me}=∗ Φ { addr := addr, provenance := some p }) -∗
    WPi (triggerMemCast (M := BasicMem T) (.inr (.int2ptr addr))) @> H; Ms, Me {{ Φ }} := by
  iintro #Hexp Hk
  iapply wpi_cast_int2ptr
  iright; iexists p
  isplitr; · iexact Hexp
  iexact Hk

end MemWpiRules

section RaceMemWpiRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF]
  {E : ITree.Effect.{0}} {H : IrisITree.IHandler (IProp GF) E}
  [termE -< E] [raceMemCastE (BasicMem T) -< E]
  [InH (raceMemH T (hlc := hlc) (GF := GF)) H]

theorem wpi_triggerRaceMemCast (Ms Me : CoPset)
    (q : (raceMemCastE (BasicMem T)).I)
    (Φ : (RaceMemCastSig (BasicMem T)).Resp q → IProp GF) :
    (|={Ms, ∅}=> (raceMemH T (hlc := hlc) (GF := GF)).ihandle q
      (fun a => WPi (unwrapRaceMemCast (M := BasicMem T) q a) @> H; ∅, Me {{ Φ }})
      (fun a => WPi (unwrapRaceMemCast (M := BasicMem T) q a) @> H; ∅, Me {{ _v, False }})) -∗
    WPi (triggerRaceMemCast (M := BasicMem T) q) @> H; Ms, Me {{ Φ }} :=
  wpi_trigger_bind (raceMemH T (hlc := hlc) (GF := GF)) q (unwrapRaceMemCast (M := BasicMem T) q) Φ

theorem wpi_raceMem_beginNaStore (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) :
    raceMem_beginNaStore_spec T ptr bytes align (fun tokOpt => iprop(|={Ms, Me}=> Φ tokOpt)) -∗
    WPi (triggerRaceMemCast (M := BasicMem T) (.inl (.beginNaStore ptr bytes align))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerRaceMemCast (T := T) (H := H) Ms Me (.inl (.beginNaStore ptr bytes align)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [raceMemH, unwrapRaceMemCast]
  iapply raceMem_beginNaStore_spec_mono $$ [Hclose] Hspec
  iintro %tokOpt Hφ
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_raceMem_beginNaStoreUnwrap (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) :
    raceMem_beginNaStore_spec T ptr bytes align (fun tokOpt => iprop(|={Ms, Me}=> Φ tokOpt)) -∗
    WPi (triggerRaceMemCast (M := BasicMem T) (.inl (.beginNaStoreUnwrap ptr bytes align))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerRaceMemCast (T := T) (H := H) Ms Me (.inl (.beginNaStoreUnwrap ptr bytes align)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [raceMemH, unwrapRaceMemCast]
  iapply raceMem_beginNaStore_spec_mono $$ [Hclose] Hspec
  iintro %tokOpt Hφ
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_raceMem_beginNaLoad (Ms Me : CoPset)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) × Option AccessId → IProp GF) :
    raceMem_beginNaLoad_spec T ptr len align (fun res => iprop(|={Ms, Me}=> Φ res)) -∗
    WPi (triggerRaceMemCast (M := BasicMem T) (.inl (.beginNaLoad ptr len align))) @> H; Ms, Me {{ Φ }} := by
  iintro Hspec
  iapply (wpi_triggerRaceMemCast (T := T) (H := H) Ms Me (.inl (.beginNaLoad ptr len align)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [raceMemH, unwrapRaceMemCast]
  iapply raceMem_beginNaLoad_spec_mono $$ [Hclose] Hspec
  iintro %res Hφ
  iapply wpi_pure_fupd
  imod Hclose with _
  iexact Hφ

theorem wpi_raceMem_endAccess (Ms Me : CoPset)
    (tok : AccessId) (e : AccessTicket) (Φ : Unit → IProp GF) :
    access_ticket (T := T) tok e -∗
    (alloc_slice_pts (T := T) e.id e.off e.dq e.bs ={Ms, Me}=∗ Φ ()) -∗
    WPi (triggerRaceMemCast (M := BasicMem T) (.inl (.endAccess tok))) @> H; Ms, Me {{ Φ }} := by
  iintro Htok Hk
  iapply (wpi_triggerRaceMemCast (T := T) (H := H) Ms Me (.inl (.endAccess tok)))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [raceMemH, unwrapRaceMemCast]
  iexists e
  isplitl [Htok]; · iexact Htok
  iintro Hsl
  iapply wpi_pure_fupd
  imod Hclose with _
  iapply Hk $$ Hsl

end RaceMemWpiRules

end MiniRust.Iris
