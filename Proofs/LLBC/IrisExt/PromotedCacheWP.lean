import Proofs.LLBC.IrisExt.PromotedCacheInv
import Proofs.LLBC.LivePlaceWP

/-!
# Concurrent Once-Init Cache WP Specs (`LLBC.IrisExt.PromotedCacheWP`)

Reusable MiniRust Iris `fn_spec` and `live_fn_spec` rules for the `ConstOrPromoted` atomic
double-checked locking cache wrapper (`constOuterHeaderBlks` and `constInnerExtraBlks` in
`LLBC/Poly/MonoSpecialSound.lean`, plus `appendPublishAndUnlock` in
`MiniRust/Poly/Monomorphize.lean`), built on top of the multi-cache concurrent once-init invariant
`LLBC.IrisExt.staticInitLockInv` (`LLBC.IrisExt.PromotedCacheInv`).

## Structure
1. **Section 1 — Local CFG, `SpecMap`, and Layout Helpers:**
   Small internal helpers for `LocalName` ordering, `SpecMap.remove`/`insertOnly`, `u8`/`unit`
   layout facts, `StorageLive`/`StorageDead`, intrinsic stepping, `Switch`, `retBb`, and
   `cacheCheckDerefProp`.
2. **Section 2 — Multi-Cache Outer Double-Checked Wrapper (`fn_spec_promotedCacheOuter`, `live_fn_spec_promotedCacheOuter`):**
   - `PromotedCachePublishTailWf` & `PromotedCachePublishChainWf` matching `appendPublishAndUnlock`
     for arbitrary prerequisite/postrequisite static flags plus `entry.flagName`.
   - `PromotedCacheOuterWf` matching `constOuterHeaderBlks` (`LLBC/Poly/MonoSpecialSound.lean`)
     + `appendPublishAndUnlock` (`MiniRust/Poly/Monomorphize.lean`).
   - `cacheEntryReadyToPublish` unifying `f ∈ {1, 2}` (`staticInitLock_publish_flag_2`) and direct
     `0 → 2` publication (`staticInitLock_store_flag_2`) in `pubEntries`.
   - `fn_spec_promotedCacheOuter` & `live_fn_spec_promotedCacheOuter` (multi-cache
     `staticInitLockInv`, Iris-level persistent `□ (...)` premises), `_noSafePtrs`, and
     `_noDeps` / `_noDeps_liveInner` / `_noDeps_noSafePtrs` specializations.
3. **Section 3 — Inner Initializer Wrapper (`fn_spec_promotedCacheInner`, `live_fn_spec_promotedCacheInner`):**
   - `PromotedCacheInnerWf` matching `constInnerExtraBlks` (`LLBC/Poly/MonoSpecialSound.lean`).
   - `cfg_region_wp_promotedCacheInner_storeAndPublish` (`storeRetBb -> doneRetBb -> Return`).
   - `fn_spec_promotedCacheInner` & `live_fn_spec_promotedCacheInner` supporting `fIn ∈ {0, 1, 2}`
     (including intra-init re-entrancy `fIn = 1`), checking out `entry.InitRes` into `hBody`,
     threading `(Extra : IProp GF := emp)` from `Pre` → `hBody` (`fIn = 0`) → `Post` (framed
     untouched on `fIn ∈ {1, 2}`), and returning `entry.P ret_val` alongside
     `∃ fPub, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok`.
   - `_fresh` (`fIn = 0`) specializations.
4. **Section 4 — Single-Cache Convenience Wrappers (`promotedCacheInv`):**
   Thin 1-element corollaries specializing `caches := [entry]` to `promotedCacheInv`.
5. **Section 5 — 2-Cache Instantiation Smoke Check (`TwoCacheSmokeTest`):**
   Verifies end-to-end composition of unpacked lazy-static allocation, `staticInitLock_store_flag_2`
   via `cacheEntryReadyToPublish`, `f = 1` unlock in `otherCaches`, and `Extra` threading.
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

local stepindex Nat

/-- Frame all matching spatial and persistent Iris hypotheses across right-nested `∗` goals. -/
local macro "pc_step" : tactic =>
  `(tactic| (isplitr; first | iassumption | itrivial))

local macro "pc_frame" : tactic =>
  `(tactic| ((try dsimp only [cachePlace]); repeat (first | iassumption | itrivial | pc_step); try iframe))

local macro "isl " h:ident : tactic => `(tactic| (isplitl [$h]; focus iexact $h))
local macro "isr " h:ident : tactic => `(tactic| (isplitr; focus iexact $h))

/-! ## Section 1: Local CFG, `SpecMap`, and Layout Helpers -/

section Helpers

private theorem ord_then_eq_pc (o : Ordering) : o.then .eq = o := by cases o <;> rfl

private instance instOrientedOrdLocalNamePC : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_pc, ord_then_eq_pc]; exact Std.OrientedOrd.eq_swap

private instance instLawfulEqOrdLocalNamePC : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq; rw [ord_then_eq_pc]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h; rw [ord_then_eq_pc] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private theorem specMap_insertOnly_cons_pc {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert; dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_cons_pc {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt => let res := (SpecMap.mk tl).remove k; (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove; dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_not_mem_pc {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    m.remove k = (none, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    have htl : ∀ p ∈ tl, p.1 ≠ k := fun p hp => hnot p (by simp [hp])
    rw [specMap_remove_cons_pc]
    cases hcmp : compare k ek with
    | lt => rfl
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt => dsimp only; rw [ih htl]

private theorem specMap_remove_insertOnly_self_pc {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    (m.insertOnly k v).remove k = (some v, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    change ((SpecMap.mk []).insertOnly k v).remove k = (some v, ⟨[]⟩)
    rw [show ((SpecMap.mk ([] : List (K × V))).insertOnly k v) = ⟨[(k, v)]⟩ from rfl]
    rw [specMap_remove_cons_pc, Std.ReflOrd.compare_self (a := k)]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    have htl : ∀ p ∈ tl, p.1 ≠ k := fun p hp => hnot p (by simp [hp])
    change ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).remove k = (some v, ⟨(ek, ev) :: tl⟩)
    have heq : (SpecMap.mk ((ek, ev) :: tl)).insertOnly k v =
        ⟨((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries⟩ := rfl
    rw [heq, specMap_insertOnly_cons_pc]
    cases hcmp : compare k ek with
    | lt => rw [specMap_remove_cons_pc, Std.ReflOrd.compare_self (a := k)]
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      rw [specMap_remove_cons_pc, hcmp]; dsimp only
      have ih' := ih htl
      change ((SpecMap.mk tl).insertOnly k v).remove k = (some v, ⟨tl⟩) at ih'
      rw [ih']

private theorem perm_singleton_eq {α : Type} {xs : List α} {x : α} (h : List.Perm xs [x]) : xs = [x] := by
  cases xs with
  | nil => cases h.length_eq
  | cons a tl =>
    have hl := h.length_eq; simp only [List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at hl
    have htl : tl = [] := List.eq_nil_of_length_eq_zero hl; subst htl
    have ha : a ∈ [x] := h.mem_iff.mp (by simp); simp only [List.mem_singleton] at ha; subst ha; rfl

private theorem exists_perm_cons_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ rest : List α, xs.Perm (x :: rest) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · exact ⟨ys, .refl _⟩
    · obtain ⟨rest, hperm⟩ := ih hy
      exact ⟨y :: rest, (List.Perm.cons y hperm).trans (List.Perm.swap x y rest)⟩

private theorem align_one_min_pc (a : Align) : min Align.ONE a = Align.ONE := by
  have hle : Align.ONE ≤ a := Nat.zero_le a.log2
  change (if Align.ONE ≤ a then Align.ONE else a) = Align.ONE; simp [hle]

private theorem align_fromBytes_one_pc : Align.fromBytes (Size.fromBytesConst 1).bytes = some Align.ONE := by decide

private theorem u8_layout?_pc (T : Type) [Target T] :
    (Ty.Int cacheU8IntTy).layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by
  unfold Ty.layout? IntType.align? cacheU8IntTy; simp [align_fromBytes_one_pc, align_one_min_pc]

private theorem unitTy_layout?_pc (T : Type) [Target T] :
    unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := by
  unfold unitTy Ty.layout? TupleHeadLayout.headSizeAndAlign; rfl

private theorem u8_canRepresent_of_cases {f : Int} (hf : f = 0 ∨ f = 1 ∨ f = 2) :
    cacheU8IntTy.canRepresent f = true := by rcases hf with rfl | rfl | rfl <;> decide

private theorem unit_val_valid_pc {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) : ⊢@{IProp GF} val_valid T env unitValue unitTy := by
  unfold val_valid unitTy unitValue
  isplitr; · ipureintro; rfl
  unfold tuple_fields_valid; itrivial

private theorem place_pts_val_valid_pc {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} place_pts T env p dq v ty ∗ val_valid T env v ty := by
  iintro Hpts
  icases place_pts_decode (GF := GF) T env p dq v ty $$ Hpts with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · iapply (place_pts_of_decode T env p dq v bs ty hdec) $$ Hraw Hv
  iexact Hv

private theorem mapStateM_cons_pc {m : Type → Type} [Monad m] {S A B : Type}
    (a : A) (rest : SpecList A) (s : S) (f : A → S → m (B × S)) :
    SpecList.mapStateM (a :: rest) s f = (do
      let (b, s1) ← f a s
      let (bs, s2) ← SpecList.mapStateM rest s1 f
      pure (b :: bs, s2)) := rfl

private theorem iwp_mapStateM_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (th : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (e1 : ValueExpr)
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (th.evalValueLang env e1).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun (v1, th1) => Φ ([v1], th1) }} ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [e1] th fun arg s => s.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro H1
  rw [mapStateM_cons_pc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th.evalValueLang env e1))
  iapply wpi_wand $$ H1
  iintro %r1 Hφ
  rcases r1 with ⟨v1, th1⟩
  simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact Hφ

private theorem iwp_mapStateM_pair {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (th : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (e1 e2 : ValueExpr)
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (th.evalValueLang env e1).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun (v1, th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env e2).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun (v2, th2) => Φ ([v1, v2], th2) }} }} ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [e1, e2] th fun arg s => s.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro H1
  rw [mapStateM_cons_pc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th.evalValueLang env e1))
  iapply wpi_wand $$ H1; iintro %r1 H2; rcases r1 with ⟨v1, th1⟩; dsimp only
  rw [mapStateM_cons_pc]; simp only [bind_assoc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th1.evalValueLang env e2))
  iapply wpi_wand $$ H2; iintro %r2 Hφ; rcases r2 with ⟨v2, th2⟩; dsimp only
  simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; iexact Hφ

private theorem iwp_mapStateM_triple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (th : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (e1 e2 e3 : ValueExpr)
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (th.evalValueLang env e1).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun (v1, th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env e2).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun (v2, th2) =>
            WPi (embedLangStep tid (th2.evalValueLang env e3).run) @>
              langH T SpawnOblig NoErrPost; Ms
              {{ fun (v3, th3) => Φ ([v1, v2, v3], th3) }} }} }} ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [e1, e2, e3] th fun arg s => s.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro H1
  rw [mapStateM_cons_pc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th.evalValueLang env e1))
  iapply wpi_wand $$ H1; iintro %r1 H2; rcases r1 with ⟨v1, th1⟩; dsimp only
  rw [mapStateM_cons_pc]; simp only [bind_assoc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th1.evalValueLang env e2))
  iapply wpi_wand $$ H2; iintro %r2 H3; rcases r2 with ⟨v2, th2⟩; dsimp only
  rw [mapStateM_cons_pc]; simp only [bind_assoc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th2.evalValueLang env e3))
  iapply wpi_wand $$ H3; iintro %r3 Hφ; rcases r3 with ⟨v3, th3⟩; dsimp only
  simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; iexact Hφ

private theorem place_pts_uninit_unpack_pc {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (aid : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hprov : ptr.provenance = some (aid, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    alloc_info (T := T) aid .Stack ptr.addr sz al ∗
      place_pts_uninit T env (cachePlace ptr) (.own 1) ty ⊢@{IProp GF}
      ∃ bs, ⌜bs.length = sz.bytesNat⌝ ∗ alloc_slice_pts (T := T) aid ⟨0⟩ (.own 1) bs := by
  iintro ⟨#Hinfo, Huninit⟩
  unfold place_pts_uninit place_pts_raw
  icases Huninit with ⟨%bs, %id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨%_, %hp', %hoff', %hl', %_, %_, %hlen'⟩, #Hinfo', Hslice⟩
  have hid : id' = aid := by
    have h1 : (some (id', ()) : Option (AllocId × Unit)) = some (aid, ()) := by
      simpa [ThinPointer.widen] using hp'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj h1)).1
  cases hid
  ihave ⟨%_, %hb, %_, %_⟩ := alloc_info_agree aid .Stack kind' ptr.addr ba' sz asz' al aal' $$ Hinfo Hinfo'
  have hsz' : sz' = sz := by
    have h1 : some (LayoutStrategy.Sized sz' al') = some (LayoutStrategy.Sized sz al) := hl'.symm.trans hlay
    exact (LayoutStrategy.Sized.inj (Option.some.inj h1)).1
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1
    simpa [Size.bytes, ThinPointer.widen, hb] using hoff'
  subst hoff0 hsz'
  iexists bs
  isplitr [Hslice]; · ipureintro; exact hlen'
  iexact Hslice

private theorem iwp_storageLive_tmp_pc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame]) (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al)) (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T sz = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ th, ∃ id ptr,
          ⌜ptr.provenance = some (id, ()) ∧ 0 < ptr.addr ∧ al.isAligned ptr.addr = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc ptr }] }⌝ ∗
          alloc_info (T := T) id .Stack ptr.addr sz al ∗ alloc_alive (T := T) id .Stack sz (.own 1) ∗
          place_pts_uninit T env (cachePlace ptr) (.own 1) ty }} := by
  have hlay := Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  iintro Hemp
  ihave Hsl := iwp_evalStatement_storageLive SpawnOblig TermPost tid (Ms := ⊤) self env init frame loc ty sz al locals'
    hstack hidx hlay hrem hsz $$ Hemp
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%id, %addr, ⟨%hgt, %hal, %_, %hth⟩, #Hinfo, Halive, Hslice⟩
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
  iexists id, ptr
  isplitr; · ipureintro; exact ⟨rfl, hgt, hal, hth⟩
  isr Hinfo; isl Halive
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate sz.bytesNat .Uninit), id, .Stack, addr, sz, al, ⟨0⟩, sz, al
  isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, ptr], hlay_opt, hlay, hal, List.length_replicate⟩
  isr Hinfo; iexact Hslice

private theorem iwp_storageDead_tmp_pc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (id : AllocId)
    (hstack : self.stack = init ++ [frame]) (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al)) (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := T) id .Stack ptr.addr sz al ∗ alloc_alive (T := T) id .Stack sz (.own 1) ∗
      place_pts_uninit T env (cachePlace ptr) (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  have hlay := Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  iintro ⟨#Hinfo, Halive, Hun⟩
  icases place_pts_uninit_unpack_pc env ptr id sz al ty hprov hlay_opt $$ [Hinfo Hun] with ⟨%bs, %hbs_len, Hsl⟩
  · isr Hinfo; iexact Hun
  iapply (iwp_evalStatement_storageDead SpawnOblig TermPost tid (Ms := ⊤) self env init frame loc ty sz al
    ptr locals' id bs hstack hidx hlay hrem hprov hbs_len)
  isr Hinfo; isl Halive; iexact Hsl

private theorem cfg_region_wp_call_live_pc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        live_place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (live_place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                live_fn_spec env TermPost callee_fn Pre Post ∗ Pre evalArgs ∗
                live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  cfg_region_wp env TermPost tid exits caller_th')))) }})) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP HK
  iapply (threadWP_call_spec_live hwide env TermPost tid callers caller_fr up blk callee_expr caller_conv
    arguments ret_expr nb ub callee_fn Pre Post
    iprop(P ∗ (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗ threadWP env TermPost tid th'))
    hbb hlen_stmts hterm)
  · iintro ⟨HP', HK'⟩
    ihave H1 := hstep $$ HP'
    iapply wpi_wand $$ H1
    iintro %res1 ⟨Hret_live, Hwand1⟩; rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    isl Hret_live
    iintro Hret_live'
    ihave H2 := Hwand1 $$ Hret_live'
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hfn, Hargs⟩; rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
    isplitr; · ipureintro; exact hfn
    iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments th2
      (fun (evalArgs, th3) =>
        iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
          ⌜Function.Wf T callee_fn env.prog ∧ Function.localsValidSize T callee_fn = true ∧
            caller_conv = callee_fn.calling_convention ∧
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            callee_fn.args.length = evalArgs.length ∧
            (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
              ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
            th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
            ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
          listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
          live_fn_spec env TermPost callee_fn Pre Post ∗ Pre evalArgs ∗
          live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
          (∀ ret_val caller_th',
            ⌜Thread.jumpToBlock (M := BasicMem T)
              { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
              nb = .ret caller_th'⌝ -∗
            Post ret_val -∗
            live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
            cfg_region_wp env TermPost tid exits caller_th')))
      _) $$ [Hargs HK']
    isplitr [Hargs]
    · iintro %res3 ⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
        %hp, Hvals, #Hspec, Hpre, Hdst, Hcont⟩
      rcases res3 with ⟨evalArgs, th3⟩
      iexists callee_ret_ty, caller_ret_ptr, callers', caller_fr', up'
      isplitr; · ipureintro; exact hp
      isl Hvals; isr Hspec; isl Hpre; isl Hdst
      iintro %ret_val %caller_th' %hjmp Hpost Hpts
      ihave Hreg := Hcont $$ [] Hpost Hpts
      · ipureintro; exact hjmp
      ieval (unfold cfg_region_wp region_wp_of) at Hreg
      iapply Hreg $$ HK'
    · iexact Hargs
  · iapply later_sep.2; isl HP; imodintro; iexact HK

/-- Persistent Iris-level obligation that dereferencing any valid return value `v'` satisfying `P v'`
via `env.checkValueDerefLang` succeeds without error. -/
def cacheCheckDerefProp (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (retTy : Ty) (P : Value (BasicProvenance Unit) → IProp GF) : IProp GF :=
  iprop(□ ∀ (tid' : ThreadId) (v' : Value (BasicProvenance Unit)),
    val_valid T env v' retTy ∗ P v' -∗
      WPi (embedLangStep tid' (env.checkValueDerefLang v' retTy).run) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => emp }})

instance cacheCheckDerefProp_persistent (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (retTy : Ty) (P : Value (BasicProvenance Unit) → IProp GF) :
    Persistent (PROP := IProp GF) (cacheCheckDerefProp T env TermPost retTy P) := by
  unfold cacheCheckDerefProp; infer_instance

/-- Discharge `cacheCheckDerefProp` automatically when `retTy.hasNoSafePtrs = true`. -/
theorem cacheCheckDerefProp_of_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (retTy : Ty) (P : Value (BasicProvenance Unit) → IProp GF)
    (hno : retTy.hasNoSafePtrs = true) :
    ⊢@{IProp GF} cacheCheckDerefProp T env TermPost retTy P := by
  unfold cacheCheckDerefProp
  imodintro
  iintro %tid' %v' ⟨#Hv, _⟩
  iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid' env v' retTy hno)
  iexact Hv

private theorem checkValueDeref_with_prop {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (v : Value (BasicProvenance Unit)) (retTy : Ty)
    (P : Value (BasicProvenance Unit) → IProp GF) [∀ w, Persistent (P w)]
    (Extra : IProp GF) :
    iprop(cacheCheckDerefProp T env TermPost retTy P ∗ val_valid T env v retTy ∗ P v ∗ Extra) ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang v retTy).run) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(cacheCheckDerefProp T env TermPost retTy P ∗ val_valid T env v retTy ∗ P v ∗ Extra) }} := by
  iintro ⟨#Hderef, #Hv, #HP_v, Hex⟩
  unfold cacheCheckDerefProp
  ihave Hd := Hderef $$ %tid %v [Hv HP_v]
  · isr Hv; iexact HP_v
  iapply wpi_wand $$ Hd
  iintro %u _; cases u
  isr Hderef; isr Hv; isr HP_v; iexact Hex

private theorem promotedCache_retBb_wp_extra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr retBufPtr tmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (func : Function) (retBufName : GlobalName) (retTy tmpTy : Ty)
    (tmpSz : Size) (tmpAl : Align) (tmpId : AllocId) (retLocal tmpLoc : LocalName) (retBb : BbName)
    (v : Value (BasicProvenance Unit)) (P : Value (BasicProvenance Unit) → IProp GF)
    [∀ v, Persistent (P v)] (Extra : IProp GF)
    (hret_eq : func.ret = retLocal) (hfty_ret : func.locals.get retLocal = some retTy)
    (hfty_tmp : func.locals.get tmpLoc = some tmpTy)
    (hlay_tmp : tmpTy.layout? T = some (.Sized tmpSz tmpAl)) (hret_wf : retTy.Wf T env.prog)
    (hblk : func.blocks.get retBb = some ⟨[.StorageDead tmpLoc, .Assign (.Local retLocal)
      (.Load (.Deref (.Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) cacheRawPtrTy) retTy))],
      .Return, .Regular⟩)
    (hfr_func : callee_fr.func = func)
    (hfr_spa : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : callee_fr.next_block = retBb) (hfr_stmt : callee_fr.next_stmt = 0)
    (hrem_tmp : callee_fr.locals.remove tmpLoc = (some tmpPtr, ⟨[(retLocal, ret_ptr)]⟩))
    (hprov_tmp : tmpPtr.provenance = some (tmpId, ()))
    (hgetB : env.global_ptrs.get retBufName = some retBufPtr)
    (hinbB : SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    cacheCheckDerefProp T env TermPost retTy P ∗
      alloc_info (T := T) tmpId .Stack tmpPtr.addr tmpSz tmpAl ∗
      alloc_alive (T := T) tmpId .Stack tmpSz (.own 1) ∗
      place_pts_uninit T env (cachePlace tmpPtr) (.own 1) tmpTy ∗
      frame_ret_pts T env { callee_fr with locals := ⟨[(retLocal, ret_ptr)]⟩ } ret_ptr retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) retTy ∗
      global_ro_pts T env retBufName (cachePlace retBufPtr) v retTy ∗
      ▷ P v ∗ Extra ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        P ret_val -∗ Extra -∗
        place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } := by
  intro exits
  let retBlk : BasicBlock := ⟨[.StorageDead tmpLoc, .Assign (.Local retLocal)
    (.Load (.Deref (.Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) cacheRawPtrTy) retTy))],
    .Return, .Regular⟩
  have hblk' : callee_fr.func.blocks.get callee_fr.next_block = some retBlk := by
    rw [hfr_func, hfr_bb]; exact hblk
  have hfty_tmp' : callee_fr.func.locals.get tmpLoc = some tmpTy := by
    rw [hfr_func]; exact hfty_tmp
  iintro ⟨#Hderef, #Hinfo_t, Halive_t, Hun_t, Hret_pts, Hcret, #Hro, HP_later, Hextra, Hcont⟩
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) callee_fr up retBlk (.StorageDead tmpLoc)
    hblk' (by rw [hfr_stmt]; rfl) (by rw [hfr_stmt]; rfl))
  inext
  icases HP_later with #HP
  ihave Hsd := iwp_storageDead_tmp_pc (threadWP env TermPost) NoErrPost tid
    { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
    env (callers ++ [caller_fr]) callee_fr tmpLoc tmpTy tmpSz tmpAl tmpPtr ⟨[(retLocal, ret_ptr)]⟩ tmpId
    rfl hfty_tmp' hlay_tmp hrem_tmp hprov_tmp $$ [Hinfo_t Halive_t Hun_t]
  · pc_frame
  iapply wpi_wand $$ Hsd
  iintro %th1 %hth1; subst hth1
  iexists (callers ++ [caller_fr]), { callee_fr with locals := ⟨[(retLocal, ret_ptr)]⟩ }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  let fr1 : StackFrame (BasicMem T) := { callee_fr with locals := ⟨[(retLocal, ret_ptr)]⟩, next_stmt := callee_fr.next_stmt + 1 }
  have hblk1 : fr1.func.blocks.get fr1.next_block = some retBlk := by
    change callee_fr.func.blocks.get callee_fr.next_block = _; exact hblk'
  have hne1 : (fr1.next_stmt == retBlk.statements.len) = false := by
    change (callee_fr.next_stmt + 1 == 2) = false; rw [hfr_stmt]; rfl
  have hst1 : retBlk.statements.indexAtM fr1.next_stmt =
      .ret (Statement.Assign (.Local retLocal)
        (.Load (.Deref (.Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) cacheRawPtrTy) retTy))) := by
    change SpecList.indexAtM [_, _] (callee_fr.next_stmt + 1) = _; rw [hfr_stmt]; rfl
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr1 up retBlk _ hblk1 hne1 hst1)
  inext
  unfold frame_ret_pts
  icases Hret_pts with ⟨%rid, %rsz, %ral, ⟨%_, %hrprov, %_, %_, %hrlay⟩, #Hrinfo, Hralive, Hru⟩
  iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid
    { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up } env _ _ _ _ .rfl)
  have hfr1_cur : ({ stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr1 := Thread.curFrame_append_singleton _ _ _ _
  have hfr1_ret_fty : fr1.func.locals.get retLocal = some retTy := by change callee_fr.func.locals.get retLocal = _; rw [hfr_func]; exact hfty_ret
  have hfr1_ret_loc : fr1.locals.get retLocal = some ret_ptr := by change (SpecMap.mk [(retLocal, ret_ptr)]).get retLocal = some ret_ptr; simp [SpecMap.get, Std.ReflOrd.compare_self]
  let K : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    P ret_val -∗ Extra -∗
    place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val retTy -∗
    threadWP env TermPost tid caller_th')
  let R : IProp GF := iprop(cacheCheckDerefProp T env TermPost retTy P ∗
    global_ro_pts T env retBufName (cachePlace retBufPtr) v retTy ∗ P v ∗
    alloc_info rid .Stack ret_ptr.addr rsz ral ∗
    place_pts_uninit T env (cachePlace ret_ptr) (.own 1) retTy ∗
    alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
    place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) retTy ∗ Extra ∗ K)
  iapply (wpi_apply_frame_emp R
    (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env retLocal fr1 retTy ret_ptr hfr1_cur hfr1_ret_fty hfr1_ret_loc))
  · intro ((p_dst, ty_dst), th2)
    iintro ⟨%hp_dst, #Hder', #Hro', #HP_r, #Hrinfo', Hru, Hralive, Hcret, Hextra, Hcont⟩
    rcases Prod.mk.inj hp_dst with ⟨hpt, rfl⟩
    rcases Prod.mk.inj hpt with ⟨rfl, hty_eq⟩
    subst ty_dst
    iapply (iwp_evalValue_load (threadWP env TermPost) NoErrPost tid _ env _ _ R)
    · iintro ⟨#Hder_1, #Hro_1, #HP_1, #Hrinfo_1, Hru, Hralive, Hcret, Hextra, Hcont⟩
      iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env _ retTy _ R)
      · iintro ⟨#Hder_2, #Hro_2, #HP_2, #Hrinfo_2, Hru, Hralive, Hcret, Hextra, Hcont⟩
        have hinb0 : SpecInt.inBounds (retBufPtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
          simpa [Size.bytes, Size.ZERO] using hinbB
        iapply (wpi_apply_frame_emp R
          (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
            { name := retBufName, offset := Size.ZERO } cacheRawPtrTy retBufPtr hgetB hinb0))
        {
        intro ((p_val, p_ty), th3)
        iintro ⟨%hpval, #Hder_3, #Hro_3, #HP_3, #Hrinfo_3, Hru, Hralive, Hcret, Hextra, Hcont⟩
        rcases Prod.mk.inj hpval with ⟨hpvt, rfl⟩
        rcases Prod.mk.inj hpvt with ⟨rfl, rfl⟩
        ieval (unfold global_ro_pts) at Hro_3
        icases Hro_3 with ⟨%_, Hro_pts⟩
        icases place_pts_decode (GF := GF) T env (cachePlace retBufPtr) .discard v retTy $$ Hro_pts with
          ⟨%bs_b, %_, Hraw_b, #Hv_valid⟩
        ieval (unfold place_pts_raw) at Hraw_b
        icases Hraw_b with ⟨%_, %_, %_, %_, %_, %_, %sz_b, %al_b, ⟨%_, %_, %_, %_, %hlay_b, %hal_b, %_⟩, #_, _⟩
        iexists ({ addr := retBufPtr.addr + Size.ZERO.bytes, provenance := retBufPtr.provenance } :
          ThinPointer (BasicProvenance Unit)).widen none, .Raw .None, (.Sized sz_b al_b), al_b
        have hcomp_al : env.computeAlign (.Sized sz_b al_b) none = .ret al_b := rfl
        let p0 : ThinPointer (BasicProvenance Unit) :=
          { addr := retBufPtr.addr + Size.ZERO.bytes, provenance := retBufPtr.provenance }
        have hptr0 : p0 = retBufPtr := by
          dsimp [p0]; rcases retBufPtr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hlay_b, hcomp_al⟩
        have hplace_eq : ({ ptr := p0.widen none, aligned := al_b.isAligned (p0.widen none).thin_pointer.addr } :
            Place (BasicProvenance Unit)) = cachePlace retBufPtr := by
          rw [hptr0]; simp only [cachePlace, ThinPointer.widen] at hal_b ⊢; simp [hal_b]
        rw [hplace_eq]
        let D : IProp GF := iprop(cacheCheckDerefProp T env TermPost retTy P ∗ val_valid T env v retTy ∗ P v ∗ Extra)
        iexists .discard, v, D
        have hDeref_v : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v retTy).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
          checkValueDeref_with_prop env TermPost tid v retTy P Extra
        isplitr; · ipureintro; exact ⟨hret_wf, hDeref_v⟩
        isplitl []; · iexact Hro_pts
        isplitl [Hextra]; · dsimp only [D]; pc_frame
        iintro ⟨_, ⟨#Hder_v, #Hv_v, #HP', Hextra'⟩⟩
        isplitr; · ipureintro; exact ⟨rfl, hwide, hret_wf⟩
        isl Hru; isr Hv_v
        iintro Hret_pts_val
        iexists (callers ++ [caller_fr]), fr1
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        dsimp only
        let fr2 : StackFrame (BasicMem T) := { fr1 with next_stmt := fr1.next_stmt + 1 }
        have hblk2 : fr2.func.blocks.get fr2.next_block = some retBlk := hblk1
        have heq2 : (fr2.next_stmt == retBlk.statements.len) = true := by
          change (callee_fr.next_stmt + 1 + 1 == 2) = true; rw [hfr_stmt]; rfl
        have hpop2 : fr2.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := hfr_spa
        have hret2 : fr2.func.locals.get fr2.func.ret = some retTy := by
          change callee_fr.func.locals.get callee_fr.func.ret = some retTy; rw [hfr_func, hret_eq]; exact hfty_ret
        have hloc2 : fr2.locals.get fr2.func.ret = some ret_ptr := by
          change (SpecMap.mk [(retLocal, ret_ptr)]).get callee_fr.func.ret = some ret_ptr
          rw [hfr_func, hret_eq]; simp [SpecMap.get, Std.ReflOrd.compare_self]
        have hentries2 : fr2.locals.entries = [] ++ (fr2.func.ret, ret_ptr) :: [] := by
          change [(retLocal, ret_ptr)] = [] ++ (callee_fr.func.ret, ret_ptr) :: []; rw [hfr_func, hret_eq]; rfl
        have hfr2_eq :
            ({ stack := callers ++ [caller_fr] ++
                [{ func := fr1.func, locals := fr1.locals, stack_pop_action := fr1.stack_pop_action,
                   next_block := fr1.next_block, next_stmt := fr1.next_stmt + 1, extra := fr1.extra }],
               state := ThreadState.Enabled, unwind_payloads := up } : Thread (BasicMem T)) =
            { stack := callers ++ [caller_fr, fr2], state := ThreadState.Enabled, unwind_payloads := up } := by simp [fr2]
        rw [hfr2_eq]
        iapply (cfg_region_wp_return_backToCaller hwide env TermPost tid exits caller_fr fr2 callers up retBlk nb ub
          caller_ret_ptr ret_ptr retTy v [] [] D hblk2 heq2 rfl hpop2 hret2 hloc2 hentries2 hret_wf hDeref_v)
        isplitl [Hextra']; · dsimp only [D]; pc_frame
        isplitl [Hralive]
        · iexists rid, rsz, ral; isplitr; (· ipureintro; exact ⟨hrprov, hrlay.1⟩); pc_frame
        isl Hret_pts_val
        isplitr; · simp only [List.append_nil]; unfold listSep; itrivial
        isl Hcret
        iintro ⟨#_, #_, #HP'', Hextra''⟩ Hcret'
        unfold cfg_region_wp region_wp_of
        iintro _
        iapply Hcont $$ [] HP'' Hextra'' Hcret'
        ipureintro; exact Thread.jumpToBlock_append_singleton _ _ _ _ _
        }
        pc_frame
      · pc_frame
    · pc_frame
  · pc_frame

private theorem promotedCache_retBb_wp {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr retBufPtr tmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (func : Function) (retBufName : GlobalName) (retTy tmpTy : Ty)
    (tmpSz : Size) (tmpAl : Align) (tmpId : AllocId) (retLocal tmpLoc : LocalName) (retBb : BbName)
    (v : Value (BasicProvenance Unit))
    (P : Value (BasicProvenance Unit) → IProp GF) [∀ v, Persistent (P v)]
    (hret_eq : func.ret = retLocal) (hfty_ret : func.locals.get retLocal = some retTy)
    (hfty_tmp : func.locals.get tmpLoc = some tmpTy)
    (hlay_tmp : tmpTy.layout? T = some (.Sized tmpSz tmpAl)) (hret_wf : retTy.Wf T env.prog)
    (hblk : func.blocks.get retBb = some ⟨[.StorageDead tmpLoc, .Assign (.Local retLocal)
      (.Load (.Deref (.Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) cacheRawPtrTy) retTy))],
      .Return, .Regular⟩)
    (hfr_func : callee_fr.func = func)
    (hfr_spa : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : callee_fr.next_block = retBb) (hfr_stmt : callee_fr.next_stmt = 0)
    (hrem_tmp : callee_fr.locals.remove tmpLoc = (some tmpPtr, ⟨[(retLocal, ret_ptr)]⟩))
    (hprov_tmp : tmpPtr.provenance = some (tmpId, ()))
    (hgetB : env.global_ptrs.get retBufName = some retBufPtr)
    (hinbB : SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    cacheCheckDerefProp T env TermPost retTy P ∗
      alloc_info (T := T) tmpId .Stack tmpPtr.addr tmpSz tmpAl ∗
      alloc_alive (T := T) tmpId .Stack tmpSz (.own 1) ∗
      place_pts_uninit T env (cachePlace tmpPtr) (.own 1) tmpTy ∗
      frame_ret_pts T env { callee_fr with locals := ⟨[(retLocal, ret_ptr)]⟩ } ret_ptr retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) retTy ∗
      global_ro_pts T env retBufName (cachePlace retBufPtr) v retTy ∗
      ▷ P v ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        P ret_val -∗
        place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } := by
  intro exits
  iintro ⟨#Hderef, #Hi, Ha, Hu, Hr, Hc, #Hro, HP, Hk⟩
  iapply (promotedCache_retBb_wp_extra hwide env TermPost tid callers caller_fr callee_fr nb ub
    caller_ret_ptr ret_ptr retBufPtr tmpPtr up func retBufName retTy tmpTy tmpSz tmpAl tmpId
    retLocal tmpLoc retBb v P emp hret_eq hfty_ret hfty_tmp hlay_tmp hret_wf hblk
    hfr_func hfr_spa hfr_bb hfr_stmt hrem_tmp hprov_tmp hgetB hinbB)
  isr Hderef; isr Hi; isl Ha; isl Hu; isl Hr; isl Hc; isr Hro; isl HP
  isplitr; · itrivial
  iintro %rv %th %hjb HP' _ Hcr'
  iapply Hk $$ [] HP' Hcr'; ipureintro; exact hjb

/-- Constant global-pointer raw expression `{ name := g, offset := 0 } : *const ()`. -/
abbrev cachePtrExpr (g : GlobalName) : ValueExpr :=
  .Constant (.GlobalPointer { name := g, offset := Size.ZERO }) cacheRawPtrTy

/-- Unsigned 8-bit integer constant expression `(v : u8)`. -/
abbrev cacheConstU8 (v : Int) : ValueExpr :=
  .Constant (.Int v) (.Int cacheU8IntTy)

/-- Canonical `BbName` matching `MiniRust.Poly.mkName n`. -/
abbrev cacheBb (n : Nat) : BbName :=
  ⟨⟨UInt32.ofNat n⟩⟩

private theorem cfg_region_wp_intrinsic {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr)
    (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep tid
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run) @>
              langH T (threadWP env TermPost) NoErrPost; ⊤
              {{ fun (value, th3) =>
                iprop(∃ th4, ⌜ret_ty.Wf T env.prog ∧ th3.jumpToBlock nb = .ret th4 ∧ th4.state = .Enabled⌝ ∗
                  val_valid T env value ret_ty ∗ place_pts_uninit T env ret_place (.own 1) ret_ty ∗
                  (place_pts T env ret_place (.own 1) value ret_ty -∗
                    cfg_region_wp env TermPost tid exits th4)) }} }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic hwide (threadWP env TermPost) TermPost tid _ env
    intrinsic arguments ret_expr nb _ P) $$ HP
  iintro HP_hstep
  ihave H0 := hstep $$ HP_hstep
  iapply wpi_wand $$ H0
  iintro %r1; rcases r1 with ⟨⟨ret_place, ret_ty⟩, th1⟩; iintro H1
  iapply wpi_wand $$ H1
  iintro %r2; rcases r2 with ⟨evalArgs, th2⟩; iintro H2
  iapply wpi_wand $$ H2
  iintro %r3; rcases r3 with ⟨value, th3⟩
  iintro ⟨%th4, ⟨%hwf, %hjmp, %hst⟩, Hv, Huninit, Hcont⟩
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf, hjmp⟩
  isl Hv; isl Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

private theorem cfg_region_wp_intrinsic_local {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr)
    (tmpLoc : LocalName) (tmpPtr : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty)
    (nb : BbName) (evalArgs : SpecList (Value (BasicProvenance Unit) × Ty))
    (Pre R : IProp GF) (Post : Value (BasicProvenance Unit) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments (.Local tmpLoc) (some nb))
    (hfty : fr.func.locals.get tmpLoc = some tmpTy) (hloc : fr.locals.get tmpLoc = some tmpPtr)
    (htmp_wf : tmpTy.Wf T env.prog)
    (hArgs : ⊢@{IProp GF} WPi (embedLangStep tid
      (SpecList.mapStateM arguments
        ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
        fun arg th => th.evalValueLang env arg).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun p => iprop(⌜p = (evalArgs, { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }})
    (hIntr : Pre ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalIntrinsicLang
        env intrinsic evalArgs tmpTy).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun (v, th') => iprop(⌜th' = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
        val_valid T env v tmpTy ∗ Post v) }}) :
    let th := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let K : IProp GF := iprop(∀ v, Post v -∗ place_pts T env (cachePlace tmpPtr) (.own 1) v tmpTy -∗ R -∗
      cfg_region_wp env TermPost tid exits { th with stack := callers ++ [fr.jumpToBlock nb] })
    ▷ (Pre ∗ place_pts_uninit T env (cachePlace tmpPtr) (.own 1) tmpTy ∗ R ∗ K) ⊢
      cfg_region_wp env TermPost tid exits th := by
  intro th K
  let P_all : IProp GF := iprop(Pre ∗ place_pts_uninit T env (cachePlace tmpPtr) (.own 1) tmpTy ∗ R ∗ K)
  have hcur : th.curFrame = .ret fr := Thread.curFrame_append_singleton _ _ _ _
  iapply (cfg_region_wp_intrinsic hwide env TermPost tid exits callers fr up blk intrinsic arguments
    (.Local tmpLoc) nb hblk heq hterm P_all)
  iintro ⟨Hpre, Huninit, HR, HK⟩
  iapply (wpi_apply_frame_emp P_all
    (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env tmpLoc fr tmpTy tmpPtr hcur hfty hloc))
  · intro ((rp, rt), th1)
    iintro ⟨%hp1, Hpre1, Huninit1, HR1, HK1⟩
    rcases Prod.mk.inj hp1 with ⟨hpt1, rfl⟩
    rcases Prod.mk.inj hpt1 with ⟨rfl, hrt1⟩
    subst rt
    iapply (wpi_apply_frame_emp P_all hArgs)
    · intro (ea, th2)
      iintro ⟨%hp2, Hpre2, Huninit2, HR2, HK2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      iapply (wpi_apply_frame iprop(place_pts_uninit T env (cachePlace tmpPtr) (.own 1) tmpTy ∗ R ∗ K) hIntr)
      · intro (v, th3)
        iintro ⟨⟨%hth3, Hvv, Hpost⟩, Huninit3, HR3, HK3⟩
        subst th3
        iexists { th with stack := callers ++ [fr.jumpToBlock nb] }
        isplitr; · ipureintro; exact ⟨htmp_wf, Thread.jumpToBlock_append_singleton _ _ _ _ _, rfl⟩
        isl Hvv; isl Huninit3
        iintro Hpts
        iapply HK3 $$ Hpost Hpts HR3
      isl Hpre2; isl Huninit2; isl HR2; iexact HK2
    · isl Hpre1; isl Huninit1; isl HR1; iexact HK1
  · isl Hpre; isl Huninit; isl HR; iexact HK

private theorem cfg_region_wp_switch_u8 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (tmpLoc : LocalName) (tmpPtr : ThinPointer (BasicProvenance Unit))
    (cases : SpecMap Int BbName) (fallback : BbName) (x : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.Load (.Local tmpLoc)) cases fallback)
    (hfty : fr.func.locals.get tmpLoc = some (.Int cacheU8IntTy)) (hloc : fr.locals.get tmpLoc = some tmpPtr)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (R : IProp GF) :
    place_pts T env (cachePlace tmpPtr) (.own 1) (.Int x) (.Int cacheU8IntTy) ∗ ▷ R ∗
      ▷ (place_pts T env (cachePlace tmpPtr) (.own 1) (.Int x) (.Int cacheU8IntTy) ∗ R -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [fr.jumpToBlock ((cases.get x).getD fallback)],
              state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htmp, HR, Hcont⟩
  let P : IProp GF := iprop(place_pts T env (cachePlace tmpPtr) (.own 1) (.Int x) (.Int cacheU8IntTy) ∗ R ∗
    (place_pts T env (cachePlace tmpPtr) (.own 1) (.Int x) (.Int cacheU8IntTy) ∗ R -∗
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr.jumpToBlock ((cases.get x).getD fallback)],
          state := .Enabled, unwind_payloads := up }))
  iapply (cfg_region_wp_switch env TermPost tid exits callers fr up blk
    (.Load (.Local tmpLoc)) cases fallback hblk heq hterm P)
  · iintro ⟨Htmp', HR', Hcont'⟩
    have hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).curFrame = .ret fr := Thread.curFrame_append_singleton _ _ _ _
    have hno : (Ty.Int cacheU8IntTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
    let th_next : Thread (BasicMem T) :=
      { stack := callers ++ [fr.jumpToBlock ((cases.get x).getD fallback)], state := .Enabled, unwind_payloads := up }
    let Q : IProp GF := iprop(R ∗
      (place_pts T env (cachePlace tmpPtr) (.own 1) (.Int x) (.Int cacheU8IntTy) ∗ R -∗
        cfg_region_wp env TermPost tid exits th_next))
    iapply (wpi_apply_frame Q
      (iwp_evalValue_load_local_noSafePtrs (threadWP env TermPost) NoErrPost tid
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
        fr tmpLoc (.Int cacheU8IntTy) tmpPtr (.own 1) (.Int x) hcur hfty hloc hu8_wf hno))
    · intro ((val, ty), th1)
      iintro ⟨⟨%hp, Htmp''⟩, HR'', Hcont''⟩
      rcases Prod.mk.inj hp with ⟨hvt, rfl⟩
      rcases Prod.mk.inj hvt with ⟨rfl, _⟩
      iexists x, th_next
      isplitr; · ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton _ _ _ _ _, rfl⟩
      iapply Hcont''; isl Htmp''; iexact HR''
    isl Htmp'; isl HR'; iexact Hcont'
  iapply later_sep.mpr; isl Htmp
  iapply later_sep.mpr; isl HR; iexact Hcont

private theorem iwp_evalArgs_ptr_pc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (gname : GlobalName) (ptr : ThinPointer (BasicProvenance Unit))
    (hget : env.global_ptrs.get gname = some ptr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [cachePtrExpr gname] self fun arg th => th.evalValueLang env arg).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ res, ⌜res = ([(.Ptr (ptr.widen none), cacheRawPtrTy)], self)⌝ }} := by
  have hinb0 : SpecInt.inBounds (ptr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
    simpa [Size.bytes, Size.ZERO] using hinb
  have hptr0 : ({ addr := ptr.addr + Size.ZERO.bytes, provenance := ptr.provenance } :
      ThinPointer (BasicProvenance Unit)) = ptr := by rcases ptr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  iintro _
  iapply (iwp_mapStateM_singleton SpawnOblig NoErrPost tid self env (cachePtrExpr gname))
  have hgp := iwp_evalValue_constant_globalPointer (GF := GF) SpawnOblig NoErrPost tid (Ms := ⊤) self env
    { name := gname, offset := Size.ZERO } cacheRawPtrTy ptr hget hinb0
  rw [hptr0] at hgp
  iapply wpi_wand; · iapply hgp; itrivial
  iintro %r %hr; rcases r with ⟨v1, th1⟩; cases hr; ipureintro; rfl

private theorem iwp_evalArgs_ptr_u8_pc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (gname : GlobalName) (ptr : ThinPointer (BasicProvenance Unit)) (v : Int)
    (hget : env.global_ptrs.get gname = some ptr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [cachePtrExpr gname, cacheConstU8 v] self fun arg th => th.evalValueLang env arg).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ res, ⌜res = ([(.Ptr (ptr.widen none), cacheRawPtrTy), (.Int v, .Int cacheU8IntTy)], self)⌝ }} := by
  have hinb0 : SpecInt.inBounds (ptr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
    simpa [Size.bytes, Size.ZERO] using hinb
  have hptr0 : ({ addr := ptr.addr + Size.ZERO.bytes, provenance := ptr.provenance } :
      ThinPointer (BasicProvenance Unit)) = ptr := by rcases ptr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  iintro _
  iapply (iwp_mapStateM_pair SpawnOblig NoErrPost tid self env (cachePtrExpr gname) (cacheConstU8 v))
  have hgp := iwp_evalValue_constant_globalPointer (GF := GF) SpawnOblig NoErrPost tid (Ms := ⊤) self env
    { name := gname, offset := Size.ZERO } cacheRawPtrTy ptr hget hinb0
  rw [hptr0] at hgp
  iapply wpi_wand; · iapply hgp; itrivial
  iintro %r1 %hr1; rcases r1 with ⟨v1, th1⟩; cases hr1
  have hint := iwp_evalValue_constant_int (GF := GF) SpawnOblig NoErrPost tid (Ms := ⊤) self env v (.Int cacheU8IntTy)
  iapply wpi_wand; · iapply hint; itrivial
  iintro %r2 %hr2; rcases r2 with ⟨v2, th2⟩; cases hr2; ipureintro; rfl

private theorem iwp_evalArgs_ptr_u8_u8_pc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (gname : GlobalName) (ptr : ThinPointer (BasicProvenance Unit)) (v1 v2 : Int)
    (hget : env.global_ptrs.get gname = some ptr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [cachePtrExpr gname, cacheConstU8 v1, cacheConstU8 v2]
          self fun arg th => th.evalValueLang env arg).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ res, ⌜res = ([(.Ptr (ptr.widen none), cacheRawPtrTy), (.Int v1, .Int cacheU8IntTy),
          (.Int v2, .Int cacheU8IntTy)], self)⌝ }} := by
  have hinb0 : SpecInt.inBounds (ptr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
    simpa [Size.bytes, Size.ZERO] using hinb
  have hptr0 : ({ addr := ptr.addr + Size.ZERO.bytes, provenance := ptr.provenance } :
      ThinPointer (BasicProvenance Unit)) = ptr := by rcases ptr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  iintro _
  iapply (iwp_mapStateM_triple SpawnOblig NoErrPost tid self env (cachePtrExpr gname) (cacheConstU8 v1) (cacheConstU8 v2))
  have hgp := iwp_evalValue_constant_globalPointer (GF := GF) SpawnOblig NoErrPost tid (Ms := ⊤) self env
    { name := gname, offset := Size.ZERO } cacheRawPtrTy ptr hget hinb0
  rw [hptr0] at hgp
  iapply wpi_wand; · iapply hgp; itrivial
  iintro %r1 %hr1; rcases r1 with ⟨w1, th1⟩; cases hr1
  have hi1 := iwp_evalValue_constant_int (GF := GF) SpawnOblig NoErrPost tid (Ms := ⊤) self env v1 (.Int cacheU8IntTy)
  iapply wpi_wand; · iapply hi1; itrivial
  iintro %r2 %hr2; rcases r2 with ⟨w2, th2⟩; cases hr2
  have hi2 := iwp_evalValue_constant_int (GF := GF) SpawnOblig NoErrPost tid (Ms := ⊤) self env v2 (.Int cacheU8IntTy)
  iapply wpi_wand; · iapply hi2; itrivial
  iintro %r3 %hr3; rcases r3 with ⟨w3, th3⟩; cases hr3; ipureintro; rfl

private theorem frame_ret_pts_congr {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr1 fr2 : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (retTy : Ty)
    (hfunc : fr1.func = fr2.func) (hloc : fr1.locals.get fr1.func.ret = fr2.locals.get fr2.func.ret) :
    frame_ret_pts T env fr1 ret_ptr retTy ⊢@{IProp GF} frame_ret_pts T env fr2 ret_ptr retTy := by
  unfold frame_ret_pts; rw [hfunc] at hloc ⊢; rw [hloc]

end Helpers

/-! ## Section 2: Multi-Cache Outer Double-Checked Wrapper -/

section PromotedCacheOuter

/-- Tail of `appendPublishAndUnlock` (`MiniRust/Poly/Monomorphize.lean`): zero or more
`AtomicStore [flagPtr, 2] (.Local unitTmpLoc) (some nxtBb)` blocks (with `statements := []`),
ending at `unlockBb`. -/
inductive PromotedCachePublishTailWf (func : Function) (unitTmpLoc : LocalName)
    (unlockBb : BbName) : BbName → List GlobalName → Prop
  | nil (bb : BbName) : bb = unlockBb → PromotedCachePublishTailWf func unitTmpLoc unlockBb bb []
  | cons (bb nxtBb : BbName) (fName : GlobalName) (rest : List GlobalName) :
      func.blocks.get bb = some ⟨[], .Intrinsic .AtomicStore
        [cachePtrExpr fName, cacheConstU8 2] (.Local unitTmpLoc) (some nxtBb), .Regular⟩ →
      PromotedCachePublishTailWf func unitTmpLoc unlockBb nxtBb rest →
      PromotedCachePublishTailWf func unitTmpLoc unlockBb bb (fName :: rest)

/-- Exact CFG shape emitted by `appendPublishAndUnlock pubFlags lockName flagTmpLoc unitTmpLoc _ (cacheBb 5)`
in `MiniRust/Poly/Monomorphize.lean`: the first block releases `flagTmpLoc`, allocates `unitTmpLoc`,
and either publishes the first flag in `pubFlags` before stepping through `PromotedCachePublishTailWf`
to `unlockBb`, or (if `pubFlags = []`) unlocks `lockName` directly. -/
def PromotedCachePublishChainWf (func : Function) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (pubStartBb unlockBb : BbName)
    (pubFlags : List GlobalName) : Prop :=
  match pubFlags with
  | [] =>
      pubStartBb = unlockBb ∧
      func.blocks.get unlockBb = some ⟨[.StorageDead flagTmpLoc, .StorageLive unitTmpLoc],
        .Intrinsic .AtomicStore [cachePtrExpr lockName, cacheConstU8 0] (.Local unitTmpLoc) (some (cacheBb 5)),
        .Regular⟩
  | f0 :: rest =>
      (∃ nxtBb,
        func.blocks.get pubStartBb = some ⟨[.StorageDead flagTmpLoc, .StorageLive unitTmpLoc],
          .Intrinsic .AtomicStore [cachePtrExpr f0, cacheConstU8 2] (.Local unitTmpLoc) (some nxtBb), .Regular⟩ ∧
        PromotedCachePublishTailWf func unitTmpLoc unlockBb nxtBb rest) ∧
      func.blocks.get unlockBb = some ⟨[], .Intrinsic .AtomicStore
        [cachePtrExpr lockName, cacheConstU8 0] (.Local unitTmpLoc) (some (cacheBb 5)), .Regular⟩

/-- Well-formedness of a `ConstOrPromoted` outer wrapper function (`constOuterHeaderBlks` in
`LLBC/Poly/MonoSpecialSound.lean` + `appendPublishAndUnlock pubFlags` in
`MiniRust/Poly/Monomorphize.lean` + `fastRetBb = bb4` + `slowRetBb = bb5`). -/
structure PromotedCacheOuterWf (func : Function) (lockName flagName retBufName : GlobalName)
    (retTy : Ty) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (preStartBb pubStartBb unlockBb : BbName) (pubFlags : List GlobalName) : Prop where
  hargs : func.args = []
  hstart : func.start = cacheBb 0
  hret : func.ret = retLocal
  hloc_ret : func.locals.get retLocal = some retTy
  hloc_flag : func.locals.get flagTmpLoc = some (.Int cacheU8IntTy)
  hloc_unit : func.locals.get unitTmpLoc = some unitTy
  hdist_rf : retLocal ≠ flagTmpLoc
  hdist_ru : retLocal ≠ unitTmpLoc
  hdist_fu : flagTmpLoc ≠ unitTmpLoc
  hbb0 : func.blocks.get (cacheBb 0) = some ⟨[.StorageLive flagTmpLoc],
    .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 1)), .Regular⟩
  hbb1 : func.blocks.get (cacheBb 1) = some ⟨[],
    .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 2 (cacheBb 4)).2 (cacheBb 2), .Regular⟩
  hbb2 : func.blocks.get (cacheBb 2) = some ⟨[], .Intrinsic .AtomicCompareExchange
    [cachePtrExpr lockName, cacheConstU8 0, cacheConstU8 1] (.Local flagTmpLoc) (some (cacheBb 3)), .Regular⟩
  hbb3 : func.blocks.get (cacheBb 3) = some ⟨[],
    .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 preStartBb).2 (cacheBb 2), .Regular⟩
  hbb4 : func.blocks.get (cacheBb 4) = some ⟨
    [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load (.Deref (cachePtrExpr retBufName) retTy))],
    .Return, .Regular⟩
  hbb5 : func.blocks.get (cacheBb 5) = some ⟨
    [.StorageDead unitTmpLoc, .Assign (.Local retLocal) (.Load (.Deref (cachePtrExpr retBufName) retTy))],
    .Return, .Regular⟩
  hpubChain : PromotedCachePublishChainWf func lockName flagTmpLoc unitTmpLoc pubStartBb unlockBb pubFlags

/-- Per-entry resource ready to be published (`flag := 2`) in `appendPublishAndUnlock`:
- Left disjunct (`f = 1 ∨ f = 2`): already locally initialized under the lock (`staticInitLock_publish_flag_2`).
- Right disjunct (`0 → 2`): direct lazy-static initialization with either exclusive `retBuf` ownership
  (`staticInitLock_store_flag_2`) or already-persisted read-only `global_ro_pts` + `val_valid`
  (`staticInitLock_store_flag_2_ro`), alongside `e.P v`. -/
def cacheEntryReadyToPublish (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop((∃ f : Int, ⌜f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∨
    (cacheEntryFlagHalfTok T env e 0 ∗
      ∃ retBufPtr v,
        ⌜env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        (place_pts T env (cachePlace retBufPtr) (.own 1) v e.retTy ∨
          (global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
            val_valid T env v e.retTy)) ∗
        e.P v))

private theorem staticInitLock_publishReady_flag_2 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr : ThinPointer (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryReadyToPublish T env e ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e 2 }} := by
  unfold cacheEntryReadyToPublish
  iintro ⟨#Hinv, Hready⟩
  icases Hready with (⟨%f, %hf, Htok⟩ | ⟨Hfh, %retBufPtr, %v, %⟨hgetB, _⟩, (Hbuf | ⟨#Hro, #Hv⟩), #HP⟩)
  · iapply (staticInitLock_publish_flag_2 SpawnOblig TermPost tid self env N lockName caches e flagPtr f
      hmem hf hmax1 hgetF)
    isplitr; · iexact Hinv
    iexact Htok
  · iapply (staticInitLock_store_flag_2 SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr v
      hmem hmax1 hgetF hgetB)
    isplitr; · iexact Hinv
    isplitl [Hfh]; · iexact Hfh
    isplitl [Hbuf]; · iexact Hbuf
    iexact HP
  · iapply (staticInitLock_store_flag_2_ro SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr v
      hmem hmax1 hgetF hgetB)
    isplitr; · iexact Hinv
    isplitl [Hfh]; · iexact Hfh
    isplitr; · iexact Hro
    isplitr; · iexact Hv
    iexact HP

/-- Persistent Iris specification of the outer initialization region `preStartBb ->* pubStartBb`
(used by `fn_spec_promotedCacheOuter` and `promotedCache_spinlock`). -/
def promotedCacheOuterPrePost (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (retLocal flagTmpLoc : LocalName)
    (preStartBb pubStartBb : BbName) : IProp GF :=
  iprop(□ ∀ tid (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit))),
    ⌜fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = preStartBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ -∗
    staticInitLockInv T N env lockName caches -∗
    staticInitLockTok T env lockName -∗
    ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) -∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) -∗
    frame_ret_pts T env fr ret_ptr entry.retTy -∗
    (∀ fr',
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ pubEntries, cacheEntryReadyToPublish T env e) ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr' ret_ptr entry.retTy -∗
      exits pubStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
    cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up })

/-- `live_frame_ret_pts` variant of `promotedCacheOuterPrePost` (used by `live_fn_spec_promotedCacheOuter`). -/
def livePromotedCacheOuterPrePost (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (retLocal flagTmpLoc : LocalName)
    (preStartBb pubStartBb : BbName) : IProp GF :=
  iprop(□ ∀ tid (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit))),
    ⌜fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = preStartBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ -∗
    staticInitLockInv T N env lockName caches -∗
    staticInitLockTok T env lockName -∗
    ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) -∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) -∗
    live_frame_ret_pts T env fr ret_ptr entry.retTy -∗
    (∀ fr',
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ pubEntries, cacheEntryReadyToPublish T env e) ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      live_frame_ret_pts T env fr' ret_ptr entry.retTy -∗
      exits pubStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
    cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up })

instance promotedCacheOuterPrePost_persistent (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc : LocalName) (preStartBb pubStartBb : BbName) :
    Persistent (PROP := IProp GF) (promotedCacheOuterPrePost T env TermPost N func lockName
      caches pubEntries otherCaches entry retLocal flagTmpLoc preStartBb pubStartBb) := by
  unfold promotedCacheOuterPrePost; infer_instance

instance livePromotedCacheOuterPrePost_persistent (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc : LocalName) (preStartBb pubStartBb : BbName) :
    Persistent (PROP := IProp GF) (livePromotedCacheOuterPrePost T env TermPost N func lockName
      caches pubEntries otherCaches entry retLocal flagTmpLoc preStartBb pubStartBb) := by
  unfold livePromotedCacheOuterPrePost; infer_instance

private def promotedCacheOuterPrePost_extra (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (retLocal flagTmpLoc : LocalName)
    (preStartBb pubStartBb : BbName) (Extra : IProp GF) : IProp GF :=
  iprop(□ ∀ tid (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit))),
    ⌜fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = preStartBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ -∗
    staticInitLockInv T N env lockName caches -∗
    staticInitLockTok T env lockName -∗
    ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) -∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) -∗
    frame_ret_pts T env fr ret_ptr entry.retTy -∗
    Extra -∗
    (∀ fr',
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ pubEntries, cacheEntryReadyToPublish T env e) ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr' ret_ptr entry.retTy ∗ Extra -∗
      exits pubStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
    cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up })

private instance promotedCacheOuterPrePost_extra_persistent (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc : LocalName) (preStartBb pubStartBb : BbName) (Extra : IProp GF) :
    Persistent (PROP := IProp GF) (promotedCacheOuterPrePost_extra T env TermPost N func lockName
      caches pubEntries otherCaches entry retLocal flagTmpLoc preStartBb pubStartBb Extra) := by
  unfold promotedCacheOuterPrePost_extra; infer_instance

private theorem promotedCache_publishTail_wp {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (ret_ptr unitPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (retLocal unitTmpLoc : LocalName) (unlockBb : BbName)
    (hunit_wf : unitTy.Wf T env.prog) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hloc_unit : func.locals.get unitTmpLoc = some unitTy) :
    ∀ (tailEntries : List (PromotedCacheEntry GF)) (bb : BbName) (fr : StackFrame (BasicMem T)),
      (∀ e ∈ tailEntries, e ∈ caches) →
      PromotedCachePublishTailWf func unitTmpLoc unlockBb bb (tailEntries.map (·.flagName)) →
      fr.func = func →
      fr.next_block = bb →
      fr.next_stmt = 0 →
      fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr →
      staticInitLockInv T N env lockName caches ∗
        ([∗list] e ∈ tailEntries, cacheEntryReadyToPublish T env e) ∗
        place_pts_uninit T env (cachePlace unitPtr) (.own 1) unitTy ∗
        (∀ fr',
          ⌜fr'.func = func ∧
            fr'.stack_pop_action = fr.stack_pop_action ∧
            fr'.next_block = unlockBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = fr.extra ∧
            fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr⌝ ∗
          ([∗list] e ∈ tailEntries, cacheEntryLockTok T env e 2) ∗
          place_pts_uninit T env (cachePlace unitPtr) (.own 1) unitTy -∗
          cfg_region_wp env TermPost tid exits
            { stack := (callers ++ [caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro tailEntries
  induction tailEntries with
  | nil =>
    intro bb fr _ htail hfr_func hfr_bb hfr_stmt hfr_locs
    cases htail with
    | nil _ hbb_eq =>
      subst hbb_eq
      iintro ⟨_, _, Hu_uninit, HK⟩
      iapply HK
      isplitr; · ipureintro; exact ⟨hfr_func, rfl, hfr_bb, hfr_stmt, rfl, hfr_locs⟩
      isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      iexact Hu_uninit
  | cons ei rest ih =>
    intro bb fr hsub htail hfr_func hfr_bb hfr_stmt hfr_locs
    simp only [List.map_cons] at htail
    cases htail with
    | cons _ nxtBb _ _ hblk_ei htail_rest =>
      have hmem_ei : ei ∈ caches := hsub ei (List.mem_cons_self ..)
      have hsub_rest : ∀ e ∈ rest, e ∈ caches := fun e he => hsub e (List.mem_cons_of_mem _ he)
      iintro ⟨#Hinv, Hlist, Hu_uninit, HK⟩
      ihave Hinv_u := Hinv
      ieval (unfold staticInitLockInv) at Hinv_u
      icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
      obtain ⟨⟨flagPtr_i, hgetF_i, hinbF_i⟩, _⟩ := hentriesPtr ei hmem_ei
      icases (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryReadyToPublish T env e)).1 $$ Hlist with
        ⟨Hready_i, Hrest⟩
      let pubBlk : BasicBlock := ⟨[], .Intrinsic .AtomicStore
        [cachePtrExpr ei.flagName, cacheConstU8 2] (.Local unitTmpLoc) (some nxtBb), .Regular⟩
      have hblk_fr : fr.func.blocks.get fr.next_block = some pubBlk := by
        rw [hfr_func, hfr_bb]; exact hblk_ei
      have heq_fr : (fr.next_stmt == pubBlk.statements.len) = true := by rw [hfr_stmt]; rfl
      have hfty_u : fr.func.locals.get unitTmpLoc = some unitTy := by rw [hfr_func]; exact hloc_unit
      have hloc_u : fr.locals.get unitTmpLoc = some unitPtr := by
        rw [hfr_locs]; exact specMap_get_insertOnly_self _ _ _
      let th_cur : Thread (BasicMem T) :=
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
      let R_cur : IProp GF := iprop(
        staticInitLockInv T N env lockName caches ∗
        ([∗list] e ∈ rest, cacheEntryReadyToPublish T env e) ∗
        (∀ fr',
          ⌜fr'.func = func ∧
            fr'.stack_pop_action = fr.stack_pop_action ∧
            fr'.next_block = unlockBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = fr.extra ∧
            fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr⌝ ∗
          ([∗list] e ∈ ei :: rest, cacheEntryLockTok T env e 2) ∗
          place_pts_uninit T env (cachePlace unitPtr) (.own 1) unitTy -∗
          cfg_region_wp env TermPost tid exits
            { stack := (callers ++ [caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := up }))
      let Post_cur : Value (BasicProvenance Unit) → IProp GF := fun _ =>
        cacheEntryLockTok T env ei 2
      iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr up pubBlk
        .AtomicStore [cachePtrExpr ei.flagName, cacheConstU8 2] unitTmpLoc unitPtr unitTy nxtBb
        [(.Ptr (flagPtr_i.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)]
        iprop(staticInitLockInv T N env lockName caches ∗ cacheEntryReadyToPublish T env ei) R_cur Post_cur
        hblk_fr heq_fr rfl hfty_u hloc_u hunit_wf
        (iwp_evalArgs_ptr_u8_pc (threadWP env TermPost) tid th_cur env ei.flagName flagPtr_i 2 hgetF_i hinbF_i)
        (by
          iintro ⟨#Hi, Hready_in⟩
          ihave Hpub := staticInitLock_publishReady_flag_2 (threadWP env TermPost) NoErrPost tid th_cur env
            N lockName caches ei flagPtr_i hmem_ei hmax1 hgetF_i $$ [Hready_in]
          · isplitr; · iexact Hi
            iexact Hready_in
          iapply wpi_wand $$ Hpub
          iintro %r ⟨%hr, Htok_out⟩
          have hrf : r.2 = th_cur := congrArg Prod.snd hr
          have hvr : r.1 = unitValue := congrArg Prod.fst hr
          isplitr; · ipureintro; exact hrf
          isplitr; · rw [hvr]; iapply unit_val_valid_pc
          iexact Htok_out))
      inext
      isplitl [Hready_i]; · isr Hinv; iexact Hready_i
      isl Hu_uninit
      isplitl [Hrest HK]; · isr Hinv; isl Hrest; iexact HK
      iintro %v_u Htok_2 Hu_pts ⟨#Hinv2, Hrest2, HK2⟩
      ihave Hu_uninit2 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) v_u unitTy) $$ Hu_pts
      let fr_nxt : StackFrame (BasicMem T) := fr.jumpToBlock nxtBb
      iapply (ih nxtBb fr_nxt hsub_rest htail_rest hfr_func rfl rfl hfr_locs)
      isr Hinv2; isl Hrest2; isl Hu_uninit2
      iintro %fr' ⟨%hfr', Hrest_2, Hu_end⟩
      iapply HK2
      isplitr; · ipureintro; exact hfr'
      isplitl [Htok_2 Hrest_2]
      · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryLockTok T env e 2)).2
        isl Htok_2; iexact Hrest_2
      iexact Hu_end

private theorem promotedCache_pub_to_slowRetBb_extra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr lockPtr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (flagTmpId : AllocId) (flagTmpSz : Size) (flagTmpAl : Align)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (Extra : IProp GF)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hval0 : Target.validSize T Size.ZERO = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr)
    (hinbL : SpecInt.inBounds lockPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay_flag : (Ty.Int cacheU8IntTy).layout? T = some (.Sized flagTmpSz flagTmpAl))
    (hprov_flag : flagTmpPtr.provenance = some (flagTmpId, ()))
    (hfr_func : fr.func = func) (hfr_spa : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : fr.next_block = pubStartBb) (hfr_stmt : fr.next_stmt = 0)
    (hfr_locs : fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ pubEntries, cacheEntryReadyToPublish T env e) ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr flagTmpSz flagTmpAl ∗
      alloc_alive (T := T) flagTmpId .Stack flagTmpSz (.own 1) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗
      Extra ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        entry.P ret_val -∗ Extra -∗
        place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  intro exits
  cases pubEntries with
  | nil => cases hmem_pub
  | cons e0 restEntries =>
    have hpubChain := hwf.hpubChain
    simp only [PromotedCachePublishChainWf, List.map_cons] at hpubChain
    obtain ⟨⟨nxtBb, hblk_p0, htail⟩, hunlock_blk⟩ := hpubChain
    have hmem_e0 : e0 ∈ caches :=
      hperm_caches.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_cons_self ..)))
    have hsub_rest : ∀ e ∈ restEntries, e ∈ caches := fun e he =>
      hperm_caches.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ he)))
    iintro ⟨#Hinv, #Hderef, HL_tok, HpubList, HotherList, #Hfinfo, Hfalive, Hfuninit, Hret_pts, Hcret, Hextra, Hcont⟩
    ihave Hinv_u := Hinv
    ieval (unfold staticInitLockInv) at Hinv_u
    icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
    obtain ⟨⟨flagPtr_0, hgetF_0, hinbF_0⟩, _⟩ := hentriesPtr e0 hmem_e0
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryReadyToPublish T env e)).1 $$ HpubList with
      ⟨Hready_0, HrestList⟩
    let pubBlk : BasicBlock := ⟨[.StorageDead flagTmpLoc, .StorageLive unitTmpLoc],
      .Intrinsic .AtomicStore [cachePtrExpr e0.flagName, cacheConstU8 2] (.Local unitTmpLoc) (some nxtBb), .Regular⟩
    let unlockBlk : BasicBlock := ⟨[], .Intrinsic .AtomicStore
      [cachePtrExpr lockName, cacheConstU8 0] (.Local unitTmpLoc) (some (cacheBb 5)), .Regular⟩
    have hblk_p : fr.func.blocks.get fr.next_block = some pubBlk := by
      rw [hfr_func, hfr_bb]; exact hblk_p0
    have hne_p0 : (fr.next_stmt == pubBlk.statements.len) = false := by rw [hfr_stmt]; rfl
    have hst_p0 : pubBlk.statements.indexAtM fr.next_stmt = .ret (.StorageDead flagTmpLoc) := by
      rw [hfr_stmt]; rfl
    have hnot_ret_f : ∀ p ∈ (SpecMap.mk [(retLocal, ret_ptr)]).entries, p.1 ≠ flagTmpLoc := by
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_rf
    have hrem_flag : fr.locals.remove flagTmpLoc = (some flagTmpPtr, ⟨[(retLocal, ret_ptr)]⟩) := by
      rw [hfr_locs]; exact specMap_remove_insertOnly_self_pc _ _ _ hnot_ret_f
    have hfty_flag : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hfr_func]; exact hwf.hloc_flag
    rw [show (callers ++ [caller_fr, fr] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr] by simp]
    iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr up pubBlk _ hblk_p hne_p0 hst_p0)
    inext
    ihave Hsd := iwp_storageDead_tmp_pc (threadWP env TermPost) NoErrPost tid
      { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
      env (callers ++ [caller_fr]) fr flagTmpLoc (.Int cacheU8IntTy) flagTmpSz flagTmpAl
      flagTmpPtr ⟨[(retLocal, ret_ptr)]⟩ flagTmpId rfl
      hfty_flag hlay_flag hrem_flag hprov_flag $$ [Hfinfo Hfalive Hfuninit]
    · pc_frame
    iapply wpi_wand $$ Hsd; iintro %th_p1 %hth_p1; subst hth_p1
    iexists (callers ++ [caller_fr]), { fr with locals := ⟨[(retLocal, ret_ptr)]⟩ }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    let fr_p1 : StackFrame (BasicMem T) := { fr with locals := ⟨[(retLocal, ret_ptr)]⟩, next_stmt := fr.next_stmt + 1 }
    have hblk_p1 : fr_p1.func.blocks.get fr_p1.next_block = some pubBlk := hblk_p
    have hne_p1 : (fr_p1.next_stmt == pubBlk.statements.len) = false := by change (fr.next_stmt + 1 == 2) = false; rw [hfr_stmt]; rfl
    have hst_p1 : pubBlk.statements.indexAtM fr_p1.next_stmt = .ret (.StorageLive unitTmpLoc) := by change pubBlk.statements.indexAtM (fr.next_stmt + 1) = _; rw [hfr_stmt]; rfl
    have hfty_unit : fr_p1.func.locals.get unitTmpLoc = some unitTy := by change fr.func.locals.get unitTmpLoc = _; rw [hfr_func]; exact hwf.hloc_unit
    iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_p1 up pubBlk _ hblk_p1 hne_p1 hst_p1)
    inext
    have hrem_unit_p1 : fr_p1.locals.remove unitTmpLoc = (none, ⟨[(retLocal, ret_ptr)]⟩) := by
      rw [show fr_p1.locals = ⟨[(retLocal, ret_ptr)]⟩ from rfl]
      refine specMap_remove_not_mem_pc _ _ fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_ru
    ihave Hsl := iwp_storageLive_tmp_pc (threadWP env TermPost) NoErrPost tid
      { stack := (callers ++ [caller_fr]) ++ [fr_p1], state := .Enabled, unwind_payloads := up }
      env (callers ++ [caller_fr]) fr_p1 unitTmpLoc unitTy Size.ZERO Align.ONE
      ⟨[(retLocal, ret_ptr)]⟩ rfl hfty_unit (unitTy_layout?_pc T) hrem_unit_p1 hval0 $$ []
    · itrivial
    iapply wpi_wand $$ Hsl
    iintro %th_p2' ⟨%unitId, %unitPtr, ⟨%hprov_unit, %_, %_, %hth_p2'⟩, #Huinfo, Hualive, Huuninit⟩
    subst hth_p2'
    iexists (callers ++ [caller_fr]), { fr_p1 with locals := fr_p1.locals.insertOnly unitTmpLoc unitPtr }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    let fr_p2 : StackFrame (BasicMem T) := { fr_p1 with locals := fr_p1.locals.insertOnly unitTmpLoc unitPtr, next_stmt := fr_p1.next_stmt + 1 }
    have hblk_p2 : fr_p2.func.blocks.get fr_p2.next_block = some pubBlk := hblk_p
    have heq_p2 : (fr_p2.next_stmt == pubBlk.statements.len) = true := by change (fr.next_stmt + 1 + 1 == 2) = true; rw [hfr_stmt]; rfl
    have hloc_unit_p2 : fr_p2.locals.get unitTmpLoc = some unitPtr := specMap_get_insertOnly_self _ _ _
    have hret_loc_eq : fr.locals.get fr.func.ret = fr_p2.locals.get fr_p2.func.ret := by
      change fr.locals.get fr.func.ret = ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr).get fr.func.ret
      rw [hfr_func, hwf.hret, hfr_locs, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm, specMap_get_insertOnly_ne _ hwf.hdist_ru.symm]
    let th_p2 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_p2], state := .Enabled, unwind_payloads := up }
    let K_cont : IProp GF := iprop(∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      entry.P ret_val -∗ Extra -∗ place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
      threadWP env TermPost tid caller_th')
    let R_p2 : IProp GF := iprop(
      staticInitLockInv T N env lockName caches ∗ cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ restEntries, cacheEntryReadyToPublish T env e) ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      alloc_info (T := T) unitId .Stack unitPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := T) unitId .Stack Size.ZERO (.own 1) ∗
      frame_ret_pts T env fr_p2 ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K_cont)
    iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr_p2 up pubBlk
      .AtomicStore [cachePtrExpr e0.flagName, cacheConstU8 2] unitTmpLoc unitPtr unitTy nxtBb
      [(.Ptr (flagPtr_0.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)]
      iprop(staticInitLockInv T N env lockName caches ∗ cacheEntryReadyToPublish T env e0)
      R_p2 (fun _ => cacheEntryLockTok T env e0 2) hblk_p2 heq_p2 rfl hfty_unit hloc_unit_p2 hunit_wf
      (iwp_evalArgs_ptr_u8_pc (threadWP env TermPost) tid th_p2 env e0.flagName flagPtr_0 2 hgetF_0 hinbF_0)
      (by
        iintro ⟨#Hi, Hready_in⟩
        ihave Hpub := staticInitLock_publishReady_flag_2 (threadWP env TermPost) NoErrPost tid th_p2 env
          N lockName caches e0 flagPtr_0 hmem_e0 hmax1 hgetF_0 $$ [Hready_in]
        · pc_frame
        iapply wpi_wand $$ Hpub; iintro %r ⟨%hr, Htok_out⟩
        have hrf : r.2 = th_p2 := congrArg Prod.snd hr
        have hvr : r.1 = unitValue := congrArg Prod.fst hr
        isplitr; · ipureintro; exact hrf
        isplitr; · rw [hvr]; iapply unit_val_valid_pc
        iexact Htok_out))
    inext
    ihave Hret_pts := (frame_ret_pts_congr env fr fr_p2 ret_ptr entry.retTy rfl hret_loc_eq) $$ Hret_pts
    isplitl [Hready_0]; · isr Hinv; iexact Hready_0
    isl Huuninit
    isplitl [HL_tok HrestList HotherList Hualive Hret_pts Hcret Hextra Hcont]
    · isr Hinv; isr Hderef; isl HL_tok; isl HrestList; isl HotherList
      isr Huinfo; isl Hualive; isl Hret_pts; isl Hcret; isl Hextra; iexact Hcont
    iintro %v_p2 Htok_0_2 Hu_pts ⟨#Hinv2, #Hderef2, HL_tok2, HrestList2, HotherList2, #Huinfo2, Hualive2, Hret_pts2, Hcret2, Hextra2, Hcont2⟩
    ihave Hu_uninit2 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) v_p2 unitTy) $$ Hu_pts
    let fr_nxt : StackFrame (BasicMem T) := fr_p2.jumpToBlock nxtBb
    iapply (promotedCache_publishTail_wp hwide env TermPost tid exits callers caller_fr
      ret_ptr unitPtr up N func lockName caches retLocal unitTmpLoc unlockBb hunit_wf hmax1
      hwf.hloc_unit restEntries nxtBb fr_nxt hsub_rest htail hfr_func rfl rfl rfl)
    isr Hinv2; isl HrestList2; isl Hu_uninit2
    iintro %fr_u ⟨⟨%huf, %huspa, %hunb, %hustmt, %huex, %hulocs⟩, Hrest_done, Hu_uninit3⟩
    have hpub_all : cacheEntryLockTok T env e0 2 ∗ ([∗list] e ∈ restEntries, cacheEntryLockTok T env e 2) ⊢@{IProp GF}
        ([∗list] e ∈ e0 :: restEntries, cacheEntryLockTok T env e 2) :=
      (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryLockTok T env e 2)).2
    ihave Hpub_2 := hpub_all $$ [Htok_0_2 Hrest_done]
    · isl Htok_0_2; iexact Hrest_done
    icases (cacheBundle_extract_mem (fun e => cacheEntryLockTok T env e 2) hmem_pub) $$ Hpub_2 with ⟨Hentry_2, Hpub_back⟩
    icases (cacheEntryLockTok_published_witness env entry 2 (Or.inr rfl)) $$ Hentry_2 with
      ⟨Hentry_2', %retBufPtr_pub, %v_pub, %⟨hgetB_pub, hinbB_pub⟩, #Hro_pub, #Hv_pub, #HP_pub⟩
    ihave Hpub_2' := Hpub_back $$ Hentry_2'
    have hweaken : ([∗list] e ∈ e0 :: restEntries, cacheEntryLockTok T env e 2) ⊢@{IProp GF}
        ([∗list] e ∈ e0 :: restEntries, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) :=
      BigSepL.bigSepL_mono fun {_ e} _ => (by
        istart; iintro Htok; iexists 2; isplitr; · ipureintro; exact Or.inr (Or.inr rfl)
        iexact Htok
        : cacheEntryLockTok T env e 2 ⊢@{IProp GF} iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f))
    ihave Hpub_w := hweaken $$ Hpub_2'
    ihave Hfull_bundle := (cacheBundle_perm (fun e =>
      iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f)) hperm_caches.symm).1 $$ [Hpub_w HotherList2]
    · iapply (cacheBundle_append_iff _ (e0 :: restEntries) otherCaches).2; isl Hpub_w; iexact HotherList2
    have hblk_u : fr_u.func.blocks.get fr_u.next_block = some unlockBlk := by rw [huf, hunb]; exact hunlock_blk
    have heq_u : (fr_u.next_stmt == unlockBlk.statements.len) = true := by rw [hustmt]; rfl
    have hfty_u_end : fr_u.func.locals.get unitTmpLoc = some unitTy := by rw [huf]; exact hwf.hloc_unit
    have hloc_u_end : fr_u.locals.get unitTmpLoc = some unitPtr := by rw [hulocs]; exact specMap_get_insertOnly_self _ _ _
    let th_u : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_u], state := .Enabled, unwind_payloads := up }
    let R_u : IProp GF := iprop(
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      alloc_info (T := T) unitId .Stack unitPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := T) unitId .Stack Size.ZERO (.own 1) ∗
      frame_ret_pts T env fr_u ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K_cont)
    iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr_u up unlockBlk
      .AtomicStore [cachePtrExpr lockName, cacheConstU8 0] unitTmpLoc unitPtr unitTy (cacheBb 5)
      [(.Ptr (lockPtr.widen none), cacheRawPtrTy), (.Int 0, .Int cacheU8IntTy)]
      iprop(staticInitLockInv T N env lockName caches ∗ staticInitLockTok T env lockName ∗
        ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f))
      R_u (fun _ => emp) hblk_u heq_u rfl hfty_u_end hloc_u_end hunit_wf
      (iwp_evalArgs_ptr_u8_pc (threadWP env TermPost) tid th_u env lockName lockPtr 0 hgetL hinbL)
      (by
        iintro ⟨#Hi, HL_t, Hbun⟩
        ihave Hrel := staticInitLock_release (threadWP env TermPost) NoErrPost tid th_u env
          N lockName caches lockPtr hmax1 hgetL $$ [HL_t Hbun]
        · isr Hi; isl HL_t; iexact Hbun
        iapply wpi_wand $$ Hrel; iintro %r %hr
        have hrf : r.2 = th_u := congrArg Prod.snd hr
        have hvr : r.1 = unitValue := congrArg Prod.fst hr
        isplitr; · ipureintro; exact hrf
        isplitr; · rw [hvr]; iapply unit_val_valid_pc
        itrivial))
    inext
    ihave Hret_pts2 := (frame_ret_pts_congr env fr_p2 fr_u ret_ptr entry.retTy
      (by change fr.func = fr_u.func; rw [hfr_func, huf])
      (by change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr).get fr.func.ret = fr_u.locals.get fr_u.func.ret
          rw [hfr_func, huf, hulocs])) $$ Hret_pts2
    isplitl [HL_tok2 Hfull_bundle]; · isr Hinv2; isl HL_tok2; iexact Hfull_bundle
    isl Hu_uninit3
    isplitl [Hualive2 Hret_pts2 Hcret2 Hextra2 Hcont2]
    · isr Hderef2; isr Huinfo2; isl Hualive2; isl Hret_pts2; isl Hcret2; isl Hextra2; iexact Hcont2
    iintro %v_end _ Hu_pts2 ⟨#Hderef3, #Huinfo3, Hualive3, Hret_pts3, Hcret3, Hextra3, Hcont3⟩
    ihave Hu_uninit_end := (place_pts_to_uninit (GF := GF) T env _ (.own 1) v_end unitTy) $$ Hu_pts2
    let fr_5 : StackFrame (BasicMem T) := fr_u.jumpToBlock (cacheBb 5)
    have hrem_unit_5 : fr_5.locals.remove unitTmpLoc = (some unitPtr, ⟨[(retLocal, ret_ptr)]⟩) := by
      change fr_u.locals.remove unitTmpLoc = _; rw [hulocs]
      refine specMap_remove_insertOnly_self_pc _ _ _ fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_ru
    have hfr_spa_u : fr_5.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := by
      change fr_u.stack_pop_action = _; rw [huspa]; exact hfr_spa
    ihave Hret_pts3 := (frame_ret_pts_congr env fr_u { fr_5 with locals := ⟨[(retLocal, ret_ptr)]⟩ } ret_ptr entry.retTy rfl
      (by change fr_u.locals.get fr_u.func.ret = (SpecMap.mk [(retLocal, ret_ptr)]).get fr_u.func.ret
          rw [huf, hwf.hret, hulocs, specMap_get_insertOnly_ne _ hwf.hdist_ru.symm])) $$ Hret_pts3
    iapply (promotedCache_retBb_wp_extra hwide env TermPost tid callers caller_fr fr_5 nb ub
      caller_ret_ptr ret_ptr retBufPtr_pub unitPtr up func entry.retBufName entry.retTy unitTy
      Size.ZERO Align.ONE unitId retLocal unitTmpLoc (cacheBb 5) v_pub entry.P Extra
      hwf.hret hwf.hloc_ret hwf.hloc_unit (unitTy_layout?_pc T) hret_wf
      hwf.hbb5 huf hfr_spa_u rfl rfl hrem_unit_5 hprov_unit hgetB_pub hinbB_pub)
    pc_frame

private theorem promotedCache_pub_to_slowRetBb {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr lockPtr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (flagTmpId : AllocId) (flagTmpSz : Size) (flagTmpAl : Align)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hval0 : Target.validSize T Size.ZERO = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr)
    (hinbL : SpecInt.inBounds lockPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay_flag : (Ty.Int cacheU8IntTy).layout? T = some (.Sized flagTmpSz flagTmpAl))
    (hprov_flag : flagTmpPtr.provenance = some (flagTmpId, ()))
    (hfr_func : fr.func = func) (hfr_spa : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : fr.next_block = pubStartBb) (hfr_stmt : fr.next_stmt = 0)
    (hfr_locs : fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ pubEntries, cacheEntryReadyToPublish T env e) ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr flagTmpSz flagTmpAl ∗
      alloc_alive (T := T) flagTmpId .Stack flagTmpSz (.own 1) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        entry.P ret_val -∗
        place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  intro exits
  iintro ⟨#Hinv, #Hderef, HL_tok, HpubList, HotherList, #Hfinfo, Hfalive, Hfuninit, Hret_pts, Hcret, Hcont⟩
  iapply (promotedCache_pub_to_slowRetBb_extra hwide env TermPost tid callers caller_fr fr nb ub
    caller_ret_ptr ret_ptr lockPtr flagTmpPtr up N func lockName caches pubEntries otherCaches entry
    flagTmpId flagTmpSz flagTmpAl retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb emp
    hwf hmem_pub hperm_caches hret_wf hunit_wf hval0 hmax1 hgetL hinbL hlay_flag hprov_flag
    hfr_func hfr_spa hfr_bb hfr_stmt hfr_locs)
  isr Hinv; isr Hderef; isl HL_tok; isl HpubList; isl HotherList; isr Hfinfo
  isl Hfalive; isl Hfuninit; isl Hret_pts; isl Hcret
  isplitr; · itrivial
  iintro %rv %cth %hj HP _ Hcr
  iapply Hcont $$ [] HP Hcr; ipureintro; exact hj

private theorem promotedCache_spinlock_extra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr0 : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr lockPtr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (flagTmpId : AllocId) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (preStartBb pubStartBb unlockBb : BbName) (Extra : IProp GF)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hval0 : Target.validSize T Size.ZERO = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr)
    (hinbL : SpecInt.inBounds lockPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hprov_flag : flagTmpPtr.provenance = some (flagTmpId, ()))
    (hfr_func : fr0.func = func) (hfr_spa : fr0.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : fr0.next_block = cacheBb 2) (hfr_stmt : fr0.next_stmt = 0) (hfr_extra : fr0.extra = ())
    (hfr_locs : fr0.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheOuterPrePost_extra T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb Extra ∗
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr0 ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗
      Extra ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        entry.P ret_val -∗ Extra -∗ place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := up } := by
  intro exits
  let K : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    entry.P ret_val -∗ Extra -∗ place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
    threadWP env TermPost tid caller_th')
  let Inv : Thread (BasicMem T) → IProp GF := fun th => iprop(∃ fr : StackFrame (BasicMem T),
    ⌜th = { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } ∧
      fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = cacheBb 2 ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
    alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
    alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
    frame_ret_pts T env fr ret_ptr entry.retTy ∗
    place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K)
  iintro ⟨#Hinv, #Hderef, #HprePost, #Hfinfo, Hfalive, Hfuninit, Hret_pts, Hcret, Hextra, Hcont⟩
  iapply (cfg_region_wp_loop env TermPost tid (cacheBb 2) Inv exits)
  · imodintro
    iintro %th %hcur_bb ⟨%fr, ⟨%hth_eq, %hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs⟩,
      #Hfinfo_l, Hfalive, Hfuninit, Hret_pts, Hcret, Hextra, Hcont⟩ HIH
    subst th
    let bb2Blk : BasicBlock := ⟨[], .Intrinsic .AtomicCompareExchange
      [cachePtrExpr lockName, cacheConstU8 0, cacheConstU8 1] (.Local flagTmpLoc) (some (cacheBb 3)), .Regular⟩
    let bb3Blk : BasicBlock := ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 preStartBb).2 (cacheBb 2), .Regular⟩
    have hblk2 : fr.func.blocks.get fr.next_block = some bb2Blk := by
      rw [hff, hfbb]; exact hwf.hbb2
    have heq2 : (fr.next_stmt == bb2Blk.statements.len) = true := by rw [hfstmt]; rfl
    have hfty2 : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by
      rw [hff]; exact hwf.hloc_flag
    have hloc2 : fr.locals.get flagTmpLoc = some flagTmpPtr := by
      rw [hflocs]; exact specMap_get_insertOnly_self _ _ _
    let th2 : Thread (BasicMem T) :=
      { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
    let R_s2 : IProp GF := iprop(
      (∀ th', ⌜th'.curBlock? = some (cacheBb 2)⌝ -∗ Inv th' -∗ cfg_region_wp env TermPost tid exits th') ∗
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      frame_ret_pts T env fr ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K)
    let Post_s2 : Value (BasicProvenance Unit) → IProp GF := fun v => iprop(
      ∃ oldVal : Int, ⌜v = .Int oldVal ∧ (oldVal = 0 ∨ oldVal = 1)⌝ ∗
        (⌜oldVal = 0⌝ -∗
          staticInitLockTok T env lockName ∗
          ▷ ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f)))
    iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr up bb2Blk
      .AtomicCompareExchange [cachePtrExpr lockName, cacheConstU8 0, cacheConstU8 1]
      flagTmpLoc flagTmpPtr (.Int cacheU8IntTy) (cacheBb 3)
      [(.Ptr (lockPtr.widen none), cacheRawPtrTy), (.Int 0, .Int cacheU8IntTy), (.Int 1, .Int cacheU8IntTy)]
      (staticInitLockInv T N env lockName caches) R_s2 Post_s2
      hblk2 heq2 rfl hfty2 hloc2 hu8_wf
      (iwp_evalArgs_ptr_u8_u8_pc (threadWP env TermPost) tid th2 env lockName lockPtr 0 1 hgetL hinbL)
      (by
        iintro #Hi
        ihave Hcas := staticInitLock_tryAcquire (threadWP env TermPost) NoErrPost tid th2 env
          N lockName caches lockPtr hmax1 hgetL $$ Hi
        iapply wpi_wand $$ Hcas
        iintro %r ⟨%oldVal, ⟨%hr, %hold⟩, Htok_l⟩
        have hrf : r.2 = th2 := congrArg Prod.snd hr
        have hvr : r.1 = .Int oldVal := congrArg Prod.fst hr
        isplitr; · ipureintro; exact hrf
        isplitr; · unfold val_valid; rw [hvr]; ipureintro; exact u8_canRepresent_of_cases (by rcases hold with rfl | rfl <;> simp)
        iexists oldVal; isplitr; · ipureintro; exact ⟨hvr, hold⟩
        iexact Htok_l))
    inext
    isr Hinv; isl Hfuninit
    isplitl [HIH Hfalive Hret_pts Hcret Hextra Hcont]
    · isl HIH; isr Hfinfo_l; isl Hfalive; isl Hret_pts; isl Hcret; isl Hextra; iexact Hcont
    iintro %v2 ⟨%oldVal, ⟨%hv2, %hold⟩, Htok_later⟩ Hfpts ⟨HIH, #Hfinfo2c, Hfalive, Hret_pts, Hcret, Hextra, Hcont⟩
    subst v2
    let fr3 : StackFrame (BasicMem T) := fr.jumpToBlock (cacheBb 3)
    have hblk3 : fr3.func.blocks.get fr3.next_block = some bb3Blk := by
      change fr.func.blocks.get (cacheBb 3) = _; rw [hff]; exact hwf.hbb3
    have heq3 : (fr3.next_stmt == bb3Blk.statements.len) = true := rfl
    have hfty3 : fr3.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := hfty2
    have hloc3 : fr3.locals.get flagTmpLoc = some flagTmpPtr := hloc2
    rcases hold with rfl | rfl
    · -- CAS succeeded (`oldVal = 0`): jump to `preStartBb`
      let R3 : IProp GF := iprop(
        staticInitLockTok T env lockName ∗
        ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
        alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
        alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
        frame_ret_pts T env fr3 ret_ptr entry.retTy ∗
        place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K)
      iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr3 up bb3Blk
        flagTmpLoc flagTmpPtr (SpecMap.empty.insert 0 preStartBb).2 (cacheBb 2) 0
        hblk3 heq3 rfl hfty3 hloc3 hu8_wf R3)
      isl Hfpts
      isplitl [Htok_later Hfalive Hret_pts Hcret Hextra Hcont]
      · icases Htok_later $$ [] with ⟨HL_tok, Hbundle_later⟩
        · ipureintro; rfl
        inext
        ihave Hret_pts := (frame_ret_pts_congr env fr fr3 ret_ptr entry.retTy rfl rfl) $$ Hret_pts
        isl HL_tok; isl Hbundle_later; isr Hfinfo2c; isl Hfalive; isl Hret_pts; isl Hcret; isl Hextra; iexact Hcont
      inext
      iintro ⟨Hfpts, HL_tok, Hbundle, #Hfinfo3, Hfalive, Hret_pts, Hcret, Hextra, Hcont⟩
      ihave Hfuninit3 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int 0) (.Int cacheU8IntTy)) $$ Hfpts
      have hsw0 : ((SpecMap.empty.insert (0 : Int) preStartBb).2.get 0).getD (cacheBb 2) = preStartBb := by
        change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 preStartBb).get 0) (cacheBb 2) = _
        rw [specMap_get_insertOnly_self]; rfl
      rw [hsw0]
      let fr_pre : StackFrame (BasicMem T) := fr3.jumpToBlock preStartBb
      have hth_pre :
          ({ stack := (callers ++ [caller_fr]) ++ [fr_pre], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem T)) =
          { stack := callers ++ [caller_fr, fr_pre], state := .Enabled, unwind_payloads := up } := by simp
      rw [hth_pre]
      let exits_pre : BbName → Thread (BasicMem T) → IProp GF := fun bb th' => iprop(
        ⌜bb = pubStartBb⌝ ∗
        (∃ fr',
          ⌜th' = { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up } ∧
            fr'.func = func ∧
            fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
            fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
            fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
          staticInitLockTok T env lockName ∗
          ([∗list] e ∈ pubEntries, cacheEntryReadyToPublish T env e) ∗
          ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
          place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
          frame_ret_pts T env fr' ret_ptr entry.retTy ∗ Extra))
      iapply (cfg_region_wp_seq env TermPost tid exits_pre exits
        { stack := callers ++ [caller_fr, fr_pre], state := .Enabled, unwind_payloads := up })
      isplitl [HL_tok Hbundle Hfuninit3 Hret_pts Hextra]
      · ieval (unfold promotedCacheOuterPrePost_extra) at HprePost
        ihave Hret_pts := (frame_ret_pts_congr env fr3 fr_pre ret_ptr entry.retTy rfl rfl) $$ Hret_pts
        iapply HprePost $$ %tid %exits_pre %callers %caller_fr %fr_pre %nb %ub %caller_ret_ptr %ret_ptr %flagTmpPtr %up
          [] [Hinv] [HL_tok] [Hbundle] [Hfuninit3] [Hret_pts] [Hextra]
        · ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩
        · iexact Hinv
        · iexact HL_tok
        · iexact Hbundle
        · iexact Hfuninit3
        · iexact Hret_pts
        · iexact Hextra
        · iintro %fr' ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6⟩, HL', Hpub', Hoth', Hfun', Hret', Hextra'⟩
          isplitr; · ipureintro; rfl
          iexists fr'; isplitr; (· ipureintro; exact ⟨rfl, h1, h2, h3, h4, h5, h6⟩)
          isl HL'; isl Hpub'; isl Hoth'; isl Hfun'; isl Hret'; iexact Hextra'
      · iintro %bb %th_pub %_ ⟨%hbb_pub, %fr', ⟨%hth_pub, %h1, %h2, %h3, %h4, %h5, %h6⟩,
          HL', Hpub', Hoth', Hfun', Hret', Hextra'⟩
        subst th_pub
        iapply (promotedCache_pub_to_slowRetBb_extra hwide env TermPost tid callers caller_fr fr' nb ub
          caller_ret_ptr ret_ptr lockPtr flagTmpPtr up N func lockName caches pubEntries otherCaches entry
          flagTmpId (Size.fromBytesConst 1) Align.ONE retLocal flagTmpLoc unitTmpLoc
          preStartBb pubStartBb unlockBb Extra hwf hmem_pub hperm_caches hret_wf hunit_wf hval0 hmax1
          hgetL hinbL (u8_layout?_pc T) hprov_flag h1 h2 h3 h4 h6)
        isr Hinv; isr Hderef; isl HL'; isl Hpub'; isl Hoth'
        isr Hfinfo3; isl Hfalive; isl Hfun'; isl Hret'; isl Hcret; isl Hextra'; iexact Hcont
    · -- CAS failed (`oldVal = 1`): loop back to `bb2`
      let R3 : IProp GF := iprop(
        (∀ th', ⌜th'.curBlock? = some (cacheBb 2)⌝ -∗ Inv th' -∗ cfg_region_wp env TermPost tid exits th') ∗
        alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
        alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
        frame_ret_pts T env fr3 ret_ptr entry.retTy ∗
        place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K)
      iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr3 up bb3Blk
        flagTmpLoc flagTmpPtr (SpecMap.empty.insert 0 preStartBb).2 (cacheBb 2) 1
        hblk3 heq3 rfl hfty3 hloc3 hu8_wf R3)
      isl Hfpts
      isplitl [HIH Hfalive Hret_pts Hcret Hextra Hcont]
      · inext
        ihave Hret_pts := (frame_ret_pts_congr env fr fr3 ret_ptr entry.retTy rfl rfl) $$ Hret_pts
        isl HIH; isr Hfinfo2c; isl Hfalive; isl Hret_pts; isl Hcret; isl Hextra; iexact Hcont
      inext
      iintro ⟨Hfpts, HIH, #Hfinfo3, Hfalive, Hret_pts, Hcret, Hextra, Hcont⟩
      ihave Hfuninit3 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int 1) (.Int cacheU8IntTy)) $$ Hfpts
      have hsw1 : ((SpecMap.empty.insert (0 : Int) preStartBb).2.get 1).getD (cacheBb 2) = cacheBb 2 := by
        change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 preStartBb).get 1) (cacheBb 2) = _
        rw [specMap_get_insertOnly_ne _ (by decide)]; rfl
      rw [hsw1]
      let fr_loop : StackFrame (BasicMem T) := fr3.jumpToBlock (cacheBb 2)
      iapply HIH
      · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
      · iexists fr_loop
        isplitr; · ipureintro; exact ⟨rfl, hff, hfspa, rfl, rfl, hfex, hflocs⟩
        ihave Hret_pts := (frame_ret_pts_congr env fr3 fr_loop ret_ptr entry.retTy rfl rfl) $$ Hret_pts
        pc_frame
  · ipureintro
    rw [← hfr_bb]
    exact Thread.curBlock?_append_singleton _ _ _ _
  · iexists fr0
    isplitr; · ipureintro; exact ⟨rfl, hfr_func, hfr_spa, hfr_bb, hfr_stmt, hfr_extra, hfr_locs⟩
    isr Hfinfo; isl Hfalive; isl Hfuninit; isl Hret_pts; isl Hcret; isl Hextra; iexact Hcont

private theorem promotedCache_spinlock {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr0 : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr lockPtr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (flagTmpId : AllocId) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (preStartBb pubStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hval0 : Target.validSize T Size.ZERO = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr)
    (hinbL : SpecInt.inBounds lockPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hprov_flag : flagTmpPtr.provenance = some (flagTmpId, ()))
    (hfr_func : fr0.func = func) (hfr_spa : fr0.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : fr0.next_block = cacheBb 2) (hfr_stmt : fr0.next_stmt = 0) (hfr_extra : fr0.extra = ())
    (hfr_locs : fr0.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheOuterPrePost T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb ∗
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr0 ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        entry.P ret_val -∗ place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := up } := by
  intro exits
  iintro ⟨#Hinv, #Hderef, #HprePost, #Hfinfo, Hfalive, Hfuninit, Hret_pts, Hcret, Hcont⟩
  iapply (promotedCache_spinlock_extra hwide env TermPost tid callers caller_fr fr0 nb ub
    caller_ret_ptr ret_ptr lockPtr flagTmpPtr up N func lockName caches pubEntries otherCaches entry
    flagTmpId retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb emp
    hwf hmem_pub hperm_caches hret_wf hu8_wf hunit_wf hval0 hmax1 hgetL hinbL hprov_flag
    hfr_func hfr_spa hfr_bb hfr_stmt hfr_extra hfr_locs)
  isr Hinv; isr Hderef
  isplitr
  · unfold promotedCacheOuterPrePost_extra
    ieval (unfold promotedCacheOuterPrePost) at HprePost
    imodintro
    iintro %t %ex %cs %cfr %fr %nb' %ub' %crp %rp %fp %up' %hp #Hi HL Hb Hf Hr _ HK
    iapply HprePost $$ %t %ex %cs %cfr %fr %nb' %ub' %crp %rp %fp %up'
      [] [Hi] [HL] [Hb] [Hf] [Hr]
    · ipureintro; exact hp
    · iexact Hi
    · iexact HL
    · iexact Hb
    · iexact Hf
    · iexact Hr
    · iintro %fr' ⟨%hp', HL', Hpub', Hoth', Hfun', Hret'⟩
      iapply HK; isplitr; (· ipureintro; exact hp'); isl HL'; isl Hpub'; isl Hoth'; isl Hfun'; isl Hret'; itrivial
  isr Hfinfo; isl Hfalive; isl Hfuninit; isl Hret_pts; isl Hcret
  isplitr; · itrivial
  iintro %rv %cth %hj HP _ Hcr
  iapply Hcont $$ [] HP Hcr; ipureintro; exact hj

private theorem fn_spec_promotedCacheOuter_extra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (Extra : IProp GF)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheOuterPrePost_extra T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb Extra ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗ Extra)) := by
  iintro ⟨#Hinv, #Hderef, #HprePost⟩
  have hmem_caches : entry ∈ caches :=
    hperm_caches.mem_iff.mpr (List.mem_append.mpr (Or.inl hmem_pub))
  ihave Hinv' := Hinv
  ieval (unfold staticInitLockInv) at Hinv'
  icases Hinv' with ⟨%lockPtr, %⟨hgetL, hinbL, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtr, hgetF, hinbF⟩, ⟨retBufPtr, hgetB, hinbB⟩⟩ := hentriesPtr entry hmem_caches
  unfold fn_spec fn_wp
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro ⟨%hst, %hfty_ret, %hfr_func, %hfr_spa, %hfr_bb, %hfr_stmt, %hfr_extra, %hperm, %hlen1, %hlen2⟩
  iintro ⟨%_, Hextra⟩ Hret_pts _ Hcret Hcont
  subst st
  rw [hwf.hargs] at hlen1 hperm
  simp only [List.length_nil] at hlen1 hlen2
  have hargs_nil : arg_ptrs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen2, ← hlen1])
  subst hargs_nil
  simp only [List.zip_nil_left] at hperm
  have hret_ty_eq : callee_ret_ty = entry.retTy := by
    have h1 := hfty_ret
    rw [hwf.hret, hwf.hloc_ret] at h1
    exact Option.some.inj h1.symm
  subst callee_ret_ty
  have hent_eq : callee_fr.locals.entries = [(retLocal, ret_ptr)] := by
    rw [hwf.hret] at hperm; exact perm_singleton_eq hperm
  have hlocs0 : callee_fr.locals = ⟨[(retLocal, ret_ptr)]⟩ := by
    cases h : callee_fr.locals with | mk es =>
    rw [h] at hent_eq; simp only at hent_eq; subst hent_eq; rfl
  have hval1 : Target.validSize T (Size.fromBytesConst 1) = true :=
    _root_.MiniRust.Function.localsValidSize_spec hLocalsValid hwf.hloc_flag (u8_layout?_pc T)
  have hval0 : Target.validSize T Size.ZERO = true :=
    _root_.MiniRust.Function.localsValidSize_spec hLocalsValid hwf.hloc_unit (unitTy_layout?_pc T)
  let exits : BbName → Thread (BasicMem T) → IProp GF := fun _ _ => iprop(⌜False⌝)
  iapply (cfg_region_wp_adequacy env TermPost tid exits
    { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up })
  isplitl [Hextra Hret_pts Hcret Hcont]
  {
  rw [show (callers ++ [caller_fr, callee_fr] : SpecList (StackFrame (BasicMem T))) =
      (callers ++ [caller_fr]) ++ [callee_fr] by simp]
  let bb0Blk : BasicBlock := ⟨[.StorageLive flagTmpLoc],
    .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 1)), .Regular⟩
  let bb1Blk : BasicBlock := ⟨[],
    .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 2 (cacheBb 4)).2 (cacheBb 2), .Regular⟩
  have hblk0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0Blk := by
    rw [hfr_func, hfr_bb, hwf.hstart]; exact hwf.hbb0
  have hne0 : (callee_fr.next_stmt == bb0Blk.statements.len) = false := by rw [hfr_stmt]; rfl
  have hst0 : bb0Blk.statements.indexAtM callee_fr.next_stmt = .ret (.StorageLive flagTmpLoc) := by
    rw [hfr_stmt]; rfl
  have hfty_flag0 : callee_fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by
    rw [hfr_func]; exact hwf.hloc_flag
  have hrem_flag0 : callee_fr.locals.remove flagTmpLoc = (none, ⟨[(retLocal, ret_ptr)]⟩) := by
    rw [hlocs0]
    refine specMap_remove_not_mem_pc _ _ ?_
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_rf
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) callee_fr up bb0Blk _ hblk0 hne0 hst0)
  inext
  ihave Hsl0 := iwp_storageLive_tmp_pc (threadWP env TermPost) NoErrPost tid
    { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
    env (callers ++ [caller_fr]) callee_fr flagTmpLoc (.Int cacheU8IntTy) (Size.fromBytesConst 1) Align.ONE
    ⟨[(retLocal, ret_ptr)]⟩ rfl hfty_flag0 (u8_layout?_pc T) hrem_flag0 hval1 $$ []
  · itrivial
  iapply wpi_wand $$ Hsl0
  iintro %th0' ⟨%flagTmpId, %flagTmpPtr, ⟨%hprov_flag, %_, %_, %hth0'⟩, #Hfinfo, Hfalive, Hfuninit⟩
  subst hth0'
  iexists (callers ++ [caller_fr]), { callee_fr with locals := (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  let fr01 : StackFrame (BasicMem T) :=
    { callee_fr with
      locals := (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr
      next_stmt := callee_fr.next_stmt + 1 }
  have hblk01 : fr01.func.blocks.get fr01.next_block = some bb0Blk := hblk0
  have heq01 : (fr01.next_stmt == bb0Blk.statements.len) = true := by
    change (callee_fr.next_stmt + 1 == 1) = true; rw [hfr_stmt]; rfl
  have hloc_flag01 : fr01.locals.get flagTmpLoc = some flagTmpPtr := specMap_get_insertOnly_self _ _ _
  let th01 : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [fr01], state := .Enabled, unwind_payloads := up }
  let K : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    entry.P ret_val -∗ Extra -∗ place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
    threadWP env TermPost tid caller_th')
  have hK : (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      entry.P ret_val ∗ Extra -∗ place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
      threadWP env TermPost tid caller_th') ⊢ K := by
    iintro Hc %rv %cth %hj HP Hex Hcr
    iapply Hc $$ [] [HP Hex] Hcr
    · ipureintro; exact hj
    · isl HP; iexact Hex
  ihave Hcont' := hK $$ Hcont
  have hret_loc01 : callee_fr.locals.get callee_fr.func.ret = fr01.locals.get fr01.func.ret := by
    change callee_fr.locals.get callee_fr.func.ret =
      ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).get callee_fr.func.ret
    rw [hfr_func, hwf.hret, hlocs0, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm]
  let R01 : IProp GF := iprop(
    alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
    alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
    frame_ret_pts T env fr01 ret_ptr entry.retTy ∗
    place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K)
  let Post01 : Value (BasicProvenance Unit) → IProp GF := fun v => iprop(
    ∃ f0 : Int, ⌜v = .Int f0 ∧ (f0 = 0 ∨ f0 = 1 ∨ f0 = 2)⌝ ∗
      (⌜f0 = 2⌝ -∗ ∃ retBufPtr' v0,
        ⌜env.global_ptrs.get entry.retBufName = some retBufPtr' ∧
          SpecInt.inBounds retBufPtr'.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        global_ro_pts T env entry.retBufName (cachePlace retBufPtr') v0 entry.retTy ∗ ▷ entry.P v0))
  iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr01 up bb0Blk
    .AtomicLoad [cachePtrExpr entry.flagName] flagTmpLoc flagTmpPtr (.Int cacheU8IntTy) (cacheBb 1)
    [(.Ptr (flagPtr.widen none), cacheRawPtrTy)]
    (staticInitLockInv T N env lockName caches) R01 Post01
    hblk01 heq01 rfl hfty_flag0 hloc_flag01 hu8_wf
    (iwp_evalArgs_ptr_pc (threadWP env TermPost) tid th01 env entry.flagName flagPtr hgetF hinbF)
    (by
      iintro #Hi
      ihave Hld := staticInitLock_atomicLoad_flag_unlocked (threadWP env TermPost) NoErrPost tid th01 env
        N lockName caches entry flagPtr hmem_caches hmax1 hgetF $$ Hi
      iapply wpi_wand $$ Hld
      iintro %r ⟨%f0, ⟨%hr, %hf0⟩, Hpub⟩
      have hrf : r.2 = th01 := congrArg Prod.snd hr
      have hvr : r.1 = .Int f0 := congrArg Prod.fst hr
      isplitr; · ipureintro; exact hrf
      isplitr; · unfold val_valid; rw [hvr]; ipureintro; exact u8_canRepresent_of_cases hf0
      iexists f0; isplitr; · ipureintro; exact ⟨hvr, hf0⟩
      iintro %hf2
      icases Hpub $$ [] with ⟨%retBufPtr', %v0, %hb, #Hro0, _, HP0⟩
      · ipureintro; exact hf2
      iexists retBufPtr', v0
      isplitr; · ipureintro; exact hb
      isplitr; · iexact Hro0
      iexact HP0))
  inext
  ihave Hret_pts := (frame_ret_pts_congr env callee_fr fr01 ret_ptr entry.retTy rfl hret_loc01) $$ Hret_pts
  isr Hinv; isl Hfuninit
  isplitl [Hfalive Hret_pts Hcret Hextra Hcont']; · dsimp only [R01]; pc_frame
  iintro %v0 ⟨%f0, ⟨%hv0_eq, %hf0_cases⟩, Hpub0⟩ Hfpts ⟨#Hfinfo3, Hfalive, Hret_pts, Hcret, Hextra, Hcont'⟩
  subst v0
  let fr1 : StackFrame (BasicMem T) := fr01.jumpToBlock (cacheBb 1)
  have hblk1 : fr1.func.blocks.get fr1.next_block = some bb1Blk := by
    change fr01.func.blocks.get (cacheBb 1) = _; rw [hfr_func]; exact hwf.hbb1
  have heq1 : (fr1.next_stmt == bb1Blk.statements.len) = true := rfl
  have hfty1 : fr1.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := hfty_flag0
  have hloc1 : fr1.locals.get flagTmpLoc = some flagTmpPtr := hloc_flag01
  rcases (show (f0 = 0 ∨ f0 = 1) ∨ f0 = 2 by rcases hf0_cases with rfl | rfl | rfl <;> omega) with hf01 | rfl
  · -- `f0 = 0 ∨ f0 = 1`: fallback to spinlock `bb2`
    let R1 : IProp GF := iprop(
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      frame_ret_pts T env fr1 ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K)
    iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr1 up bb1Blk
      flagTmpLoc flagTmpPtr (SpecMap.empty.insert 2 (cacheBb 4)).2 (cacheBb 2) f0 hblk1 heq1 rfl hfty1 hloc1 hu8_wf R1)
    isl Hfpts
    isplitl [Hfalive Hret_pts Hcret Hextra Hcont']
    · inext; ihave Hret_pts := (frame_ret_pts_congr env fr01 fr1 ret_ptr entry.retTy rfl rfl) $$ Hret_pts; pc_frame
    inext
    iintro ⟨Hfpts, #Hfinfo4, Hfalive, Hret_pts, Hcret, Hextra, Hcont'⟩
    ihave Hfuninit1 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int f0) (.Int cacheU8IntTy)) $$ Hfpts
    have hsw01 : ((SpecMap.empty.insert (2 : Int) (cacheBb 4)).2.get f0).getD (cacheBb 2) = cacheBb 2 := by
      rcases hf01 with rfl | rfl <;> decide
    rw [hsw01]
    let fr2 : StackFrame (BasicMem T) := fr1.jumpToBlock (cacheBb 2)
    ihave Hret_pts := (frame_ret_pts_congr env fr1 fr2 ret_ptr entry.retTy rfl rfl) $$ Hret_pts
    iapply (promotedCache_spinlock_extra hwide env TermPost tid callers caller_fr fr2 nb ub
      caller_ret_ptr ret_ptr lockPtr flagTmpPtr up N func lockName caches pubEntries otherCaches entry
      flagTmpId retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb Extra
      hwf hmem_pub hperm_caches hret_wf hu8_wf hunit_wf hval0 hmax1 hgetL hinbL hprov_flag
      hfr_func hfr_spa rfl rfl hfr_extra rfl)
    pc_frame
  · -- `f0 = 2`: fast path to `fastRetBb` (`bb4`)
    have htwo : ⊢@{IProp GF} iprop(⌜(2 : Int) = 2⌝) := by ipureintro; rfl
    ihave H2 := htwo
    ihave ⟨%retBufPtr', %v_fast, ⟨%hgetB', %hinbB'⟩, #Hro_fast, #HP_fast⟩ := Hpub0 $$ H2
    let R1 : IProp GF := iprop(
      alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      frame_ret_pts T env fr1 ret_ptr entry.retTy ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗
      global_ro_pts T env entry.retBufName (cachePlace retBufPtr') v_fast entry.retTy ∗
      ▷ entry.P v_fast ∗ Extra ∗ K)
    iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr1 up bb1Blk
      flagTmpLoc flagTmpPtr (SpecMap.empty.insert 2 (cacheBb 4)).2 (cacheBb 2) 2 hblk1 heq1 rfl hfty1 hloc1 hu8_wf R1)
    isl Hfpts
    isplitl [Hfalive Hret_pts Hcret Hextra Hcont']
    · inext; ihave Hret_pts := (frame_ret_pts_congr env fr01 fr1 ret_ptr entry.retTy rfl rfl) $$ Hret_pts; pc_frame
    inext
    iintro ⟨Hfpts, #Hfinfo4, Hfalive, Hret_pts, Hcret, #Hro_fast4, HP_fast4, Hextra, Hcont'⟩
    ihave Hfuninit4 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int 2) (.Int cacheU8IntTy)) $$ Hfpts
    rw [show ((SpecMap.empty.insert (2 : Int) (cacheBb 4)).2.get 2).getD (cacheBb 2) = cacheBb 4 by decide]
    let fr4 : StackFrame (BasicMem T) := fr1.jumpToBlock (cacheBb 4)
    have hrem_f4 : fr4.locals.remove flagTmpLoc = (some flagTmpPtr, ⟨[(retLocal, ret_ptr)]⟩) := by
      change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).remove flagTmpLoc = _
      refine specMap_remove_insertOnly_self_pc _ _ _ ?_
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_rf
    ihave Hret_pts := (frame_ret_pts_congr env fr1 { fr4 with locals := ⟨[(retLocal, ret_ptr)]⟩ } ret_ptr entry.retTy rfl
      (by change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).get callee_fr.func.ret =
            (SpecMap.mk [(retLocal, ret_ptr)]).get callee_fr.func.ret
          rw [hfr_func, hwf.hret, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm])) $$ Hret_pts
    iapply (promotedCache_retBb_wp_extra hwide env TermPost tid callers caller_fr fr4 nb ub
      caller_ret_ptr ret_ptr retBufPtr' flagTmpPtr up func entry.retBufName entry.retTy (.Int cacheU8IntTy)
      (Size.fromBytesConst 1) Align.ONE flagTmpId retLocal flagTmpLoc (cacheBb 4) v_fast entry.P Extra
      hwf.hret hwf.hloc_ret hwf.hloc_flag (u8_layout?_pc T) hret_wf
      hwf.hbb4 hfr_func hfr_spa rfl rfl hrem_f4 hprov_flag hgetB' hinbB')
    pc_frame
  }
  iintro %_ %_ %_ %hf; exfalso; exact hf

/-- Multi-cache `fn_spec` for a `ConstOrPromoted` outer wrapper (`constOuterHeaderBlks` in
`LLBC/Poly/MonoSpecialSound.lean` + `appendPublishAndUnlock pubFlags` in
`MiniRust/Poly/Monomorphize.lean`), supporting arbitrary `preStartBb .. pubStartBb`
initialization chains (`hPrePost`) and Iris-level persistent premises (`□ (...)`). -/
theorem fn_spec_promotedCacheOuter {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheOuterPrePost T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hderef, #HprePost⟩
  ihave #Hspec := fn_spec_promotedCacheOuter_extra hwide env TermPost N func lockName caches pubEntries otherCaches
    entry retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb emp
    hwf hmem_pub hperm_caches hret_wf hu8_wf hunit_wf hLocalsValid hmax1 $$ [HprePost]
  · isr Hinv; isr Hderef
    unfold promotedCacheOuterPrePost_extra
    ieval (unfold promotedCacheOuterPrePost) at HprePost
    imodintro
    iintro %t %ex %cs %cfr %fr %nb' %ub' %crp %rp %fp %up' %hp #Hi HL Hb Hf Hr _ HK
    iapply HprePost $$ %t %ex %cs %cfr %fr %nb' %ub' %crp %rp %fp %up'
      [] [Hi] [HL] [Hb] [Hf] [Hr]
    · ipureintro; exact hp
    · iexact Hi
    · iexact HL
    · iexact Hb
    · iexact Hf
    · iexact Hr
    · iintro %fr' ⟨%hp', HL', Hpub', Hoth', Hfun', Hret'⟩
      iapply HK; isplitr; (· ipureintro; exact hp'); isl HL'; isl Hpub'; isl Hoth'; isl Hfun'; isl Hret'; itrivial
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hcret Hcont
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre] [Hret] [Hargs] [Hcret]
  · ipureintro; exact hp
  · isl Hpre; itrivial
  · iexact Hret
  · iexact Hargs
  · iexact Hcret
  · iintro %rv %cth %hj ⟨HP, _⟩ Hcr
    iapply Hcont $$ [] HP Hcr; ipureintro; exact hj

/-- `live_fn_spec` counterpart to `fn_spec_promotedCacheOuter` (with `live_frame_ret_pts` in
`hPrePost`). -/
theorem live_fn_spec_promotedCacheOuter {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      livePromotedCacheOuterPrePost T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hderef, #HprePost⟩
  iapply (fn_spec_to_live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P)
  iapply (fn_spec_promotedCacheOuter hwide env TermPost N func lockName caches pubEntries otherCaches
    entry retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb
    hwf hmem_pub hperm_caches hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isr Hinv; isr Hderef
  unfold promotedCacheOuterPrePost
  ieval (unfold livePromotedCacheOuterPrePost) at HprePost
  imodintro
  iintro %tid %exits %callers %caller_fr %fr %nb %ub %crp %rp %fp %up %hp
    #Hinv' HL Hbun Hfun Hret Hpost
  iapply HprePost $$ %tid %exits %callers %caller_fr %fr %nb %ub %crp %rp %fp %up
    [] [Hinv'] [HL] [Hbun] [Hfun] [Hret] [Hpost]
  · ipureintro; exact hp
  · iexact Hinv'
  · iexact HL
  · iexact Hbun
  · iexact Hfun
  · iapply (live_frame_ret_pts_iff env fr rp entry.retTy).mpr; iexact Hret
  · iintro %fr' ⟨%hp', HL', Hpub', Hoth', Hfun', Hret'⟩
    iapply Hpost
    isplitr; · ipureintro; exact hp'
    isl HL'; isl Hpub'; isl Hoth'; isl Hfun'
    iapply (live_frame_ret_pts_iff env fr' rp entry.retTy).mp; iexact Hret'

/-- Convenience specialization of `fn_spec_promotedCacheOuter` when `entry.retTy.hasNoSafePtrs = true`. -/
theorem fn_spec_promotedCacheOuter_noSafePtrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hNoSafe : entry.retTy.hasNoSafePtrs = true) :
    staticInitLockInv T N env lockName caches ∗
      promotedCacheOuterPrePost T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #HprePost⟩
  iapply (fn_spec_promotedCacheOuter hwide env TermPost N func lockName caches pubEntries otherCaches
    entry retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb
    hwf hmem_pub hperm_caches hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isr Hinv
  isplitr; · iapply cacheCheckDerefProp_of_noSafePtrs _ _ _ _ hNoSafe
  iexact HprePost

/-- `live_fn_spec` counterpart to `fn_spec_promotedCacheOuter_noSafePtrs`. -/
theorem live_fn_spec_promotedCacheOuter_noSafePtrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches pubEntries otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (preStartBb pubStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)))
    (hmem_pub : entry ∈ pubEntries) (hperm_caches : caches.Perm (pubEntries ++ otherCaches))
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hNoSafe : entry.retTy.hasNoSafePtrs = true) :
    staticInitLockInv T N env lockName caches ∗
      livePromotedCacheOuterPrePost T env TermPost N func lockName caches pubEntries otherCaches
        entry retLocal flagTmpLoc preStartBb pubStartBb ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #HprePost⟩
  iapply (live_fn_spec_promotedCacheOuter hwide env TermPost N func lockName caches pubEntries otherCaches
    entry retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb
    hwf hmem_pub hperm_caches hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; · iexact Hinv
  isplitr; · iapply cacheCheckDerefProp_of_noSafePtrs _ _ _ _ hNoSafe
  iexact HprePost

private theorem fn_spec_promotedCacheOuter_noDeps_liveInner_extra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = [])
    (Extra : IProp GF) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0 ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗ Extra)) ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗ Extra)) := by
  obtain ⟨otherCaches, hperm⟩ := exists_perm_cons_of_mem hmem
  have hperm' : caches.Perm ([entry] ++ otherCaches) := by simpa using hperm
  iintro ⟨#Hinv, #Hderef, #HinnerSpec⟩
  iapply (fn_spec_promotedCacheOuter_extra hwide env TermPost N func lockName caches [entry] otherCaches
    entry retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb Extra
    hwf (List.mem_cons_self ..) hperm' hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; · iexact Hinv
  isplitr; · iexact Hderef
  unfold promotedCacheOuterPrePost_extra
  imodintro
  iintro %tid %exits %callers %caller_fr %fr %nb %ub %caller_ret_ptr %ret_ptr %flagTmpPtr %up
  iintro %hfr_eq #Hinv' HL_tok Hbundle Hfuninit Hret_pts Hextra Hpost
  rcases hfr_eq with ⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs⟩
  ihave Hinv_u := Hinv'
  ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtr, hgetF, hinbF⟩, _⟩ := hentriesPtr entry hmem
  ihave Hbun_perm := (cacheBundle_perm (fun e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f)) hperm).1 $$ Hbundle
  icases (BigSepL.bigSepL_cons (Φ := fun _ e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f))).1 $$ Hbun_perm with
    ⟨⟨%fInit, %hfInit, Htok⟩, Hother⟩
  let bb6Blk : BasicBlock := ⟨[], .Intrinsic .AtomicLoad
    [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩
  let bb7Blk : BasicBlock := ⟨[], .Switch (.Load (.Local flagTmpLoc))
    (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩
  let bb8Blk : BasicBlock := ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr))
    func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩
  have hblk6 : fr.func.blocks.get fr.next_block = some bb6Blk := by rw [hff, hfbb]; exact hbb6
  have heq6 : (fr.next_stmt == bb6Blk.statements.len) = true := by rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr] : SpecList (StackFrame (BasicMem T))) =
    (callers ++ [caller_fr]) ++ [fr] by simp]
  let th6 : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
  have hfty6 : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hff]; exact hwf.hloc_flag
  have hloc6 : fr.locals.get flagTmpLoc = some flagTmpPtr := by
    rw [hflocs]; exact specMap_get_insertOnly_self _ _ _
  let K6 : IProp GF := iprop(∀ fr',
    ⌜fr'.func = func ∧
      fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr'.next_block = postStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
      fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
    staticInitLockTok T env lockName ∗
    ([∗list] e ∈ [entry], cacheEntryReadyToPublish T env e) ∗
    ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
    frame_ret_pts T env fr' ret_ptr entry.retTy ∗ Extra -∗
    exits postStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up })
  let R6 : IProp GF := iprop(
    staticInitLockTok T env lockName ∗
    ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
    frame_ret_pts T env fr ret_ptr entry.retTy ∗ Extra ∗ K6)
  let Post6 : Value (BasicProvenance Unit) → IProp GF := fun v => iprop(
    ⌜v = .Int fInit⌝ ∗ cacheEntryLockTok T env entry fInit)
  iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr up bb6Blk
    .AtomicLoad [cachePtrExpr entry.flagName] flagTmpLoc flagTmpPtr (.Int cacheU8IntTy) (cacheBb 7)
    [(.Ptr (flagPtr.widen none), cacheRawPtrTy)]
    iprop(staticInitLockInv T N env lockName caches ∗ cacheEntryLockTok T env entry fInit)
    R6 Post6 hblk6 heq6 rfl hfty6 hloc6 hu8_wf
    (iwp_evalArgs_ptr_pc (threadWP env TermPost) tid th6 env entry.flagName flagPtr hgetF hinbF)
    (by
      iintro ⟨#Hi, Htok_in⟩
      ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid th6 env
        N lockName caches entry flagPtr fInit hmem hmax1 hgetF $$ [Htok_in]
      · pc_frame
      iapply wpi_wand $$ Hld
      iintro %r ⟨%hr, Htok_out⟩
      have hrf : r.2 = th6 := congrArg Prod.snd hr
      have hvr : r.1 = .Int fInit := congrArg Prod.fst hr
      isplitr; · ipureintro; exact hrf
      isplitr; · unfold val_valid; rw [hvr]; ipureintro; exact u8_canRepresent_of_cases hfInit
      isplitr; · ipureintro; exact hvr
      iexact Htok_out))
  inext
  isplitl [Htok]; · isr Hinv'; iexact Htok
  isl Hfuninit
  isplitl [HL_tok Hother Hret_pts Hextra Hpost]
  · isl HL_tok; isl Hother; isl Hret_pts; isl Hextra; iexact Hpost
  iintro %v6 ⟨%hv6, Htok6⟩ Hfpts7 ⟨HL_tok, Hother, Hret_pts, Hextra, Hpost⟩
  subst v6
  let fr7 : StackFrame (BasicMem T) := fr.jumpToBlock (cacheBb 7)
  have hblk7 : fr7.func.blocks.get fr7.next_block = some bb7Blk := by
    change fr.func.blocks.get (cacheBb 7) = _; rw [hff]; exact hbb7
  have heq7 : (fr7.next_stmt == bb7Blk.statements.len) = true := rfl
  have hfty7 : fr7.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := hfty6
  have hloc7 : fr7.locals.get flagTmpLoc = some flagTmpPtr := hloc6
  let R7 : IProp GF := iprop(
    staticInitLockTok T env lockName ∗
    cacheEntryLockTok T env entry fInit ∗
    ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
    frame_ret_pts T env fr7 ret_ptr entry.retTy ∗ Extra ∗ K6)
  iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr7 up bb7Blk
    flagTmpLoc flagTmpPtr (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb fInit
    hblk7 heq7 rfl hfty7 hloc7 hu8_wf R7)
  isl Hfpts7
  isplitl [HL_tok Htok6 Hother Hret_pts Hextra Hpost]
  · inext
    ihave Hret_pts := (frame_ret_pts_congr env fr fr7 ret_ptr entry.retTy rfl rfl) $$ Hret_pts
    isl HL_tok; isl Htok6; isl Hother; isl Hret_pts; isl Hextra; iexact Hpost
  inext
  iintro ⟨Hfpts7, HL_tok7, Htok7, Hother7, Hret_pts, Hextra, Hpost⟩
  ihave Hfuninit7 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int fInit) (.Int cacheU8IntTy)) $$ Hfpts7
  rcases hfInit with rfl | hf12
  · -- `fInit = 0`: switch to `bb8`, call `innerFn`, return to `postStartBb`
    have hsw70 : ((SpecMap.empty.insert (0 : Int) (cacheBb 8)).2.get 0).getD postStartBb = cacheBb 8 := by
      change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 (cacheBb 8)).get 0) postStartBb = _
      rw [specMap_get_insertOnly_self]; rfl
    rw [hsw70]
    let fr8 : StackFrame (BasicMem T) := fr7.jumpToBlock (cacheBb 8)
    have hblk8 : fr8.func.blocks.get fr8.next_block = some bb8Blk := by
      change fr.func.blocks.get (cacheBb 8) = _; rw [hff]; exact hbb8
    have heq8 : (fr8.next_stmt == bb8Blk.statements.len) = true := rfl
    let th8 : Thread (BasicMem T) :=
      { stack := (callers ++ [caller_fr]) ++ [fr8], state := .Enabled, unwind_payloads := up }
    have hcur8 : th8.curFrame = .ret fr8 := Thread.curFrame_append_singleton _ _ _ _
    have hfty_ret8 : fr8.func.locals.get retLocal = some entry.retTy := by
      change fr.func.locals.get retLocal = _; rw [hff]; exact hwf.hloc_ret
    have hloc_ret8 : fr8.locals.get retLocal = some ret_ptr := by
      change fr.locals.get retLocal = _
      rw [hflocs, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm]
      change (SpecMap.mk [(retLocal, ret_ptr)]).get retLocal = some ret_ptr
      simp [SpecMap.get, Std.ReflOrd.compare_self]
    let Pre_in : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF := fun args =>
      iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0 ∗ Extra)
    let Post_in : Value (BasicProvenance Unit) → IProp GF := fun ret_val =>
      iprop(entry.P ret_val ∗
        (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗ Extra)
    let P8 : IProp GF := iprop(
      live_fn_spec env TermPost innerFn Pre_in Post_in ∗
      staticInitLockTok T env lockName ∗
      cacheEntryLockTok T env entry 0 ∗
      ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr8 ret_ptr entry.retTy ∗ Extra ∗ K6)
    iapply (cfg_region_wp_call_live_pc hwide env TermPost tid exits (callers ++ [caller_fr]) fr8 up bb8Blk
      (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal)
      postStartBb none innerFn Pre_in Post_in P8 hblk8 heq8 rfl)
    · iintro ⟨#Hinner8, HL_tok8, Htok8, Hother8, Hfuninit8, Hret_pts8, Hextra8, Hpost8⟩
      ihave Hlive_ret := (live_frame_ret_pts_iff env fr8 ret_ptr entry.retTy).mpr $$ Hret_pts8
      ieval (unfold live_frame_ret_pts) at Hlive_ret
      icases Hlive_ret with ⟨%rid, %rsz, %ral, %⟨hloc_ret_8, hrprov, hrpos, hral, hrlay, hrinb⟩,
        Hrtok, Hrlive_uninit⟩
      let Q8 : IProp GF := iprop(
        live_fn_spec env TermPost innerFn Pre_in Post_in ∗
        staticInitLockTok T env lockName ∗
        cacheEntryLockTok T env entry 0 ∗
        ([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
        place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
        stackSlotTok T rid .Stack ret_ptr.addr rsz ral ∗
        live_place_pts_uninit T env (cachePlace ret_ptr) (.own 1) entry.retTy ∗ Extra ∗ K6)
      iapply (wpi_apply_frame_emp Q8
        (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th8 env
          retLocal fr8 entry.retTy ret_ptr hcur8 hfty_ret8 hloc_ret8))
      · intro ((rp8, rt8), th8a)
        iintro ⟨%hp8, #Hinner8a, HL_tok8, Htok8, Hother8, Hfuninit8, Hrtok, Hrlive_uninit, Hextra8, Hpost8⟩
        rcases Prod.mk.inj hp8 with ⟨hpt8, rfl⟩
        rcases Prod.mk.inj hpt8 with ⟨rfl, hrt8⟩
        subst rt8
        isplitl [Hrlive_uninit]; · iexact Hrlive_uninit
        iintro Hrlive_uninit'
        iapply (wpi_apply_frame_emp Q8
          (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th8 env
            innerFnName (.Ptr .FnPtr) innerFnPtr hInnerPtr))
        · intro ((fv, ft), th8b)
          iintro ⟨%hp8b, #Hinner8b, HL_tok8, Htok8, Hother8, Hfuninit8, Hrtok, Hrlive_uninit, Hextra8, Hpost8⟩
          rcases Prod.mk.inj hp8b with ⟨hvt8, rfl⟩
          rcases Prod.mk.inj hvt8 with ⟨rfl, _⟩
          isplitr; · ipureintro; exact hInnerFrom
          dsimp only [evalArgsWP]
          iexists entry.retTy, ret_ptr, (callers ++ [caller_fr]), fr8, up
          isplitr
          · ipureintro
            refine ⟨hInnerWf, hInnerLocalsValid, hInnerConv, hInnerRet, hAbi, by simp [hInnerArgs],
              fun _ _ _ hmem_a => by simp [hInnerArgs] at hmem_a, rfl, rfl⟩
          isplitr; · unfold listSep; itrivial
          isr Hinner8b
          isplitl [Htok8 Hextra8]; · isplitr; (· ipureintro; rfl); isl Htok8; iexact Hextra8
          isl Hrlive_uninit
          iintro %ret_val %th_after %hjmp_after ⟨#_, ⟨%fPub, %hfPub, Htok_after⟩, Hextra_after⟩ Hret_val_live
          have hth_after_eq : th_after =
              { stack := callers ++ [caller_fr, fr8.jumpToBlock postStartBb],
                state := .Enabled, unwind_payloads := up } := by
            have hj := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr8 .Enabled up postStartBb
            rw [hj] at hjmp_after; injection hjmp_after with h; simpa [List.append_assoc] using h.symm
          subst th_after
          ihave Hrlive_uninit_after :=
            (live_place_pts_to_uninit env (cachePlace ret_ptr) (.own 1) ret_val entry.retTy) $$ Hret_val_live
          let fr_post : StackFrame (BasicMem T) := fr8.jumpToBlock postStartBb
          iapply (cfg_region_wp_exit env TermPost tid exits)
          isplitr; · ipureintro; simpa [List.append_assoc] using
            (Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_post .Enabled up)
          rw [show (fr_post).next_block = postStartBb from rfl]
          iapply Hpost8
          isplitr; · ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩
          isl HL_tok8
          isplitl [Htok_after]
          · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish T env e)).2
            unfold cacheEntryReadyToPublish; ileft
            iexists fPub; isplitr; · ipureintro; exact hfPub
            iexact Htok_after
          isl Hother8; isl Hfuninit8
          isplitl [Hrtok Hrlive_uninit_after]
          · iapply (live_frame_ret_pts_iff env fr_post ret_ptr entry.retTy).mp
            unfold live_frame_ret_pts; iexists rid, rsz, ral
            have hloc_in_ret : fr_post.locals.get fr_post.func.ret = some ret_ptr := by
              change fr.locals.get fr.func.ret = some ret_ptr
              rw [hff, hwf.hret, hflocs, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm]
              change (SpecMap.mk [(retLocal, ret_ptr)]).get retLocal = some ret_ptr
              simp [SpecMap.get, Std.ReflOrd.compare_self]
            isplitr; · ipureintro; exact ⟨hloc_in_ret, hrprov, hrpos, hral, hrlay, hrinb⟩
            isl Hrtok; iexact Hrlive_uninit_after
          iexact Hextra_after
        · isr Hinner8a; isl HL_tok8; isl Htok8; isl Hother8
          isl Hfuninit8; isl Hrtok; isl Hrlive_uninit'; isl Hextra8; iexact Hpost8
      · isr Hinner8; isl HL_tok8; isl Htok8; isl Hother8
        isl Hfuninit8; isl Hrtok; isl Hrlive_uninit; isl Hextra8; iexact Hpost8
    · inext
      ihave Hret_pts := (frame_ret_pts_congr env fr7 fr8 ret_ptr entry.retTy rfl rfl) $$ Hret_pts
      isr HinnerSpec; isl HL_tok7; isl Htok7; isl Hother7; isl Hfuninit7; isl Hret_pts; isl Hextra; iexact Hpost
  · -- `fInit = 1 ∨ fInit = 2`: switch directly to `postStartBb`
    have hsw712 : ((SpecMap.empty.insert (0 : Int) (cacheBb 8)).2.get fInit).getD postStartBb = postStartBb := by
      rcases hf12 with rfl | rfl <;>
      · change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 (cacheBb 8)).get _) postStartBb = _
        rw [specMap_get_insertOnly_ne _ (by decide)]; rfl
    rw [hsw712]
    let fr_post : StackFrame (BasicMem T) := fr7.jumpToBlock postStartBb
    iapply (cfg_region_wp_exit env TermPost tid exits)
    isplitr; · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
    rw [show ((callers ++ [caller_fr]) ++ [fr_post] : SpecList (StackFrame (BasicMem T))) =
      callers ++ [caller_fr, fr_post] by simp]
    rw [show (fr_post).next_block = postStartBb from rfl]
    iapply Hpost
    isplitr; · ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩
    isl HL_tok7
    isplitl [Htok7]
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish T env e)).2
      unfold cacheEntryReadyToPublish; ileft
      iexists fInit; isplitr; · ipureintro; exact hf12
      iexact Htok7
    isl Hother7; isl Hfuninit7
    isplitl [Hret_pts]
    · iapply (frame_ret_pts_congr env fr7 fr_post ret_ptr entry.retTy rfl rfl); iexact Hret_pts
    iexact Hextra

/-- Specialization of `fn_spec_promotedCacheOuter` to the standard no-dependency initializer
blocks (`bb6 -> bb7 -> (bb8 ->) postStartBb`, 1-flag publish chain), accepting an inner
`live_fn_spec` directly (any `fn_spec` lifts via `fn_spec_to_live_fn_spec`). -/
theorem fn_spec_promotedCacheOuter_noDeps_liveInner {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hderef, #Hinner⟩
  ihave #Hspec := fn_spec_promotedCacheOuter_noDeps_liveInner_extra hwide env TermPost N func lockName
    caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs emp $$ []
  · isr Hinv; isr Hderef
    unfold live_fn_spec live_fn_wp; imodintro
    iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨%hargs_e, Htok, _⟩ Hret Hargs Hcret Hcont
    iapply Hinner $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Htok] [Hret] [Hargs] [Hcret]
    · ipureintro; exact hp
    · isplitr; · ipureintro; exact hargs_e
      iexact Htok
    · iexact Hret
    · iexact Hargs
    · iexact Hcret
    · iintro %rv %cth %hj ⟨HP, Hpub⟩ Hcr
      iapply Hcont $$ [] [HP Hpub] Hcr
      · ipureintro; exact hj
      · isl HP; isl Hpub; itrivial
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hcret Hcont
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre] [Hret] [Hargs] [Hcret]
  · ipureintro; exact hp
  · isl Hpre; itrivial
  · iexact Hret
  · iexact Hargs
  · iexact Hcret
  · iintro %rv %cth %hj ⟨HP, _⟩ Hcr
    iapply Hcont $$ [] HP Hcr; ipureintro; exact hj

/-- Specialization of `fn_spec_promotedCacheOuter_noDeps_liveInner` taking an inner `fn_spec`. -/
theorem fn_spec_promotedCacheOuter_noDeps {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hderef, #Hinner⟩
  iapply (fn_spec_promotedCacheOuter_noDeps_liveInner hwide env TermPost N func lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isr Hinv; isr Hderef
  iapply fn_spec_to_live_fn_spec; iexact Hinner

/-- `live_fn_spec` counterpart to `fn_spec_promotedCacheOuter_noDeps_liveInner`. -/
theorem live_fn_spec_promotedCacheOuter_noDeps {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro Hpre
  iapply fn_spec_to_live_fn_spec
  iapply (fn_spec_promotedCacheOuter_noDeps_liveInner hwide env TermPost N func lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  iexact Hpre

/-- `Extra`-threading variant of `live_fn_spec_promotedCacheOuter_noDeps`, forwarding an
arbitrary affine resource `Extra : IProp GF` (such as `NaPool γt F`) into `innerFn` on the
slow path and framing it straight through on the fast path. -/
theorem live_fn_spec_promotedCacheOuter_noDeps_extra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = [])
    (Extra : IProp GF) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0 ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗ Extra)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗ Extra)) := by
  iintro Hpre
  iapply fn_spec_to_live_fn_spec
  iapply (fn_spec_promotedCacheOuter_noDeps_liveInner_extra hwide env TermPost N func lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs Extra)
  iexact Hpre

/-- Convenience specialization of `fn_spec_promotedCacheOuter_noDeps` when
`entry.retTy.hasNoSafePtrs = true`. -/
theorem fn_spec_promotedCacheOuter_noDeps_noSafePtrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (hNoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hinner⟩
  iapply (fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isr Hinv
  isplitr; · iapply cacheCheckDerefProp_of_noSafePtrs _ _ _ _ hNoSafe
  iexact Hinner

/-- `live_fn_spec` counterpart to `fn_spec_promotedCacheOuter_noDeps_noSafePtrs` (accepting
an inner `live_fn_spec`). -/
theorem live_fn_spec_promotedCacheOuter_noDeps_noSafePtrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (hNoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hinner⟩
  iapply (live_fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isr Hinv
  isplitr; · iapply cacheCheckDerefProp_of_noSafePtrs _ _ _ _ hNoSafe
  iexact Hinner

end PromotedCacheOuter

/-! ## Section 3: Inner Initializer Wrapper (`fn_spec_promotedCacheInner`, `live_fn_spec_promotedCacheInner`) -/

section PromotedCacheInner

/-- Well-formedness of a `ConstOrPromoted` inner initializer wrapped by `constInnerExtraBlks`
(`LLBC/Poly/MonoSpecialSound.lean`). -/
structure PromotedCacheInnerWf (func : Function) (flagName retBufName : GlobalName)
    (retTy : Ty) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName) : Prop where
  hargs : func.args = []
  hstart : func.start = entryBb
  hret : func.ret = retLocal
  hloc_ret : func.locals.get retLocal = some retTy
  hloc_flag : func.locals.get flagTmpLoc = some (.Int cacheU8IntTy)
  hloc_unit : func.locals.get unitTmpLoc = some unitTy
  hdist_rf : retLocal ≠ flagTmpLoc
  hdist_ru : retLocal ≠ unitTmpLoc
  hdist_fu : flagTmpLoc ≠ unitTmpLoc
  hentry : func.blocks.get entryBb = some ⟨[.StorageLive flagTmpLoc],
    .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some checkBb), .Regular⟩
  hcheck : func.blocks.get checkBb = some ⟨[],
    .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 goBb).2 cachedBb, .Regular⟩
  hgo : func.blocks.get goBb = some ⟨[.StorageDead flagTmpLoc], .Goto innerStartBb, .Regular⟩
  hstoreRet : func.blocks.get storeRetBb = some ⟨
    [.Assign (.Deref (cachePtrExpr retBufName) retTy) (.Load (.Local retLocal)), .StorageLive unitTmpLoc],
    .Intrinsic .AtomicStore [cachePtrExpr flagName, cacheConstU8 1] (.Local unitTmpLoc) (some doneRetBb),
    .Regular⟩
  hdoneRet : func.blocks.get doneRetBb = some ⟨[.StorageDead unitTmpLoc], .Return, .Regular⟩
  hcached : func.blocks.get cachedBb = some ⟨
    [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load (.Deref (cachePtrExpr retBufName) retTy))],
    .Return, .Regular⟩

/-- Persistent Iris specification of the inner cache initializer body (`innerStartBb ->* storeRetBb`),
receiving `entry.InitRes` checked out from state `0` and threading `Extra` through to `storeRetBb`. -/
def promotedCacheInnerBody (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal : LocalName) (innerStartBb storeRetBb : BbName)
    (Extra : IProp GF := emp) : IProp GF :=
  iprop(□ ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (rid : AllocId) (rsz : Size) (ral : Align)
    (exits : BbName → Thread (BasicMem T) → IProp GF),
    ⌜fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = innerStartBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = ⟨[(retLocal, ret_ptr)]⟩ ∧ ret_ptr.provenance = some (rid, ()) ∧
      0 < ret_ptr.addr ∧ ral.isAligned ret_ptr.addr = true ∧
      entry.retTy.layout? T = some (.Sized rsz ral)⌝ -∗
    staticInitLockInv T N env lockName caches -∗ entry.InitRes -∗ Extra -∗
    frame_ret_pts T env fr ret_ptr entry.retTy -∗
    (∀ (fr' : StackFrame (BasicMem T)) (retVal : Value (BasicProvenance Unit)),
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
      alloc_info (T := T) rid .Stack ret_ptr.addr rsz ral ∗
      alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
      place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
      entry.P retVal ∗ Extra -∗
      exits storeRetBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
    cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up })

/-- `live_frame_ret_pts` / `live_place_pts` variant of `promotedCacheInnerBody`. -/
def livePromotedCacheInnerBody (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal : LocalName) (innerStartBb storeRetBb : BbName)
    (Extra : IProp GF := emp) : IProp GF :=
  iprop(□ ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (rid : AllocId) (rsz : Size) (ral : Align)
    (exits : BbName → Thread (BasicMem T) → IProp GF),
    ⌜fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = innerStartBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = ⟨[(retLocal, ret_ptr)]⟩ ∧ ret_ptr.provenance = some (rid, ()) ∧
      0 < ret_ptr.addr ∧ ral.isAligned ret_ptr.addr = true ∧
      entry.retTy.layout? T = some (.Sized rsz ral)⌝ -∗
    staticInitLockInv T N env lockName caches -∗ entry.InitRes -∗ Extra -∗
    live_frame_ret_pts T env fr ret_ptr entry.retTy -∗
    (∀ (fr' : StackFrame (BasicMem T)) (retVal : Value (BasicProvenance Unit)),
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
      stackSlotTok T rid .Stack ret_ptr.addr rsz ral ∗
      live_place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
      entry.P retVal ∗ Extra -∗
      exits storeRetBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
    cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up })

instance promotedCacheInnerBody_persistent (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal : LocalName) (innerStartBb storeRetBb : BbName) (Extra : IProp GF) :
    Persistent (PROP := IProp GF) (promotedCacheInnerBody T env TermPost N func lockName
      caches entry retLocal innerStartBb storeRetBb Extra) := by
  unfold promotedCacheInnerBody; infer_instance

instance livePromotedCacheInnerBody_persistent (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal : LocalName) (innerStartBb storeRetBb : BbName) (Extra : IProp GF) :
    Persistent (PROP := IProp GF) (livePromotedCacheInnerBody T env TermPost N func lockName
      caches entry retLocal innerStartBb storeRetBb Extra) := by
  unfold livePromotedCacheInnerBody; infer_instance

/-- Store-result and publish-flag-to-`1` region WP helper for `constInnerExtraBlks`
(`LLBC/Poly/MonoSpecialSound.lean`, `storeRetBb -> doneRetBb -> Return`), freezing
`entry.retBufName` via `staticInitLock_store_flag_1` and returning `entry.P ret_val` alongside
`cacheEntryLockTok T env entry 1` and `Extra`. -/
theorem cfg_region_wp_promotedCacheInner_storeAndPublish {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr retBufPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (rid : AllocId) (rsz : Size) (ral : Align) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (retVal : Value (BasicProvenance Unit))
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr)
    (hinbB : SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfr_func : fr.func = func) (hfr_spa : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr_bb : fr.next_block = storeRetBb) (hfr_stmt : fr.next_stmt = 0)
    (hfr_locs : fr.locals = ⟨[(retLocal, ret_ptr)]⟩)
    (hrprov : ret_ptr.provenance = some (rid, ()))
    (hrlay : entry.retTy.layout? T = some (.Sized rsz ral))
    (Extra : IProp GF := emp) :
    let exits := fun (_ : BbName) (_ : Thread (BasicMem T)) => iprop(⌜False⌝)
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      place_pts_uninit T env (cachePlace retBufPtr) (.own 1) entry.retTy ∗
      alloc_info (T := T) rid .Stack ret_ptr.addr rsz ral ∗
      alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
      place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
      entry.P retVal ∗ Extra ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗
          Extra) -∗
        place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro exits
  iintro ⟨#Hinv, #Hderef, Hfh, Hbuf_uninit, #Hrinfo, Hralive, Hret_val, #HP_val, Hextra, Hcret, Hcont⟩
  ihave Hinv_u := Hinv; ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtr, hgetF, hinbF⟩, _⟩ := hentriesPtr entry hmem
  have hval0 : Target.validSize T Size.ZERO = true :=
    _root_.MiniRust.Function.localsValidSize_spec hLocalsValid hwf.hloc_unit (unitTy_layout?_pc T)
  let storeBlk : BasicBlock := ⟨
    [.Assign (.Deref (cachePtrExpr entry.retBufName) entry.retTy) (.Load (.Local retLocal)), .StorageLive unitTmpLoc],
    .Intrinsic .AtomicStore [cachePtrExpr entry.flagName, cacheConstU8 1] (.Local unitTmpLoc) (some doneRetBb), .Regular⟩
  let doneBlk : BasicBlock := ⟨[.StorageDead unitTmpLoc], .Return, .Regular⟩
  have hblk_s0 : fr.func.blocks.get fr.next_block = some storeBlk := by rw [hfr_func, hfr_bb]; exact hwf.hstoreRet
  have hne_s0 : (fr.next_stmt == storeBlk.statements.len) = false := by rw [hfr_stmt]; rfl
  have hst_s0 : storeBlk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (cachePtrExpr entry.retBufName) entry.retTy) (.Load (.Local retLocal))) := by rw [hfr_stmt]; rfl
  let K : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    (entry.P ret_val ∗
      (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗
      Extra) -∗
    place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
    threadWP env TermPost tid caller_th')
  let th_s0 : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr up storeBlk _ hblk_s0 hne_s0 hst_s0)
  inext
  iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid th_s0 env _ _ _ _ .rfl)
  let R_s0 : IProp GF := iprop(
    staticInitLockInv T N env lockName caches ∗
    cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
    cacheEntryFlagHalfTok T env entry 0 ∗
    place_pts_uninit T env (cachePlace retBufPtr) (.own 1) entry.retTy ∗
    alloc_info (T := T) rid .Stack ret_ptr.addr rsz ral ∗
    alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
    place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
    entry.P retVal ∗ Extra ∗
    place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ K)
  iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_s0 env _ entry.retTy _ R_s0)
  · iintro ⟨#Hinv1, #Hder1, Hfh1, Hbuf1, #Hri1, Hra1, Hrv1, #HP1, Hextra1, Hcr1, Hk1⟩
    have hinb0 : SpecInt.inBounds (retBufPtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
      simpa [Size.bytes, Size.ZERO] using hinbB
    iapply (wpi_apply_frame_emp R_s0
      (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_s0 env
        { name := entry.retBufName, offset := Size.ZERO } cacheRawPtrTy retBufPtr hgetB hinb0))
    {
    intro ((pv, pt), th_a)
    iintro ⟨%hpv, #Hinv2, #Hder2, Hfh2, Hbuf2, #Hri2, Hra2, Hrv2, #HP2, Hextra2, Hcr2, Hk2⟩
    rcases Prod.mk.inj hpv with ⟨hpvt, rfl⟩
    rcases Prod.mk.inj hpvt with ⟨rfl, rfl⟩
    ieval (unfold place_pts_uninit) at Hbuf2
    icases Hbuf2 with ⟨%bs_b, Hraw_b⟩
    ieval (unfold place_pts_raw) at Hraw_b
    icases Hraw_b with ⟨%bid, %bkind, %bba, %bsz, %bal, %boff, %sz_b, %al_b,
      ⟨%hbpa, %hbprov, %hboff, %hblopt, %hlay_b, %hal_b, %hblen⟩, #Hbinfo, Hbsl⟩
    let p0 : ThinPointer (BasicProvenance Unit) :=
      { addr := retBufPtr.addr + Size.ZERO.bytes, provenance := retBufPtr.provenance }
    have hptr0 : p0 = retBufPtr := by dsimp [p0]; rcases retBufPtr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
    iexists p0.widen none, .Raw .None, (.Sized sz_b al_b), al_b
    have hcomp_al : env.computeAlign (.Sized sz_b al_b) none = .ret al_b := rfl
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hlay_b, hcomp_al⟩
    have hplace_eq : ({ ptr := p0.widen none, aligned := al_b.isAligned (p0.widen none).thin_pointer.addr } :
        Place (BasicProvenance Unit)) = cachePlace retBufPtr := by
      rw [hptr0]; simp only [cachePlace, ThinPointer.widen] at hal_b ⊢; simp [hal_b]
    rw [hplace_eq]
    have hcur0 : th_s0.curFrame = .ret fr := Thread.curFrame_append_singleton _ _ _ _
    have hfty_ret0 : fr.func.locals.get retLocal = some entry.retTy := by rw [hfr_func]; exact hwf.hloc_ret
    have hloc_ret0 : fr.locals.get retLocal = some ret_ptr := by
      rw [hfr_locs]; change (SpecMap.mk [(retLocal, ret_ptr)]).get retLocal = some ret_ptr
      simp [SpecMap.get, Std.ReflOrd.compare_self]
    let R_rhs : IProp GF := iprop(
      staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      alloc_info (T := T) bid bkind bba bsz bal ∗
      alloc_slice_pts bid boff (.own 1) bs_b ∗
      alloc_info (T := T) rid .Stack ret_ptr.addr rsz ral ∗
      alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
      place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
      entry.P retVal ∗ Extra ∗
      place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ K)
    iapply (iwp_evalValue_load (threadWP env TermPost) NoErrPost tid th_s0 env _ _ R_rhs)
    · iintro ⟨#Hinv3, #Hder3, Hfh3, #Hbi3, Hbs3, #Hri3, Hra3, Hrv3, #HP3, Hextra3, Hcr3, Hk3⟩
      iapply (wpi_apply_frame_emp R_rhs
        (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_s0 env
          retLocal fr entry.retTy ret_ptr hcur0 hfty_ret0 hloc_ret0))
      {
      intro ((pr, tr), th_b)
      iintro ⟨%hp_r, #Hinv4, #Hder4, Hfh4, #Hbi4, Hbs4, #Hri4, Hra4, Hrv4, #HP4, Hextra4, Hcr4, Hk4⟩
      rcases Prod.mk.inj hp_r with ⟨hptr_r, rfl⟩
      rcases Prod.mk.inj hptr_r with ⟨rfl, hty_r⟩
      subst tr
      ihave ⟨Hrv4, #Hv_valid4⟩ := place_pts_val_valid_pc env (cachePlace ret_ptr) (.own 1) retVal entry.retTy $$ Hrv4
      let D_val : IProp GF := iprop(cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
        val_valid T env retVal entry.retTy ∗ entry.P retVal ∗ emp)
      iexists .own 1, retVal, D_val
      have hDeref_rv : D_val ⊢ WPi (embedLangStep tid (env.checkValueDerefLang retVal entry.retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D_val }} :=
        checkValueDeref_with_prop env TermPost tid retVal entry.retTy entry.P emp
      isplitr; · ipureintro; exact ⟨hret_wf, hDeref_rv⟩
      isl Hrv4
      isplitl []; · pc_frame
      iintro ⟨Hrv5, ⟨#Hder5, #Hv_valid5, #HP5, _⟩⟩
      isplitr; · ipureintro; exact ⟨rfl, hwide, hret_wf⟩
      isplitl [Hbs4]
      · unfold place_pts_uninit; iexists bs_b
        unfold place_pts_raw; iexists bid, bkind, bba, bsz, bal, boff, sz_b, al_b
        isplitr; · ipureintro; exact ⟨hbpa, hbprov, hboff, hblopt, hlay_b, hal_b, hblen⟩
        pc_frame
      isplitr; · iexact Hv_valid5
      iintro Hbuf_pts
      iexists (callers ++ [caller_fr]), fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr_s1 : StackFrame (BasicMem T) := { fr with next_stmt := fr.next_stmt + 1 }
      have hblk_s1 : fr_s1.func.blocks.get fr_s1.next_block = some storeBlk := hblk_s0
      have hne_s1 : (fr_s1.next_stmt == storeBlk.statements.len) = false := by
        change (fr.next_stmt + 1 == 2) = false; rw [hfr_stmt]; rfl
      have hst_s1 : storeBlk.statements.indexAtM fr_s1.next_stmt = .ret (.StorageLive unitTmpLoc) := by
        change storeBlk.statements.indexAtM (fr.next_stmt + 1) = _; rw [hfr_stmt]; rfl
      have hfty_u1 : fr_s1.func.locals.get unitTmpLoc = some unitTy := by
        change fr.func.locals.get unitTmpLoc = _; rw [hfr_func]; exact hwf.hloc_unit
      have hrem_u1 : fr_s1.locals.remove unitTmpLoc = (none, ⟨[(retLocal, ret_ptr)]⟩) := by
        change fr.locals.remove unitTmpLoc = _; rw [hfr_locs]
        refine specMap_remove_not_mem_pc _ _ fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_ru
      iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_s1 up storeBlk _ hblk_s1 hne_s1 hst_s1)
      inext
      ihave Hsl_u := iwp_storageLive_tmp_pc (threadWP env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [fr_s1], state := .Enabled, unwind_payloads := up }
        env (callers ++ [caller_fr]) fr_s1 unitTmpLoc unitTy Size.ZERO Align.ONE
        ⟨[(retLocal, ret_ptr)]⟩ rfl hfty_u1 (unitTy_layout?_pc T) hrem_u1 hval0 $$ []
      · itrivial
      iapply wpi_wand $$ Hsl_u
      iintro %th_s2' ⟨%unitId, %unitPtr, ⟨%hprov_unit, %_, %_, %hth_s2'⟩, #Huinfo, Hualive, Huuninit⟩
      subst hth_s2'
      iexists (callers ++ [caller_fr]), { fr_s1 with locals := (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr }
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only
      let fr_s2 : StackFrame (BasicMem T) :=
        { fr_s1 with locals := (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr, next_stmt := fr_s1.next_stmt + 1 }
      have hblk_s2 : fr_s2.func.blocks.get fr_s2.next_block = some storeBlk := hblk_s0
      have heq_s2 : (fr_s2.next_stmt == storeBlk.statements.len) = true := by
        change (fr.next_stmt + 1 + 1 == 2) = true; rw [hfr_stmt]; rfl
      let th_s2 : Thread (BasicMem T) :=
        { stack := (callers ++ [caller_fr]) ++ [fr_s2], state := .Enabled, unwind_payloads := up }
      have hloc_u2 : fr_s2.locals.get unitTmpLoc = some unitPtr := specMap_get_insertOnly_self _ _ _
      let R_s2 : IProp GF := iprop(
        cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
        alloc_info (T := T) unitId .Stack unitPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := T) unitId .Stack Size.ZERO (.own 1) ∗
        val_valid T env retVal entry.retTy ∗ entry.P retVal ∗ Extra ∗
        alloc_info (T := T) rid .Stack ret_ptr.addr rsz ral ∗
        alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
        place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
        place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ K)
      iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr_s2 up storeBlk
        .AtomicStore [cachePtrExpr entry.flagName, cacheConstU8 1] unitTmpLoc unitPtr unitTy doneRetBb
        [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 1, .Int cacheU8IntTy)]
        iprop(staticInitLockInv T N env lockName caches ∗ cacheEntryFlagHalfTok T env entry 0 ∗
          place_pts T env (cachePlace retBufPtr) (.own 1) retVal entry.retTy ∗ entry.P retVal)
        R_s2 (fun _ => cacheEntryLockTok T env entry 1) hblk_s2 heq_s2 rfl hfty_u1 hloc_u2 hunit_wf
        (iwp_evalArgs_ptr_u8_pc (threadWP env TermPost) tid th_s2 env entry.flagName flagPtr 1 hgetF hinbF)
        (by
          iintro ⟨#Hi, Hfh_in, Hbuf_in, #HP_in⟩
          ihave Hst := staticInitLock_store_flag_1 (threadWP env TermPost) NoErrPost tid th_s2 env
            N lockName caches entry flagPtr retBufPtr retVal hmem hmax1 hgetF hgetB $$ [Hfh_in Hbuf_in]
          · pc_frame
          iapply wpi_wand $$ Hst
          iintro %r ⟨%hr, Htok_out⟩
          have hrf : r.2 = th_s2 := congrArg Prod.snd hr
          have hvr : r.1 = unitValue := congrArg Prod.fst hr
          isplitr; · ipureintro; exact hrf
          isplitr; · rw [hvr]; iapply unit_val_valid_pc
          iexact Htok_out))
      inext
      isplitl [Hfh4 Hbuf_pts]; · pc_frame
      isl Huuninit
      isplitl [Hualive Hextra4 Hra4 Hrv5 Hcr4 Hk4]; · dsimp only [R_s2]; pc_frame
      iintro %v_s2 Htok1 Hu_pts_s2 ⟨#Hder_s2, #Huinfo_s2c, Hualive, #Hvv_s2c, #HP_s2c, Hextra_s2,
        #Hri_s2c, Hra_s2, Hrv_s2, Hcr_s2, Hk_s2⟩
      let fr_d0 : StackFrame (BasicMem T) := fr_s2.jumpToBlock doneRetBb
      have hblk_d0 : fr_d0.func.blocks.get fr_d0.next_block = some doneBlk := by
        change fr.func.blocks.get doneRetBb = _; rw [hfr_func]; exact hwf.hdoneRet
      have hne_d0 : (fr_d0.next_stmt == doneBlk.statements.len) = false := rfl
      have hst_d0 : doneBlk.statements.indexAtM fr_d0.next_stmt = .ret (.StorageDead unitTmpLoc) := rfl
      have hrem_d0 : fr_d0.locals.remove unitTmpLoc = (some unitPtr, ⟨[(retLocal, ret_ptr)]⟩) := by
        change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly unitTmpLoc unitPtr).remove unitTmpLoc = _
        refine specMap_remove_insertOnly_self_pc _ _ _ ?_
        intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_ru
      ihave Hu_uninit_d0 := (place_pts_to_uninit (GF := GF) T env _ (.own 1) v_s2 unitTy) $$ Hu_pts_s2
      iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_d0 up doneBlk _ hblk_d0 hne_d0 hst_d0)
      inext
      ihave Hsd_d := iwp_storageDead_tmp_pc (threadWP env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [fr_d0], state := .Enabled, unwind_payloads := up }
        env (callers ++ [caller_fr]) fr_d0 unitTmpLoc unitTy Size.ZERO Align.ONE
        unitPtr ⟨[(retLocal, ret_ptr)]⟩ unitId rfl hfty_u1 (unitTy_layout?_pc T) hrem_d0 hprov_unit $$ [Huinfo_s2c Hualive Hu_uninit_d0]
      · pc_frame
      iapply wpi_wand $$ Hsd_d
      iintro %th_d1 %hth_d1; subst hth_d1
      iexists (callers ++ [caller_fr]), { fr_d0 with locals := ⟨[(retLocal, ret_ptr)]⟩ }
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only
      let fr_d1 : StackFrame (BasicMem T) := { fr_d0 with locals := ⟨[(retLocal, ret_ptr)]⟩, next_stmt := fr_d0.next_stmt + 1 }
      have hblk_d1 : fr_d1.func.blocks.get fr_d1.next_block = some doneBlk := hblk_d0
      have heq_d1 : (fr_d1.next_stmt == doneBlk.statements.len) = true := rfl
      have hpop_d1 : fr_d1.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := hfr_spa
      have hret_d1 : fr_d1.func.locals.get fr_d1.func.ret = some entry.retTy := by
        change fr.func.locals.get fr.func.ret = _; rw [hfr_func, hwf.hret]; exact hwf.hloc_ret
      have hloc_d1 : fr_d1.locals.get fr_d1.func.ret = some ret_ptr := by
        change (SpecMap.mk [(retLocal, ret_ptr)]).get fr.func.ret = some ret_ptr
        rw [hfr_func, hwf.hret]; simp [SpecMap.get, Std.ReflOrd.compare_self]
      have hent_d1 : fr_d1.locals.entries = [] ++ (fr_d1.func.ret, ret_ptr) :: [] := by
        change [(retLocal, ret_ptr)] = [] ++ (fr.func.ret, ret_ptr) :: []; rw [hfr_func, hwf.hret]; rfl
      let TokBox : IProp GF := iprop((∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗ Extra)
      let D_ret : IProp GF := iprop(cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
        val_valid T env retVal entry.retTy ∗ entry.P retVal ∗ TokBox)
      have hDeref_d : D_ret ⊢ WPi (embedLangStep tid (env.checkValueDerefLang retVal entry.retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D_ret }} :=
        checkValueDeref_with_prop env TermPost tid retVal entry.retTy entry.P TokBox
      rw [show ((callers ++ [caller_fr]) ++ [fr_d1] : SpecList (StackFrame (BasicMem T))) =
        callers ++ [caller_fr, fr_d1] by simp]
      iapply (cfg_region_wp_return_backToCaller hwide env TermPost tid exits caller_fr fr_d1 callers up doneBlk nb ub
        caller_ret_ptr ret_ptr entry.retTy retVal [] [] D_ret hblk_d1 heq_d1 rfl hpop_d1 hret_d1 hloc_d1 hent_d1 hret_wf hDeref_d)
      isplitl [Htok1 Hextra_s2]
      · dsimp only [D_ret, TokBox]
        isr Hder_s2; isr Hvv_s2c; isr HP_s2c
        isplitl [Htok1]
        · iexists 1; isplitr; · ipureintro; exact Or.inl rfl
          iexact Htok1
        · iexact Hextra_s2
      isplitl [Hra_s2]
      · iexists rid, rsz, ral
        isplitr; · ipureintro; exact ⟨hrprov, hrlay⟩
        pc_frame
      isl Hrv_s2
      isplitr; · simp only [List.append_nil]; unfold listSep; itrivial
      isl Hcr_s2
      iintro ⟨#_, #_, #HP_out, HD_out⟩ Hcret_out
      unfold cfg_region_wp region_wp_of
      iintro _
      iapply Hk_s2 $$ [] [HD_out] Hcret_out
      · ipureintro; exact Thread.jumpToBlock_append_singleton _ _ _ _ _
      · isplitr; · iexact HP_out
        iexact HD_out
      }
      dsimp only [R_rhs]; pc_frame
    · dsimp only [R_rhs]; pc_frame
    }
    dsimp only [R_s0]; pc_frame
  · pc_frame

/-- Complete multi-cache `fn_spec` for the inner initializer wrapper matching `constInnerExtraBlks`
(`LLBC/Poly/MonoSpecialSound.lean`):
- Supports `fIn = 0 ∨ fIn = 1 ∨ fIn = 2` (including intra-init re-entrancy `fIn = 1`).
- Checks out `entry.InitRes` via `cacheEntryLockTok_0_checkout` into `hBody` when `fIn = 0`.
- Threads `Extra` from `Pre` → `hBody` (`fIn = 0`) → `Post` (framed untouched on `fIn ∈ {1, 2}`).
- Places `cacheCheckDerefProp` and `hBody` in Iris-level persistent premises `□ (...)`.
- Returns `entry.P ret_val` alongside `∃ fPub, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub`
  and `Extra`. -/
theorem fn_spec_promotedCacheInner {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheInnerBody T env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb Extra ⊢
      fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗
            cacheEntryLockTok T env entry fIn) ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗
            cacheEntryLockTok T env entry fPub) ∗ Extra)) := by
  iintro ⟨#Hinv, #Hderef, #Hbody⟩
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro ⟨%hst, %hfty_ret, %hfr_func, %hfr_spa, %hfr_bb, %hfr_stmt, %hfr_extra, %hperm, %hlen1, %hlen2⟩
  iintro ⟨%hargs_nil, ⟨%fIn, %hfIn, Htok⟩, Hextra⟩ Hret_pts _ Hcret Hcont; subst st
  rw [hwf.hargs] at hlen1 hperm; simp only [List.length_nil] at hlen1
  have hargs_ptrs_nil : arg_ptrs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen2, ← hlen1]); subst hargs_ptrs_nil
  simp only [List.zip_nil_left] at hperm
  have hret_ty_eq : callee_ret_ty = entry.retTy := by
    have h1 := hfty_ret; rw [hwf.hret, hwf.hloc_ret] at h1; exact Option.some.inj h1.symm
  subst callee_ret_ty
  have hent_eq : callee_fr.locals.entries = [(retLocal, ret_ptr)] := by rw [hwf.hret] at hperm; exact perm_singleton_eq hperm
  have hlocs0 : callee_fr.locals = ⟨[(retLocal, ret_ptr)]⟩ := by
    cases h : callee_fr.locals with | mk es => rw [h] at hent_eq; simp only at hent_eq; subst hent_eq; rfl
  have hval1 : Target.validSize T (Size.fromBytesConst 1) = true :=
    _root_.MiniRust.Function.localsValidSize_spec hLocalsValid hwf.hloc_flag (u8_layout?_pc T)
  ihave Hinv_ptrs := Hinv; ieval (unfold staticInitLockInv) at Hinv_ptrs
  icases Hinv_ptrs with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtr, hgetF, hinbF⟩, ⟨retBufPtr, hgetB, hinbB⟩⟩ := hentriesPtr entry hmem
  let exits : BbName → Thread (BasicMem T) → IProp GF := fun _ _ => iprop(⌜False⌝)
  iapply (cfg_region_wp_adequacy env TermPost tid exits
    { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up })
  isplitl [Htok Hextra Hret_pts Hcret Hcont]
  {
  rw [show (callers ++ [caller_fr, callee_fr] : SpecList (StackFrame (BasicMem T))) =
    (callers ++ [caller_fr]) ++ [callee_fr] by simp]
  let entryBlk : BasicBlock := ⟨[.StorageLive flagTmpLoc],
    .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some checkBb), .Regular⟩
  let checkBlk : BasicBlock := ⟨[],
    .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 goBb).2 cachedBb, .Regular⟩
  let goBlk : BasicBlock := ⟨[.StorageDead flagTmpLoc], .Goto innerStartBb, .Regular⟩
  have hblk0 : callee_fr.func.blocks.get callee_fr.next_block = some entryBlk := by rw [hfr_func, hfr_bb, hwf.hstart]; exact hwf.hentry
  have hne0 : (callee_fr.next_stmt == entryBlk.statements.len) = false := by rw [hfr_stmt]; rfl
  have hst0 : entryBlk.statements.indexAtM callee_fr.next_stmt = .ret (.StorageLive flagTmpLoc) := by rw [hfr_stmt]; rfl
  have hfty_flag0 : callee_fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hfr_func]; exact hwf.hloc_flag
  have hrem_flag0 : callee_fr.locals.remove flagTmpLoc = (none, ⟨[(retLocal, ret_ptr)]⟩) := by
    rw [hlocs0]; refine specMap_remove_not_mem_pc _ _ fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_rf
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) callee_fr up entryBlk _ hblk0 hne0 hst0)
  inext
  ihave Hsl0 := iwp_storageLive_tmp_pc (threadWP env TermPost) NoErrPost tid
    { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
    env (callers ++ [caller_fr]) callee_fr flagTmpLoc (.Int cacheU8IntTy) (Size.fromBytesConst 1) Align.ONE
    ⟨[(retLocal, ret_ptr)]⟩ rfl hfty_flag0 (u8_layout?_pc T) hrem_flag0 hval1 $$ []
  · itrivial
  iapply wpi_wand $$ Hsl0
  iintro %th0' ⟨%flagTmpId, %flagTmpPtr, ⟨%hprov_flag, %_, %_, %hth0'⟩, #Hfinfo, Hfalive, Hfuninit⟩
  subst hth0'
  iexists (callers ++ [caller_fr]), { callee_fr with locals := (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  let fr01 : StackFrame (BasicMem T) :=
    { callee_fr with
      locals := (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr
      next_stmt := callee_fr.next_stmt + 1 }
  have hblk01 : fr01.func.blocks.get fr01.next_block = some entryBlk := hblk0
  have heq01 : (fr01.next_stmt == entryBlk.statements.len) = true := by
    change (callee_fr.next_stmt + 1 == 1) = true; rw [hfr_stmt]; rfl
  let th01 : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [fr01], state := .Enabled, unwind_payloads := up }
  have hloc01 : fr01.locals.get flagTmpLoc = some flagTmpPtr := specMap_get_insertOnly_self _ _ _
  have hret_loc01 : fr01.locals.get fr01.func.ret = callee_fr.locals.get callee_fr.func.ret := by
    change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).get callee_fr.func.ret = _
    rw [hfr_func, hwf.hret, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm, hlocs0]
  let K0 : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    (entry.P ret_val ∗
      (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗
      Extra) -∗
    place_pts T env (cachePlace caller_ret_ptr) (.own 1) ret_val entry.retTy -∗
    threadWP env TermPost tid caller_th')
  let R0 : IProp GF := iprop(
    alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
    alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
    frame_ret_pts T env fr01 ret_ptr entry.retTy ∗ Extra ∗
    place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ K0)
  iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr01 up entryBlk
    .AtomicLoad [cachePtrExpr entry.flagName] flagTmpLoc flagTmpPtr (.Int cacheU8IntTy) checkBb
    [(.Ptr (flagPtr.widen none), cacheRawPtrTy)]
    iprop(staticInitLockInv T N env lockName caches ∗ cacheEntryLockTok T env entry fIn)
    R0 (fun v => iprop(⌜v = .Int fIn⌝ ∗ cacheEntryLockTok T env entry fIn))
    hblk01 heq01 rfl hfty_flag0 hloc01 hu8_wf
    (iwp_evalArgs_ptr_pc (threadWP env TermPost) tid th01 env entry.flagName flagPtr hgetF hinbF)
    (by
      iintro ⟨#Hi, Htok_in⟩
      ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid th01 env
        N lockName caches entry flagPtr fIn hmem hmax1 hgetF $$ [Htok_in]
      · isplitr; · iexact Hi
        iexact Htok_in
      iapply wpi_wand $$ Hld
      iintro %r ⟨%hr, Htok_out⟩
      have hrf : r.2 = th01 := congrArg Prod.snd hr
      have hvr : r.1 = .Int fIn := congrArg Prod.fst hr
      isplitr; · ipureintro; exact hrf
      isplitr; · unfold val_valid; rw [hvr]; ipureintro; exact u8_canRepresent_of_cases hfIn
      isplitr; · ipureintro; exact hvr
      iexact Htok_out))
  inext
  isplitl [Htok]; · isr Hinv; iexact Htok
  isl Hfuninit
  isplitl [Hfalive Hret_pts Hextra Hcret Hcont]
  · isr Hfinfo; isl Hfalive
    isplitl [Hret_pts]; · iapply (frame_ret_pts_congr env callee_fr fr01 ret_ptr entry.retTy rfl hret_loc01.symm); iexact Hret_pts
    isl Hextra; isl Hcret; iexact Hcont
  iintro %v0 ⟨%hv0, Htok3⟩ Hfpts1 ⟨#Hfinfo3, Hfalive3, Hret_pts3, Hextra3, Hcret3, Hk3⟩
  subst v0
  let fr1 : StackFrame (BasicMem T) := fr01.jumpToBlock checkBb
  have hblk1 : fr1.func.blocks.get fr1.next_block = some checkBlk := by
    change fr01.func.blocks.get checkBb = _; rw [show fr01.func = func from hfr_func]; exact hwf.hcheck
  have heq1 : (fr1.next_stmt == checkBlk.statements.len) = true := rfl
  let P1 : IProp GF := iprop(
    cacheEntryLockTok T env entry fIn ∗
    alloc_info (T := T) flagTmpId .Stack flagTmpPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
    alloc_alive (T := T) flagTmpId .Stack (Size.fromBytesConst 1) (.own 1) ∗
    frame_ret_pts T env fr1 ret_ptr entry.retTy ∗ Extra ∗
    place_pts_uninit T env (cachePlace caller_ret_ptr) (.own 1) entry.retTy ∗ K0)
  iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr1 up checkBlk
    flagTmpLoc flagTmpPtr (SpecMap.empty.insert 0 goBb).2 cachedBb fIn
    hblk1 heq1 rfl hfty_flag0 hloc01 hu8_wf P1)
  isl Hfpts1
  isplitl [Htok3 Hfalive3 Hret_pts3 Hextra3 Hcret3 Hk3]
  · inext
    isl Htok3; isr Hfinfo3; isl Hfalive3
    isplitl [Hret_pts3]; · iapply (frame_ret_pts_congr env fr01 fr1 ret_ptr entry.retTy rfl rfl); iexact Hret_pts3
    isl Hextra3; isl Hcret3; iexact Hk3
  inext
  iintro ⟨Hfuninit4, Htok4, #Hfinfo4, Hfalive4, Hret_pts4, Hextra4, Hcret4, Hk4⟩
  rcases hfIn with rfl | hf12
  · -- `fIn = 0`: branch to `goBb -> innerStartBb -> storeRetBb -> doneRetBb`, checking out `entry.InitRes`
    have hsw0 : ((SpecMap.empty.insert (0 : Int) goBb).2.get 0).getD cachedBb = goBb := by
      change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 goBb).get 0) cachedBb = _
      rw [specMap_get_insertOnly_self]; rfl
    rw [hsw0]
    let fr_go : StackFrame (BasicMem T) := fr1.jumpToBlock goBb
    have hblk_go : fr_go.func.blocks.get fr_go.next_block = some goBlk := by
      change fr1.func.blocks.get goBb = _; rw [show fr1.func = func from hfr_func]; exact hwf.hgo
    have hne_go : (fr_go.next_stmt == goBlk.statements.len) = false := rfl
    have hst_go : goBlk.statements.indexAtM fr_go.next_stmt = .ret (.StorageDead flagTmpLoc) := rfl
    have hrem_go : fr_go.locals.remove flagTmpLoc = (some flagTmpPtr, ⟨[(retLocal, ret_ptr)]⟩) := by
      change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).remove flagTmpLoc = _
      refine specMap_remove_insertOnly_self_pc _ _ _ ?_
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_rf
    iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_go up goBlk _ hblk_go hne_go hst_go)
    inext
    ihave Hfuninit_go := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int 0) (.Int cacheU8IntTy)) $$ Hfuninit4
    ihave Hsd_go := iwp_storageDead_tmp_pc (threadWP env TermPost) NoErrPost tid
      { stack := (callers ++ [caller_fr]) ++ [fr_go], state := .Enabled, unwind_payloads := up }
      env (callers ++ [caller_fr]) fr_go flagTmpLoc (.Int cacheU8IntTy) (Size.fromBytesConst 1) Align.ONE
      flagTmpPtr ⟨[(retLocal, ret_ptr)]⟩ flagTmpId rfl hfty_flag0 (u8_layout?_pc T) hrem_go hprov_flag
      $$ [Hfinfo4 Hfalive4 Hfuninit_go]
    · pc_frame
    iapply wpi_wand $$ Hsd_go
    iintro %th_go1 %hth_go1; subst hth_go1
    iexists (callers ++ [caller_fr]), { fr_go with locals := ⟨[(retLocal, ret_ptr)]⟩ }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    let fr_go1 : StackFrame (BasicMem T) := { fr_go with locals := ⟨[(retLocal, ret_ptr)]⟩, next_stmt := fr_go.next_stmt + 1 }
    have hblk_go1 : fr_go1.func.blocks.get fr_go1.next_block = some goBlk := hblk_go
    have heq_go1 : (fr_go1.next_stmt == goBlk.statements.len) = true := rfl
    iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_go1 up goBlk innerStartBb hblk_go1 heq_go1 rfl)
    inext
    icases (cacheEntryLockTok_0_checkout env entry) $$ Htok4 with
      ⟨Hfh, %retBufPtr0, %⟨hgetB0, hinbB0⟩, Hbuf_uninit, HinitRes⟩
    let fr_in : StackFrame (BasicMem T) := fr_go1.jumpToBlock innerStartBb
    ieval (unfold frame_ret_pts) at Hret_pts4
    icases Hret_pts4 with ⟨%rid, %rsz, %ral, ⟨%_, %hrprov, %hrpos, %hral, %hrlay⟩, #Hrinfo, Hralive, Hruninit⟩
    let exits_in : BbName → Thread (BasicMem T) → IProp GF := fun bb th =>
      iprop(⌜bb = storeRetBb⌝ ∗
        ∃ (fr' : StackFrame (BasicMem T)) (retVal : Value (BasicProvenance Unit)),
          ⌜th = { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up } ∧
            fr'.func = func ∧
            fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
            fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
            fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
          alloc_info (T := T) rid .Stack ret_ptr.addr rsz ral ∗
          alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
          place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗
          entry.P retVal ∗ Extra)
    have hfr_in_eq :
        ({ stack := (callers ++ [caller_fr]) ++ [fr_in], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) =
        { stack := callers ++ [caller_fr, fr_in], state := .Enabled, unwind_payloads := up } := by simp
    rw [hfr_in_eq]
    iapply (cfg_region_wp_seq env TermPost tid exits_in exits
      { stack := callers ++ [caller_fr, fr_in], state := .Enabled, unwind_payloads := up })
    isplitl [HinitRes Hextra4 Hralive Hruninit]
    · ieval (unfold promotedCacheInnerBody) at Hbody
      iapply Hbody $$ %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits_in
        [] [Hinv] [HinitRes] [Hextra4] [Hralive Hruninit]
      · ipureintro; exact ⟨hfr_func, hfr_spa, rfl, rfl, hfr_extra, rfl, hrprov, hrpos, hral, hrlay.1⟩
      · iexact Hinv
      · iexact HinitRes
      · iexact Hextra4
      · unfold frame_ret_pts; iexists rid, rsz, ral
        have hloc_in_ret : fr_in.locals.get fr_in.func.ret = some ret_ptr := by
          change (SpecMap.mk [(retLocal, ret_ptr)]).get callee_fr.func.ret = some ret_ptr
          rw [hfr_func, hwf.hret]; simp [SpecMap.get, Std.ReflOrd.compare_self]
        isplitr; · ipureintro; exact ⟨hloc_in_ret, hrprov, hrpos, hral, hrlay⟩
        pc_frame
      · iintro %fr' %retVal ⟨%hfr', #Hri_b, Hra_b, Hrv_b, #HP_b, Hextra_b⟩
        isplitr; · ipureintro; rfl
        iexists fr', retVal; isplitr; · ipureintro; exact ⟨rfl, hfr'⟩
        pc_frame
    iintro %bb_e %th_e %_ ⟨%hbb_e, %fr', %retVal, ⟨%hth_e, %hff', %hspa', %hnb', %hst', %hex', %hlocs'⟩,
      #Hri_e, Hra_e, Hrv_e, #HP_e, Hextra_e⟩
    rcases hbb_e.symm with rfl
    subst hth_e
    rw [show (callers ++ [caller_fr, fr'] : SpecList (StackFrame (BasicMem T))) =
      (callers ++ [caller_fr]) ++ [fr'] by simp]
    iapply (cfg_region_wp_promotedCacheInner_storeAndPublish hwide env TermPost tid callers caller_fr fr'
      nb ub caller_ret_ptr ret_ptr retBufPtr0 up N func lockName caches entry rid rsz ral
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
      retVal hwf hmem hret_wf hunit_wf hLocalsValid hmax1 hgetB0 hinbB0 hff' hspa' hnb' hst' hlocs'
      hrprov hrlay.1 Extra)
    pc_frame
  · -- `fIn = 1 ∨ fIn = 2`: branch to `cachedBb`, return frozen `retBuf` value & `entry.P ret_val`
    have hsw12 : ((SpecMap.empty.insert (0 : Int) goBb).2.get fIn).getD cachedBb = cachedBb := by
      rcases hf12 with rfl | rfl <;>
      · change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 goBb).get _) cachedBb = _
        rw [specMap_get_insertOnly_ne _ (by decide)]; rfl
    rw [hsw12]
    icases (cacheEntryLockTok_published_witness env entry fIn hf12) $$ Htok4 with
      ⟨Htok_c, %retBufPtr_c, %v_c, %⟨hgetB_c, hinbB_c⟩, #Hro_c, _, #HP_c⟩
    let fr_c : StackFrame (BasicMem T) := fr1.jumpToBlock cachedBb
    have hrem_c : fr_c.locals.remove flagTmpLoc = (some flagTmpPtr, ⟨[(retLocal, ret_ptr)]⟩) := by
      change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).remove flagTmpLoc = _
      refine specMap_remove_insertOnly_self_pc _ _ _ ?_
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hwf.hdist_rf
    ihave Hfuninit_c := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int fIn) (.Int cacheU8IntTy)) $$ Hfuninit4
    let Extra_c : IProp GF := iprop(cacheEntryLockTok T env entry fIn ∗ Extra)
    ihave Hret_pts4 := (frame_ret_pts_congr env fr1 { fr_c with locals := ⟨[(retLocal, ret_ptr)]⟩ } ret_ptr entry.retTy rfl
      (by change ((SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr).get callee_fr.func.ret =
            (SpecMap.mk [(retLocal, ret_ptr)]).get callee_fr.func.ret
          rw [hfr_func, hwf.hret, specMap_get_insertOnly_ne _ hwf.hdist_rf.symm])) $$ Hret_pts4
    iapply (promotedCache_retBb_wp_extra hwide env TermPost tid callers caller_fr fr_c nb ub
      caller_ret_ptr ret_ptr retBufPtr_c flagTmpPtr up func entry.retBufName entry.retTy (.Int cacheU8IntTy)
      (Size.fromBytesConst 1) Align.ONE flagTmpId retLocal flagTmpLoc cachedBb v_c entry.P Extra_c
      hwf.hret hwf.hloc_ret hwf.hloc_flag (u8_layout?_pc T) hret_wf
      hwf.hcached hfr_func hfr_spa rfl rfl hrem_c hprov_flag hgetB_c hinbB_c)
    isr Hderef; isr Hfinfo4; isl Hfalive4; isl Hfuninit_c; isl Hret_pts4; isl Hcret4
    isr Hro_c; isr HP_c
    isplitl [Htok_c Hextra4]; · dsimp only [Extra_c]; isl Htok_c; iexact Hextra4
    iintro %rv_out %caller_th' %hjb #HP_out ⟨Htok_out, Hextra_out⟩ Hcr_out
    iapply Hk4 $$ [] [Htok_out Hextra_out] Hcr_out
    · ipureintro; exact hjb
    · isplitr; · iexact HP_out
      isplitl [Htok_out]
      · iexists fIn; isplitr; · ipureintro; exact hf12
        iexact Htok_out
      · iexact Hextra_out
  }
  iintro %_ %_ %_ %hf; exfalso; exact hf

/-- `live_fn_spec` counterpart to `fn_spec_promotedCacheInner`, where `hBody` operates on
`live_frame_ret_pts`, `stackSlotTok`, and `live_place_pts` while threading `Extra`. -/
theorem live_fn_spec_promotedCacheInner {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    staticInitLockInv T N env lockName caches ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      livePromotedCacheInnerBody T env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb Extra ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗
            cacheEntryLockTok T env entry fIn) ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗
            cacheEntryLockTok T env entry fPub) ∗ Extra)) := by
  iintro ⟨#Hinv, #Hderef, #Hbody⟩
  iapply fn_spec_to_live_fn_spec
  iapply (fn_spec_promotedCacheInner hwide env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra)
  isr Hinv; isr Hderef
  unfold promotedCacheInnerBody; ieval (unfold livePromotedCacheInnerBody) at Hbody; imodintro
  iintro %tid %callers %caller_fr %fr %nb %ub %crp %ret_ptr %up %rid %rsz %ral %exits %hp #Hinv' Hinit Hextra Hret Hcont
  have hrprov : ret_ptr.provenance = some (rid, ()) := hp.2.2.2.2.2.2.1
  have hrlay : entry.retTy.layout? T = some (.Sized rsz ral) := hp.2.2.2.2.2.2.2.2.2
  iapply Hbody $$ %tid %callers %caller_fr %fr %nb %ub %crp %ret_ptr %up %rid %rsz %ral %exits
    [] [Hinv'] [Hinit] [Hextra] [Hret] [Hcont]
  · ipureintro; exact hp
  · iexact Hinv'
  · iexact Hinit
  · iexact Hextra
  · iapply (live_frame_ret_pts_iff env fr ret_ptr entry.retTy).mpr; iexact Hret
  · iintro %fr' %retVal ⟨%hp', Htok, Hlive, #HP, Hextra'⟩
    have hplace_eq : cachePlace ret_ptr = ⟨⟨⟨ret_ptr.addr, some (rid, ())⟩, .none⟩, true⟩ := by
      cases ret_ptr with | mk a pr => simp only [cachePlace, ThinPointer.widen]; cases hrprov; rfl
    have hst := stackSlotTok_live_place_pts_to_place_pts_and_alive (GF := GF) env rid .Stack ret_ptr.addr rsz ral
      retVal entry.retTy hrlay
    rw [← hplace_eq] at hst
    icases hst $$ [Htok Hlive] with ⟨#Hri, Hra, Hpts⟩
    · isl Htok; iexact Hlive
    iapply Hcont
    isplitr; · ipureintro; exact hp'
    isr Hri; isl Hra; isl Hpts; isr HP; iexact Hextra'

/-- Fresh (`fIn = 0`) specialization of `fn_spec_promotedCacheInner` with `Extra` framing. -/
theorem fn_spec_promotedCacheInner_fresh {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    staticInitLockInv T N env lockName caches ∗ cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheInnerBody T env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb Extra ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0 ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗ Extra)) := by
  iintro Hpre
  ihave #Hspec := fn_spec_promotedCacheInner hwide env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra $$ Hpre
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure ⟨%hargs, Htok, Hextra⟩ Hret Hpre Hcret Hcont
  ispecialize Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iapply Hspec $$ [] [Htok Hextra] Hret Hpre Hcret Hcont
  · ipureintro; exact hpure
  · isplitr; · ipureintro; exact hargs
    isplitl [Htok]
    · iexists 0; isplitr; · ipureintro; exact Or.inl rfl
      iexact Htok
    · iexact Hextra

/-- Fresh (`fIn = 0`) specialization of `live_fn_spec_promotedCacheInner` with `Extra` framing. -/
theorem live_fn_spec_promotedCacheInner_fresh {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    staticInitLockInv T N env lockName caches ∗ cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      livePromotedCacheInnerBody T env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb Extra ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0 ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub) ∗ Extra)) := by
  iintro Hpre
  ihave #Hspec := live_fn_spec_promotedCacheInner hwide env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra $$ Hpre
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure ⟨%hargs, Htok, Hextra⟩ Hret Hpre Hcret Hcont
  ispecialize Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iapply Hspec $$ [] [Htok Hextra] Hret Hpre Hcret Hcont
  · ipureintro; exact hpure
  · isplitr; (· ipureintro; exact hargs)
    isplitl [Htok]; (· iexists 0; isplitr; (· ipureintro; exact Or.inl rfl); iexact Htok)
    iexact Hextra

/-- No-`Extra` (`emp`-eliminated) specialization of `fn_spec_promotedCacheInner_fresh`,
matching the exact inner `fn_spec` shape expected by `fn_spec_promotedCacheOuter_noDeps`. -/
theorem fn_spec_promotedCacheInner_fresh_noExtra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N env lockName caches ∗ cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheInnerBody T env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb emp ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) := by
  iintro Hpre
  ihave #Hspec := fn_spec_promotedCacheInner_fresh hwide env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 emp $$ Hpre
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure ⟨%hargs, Htok⟩ Hret Hpre Hcret Hcont
  ispecialize Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iapply Hspec $$ [] [Htok] Hret Hpre Hcret
  · ipureintro; exact hpure
  · isplitr; (· ipureintro; exact hargs)
    isl Htok; itrivial
  · iintro %ret_val %th' %hp' ⟨#HP, ⟨%fPub, %hfPub, Htok'⟩, _⟩ Hpts
    iapply Hcont $$ %ret_val %th' [] [Htok'] [Hpts]
    · ipureintro; exact hp'
    · isplitr; (· iexact HP); iexists fPub; isplitr; (· ipureintro; exact hfPub); iexact Htok'
    · iexact Hpts

/-- No-`Extra` (`emp`-eliminated) specialization of `live_fn_spec_promotedCacheInner_fresh`,
matching the exact inner `live_fn_spec` shape expected by
`fn_spec_promotedCacheOuter_noDeps_liveInner` and `live_fn_spec_promotedCacheOuter_noDeps`. -/
theorem live_fn_spec_promotedCacheInner_fresh_noExtra {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N env lockName caches ∗ cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      livePromotedCacheInnerBody T env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb emp ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) := by
  iintro Hpre
  ihave #Hspec := live_fn_spec_promotedCacheInner_fresh hwide env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 emp $$ Hpre
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure ⟨%hargs, Htok⟩ Hret Hpre Hcret Hcont
  ispecialize Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iapply Hspec $$ [] [Htok] Hret Hpre Hcret
  · ipureintro; exact hpure
  · isplitr; (· ipureintro; exact hargs)
    isl Htok; itrivial
  · iintro %ret_val %th' %hp' ⟨#HP, ⟨%fPub, %hfPub, Htok'⟩, _⟩ Hpts
    iapply Hcont $$ %ret_val %th' [] [Htok'] [Hpts]
    · ipureintro; exact hp'
    · isplitr; (· iexact HP); iexists fPub; isplitr; (· ipureintro; exact hfPub); iexact Htok'
    · iexact Hpts

end PromotedCacheInner

/-! ## Section 4: Single-Cache Convenience Wrappers (`promotedCacheInv`) -/

section SingleCacheWPWrappers

/-- Single-cache specialization of `fn_spec_promotedCacheOuter_noDeps` (`promotedCacheInv`). -/
theorem fn_spec_promotedCacheOuter_single_noDeps {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (entry : PromotedCacheEntry GF) (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    promotedCacheInv T N env lockName entry ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P :=
  fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName [entry] entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (List.mem_singleton.mpr rfl) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs

/-- Single-cache specialization of `live_fn_spec_promotedCacheOuter_noDeps` (`promotedCacheInv`). -/
theorem live_fn_spec_promotedCacheOuter_single_noDeps {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (entry : PromotedCacheEntry GF) (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    promotedCacheInv T N env lockName entry ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P :=
  live_fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName [entry] entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (List.mem_singleton.mpr rfl) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs

/-- Single-cache specialization of `fn_spec_promotedCacheInner` (`promotedCacheInv`). -/
theorem fn_spec_promotedCacheInner_single {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    promotedCacheInv T N env lockName entry ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      promotedCacheInnerBody T env TermPost N func lockName [entry] entry retLocal innerStartBb storeRetBb Extra ⊢
      fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗
            cacheEntryLockTok T env entry fIn) ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗
            cacheEntryLockTok T env entry fPub) ∗ Extra)) :=
  fn_spec_promotedCacheInner hwide env TermPost N func lockName [entry] entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf (List.mem_singleton.mpr rfl) hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra

/-- Single-cache specialization of `live_fn_spec_promotedCacheInner` (`promotedCacheInv`). -/
theorem live_fn_spec_promotedCacheInner_single {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    promotedCacheInv T N env lockName entry ∗
      cacheCheckDerefProp T env TermPost entry.retTy entry.P ∗
      livePromotedCacheInnerBody T env TermPost N func lockName [entry] entry retLocal innerStartBb storeRetBb Extra ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗
            cacheEntryLockTok T env entry fIn) ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗
            cacheEntryLockTok T env entry fPub) ∗ Extra)) :=
  live_fn_spec_promotedCacheInner hwide env TermPost N func lockName [entry] entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf (List.mem_singleton.mpr rfl) hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra

end SingleCacheWPWrappers

/-! ## Section 5: 2-Cache Instantiation Smoke Check (`TwoCacheSmokeTest`) -/

section TwoCacheSmokeTest

/-- Allocation smoke check (`[P2-2]`): unpacks `retBufLazy`'s `global_init_res` FIRST via
`global_init_res_uninit_place_pts` so a lazy-static entry `e_lazy` can keep exclusive
`alloc_alive retBufId .Global szLazy (.own 1)` inside `e_lazy.InitRes`, converts `e_const`'s
`cacheEntryInitBundle` via `cacheEntryInitBundle_to_unpacked`, and allocates
`staticInitLockInv T N env lockName [e_lazy, e_const]` via `staticInitLockInv_alloc_unpacked`. -/
theorem twoCache_alloc_smoke {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (lockName flagLazy retBufLazy : GlobalName) (retTyLazy : Ty)
    (szLazy : Size) (alLazy : Align) (hlayLazy : retTyLazy.layout? T = some (.Sized szLazy alLazy))
    (PLazy : Value (BasicProvenance Unit) → IProp GF) (hPLazy : ∀ v, Persistent (PLazy v))
    (e_const : PromotedCacheEntry GF) :
    global_init_res T env (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
      global_init_res T env (flagLazy, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
      global_init_res T env
        (retBufLazy, { bytes := List.replicate szLazy.bytes.toNat none, relocations := [], align := alLazy }) ∗
      cacheEntryInitBundle T env e_const
      ⊢ |={E}=>
        ∃ (e_lazy : PromotedCacheEntry GF),
          ⌜e_lazy.flagName = flagLazy ∧ e_lazy.retBufName = retBufLazy ∧ e_lazy.retTy = retTyLazy⌝ ∗
          staticInitLockInv T N env lockName [e_lazy, e_const] ∗
          cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
          cacheGlobalAllocRes T env flagLazy ⟨1⟩ Align.ONE ∗
          cacheGlobalAllocRes T env e_const.flagName ⟨1⟩ Align.ONE ∗
          (∃ (szC : Size) (alC : Align),
            ⌜e_const.retTy.layout? T = some (.Sized szC alC)⌝ ∗
            cacheGlobalAllocRes T env e_const.retBufName szC alC) := by
  iintro ⟨Hlock, HflagL, HbufL, Hconst⟩
  icases (global_init_res_uninit_place_pts T env retBufLazy retTyLazy szLazy alLazy hlayLazy) $$ HbufL with
    ⟨%retBufPtr, %retBufId, %⟨hgetB, _, _, _, _, hinbB0⟩, #_, HaliveB, HptsB⟩
  let e_lazy : PromotedCacheEntry GF :=
    { flagName := flagLazy
      retBufName := retBufLazy
      retTy := retTyLazy
      InitRes := alloc_alive (T := T) retBufId .Global szLazy (.own 1)
      P := PLazy
      hP_pers := hPLazy }
  icases (cacheEntryInitBundle_to_unpacked env e_const) $$ Hconst with ⟨Hconst_unp, Hconst_ret⟩
  have hbundles :
      global_init_res T env (flagLazy, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
        place_pts_uninit T env (cachePlace retBufPtr) (.own 1) retTyLazy ∗
        alloc_alive (T := T) retBufId .Global szLazy (.own 1) ∗
        cacheEntryUnpackedInitBundle T env e_const ⊢@{IProp GF}
        ([∗list] e ∈ [e_lazy, e_const], cacheEntryUnpackedInitBundle T env e) := by
    iintro ⟨HfL, HpL, HaL, HcU⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle T env e)).2
    isplitl [HfL HpL HaL]
    · unfold cacheEntryUnpackedInitBundle
      isl HfL
      isplitl [HpL]
      · iexists retBufPtr; isplitr; · ipureintro; exact ⟨hgetB, hinbB0⟩
        iexact HpL
      · iexact HaL
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryUnpackedInitBundle T env e)).2
      iexact HcU
  imod (staticInitLockInv_alloc_unpacked N E env lockName [e_lazy, e_const]) $$ [Hlock HflagL HptsB HaliveB Hconst_unp]
    with ⟨#Hinv, HalLock, HallocFlags⟩
  · isl Hlock
    iapply hbundles
    isl HflagL; isl HptsB; isl HaliveB; iexact Hconst_unp
  imodintro
  iexists e_lazy
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr; · iexact Hinv
  isl HalLock
  icases BigSepL.bigSepL_cons.1 $$ HallocFlags with ⟨HalFlagL, HallocFlags'⟩
  icases BigSepL.bigSepL_singleton.1 $$ HallocFlags' with HalFlagC
  isl HalFlagL; isl HalFlagC; iexact Hconst_ret

private theorem specMap_mem_insertOnly_pc {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    ∀ p ∈ (m.insertOnly k v).entries, p.1 = k ∨ p ∈ m.entries := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    intro p hp
    change p ∈ [(k, v)] at hp
    simp only [List.mem_singleton] at hp
    exact Or.inl (by rw [hp])
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    intro p hp
    rw [specMap_insertOnly_cons_pc] at hp
    cases hcmp : compare k ek with
    | lt =>
      rw [hcmp] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr hp'
    | eq =>
      rw [hcmp] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hp')
    | gt =>
      rw [hcmp] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih p hp' with hpk | hptl
        · exact Or.inl hpk
        · exact Or.inr (List.mem_cons_of_mem _ hptl)

private theorem twoCache_chkConst_to_pub {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (outerFn innerConstFn : Function) (lockName : GlobalName)
    (e_lazy e_const : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc cRetTmpLoc cRetLocal cFlagTmpLoc cUnitTmpLoc : LocalName)
    (preStartBb chkCBb swCBb callCBb deadCBb pubStartBb unlockBb : BbName)
    (cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb : BbName)
    (hwfOuter : PromotedCacheOuterWf outerFn lockName e_lazy.flagName e_lazy.retBufName e_lazy.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb [e_lazy.flagName, e_const.flagName])
    (hwfInner : PromotedCacheInnerWf innerConstFn e_const.flagName e_const.retBufName e_const.retTy
      cRetLocal cFlagTmpLoc cUnitTmpLoc cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb)
    (hc_ret_wf : e_const.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hOuterLocals : outerFn.localsValidSize T = true)
    (hInnerLocals : innerConstFn.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hcRetLoc : outerFn.locals.get cRetTmpLoc = some e_const.retTy)
    (hcRetDistR : cRetTmpLoc ≠ retLocal) (hcRetDistF : cRetTmpLoc ≠ flagTmpLoc)
    (cRetSz : Size) (cRetAl : Align) (hcRetLay : e_const.retTy.layout? T = some (.Sized cRetSz cRetAl))
    (innerConstFnName : FnName)
    (hchkC : outerFn.blocks.get chkCBb = some ⟨[],
      .Intrinsic .AtomicLoad [cachePtrExpr e_const.flagName] (.Local flagTmpLoc) (some swCBb), .Regular⟩)
    (hswC : outerFn.blocks.get swCBb = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 callCBb).2 pubStartBb, .Regular⟩)
    (hcallC : outerFn.blocks.get callCBb = some ⟨[.StorageLive cRetTmpLoc],
      .Call (.Constant (.FnPointer innerConstFnName) (.Ptr .FnPtr))
        outerFn.calling_convention [] (.Local cRetTmpLoc) (some deadCBb) none, .Regular⟩)
    (hdeadC : outerFn.blocks.get deadCBb = some ⟨[.StorageDead cRetTmpLoc], .Goto pubStartBb, .Regular⟩)
    (innerConstFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : env.fn_ptrs.get innerConstFnName = some innerConstFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerConstFnPtr.widen none))).run = .ret (.ok innerConstFn))
    (hInnerWf : Function.Wf T innerConstFn env.prog)
    (hInnerConv : outerFn.calling_convention = innerConstFn.calling_convention)
    (hInnerRet : innerConstFn.locals.get innerConstFn.ret = some e_const.retTy)
    (hAbi : checkAbiCompatibility e_const.retTy e_const.retTy = .ret true) (hInnerArgs : innerConstFn.args = [])
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr flagTmpPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (hfr_eq : fr.func = outerFn ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr.next_block = chkCBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
      fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr) :
    staticInitLockInv T N env lockName [e_lazy, e_const] ∗
      cacheCheckDerefProp T env TermPost e_const.retTy e_const.P ∗
      livePromotedCacheInnerBody T env TermPost N innerConstFn lockName [e_lazy, e_const] e_const
        cRetLocal cInnerStartBb cStoreRetBb emp ∗
      staticInitLockTok T env lockName ∗
      cacheEntryReadyToPublish T env e_lazy ∗
      (∃ fC : Int, ⌜fC = 0 ∨ fC = 1 ∨ fC = 2⌝ ∗ cacheEntryLockTok T env e_const fC) ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      frame_ret_pts T env fr ret_ptr e_lazy.retTy ∗
      (∀ fr',
        ⌜fr'.func = outerFn ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
          fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
          fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
        staticInitLockTok T env lockName ∗
        ([∗list] e ∈ [e_lazy, e_const], cacheEntryReadyToPublish T env e) ∗
        ([∗list] e ∈ ([] : List (PromotedCacheEntry GF)),
          ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
        place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
        frame_ret_pts T env fr' ret_ptr e_lazy.retTy -∗
        exits pubStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  rcases hfr_eq with ⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs⟩
  iintro ⟨#Hinv, #HderefC, #HcBody, HL_tok, HreadyL, ⟨%fC, %hfC, HtokC⟩, Hfuninit, Hret_pts, Hpost⟩
  ihave Hinv_u := Hinv
  ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  have hmemC : e_const ∈ [e_lazy, e_const] := List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  obtain ⟨⟨flagPtrC, hgetFC, hinbFC⟩, _⟩ := hentriesPtr e_const hmemC
  let chkCBlk : BasicBlock := ⟨[], .Intrinsic .AtomicLoad
    [cachePtrExpr e_const.flagName] (.Local flagTmpLoc) (some swCBb), .Regular⟩
  let swCBlk : BasicBlock := ⟨[], .Switch (.Load (.Local flagTmpLoc))
    (SpecMap.empty.insert 0 callCBb).2 pubStartBb, .Regular⟩
  let callCBlk : BasicBlock := ⟨[.StorageLive cRetTmpLoc],
    .Call (.Constant (.FnPointer innerConstFnName) (.Ptr .FnPtr))
      outerFn.calling_convention [] (.Local cRetTmpLoc) (some deadCBb) none, .Regular⟩
  let deadCBlk : BasicBlock := ⟨[.StorageDead cRetTmpLoc], .Goto pubStartBb, .Regular⟩
  have hblkC : fr.func.blocks.get fr.next_block = some chkCBlk := by rw [hff, hfbb]; exact hchkC
  have heqC : (fr.next_stmt == chkCBlk.statements.len) = true := by rw [hfstmt]; rfl
  have hfty_flag : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hff]; exact hwfOuter.hloc_flag
  have hloc_flag : fr.locals.get flagTmpLoc = some flagTmpPtr := by
    rw [hflocs]; exact specMap_get_insertOnly_self _ _ _
  rw [show (callers ++ [caller_fr, fr] : SpecList (StackFrame (BasicMem T))) =
    (callers ++ [caller_fr]) ++ [fr] by simp]
  let thC : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
  let Kpost : IProp GF := iprop(∀ fr',
    ⌜fr'.func = outerFn ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
      fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
    staticInitLockTok T env lockName ∗
    ([∗list] e ∈ [e_lazy, e_const], cacheEntryReadyToPublish T env e) ∗
    ([∗list] e ∈ ([] : List (PromotedCacheEntry GF)),
      ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
    frame_ret_pts T env fr' ret_ptr e_lazy.retTy -∗
    exits pubStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up })
  let RC : IProp GF := iprop(
    staticInitLockTok T env lockName ∗
    cacheEntryReadyToPublish T env e_lazy ∗
    frame_ret_pts T env fr ret_ptr e_lazy.retTy ∗ Kpost)
  iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr up chkCBlk
    .AtomicLoad [cachePtrExpr e_const.flagName] flagTmpLoc flagTmpPtr (.Int cacheU8IntTy) swCBb
    [(.Ptr (flagPtrC.widen none), cacheRawPtrTy)]
    iprop(staticInitLockInv T N env lockName [e_lazy, e_const] ∗ cacheEntryLockTok T env e_const fC)
    RC (fun v => iprop(⌜v = .Int fC⌝ ∗ cacheEntryLockTok T env e_const fC))
    hblkC heqC rfl hfty_flag hloc_flag hu8_wf
    (iwp_evalArgs_ptr_pc (threadWP env TermPost) tid thC env e_const.flagName flagPtrC hgetFC hinbFC)
    (by
      iintro ⟨#Hi, Htok_in⟩
      ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid thC env
        N lockName [e_lazy, e_const] e_const flagPtrC fC hmemC hmax1 hgetFC $$ [Htok_in]
      · pc_frame
      iapply wpi_wand $$ Hld
      iintro %r ⟨%hr, Htok_out⟩
      isplitr; · ipureintro; exact congrArg Prod.snd hr
      isplitr; · unfold val_valid; rw [congrArg Prod.fst hr]; ipureintro; exact u8_canRepresent_of_cases hfC
      isplitr; · ipureintro; exact congrArg Prod.fst hr
      iexact Htok_out))
  inext
  isplitl [HtokC]; · isr Hinv; iexact HtokC
  isl Hfuninit
  isplitl [HL_tok HreadyL Hret_pts Hpost]
  · isl HL_tok; isl HreadyL; isl Hret_pts; iexact Hpost
  iintro %vC ⟨%hvC, HtokC⟩ Hfpts ⟨HL_tok, HreadyL, Hret_pts, Hpost⟩
  subst vC
  let fr_sw : StackFrame (BasicMem T) := fr.jumpToBlock swCBb
  have hblk_sw : fr_sw.func.blocks.get fr_sw.next_block = some swCBlk := by
    change fr.func.blocks.get swCBb = _; rw [hff]; exact hswC
  have heq_sw : (fr_sw.next_stmt == swCBlk.statements.len) = true := rfl
  let Rsw : IProp GF := iprop(
    staticInitLockTok T env lockName ∗
    cacheEntryReadyToPublish T env e_lazy ∗
    cacheEntryLockTok T env e_const fC ∗
    frame_ret_pts T env fr_sw ret_ptr e_lazy.retTy ∗ Kpost)
  iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr_sw up swCBlk
    flagTmpLoc flagTmpPtr (SpecMap.empty.insert 0 callCBb).2 pubStartBb fC
    hblk_sw heq_sw rfl hfty_flag hloc_flag hu8_wf Rsw)
  isl Hfpts
  isplitl [HL_tok HreadyL HtokC Hret_pts Hpost]
  · inext
    ihave Hret_pts := (frame_ret_pts_congr env fr fr_sw ret_ptr e_lazy.retTy rfl rfl) $$ Hret_pts
    isl HL_tok; isl HreadyL; isl HtokC; isl Hret_pts; iexact Hpost
  inext
  iintro ⟨Hfpts, HL_tok, HreadyL, HtokC, Hret_pts, Hpost⟩
  ihave Hfuninit := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int fC) (.Int cacheU8IntTy)) $$ Hfpts
  rcases hfC with rfl | hfC12
  · have hswC0 : ((SpecMap.empty.insert (0 : Int) callCBb).2.get 0).getD pubStartBb = callCBb := by
      change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 callCBb).get 0) pubStartBb = _
      rw [specMap_get_insertOnly_self]; rfl
    rw [hswC0]
    let fr_c0 : StackFrame (BasicMem T) := fr_sw.jumpToBlock callCBb
    have hblk_c0 : fr_c0.func.blocks.get fr_c0.next_block = some callCBlk := by
      change fr.func.blocks.get callCBb = _; rw [hff]; exact hcallC
    have hne_c0 : (fr_c0.next_stmt == callCBlk.statements.len) = false := rfl
    have hst_c0 : callCBlk.statements.indexAtM fr_c0.next_stmt = .ret (.StorageLive cRetTmpLoc) := rfl
    have hfty_c0 : fr_c0.func.locals.indexAtM cRetTmpLoc = .ret e_const.retTy := by
      change SpecMap.indexAtM fr.func.locals cRetTmpLoc = _
      dsimp [SpecMap.indexAtM]; rw [hff, hcRetLoc]; rfl
    have hnot_c0 : ∀ p ∈ fr_c0.locals.entries, p.1 ≠ cRetTmpLoc := by
      intro p hp
      change p ∈ fr.locals.entries at hp
      rw [hflocs] at hp
      rcases specMap_mem_insertOnly_pc (SpecMap.mk [(retLocal, ret_ptr)]) flagTmpLoc flagTmpPtr p hp with
        hpf | hpr
      · rw [hpf]; exact hcRetDistF.symm
      · simp only [List.mem_singleton] at hpr; rw [hpr]; exact hcRetDistR.symm
    have hrem_c0 : fr_c0.locals.remove cRetTmpLoc = (none, fr_c0.locals) :=
      specMap_remove_not_mem_pc _ _ hnot_c0
    have hcval : Target.validSize T cRetSz = true :=
      _root_.MiniRust.Function.localsValidSize_spec hOuterLocals hcRetLoc hcRetLay
    iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_c0 up callCBlk _
      hblk_c0 hne_c0 hst_c0)
    inext
    ihave Hsl := iwp_evalStatement_storageLive_live (threadWP env TermPost) NoErrPost tid
      { stack := (callers ++ [caller_fr]) ++ [fr_c0], state := .Enabled, unwind_payloads := up }
      env (callers ++ [caller_fr]) fr_c0 cRetTmpLoc e_const.retTy cRetSz cRetAl fr_c0.locals
      rfl hfty_c0 hcRetLay hrem_c0 hcval $$ []
    · itrivial
    iapply wpi_wand $$ Hsl
    iintro %th_c1 ⟨%cRetId, %cRetAddr, ⟨%hcgt, %hcal, %hcinb, %hth_c1⟩, Hctok, Hclive_uninit⟩
    subst hth_c1
    let cRetPtr : ThinPointer (BasicProvenance Unit) := { addr := cRetAddr, provenance := some (cRetId, ()) }
    let fr_c1 : StackFrame (BasicMem T) :=
      { fr_c0 with locals := fr_c0.locals.insertOnly cRetTmpLoc cRetPtr, next_stmt := fr_c0.next_stmt + 1 }
    iexists (callers ++ [caller_fr]), { fr_c0 with locals := fr_c0.locals.insertOnly cRetTmpLoc cRetPtr }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    ihave #HinnerSpec := live_fn_spec_promotedCacheInner_fresh_noExtra hwide env TermPost N innerConstFn lockName
      [e_lazy, e_const] e_const cRetLocal cFlagTmpLoc cUnitTmpLoc
      cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb
      hwfInner hmemC hc_ret_wf hu8_wf hunit_wf hInnerLocals hmax1 $$ []
    · isr Hinv; isr HderefC; iexact HcBody
    have hblk_c1 : fr_c1.func.blocks.get fr_c1.next_block = some callCBlk := hblk_c0
    have heq_c1 : (fr_c1.next_stmt == callCBlk.statements.len) = true := rfl
    let th_c1 : Thread (BasicMem T) :=
      { stack := (callers ++ [caller_fr]) ++ [fr_c1], state := .Enabled, unwind_payloads := up }
    have hcur_c1 : th_c1.curFrame = .ret fr_c1 := Thread.curFrame_append_singleton _ _ _ _
    have hfty_c1 : fr_c1.func.locals.get cRetTmpLoc = some e_const.retTy := by
      change fr.func.locals.get cRetTmpLoc = _; rw [hff]; exact hcRetLoc
    have hloc_c1 : fr_c1.locals.get cRetTmpLoc = some cRetPtr := specMap_get_insertOnly_self _ _ _
    let Pre_c : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF := fun args =>
      iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env e_const 0)
    let Post_c : Value (BasicProvenance Unit) → IProp GF := fun ret_val =>
      iprop(e_const.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env e_const fPub)
    let Pc1 : IProp GF := iprop(
      live_fn_spec env TermPost innerConstFn Pre_c Post_c ∗
      staticInitLockTok T env lockName ∗
      cacheEntryReadyToPublish T env e_lazy ∗
      cacheEntryLockTok T env e_const 0 ∗
      place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      stackSlotTok T cRetId .Stack cRetAddr cRetSz cRetAl ∗
      live_place_pts_uninit T env (cachePlace cRetPtr) (.own 1) e_const.retTy ∗
      frame_ret_pts T env fr_c1 ret_ptr e_lazy.retTy ∗ Kpost)
    iapply (cfg_region_wp_call_live_pc hwide env TermPost tid exits (callers ++ [caller_fr]) fr_c1 up callCBlk
      (.Constant (.FnPointer innerConstFnName) (.Ptr .FnPtr)) outerFn.calling_convention [] (.Local cRetTmpLoc)
      deadCBb none innerConstFn Pre_c Post_c Pc1 hblk_c1 heq_c1 rfl)
    · iintro ⟨#Hinner_a, HL_tok, HreadyL, HtokC, Hfuninit, Hctok, Hclive_uninit, Hret_pts, Hpost⟩
      let Qc1 : IProp GF := iprop(
        live_fn_spec env TermPost innerConstFn Pre_c Post_c ∗
        staticInitLockTok T env lockName ∗
        cacheEntryReadyToPublish T env e_lazy ∗
        cacheEntryLockTok T env e_const 0 ∗
        place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
        stackSlotTok T cRetId .Stack cRetAddr cRetSz cRetAl ∗
        live_place_pts_uninit T env (cachePlace cRetPtr) (.own 1) e_const.retTy ∗
        frame_ret_pts T env fr_c1 ret_ptr e_lazy.retTy ∗ Kpost)
      iapply (wpi_apply_frame_emp Qc1
        (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_c1 env
          cRetTmpLoc fr_c1 e_const.retTy cRetPtr hcur_c1 hfty_c1 hloc_c1))
      · intro ((rp_c, rt_c), th_ca)
        iintro ⟨%hp_c, #Hinner_b, HL_tok, HreadyL, HtokC, Hfuninit, Hctok, Hclive_uninit, Hret_pts, Hpost⟩
        rcases Prod.mk.inj hp_c with ⟨hpt_c, rfl⟩
        rcases Prod.mk.inj hpt_c with ⟨rfl, hrt_c⟩
        subst rt_c
        isl Hclive_uninit
        iintro Hclive_uninit
        iapply (wpi_apply_frame_emp Qc1
          (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_c1 env
            innerConstFnName (.Ptr .FnPtr) innerConstFnPtr hInnerPtr))
        · intro ((fv, ft), th_cb)
          iintro ⟨%hp_cb, #Hinner_c, HL_tok, HreadyL, HtokC, Hfuninit, Hctok, Hclive_uninit, Hret_pts, Hpost⟩
          rcases Prod.mk.inj hp_cb with ⟨hvt_cb, rfl⟩
          rcases Prod.mk.inj hvt_cb with ⟨rfl, _⟩
          isplitr; · ipureintro; exact hInnerFrom
          dsimp only [evalArgsWP]
          iexists e_const.retTy, cRetPtr, (callers ++ [caller_fr]), fr_c1, up
          isplitr
          · ipureintro
            refine ⟨hInnerWf, hInnerLocals, hInnerConv, hInnerRet, hAbi, by simp [hInnerArgs],
              fun _ _ _ hmem_a => by simp [hInnerArgs] at hmem_a, rfl, rfl⟩
          isplitr; · unfold listSep; itrivial
          isr Hinner_c
          isplitl [HtokC]; · isplitr; (· ipureintro; rfl); iexact HtokC
          isl Hclive_uninit
          iintro %ret_val %th_dead %hjmp_dead ⟨#_, %fPub, %hfPub, HtokC_after⟩ Hc_live
          have hth_dead_eq : th_dead =
              { stack := (callers ++ [caller_fr]) ++ [fr_c1.jumpToBlock deadCBb],
                state := .Enabled, unwind_payloads := up } := by
            have hj := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_c1 .Enabled up deadCBb
            rw [hj] at hjmp_dead; injection hjmp_dead with h; exact h.symm
          subst th_dead
          let fr_dead : StackFrame (BasicMem T) := fr_c1.jumpToBlock deadCBb
          have hblk_d0 : fr_dead.func.blocks.get fr_dead.next_block = some deadCBlk := by
            change fr.func.blocks.get deadCBb = _; rw [hff]; exact hdeadC
          have heq_d0 : (fr_dead.next_stmt == deadCBlk.statements.len) = false := rfl
          have hst_d0 : deadCBlk.statements.indexAtM fr_dead.next_stmt = .ret (.StorageDead cRetTmpLoc) := rfl
          have hrem_d0 : fr_dead.locals.remove cRetTmpLoc = (some cRetPtr, fr_c0.locals) := by
            change (fr_c0.locals.insertOnly cRetTmpLoc cRetPtr).remove cRetTmpLoc = _
            exact specMap_remove_insertOnly_self_pc _ _ _ hnot_c0
          have hprov_c : cRetPtr.provenance = some (cRetId, ()) := rfl
          iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_dead up deadCBlk _
            hblk_d0 heq_d0 hst_d0)
          inext
          ihave Hsd := iwp_evalStatement_storageDead_live (threadWP env TermPost) NoErrPost tid
            { stack := (callers ++ [caller_fr]) ++ [fr_dead], state := .Enabled, unwind_payloads := up }
            env (callers ++ [caller_fr]) fr_dead cRetTmpLoc e_const.retTy cRetSz cRetAl
            cRetPtr fr_c0.locals cRetId ret_val rfl hfty_c0 hcRetLay hrem_d0 hprov_c $$ [Hctok Hc_live]
          · isl Hctok; iexact Hc_live
          iapply wpi_wand $$ Hsd
          iintro %th_d1 %hth_d1; subst hth_d1
          iexists (callers ++ [caller_fr]), { fr_dead with locals := fr_c0.locals }
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          dsimp only
          let fr_d1 : StackFrame (BasicMem T) := { fr_dead with locals := fr_c0.locals, next_stmt := fr_dead.next_stmt + 1 }
          have hblk_d1 : fr_d1.func.blocks.get fr_d1.next_block = some deadCBlk := hblk_d0
          have heq_d1 : (fr_d1.next_stmt == deadCBlk.statements.len) = true := rfl
          iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_d1 up deadCBlk
            pubStartBb hblk_d1 heq_d1 rfl)
          let fr_pub : StackFrame (BasicMem T) := fr_d1.jumpToBlock pubStartBb
          iapply (cfg_region_wp_exit env TermPost tid exits)
          isplitr; · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
          rw [show ((callers ++ [caller_fr]) ++ [fr_pub] : SpecList (StackFrame (BasicMem T))) =
            callers ++ [caller_fr, fr_pub] by simp]
          rw [show (fr_pub).next_block = pubStartBb from rfl]
          iapply Hpost
          isplitr; · ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩
          isl HL_tok
          isplitl [HreadyL HtokC_after]
          · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryReadyToPublish T env e)).2
            isl HreadyL
            iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish T env e)).2
            unfold cacheEntryReadyToPublish; ileft
            iexists fPub; isplitr; · ipureintro; exact hfPub
            iexact HtokC_after
          isplitr; · iapply BigSepL.bigSepL_nil.2; itrivial
          isl Hfuninit
          iapply (frame_ret_pts_congr env fr_c1 fr_pub ret_ptr e_lazy.retTy rfl
            (by change (fr_c0.locals.insertOnly cRetTmpLoc cRetPtr).get fr.func.ret = fr.locals.get fr.func.ret
                rw [hff, hwfOuter.hret, specMap_get_insertOnly_ne _ hcRetDistR]; rfl))
          iexact Hret_pts
        · isr Hinner_b; isl HL_tok; isl HreadyL; isl HtokC; isl Hfuninit; isl Hctok
          isl Hclive_uninit; isl Hret_pts; iexact Hpost
      · isr Hinner_a; isl HL_tok; isl HreadyL; isl HtokC; isl Hfuninit; isl Hctok
        isl Hclive_uninit; isl Hret_pts; iexact Hpost
    · inext
      ihave Hret_pts := (frame_ret_pts_congr env fr_sw fr_c1 ret_ptr e_lazy.retTy rfl
        (by change fr.locals.get fr.func.ret = (fr_c0.locals.insertOnly cRetTmpLoc cRetPtr).get fr.func.ret
            rw [hff, hwfOuter.hret, specMap_get_insertOnly_ne _ hcRetDistR]; rfl)) $$ Hret_pts
      isr HinnerSpec; isl HL_tok; isl HreadyL; isl HtokC; isl Hfuninit; isl Hctok
      isl Hclive_uninit; isl Hret_pts; iexact Hpost
  · have hswC12 : ((SpecMap.empty.insert (0 : Int) callCBb).2.get fC).getD pubStartBb = pubStartBb := by
      rcases hfC12 with rfl | rfl <;>
      · change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 callCBb).get _) pubStartBb = _
        rw [specMap_get_insertOnly_ne _ (by decide)]; rfl
    rw [hswC12]
    let fr_pub : StackFrame (BasicMem T) := fr_sw.jumpToBlock pubStartBb
    iapply (cfg_region_wp_exit env TermPost tid exits)
    isplitr; · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
    rw [show ((callers ++ [caller_fr]) ++ [fr_pub] : SpecList (StackFrame (BasicMem T))) =
      callers ++ [caller_fr, fr_pub] by simp]
    rw [show (fr_pub).next_block = pubStartBb from rfl]
    iapply Hpost
    isplitr; · ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩
    isl HL_tok
    isplitl [HreadyL HtokC]
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryReadyToPublish T env e)).2
      isl HreadyL
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish T env e)).2
      unfold cacheEntryReadyToPublish; ileft
      iexists fC; isplitr; · ipureintro; exact hfC12
      iexact HtokC
    isplitr; · iapply BigSepL.bigSepL_nil.2; itrivial
    isl Hfuninit
    iapply (frame_ret_pts_congr env fr_sw fr_pub ret_ptr e_lazy.retTy rfl rfl); iexact Hret_pts

/-- End-to-end 2-cache WP smoke check (`[e_lazy, e_const]`):
1. `outerFn` runs the real `appendStaticInitChain` check-and-switch blocks for `e_lazy`
   (`chkLBb -> swLBb -> callLBb -> chkCBb`), stepping `chkLBb -> swLBb` with
   `staticInitLock_atomicLoad_flag_locked` and checking out `e_lazy` via `cacheEntryLockTok_0_checkout`
   ONLY on the `f_lazy = 0` branch.
2. On `f_lazy = 0`, `callLBb` frames `staticInitLockTok`, `cacheEntryFlagHalfTok`, `flagTmpPtr`, and
   `frame_ret_pts`, runs with `env.global_ptrs.get e_lazy.retBufName = some retBufPtr_lazy`,
   `live_fn_spec_promotedCacheInner` (`ExtraLazy`), and `e_lazy.InitRes`, and may return either
   `.own 1` (`staticInitLock_store_flag_2`) or `global_ro_pts` (`staticInitLock_store_flag_2_ro`).
3. Both branches merge at `chkCBb -> swCBb -> (callCBb -> deadCBb) -> pubStartBb` for `e_const`,
   then `fn_spec_promotedCacheOuter` publishes `pubEntries := [e_lazy, e_const]` (length 2,
   exercising `PromotedCachePublishTailWf.cons`) and unlocks. -/
theorem twoCache_protocol_smoke {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (outerFn innerConstFn : Function) (lockName : GlobalName)
    (e_lazy e_const : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc cRetTmpLoc cRetLocal cFlagTmpLoc cUnitTmpLoc : LocalName)
    (preStartBb swLBb callLBb chkCBb swCBb callCBb deadCBb pubStartBb unlockBb : BbName)
    (cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb : BbName)
    (hwfOuter : PromotedCacheOuterWf outerFn lockName e_lazy.flagName e_lazy.retBufName e_lazy.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb [e_lazy.flagName, e_const.flagName])
    (hwfInner : PromotedCacheInnerWf innerConstFn e_const.flagName e_const.retBufName e_const.retTy
      cRetLocal cFlagTmpLoc cUnitTmpLoc cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb)
    (hret_wf : e_lazy.retTy.Wf T env.prog) (hc_ret_wf : e_const.retTy.Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hOuterLocals : outerFn.localsValidSize T = true)
    (hInnerLocals : innerConstFn.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hcRetLoc : outerFn.locals.get cRetTmpLoc = some e_const.retTy)
    (hcRetDistR : cRetTmpLoc ≠ retLocal) (hcRetDistF : cRetTmpLoc ≠ flagTmpLoc)
    (cRetSz : Size) (cRetAl : Align) (hcRetLay : e_const.retTy.layout? T = some (.Sized cRetSz cRetAl))
    (innerConstFnName : FnName)
    (hchkL : outerFn.blocks.get preStartBb = some ⟨[],
      .Intrinsic .AtomicLoad [cachePtrExpr e_lazy.flagName] (.Local flagTmpLoc) (some swLBb), .Regular⟩)
    (hswL : outerFn.blocks.get swLBb = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 callLBb).2 chkCBb, .Regular⟩)
    (hchkC : outerFn.blocks.get chkCBb = some ⟨[],
      .Intrinsic .AtomicLoad [cachePtrExpr e_const.flagName] (.Local flagTmpLoc) (some swCBb), .Regular⟩)
    (hswC : outerFn.blocks.get swCBb = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 callCBb).2 pubStartBb, .Regular⟩)
    (hcallC : outerFn.blocks.get callCBb = some ⟨[.StorageLive cRetTmpLoc],
      .Call (.Constant (.FnPointer innerConstFnName) (.Ptr .FnPtr))
        outerFn.calling_convention [] (.Local cRetTmpLoc) (some deadCBb) none, .Regular⟩)
    (hdeadC : outerFn.blocks.get deadCBb = some ⟨[.StorageDead cRetTmpLoc], .Goto pubStartBb, .Regular⟩)
    (innerConstFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : env.fn_ptrs.get innerConstFnName = some innerConstFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerConstFnPtr.widen none))).run = .ret (.ok innerConstFn))
    (hInnerWf : Function.Wf T innerConstFn env.prog)
    (hInnerConv : outerFn.calling_convention = innerConstFn.calling_convention)
    (hInnerRet : innerConstFn.locals.get innerConstFn.ret = some e_const.retTy)
    (hAbi : checkAbiCompatibility e_const.retTy e_const.retTy = .ret true) (hInnerArgs : innerConstFn.args = []) :
    staticInitLockInv T N env lockName [e_lazy, e_const] ∗
      cacheCheckDerefProp T env TermPost e_lazy.retTy e_lazy.P ∗
      cacheCheckDerefProp T env TermPost e_const.retTy e_const.P ∗
      iprop(∀ Extra : IProp GF,
        livePromotedCacheInnerBody T env TermPost N innerConstFn lockName [e_lazy, e_const] e_const
          cRetLocal cInnerStartBb cStoreRetBb Extra) ∗
      iprop(□ ∀ tid (exits : BbName → Thread (BasicMem T) → IProp GF)
        (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
        (nb : BbName) (ub : Option BbName)
        (caller_ret_ptr ret_ptr flagTmpPtr retBufPtr_lazy : ThinPointer (BasicProvenance Unit))
        (up : SpecList (ThinPointer (BasicProvenance Unit))),
        ⌜fr.func = outerFn ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
          fr.next_block = callLBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
          fr.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr ∧
          env.global_ptrs.get e_lazy.retBufName = some retBufPtr_lazy ∧
          SpecInt.inBounds retBufPtr_lazy.addr .Unsigned (Target.ptrSize T) = true⌝ -∗
        live_fn_spec env TermPost innerConstFn
          (fun args => iprop(⌜args = []⌝ ∗
            (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗
              cacheEntryLockTok T env e_const fIn) ∗
            place_pts_uninit T env (cachePlace retBufPtr_lazy) (.own 1) e_lazy.retTy ∗ e_lazy.InitRes))
          (fun ret_val => iprop(e_const.P ret_val ∗
            (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗
              cacheEntryLockTok T env e_const fPub) ∗
            place_pts_uninit T env (cachePlace retBufPtr_lazy) (.own 1) e_lazy.retTy ∗ e_lazy.InitRes)) -∗
        (∃ fC : Int, ⌜fC = 0 ∨ fC = 1 ∨ fC = 2⌝ ∗ cacheEntryLockTok T env e_const fC) -∗
        (place_pts_uninit T env (cachePlace retBufPtr_lazy) (.own 1) e_lazy.retTy ∗ e_lazy.InitRes) -∗
        (∀ fr' v_lazy,
          ⌜fr'.func = outerFn ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
            fr'.next_block = chkCBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
            fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
          (place_pts T env (cachePlace retBufPtr_lazy) (.own 1) v_lazy e_lazy.retTy ∨
            (global_ro_pts T env e_lazy.retBufName (cachePlace retBufPtr_lazy) v_lazy e_lazy.retTy ∗
              val_valid T env v_lazy e_lazy.retTy)) ∗
          e_lazy.P v_lazy ∗
          (∃ fC' : Int, ⌜fC' = 0 ∨ fC' = 1 ∨ fC' = 2⌝ ∗ cacheEntryLockTok T env e_const fC') -∗
          exits chkCBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up }) ⊢
      fn_spec env TermPost outerFn (fun args => iprop(⌜args = []⌝)) e_lazy.P := by
  iintro ⟨#Hinv, #HderefL, #HderefC, #HcBodies, #HcallL⟩
  iapply (fn_spec_promotedCacheOuter hwide env TermPost N outerFn lockName [e_lazy, e_const]
    [e_lazy, e_const] [] e_lazy retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb
    hwfOuter (List.mem_cons_self ..) (by simp) hret_wf hu8_wf hunit_wf hOuterLocals hmax1)
  isplitr; · iexact Hinv
  isplitr; · iexact HderefL
  unfold promotedCacheOuterPrePost
  imodintro
  iintro %tid %exits %callers %caller_fr %fr %nb %ub %caller_ret_ptr %ret_ptr %flagTmpPtr %up
  iintro %hp #Hinv' HL_tok Hbundle Hfuninit Hret_pts Hpost
  rcases hp with ⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs⟩
  ihave Hinv_u := Hinv'
  ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  have hmemL : e_lazy ∈ [e_lazy, e_const] := List.mem_cons_self ..
  have hmemC : e_const ∈ [e_lazy, e_const] := List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  obtain ⟨⟨flagPtrL, hgetFL, hinbFL⟩, _⟩ := hentriesPtr e_lazy hmemL
  icases (BigSepL.bigSepL_cons (Φ := fun _ e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f))).1 $$ Hbundle with
    ⟨⟨%fL, %hfL, HtokL⟩, HbundleC⟩
  icases (BigSepL.bigSepL_singleton (Φ := fun _ e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f))).1 $$ HbundleC with
    ⟨%fC, %hfC, HtokC⟩
  let chkLBlk : BasicBlock := ⟨[], .Intrinsic .AtomicLoad
    [cachePtrExpr e_lazy.flagName] (.Local flagTmpLoc) (some swLBb), .Regular⟩
  let swLBlk : BasicBlock := ⟨[], .Switch (.Load (.Local flagTmpLoc))
    (SpecMap.empty.insert 0 callLBb).2 chkCBb, .Regular⟩
  have hblkL : fr.func.blocks.get fr.next_block = some chkLBlk := by rw [hff, hfbb]; exact hchkL
  have heqL : (fr.next_stmt == chkLBlk.statements.len) = true := by rw [hfstmt]; rfl
  have hfty_flag : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hff]; exact hwfOuter.hloc_flag
  have hloc_flag : fr.locals.get flagTmpLoc = some flagTmpPtr := by
    rw [hflocs]; exact specMap_get_insertOnly_self _ _ _
  rw [show (callers ++ [caller_fr, fr] : SpecList (StackFrame (BasicMem T))) =
    (callers ++ [caller_fr]) ++ [fr] by simp]
  let thL : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
  let Kpost : IProp GF := iprop(∀ fr',
    ⌜fr'.func = outerFn ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      fr'.next_block = pubStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
      fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
    staticInitLockTok T env lockName ∗
    ([∗list] e ∈ [e_lazy, e_const], cacheEntryReadyToPublish T env e) ∗
    ([∗list] e ∈ ([] : List (PromotedCacheEntry GF)),
      ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ∗
    place_pts_uninit T env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
    frame_ret_pts T env fr' ret_ptr e_lazy.retTy -∗
    exits pubStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up })
  let RL : IProp GF := iprop(
    staticInitLockTok T env lockName ∗
    cacheEntryLockTok T env e_const fC ∗
    frame_ret_pts T env fr ret_ptr e_lazy.retTy ∗ Kpost)
  iapply (cfg_region_wp_intrinsic_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr up chkLBlk
    .AtomicLoad [cachePtrExpr e_lazy.flagName] flagTmpLoc flagTmpPtr (.Int cacheU8IntTy) swLBb
    [(.Ptr (flagPtrL.widen none), cacheRawPtrTy)]
    iprop(staticInitLockInv T N env lockName [e_lazy, e_const] ∗ cacheEntryLockTok T env e_lazy fL)
    RL (fun v => iprop(⌜v = .Int fL⌝ ∗ cacheEntryLockTok T env e_lazy fL))
    hblkL heqL rfl hfty_flag hloc_flag hu8_wf
    (iwp_evalArgs_ptr_pc (threadWP env TermPost) tid thL env e_lazy.flagName flagPtrL hgetFL hinbFL)
    (by
      iintro ⟨#Hi, Htok_in⟩
      ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid thL env
        N lockName [e_lazy, e_const] e_lazy flagPtrL fL hmemL hmax1 hgetFL $$ [Htok_in]
      · pc_frame
      iapply wpi_wand $$ Hld
      iintro %r ⟨%hr, Htok_out⟩
      isplitr; · ipureintro; exact congrArg Prod.snd hr
      isplitr; · unfold val_valid; rw [congrArg Prod.fst hr]; ipureintro; exact u8_canRepresent_of_cases hfL
      isplitr; · ipureintro; exact congrArg Prod.fst hr
      iexact Htok_out))
  inext
  isplitl [HtokL]; · isr Hinv'; iexact HtokL
  isl Hfuninit
  isplitl [HL_tok HtokC Hret_pts Hpost]
  · isl HL_tok; isl HtokC; isl Hret_pts; iexact Hpost
  iintro %vL ⟨%hvL, HtokL⟩ Hfpts ⟨HL_tok, HtokC, Hret_pts, Hpost⟩
  subst vL
  let fr_swL : StackFrame (BasicMem T) := fr.jumpToBlock swLBb
  have hblk_swL : fr_swL.func.blocks.get fr_swL.next_block = some swLBlk := by
    change fr.func.blocks.get swLBb = _; rw [hff]; exact hswL
  have heq_swL : (fr_swL.next_stmt == swLBlk.statements.len) = true := rfl
  let RswL : IProp GF := iprop(
    staticInitLockTok T env lockName ∗
    cacheEntryLockTok T env e_lazy fL ∗
    cacheEntryLockTok T env e_const fC ∗
    frame_ret_pts T env fr_swL ret_ptr e_lazy.retTy ∗ Kpost)
  iapply (cfg_region_wp_switch_u8 env TermPost tid exits (callers ++ [caller_fr]) fr_swL up swLBlk
    flagTmpLoc flagTmpPtr (SpecMap.empty.insert 0 callLBb).2 chkCBb fL
    hblk_swL heq_swL rfl hfty_flag hloc_flag hu8_wf RswL)
  isl Hfpts
  isplitl [HL_tok HtokL HtokC Hret_pts Hpost]
  · inext
    ihave Hret_pts := (frame_ret_pts_congr env fr fr_swL ret_ptr e_lazy.retTy rfl rfl) $$ Hret_pts
    isl HL_tok; isl HtokL; isl HtokC; isl Hret_pts; iexact Hpost
  inext
  iintro ⟨Hfpts, HL_tok, HtokL, HtokC, Hret_pts, Hpost⟩
  ihave Hfuninit := (place_pts_to_uninit (GF := GF) T env _ (.own 1) (.Int fL) (.Int cacheU8IntTy)) $$ Hfpts
  ihave #HcBody_emp := HcBodies $$ %emp
  rcases hfL with rfl | hfL12
  · have hswL0 : ((SpecMap.empty.insert (0 : Int) callLBb).2.get 0).getD chkCBb = callLBb := by
      change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 callLBb).get 0) chkCBb = _
      rw [specMap_get_insertOnly_self]; rfl
    rw [hswL0]
    let fr_callL : StackFrame (BasicMem T) := fr_swL.jumpToBlock callLBb
    icases (cacheEntryLockTok_0_checkout env e_lazy) $$ HtokL with
      ⟨HfhL, %retBufPtr_lazy, %⟨hgetBL, hinbBL⟩, HbufL_uninit, HinitL⟩
    let ExtraLazy : IProp GF := iprop(
      place_pts_uninit T env (cachePlace retBufPtr_lazy) (.own 1) e_lazy.retTy ∗
      e_lazy.InitRes)
    ihave #HinnerSpec := live_fn_spec_promotedCacheInner hwide env TermPost N innerConstFn lockName
      [e_lazy, e_const] e_const cRetLocal cFlagTmpLoc cUnitTmpLoc
      cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb
      hwfInner hmemC hc_ret_wf hu8_wf hunit_wf hInnerLocals hmax1 ExtraLazy $$ []
    · isr Hinv'; isr HderefC
      iapply HcBodies $$ %ExtraLazy
    let exits_callL : BbName → Thread (BasicMem T) → IProp GF := fun bb th' => iprop(
      ⌜bb = chkCBb⌝ ∗
      (∃ fr' v_lazy,
        ⌜th' = { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up } ∧
          fr'.func = outerFn ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
          fr'.next_block = chkCBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
          fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
        (place_pts T env (cachePlace retBufPtr_lazy) (.own 1) v_lazy e_lazy.retTy ∨
          (global_ro_pts T env e_lazy.retBufName (cachePlace retBufPtr_lazy) v_lazy e_lazy.retTy ∗
            val_valid T env v_lazy e_lazy.retTy)) ∗
        e_lazy.P v_lazy ∗
        (∃ fC' : Int, ⌜fC' = 0 ∨ fC' = 1 ∨ fC' = 2⌝ ∗ cacheEntryLockTok T env e_const fC')))
    rw [show ((callers ++ [caller_fr]) ++ [fr_callL] : SpecList (StackFrame (BasicMem T))) =
      callers ++ [caller_fr, fr_callL] by simp]
    iapply (cfg_region_wp_seq env TermPost tid exits_callL exits
      { stack := callers ++ [caller_fr, fr_callL], state := .Enabled, unwind_payloads := up })
    isplitl [HtokC HbufL_uninit HinitL]
    · iapply HcallL $$ %tid %exits_callL %callers %caller_fr %fr_callL %nb %ub %caller_ret_ptr %ret_ptr
        %flagTmpPtr %retBufPtr_lazy %up [] [HinnerSpec] [HtokC] [HbufL_uninit HinitL]
      · ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs, hgetBL, hinbBL⟩
      · iexact HinnerSpec
      · iexists fC; isplitr; · ipureintro; exact hfC
        iexact HtokC
      · dsimp only [ExtraLazy]; isl HbufL_uninit; iexact HinitL
      · iintro %fr' %v_lazy ⟨%hp', HbufL_out, #HPL, ⟨%fC', %hfC', HtokC'⟩⟩
        isplitr; · ipureintro; rfl
        iexists fr', v_lazy
        isplitr; · ipureintro; exact ⟨rfl, hp'⟩
        isl HbufL_out; isr HPL; iexists fC'; isplitr; · ipureintro; exact hfC'
        iexact HtokC'
    · iintro %bb %th_c %_ ⟨%hbb_eq, %fr', %v_lazy, ⟨%hth_c, %h1, %h2, %h3, %h4, %h5, %h6⟩,
        HbufL_out, #HPL, HtokC'⟩
      subst bb th_c
      have hreadyL : cacheEntryFlagHalfTok T env e_lazy 0 ∗
          (place_pts T env (cachePlace retBufPtr_lazy) (.own 1) v_lazy e_lazy.retTy ∨
            (global_ro_pts T env e_lazy.retBufName (cachePlace retBufPtr_lazy) v_lazy e_lazy.retTy ∗
              val_valid T env v_lazy e_lazy.retTy)) ∗
          e_lazy.P v_lazy ⊢@{IProp GF} cacheEntryReadyToPublish T env e_lazy := by
        iintro ⟨Hfh, Hbuf, #HP⟩
        unfold cacheEntryReadyToPublish; iright
        isl Hfh; iexists retBufPtr_lazy, v_lazy
        isplitr; · ipureintro; exact ⟨hgetBL, hinbBL⟩
        isl Hbuf; iexact HP
      iapply (twoCache_chkConst_to_pub hwide env TermPost N outerFn innerConstFn lockName e_lazy e_const
        retLocal flagTmpLoc unitTmpLoc cRetTmpLoc cRetLocal cFlagTmpLoc cUnitTmpLoc
        preStartBb chkCBb swCBb callCBb deadCBb pubStartBb unlockBb
        cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb
        hwfOuter hwfInner hc_ret_wf hu8_wf hunit_wf hOuterLocals hInnerLocals hmax1
        hcRetLoc hcRetDistR hcRetDistF cRetSz cRetAl hcRetLay innerConstFnName
        hchkC hswC hcallC hdeadC innerConstFnPtr hInnerPtr hInnerFrom hInnerWf
        hInnerConv hInnerRet hAbi hInnerArgs tid exits callers caller_fr fr' nb ub
        caller_ret_ptr ret_ptr flagTmpPtr up ⟨h1, h2, h3, h4, h5, h6⟩)
      isr Hinv'; isr HderefC; isr HcBody_emp; isl HL_tok
      isplitl [HfhL HbufL_out]
      · iapply hreadyL; isl HfhL; isl HbufL_out; iexact HPL
      isl HtokC'; isl Hfuninit
      isplitl [Hret_pts]
      · iapply (frame_ret_pts_congr env fr_swL fr' ret_ptr e_lazy.retTy
          (by change fr.func = fr'.func; rw [hff, h1])
          (by change fr.locals.get fr.func.ret = fr'.locals.get fr'.func.ret
              rw [hff, h1, hwfOuter.hret, hflocs, h6]))
        iexact Hret_pts
      · iexact Hpost
  · have hswL12 : ((SpecMap.empty.insert (0 : Int) callLBb).2.get fL).getD chkCBb = chkCBb := by
      rcases hfL12 with rfl | rfl <;>
      · change Option.getD (((SpecMap.mk ([] : List (Int × BbName))).insertOnly 0 callLBb).get _) chkCBb = _
        rw [specMap_get_insertOnly_ne _ (by decide)]; rfl
    rw [hswL12]
    let fr_chkC : StackFrame (BasicMem T) := fr_swL.jumpToBlock chkCBb
    rw [show ((callers ++ [caller_fr]) ++ [fr_chkC] : SpecList (StackFrame (BasicMem T))) =
      callers ++ [caller_fr, fr_chkC] by simp]
    iapply (twoCache_chkConst_to_pub hwide env TermPost N outerFn innerConstFn lockName e_lazy e_const
      retLocal flagTmpLoc unitTmpLoc cRetTmpLoc cRetLocal cFlagTmpLoc cUnitTmpLoc
      preStartBb chkCBb swCBb callCBb deadCBb pubStartBb unlockBb
      cEntryBb cCheckBb cGoBb cStoreRetBb cDoneRetBb cCachedBb cInnerStartBb
      hwfOuter hwfInner hc_ret_wf hu8_wf hunit_wf hOuterLocals hInnerLocals hmax1
      hcRetLoc hcRetDistR hcRetDistF cRetSz cRetAl hcRetLay innerConstFnName
      hchkC hswC hcallC hdeadC innerConstFnPtr hInnerPtr hInnerFrom hInnerWf
      hInnerConv hInnerRet hAbi hInnerArgs tid exits callers caller_fr fr_chkC nb ub
      caller_ret_ptr ret_ptr flagTmpPtr up ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
    isr Hinv'; isr HderefC; isr HcBody_emp; isl HL_tok
    isplitl [HtokL]
    · unfold cacheEntryReadyToPublish; ileft
      iexists fL; isplitr; · ipureintro; exact hfL12
      iexact HtokL
    isplitl [HtokC]
    · iexists fC; isplitr; · ipureintro; exact hfC
      iexact HtokC
    isl Hfuninit
    isplitl [Hret_pts]
    · iapply (frame_ret_pts_congr env fr_swL fr_chkC ret_ptr e_lazy.retTy rfl rfl); iexact Hret_pts
    · iexact Hpost

end TwoCacheSmokeTest

end LLBC.IrisExt
