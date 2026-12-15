import Proofs.MiniRust.Iris.ExprWP
import Proofs.MiniRust.Iris.PlaceAlgebra
import Proofs.MiniRust.Iris.CallWP

/-!
# Dynamic Dispatch (`dyn Trait`) & Unsized-Tail Struct WP Rules (`LLBC.IrisExt.VTableWP`)

This module extends `MiniRust.Iris.ExprWP` and `MiniRust.Iris.PlaceAlgebra` with weakest-precondition
rules and Iris points-to predicates for dynamically sized types (DSTs) and trait-object vtable
dispatch:

1. **VTable & Wide-Pointer Value WP Rules:**
   - `iwp_evalValue_const_vtablePointer` (and `iwp_evalValue_const_vtablePointer_pure`)
   - `iwp_evalValue_vtableMethodLookup` (and `iwp_evalValue_vtableMethodLookup_of_vtableFromPtr`)
   - `iwp_evalValue_constructWidePointer_vtable`, `_raw`, `_safe`
   - `iwp_evalValue_getMetadata_vtable`
   - `iwp_evalValue_getThinPointer`
   - `iwp_evalValue_computeSize_traitObject`, `iwp_evalValue_computeAlign_traitObject`
   - `iwp_evalValue_computeSize_dstTuple`, `iwp_evalValue_computeAlign_dstTuple` (plus slice & trait-object specializations)
2. **Unsized-Tail Struct Place Projection:**
   - `iwp_evalPlace_field_unsizedTail` (plus slice & trait-object specializations)
3. **DST Points-To Predicates & Algebra:**
   - `trait_object_pts` (`Timeless`, `Persistent`, `trait_object_pts_split`, `trait_object_pts_combine`, `trait_object_pts_agree`, `trait_object_pts_persist`)
   - `dst_place_pts_raw`, `dst_tuple_pts_raw`, `dst_tuple_pts_raw_split`
   - `dst_tuple_pts` (`Timeless`, `Persistent`, `dst_tuple_pts_split`, `dst_tuple_pts_agree`)
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

namespace LLBC.IrisExt

section VTableHelpers

private theorem liftM_panic_ret_vt {M : Type} [Memory M] {α : Type} (x : α) (t : PanicM α)
    (ht : t = .ret x) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic (Functor.map Except.ok t) = _
  rw [ht]; rfl

private theorem liftM_resultPanic_ret_vt {M : Type} [Memory M] {α : Type} (x : α) (t : ResultPanicM α)
    (ht : t.run = .ret (.ok x)) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic t.run = _
  rw [ht]; rfl

private theorem thinPointer_beq_iff_eq {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (a b : ThinPointer Prov) : (a == b) = true ↔ a = b := by
  cases a with | mk addr1 prov1 =>
  cases b with | mk addr2 prov2 =>
  constructor
  · intro h
    have h' : (addr1 == addr2 && prov1 == prov2) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨rfl, rfl⟩
    rfl
  · intro h; cases h
    change (addr1 == addr1 && prov1 == prov1) = true
    simp

private theorem specMap_mem_of_get_vt {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k : K} {v : V} (h : m.get k = some v) : (k, v) ∈ m.entries := by
  unfold SpecMap.get at h
  cases hfind : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | none => simp [hfind] at h
  | some p =>
    simp only [hfind] at h
    injection h with hpv
    have hmem := List.mem_of_find?_eq_some hfind
    have hcmp := List.find?_some hfind
    simp only [beq_iff_eq] at hcmp
    have heq := Std.LawfulEqOrd.eq_of_compare hcmp
    rcases p with ⟨ek, ev⟩
    dsimp only at hpv heq; subst heq hpv
    exact hmem

private theorem forIn_size_monotone_vt {α : Type}
    (step : α → Size → WfM Size)
    (hmono : ∀ x s s', step x s = .ok s' → s ≤ s')
    (xs : List α) (init final : Size)
    (hrun : (forIn xs init (fun x s => do let s' ← step x s; pure (.yield s'))) = .ok final) :
    init ≤ final ∧
    (∀ x ∈ xs, ∃ s1 s2, init ≤ s1 ∧ step x s1 = .ok s2 ∧ s2 ≤ final) ∧
    xs.Pairwise (fun x y => ∃ s1 s2 s3 s4, init ≤ s1 ∧ step x s1 = .ok s2 ∧ s2 ≤ s3 ∧
      step y s3 = .ok s4 ∧ s4 ≤ final) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil] at hrun
    have hrun' : init = final := Except.ok.inj hrun
    subst hrun'
    exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | cons x xs ih =>
    simp only [List.forIn_cons] at hrun
    obtain ⟨r, hr, hrest⟩ := wf_bind_ok _ _ _ hrun
    obtain ⟨s', hs', hyeq⟩ := wf_bind_ok (step x init) _ _ hr
    have hyeq' : ForInStep.yield s' = r := Except.ok.inj hyeq
    subst hyeq'
    dsimp only at hrest
    have hle1 : init ≤ s' := hmono x init s' hs'
    obtain ⟨hle2, hmem, hpw⟩ := ih s' hrest
    refine ⟨Nat.le_trans hle1 hle2, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨init, s', Nat.le_refl _, hs', hle2⟩
      · obtain ⟨s1, s2, hs1, hstep, hs2⟩ := hmem y hy
        exact ⟨s1, s2, Nat.le_trans hle1 hs1, hstep, hs2⟩
    · refine List.Pairwise.cons ?_ (hpw.imp fun {a b} ⟨s1, s2, s3, s4, hs1, h1, h23, h2, hs4⟩ =>
        ⟨s1, s2, s3, s4, Nat.le_trans hle1 hs1, h1, h23, h2, hs4⟩)
      intro y hy
      obtain ⟨s3, s4, hs3, hstep, hs4⟩ := hmem y hy
      exact ⟨init, s', s3, s4, Nat.le_refl _, hs', hs3, hstep, hs4⟩

private instance : LawfulBEq (BasicProvenance Unit) where
  rfl {a} := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    change (x == x && (() == ())) = true
    simp
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    rcases b with ⟨⟨y⟩, ⟨⟩⟩
    change (x == y && (() == ())) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    rfl

/-- If `env.vtableFromPtr ptr` succeeds with `vt`, then `env.vtableLookup ptr` returns `vt`. -/
theorem vtableLookup_of_vtableFromPtr {M : Type} [Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer (Memory.Provenance M)) (vt : VTable)
    (h : (env.vtableFromPtr ptr).run = .ret (.ok vt)) :
    env.vtableLookup ptr = .ret vt := by
  unfold GlobalEnv.vtableFromPtr at h
  cases hfind : env.vtable_ptrs.entries.find? (fun (_, vtable_ptr) => vtable_ptr == ptr) with
  | none =>
    rw [hfind] at h
    change Specr.ITree.ret (Except.error _) = Specr.ITree.ret (Except.ok vt) at h
    cases h
  | some p =>
    rcases p with ⟨vtName, vtPtr⟩
    rw [hfind] at h
    dsimp only at h
    have hidx : (env.prog.vtables.indexAtM vtName : PanicM VTable) = .ret vt := by
      cases hi : env.prog.vtables.indexAtM vtName with
      | ret v =>
        rw [hi] at h
        change Specr.ITree.ret (Except.ok v) = Specr.ITree.ret (Except.ok vt) at h
        injection h with hok
        injection hok with hv
        rw [hv]
      | vis q k =>
        rw [hi] at h
        change Specr.ITree.vis q _ = Specr.ITree.ret _ at h
        cases h
    unfold GlobalEnv.vtableLookup
    rw [hfind]
    simp only [Option.unwrapM, Pure.pure, Bind.bind, Specr.ITree.pure, Specr.ITree.bind]
    exact hidx

/-- Derive `(env.vtableFromPtr ptr).run = .ret (.ok vt)` from `env.prog.vtables.get`,
`env.vtable_ptrs.get`, and reverse injectivity of `env.vtable_ptrs.entries`. -/
theorem vtableFromPtr_of_vtable_ptrs {M : Type} [Memory M]
    (env : GlobalEnv M) (vtName : VTableName) (vt : VTable)
    (ptr : ThinPointer (Memory.Provenance M))
    (hvt : env.prog.vtables.get vtName = some vt)
    (hptr : env.vtable_ptrs.get vtName = some ptr)
    (hbeq : ∀ p' : ThinPointer (Memory.Provenance M), (p' == ptr) = true ↔ p' = ptr)
    (hinj : ∀ name ptr', (name, ptr') ∈ env.vtable_ptrs.entries → ptr' = ptr → name = vtName) :
    (env.vtableFromPtr ptr).run = .ret (.ok vt) :=
  vtableFromPtr_of_vtable_ptrs_dom env vtName vt ptr hvt hptr hbeq hinj

/-- Construct `val_valid` for a `VTablePtr traitName` thin pointer. -/
theorem val_valid_vtablePtr {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (vtPtr : ThinPointer (BasicProvenance Unit))
    (traitName : TraitName) (vt : VTable)
    (hinb : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (htrait : vt.trait_name = traitName) :
    (emp : IProp GF) ⊢ val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) := by
  iintro _
  unfold val_valid ptr_valid
  dsimp only [PtrType.safePointee]
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; trivial
  ipureintro; exact ⟨vt, hfrom, htrait⟩

/-- Construct `val_valid` for a `FnPtr` thin pointer. -/
theorem val_valid_fnPtr {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fnPtr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0 : fnPtr.addr ≠ 0) :
    (emp : IProp GF) ⊢ val_valid T env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) := by
  iintro _
  unfold val_valid ptr_valid
  dsimp only [PtrType.safePointee]
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; trivial
  ipureintro; exact hne0

/-- Extract `val_valid` for the vtable metadata pointer from `ptr_valid` of a wide `dyn Trait` pointer. -/
theorem ptr_valid_vtable_meta_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit))
    (ptr_ty : PtrType) (traitName : TraitName) (vtPtr : ThinPointer (BasicProvenance Unit))
    (hmk : ptr_ty.metaKind = .VTablePointer traitName)
    (hmeta : ptr.metadata = some (.VTablePointer vtPtr)) :
    ptr_valid T env ptr ptr_ty ⊢@{IProp GF}
      val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) := by
  unfold ptr_valid
  iintro ⟨_, %hmk_valid, _⟩
  rw [hmk, hmeta] at hmk_valid
  rcases hmk_valid with ⟨hinb, vt, hfrom, htrait⟩
  iapply val_valid_vtablePtr env vtPtr traitName vt hinb hfrom htrait
  itrivial

/-- Shift a `Place` to an unsized field offset while preserving `p.ptr.metadata`. -/
def dstTailPlace (p : Place (BasicProvenance Unit)) (off : Offset) : Place (BasicProvenance Unit) :=
  { p with
    ptr := ({ addr := p.ptr.thin_pointer.addr + off.bytes, provenance := p.ptr.thin_pointer.provenance } :
      ThinPointer (BasicProvenance Unit)).widen p.ptr.metadata }

@[simp] theorem dstTailPlace_aligned (p : Place (BasicProvenance Unit)) (off : Offset) :
    (dstTailPlace p off).aligned = p.aligned := rfl

@[simp] theorem dstTailPlace_addr (p : Place (BasicProvenance Unit)) (off : Offset) :
    (dstTailPlace p off).ptr.thin_pointer.addr = p.ptr.thin_pointer.addr + off.bytes := rfl

@[simp] theorem dstTailPlace_provenance (p : Place (BasicProvenance Unit)) (off : Offset) :
    (dstTailPlace p off).ptr.thin_pointer.provenance = p.ptr.thin_pointer.provenance := rfl

@[simp] theorem dstTailPlace_metadata (p : Place (BasicProvenance Unit)) (off : Offset) :
    (dstTailPlace p off).ptr.metadata = p.ptr.metadata := rfl

theorem Align.bytes_dvd_alignTo (s : Size) (a : Align) : a.bytes ∣ (s.alignTo a).bytes := by
  unfold Size.alignTo Size.bytes Align.bytes
  refine ⟨Int.ofNat ((s.raw + a.bytesNat - 1) / a.bytesNat), ?_⟩
  simp [Int.ofNat_eq_natCast, Int.natCast_mul, Nat.mul_comm]

theorem Align.isAligned_add_alignTo_of_le {a1 a2 : Align} {addr : Int} {s : Size}
    (hle : a1 ≤ a2) (ha2 : a2.isAligned addr = true) :
    a1.isAligned (addr + (s.alignTo a1).bytes) = true :=
  Align.isAligned_add_of_le_of_dvd hle ha2 (Align.bytes_dvd_alignTo s a1)

theorem TupleHeadLayout.head_end_le_tailOffset (head : TupleHeadLayout) (tailAlign : Align) :
    head.«end».raw ≤ (head.tailOffset tailAlign).raw := by
  unfold TupleHeadLayout.tailOffset
  exact Size.le_alignTo head.«end» (head.cappedTailAlign tailAlign)

theorem TupleHeadLayout.tailOffset_le_fullSize (head : TupleHeadLayout)
    (tailSize : Size) (tailAlign : Align) :
    (head.tailOffset tailAlign).raw + tailSize.raw ≤
      (head.fullSizeAndAlign tailSize tailAlign).1.raw := by
  unfold TupleHeadLayout.fullSizeAndAlign
  exact Size.le_alignTo (head.tailOffset tailAlign + tailSize)
    (max (head.cappedTailAlign tailAlign) head.align)

theorem TupleHeadLayout.tailOffset_le_fullSize_size (head : TupleHeadLayout)
    (tailSize : Size) (tailAlign : Align) :
    head.tailOffset tailAlign ≤ (head.fullSizeAndAlign tailSize tailAlign).1 := by
  change (head.tailOffset tailAlign).raw ≤ (head.fullSizeAndAlign tailSize tailAlign).1.raw
  have h := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
  omega

private theorem attachTupleFieldsWf_eq_map_vt (T : Type) [Target T] (prog : Program)
    (fields : List (Offset × Ty)) :
    Ty.attachTupleFieldsWf T prog fields =
      fields.map (fun (o, t) => (o, t, Ty.checkWf T prog t)) := by
  induction fields with
  | nil => rfl
  | cons p ps ih => simp [Ty.attachTupleFieldsWf, ih]

/-- Well-formedness extraction for unsized tuples `.Tuple sized_fields head (some unsizedTy)`. -/
theorem Ty.wf_tuple_some (T : Type) [Target T] (prog : Program)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T prog) :
    (∀ f ∈ sized_fields, f.2.Wf T prog ∧
      ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ head.«end».raw) ∧
    sized_fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)) ∧
    unsizedTy.Wf T prog ∧
    ∃ u_lay, unsizedTy.layout? T = some u_lay ∧ u_lay.isSized = false := by
  have hwf' : Ty.checkWf T prog (.Tuple sized_fields head (some unsizedTy)) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Tuple sized_fields head (some unsizedTy))
    · rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    · rfl
  unfold Ty.checkWf at hwf'
  obtain ⟨final, hloop, hrest1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, huf_wf, hrest2⟩ := wf_bind_ok _ _ _ hrest1
  obtain ⟨_, _, hrest3⟩ := wf_bind_ok _ _ _ hrest2
  obtain ⟨_, hfit, _⟩ := wf_bind_ok _ _ _ hrest3
  have hfit' : final.raw ≤ head.«end».raw := of_decide_eq_true (ensureWfPure_ok _ _ hfit)
  -- Unpack `checkUnsizedFieldWf`
  unfold Ty.checkUnsizedFieldWf at huf_wf
  obtain ⟨_, hw_u, hu1⟩ := wf_bind_ok _ _ _ huf_wf
  have hu_wf : unsizedTy.Wf T prog := by simp [Ty.Wf, hw_u, Except.isOk, Except.toBool]
  have hu_lay : ∃ u_lay, unsizedTy.layout? T = some u_lay ∧ u_lay.isSized = false := by
    cases hl : unsizedTy.layout? T with
    | none => rw [hl] at hu1; cases hu1
    | some u_lay =>
      rw [hl] at hu1
      have hns := ensureWfPure_ok _ _ hu1
      exact ⟨u_lay, rfl, by simpa using hns⟩
  -- Unpack sized head fields identically to `Ty.wf_tuple_none`
  let step : Offset × Ty × WfM Unit → Size → WfM Size := fun (offset, ty, wfAction) last_end => do
    wfAction
    ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
    let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
    let .Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
    pure (offset + sz)
  have hstep_ok : ∀ o t w s s', step (o, t, w) s = Except.ok s' →
      w = Except.ok () ∧ s.raw ≤ o.raw ∧
      ∃ sz al, t.layout? T = some (.Sized sz al) ∧ s' = o + sz := by
    intro o t w s s' hs
    obtain ⟨_, hw, hs1⟩ := wf_bind_ok _ _ _ hs
    obtain ⟨_, hge, hs2⟩ := wf_bind_ok _ _ _ hs1
    have hge' : s.raw ≤ o.raw := of_decide_eq_true (ensureWfPure_ok _ _ hge)
    cases hlay : t.layout? T with
    | none => rw [hlay] at hs2; cases hs2
    | some lay =>
      rw [hlay] at hs2
      cases lay with
      | Sized sz al =>
        dsimp only at hs2; cases hs2; exact ⟨hw, hge', sz, al, rfl, rfl⟩
      | _ => dsimp only at hs2; cases hs2
  have hmono : ∀ x s s', step x s = Except.ok s' → s ≤ s' := by
    intro ⟨o, t, w⟩ s s' hs
    obtain ⟨_, hge, sz, _, _, rfl⟩ := hstep_ok o t w s s' hs
    change s.raw ≤ o.raw + sz.raw; omega
  let keyFn : Offset × Ty × WfM Unit → Offset × Size := fun (offset, ty, _) =>
    let sz := match ty.layout? T with
      | some (.Sized sz _) => sz
      | _ => Size.ZERO
    (offset, sz)
  let sorted := SpecList.sortByKey (Ty.attachTupleFieldsWf T prog sized_fields) keyFn
  have hstep_fun : (fun (x : Offset × Ty × WfM Unit) s => do let s' ← step x s; pure (ForInStep.yield s')) =
      (fun x __s =>
        have last_end := __s
        match x with
        | (offset, ty, wfAction) => do
          wfAction
          ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
          let some lay := ty.layout? T | (do
            throwWf "Type::Tuple: invalid field layout"
            pure (ForInStep.yield last_end))
          let .Sized sz _ := lay | (do
            throwWf "Type::Tuple: unsized field type in head"
            pure (ForInStep.yield last_end))
          have last_end := offset + sz
          pure (ForInStep.yield last_end)) := by
    funext ⟨o, t, w⟩ s
    simp only [step, bind_assoc]
    congr 1; funext _; congr 1; funext _
    cases hlay : t.layout? T with
    | none => rfl
    | some lay => cases lay <;> rfl
  have hrun : forIn sorted Size.ZERO (fun x s => do let s' ← step x s; pure (.yield s')) =
      Except.ok final := by
    rw [hstep_fun]; exact hloop
  obtain ⟨_, hmem, hpw⟩ := forIn_size_monotone_vt step hmono sorted Size.ZERO final hrun
  have hperm := sortByKey_perm (Ty.attachTupleFieldsWf T prog sized_fields) keyFn
  have hmem_orig : ∀ x ∈ Ty.attachTupleFieldsWf T prog sized_fields, x ∈ sorted :=
    fun x hx => hperm.mem_iff.mpr hx
  refine ⟨?_, ?_, hu_wf, hu_lay⟩
  · intro ⟨o, t⟩ hf
    have hmem_att : (o, t, Ty.checkWf T prog t) ∈ Ty.attachTupleFieldsWf T prog sized_fields := by
      rw [attachTupleFieldsWf_eq_map_vt]
      exact List.mem_map_of_mem hf
    obtain ⟨s1, s2, _, hs, hs2⟩ := hmem _ (hmem_orig _ hmem_att)
    obtain ⟨hw, _, sz, al, hlay, rfl⟩ := hstep_ok o t _ s1 s2 hs
    have h2 : o.raw + sz.raw ≤ final.raw := hs2
    refine ⟨?_, sz, al, hlay, by dsimp only; omega⟩
    simp [Ty.Wf, hw, Except.isOk, Except.toBool]
  · have hpw_sym : sorted.Pairwise (fun a b =>
        ∃ sza ala szb alb, a.2.1.layout? T = some (.Sized sza ala) ∧
          b.2.1.layout? T = some (.Sized szb alb) ∧
          (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)) := by
      refine hpw.imp ?_
      intro ⟨o1, t1, w1⟩ ⟨o2, t2, w2⟩ ⟨s1, s2, s3, s4, _, hs1, hs23, hs2, _⟩
      obtain ⟨_, _, sz1, al1, hlay1, rfl⟩ := hstep_ok o1 t1 w1 s1 s2 hs1
      obtain ⟨_, hge2, sz2, al2, hlay2, _⟩ := hstep_ok o2 t2 w2 s3 s4 hs2
      have hle1 : o1.raw + sz1.raw ≤ s3.raw := hs23
      exact ⟨sz1, al1, sz2, al2, hlay1, hlay2, Or.inl (by dsimp only; omega)⟩
    have hpw_att := (List.Perm.pairwise_iff (fun {a b} h => by
      rcases h with ⟨sza, ala, szb, alb, h1, h2, hor⟩
      exact ⟨szb, alb, sza, ala, h2, h1, hor.symm⟩) hperm).mp hpw_sym
    rw [attachTupleFieldsWf_eq_map_vt, List.pairwise_map] at hpw_att
    exact hpw_att.imp fun {a b} h => by exact h

end VTableHelpers

section VTableValueWP

/-- Pure evaluation of `Constant.VTablePointer vtName` given `env.vtable_ptrs.get vtName = some vtPtr`. -/
theorem iwp_evalValue_const_vtablePointer_pure {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (vtName : VTableName) (ty : Ty) (vtPtr : ThinPointer (BasicProvenance Unit))
    (hptr : env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.VTablePointer vtName) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ((.Ptr (vtPtr.widen none), ty), self)⌝ }} := by
  have hev : self.evalValueLang env (.Constant (.VTablePointer vtName) ty) =
      pure ((.Ptr (vtPtr.widen none), ty), self) := by
    unfold Thread.evalValueLang GlobalEnv.evalConstant
    simp [SpecMap.indexAtM, hptr, Option.unwrapM]
  rw [hev, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

/-- Evaluating `ValueExpr.Constant (.VTablePointer vtName) (.Ptr (.VTablePtr traitName))`,
returning `Value.Ptr (vtPtr.widen none)` together with `val_valid`. -/
theorem iwp_evalValue_const_vtablePointer {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (vtName : VTableName) (traitName : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (hptr : env.vtable_ptrs.get vtName = some vtPtr)
    (hinb : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (htrait : vt.trait_name = traitName) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
          (self.evalValueLang env (.Constant (.VTablePointer vtName) (.Ptr (.VTablePtr traitName)))).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ((.Ptr (vtPtr.widen none), .Ptr (.VTablePtr traitName)), self)⌝ ∗
          val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) }} := by
  iintro Hemp
  ihave Hwp := iwp_evalValue_const_vtablePointer_pure SpawnOblig TermPost tid (Ms := Ms)
    self env vtName (.Ptr (.VTablePtr traitName)) vtPtr hptr $$ Hemp
  iapply wpi_wand $$ Hwp
  iintro %res %hres
  isplitr; · ipureintro; exact hres
  iapply val_valid_vtablePtr env vtPtr traitName vt hinb hfrom htrait
  itrivial

/-- Looking up a method in a vtable (`UnOp.VTableMethodLookup method`) via `env.vtableLookup`,
returning `Value.Ptr (fnPtr.widen none)` and `val_valid` at `.Ptr .FnPtr`. -/
theorem iwp_evalValue_vtableMethodLookup {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (method : TraitMethodName) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, op_ty), th1) => iprop(∃ ptr ptr_ty vt fnName fnPtr,
        ⌜v = .Ptr ptr ∧ op_ty = .Ptr ptr_ty ∧
          env.vtableLookup ptr.thin_pointer = .ret vt ∧
          vt.methods.get method = some fnName ∧
          env.fn_ptrs.get fnName = some fnPtr ∧
          SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          fnPtr.addr ≠ 0⌝ ∗
        (val_valid T env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
          Φ ((.Ptr (fnPtr.widen none), .Ptr .FnPtr), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.VTableMethodLookup method) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%ptr, %ptr_ty, %vt, %fnName, %fnPtr,
    ⟨%hv, %hty, %hvtl, %hmeth, %hfn, %hinb, %hne0⟩, Hwand⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv hty
  have hev : env.evalUnOpLang (.VTableMethodLookup method) (.Ptr ptr, .Ptr ptr_ty) =
      pure (.Ptr (fnPtr.widen none), .Ptr .FnPtr) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 := liftM_panic_ret_vt (M := BasicMem T) vt (env.vtableLookup ptr.thin_pointer) hvtl
    have h2 : (liftM (vt.methods.indexAtM method) : LangStepM (BasicMem T) FnName) = pure fnName := by
      simp [SpecMap.indexAtM, hmeth, Option.unwrapM]
    have h3 : (liftM (env.fn_ptrs.indexAtM fnName) : LangStepM (BasicMem T) (ThinPointer (BasicProvenance Unit))) =
        pure fnPtr := by
      simp [SpecMap.indexAtM, hfn, Option.unwrapM]
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  iapply val_valid_fnPtr env fnPtr hinb hne0
  itrivial

/-- Corollary of `iwp_evalValue_vtableMethodLookup` accepting `(env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt)`. -/
theorem iwp_evalValue_vtableMethodLookup_of_vtableFromPtr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (method : TraitMethodName) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, op_ty), th1) => iprop(∃ ptr ptr_ty vt fnName fnPtr,
        ⌜v = .Ptr ptr ∧ op_ty = .Ptr ptr_ty ∧
          (env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt) ∧
          vt.methods.get method = some fnName ∧
          env.fn_ptrs.get fnName = some fnPtr ∧
          SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          fnPtr.addr ≠ 0⌝ ∗
        (val_valid T env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
          Φ ((.Ptr (fnPtr.widen none), .Ptr .FnPtr), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.VTableMethodLookup method) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_vtableMethodLookup SpawnOblig TermPost tid self env method operand Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%ptr, %ptr_ty, %vt, %fnName, %fnPtr,
    ⟨%hv, %hty, %hfrom, %hmeth, %hfn, %hinb, %hne0⟩, Hwand⟩
  iexists ptr, ptr_ty, vt, fnName, fnPtr
  isplitr [Hwand]
  · ipureintro
    exact ⟨hv, hty, vtableLookup_of_vtableFromPtr env ptr.thin_pointer vt hfrom, hmeth, hfn, hinb, hne0⟩
  · iexact Hwand

/-- Constructing a wide `dyn Trait` pointer (`BinOp.ConstructWidePointer ptr_ty` for
`ptr_ty.metaKind = .VTablePointer traitName`), general form supporting both raw and safe pointers. -/
theorem iwp_evalValue_constructWidePointer_vtable {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (traitName : TraitName) (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .VTablePointer traitName)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ thin_ptr vtPtr D,
            ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
              rv = .Ptr (ThinPointer.widen vtPtr none) ∧
              (D ⊢ WPi (embedLangStep tid
                  (env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) ptr_ty).run) @>
                langH T SpawnOblig NoErrPost; Ms {{ fun () => D }})⌝ ∗
            ptr_valid T env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) ptr_ty ∗ D ∗
            (ptr_valid T env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) ptr_ty ∗ D -∗
              Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))), .Ptr ptr_ty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.ConstructWidePointer ptr_ty) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%thin_ptr, %vtPtr, %D, ⟨%hlv, %hrv, %hDeref⟩, #Hpv, HD, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hrv
  let wide_ptr : Pointer (BasicProvenance Unit) := thin_ptr.widen (some (.VTablePointer vtPtr))
  ihave %hck := ptr_valid_checkPtr env wide_ptr ptr_ty $$ Hpv
  have hck_lift : (liftM (env.checkValue (.Ptr wide_ptr) (.Ptr ptr_ty)) : LangStepM (BasicMem T) Unit) = pure () := by
    change Specr.ITree.liftPanic (ExceptT.run (env.checkValue (.Ptr wide_ptr) (.Ptr ptr_ty))) = _
    have hcv : (env.checkValue (.Ptr wide_ptr) (.Ptr ptr_ty)).run = .ret (.ok ()) := by
      conv => lhs; arg 1; unfold GlobalEnv.checkValue
      exact hck
    rw [hcv]; rfl
  have hdec_lift : (liftM (ptr_ty.metaKind.decodeValue (.Ptr (vtPtr.widen none))) :
      LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) =
      pure (some (.VTablePointer vtPtr)) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ptr_ty.metaKind.decodeValue (.Ptr (vtPtr.widen none)))) = _
    rw [hmk]; rfl
  have hrun_ev : env.evalBinOpLang (.ConstructWidePointer ptr_ty)
      (.Ptr (thin_ptr.widen none), lty) (.Ptr (vtPtr.widen none), rty) = (do
        env.checkPtrDerefLang wide_ptr ptr_ty
        return (.Ptr wide_ptr, .Ptr ptr_ty)) := by
    unfold GlobalEnv.evalBinOpLang ThinPointer.widen
    dsimp only
    erw [hdec_lift, pure_bind]
    exact congrArg (· >>= _) hck_lift |>.trans (pure_bind _ _)
  dsimp only
  rw [hrun_ev]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
  ihave Hdf := hDeref $$ HD
  iapply wpi_wand $$ Hdf
  iintro %u HD'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  isplitr; · iexact Hpv
  · iexact HD'

/-- Specialized raw `dyn Trait` wide pointer construction (`*const dyn Trait` / `*mut dyn Trait`),
discharging `checkPtrDerefLang` automatically. -/
theorem iwp_evalValue_constructWidePointer_vtable_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (traitName : TraitName) (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .VTablePointer traitName)
    (hsafe : ptr_ty.safePointee = none)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ thin_ptr vtPtr vt,
            ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
              rv = .Ptr (ThinPointer.widen vtPtr none) ∧
              SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              (env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
              vt.trait_name = traitName⌝ ∗
            Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))), .Ptr ptr_ty), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.ConstructWidePointer ptr_ty) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_constructWidePointer_vtable SpawnOblig TermPost tid self env ptr_ty traitName left right hmk Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%thin_ptr, %vtPtr, %vt, ⟨%hlv, %hrv, %haddr, %hvaddr, %hfrom, %htrait⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists thin_ptr, vtPtr, iprop(emp)
  have hnot_vt : ∀ tn, ptr_ty ≠ .VTablePtr tn := by
    intro tn h; subst h; simp [PtrType.metaKind] at hmk
  have hpv : (emp : IProp GF) ⊢ ptr_valid T env (thin_ptr.widen (some (.VTablePointer vtPtr))) ptr_ty := by
    iintro _
    unfold ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; rw [hmk]; exact ⟨hvaddr, vt, hfrom, htrait⟩
    rw [hsafe]
    cases ptr_ty with
    | VTablePtr tn => exact absurd rfl (hnot_vt tn)
    | FnPtr => simp [PtrType.metaKind] at hmk
    | _ => itrivial
  isplitr [HΦ]
  · ipureintro; refine ⟨hlv, hrv, ?_⟩
    exact iwp_checkPtrDerefLang_nonSafe SpawnOblig NoErrPost tid (Ms := Ms) env
      (thin_ptr.widen (some (.VTablePointer vtPtr))) ptr_ty hsafe
  isplitr [HΦ]
  · iapply hpv; itrivial
  isplitr [HΦ]; · itrivial
  iintro _; iexact HΦ

/-- Specialized safe `dyn Trait` pointer construction (`&dyn Trait`, `&mut dyn Trait`, `Box<dyn Trait>`),
verifying `checkPtrDerefLang` via `ptr_inbounds_alive`. -/
theorem iwp_evalValue_constructWidePointer_vtable_safe {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (pointee : PointeeInfo) (traitName : TraitName)
    (left right : ValueExpr)
    (hsafe : ptr_ty.safePointee = some pointee)
    (hlay : pointee.layout = .TraitObject traitName)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ thin_ptr vtPtr vt dq,
            ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
              rv = .Ptr (ThinPointer.widen vtPtr none) ∧
              SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              (env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
              vt.trait_name = traitName ∧
              SpecInt.inBounds vt.size.bytes .Signed (Target.ptrSize T) = true ∧
              thin_ptr.addr ≠ 0 ∧
              vt.align.isAligned thin_ptr.addr = true ∧
              pointee.inhabited = true⌝ ∗
            ptr_inbounds_alive T thin_ptr vt.size.bytes dq ∗
            (ptr_inbounds_alive T thin_ptr vt.size.bytes dq -∗
              Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))), .Ptr ptr_ty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.ConstructWidePointer ptr_ty) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hmk : ptr_ty.metaKind = .VTablePointer traitName := by
    cases ptr_ty with
    | Ref _ p | Box p =>
      simp only [PtrType.safePointee, Option.some.injEq] at hsafe
      subst hsafe
      simp [PtrType.metaKind, hlay, LayoutStrategy.metaKind]
    | Raw _ | FnPtr | VTablePtr _ => simp [PtrType.safePointee] at hsafe
  iapply (iwp_evalValue_constructWidePointer_vtable SpawnOblig TermPost tid self env ptr_ty traitName left right hmk Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%thin_ptr, %vtPtr, %vt, %dq,
    ⟨%hlv, %hrv, %haddr, %hvaddr, %hfrom, %htrait, %hsz_inb, %hnz, %hal, %hinh⟩, Halive, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  have hvtl : env.vtableLookup vtPtr = .ret vt := vtableLookup_of_vtableFromPtr env vtPtr vt hfrom
  have hcomp_sz : env.computeSize pointee.layout (some (.VTablePointer vtPtr)) = .ret vt.size := by
    unfold GlobalEnv.computeSize
    rw [hlay]
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hvtl]
    rfl
  have hcomp_al : env.computeAlign pointee.layout (some (.VTablePointer vtPtr)) = .ret vt.align := by
    unfold GlobalEnv.computeAlign
    rw [hlay]
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hvtl]
    rfl
  iexists thin_ptr, vtPtr, ptr_inbounds_alive T thin_ptr vt.size.bytes dq
  have hpv : (emp : IProp GF) ⊢ ptr_valid T env (thin_ptr.widen (some (.VTablePointer vtPtr))) ptr_ty := by
    iintro _
    unfold ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; rw [hmk]; exact ⟨hvaddr, vt, hfrom, htrait⟩
    rw [hsafe]
    iexists vt.size, vt.align
    ipureintro; exact ⟨hcomp_sz, hcomp_al, hsz_inb, hnz, hal, hinh⟩
  isplitr [Halive Hwand]
  · ipureintro; refine ⟨hlv, hrv, ?_⟩
    exact iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := Ms) env
      (thin_ptr.widen (some (.VTablePointer vtPtr))) ptr_ty pointee vt.size dq hsafe hcomp_sz
  isplitr [Halive Hwand]
  · iapply hpv; itrivial
  isplitl [Halive]
  · iexact Halive
  iintro ⟨_, Halive'⟩
  iapply Hwand $$ Halive'

/-- Extracting `VTablePointer` metadata from a wide `dyn Trait` pointer (`UnOp.GetMetadata`). -/
theorem iwp_evalValue_getMetadata_vtable {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, ty), th1) => iprop(∃ ptr ptr_ty traitName vtPtr vt,
        ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
          ptr_ty.metaKind = .VTablePointer traitName ∧
          ptr.metadata = some (.VTablePointer vtPtr) ∧
          SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          (env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
          vt.trait_name = traitName⌝ ∗
        (val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) -∗
          Φ ((.Ptr (vtPtr.widen none), .Ptr (.VTablePtr traitName)), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp .GetMetadata operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%ptr, %ptr_ty, %traitName, %vtPtr, %vt,
    ⟨%hv, %hty, %hmk, %hmeta, %hinb, %hfrom, %htrait⟩, Hwand⟩
  rcases res1 with ⟨⟨v, ty⟩, th1⟩
  subst hv hty
  have hv_vt : (emp : IProp GF) ⊢
      val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) :=
    val_valid_vtablePtr env vtPtr traitName vt hinb hfrom htrait
  have hev : env.evalUnOpLang .GetMetadata (.Ptr ptr, .Ptr ptr_ty) =
      pure (.Ptr (vtPtr.widen none), .Ptr (.VTablePtr traitName)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM (ptr_ty.metaKind.encodeAsValue ptr.metadata) :
        LangStepM (BasicMem T) (Value (BasicProvenance Unit))) = pure (.Ptr (vtPtr.widen none)) := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [hmk, hmeta]; rfl
    have h2 : ptr_ty.metaKind.ty (Memory.T (BasicMem T)) = .Ptr (.VTablePtr traitName) := by
      rw [hmk]; rfl
    have hck_ptr : (env.checkPtr (vtPtr.widen none) (.VTablePtr traitName)).run = .ret (.ok ()) := by
      unfold GlobalEnv.checkPtr ensureElseUb GlobalEnv.checkPtrMetadata
      simp only [Memory.T, ThinPointer.widen, PtrType.metaKind, PtrType.safePointee]
      simp only [hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
      dsimp only [ExceptT.run] at hfrom
      rw [hfrom]
      have hbeq : ∀ t : TraitName, (t == t) = true := fun ⟨⟨u⟩⟩ => show (u == u) = true from by simp
      simp only [Specr.ITree.bind, ExceptT.bindCont, htrait, hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hck_val : (env.checkValue (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName))).run = .ret (.ok ()) := by
      unfold GlobalEnv.checkValue
      exact hck_ptr
    have hck_unwrap : (ResultPanicM.unwrapM (env.checkValue (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName))) :
        PanicM Unit) = .ret () := by
      unfold ResultPanicM.unwrapM
      dsimp only [ExceptT.run] at hck_val
      rw [hck_val]; rfl
    have hck_lift : (liftM (ResultPanicM.unwrapM
        (env.checkValue (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)))) :
        LangStepM (BasicMem T) Unit) = pure () := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [hck_unwrap]; rfl
    rw [h1, pure_bind, h2, hck_lift, pure_bind]
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  iapply hv_vt
  itrivial

/-- Extracting the thin pointer from any thin or wide pointer (`UnOp.GetThinPointer`). -/
theorem iwp_evalValue_getThinPointer {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, ty), th1) => iprop(∃ ptr ptr_ty,
        ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty⌝ ∗
        Φ ((.Ptr { ptr with metadata := none }, .Ptr (.Raw .None)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp .GetThinPointer operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} :=
  MiniRust.Iris.iwp_evalValue_unOp_getThinPointer SpawnOblig TermPost tid self env operand Φ P hop

/-- Computing dynamic size of a trait object (`UnOp.ComputeSize (.TraitObject traitName)`)
from a thin vtable pointer `vtPtr`. -/
theorem iwp_evalValue_computeSize_traitObject {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (traitName : TraitName) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ vtPtr vt,
        ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
          env.vtableLookup vtPtr = .ret vt⌝ ∗
        Φ ((.Int vt.size.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeSize (.TraitObject traitName)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%vtPtr, %vt, ⟨%hv, %hvtl⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv
  have hev : env.evalUnOpLang (.ComputeSize (.TraitObject traitName))
      (.Ptr (vtPtr.widen none), op_ty) = pure (.Int vt.size.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM ((Ty.TraitObject traitName).metaKind.decodeValue
        (.Ptr (vtPtr.widen none) : Value (BasicProvenance Unit))) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) =
        pure (some (.VTablePointer vtPtr)) := rfl
    have h2 : (liftM ((Ty.TraitObject traitName).layout (Memory.T (BasicMem T))) :
        LangStepM (BasicMem T) LayoutStrategy) = pure (.TraitObject traitName) := rfl
    have h3 : (liftM (env.computeSize (.TraitObject traitName) (some (.VTablePointer vtPtr))) :
        LangStepM (BasicMem T) Size) = pure vt.size := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
      rw [hvtl]; rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- Computing dynamic alignment of a trait object (`UnOp.ComputeAlign (.TraitObject traitName)`)
from a thin vtable pointer `vtPtr`. -/
theorem iwp_evalValue_computeAlign_traitObject {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (traitName : TraitName) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ vtPtr vt,
        ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
          env.vtableLookup vtPtr = .ret vt⌝ ∗
        Φ ((.Int vt.align.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeAlign (.TraitObject traitName)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%vtPtr, %vt, ⟨%hv, %hvtl⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv
  have hev : env.evalUnOpLang (.ComputeAlign (.TraitObject traitName))
      (.Ptr (vtPtr.widen none), op_ty) = pure (.Int vt.align.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM ((Ty.TraitObject traitName).metaKind.decodeValue
        (.Ptr (vtPtr.widen none) : Value (BasicProvenance Unit))) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) =
        pure (some (.VTablePointer vtPtr)) := rfl
    have h2 : (liftM ((Ty.TraitObject traitName).layout (Memory.T (BasicMem T))) :
        LangStepM (BasicMem T) LayoutStrategy) = pure (.TraitObject traitName) := rfl
    have h3 : (liftM (env.computeAlign (.TraitObject traitName) (some (.VTablePointer vtPtr))) :
        LangStepM (BasicMem T) Align) = pure vt.align := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
      rw [hvtl]; rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- Computing dynamic size of an unsized tuple `.Tuple sizedFields head (some unsizedTy)`
(`UnOp.ComputeSize`) from its metadata value. -/
theorem iwp_evalValue_computeSize_dstTuple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizedFields : SpecList (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ metaVal tailLay tailSize tailAlign,
        ⌜unsizedTy.metaKind.decodeValue v = .ret (some metaVal) ∧
          unsizedTy.layout T = .ret tailLay ∧
          tailLay.computeSizeAndAlign (some metaVal) env.vtableLookup = .ret (tailSize, tailAlign)⌝ ∗
        Φ ((.Int (head.fullSizeAndAlign tailSize tailAlign).1.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeSize (.Tuple sizedFields head (some unsizedTy))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%metaVal, %tailLay, %tailSize, %tailAlign, ⟨%hdec, %hlay, %hcsa⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  have hmk_eq : (Ty.Tuple sizedFields head (some unsizedTy)).metaKind = unsizedTy.metaKind := rfl
  have hlay_tup : (Ty.Tuple sizedFields head (some unsizedTy)).layout T = .ret (.Tuple head tailLay) := by
    rw [Ty.layout_eq_ret_iff_layout?]
    rw [Ty.layout_eq_ret_iff_layout?] at hlay
    simp [Ty.layout?, hlay]
  have hcsa_tup : (LayoutStrategy.Tuple head tailLay).computeSizeAndAlign (some metaVal) env.vtableLookup =
      .ret (head.fullSizeAndAlign tailSize tailAlign) := by
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hcsa]; rfl
  have hev : env.evalUnOpLang (.ComputeSize (.Tuple sizedFields head (some unsizedTy))) (v, op_ty) =
      pure (.Int (head.fullSizeAndAlign tailSize tailAlign).1.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM ((Ty.Tuple sizedFields head (some unsizedTy)).metaKind.decodeValue v) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) = pure (some metaVal) := by
      rw [hmk_eq]
      exact liftM_panic_ret_vt (some metaVal) _ hdec
    have h2 : (liftM ((Ty.Tuple sizedFields head (some unsizedTy)).layout (Memory.T (BasicMem T))) :
        LangStepM (BasicMem T) LayoutStrategy) = pure (.Tuple head tailLay) :=
      liftM_panic_ret_vt (LayoutStrategy.Tuple head tailLay) _ hlay_tup
    have h3 : (liftM (env.computeSize (.Tuple head tailLay) (some metaVal)) :
        LangStepM (BasicMem T) Size) = pure (head.fullSizeAndAlign tailSize tailAlign).1 := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      unfold GlobalEnv.computeSize
      rw [hcsa_tup]; rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- Computing dynamic alignment of an unsized tuple `.Tuple sizedFields head (some unsizedTy)`
(`UnOp.ComputeAlign`) from its metadata value. -/
theorem iwp_evalValue_computeAlign_dstTuple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizedFields : SpecList (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ metaVal tailLay tailSize tailAlign,
        ⌜unsizedTy.metaKind.decodeValue v = .ret (some metaVal) ∧
          unsizedTy.layout T = .ret tailLay ∧
          tailLay.computeSizeAndAlign (some metaVal) env.vtableLookup = .ret (tailSize, tailAlign)⌝ ∗
        Φ ((.Int (head.fullSizeAndAlign tailSize tailAlign).2.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeAlign (.Tuple sizedFields head (some unsizedTy))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%metaVal, %tailLay, %tailSize, %tailAlign, ⟨%hdec, %hlay, %hcsa⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  have hmk_eq : (Ty.Tuple sizedFields head (some unsizedTy)).metaKind = unsizedTy.metaKind := rfl
  have hlay_tup : (Ty.Tuple sizedFields head (some unsizedTy)).layout T = .ret (.Tuple head tailLay) := by
    rw [Ty.layout_eq_ret_iff_layout?]
    rw [Ty.layout_eq_ret_iff_layout?] at hlay
    simp [Ty.layout?, hlay]
  have hcsa_tup : (LayoutStrategy.Tuple head tailLay).computeSizeAndAlign (some metaVal) env.vtableLookup =
      .ret (head.fullSizeAndAlign tailSize tailAlign) := by
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hcsa]; rfl
  have hev : env.evalUnOpLang (.ComputeAlign (.Tuple sizedFields head (some unsizedTy))) (v, op_ty) =
      pure (.Int (head.fullSizeAndAlign tailSize tailAlign).2.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM ((Ty.Tuple sizedFields head (some unsizedTy)).metaKind.decodeValue v) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) = pure (some metaVal) := by
      rw [hmk_eq]
      exact liftM_panic_ret_vt (some metaVal) _ hdec
    have h2 : (liftM ((Ty.Tuple sizedFields head (some unsizedTy)).layout (Memory.T (BasicMem T))) :
        LangStepM (BasicMem T) LayoutStrategy) = pure (.Tuple head tailLay) :=
      liftM_panic_ret_vt (LayoutStrategy.Tuple head tailLay) _ hlay_tup
    have h3 : (liftM (env.computeAlign (.Tuple head tailLay) (some metaVal)) :
        LangStepM (BasicMem T) Align) = pure (head.fullSizeAndAlign tailSize tailAlign).2 := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      unfold GlobalEnv.computeAlign
      rw [hcsa_tup]; rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

private theorem slice_mulM_of_nonneg (s : Size) (n : Int) (hn : 0 ≤ n) :
    s.mulM n = .ret ⟨s.bytesNat * n.toNat⟩ := by
  unfold Size.mulM Size.fromBytes
  have hce : n = Int.ofNat n.toNat := (Int.toNat_of_nonneg hn).symm
  have hnn : ¬ (s.bytes * n < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hn)
  simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
  congr 1; congr 1
  change (s.bytes * n).toNat = s.bytesNat * n.toNat
  conv => lhs; arg 1; arg 2; rw [hce]
  change (Int.ofNat s.bytesNat * Int.ofNat n.toNat).toNat = _
  simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]

/-- Specialization of `iwp_evalValue_computeSize_dstTuple` for a slice-tailed struct. -/
theorem iwp_evalValue_computeSize_dstTuple_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizedFields : SpecList (Offset × Ty)) (head : TupleHeadLayout) (elemTy : Ty)
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ count elemSize elemAlign,
        ⌜v = .Int count ∧ 0 ≤ count ∧
          elemTy.layout T = .ret (.Sized elemSize elemAlign)⌝ ∗
        Φ ((.Int (head.fullSizeAndAlign ⟨elemSize.bytesNat * count.toNat⟩ elemAlign).1.bytes,
            .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeSize (.Tuple sizedFields head (some (.Slice elemTy)))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_computeSize_dstTuple SpawnOblig TermPost tid self env sizedFields head (.Slice elemTy) operand Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%count, %elemSize, %elemAlign, ⟨%hv, %hcnt, %helay⟩, HΦ⟩
  rcases res1 with ⟨⟨v, _⟩, th1⟩
  subst hv
  iexists (.ElementCount count), (.Slice elemSize elemAlign), ⟨elemSize.bytesNat * count.toNat⟩, elemAlign
  isplitr [HΦ]
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · rw [Ty.layout_eq_ret_iff_layout?]
      rw [Ty.layout_eq_ret_iff_layout?] at helay
      simp [Ty.layout?, helay]
    · unfold LayoutStrategy.computeSizeAndAlign; rw [slice_mulM_of_nonneg elemSize count hcnt]; rfl
  · iexact HΦ

/-- Specialization of `iwp_evalValue_computeAlign_dstTuple` for a slice-tailed struct. -/
theorem iwp_evalValue_computeAlign_dstTuple_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizedFields : SpecList (Offset × Ty)) (head : TupleHeadLayout) (elemTy : Ty)
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ count elemSize elemAlign,
        ⌜v = .Int count ∧ 0 ≤ count ∧
          elemTy.layout T = .ret (.Sized elemSize elemAlign)⌝ ∗
        Φ ((.Int (head.fullSizeAndAlign ⟨elemSize.bytesNat * count.toNat⟩ elemAlign).2.bytes,
            .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeAlign (.Tuple sizedFields head (some (.Slice elemTy)))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_computeAlign_dstTuple SpawnOblig TermPost tid self env sizedFields head (.Slice elemTy) operand Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%count, %elemSize, %elemAlign, ⟨%hv, %hcnt, %helay⟩, HΦ⟩
  rcases res1 with ⟨⟨v, _⟩, th1⟩
  subst hv
  iexists (.ElementCount count), (.Slice elemSize elemAlign), ⟨elemSize.bytesNat * count.toNat⟩, elemAlign
  isplitr [HΦ]
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · rw [Ty.layout_eq_ret_iff_layout?]
      rw [Ty.layout_eq_ret_iff_layout?] at helay
      simp [Ty.layout?, helay]
    · unfold LayoutStrategy.computeSizeAndAlign; rw [slice_mulM_of_nonneg elemSize count hcnt]; rfl
  · iexact HΦ

/-- Specialization of `iwp_evalValue_computeSize_dstTuple` for a `dyn Trait`-tailed struct. -/
theorem iwp_evalValue_computeSize_dstTuple_traitObject {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizedFields : SpecList (Offset × Ty)) (head : TupleHeadLayout) (traitName : TraitName)
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ vtPtr vt,
        ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
          env.vtableLookup vtPtr = .ret vt⌝ ∗
        Φ ((.Int (head.fullSizeAndAlign vt.size vt.align).1.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeSize (.Tuple sizedFields head (some (.TraitObject traitName)))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_computeSize_dstTuple SpawnOblig TermPost tid self env
    sizedFields head (.TraitObject traitName) operand Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%vtPtr, %vt, ⟨%hv, %hvtl⟩, HΦ⟩
  rcases res1 with ⟨⟨v, _⟩, th1⟩
  subst hv
  iexists (.VTablePointer vtPtr), (.TraitObject traitName), vt.size, vt.align
  isplitr [HΦ]
  · ipureintro
    refine ⟨rfl, rfl, ?_⟩
    unfold LayoutStrategy.computeSizeAndAlign; rw [hvtl]; rfl
  · iexact HΦ

/-- Specialization of `iwp_evalValue_computeAlign_dstTuple` for a `dyn Trait`-tailed struct. -/
theorem iwp_evalValue_computeAlign_dstTuple_traitObject {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizedFields : SpecList (Offset × Ty)) (head : TupleHeadLayout) (traitName : TraitName)
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ vtPtr vt,
        ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
          env.vtableLookup vtPtr = .ret vt⌝ ∗
        Φ ((.Int (head.fullSizeAndAlign vt.size vt.align).2.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.ComputeAlign (.Tuple sizedFields head (some (.TraitObject traitName)))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_computeAlign_dstTuple SpawnOblig TermPost tid self env
    sizedFields head (.TraitObject traitName) operand Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%vtPtr, %vt, ⟨%hv, %hvtl⟩, HΦ⟩
  rcases res1 with ⟨⟨v, _⟩, th1⟩
  subst hv
  iexists (.VTablePointer vtPtr), (.TraitObject traitName), vt.size, vt.align
  isplitr [HΦ]
  · ipureintro
    refine ⟨rfl, rfl, ?_⟩
    unfold LayoutStrategy.computeSizeAndAlign; rw [hvtl]; rfl
  · iexact HΦ

end VTableValueWP

section UnsizedTailPlaceWP

private theorem layout_isSized_false_of_computeSizeAndAlign_some {M : Type} [Memory M]
    (lay : LayoutStrategy) (metaVal : PointerMeta (Memory.Provenance M))
    (vtl : ThinPointer (Memory.Provenance M) → PanicM VTable)
    (res : Size × Align)
    (h : lay.computeSizeAndAlign (some metaVal) vtl = .ret res) :
    lay.isSized = false := by
  cases lay with
  | Sized _ _ =>
    unfold LayoutStrategy.computeSizeAndAlign specPanic at h
    cases h
  | Slice _ _ | TraitObject _ | Tuple _ _ => rfl

/-- Projecting to the unsized tail field `idx = sizedFields.length` of a tuple
`.Tuple sizedFields head (some unsizedTy)`. Advances `thin_pointer` by `head.tailOffset tailAlign`
and preserves `root.ptr.metadata`. -/
theorem iwp_evalPlace_field_unsizedTail {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (idx : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env rootExpr).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((root, ty), th1) => iprop(∃ sizedFields head unsizedTy metaVal tailLay tailSize tailAlign dq,
        ⌜ty = .Tuple sizedFields head (some unsizedTy) ∧
          idx = SpecList.len sizedFields ∧
          root.ptr.metadata = some metaVal ∧
          unsizedTy.layout T = .ret tailLay ∧
          tailLay.computeSizeAndAlign (some metaVal) env.vtableLookup = .ret (tailSize, tailAlign) ∧
          SpecInt.inBounds (head.tailOffset tailAlign).bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes)
            .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq -∗
          Φ ((dstTailPlace root (head.tailOffset tailAlign), unsizedTy), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Field rootExpr idx)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalPlaceLang env rootExpr))
  ihave H1 := hroot $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%sizedFields, %head, %unsizedTy, %metaVal, %tailLay, %tailSize, %tailAlign, %dq,
    ⟨%hty, %hidx, %hmeta, %htlay, %hcsa, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  rcases res with ⟨⟨root, ty⟩, th1⟩
  subst hty hidx
  let offset := head.tailOffset tailAlign
  let totalSize := (head.fullSizeAndAlign tailSize tailAlign).1
  have hcond1 : (decide (SpecList.len sizedFields ≥ 0) &&
      decide (SpecList.len sizedFields < SpecList.len sizedFields)) = false := by
    simp
  have hcond2 : (SpecList.len sizedFields == SpecList.len sizedFields) = true := by
    simp
  have hunsized_unwrap : (liftM ((some unsizedTy : Option Ty).unwrapM
      "field projection to non-existing unsized tail") : LangStepM (BasicMem T) Ty) = pure unsizedTy := rfl
  have htlay_lift : (liftM (unsizedTy.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure tailLay := liftM_panic_ret_vt tailLay _ htlay
  have hcomp_al : env.computeAlign tailLay root.ptr.metadata = .ret tailAlign := by
    unfold GlobalEnv.computeAlign
    rw [hmeta, hcsa]; rfl
  have hcomp_al_lift : (liftM (env.computeAlign tailLay root.ptr.metadata) : LangStepM (BasicMem T) Align) =
      pure tailAlign := liftM_panic_ret_vt tailAlign _ hcomp_al
  have hlay_tup : (Ty.Tuple sizedFields head (some unsizedTy)).layout (Memory.T (BasicMem T)) =
      .ret (.Tuple head tailLay) := by
    change (Ty.Tuple sizedFields head (some unsizedTy)).layout T = .ret (.Tuple head tailLay)
    rw [Ty.layout_eq_ret_iff_layout?]
    rw [Ty.layout_eq_ret_iff_layout?] at htlay
    simp [Ty.layout?, htlay]
  have hlay_tup_lift : (liftM ((Ty.Tuple sizedFields head (some unsizedTy)).layout (Memory.T (BasicMem T))) :
      LangStepM (BasicMem T) LayoutStrategy) = pure (.Tuple head tailLay) :=
    liftM_panic_ret_vt (LayoutStrategy.Tuple head tailLay) _ hlay_tup
  have hcomp_sz_tup : env.computeSize (.Tuple head tailLay) root.ptr.metadata = .ret totalSize := by
    unfold GlobalEnv.computeSize
    rw [hmeta]
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hcsa]; rfl
  have hcomp_sz_lift : (liftM (env.computeSize (.Tuple head tailLay) root.ptr.metadata) :
      LangStepM (BasicMem T) Size) = pure totalSize :=
    liftM_panic_ret_vt totalSize _ hcomp_sz_tup
  have hle : offset ≤ totalSize := TupleHeadLayout.tailOffset_le_fullSize_size head tailSize tailAlign
  have hassert : (liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size") :
      LangStepM (BasicMem T) Unit) = pure () := by
    simp [hle, assertM]
  have hisSized : tailLay.isSized = false :=
    layout_isSized_false_of_computeSizeAndAlign_some (M := BasicMem T) tailLay metaVal env.vtableLookup
      (tailSize, tailAlign) hcsa
  dsimp only
  rw [hcond1]
  simp only [Bool.false_eq_true, ↓reduceIte, hcond2]
  rw [hunsized_unwrap, pure_bind, htlay_lift, pure_bind, hcomp_al_lift, pure_bind]
  have hpbind : ∀ {α β : Type} (x : α) (f : α → LangStepM (BasicMem T) β),
      (Pure.pure x >>= f) = f x := fun _ _ => pure_bind _ _
  rw [hlay_tup_lift]; simp only [hpbind]
  rw [hcomp_sz_lift]; simp only [hpbind]
  rw [hassert]; simp only [hpbind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes))
  ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := Ms) env
    root.ptr.thin_pointer offset.bytes dq hinb_off hinb_res $$ Hslice
  iapply wpi_wand $$ H2
  iintro %p' ⟨%hp', Hslice'⟩
  subst hp'
  rw [htlay_lift, pure_bind]
  simp only [hisSized, Bool.not_false, ↓reduceIte, embedLangStep_pure]
  iapply wpi_pure
  rw [show ({ ptr := ({ addr := root.ptr.thin_pointer.addr + Size.bytes offset, provenance := root.ptr.thin_pointer.provenance } : ThinPointer (Memory.Provenance (BasicMem T))).widen root.ptr.metadata, aligned := root.aligned } : Place (Memory.Provenance (BasicMem T))) = dstTailPlace root (head.tailOffset tailAlign) from rfl]
  iapply Hwand
  iexact Hslice'

/-- Specialization of `iwp_evalPlace_field_unsizedTail` when the unsized tail is `.TraitObject traitName`. -/
theorem iwp_evalPlace_field_unsizedTail_traitObject {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (idx : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env rootExpr).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((root, ty), th1) => iprop(∃ sizedFields head traitName vtPtr vt dq,
        ⌜ty = .Tuple sizedFields head (some (.TraitObject traitName)) ∧
          idx = SpecList.len sizedFields ∧
          root.ptr.metadata = some (.VTablePointer vtPtr) ∧
          env.vtableLookup vtPtr = .ret vt ∧
          SpecInt.inBounds (head.tailOffset vt.align).bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset vt.align).bytes)
            .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset vt.align).bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset vt.align).bytes dq -∗
          Φ ((dstTailPlace root (head.tailOffset vt.align), .TraitObject traitName), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Field rootExpr idx)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalPlace_field_unsizedTail SpawnOblig TermPost tid self env rootExpr idx Φ P)
  iintro HP
  ihave H1 := hroot $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%sizedFields, %head, %traitName, %vtPtr, %vt, %dq,
    ⟨%hty, %hidx, %hmeta, %hvtl, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  iexists sizedFields, head, (.TraitObject traitName), (.VTablePointer vtPtr),
    (.TraitObject traitName), vt.size, vt.align, dq
  isplitr [Hslice Hwand]
  · ipureintro
    refine ⟨hty, hidx, hmeta, rfl, ?_, hinb_off, hinb_res⟩
    unfold LayoutStrategy.computeSizeAndAlign; rw [hvtl]; rfl
  · isplitl [Hslice]; · iexact Hslice
    iexact Hwand

/-- Specialization of `iwp_evalPlace_field_unsizedTail` when the unsized tail is `.Slice elemTy`. -/
theorem iwp_evalPlace_field_unsizedTail_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (idx : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env rootExpr).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((root, ty), th1) => iprop(∃ sizedFields head elemTy count elemSize elemAlign dq,
        ⌜ty = .Tuple sizedFields head (some (.Slice elemTy)) ∧
          idx = SpecList.len sizedFields ∧
          root.ptr.metadata = some (.ElementCount count) ∧
          0 ≤ count ∧
          elemTy.layout T = .ret (.Sized elemSize elemAlign) ∧
          SpecInt.inBounds (head.tailOffset elemAlign).bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset elemAlign).bytes)
            .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset elemAlign).bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset elemAlign).bytes dq -∗
          Φ ((dstTailPlace root (head.tailOffset elemAlign), .Slice elemTy), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Field rootExpr idx)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalPlace_field_unsizedTail SpawnOblig TermPost tid self env rootExpr idx Φ P)
  iintro HP
  ihave H1 := hroot $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%sizedFields, %head, %elemTy, %count, %elemSize, %elemAlign, %dq,
    ⟨%hty, %hidx, %hmeta, %hcnt, %helay, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  iexists sizedFields, head, (.Slice elemTy), (.ElementCount count),
    (.Slice elemSize elemAlign), ⟨elemSize.bytesNat * count.toNat⟩, elemAlign, dq
  isplitr [Hslice Hwand]
  · ipureintro
    refine ⟨hty, hidx, hmeta, ?_, ?_, hinb_off, hinb_res⟩
    · rw [Ty.layout_eq_ret_iff_layout?]
      rw [Ty.layout_eq_ret_iff_layout?] at helay
      simp [Ty.layout?, helay]
    · unfold LayoutStrategy.computeSizeAndAlign; rw [slice_mulM_of_nonneg elemSize count hcnt]; rfl
  · isplitl [Hslice]; · iexact Hslice
    iexact Hwand

end UnsizedTailPlaceWP

section DSTPointsTo

/-! ### `trait_object_pts`: Points-To for `dyn Trait` Places -/

/-- Points-to assertion for an unsized `dyn Trait` place `p` backed by concrete type
`concreteTy` and vtable `vtName`, carrying value `v` at `concreteTy`. -/
def trait_object_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit)) : IProp GF :=
  iprop(∃ vtPtr vtable sz al,
    ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
      env.vtable_ptrs.get vtName = some vtPtr ∧
      env.prog.vtables.get vtName = some vtable ∧
      (env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
      concreteTy.layout? T = some (.Sized sz al) ∧
      vtable.size = sz ∧
      vtable.align = al⌝ ∗
    place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy)

instance trait_object_pts_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit)) :
    Timeless (PROP := IProp GF) (trait_object_pts T env p dq vtName concreteTy v) := by
  unfold trait_object_pts; infer_instance

instance trait_object_pts_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit)) :
    Persistent (PROP := IProp GF) (trait_object_pts T env p .discard vtName concreteTy v) := by
  unfold trait_object_pts; infer_instance

theorem trait_object_pts_to_place_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit)) :
    trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      (∃ vtPtr vtable sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          env.vtable_ptrs.get vtName = some vtPtr ∧
          env.prog.vtables.get vtName = some vtable ∧
          (env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          concreteTy.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy := by
  unfold trait_object_pts
  iintro ⟨%vtPtr, %vtable, %sz, %al, %hp, Hpts⟩
  isplitr [Hpts]
  · iexists vtPtr, vtable, sz, al; ipureintro; exact hp
  · iexact Hpts

theorem place_pts_to_trait_object_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit))
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vtable : VTable) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = some (.VTablePointer vtPtr))
    (hvt_ptr : env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : env.prog.vtables.get vtName = some vtable)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (hlay : concreteTy.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz)
    (hal : vtable.align = al) :
    place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy ⊢@{IProp GF}
      trait_object_pts T env p dq vtName concreteTy v := by
  unfold trait_object_pts
  iintro Hpts
  iexists vtPtr, vtable, sz, al
  isplitr [Hpts]
  · ipureintro; exact ⟨hmeta, hvt_ptr, hvt, hfrom, hlay, hsz, hal⟩
  · iexact Hpts

theorem trait_object_pts_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v1 v2 : Value (BasicProvenance Unit))
    (hwf : concreteTy.Wf T env.prog) :
    ⊢@{IProp GF}
      trait_object_pts T env p dq1 vtName concreteTy v1 -∗
      trait_object_pts T env p dq2 vtName concreteTy v2 -∗
      trait_object_pts T env p (dq1 • dq2) vtName concreteTy v1 ∗ ⌜v1 = v2⌝ := by
  unfold trait_object_pts
  iintro ⟨%vtPtr1, %vt1, %sz1, %al1, %hp1, H1⟩ ⟨%vtPtr2, %vt2, %sz2, %al2, %hp2, H2⟩
  ihave ⟨Hc, %heq⟩ := place_pts_combine T env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq1 dq2 v1 v2 concreteTy hwf $$ H1 H2
  isplitl [Hc]
  · iexists vtPtr1, vt1, sz1, al1
    isplitr [Hc]; · ipureintro; exact hp1
    iexact Hc
  · ipureintro; exact heq

theorem trait_object_pts_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit)) :
    trait_object_pts T env p (.own (q1 + q2)) vtName concreteTy v ⊣⊢@{IProp GF}
      trait_object_pts T env p (.own q1) vtName concreteTy v ∗
      trait_object_pts T env p (.own q2) vtName concreteTy v := by
  unfold trait_object_pts
  isplit
  · iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
    ihave ⟨H1, H2⟩ := (place_pts_split_iff T env
      { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } q1 q2 v concreteTy).mp $$ Hpts
    isplitl [H1]
    · iexists vtPtr, vt, sz, al; isplitr [H1]; · ipureintro; exact hp
      iexact H1
    · iexists vtPtr, vt, sz, al; isplitr [H2]; · ipureintro; exact hp
      iexact H2
  · iintro ⟨⟨%vtPtr1, %vt1, %sz1, %al1, %hp1, H1⟩, ⟨%vtPtr2, %vt2, %sz2, %al2, %hp2, H2⟩⟩
    have Hcomb := (place_pts_split_iff (GF := GF) T env
      { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } q1 q2 v concreteTy).mpr
    iexists vtPtr1, vt1, sz1, al1
    isplitr [H1 H2]; · ipureintro; exact hp1
    iapply Hcomb
    isplitl [H1]; · iexact H1
    iexact H2

theorem trait_object_pts_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v1 v2 : Value (BasicProvenance Unit)) :
    ⊢@{IProp GF}
      trait_object_pts T env p dq1 vtName concreteTy v1 -∗
      trait_object_pts T env p dq2 vtName concreteTy v2 -∗
      ⌜v1 = v2⌝ := by
  unfold trait_object_pts
  iintro ⟨%_, %_, %_, %_, _, H1⟩ ⟨%_, %_, %_, %_, _, H2⟩
  iapply place_pts_agree $$ H1 H2

theorem trait_object_pts_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : Value (BasicProvenance Unit)) :
    ⊢@{IProp GF}
      trait_object_pts T env p dq vtName concreteTy v ==∗
      trait_object_pts T env p .discard vtName concreteTy v := by
  unfold trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  imod place_pts_persist T env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy $$ Hpts with Hpts'
  imodintro
  iexists vtPtr, vt, sz, al
  isplitr [Hpts']; · ipureintro; exact hp
  iexact Hpts'

/-! ### General DST Metadata & Raw Points-To (`dst_place_meta`, `dst_place_pts_raw`) -/

/-- Persistent metadata & alignment witness for potentially-unsized places `p : Place` at `ty : Ty`. -/
def dst_place_meta (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty)
    (id : AllocId) (off : Offset) : IProp GF :=
  iprop(∃ kind base_addr alloc_sz alloc_al lay size align,
    ⌜p.aligned = true ∧
      p.ptr.thin_pointer.provenance = some (id, ()) ∧
      off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
      ty.layout? T = some lay ∧
      ty.layout T = .ret lay ∧
      env.computeSize lay p.ptr.metadata = .ret size ∧
      env.computeAlign lay p.ptr.metadata = .ret align ∧
      align.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al)

instance dst_place_meta_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty)
    (id : AllocId) (off : Offset) :
    Persistent (PROP := IProp GF) (dst_place_meta T env p ty id off) := by
  unfold dst_place_meta; infer_instance

instance dst_place_meta_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty)
    (id : AllocId) (off : Offset) :
    Timeless (PROP := IProp GF) (dst_place_meta T env p ty id off) := by
  unfold dst_place_meta; infer_instance

theorem dst_place_meta_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty)
    (id1 id2 : AllocId) (off1 off2 : Offset) :
    ⊢@{IProp GF} dst_place_meta T env p ty id1 off1 -∗ dst_place_meta T env p ty id2 off2 -∗
      ⌜id1 = id2 ∧ off1 = off2⌝ := by
  unfold dst_place_meta
  iintro ⟨%k1, %ba1, %asz1, %aal1, %lay1, %sz1, %al1, %hp1, #Hi1⟩
    ⟨%k2, %ba2, %asz2, %aal2, %lay2, %sz2, %al2, %hp2, #Hi2⟩
  have hid : id1 = id2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hid
  ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨_, hba, _, _⟩ := hieq
  subst hba
  have hoff : off1 = off2 := by
    have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
    have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at h1
    change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at h2
    congr; omega
  ipureintro; exact ⟨rfl, hoff⟩

theorem dst_place_meta_shift_sized (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty1 ty2 : Ty)
    (id : AllocId) (off delta : Offset) (sz2 : Size) (al2 : Align)
    (hlay2 : ty2.layout? T = some (.Sized sz2 al2))
    (hal2 : al2.isAligned (p.ptr.thin_pointer.addr + delta.bytes) = true) :
    dst_place_meta T env p ty1 id off ⊢@{IProp GF}
      place_meta T (placeOffset p delta) ty2 id ⟨off.bytesNat + delta.bytesNat⟩ := by
  unfold dst_place_meta place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %lay1, %sz1, %al1, %hp, #Hi⟩
  iexists kind, ba, asz, aal, sz2, al2
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.1, ?_, hlay2, Ty.layout_eq_ret_of_layout? T ty2 (.Sized sz2 al2) hlay2, hal2⟩
    simp only [placeOffset_addr, Size.bytes, Size.bytesNat]
    have h1 : off.bytes = p.ptr.thin_pointer.addr - ba := hp.2.2.1
    change (off.raw : Int) = p.ptr.thin_pointer.addr - ba at h1
    change ((off.raw + delta.raw : Nat) : Int) = p.ptr.thin_pointer.addr + (delta.raw : Int) - ba
    omega
  · iexact Hi

theorem dst_place_meta_shift_tail (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (id : AllocId) (off : Offset) (tailLay : LayoutStrategy) (tailSize : Size) (tailAlign : Align)
    (htlay : unsizedTy.layout? T = some tailLay)
    (hsz : env.computeSize tailLay p.ptr.metadata = .ret tailSize)
    (hal : env.computeAlign tailLay p.ptr.metadata = .ret tailAlign)
    (hal_tail : tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true) :
    dst_place_meta T env p (.Tuple sizedFields head (some unsizedTy)) id off ⊢@{IProp GF}
      dst_place_meta T env (dstTailPlace p (head.tailOffset tailAlign)) unsizedTy id
        ⟨off.bytesNat + (head.tailOffset tailAlign).bytesNat⟩ := by
  unfold dst_place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %lay1, %sz1, %al1, %hp, #Hi⟩
  iexists kind, ba, asz, aal, tailLay, tailSize, tailAlign
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.1, ?_, htlay, Ty.layout_eq_ret_of_layout? T unsizedTy tailLay htlay, hsz, hal, hal_tail⟩
    simp only [dstTailPlace_addr, Size.bytes, Size.bytesNat]
    have h1 : off.bytes = p.ptr.thin_pointer.addr - ba := hp.2.2.1
    change (off.raw : Int) = p.ptr.thin_pointer.addr - ba at h1
    change ((off.raw + (head.tailOffset tailAlign).raw : Nat) : Int) =
      p.ptr.thin_pointer.addr + ((head.tailOffset tailAlign).raw : Int) - ba
    omega
  · iexact Hi

theorem dst_place_meta_to_sized (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty)
    (id : AllocId) (off : Offset) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    dst_place_meta T env p ty id off ⊢@{IProp GF} place_meta T p ty id off := by
  unfold dst_place_meta place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %lay1, %sz1, %al1, %hp, #Hi⟩
  have hlay1 : lay1 = .Sized sz al := (Option.some.inj (hp.2.2.2.1.symm.trans hlay))
  subst hlay1
  have hsz1 : sz1 = sz := by
    have h0 := hp.2.2.2.2.2.1
    cases hmeta : p.ptr.metadata <;> rw [hmeta] at h0
    · unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at h0
      exact (Specr.ITree.ret.inj h0).symm
    · unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign specPanic at h0
      cases h0
  have hal1 : al1 = al := by
    have h0 := hp.2.2.2.2.2.2.1
    cases hmeta : p.ptr.metadata <;> rw [hmeta] at h0
    · unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at h0
      exact (Specr.ITree.ret.inj h0).symm
    · unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign specPanic at h0
      cases h0
  iexists kind, ba, asz, aal, sz1, al1
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_, hp.2.2.2.2.2.2.2⟩
    · rw [hsz1, hal1]; exact hlay
    · rw [hsz1, hal1]; exact hp.2.2.2.2.1
  · iexact Hi

theorem sized_place_meta_to_dst (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty)
    (id : AllocId) (off : Offset) (hmeta : p.ptr.metadata = none) :
    place_meta T p ty id off ⊢@{IProp GF} dst_place_meta T env p ty id off := by
  unfold place_meta dst_place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, #Hi⟩
  iexists kind, ba, asz, aal, (.Sized sz al), sz, al
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_, ?_, hp.2.2.2.2.2⟩
    · rw [hmeta]; rfl
    · rw [hmeta]; rfl
  · iexact Hi

/-- Raw byte points-to for any potentially-unsized type `ty` (`.Slice`, `.TraitObject`,
`.Tuple _ _ (some _)`, or sized types). -/
def dst_place_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) : IProp GF :=
  iprop(∃ id off lay size align,
    ⌜ty.layout? T = some lay ∧
      env.computeSize lay p.ptr.metadata = .ret size ∧
      env.computeAlign lay p.ptr.metadata = .ret align ∧
      bs.length = size.bytesNat⌝ ∗
    dst_place_meta T env p ty id off ∗
    alloc_slice_pts (T := T) id off dq bs)

instance dst_place_pts_raw_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    Timeless (PROP := IProp GF) (dst_place_pts_raw T env p dq bs ty) := by
  unfold dst_place_pts_raw; infer_instance

instance dst_place_pts_raw_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    Persistent (PROP := IProp GF) (dst_place_pts_raw T env p .discard bs ty) := by
  unfold dst_place_pts_raw; infer_instance

theorem dst_place_pts_raw_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    dst_place_pts_raw T env p (.own (q1 + q2)) bs ty ⊣⊢@{IProp GF}
      dst_place_pts_raw T env p (.own q1) bs ty ∗
      dst_place_pts_raw T env p (.own q2) bs ty := by
  unfold dst_place_pts_raw
  isplit
  · iintro ⟨%id, %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
    ihave ⟨H1, H2⟩ := (alloc_slice_pts_split (T := T) id off q1 q2 bs).mp $$ Hsl
    isplitl [H1]
    · iexists id, off, lay, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H1
    · iexists id, off, lay, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H2
  · iintro ⟨⟨%id1, %off1, %lay1, %sz1, %al1, %hp1, #Hm1, H1⟩,
      ⟨%id2, %off2, %lay2, %sz2, %al2, %hp2, #Hm2, H2⟩⟩
    ihave %heq := dst_place_meta_agree T env p ty id1 id2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl⟩ := heq
    iexists id1, off1, lay1, sz1, al1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hm1
    iapply (alloc_slice_pts_split (T := T) id1 off1 q1 q2 bs).mpr
    isplitl [H1]; · iexact H1
    iexact H2

theorem dst_place_pts_raw_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs1 bs2 : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} dst_place_pts_raw T env p dq1 bs1 ty -∗ dst_place_pts_raw T env p dq2 bs2 ty -∗
      dst_place_pts_raw T env p (dq1 • dq2) bs1 ty ∗ ⌜bs1 = bs2⌝ := by
  unfold dst_place_pts_raw
  iintro ⟨%id1, %off1, %lay1, %sz1, %al1, %hp1, #Hm1, H1⟩
    ⟨%id2, %off2, %lay2, %sz2, %al2, %hp2, #Hm2, H2⟩
  ihave %heq := dst_place_meta_agree T env p ty id1 id2 off1 off2 $$ Hm1 Hm2
  obtain ⟨rfl, rfl⟩ := heq
  have hlay : lay1 = lay2 := by
    have h1 := hp1.1; have h2 := hp2.1; rw [h1] at h2; exact Option.some.inj h2
  subst hlay
  have hsz : sz1 = sz2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hsz
  have hlen : bs1.length = bs2.length := hp1.2.2.2.trans hp2.2.2.2.symm
  ihave ⟨Hsl, %hbs⟩ := alloc_slice_pts_combine (T := T) id1 off1 dq1 dq2 bs1 bs2 hlen $$ H1 H2
  isplitl [Hsl]
  · iexists id1, off1, lay1, sz1, al1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hm1
    iexact Hsl
  · ipureintro; exact hbs

theorem dst_place_pts_raw_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs1 bs2 : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} dst_place_pts_raw T env p dq1 bs1 ty -∗
      dst_place_pts_raw T env p dq2 bs2 ty -∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  ihave ⟨_, %hbs⟩ := dst_place_pts_raw_combine T env p dq1 dq2 bs1 bs2 ty $$ H1 H2
  ipureintro; exact hbs

theorem dst_place_pts_raw_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} dst_place_pts_raw T env p dq bs ty ==∗
      dst_place_pts_raw T env p .discard bs ty := by
  unfold dst_place_pts_raw
  iintro ⟨%id, %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
  imod alloc_slice_pts_persist (T := T) id off dq bs $$ Hsl with Hsl'
  imodintro
  iexists id, off, lay, sz, al
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iexact Hsl'

/-- Convert `dst_place_pts_raw` on a sized type (`p.ptr.metadata = none`, `ty.layout? T = some (.Sized sz al)`)
to `place_pts_raw` and back. -/
theorem dst_place_pts_raw_iff_place_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = none) (hlay : ty.layout? T = some (.Sized sz al)) :
    dst_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF} place_pts_raw T env p dq bs ty := by
  isplit
  · unfold dst_place_pts_raw
    iintro ⟨%id, %off, %lay, %sz', %al', %hp, #Hm, Hsl⟩
    have h1 := hp.1; rw [hlay] at h1
    have hlay_eq : lay = .Sized sz al := (Option.some.inj h1).symm
    subst hlay_eq
    have h2 := hp.2.1
    rw [hmeta] at h2
    have hsz_eq : sz' = sz := (Specr.ITree.ret.inj h2).symm
    iapply (place_pts_raw_iff_meta T env p dq bs ty).mpr
    iexists id, off, sz', al
    isplitr; · ipureintro; exact ⟨by rw [hsz_eq]; exact hlay, hp.2.2.2⟩
    isplitr
    · iapply (dst_place_meta_to_sized T env p ty id off sz al hlay); iexact Hm
    · iexact Hsl
  · iintro H
    icases (place_pts_raw_iff_meta T env p dq bs ty).mp $$ H with ⟨%id, %off, %sz', %al', %hp, #Hm, Hsl⟩
    have hlay_eq : LayoutStrategy.Sized sz' al' = LayoutStrategy.Sized sz al :=
      Option.some.inj (hp.1.symm.trans hlay)
    have hsz_eq : sz' = sz := (LayoutStrategy.Sized.inj hlay_eq).1
    have hal_eq : al' = al := (LayoutStrategy.Sized.inj hlay_eq).2
    unfold dst_place_pts_raw
    iexists id, off, (.Sized sz al), sz, al
    isplitr; · ipureintro; exact ⟨hlay, by rw [hmeta]; rfl, by rw [hmeta]; rfl, by rw [← hsz_eq]; exact hp.2⟩
    isplitr
    · iapply (sized_place_meta_to_dst T env p ty id off hmeta); iexact Hm
    · iexact Hsl

/-- Convert `dst_place_pts_raw` on `.TraitObject traitName` (together with `concreteTy` decode + validity)
into `trait_object_pts`. -/
theorem dst_place_pts_raw_to_trait_object_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (traitName : TraitName) (vtName : VTableName) (vtPtr : ThinPointer (BasicProvenance Unit))
    (vtable : VTable) (concreteTy : Ty) (sz : Size) (al : Align)
    (v : Value (BasicProvenance Unit))
    (hmeta : p.ptr.metadata = some (.VTablePointer vtPtr))
    (hvt_ptr : env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : env.prog.vtables.get vtName = some vtable)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (hlay : concreteTy.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz)
    (hal : vtable.align = al)
    (hdec : OptionT.run (concreteTy.decode T bs) = ITree.ret (some v)) :
    ⊢@{IProp GF}
      dst_place_pts_raw T env p dq bs (.TraitObject traitName) -∗
      val_valid T env v concreteTy -∗
      trait_object_pts T env p dq vtName concreteTy v := by
  unfold dst_place_pts_raw
  iintro ⟨%id, %off, %lay, %sz', %al', ⟨%hlay_to, %hcsz, %hcal, %hlen⟩, #Hm, Hsl⟩ Hv
  have hlay_eq : lay = .TraitObject traitName := by cases hlay_to; rfl
  subst hlay_eq
  have hvtl : env.vtableLookup vtPtr = .ret vtable := vtableLookup_of_vtableFromPtr env vtPtr vtable hfrom
  have hsz_eq : sz' = vtable.size := by
    rw [hmeta] at hcsz; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at hcsz
    rw [hvtl] at hcsz; cases hcsz; rfl
  have hal_eq : al' = vtable.align := by
    rw [hmeta] at hcal; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at hcal
    rw [hvtl] at hcal; cases hcal; rfl
  subst hsz_eq hal_eq
  rw [hsz] at hlen
  let p_thin : Place (BasicProvenance Unit) := { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned }
  iapply (place_pts_to_trait_object_pts (GF := GF) T env p dq vtName concreteTy v vtPtr vtable sz al
    hmeta hvt_ptr hvt hfrom hlay hsz hal)
  iapply (place_pts_of_decode T env p_thin dq v bs concreteTy hdec) $$ [Hsl] Hv
  iapply (place_pts_raw_iff_meta T env p_thin dq bs concreteTy).mpr
  iexists id, off, sz, al
  isplitr; · ipureintro; exact ⟨hlay, hlen⟩
  isplitr
  · unfold dst_place_meta place_meta
    icases Hm with ⟨%kind, %ba, %asz, %aal, %lay0, %sz0, %al0, %hp0, #Hi⟩
    have h0 := hp0.2.2.2.1; cases h0
    have h0sz := hp0.2.2.2.2.2.1
    rw [hmeta] at h0sz; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at h0sz
    rw [hvtl] at h0sz; cases h0sz
    have h0al := hp0.2.2.2.2.2.2.1
    rw [hmeta] at h0al; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at h0al
    rw [hvtl] at h0al; cases h0al
    rw [hsz, hal] at hp0
    iexists kind, ba, asz, aal, sz, al
    isplitr
    · ipureintro
      refine ⟨hp0.1, hp0.2.1, hp0.2.2.1, hlay, Ty.layout_eq_ret_of_layout? T concreteTy (.Sized sz al) hlay, hp0.2.2.2.2.2.2.2⟩
    · iexact Hi
  · iexact Hsl

/-! ### Unsized Tuple Points-To (`dst_tuple_pts_raw`, `dst_tuple_pts`) -/

/-- Interval list for an unsized tuple: sized head field intervals plus the unsized tail interval. -/
def dstTupleIntervals (T : Type) [Target T] (head : TupleHeadLayout)
    (tailSize : Size) (tailAlign : Align) (sized_fields : List (Offset × Ty)) : List (Offset × Size) :=
  tupleFieldIntervals T sized_fields ++ [(head.tailOffset tailAlign, tailSize)]

/-- Padding gap intervals of an unsized tuple inside `[0, totalSize)`. -/
def dstTuplePaddingGaps (T : Type) [Target T] (head : TupleHeadLayout)
    (tailSize : Size) (tailAlign : Align) (sized_fields : List (Offset × Ty)) : List (Offset × Size) :=
  complementGaps (head.fullSizeAndAlign tailSize tailAlign).1
    (dstTupleIntervals T head tailSize tailAlign sized_fields)

private theorem dstTupleIntervals_wf_props (T : Type) [Target T] (prog : Program)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (tailSize : Size) (tailAlign : Align)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T prog) :
    (∀ iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
      iv.1.raw + iv.2.raw ≤ (head.fullSizeAndAlign tailSize tailAlign).1.raw) ∧
    (dstTupleIntervals T head tailSize tailAlign sized_fields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
  obtain ⟨hf_wf, hpw, _, _⟩ := Ty.wf_tuple_some T prog sized_fields head unsizedTy hwf
  have hle_end : head.«end».raw ≤ (head.tailOffset tailAlign).raw :=
    TupleHeadLayout.head_end_le_tailOffset head tailAlign
  have hle_tot : (head.tailOffset tailAlign).raw + tailSize.raw ≤
      (head.fullSizeAndAlign tailSize tailAlign).1.raw :=
    TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
  refine ⟨?_, ?_⟩
  · intro iv hiv
    unfold dstTupleIntervals at hiv
    simp only [List.mem_append, List.mem_singleton] at hiv
    rcases hiv with hiv_f | rfl
    · simp only [tupleFieldIntervals, List.mem_map] at hiv_f
      rcases hiv_f with ⟨⟨o, fty⟩, hf_mem, rfl⟩
      obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
      rw [hlay]; dsimp only at hbound ⊢; omega
    · exact hle_tot
  · unfold dstTupleIntervals
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · unfold tupleFieldIntervals
      rw [List.pairwise_map]
      refine hpw.imp ?_
      intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
      dsimp only at h1 h2 hor ⊢
      rw [h1, h2]; exact hor
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [tupleFieldIntervals, List.mem_map] at ha
      rcases ha with ⟨⟨o, fty⟩, hf_mem, rfl⟩
      obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
      rw [hlay]; dsimp only at hbound ⊢
      exact Or.inl (by omega)

/-- Raw points-to predicate for an unsized tuple place `.Tuple sized_fields head (some unsizedTy)`. -/
def dst_tuple_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty) : IProp GF :=
  dst_place_pts_raw T env p dq bs (.Tuple sized_fields head (some unsizedTy))

instance dst_tuple_pts_raw_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty) :
    Timeless (PROP := IProp GF) (dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy) := by
  unfold dst_tuple_pts_raw; infer_instance

instance dst_tuple_pts_raw_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty) :
    Persistent (PROP := IProp GF) (dst_tuple_pts_raw T env p .discard bs sized_fields head unsizedTy) := by
  unfold dst_tuple_pts_raw; infer_instance

private theorem dst_tuple_field_intervals_to_place_pts_raw {T : Type} [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty)
    (bs : List ByteVal)
    (l1 : List (Offset × Ty))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bs.length)
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) -∗
      ([∗list] f ∈ l1,
        ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) := by
  induction l1 with
  | nil =>
    iintro _ _
    unfold tupleFieldIntervals
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hfl, hbd⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have hlen_f : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
      subsliceBytes_length bs foff.bytesNat fsz.bytesNat (by simpa [Size.bytesNat] using hbd)
    have hih := ih (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]
    · iexists fsz, fal
      isplitr; · ipureintro; exact hfl
      iapply (place_pts_raw_iff_meta T env (placeOffset p foff) dq _ fty).mpr
      iexists id, ⟨off.bytesNat + foff.bytesNat⟩, fsz, fal
      isplitr; · ipureintro; exact ⟨hfl, hlen_f⟩
      isplitr
      · iapply (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
          (by simpa [placeOffset_addr] using hal_f))
        iexact Hm
      · iexact H0
    · iapply hih $$ Hm Hrest

private theorem dst_tuple_place_pts_raw_to_intervals {T : Type} [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty)
    (l1 : List (Offset × Ty)) (bss : List (List ByteVal))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al))
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hlen : bss.length = l1.length) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] f; bs_f ∈ l1; bss, place_pts_raw T env (placeOffset p f.1) dq bs_f f.2) -∗
      ⌜∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
        l1[k]? = some f → bss[k]? = some bs_f →
        f.2.layout? T = some (.Sized fsz fal) → bs_f.length = fsz.bytesNat⌝ ∗
      ([∗list] f; bs_f ∈ l1; bss,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) := by
  induction l1 generalizing bss with
  | nil =>
    cases bss with
    | nil =>
      iintro _ _
      isplitr
      · ipureintro; intro _ _ _ _ _ hk; simp at hk
      · iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases bss with
    | nil => simp at hlen
    | cons bs_f bs_rest =>
      rcases f with ⟨foff, fty⟩
      obtain ⟨fsz, fal, hfl⟩ := hflay (foff, fty) (by simp)
      have hal_f := hal (foff, fty) (by simp) fsz fal hfl
      have hih := ih bs_rest (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
        (fun g hg => hal g (List.mem_cons_of_mem _ hg)) (by simpa using hlen)
      iintro #Hm Hlist
      icases (BigSepL2.bigSepL2_cons).mp $$ Hlist with ⟨H0, Hrest⟩
      icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq bs_f fty).mp $$ H0 with
        ⟨%id_f, %off_f, %fsz', %fal', ⟨%hlay_f, %hlen_f⟩, #Hm_f, Hsl_f⟩
      rw [hfl] at hlay_f; cases hlay_f
      ihave #Hm_shift := (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
        (by simpa [placeOffset_addr] using hal_f)) $$ Hm
      ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
      obtain ⟨rfl, rfl⟩ := heq
      icases hih $$ Hm Hrest with ⟨%hspec_rest, Hsl_rest⟩
      isplitr [Hsl_f Hsl_rest]
      · ipureintro
        intro k g bs_g gsz gal hgk hbk hgl
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgk hbk
          subst hgk; subst hbk
          rw [hfl] at hgl; cases hgl; exact hlen_f
        | succ k' => exact hspec_rest k' g bs_g gsz gal hgk hbk hgl
      · iapply (BigSepL2.bigSepL2_cons).mpr
        isplitl [Hsl_f]; · iexact Hsl_f
        iexact Hsl_rest

private theorem dst_tuple_bs_to_intervals {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (tailSize : Size) (tailAlign : Align)
    (bss : List (List ByteVal)) (tail_bs : List ByteVal)
    (hflay : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
    (hpw : sized_fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)))
    (hhead_end : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      f.1.raw + fsz.raw ≤ head.«end».raw)
    (hlen : bss.length = sized_fields.length)
    (hbss_len : ∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
      sized_fields[k]? = some f → bss[k]? = some bs_f →
      f.2.layout? T = some (.Sized fsz fal) → bs_f.length = fsz.bytesNat)
    (htail_len : tail_bs.length = tailSize.bytesNat) :
    ∃ f_iv : Offset × Size → List ByteVal,
      (∀ iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields, (f_iv iv).length = iv.2.raw) ∧
      (([∗list] f; bs_f ∈ sized_fields; bss,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + (head.tailOffset tailAlign).bytesNat⟩ dq tail_bs ⊢@{IProp GF}
        ([∗list] iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))) := by
  let pairs := sized_fields.zip bss
  let toff := head.tailOffset tailAlign
  have hle_end : head.«end».raw ≤ toff.raw := TupleHeadLayout.head_end_le_tailOffset head tailAlign
  let f_iv : Offset × Size → List ByteVal := fun iv =>
    if iv.2.raw == 0 then []
    else if iv.1.raw == toff.raw && iv.2.raw == tailSize.raw then tail_bs
    else match pairs.find? (fun p => p.1.1.raw == iv.1.raw &&
      match p.1.2.layout? T with | some (.Sized sz _) => sz.raw == iv.2.raw | _ => false) with
      | some p => p.2
      | none => List.replicate iv.2.raw .Uninit
  have hf_match : ∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
      sized_fields[k]? = some f → bss[k]? = some bs_f →
      f.2.layout? T = some (.Sized fsz fal) → f_iv (f.1, fsz) = bs_f := by
    intro k f bs_f fsz fal hfk hbk hlay
    dsimp only [f_iv]
    by_cases hz : fsz.raw = 0
    · have hbeq : (fsz.raw == 0) = true := beq_iff_eq.mpr hz
      simp only [hbeq, ↓reduceIte]
      have hbs0 := hbss_len k f bs_f fsz fal hfk hbk hlay
      simp only [Size.bytesNat, hz] at hbs0
      exact (List.length_eq_zero_iff.mp hbs0).symm
    · have hbeq : (fsz.raw == 0) = false := beq_false_of_ne hz
      have hbound := hhead_end f (List.mem_of_getElem? hfk) fsz fal hlay
      have hne_tail : f.1.raw ≠ toff.raw := by omega
      have hcond_tail : (f.1.raw == toff.raw && fsz.raw == tailSize.raw) = false := by
        simp [beq_false_of_ne hne_tail]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hcond_tail]
      have hmem : (f, bs_f) ∈ pairs := by
        have hp : (sized_fields.zip bss)[k]? = some (f, bs_f) :=
          List.getElem?_zip_eq_some.mpr ⟨hfk, hbk⟩
        exact List.mem_of_getElem? hp
      have hpred : (f.1.raw == f.1.raw &&
          match f.2.layout? T with | some (.Sized sz _) => sz.raw == fsz.raw | _ => false) = true := by
        simp [hlay]
      cases hfind : pairs.find? (fun p => p.1.1.raw == f.1.raw &&
          match p.1.2.layout? T with | some (.Sized sz _) => sz.raw == fsz.raw | _ => false) with
      | none => exact absurd hpred (List.find?_eq_none.mp hfind (f, bs_f) hmem)
      | some q =>
        rcases q with ⟨g, bs_g⟩
        have hq_mem := List.mem_of_find?_eq_some hfind
        have hq_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hq_pred
        have hg_mem := (List.of_mem_zip hq_mem).1
        obtain ⟨k', hk'1, hget_zip⟩ := List.mem_iff_getElem.mp hq_mem
        have hzip_k' : pairs[k']? = some (g, bs_g) := List.getElem?_eq_some_iff.mpr ⟨hk'1, hget_zip⟩
        have hg_k' : sized_fields[k']? = some g := (List.getElem?_zip_eq_some.mp hzip_k').1
        have hbs_k' : bss[k']? = some bs_g := (List.getElem?_zip_eq_some.mp hzip_k').2
        obtain ⟨gsz, gal, hgl⟩ := hflay g hg_mem
        rw [hgl] at hq_pred
        have hgsz : gsz.raw = fsz.raw := beq_iff_eq.mp hq_pred.2
        have hg_off : g.1.raw = f.1.raw := hq_pred.1
        have hk_eq : k' = k := by
          apply Classical.byContradiction
          intro hne
          have hk'_sf : k' < sized_fields.length := (List.getElem?_eq_some_iff.mp hg_k').1
          have hk_sf : k < sized_fields.length := (List.getElem?_eq_some_iff.mp hfk).1
          have hgk_val : sized_fields[k']'hk'_sf = g := (List.getElem?_eq_some_iff.mp hg_k').2
          have hfk_val : sized_fields[k]'hk_sf = f := (List.getElem?_eq_some_iff.mp hfk).2
          rcases Nat.lt_trichotomy k' k with hlt | h_eq | hgt
          · have hrel := List.pairwise_iff_getElem.mp hpw k' k hk'_sf hk_sf hlt
            rw [hgk_val, hfk_val] at hrel
            obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hrel
            rw [hgl] at ha; cases ha; rw [hlay] at hb; cases hb; omega
          · exact hne h_eq
          · have hrel := List.pairwise_iff_getElem.mp hpw k k' hk_sf hk'_sf hgt
            rw [hfk_val, hgk_val] at hrel
            obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hrel
            rw [hlay] at ha; cases ha; rw [hgl] at hb; cases hb; omega
        subst hk_eq
        rcases Option.some.inj (hg_k'.symm.trans hfk) with rfl
        rcases Option.some.inj (hbs_k'.symm.trans hbk) with rfl
        rfl
  have hf_tail : f_iv (toff, tailSize) = tail_bs := by
    dsimp only [f_iv]
    by_cases hz : tailSize.raw = 0
    · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
      exact (List.length_eq_zero_iff.mp (by simpa [Size.bytesNat, hz] using htail_len)).symm
    · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
  refine ⟨f_iv, ?_, ?_⟩
  · intro iv hiv
    unfold dstTupleIntervals at hiv
    simp only [List.mem_append, List.mem_singleton] at hiv
    rcases hiv with hiv_f | rfl
    · simp only [tupleFieldIntervals, List.mem_map] at hiv_f
      rcases hiv_f with ⟨f, hf_mem, rfl⟩
      obtain ⟨k, hk, hget_f⟩ := List.mem_iff_getElem.mp hf_mem
      have hfk : sized_fields[k]? = some f := List.getElem?_eq_some_iff.mpr ⟨hk, hget_f⟩
      have hk_b : k < bss.length := by rw [hlen]; exact hk
      have hbk : bss[k]? = some (bss[k]'hk_b) := List.getElem?_eq_some_iff.mpr ⟨hk_b, rfl⟩
      obtain ⟨fsz, fal, hlay⟩ := hflay f hf_mem
      rw [hlay, hf_match k f (bss[k]'hk_b) fsz fal hfk hbk hlay]
      exact hbss_len k f (bss[k]'hk_b) fsz fal hfk hbk hlay
    · rw [hf_tail]; exact htail_len
  · have hstep : ∀ (l1 : List (Offset × Ty)) (l2 : List (List ByteVal)),
        l2.length = l1.length →
        (∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
          l1[k]? = some f → l2[k]? = some bs_f →
          f.2.layout? T = some (.Sized fsz fal) → f_iv (f.1, fsz) = bs_f) →
        (∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
        (([∗list] f; bs_f ∈ l1; l2,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) ⊢@{IProp GF}
          ([∗list] iv ∈ tupleFieldIntervals T l1,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))) := by
      intro l1 l2 hlen_l hmatch_l hflay_l
      induction l1 generalizing l2 with
      | nil =>
        cases l2 with
        | nil =>
          unfold tupleFieldIntervals; simp only [List.map_nil]
          iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        | cons _ _ => simp at hlen_l
      | cons g gs ihg =>
        cases l2 with
        | nil => simp at hlen_l
        | cons b bs =>
          obtain ⟨gsz, gal, hgl⟩ := hflay_l g (by simp)
          have h0 := hmatch_l 0 g b gsz gal rfl rfl hgl
          have hih := ihg bs (by simpa using hlen_l)
            (fun k f bs_f fsz fal h1 h2 h3 => hmatch_l (k + 1) f bs_f fsz fal h1 h2 h3)
            (fun f hf => hflay_l f (List.mem_cons_of_mem _ hf))
          have hmap : tupleFieldIntervals T (g :: gs) =
              (g.1, gsz) :: tupleFieldIntervals T gs := by
            simp only [tupleFieldIntervals, List.map_cons, hgl]
          rw [hmap]
          iintro H
          icases (BigSepL2.bigSepL2_cons).mp $$ H with ⟨H0, Hrest⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [H0]
          · rw [h0]; iexact H0
          · iapply hih $$ Hrest
    iintro ⟨Hfields, Htail⟩
    unfold dstTupleIntervals
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    isplitl [Hfields]
    · iapply (hstep sized_fields bss hlen hf_match hflay) $$ Hfields
    · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      rw [hf_tail]; iexact Htail

private theorem dst_tuple_place_pts_raw_subslice_to_intervals {T : Type} [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (bs : List ByteVal)
    (l1 : List (Offset × Ty))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bs.length)
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] f ∈ l1,
        ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) -∗
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := by
  induction l1 with
  | nil =>
    iintro _ _
    simp only [tupleFieldIntervals, List.map_nil]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hfl, _⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have hih := ih (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨⟨%fsz', %fal', %hfl', H0⟩, Hrest⟩
    rw [hfl] at hfl'; cases hfl'
    icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq _ fty).mp $$ H0 with
      ⟨%id_f, %off_f, %fsz'', %fal'', ⟨%hlay_f, _⟩, #Hm_f, Hsl_f⟩
    rw [hfl] at hlay_f; cases hlay_f
    ihave #Hm_shift := (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
      (by simpa [placeOffset_addr] using hal_f)) $$ Hm
    ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
    obtain ⟨rfl, rfl⟩ := heq
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl_f]; · iexact Hsl_f
    iapply hih $$ Hm Hrest

private theorem dst_tuple_computeSize_from_tail {M : Type} [Memory M]
    (env : GlobalEnv M) (head : TupleHeadLayout) (tailLay : LayoutStrategy)
    (metaOpt : Option (PointerMeta (Memory.Provenance M)))
    (tailSize : Size) (tailAlign : Align)
    (hmeta : ∃ metaVal, metaOpt = some metaVal)
    (hts : env.computeSize tailLay metaOpt = .ret tailSize)
    (hta : env.computeAlign tailLay metaOpt = .ret tailAlign) :
    env.computeSize (.Tuple head tailLay) metaOpt = .ret (head.fullSizeAndAlign tailSize tailAlign).1 ∧
    env.computeAlign (.Tuple head tailLay) metaOpt = .ret (head.fullSizeAndAlign tailSize tailAlign).2 := by
  rcases hmeta with ⟨metaVal, rfl⟩
  unfold GlobalEnv.computeSize at hts
  unfold GlobalEnv.computeAlign at hta
  cases hc : tailLay.computeSizeAndAlign (some metaVal) env.vtableLookup with
  | ret p =>
    rw [hc] at hts hta
    have h1 : p.1 = tailSize := Specr.ITree.ret.inj hts
    have h2 : p.2 = tailAlign := Specr.ITree.ret.inj hta
    rcases p with ⟨s, a⟩; dsimp only at h1 h2; subst h1 h2
    constructor <;>
      (first | unfold GlobalEnv.computeSize | unfold GlobalEnv.computeAlign) <;>
      (unfold LayoutStrategy.computeSizeAndAlign; rw [hc]; rfl)
  | vis q k =>
    rw [hc] at hts
    simp only [Bind.bind, Specr.ITree.bind] at hts
    cases hts

private theorem dst_tuple_tail_csa_of_tuple {M : Type} [Memory M]
    (env : GlobalEnv M) (head : TupleHeadLayout) (u_lay : LayoutStrategy)
    (metaOpt : Option (PointerMeta (Memory.Provenance M))) (totSz : Size)
    (hcsz : env.computeSize (.Tuple head u_lay) metaOpt = .ret totSz) :
    ∃ metaVal tailSize tailAlign,
      metaOpt = some metaVal ∧
      u_lay.computeSizeAndAlign (some metaVal) env.vtableLookup = .ret (tailSize, tailAlign) ∧
      totSz = (head.fullSizeAndAlign tailSize tailAlign).1 := by
  cases metaOpt with
  | none =>
    unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign specPanic at hcsz
    cases hcsz
  | some metaVal =>
    unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at hcsz
    dsimp only at hcsz
    cases hc : u_lay.computeSizeAndAlign (some metaVal) env.vtableLookup with
    | ret p =>
      rw [hc] at hcsz
      have h1 : (head.fullSizeAndAlign p.1 p.2).1 = totSz := Specr.ITree.ret.inj hcsz
      exact ⟨metaVal, p.1, p.2, rfl, hc, h1.symm⟩
    | vis q k =>
      rw [hc] at hcsz
      simp only [Bind.bind, Specr.ITree.bind] at hcsz
      cases hcsz

/-- Full-split decomposition of an unsized tuple place `dst_tuple_pts_raw` into:
- `dst_place_meta` for the tuple place,
- `place_pts_raw` for each sized field in `sized_fields`,
- padding gaps `dstTuplePaddingGaps`, and
- `dst_place_pts_raw` for the unsized tail at `dstTailPlace p (head.tailOffset tailAlign)`. -/
theorem dst_tuple_pts_raw_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true) :
    dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy ⊣⊢@{IProp GF}
      ∃ id off tailLay tailSize tailAlign,
        ⌜unsizedTy.layout? T = some tailLay ∧
          env.computeSize tailLay p.ptr.metadata = .ret tailSize ∧
          env.computeAlign tailLay p.ptr.metadata = .ret tailAlign ∧
          bs.length = (head.fullSizeAndAlign tailSize tailAlign).1.bytesNat⌝ ∗
        dst_place_meta T env p (.Tuple sized_fields head (some unsizedTy)) id off ∗
        ([∗list] f ∈ sized_fields,
          ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
            place_pts_raw T env (placeOffset p f.1) dq
              (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
        dst_place_pts_raw T env (dstTailPlace p (head.tailOffset tailAlign)) dq
          (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) unsizedTy := by
  let tupTy := Ty.Tuple sized_fields head (some unsizedTy)
  obtain ⟨hf_wf, _, _, ⟨u_lay, hu_lay_opt, hu_unsized⟩⟩ :=
    Ty.wf_tuple_some T env.prog sized_fields head unsizedTy hwf
  have hlay_tup : tupTy.layout? T = some (.Tuple head u_lay) := by
    unfold tupTy Ty.layout?
    rw [hu_lay_opt]
  isplit
  · iintro Hraw
    icases (show dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy ⊢@{IProp GF}
        ∃ id off lay size align,
          ⌜tupTy.layout? T = some lay ∧
            env.computeSize lay p.ptr.metadata = .ret size ∧
            env.computeAlign lay p.ptr.metadata = .ret align ∧
            bs.length = size.bytesNat⌝ ∗
          dst_place_meta T env p tupTy id off ∗
          alloc_slice_pts (T := T) id off dq bs from by
        unfold dst_tuple_pts_raw dst_place_pts_raw; exact .rfl) $$ Hraw with
      ⟨%id, %off, %lay, %totSz, %totAl, ⟨%hlay', %hcsz, %hcal, %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_tup] at hlay'; cases hlay'
    obtain ⟨metaVal, tailSize, tailAlign, hmeta_eq, hcsa, htot_eq⟩ :=
      dst_tuple_tail_csa_of_tuple env head u_lay p.ptr.metadata totSz hcsz
    subst htot_eq
    have hts_eq : env.computeSize u_lay p.ptr.metadata = .ret tailSize := by
      unfold GlobalEnv.computeSize; rw [hmeta_eq, hcsa]; rfl
    have hta_eq : env.computeAlign u_lay p.ptr.metadata = .ret tailAlign := by
      unfold GlobalEnv.computeAlign; rw [hmeta_eq, hcsa]; rfl
    have hal_tail := htail_aligned u_lay tailSize tailAlign hu_lay_opt hts_eq hta_eq
    obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props T env.prog sized_fields head unsizedTy
      tailSize tailAlign hwf
    icases (alloc_slice_pts_split_intervals (T := T) id off dq
        (head.fullSizeAndAlign tailSize tailAlign).1
        (dstTupleIntervals T head tailSize tailAlign sized_fields) bs hiv_b hiv_pw hlen_bs).mp $$ Hsl with
      ⟨Hivs, Hgaps⟩
    icases (show ([∗list] iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
        ([∗list] iv ∈ tupleFieldIntervals T sized_fields ++ [(head.tailOffset tailAlign, tailSize)],
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) from by
        unfold dstTupleIntervals; exact .rfl) $$ Hivs with Hivs'
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hivs' with ⟨Hfields_iv, Htail_iv⟩
    icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ Htail_iv with Htail_sl
    have hflay_bound : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧
        f.1.raw + sz.raw ≤ bs.length := by
      intro f hf
      obtain ⟨_, sz, al, hfl, hbd⟩ := hf_wf f hf
      have h1 := TupleHeadLayout.head_end_le_tailOffset head tailAlign
      have h2 := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      exact ⟨sz, al, hfl, by rw [hlen_bs]; simp only [Size.bytesNat]; omega⟩
    ihave Hfields_raw := dst_tuple_field_intervals_to_place_pts_raw env p dq id off tupTy bs sized_fields
      hflay_bound haligned $$ Hm Hfields_iv
    let toff := head.tailOffset tailAlign
    have htail_bd : toff.bytesNat + tailSize.bytesNat ≤ bs.length := by
      rw [hlen_bs]
      have hle := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      simpa [Size.bytesNat] using hle
    have htail_len : (subsliceBytes bs toff.bytesNat tailSize.bytesNat).length = tailSize.bytesNat :=
      subsliceBytes_length bs toff.bytesNat tailSize.bytesNat htail_bd
    iexists id, off, u_lay, tailSize, tailAlign
    isplitr
    · ipureintro; exact ⟨hu_lay_opt, hts_eq, hta_eq, hlen_bs⟩
    isplitr; · iexact Hm
    isplitl [Hfields_raw]; · iexact Hfields_raw
    isplitl [Hgaps]; · unfold dstTuplePaddingGaps; iexact Hgaps
    · unfold dst_place_pts_raw
      iexists id, ⟨off.bytesNat + toff.bytesNat⟩, u_lay, tailSize, tailAlign
      isplitr
      · ipureintro; exact ⟨hu_lay_opt, by simpa [dstTailPlace_metadata] using hts_eq,
          by simpa [dstTailPlace_metadata] using hta_eq, htail_len⟩
      isplitr
      · iapply (dst_place_meta_shift_tail T env p sized_fields head unsizedTy id off u_lay tailSize tailAlign
          hu_lay_opt hts_eq hta_eq hal_tail)
        iexact Hm
      · exact (by iexact Htail_sl)
  · iintro ⟨%id, %off, %tailLay, %tailSize, %tailAlign,
      ⟨%htlay, %hts, %hta, %hlen_bs⟩, #Hm, Hfields, Hgaps, Htail⟩
    have hflay_bound : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧
        f.1.raw + sz.raw ≤ bs.length := by
      intro f hf
      obtain ⟨_, sz, al, hfl, hbd⟩ := hf_wf f hf
      have h1 := TupleHeadLayout.head_end_le_tailOffset head tailAlign
      have h2 := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      exact ⟨sz, al, hfl, by rw [hlen_bs]; simp only [Size.bytesNat]; omega⟩
    ihave Hsl_fields := dst_tuple_place_pts_raw_subslice_to_intervals env p dq id off tupTy bs
      sized_fields hflay_bound haligned $$ Hm Hfields
    icases (show dst_place_pts_raw T env (dstTailPlace p (head.tailOffset tailAlign)) dq
          (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) unsizedTy ⊢@{IProp GF}
        ∃ id_t off_t lay_t sz_t al_t,
          ⌜unsizedTy.layout? T = some lay_t ∧
            env.computeSize lay_t (dstTailPlace p (head.tailOffset tailAlign)).ptr.metadata = .ret sz_t ∧
            env.computeAlign lay_t (dstTailPlace p (head.tailOffset tailAlign)).ptr.metadata = .ret al_t ∧
            (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat).length = sz_t.bytesNat⌝ ∗
          dst_place_meta T env (dstTailPlace p (head.tailOffset tailAlign)) unsizedTy id_t off_t ∗
          alloc_slice_pts (T := T) id_t off_t dq
            (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) from by
        unfold dst_place_pts_raw; exact .rfl) $$ Htail with
      ⟨%id_t, %off_t, %lay_t, %sz_t, %al_t, ⟨%hlay_t, %hcsz_t, _, %htail_len⟩, #Hm_t, Hsl_t⟩
    have hal_tail := htail_aligned tailLay tailSize tailAlign htlay hts hta
    ihave #Hm_shift_t := (dst_place_meta_shift_tail T env p sized_fields head unsizedTy id off
      tailLay tailSize tailAlign htlay hts hta hal_tail) $$ Hm
    ihave %heq_t := dst_place_meta_agree T env (dstTailPlace p (head.tailOffset tailAlign)) unsizedTy
      id_t id off_t ⟨off.bytesNat + (head.tailOffset tailAlign).bytesNat⟩ $$ Hm_t Hm_shift_t
    obtain ⟨hid_eq, hoff_eq⟩ := heq_t
    ihave Hsl_t' := (show alloc_slice_pts (T := T) id_t off_t dq
          (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) ⊢@{IProp GF}
        alloc_slice_pts (T := T) id ⟨off.bytesNat + (head.tailOffset tailAlign).bytesNat⟩ dq
          (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) from by
        rw [hid_eq, hoff_eq]) $$ Hsl_t
    obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props T env.prog sized_fields head unsizedTy
      tailSize tailAlign hwf
    let totalSize := (head.fullSizeAndAlign tailSize tailAlign).1
    let totalAlign := (head.fullSizeAndAlign tailSize tailAlign).2
    let f_sub : Offset × Size → List ByteVal := fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat
    have hfiv_len : ∀ iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
        (f_sub iv).length = iv.2.raw := by
      intro iv hiv
      have hb := hiv_b iv hiv
      exact subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (by rw [hlen_bs]; simpa [Size.bytesNat] using hb)
    have hgap_len : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
        (f_sub g).length = g.2.raw := by
      intro g hg
      have hb := (complementGaps_mem_bounded totalSize
        (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw g hg).1
      exact subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (by rw [hlen_bs]; simpa [Size.bytesNat] using hb)
    ihave Hivs := (show ([∗list] iv ∈ tupleFieldIntervals T sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_sub iv)) ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + (head.tailOffset tailAlign).bytesNat⟩ dq
          (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) ⊢@{IProp GF}
        [∗list] iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_sub iv) from by
      iintro ⟨Hf, Ht⟩
      unfold dstTupleIntervals
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
      isplitl [Hf]; · iexact Hf
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      iexact Ht) $$ [Hsl_fields Hsl_t']
    · isplitl [Hsl_fields]; · iexact Hsl_fields
      iexact Hsl_t'
    icases (alloc_slice_pts_recombine_intervals (T := T) id off dq totalSize
        (dstTupleIntervals T head tailSize tailAlign sized_fields) f_sub f_sub
        hiv_b hiv_pw hfiv_len hgap_len) $$ [Hivs Hgaps] with
      ⟨%full_bs, ⟨%hfull_len, %hsub_iv, %hsub_gap⟩, Hfull_sl⟩
    · isplitl [Hivs]; · iexact Hivs
      unfold dstTuplePaddingGaps; iexact Hgaps
    have hfull_eq : full_bs = bs := by
      refine List.ext_getElem (by dsimp only [totalSize, Size.bytesNat] at hfull_len hlen_bs; omega) fun k hk1 hk2 => ?_
      have hk_lt : k < totalSize.raw := by omega
      rcases complementGaps_cover totalSize
          (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw k hk_lt with
        ⟨iv, hiv, h1, h2⟩ | ⟨g, hg, h1, h2⟩
      · have hsub : subsliceBytes full_bs iv.1.bytesNat iv.2.bytesNat =
            subsliceBytes bs iv.1.bytesNat iv.2.bytesNat := hsub_iv iv hiv
        have hlen_iv : (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length = iv.2.raw := hfiv_len iv hiv
        have hidx1 : k - iv.1.bytesNat < (subsliceBytes full_bs iv.1.bytesNat iv.2.bytesNat).length := by
          rw [hsub, hlen_iv]; simp only [Size.bytesNat] at h1 h2 ⊢; omega
        have hidx2 : k - iv.1.bytesNat < (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length := by
          rw [hlen_iv]; simp only [Size.bytesNat] at h1 h2 ⊢; omega
        have hl := subsliceBytes_getElem full_bs iv.1.bytesNat iv.2.bytesNat (k - iv.1.bytesNat) hidx1
        have hr := subsliceBytes_getElem bs iv.1.bytesNat iv.2.bytesNat (k - iv.1.bytesNat) hidx2
        have hsum : iv.1.bytesNat + (k - iv.1.bytesNat) = k := by
          change iv.1.raw + (k - iv.1.raw) = k; omega
        have hl' : (subsliceBytes full_bs iv.1.bytesNat iv.2.bytesNat)[k - iv.1.bytesNat] = full_bs[k] := by
          rw [hl]; congr 1
        have hr' : (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)[k - iv.1.bytesNat] = bs[k] := by
          rw [hr]; congr 1
        have helem : (subsliceBytes full_bs iv.1.bytesNat iv.2.bytesNat)[k - iv.1.bytesNat] =
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)[k - iv.1.bytesNat] := by
          simp only [hsub]
        exact hl'.symm.trans (helem.trans hr')
      · have hsub : subsliceBytes full_bs g.1.bytesNat g.2.bytesNat =
            subsliceBytes bs g.1.bytesNat g.2.bytesNat := hsub_gap g hg
        have hlen_g : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.raw := hgap_len g hg
        have hidx1 : k - g.1.bytesNat < (subsliceBytes full_bs g.1.bytesNat g.2.bytesNat).length := by
          rw [hsub, hlen_g]; simp only [Size.bytesNat] at h1 h2 ⊢; omega
        have hidx2 : k - g.1.bytesNat < (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length := by
          rw [hlen_g]; simp only [Size.bytesNat] at h1 h2 ⊢; omega
        have hl := subsliceBytes_getElem full_bs g.1.bytesNat g.2.bytesNat (k - g.1.bytesNat) hidx1
        have hr := subsliceBytes_getElem bs g.1.bytesNat g.2.bytesNat (k - g.1.bytesNat) hidx2
        have hsum : g.1.bytesNat + (k - g.1.bytesNat) = k := by
          change g.1.raw + (k - g.1.raw) = k; omega
        have hl' : (subsliceBytes full_bs g.1.bytesNat g.2.bytesNat)[k - g.1.bytesNat] = full_bs[k] := by
          rw [hl]; congr 1
        have hr' : (subsliceBytes bs g.1.bytesNat g.2.bytesNat)[k - g.1.bytesNat] = bs[k] := by
          rw [hr]; congr 1
        have helem : (subsliceBytes full_bs g.1.bytesNat g.2.bytesNat)[k - g.1.bytesNat] =
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)[k - g.1.bytesNat] := by
          simp only [hsub]
        exact hl'.symm.trans (helem.trans hr')
    subst hfull_eq
    have htl_eq : tailLay = u_lay := Option.some.inj (htlay.symm.trans hu_lay_opt)
    have htl_unsized : tailLay.isSized = false := by rw [htl_eq]; exact hu_unsized
    have hlay_tup' : tupTy.layout? T = some (.Tuple head tailLay) := by
      unfold tupTy Ty.layout?; rw [htlay]
    have hmeta_ex : ∃ metaVal, p.ptr.metadata = some metaVal := by
      cases hm : p.ptr.metadata with
      | none =>
        rw [hm] at hts
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign specPanic at hts
        cases tailLay <;> simp only [LayoutStrategy.isSized, Bind.bind, Specr.ITree.bind] at htl_unsized hts <;> first | exact absurd htl_unsized (by decide) | cases hts
      | some m => exact ⟨m, rfl⟩
    obtain ⟨hcsz_tup, hcal_tup⟩ := dst_tuple_computeSize_from_tail env head tailLay p.ptr.metadata
      tailSize tailAlign hmeta_ex hts hta
    unfold dst_tuple_pts_raw dst_place_pts_raw
    iexists id, off, (.Tuple head tailLay), totalSize, totalAlign
    isplitr; · ipureintro; exact ⟨hlay_tup', hcsz_tup, hcal_tup, hlen_bs⟩
    isplitr; · iexact Hm
    iexact Hfull_sl

/-- High-level points-to predicate for an unsized tuple place `.Tuple sized_fields head (some unsizedTy)`,
combining sized head field `place_pts`, padding gap slices, and an arbitrary tail predicate `TailPred`
evaluated at the aligned tail place `dstTailPlace p (head.tailOffset tailAlign)`. -/
def dst_tuple_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List (Value (BasicProvenance Unit)))
    (TailPred : Place (BasicProvenance Unit) → DFrac → IProp GF) : IProp GF :=
  iprop(∃ id off tailLay tailSize tailAlign,
    ⌜unsizedTy.layout? T = some tailLay ∧
      env.computeSize tailLay p.ptr.metadata = .ret tailSize ∧
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign ∧
      headVals.length = sized_fields.length⌝ ∗
    dst_place_meta T env p (.Tuple sized_fields head (some unsizedTy)) id off ∗
    ([∗list] f; v ∈ sized_fields; headVals, place_pts T env (placeOffset p f.1) dq v f.2) ∗
    ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
      ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
    TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq)

instance dst_tuple_pts_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List (Value (BasicProvenance Unit)))
    (TailPred : Place (BasicProvenance Unit) → DFrac → IProp GF)
    [∀ tp, Timeless (PROP := IProp GF) (TailPred tp dq)] :
    Timeless (PROP := IProp GF)
      (dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred) := by
  unfold dst_tuple_pts; infer_instance

instance dst_tuple_pts_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List (Value (BasicProvenance Unit)))
    (TailPred : Place (BasicProvenance Unit) → DFrac → IProp GF)
    [∀ tp, Persistent (PROP := IProp GF) (TailPred tp .discard)] :
    Persistent (PROP := IProp GF)
      (dst_tuple_pts T env p .discard sized_fields head unsizedTy headVals TailPred) := by
  unfold dst_tuple_pts; infer_instance

private theorem bigSepL2_place_pts_split {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (fields : List (Offset × Ty)) (vals : List (Value (BasicProvenance Unit))) :
    ([∗list] f; v ∈ fields; vals, place_pts T env (placeOffset p f.1) (.own (q1 + q2)) v f.2) ⊣⊢@{IProp GF}
      ([∗list] f; v ∈ fields; vals, place_pts T env (placeOffset p f.1) (.own q1) v f.2) ∗
      ([∗list] f; v ∈ fields; vals, place_pts T env (placeOffset p f.1) (.own q2) v f.2) := by
  induction fields generalizing vals with
  | nil =>
    cases vals with
    | nil =>
      isplit
      · iintro H
        isplitr
        · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
        · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
      · iintro ⟨H, _⟩
        iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ =>
      isplit
      · iintro H; icases (BigSepL2.bigSepL2_nil_inv_left) $$ H with %hf; cases hf
      · iintro ⟨H, _⟩; icases (BigSepL2.bigSepL2_nil_inv_left) $$ H with %hf; cases hf
  | cons f fs ih =>
    cases vals with
    | nil =>
      isplit
      · iintro H; icases (BigSepL2.bigSepL2_nil_inv_right) $$ H with %hf; cases hf
      · iintro ⟨H, _⟩; icases (BigSepL2.bigSepL2_nil_inv_right) $$ H with %hf; cases hf
    | cons v vs =>
      isplit
      · iintro H
        icases (BigSepL2.bigSepL2_cons).mp $$ H with ⟨H0, Hr⟩
        ihave ⟨H01, H02⟩ := (place_pts_split_iff (GF := GF) T env (placeOffset p f.1) q1 q2 v f.2).mp $$ H0
        ihave ⟨Hr1, Hr2⟩ := (ih vs).mp $$ Hr
        isplitl [H01 Hr1]
        · iapply (BigSepL2.bigSepL2_cons).mpr; isplitl [H01]; · iexact H01
          iexact Hr1
        · iapply (BigSepL2.bigSepL2_cons).mpr; isplitl [H02]; · iexact H02
          iexact Hr2
      · iintro ⟨H1, H2⟩
        icases (BigSepL2.bigSepL2_cons).mp $$ H1 with ⟨H01, Hr1⟩
        icases (BigSepL2.bigSepL2_cons).mp $$ H2 with ⟨H02, Hr2⟩
        ihave H0 := (place_pts_split_iff (GF := GF) T env (placeOffset p f.1) q1 q2 v f.2).mpr $$ [H01 H02]
        · isplitl [H01]; · iexact H01
          iexact H02
        ihave Hr := (ih vs).mpr $$ [Hr1 Hr2]
        · isplitl [Hr1]; · iexact Hr1
          iexact Hr2
        iapply (BigSepL2.bigSepL2_cons).mpr
        isplitl [H0]; · iexact H0
        iexact Hr

private theorem bigSepL_pad_split {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (q1 q2 : Qp) (gs : List (Offset × Size)) :
    ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own (q1 + q2)) pad_bs) ⊣⊢@{IProp GF}
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q1) pad_bs) ∗
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q2) pad_bs) := by
  induction gs with
  | nil =>
    isplit
    · iintro _; isplitr <;> iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr <;> itrivial
    · iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons g rest ih =>
    isplit
    · iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%pbs, %hlen, Hsl⟩, Hr⟩
      ihave ⟨H1, H2⟩ := (alloc_slice_pts_split (T := T) (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩ q1 q2 pbs).mp $$ Hsl
      ihave ⟨Hr1, Hr2⟩ := ih.mp $$ Hr
      isplitl [H1 Hr1]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H1]
        · iexists pbs; isplitr; · ipureintro; exact hlen
          iexact H1
        · iexact Hr1
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H2]
        · iexists pbs; isplitr; · ipureintro; exact hlen
          iexact H2
        · iexact Hr2
    · iintro ⟨H1, H2⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨⟨%pbs1, %hlen1, Hsl1⟩, Hr1⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨⟨%pbs2, %hlen2, Hsl2⟩, Hr2⟩
      ihave ⟨Hsl, _⟩ := alloc_slice_pts_combine (T := T) (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩
        (.own q1) (.own q2) pbs1 pbs2 (hlen1.trans hlen2.symm) $$ Hsl1 Hsl2
      ihave Hr := ih.mpr $$ [Hr1 Hr2]
      · isplitl [Hr1]; · iexact Hr1
        iexact Hr2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hsl]
      · iexists pbs1; isplitr; · ipureintro; exact hlen1
        have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
        rw [← hdq]
        iexact Hsl
      · iexact Hr

/-- Split and recombine `dst_tuple_pts` across fractional ownership `q1 + q2`, provided
`TailPred` splits and recombines on `q1 + q2`. -/
theorem dst_tuple_pts_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List (Value (BasicProvenance Unit)))
    (TailPred : Place (BasicProvenance Unit) → DFrac → IProp GF)
    (htail_split : ∀ tp, TailPred tp (.own (q1 + q2)) ⊣⊢@{IProp GF}
      TailPred tp (.own q1) ∗ TailPred tp (.own q2)) :
    dst_tuple_pts T env p (.own (q1 + q2)) sized_fields head unsizedTy headVals TailPred ⊣⊢@{IProp GF}
      dst_tuple_pts T env p (.own q1) sized_fields head unsizedTy headVals TailPred ∗
      dst_tuple_pts T env p (.own q2) sized_fields head unsizedTy headVals TailPred := by
  unfold dst_tuple_pts
  isplit
  · iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hfields, Hgaps, Htail⟩
    ihave ⟨Hf1, Hf2⟩ := (bigSepL2_place_pts_split (GF := GF) env p q1 q2 sized_fields headVals).mp $$ Hfields
    ihave ⟨Hg1, Hg2⟩ := (bigSepL_pad_split (T := T) (GF := GF) id off q1 q2
      (dstTuplePaddingGaps T head tsz tal sized_fields)).mp $$ Hgaps
    ihave ⟨Ht1, Ht2⟩ := (htail_split (dstTailPlace p (head.tailOffset tal))).mp $$ Htail
    isplitl [Hf1 Hg1 Ht1]
    · iexists id, off, tl, tsz, tal
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      isplitl [Hf1]; · iexact Hf1
      isplitl [Hg1]; · iexact Hg1
      iexact Ht1
    · iexists id, off, tl, tsz, tal
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      isplitl [Hf2]; · iexact Hf2
      isplitl [Hg2]; · iexact Hg2
      iexact Ht2
  · iintro ⟨⟨%id1, %off1, %tl1, %tsz1, %tal1, %hp1, #Hm1, Hf1, Hg1, Ht1⟩,
      ⟨%id2, %off2, %tl2, %tsz2, %tal2, %hp2, #Hm2, Hf2, Hg2, Ht2⟩⟩
    ihave %heq := dst_place_meta_agree T env p (.Tuple sized_fields head (some unsizedTy))
      id1 id2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl⟩ := heq
    have htl : tl1 = tl2 := by
      have h1 := hp1.1; have h2 := hp2.1; rw [h1] at h2; exact Option.some.inj h2
    subst htl
    have htsz : tsz1 = tsz2 := by
      have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; exact Specr.ITree.ret.inj h2
    subst htsz
    have htal : tal1 = tal2 := by
      have h1 := hp1.2.2.1; have h2 := hp2.2.2.1; rw [h1] at h2; exact Specr.ITree.ret.inj h2
    subst htal
    ihave Hf := (bigSepL2_place_pts_split (GF := GF) env p q1 q2 sized_fields headVals).mpr $$ [Hf1 Hf2]
    · isplitl [Hf1]; · iexact Hf1
      iexact Hf2
    ihave Hg := (bigSepL_pad_split (T := T) (GF := GF) id1 off1 q1 q2
      (dstTuplePaddingGaps T head tsz1 tal1 sized_fields)).mpr $$ [Hg1 Hg2]
    · isplitl [Hg1]; · iexact Hg1
      iexact Hg2
    ihave Ht := (htail_split (dstTailPlace p (head.tailOffset tal1))).mpr $$ [Ht1 Ht2]
    · isplitl [Ht1]; · iexact Ht1
      iexact Ht2
    iexists id1, off1, tl1, tsz1, tal1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hm1
    isplitl [Hf]; · iexact Hf
    isplitl [Hg]; · iexact Hg
    iexact Ht

private theorem bigSepL2_place_pts_agree {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac) :
    ∀ (fields : List (Offset × Ty)) (vals1 vals2 : List (Value (BasicProvenance Unit))),
      ⊢@{IProp GF}
        ([∗list] f; v ∈ fields; vals1, place_pts T env (placeOffset p f.1) dq1 v f.2) -∗
        ([∗list] f; v ∈ fields; vals2, place_pts T env (placeOffset p f.1) dq2 v f.2) -∗
        ⌜vals1 = vals2⌝
  | [], [], [] => by iintro _ _; ipureintro; rfl
  | [], _ :: _, _ => by iintro H _; icases (BigSepL2.bigSepL2_nil_inv_left) $$ H with %hf; cases hf
  | [], _, _ :: _ => by iintro _ H; icases (BigSepL2.bigSepL2_nil_inv_left) $$ H with %hf; cases hf
  | _ :: _, [], _ => by iintro H _; icases (BigSepL2.bigSepL2_nil_inv_right) $$ H with %hf; cases hf
  | _ :: _, _, [] => by iintro _ H; icases (BigSepL2.bigSepL2_nil_inv_right) $$ H with %hf; cases hf
  | f :: fs, v1 :: vs1, v2 :: vs2 => by
    iintro H1 H2
    icases (BigSepL2.bigSepL2_cons).mp $$ H1 with ⟨H01, Hr1⟩
    icases (BigSepL2.bigSepL2_cons).mp $$ H2 with ⟨H02, Hr2⟩
    ihave %hv := place_pts_agree T env (placeOffset p f.1) dq1 dq2 v1 v2 f.2 $$ H01 H02
    ihave %hvs := bigSepL2_place_pts_agree env p dq1 dq2 fs vs1 vs2 $$ Hr1 Hr2
    ipureintro; subst hv hvs; rfl

/-- Agreement on sized head field values for `dst_tuple_pts`. -/
theorem dst_tuple_pts_agree_head (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals1 headVals2 : List (Value (BasicProvenance Unit)))
    (TailPred1 TailPred2 : Place (BasicProvenance Unit) → DFrac → IProp GF) :
    ⊢@{IProp GF}
      dst_tuple_pts T env p dq1 sized_fields head unsizedTy headVals1 TailPred1 -∗
      dst_tuple_pts T env p dq2 sized_fields head unsizedTy headVals2 TailPred2 -∗
      ⌜headVals1 = headVals2⌝ := by
  unfold dst_tuple_pts
  iintro ⟨%_, %_, %_, %_, %_, _, _, Hf1, _, _⟩ ⟨%_, %_, %_, %_, %_, _, _, Hf2, _, _⟩
  iapply (bigSepL2_place_pts_agree (GF := GF) env p dq1 dq2 sized_fields headVals1 headVals2) $$ Hf1 Hf2

/-- Upgrade `dst_tuple_pts_raw` into `dst_tuple_pts` given decoded & valid head field values and a
tail conversion from `dst_place_pts_raw` to `TailPred`. -/
theorem dst_tuple_pts_of_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List (Value (BasicProvenance Unit)))
    (TailPred : Place (BasicProvenance Unit) → DFrac → IProp GF)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true)
    (hlen : headVals.length = sized_fields.length)
    (hdec_fields : ∀ (k : Nat) (f : Offset × Ty) (v : Value (BasicProvenance Unit)) (fsz : Size) (fal : Align),
      sized_fields[k]? = some f → headVals[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
      OptionT.run (f.2.decode T (subsliceBytes bs f.1.bytesNat fsz.bytesNat)) = ITree.ret (some v))
    (htail_conv : ∀ (tailLay : LayoutStrategy) (tailSize : Size) (tailAlign : Align),
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      dst_place_pts_raw T env (dstTailPlace p (head.tailOffset tailAlign)) dq
        (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) unsizedTy ⊢@{IProp GF}
      TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq) :
    dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy -∗
      ([∗list] f; v ∈ sized_fields; headVals, val_valid T env v f.2) -∗
      dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred := by
  iintro Hraw Hvalids
  icases (dst_tuple_pts_raw_split T env p dq bs sized_fields head unsizedTy hwf haligned htail_aligned).mp $$ Hraw with
    ⟨%id, %off, %tailLay, %tailSize, %tailAlign, ⟨%htl, %hts, %hta, %hlen_bs⟩, #Hm, Hfields, Hgaps, Htail⟩
  obtain ⟨hf_wf, _, _, _⟩ := Ty.wf_tuple_some T env.prog sized_fields head unsizedTy hwf
  have hfields_pts : ∀ (l1 : List (Offset × Ty)) (l2 : List (Value (BasicProvenance Unit))),
      l2.length = l1.length →
      (∀ (k : Nat) (f : Offset × Ty) (v : Value (BasicProvenance Unit)) (fsz : Size) (fal : Align),
        l1[k]? = some f → l2[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
        OptionT.run (f.2.decode T (subsliceBytes bs f.1.bytesNat fsz.bytesNat)) = ITree.ret (some v)) →
      ⊢@{IProp GF}
        ([∗list] f ∈ l1, ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) -∗
        ([∗list] f; v ∈ l1; l2, val_valid T env v f.2) -∗
        ([∗list] f; v ∈ l1; l2, place_pts T env (placeOffset p f.1) dq v f.2) := by
    intro l1 l2 hl hdec
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => iintro _ _; iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
      | cons _ _ => simp at hl
    | cons f fs ih =>
      cases l2 with
      | nil => simp at hl
      | cons v vs =>
        have hih := ih vs (by simpa using hl)
          (fun k g w gsz gal h1 h2 h3 => hdec (k + 1) g w gsz gal h1 h2 h3)
        iintro Hfr Hvr
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hfr with ⟨⟨%fsz, %fal, %hfl, Hf0⟩, Hfrest⟩
        icases (BigSepL2.bigSepL2_cons).mp $$ Hvr with ⟨Hv0, Hvrest⟩
        have hdec0 := hdec 0 f v fsz fal rfl rfl hfl
        ihave Hpts0 := place_pts_of_decode (GF := GF) T env (placeOffset p f.1) dq v
          (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2 hdec0 $$ Hf0 Hv0
        iapply (BigSepL2.bigSepL2_cons).mpr
        isplitl [Hpts0]; · iexact Hpts0
        iapply hih $$ Hfrest Hvrest
  have hgaps_ex : ∀ (gs : List (Offset × Size)),
      (∀ g ∈ gs, g.1.raw + g.2.raw ≤ bs.length) →
      ([∗list] g ∈ gs, alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) := by
    intro gs hgs
    induction gs with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons g rest ihg =>
      have hgb := hgs g (by simp)
      have hlen_g : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.bytesNat :=
        subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (by simpa [Size.bytesNat] using hgb)
      iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hr⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [H0]
      · iexists (subsliceBytes bs g.1.bytesNat g.2.bytesNat)
        isplitr; · ipureintro; exact hlen_g
        iexact H0
      · iapply (ihg fun x hx => hgs x (List.mem_cons_of_mem _ hx)) $$ Hr
  obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props T env.prog sized_fields head unsizedTy
    tailSize tailAlign hwf
  have hg_b : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
      g.1.raw + g.2.raw ≤ bs.length := by
    intro g hg
    have hb := (complementGaps_mem_bounded (head.fullSizeAndAlign tailSize tailAlign).1
      (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw g hg).1
    rw [hlen_bs]; exact hb
  ihave Hfields_pts := hfields_pts sized_fields headVals hlen hdec_fields $$ Hfields Hvalids
  ihave Hgaps_ex := hgaps_ex (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg_b $$ Hgaps
  ihave Htail' := htail_conv tailLay tailSize tailAlign htl hts hta $$ Htail
  unfold dst_tuple_pts
  iexists id, off, tailLay, tailSize, tailAlign
  isplitr; · ipureintro; exact ⟨htl, hts, hta, hlen⟩
  isplitr; · iexact Hm
  isplitl [Hfields_pts]; · iexact Hfields_pts
  isplitl [Hgaps_ex]; · iexact Hgaps_ex
  iexact Htail'

end DSTPointsTo

section VTableInitDom

/-- Vtable-pointer table membership, address bounds, and `vtableFromPtr` validity for `vtName` at `vtPtr`. -/
def VTablePtrDomValid {T : Type} [Target T] (env : GlobalEnv (BasicMem T))
    (vtName : VTableName) (vtPtr : ThinPointer (BasicProvenance Unit)) : Prop :=
  env.vtable_ptrs.get vtName = some vtPtr ∧
  0 < vtPtr.addr ∧
  SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
  ∀ vt, env.prog.vtables.get vtName = some vt → (env.vtableFromPtr vtPtr).run = .ret (.ok vt)

private theorem listSep_split2_mem_vt {GF : BundledGFunctors} {α : Type} (P : α → IProp GF)
    {x y : α} {xs : List α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    listSep P xs ⊢ iprop(P x ∗ P y) := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    dsimp only [listSep]
    rcases List.mem_cons.mp hx with rfl | hxzs
    · have hyzs : y ∈ zs := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      iintro ⟨Hx, Hzs⟩
      isplitl [Hx]; · iexact Hx
      ihave ⟨Hy, _⟩ := listSep_split_mem P hyzs $$ Hzs
      iexact Hy
    · rcases List.mem_cons.mp hy with rfl | hyzs
      · iintro ⟨Hy, Hzs⟩
        ihave ⟨Hx, _⟩ := listSep_split_mem P hxzs $$ Hzs
        iframe Hx Hy
      · iintro ⟨_, Hzs⟩
        iapply (ih hxzs hyzs) $$ Hzs

private theorem vtable_init_res_list_ptr_inj {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    {prog : Program} {stdout stderr : DynWrite} {m₀ : Machine (BasicMem T)}
    {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog stdout stderr m₀ start_fn ret_ty t₀ retPtr retId)
    {vtName : VTableName} {vt : VTable}
    {vtPtr : ThinPointer (BasicProvenance Unit)} {vtId : AllocId}
    (hvt : prog.vtables.get vtName = some vt)
    (hptr : m₀.toGlobalEnv.vtable_ptrs.get vtName = some vtPtr)
    (hprov : vtPtr.provenance = some (vtId, ()))
    (entries : List (VTableName × ThinPointer (BasicProvenance Unit)))
    (hentries : ∀ p ∈ entries, p ∈ m₀.toGlobalEnv.vtable_ptrs.entries) :
    listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries ⊢@{IProp GF}
      listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries ∗
      ⌜∀ p ∈ entries, p.2 = vtPtr → p.1 = vtName⌝ := by
  induction entries with
  | nil =>
    iintro Hlist
    isplitl [Hlist]; · iexact Hlist
    ipureintro; intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨name, ptr'⟩
    have ih' := ih (fun p hp => hentries p (List.mem_cons_of_mem _ hp))
    have hmem_hd : (name, ptr') ∈ m₀.toGlobalEnv.vtable_ptrs.entries :=
      hentries (name, ptr') (List.mem_cons_self ..)
    iintro Hlist
    icases ih' $$ Hlist with ⟨Hlist', %htl⟩
    by_cases hpeq : ptr' = vtPtr
    · by_cases hneq : name = vtName
      · isplitl [Hlist']; · iexact Hlist'
        ipureintro
        intro p hp hp2
        rcases List.mem_cons.mp hp with rfl | hp_tl
        · exact hneq
        · exact htl p hp_tl hp2
      · rcases hpost.vtable_ptrs_dom name ptr' hmem_hd with ⟨hget_name, v0, hv0⟩
        have hmem1 : (vtName, vt) ∈ prog.vtables.entries :=
          specMap_mem_of_get_vt prog.vtables hvt
        have hmem2 : (name, v0) ∈ prog.vtables.entries :=
          specMap_mem_of_get_vt prog.vtables hv0
        have hne_pair : (vtName, vt) ≠ (name, v0) := fun heq =>
          hneq (congrArg Prod.fst heq).symm
        iexfalso
        icases listSep_split2_mem_vt (vtable_init_res T m₀.toGlobalEnv) hmem1 hmem2 hne_pair $$ Hlist' with
          ⟨Hvt1, Hvt2⟩
        iunfold vtable_init_res at Hvt1 Hvt2
        icases Hvt1 with ⟨%p1, %id1, ⟨%hg1, %hp1, _⟩, _, Hal1⟩
        icases Hvt2 with ⟨%p2, %id2, ⟨%hg2, %hp2, _⟩, _, Hal2⟩
        have hp1_eq : p1 = vtPtr := Option.some.inj (hg1.symm.trans hptr)
        have hp2_eq : p2 = ptr' := Option.some.inj (hg2.symm.trans hget_name)
        have hid1_eq : id1 = vtId := by
          have : (some (id1, ()) : Option (AllocId × Unit)) = some (vtId, ()) := by
            rw [← hp1, hp1_eq, hprov]
          exact (Prod.mk.inj (Option.some.inj this)).1
        have hid2_eq : id2 = vtId := by
          have : (some (id2, ()) : Option (AllocId × Unit)) = some (vtId, ()) := by
            rw [← hp2, hp2_eq, hpeq, hprov]
          exact (Prod.mk.inj (Option.some.inj this)).1
        subst hid1_eq hid2_eq
        icombine Hal1 Hal2 gives %hv
        have h1 : (1 : Qp) + 1 ≤ 1 := hv
        have h2 : ((1 : Qp) : Rat) + ((1 : Qp) : Rat) ≤ ((1 : Qp) : Rat) := h1
        have hone : ((1 : Qp) : Rat) = 1 := by simp
        rw [hone] at h2
        exact absurd h2 (by decide +kernel)
    · isplitl [Hlist']; · iexact Hlist'
      ipureintro
      intro p hp hp2
      rcases List.mem_cons.mp hp with rfl | hp_tl
      · exact absurd hp2 hpeq
      · exact htl p hp_tl hp2

/-- Peek at `listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries` without consuming it
    to resolve `VTablePtrDomValid m₀.toGlobalEnv vtName vtPtr`. -/
theorem vtable_init_res_extract_vtableFromPtr {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    {prog : Program} {stdout stderr : DynWrite} {m₀ : Machine (BasicMem T)}
    {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog stdout stderr m₀ start_fn ret_ty t₀ retPtr retId)
    {vtName : VTableName} {vt : VTable}
    (hvt : prog.vtables.get vtName = some vt) :
    listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries ⊢@{IProp GF}
      ∃ vtPtr : ThinPointer (BasicProvenance Unit),
        ⌜VTablePtrDomValid m₀.toGlobalEnv vtName vtPtr⌝ ∗
        listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries := by
  have hmem : (vtName, vt) ∈ prog.vtables.entries :=
    specMap_mem_of_get_vt prog.vtables hvt
  iintro Hlist
  icases listSep_split_mem (vtable_init_res T m₀.toGlobalEnv) hmem $$ Hlist with ⟨Hres, Hback⟩
  iunfold vtable_init_res at Hres
  icases Hres with ⟨%vtPtr, %vtId, ⟨%hget, %hprov, %hpos, %hinb⟩, Hinfo, Hal⟩
  ihave Hlist' : listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries $$ [Hback Hinfo Hal]
  · iapply Hback
    iunfold vtable_init_res
    iexists vtPtr, vtId
    isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hinb⟩
    iframe Hinfo Hal
  icases vtable_init_res_list_ptr_inj hpost hvt hget hprov
      m₀.toGlobalEnv.vtable_ptrs.entries (fun _ hp => hp) $$ Hlist' with ⟨Hlist'', %hinj⟩
  have hinj' : ∀ name ptr', (name, ptr') ∈ m₀.toGlobalEnv.vtable_ptrs.entries →
      ptr' = vtPtr → name = vtName :=
    fun name ptr' hmem' heq => hinj (name, ptr') hmem' heq
  have hfrom : ∀ vt', m₀.toGlobalEnv.prog.vtables.get vtName = some vt' →
      (m₀.toGlobalEnv.vtableFromPtr vtPtr).run = .ret (.ok vt') := fun vt' hvt' =>
    vtableFromPtr_of_vtable_ptrs_dom m₀.toGlobalEnv vtName vt' vtPtr hvt' hget
      (fun p' => thinPointer_beq_iff_eq p' vtPtr) hinj'
  iexists vtPtr
  isplitr
  · ipureintro; exact ⟨hget, hpos, hinb, hfrom⟩
  · iexact Hlist''

private theorem vtable_init_res_extract_all_get {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    {prog : Program} {stdout stderr : DynWrite} {m₀ : Machine (BasicMem T)}
    {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog stdout stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    ∀ l : List (VTableName × VTable),
      listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries ⊢@{IProp GF}
        ⌜∀ vtName vt, (vtName, vt) ∈ l → prog.vtables.get vtName = some vt →
          ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid m₀.toGlobalEnv vtName vtPtr⌝ ∗
        listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries := by
  intro l
  induction l with
  | nil =>
    iintro H
    isplitr
    · ipureintro; intro _ _ h; cases h
    iexact H
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    iintro H
    icases ih $$ H with ⟨%htl, H⟩
    by_cases hk : prog.vtables.get k = some v
    · icases vtable_init_res_extract_vtableFromPtr hpost hk $$ H with ⟨%vtPtr, %hdom, H'⟩
      isplitr
      · ipureintro
        intro vtName vt hmem hvt
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · injection h_eq with h1 h2; subst h1 h2
          exact ⟨vtPtr, hdom⟩
        · exact htl vtName vt hmem' hvt
      iexact H'
    · isplitr
      · ipureintro
        intro vtName vt hmem hvt
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · injection h_eq with h1 h2; subst h1 h2
          exact absurd hvt hk
        · exact htl vtName vt hmem' hvt
      iexact H

/-- Extract `VTablePtrDomValid` for every `(vtName, vt)` in `prog.vtables` while preserving
    `listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries`. -/
theorem vtable_init_res_extract_all_dom {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {prog : Program} {stdout stderr : DynWrite} {m₀ : Machine (BasicMem T)}
    {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog stdout stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries ⊢@{IProp GF}
      ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
        ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid m₀.toGlobalEnv vtName vtPtr⌝ ∗
      listSep (vtable_init_res T m₀.toGlobalEnv) prog.vtables.entries := by
  iintro H
  icases vtable_init_res_extract_all_get hpost prog.vtables.entries $$ H with ⟨%hall, H'⟩
  isplitr
  · ipureintro
    intro vtName vt hvt
    exact hall vtName vt (specMap_mem_of_get_vt prog.vtables hvt) hvt
  iexact H'

/-- Construct `val_valid` for a `VTablePtr traitName` thin pointer from `VTablePtrDomValid`. -/
theorem val_valid_vtablePtr_of_dom {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (vtName : VTableName) (vtPtr : ThinPointer (BasicProvenance Unit))
    (traitName : TraitName) (vt : VTable)
    (hdom : VTablePtrDomValid env vtName vtPtr)
    (hvt : env.prog.vtables.get vtName = some vt)
    (htrait : vt.trait_name = traitName) :
    (emp : IProp GF) ⊢ val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) :=
  val_valid_vtablePtr env vtPtr traitName vt hdom.2.2.1 (hdom.2.2.2 vt hvt) htrait

end VTableInitDom

end LLBC.IrisExt

