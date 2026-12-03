import MiniRust.Iris.LangStepITree
import MiniRust.Iris.StepLemmas

/-!
# MiniRust Language Weakest Precondition Base (`MiniRust.Iris.LangWPBase`)

Core value-validity, layout/encoding, dereferenceability-check, place points-to,
and place/value expression `WPi` rules over the `IrisITree` handler stack
`langH T SpawnOblig TermPost` from `MiniRust.Iris.LangStepITree`.

Sections:
1. `ValueValidityLemmas`: pure `ptr_valid` / `val_valid` soundness w.r.t. `checkPtr` / `checkValue`.
2. `LayoutAndEncode`: `ty_layout_sized_of_valid`, `Target.WidePtrWf`, `ty_encode_exists`, `Ty.hasNoSafePtrs`.
3. `DerefCheckWP`: `ptr_inbounds_alive` and mask-polymorphic `iwp_checkPtrDerefLang_*` / `iwp_checkValueDerefLang_*`.
4. `PlacePointsToWP`: `place_pts_to_uninit`, `iwp_placeLoad*`, `iwp_placeStore*` (at mask `⊤`).
5. `PlaceAndValueExprWP`: `iwp_ptrOffsetInboundsLang`, `iwp_evalPlace_*`, `iwp_evalValue_*`, `iwp_mutateCurFrame`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

section ValueValidityLemmas

private theorem checkPtrMetadata_ret {T : Type} [Target T] (env : GlobalEnv (BasicMem T))
    (metaOpt : Option (PointerMeta (BasicProvenance Unit))) (mk : PointerMetaKind)
    (h : match mk, metaOpt with
      | .None, none => True
      | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
      | .VTablePointer trait_name, some (.VTablePointer vptr) =>
        SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ∃ vt, (env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
      | _, _ => False) :
    (GlobalEnv.checkPtrMetadata env metaOpt mk).run = .ret (.ok ()) := by
  unfold GlobalEnv.checkPtrMetadata
  cases mk <;> cases metaOpt
  · rfl
  · exact False.elim h
  · exact False.elim h
  · rename_i pm; cases pm
    · simp only [ensureElseUb, Memory.T] at h ⊢
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · exact False.elim h
  · exact False.elim h
  · rename_i pm; cases pm
    · exact False.elim h
    · rcases h with ⟨hb, vt, hvt, htn⟩
      simp only [ensureElseUb, Memory.T, hb,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
      dsimp only [ExceptT.run] at hvt
      rw [hvt]
      have hbeq : ∀ t : TraitName, (t == t) = true := fun ⟨⟨u⟩⟩ =>
        show (u == u) = true from by simp
      simp only [Specr.ITree.bind, ExceptT.bindCont, htn, hbeq,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem ptr_valid_checkPtr {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    ptr_valid T env ptr ptr_ty ⊢@{IProp GF} ⌜(env.checkPtr ptr ptr_ty).run = .ret (.ok ())⌝ := by
  unfold ptr_valid
  iintro ⟨%h1, %h2, Hsp⟩
  have hmeta := checkPtrMetadata_ret env ptr.metadata ptr_ty.metaKind h2
  dsimp only [ExceptT.run] at hmeta
  cases hsp : ptr_ty.safePointee with
  | none =>
    cases ptr_ty with
    | Ref _ _ | Box _ => cases hsp
    | Raw _ =>
      ipureintro
      unfold GlobalEnv.checkPtr ensureElseUb
      simp only [Memory.T] at h1 ⊢
      simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
      erw [hmeta]; rfl
    | FnPtr =>
      icases Hsp with %hne0
      ipureintro
      unfold GlobalEnv.checkPtr ensureElseUb
      simp only [Memory.T] at h1 ⊢
      simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
      erw [hmeta]
      simp only [Specr.ITree.bind, ExceptT.bindCont, bne_iff_ne.mpr hne0,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | VTablePtr tn =>
      icases Hsp with %hvt_ex
      rcases hvt_ex with ⟨vt, hvt, htn⟩
      ipureintro
      unfold GlobalEnv.checkPtr ensureElseUb
      simp only [Memory.T] at h1 hvt ⊢
      simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
      erw [hmeta]
      dsimp only [Specr.ITree.bind, ExceptT.bindCont, ExceptT.run] at hvt ⊢
      rw [hvt]
      have hbeq : ∀ t : TraitName, (t == t) = true := fun ⟨⟨u⟩⟩ => show (u == u) = true from by simp
      simp only [Specr.ITree.bind, ExceptT.bindCont, htn, hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | some pointee =>
    icases Hsp with ⟨%size, %align, %⟨hsz, hal, hsb, hne0, halign, hinh⟩⟩
    ipureintro
    unfold GlobalEnv.checkPtr ensureElseUb
    simp only [Memory.T] at h1 hsb ⊢
    simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
      Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
    erw [hmeta]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
    rw [hsz]; dsimp only [Function.comp, Specr.ITree.pure, Specr.ITree.bind, ExceptT.bindCont]
    rw [hal]; dsimp only [Function.comp, Specr.ITree.pure, Specr.ITree.bind, ExceptT.bindCont]
    simp only [hsb, halign, hinh, bne_iff_ne.mpr hne0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem forIn_union_check_loop
    (l0 l : List (List (AbstractByte (BasicProvenance Unit)) × (Offset × Size)))
    (hl : ∃ bs, bs ++ l = l0)
    (h : ∀ p ∈ l, SpecList.len p.1 = p.2.2.bytes) :
    List.forIn'.loop (m := ResultPanicM) l0
      (fun (data, (_, csize)) _ _ => do
        ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
        pure (.yield PUnit.unit))
      l PUnit.unit hl = (Pure.pure PUnit.unit : ResultPanicM PUnit) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    have hp : SpecList.len p.1 = p.2.2.bytes := h p (by simp)
    have htl_mem : ∃ bs, bs ++ tl = l0 := by
      rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [p], by simp⟩
    have ih' := ih htl_mem (fun q hq => h q (by simp [hq]))
    rcases p with ⟨data, ⟨off, csize⟩⟩
    dsimp only at hp
    have hens : ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data" =
        (Pure.pure () : ResultPanicM Unit) := by
      simp [ensureElseUb, hp]
    unfold List.forIn'.loop; dsimp only; rw [hens]
    have hbind : (Pure.pure () >>= fun _ => Pure.pure (ForInStep.yield PUnit.unit) :
        ResultPanicM (ForInStep PUnit)) = Pure.pure (.yield PUnit.unit) := rfl
    rw [hbind]
    have hbind2 : ∀ k : ForInStep PUnit → ResultPanicM PUnit,
        (Pure.pure (ForInStep.yield PUnit.unit) >>= k) = k (.yield PUnit.unit) := fun _ => rfl
    rw [hbind2]
    exact ih'

private theorem forIn_union_check_ret
    (l : List (List (AbstractByte (BasicProvenance Unit)) × (Offset × Size)))
    (h : ∀ p ∈ l, SpecList.len p.1 = p.2.2.bytes) :
    (forIn l PUnit.unit (fun (data, (_, csize)) _ => do
      ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
      pure (.yield PUnit.unit)) : ResultPanicM PUnit).run = .ret (.ok PUnit.unit) := by
  have hloop := forIn_union_check_loop l l ⟨[], rfl⟩ h
  have heq : (forIn l PUnit.unit (fun (data, (_, csize)) _ => do
      ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
      pure (.yield PUnit.unit)) : ResultPanicM PUnit) =
      List.forIn'.loop (m := ResultPanicM) l
        (fun (data, (_, csize)) _ _ => do
          ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
          pure (.yield PUnit.unit))
        l PUnit.unit ⟨[], rfl⟩ := rfl
  rw [heq, hloop]; rfl

private theorem checkPattern_ret
    (val : Value (BasicProvenance Unit)) (pat : PrimPattern) :
    (match val, pat with
      | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
      | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
      | _, _ => False) →
    (match val, pat with
      | .Int i, .PatternedInt niches =>
        ensureElseUb (!(niches.any (fun (s, e) => s ≤ i && i < e))) "Value::Int: integer value in niche"
      | .Ptr ptr, .PatternedPtrNonNull =>
        ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null non-null raw pointer"
      | _, _ => liftM (specPanic "Value: value does not match pattern") :
      ResultPanicM Unit).run = .ret (.ok ()) := by
  intro hpat
  cases val <;> cases pat <;> simp only at hpat <;> try exact False.elim hpat
  · simp [ensureElseUb, hpat]; rfl
  · simp [ensureElseUb, bne_iff_ne.mpr hpat]; rfl

mutual
  theorem val_valid_checkValue {T : Type} [Target T]
      {GF : BundledGFunctors} [BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T))
      (val : Value (BasicProvenance Unit)) (ty : Ty) :
      val_valid T env val ty ⊢@{IProp GF} ⌜(env.checkValue val ty).run = .ret (.ok ())⌝ := by
    match ty with
    | .Int int_ty =>
      cases val <;> simp only [val_valid]
      case Int i =>
        iintro %h; ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        simp only [ensureElseUb, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      all_goals (iintro %hf; cases hf)
    | .Bool =>
      cases val <;> simp only [val_valid]
      case Bool b =>
        iintro _; ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        rfl
      all_goals (iintro %hf; cases hf)
    | .Ptr ptr_ty =>
      cases val <;> simp only [val_valid]
      case Ptr ptr =>
        iintro Hpv
        ihave %hcp := ptr_valid_checkPtr env ptr ptr_ty $$ Hpv
        ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        exact hcp
      all_goals (iintro %hf; cases hf)
    | .PatternedPrim innerTy pat =>
      conv => lhs; unfold val_valid
      iintro ⟨Hv, %hpat⟩
      ihave %hinner := val_valid_checkValue env val innerTy $$ Hv
      ipureintro
      have hbody := checkPattern_ret val pat hpat
      have hrun : (env.checkValue val (.PatternedPrim innerTy pat)).run =
          (env.checkValue val innerTy >>= fun () =>
            match val, pat with
            | .Int i, .PatternedInt niches =>
              ensureElseUb (!(niches.any (fun (s, e) => s ≤ i && i < e))) "Value::Int: integer value in niche"
            | .Ptr ptr, .PatternedPtrNonNull =>
              ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null non-null raw pointer"
            | _, _ => liftM (specPanic "Value: value does not match pattern")).run := by
        cases val <;> cases pat <;> (conv => lhs; arg 1; unfold GlobalEnv.checkValue)
      rw [hrun]
      change Specr.ITree.bind (env.checkValue val innerTy).run (ExceptT.bindCont fun () => _) = _
      rw [hinner]; exact hbody
    | .Tuple sized_fields layout unsized_field =>
      cases unsized_field
      · cases val <;> simp only [val_valid]
        case Tuple vals =>
          iintro ⟨%hlen, Hfs⟩
          ihave %htup := tuple_fields_valid_checkTupleFields env vals sized_fields $$ Hfs
          ipureintro
          conv => lhs; arg 1; unfold GlobalEnv.checkValue
          simp only [Option.isNone_none, assertM,
            ensureElseUb, hlen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, Function.comp,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
            Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
          exact htup
        all_goals (iintro %hf; cases hf)
      · simp only [val_valid]; iintro %hf; cases hf
    | .Array elem count =>
      cases val <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨%hlen, Hes⟩
        ihave %harr := array_elems_valid_checkArrayVals env elem vals $$ Hes
        ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        simp only [ensureElseUb, hlen, beq_self_eq_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
          Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind]
        exact harr
      all_goals (iintro %hf; cases hf)
    | .Union flds chunks sz al =>
      cases val <;> simp only [val_valid]
      case Union chunk_data =>
        iintro %hu; rcases hu with ⟨hlen, hchunks⟩; ipureintro
        have hfor := forIn_union_check_ret (chunk_data.zip chunks) hchunks
        unfold GlobalEnv.checkValue
        have hck : ensureElseUb (SpecList.len chunk_data == SpecList.len chunks)
            "Value::Union: invalid chunk size" = (Pure.pure () : ResultPanicM Unit) := by
          simp [ensureElseUb, SpecList.len, hlen]
        rw [hck]
        change Specr.ITree.bind (ExceptT.run (forIn (chunk_data.zip chunks) PUnit.unit
          (fun (data, (_, csize)) _ => (do
            ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
            Pure.pure (ForInStep.yield PUnit.unit) : ResultPanicM (ForInStep PUnit))) :
            ResultPanicM PUnit))
          (ExceptT.bindCont fun _ => Specr.ITree.ret (Except.ok ())) = Specr.ITree.ret (Except.ok ())
        erw [hfor]; rfl
      all_goals (iintro %hf; cases hf)
    | .Enum variants dt disc sz al =>
      cases val <;> simp only [val_valid]
      case Variant d data =>
        cases hvar : variants.get d with
        | none => iintro %hf; cases hf
        | some v =>
          rcases v with ⟨vty, vtagger⟩
          have _hlt := SpecMap.get_sizeOf_lt variants d hvar
          have hrun : (env.checkValue (.Variant d data) (.Enum variants dt disc sz al)).run =
              (env.checkValue data vty).run := by
            conv => lhs; arg 1; unfold GlobalEnv.checkValue
            split
            · simp_all
            · next v' hvar' => rw [hvar] at hvar'; cases hvar'; rfl
          rw [hrun]; exact val_valid_checkValue env data vty
      all_goals (iintro %hf; cases hf)
    | .Slice _ | .TraitObject _ => simp only [val_valid]; iintro %hf; cases hf
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      apply Prod.Lex.left; simp_wf; omega

  theorem tuple_fields_valid_checkTupleFields {T : Type} [Target T]
      {GF : BundledGFunctors} [BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T))
      (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)) :
      tuple_fields_valid T env vals fields ⊢@{IProp GF} ⌜(env.checkTupleFields vals fields).run = .ret (.ok ())⌝ := by
    match vals, fields with
    | [], [] => simp only [tuple_fields_valid]; iintro _; ipureintro; unfold GlobalEnv.checkTupleFields; rfl
    | [], _ :: _ | _ :: _, [] => simp only [tuple_fields_valid]; iintro %hf; cases hf
    | v :: vs, (_, fty) :: rest =>
      simp only [tuple_fields_valid]
      iintro ⟨Hv, Hrest⟩
      ihave %h1 := val_valid_checkValue env v fty $$ Hv
      ihave %h2 := tuple_fields_valid_checkTupleFields env vs rest $$ Hrest
      ipureintro
      unfold GlobalEnv.checkTupleFields
      change Specr.ITree.bind (env.checkValue v fty).run (ExceptT.bindCont fun () => _) = _
      rw [h1]; exact h2
  termination_by (sizeOf fields, 0)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  theorem array_elems_valid_checkArrayVals {T : Type} [Target T]
      {GF : BundledGFunctors} [BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T))
      (elem : Ty) (vals : List (Value (BasicProvenance Unit))) :
      array_elems_valid T env elem vals ⊢@{IProp GF} ⌜(env.checkArrayVals elem vals).run = .ret (.ok ())⌝ := by
    match vals with
    | [] => simp only [array_elems_valid]; iintro _; ipureintro; unfold GlobalEnv.checkArrayVals; rfl
    | v :: vs =>
      simp only [array_elems_valid]
      iintro ⟨Hv, Hrest⟩
      ihave %h1 := val_valid_checkValue env v elem $$ Hv
      ihave %h2 := array_elems_valid_checkArrayVals env elem vs $$ Hrest
      ipureintro
      unfold GlobalEnv.checkArrayVals
      change Specr.ITree.bind (env.checkValue v elem).run (ExceptT.bindCont fun () => _) = _
      rw [h1]; exact h2
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

theorem val_valid_isOk {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (val : Value (BasicProvenance Unit)) (ty : Ty) :
    val_valid T env val ty ⊢@{IProp GF}
      ⌜ResultPanicM.isOk (env.checkValue val ty) = .ret true⌝ := by
  iintro Hv
  ihave %hck := val_valid_checkValue env val ty $$ Hv
  ipureintro
  unfold ResultPanicM.isOk ResultM.isOk
  simp only [Bind.bind, ExceptT.run]
  change Specr.ITree.bind (env.checkValue val ty).run _ = _
  rw [hck]; rfl

end ValueValidityLemmas

section LayoutAndEncode

private theorem wfm_bind_isOk {α β : Type} (x : WfM α) (f : α → WfM β)
    (h : (x >>= f).isOk = true) : ∃ a, x = .ok a ∧ (f a).isOk = true := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem ty_layout?_sized_of_valid (T : Type) [Target T] (prog : Program) :
    ∀ (ty : Ty) {Prov : Type} (v : Value Prov),
      ty.Wf T prog → ValueValid T prog v ty →
      ∃ sz al, ty.layout? T = some (.Sized sz al) :=
  fun ty Prov v hwf hv => by
  match ty with
  | .Int int_ty =>
    simp only [Ty.Wf, Ty.checkWf] at hwf
    obtain ⟨_, hchk, _⟩ := wfm_bind_isOk _ _ hwf
    simp only [IntType.checkWf, ensureWfPure] at hchk
    cases hp2 : SpecInt.isPowerOfTwo int_ty.size.bytes with
    | false => rw [hp2] at hchk; simp at hchk
    | true => exact ⟨int_ty.size, min ⟨int_ty.size.bytes.toNat.log2⟩ (Target.intMaxAlign T), by
        simp [Ty.layout?, IntType.align?, Align.fromBytes, hp2]⟩
  | .Bool => exact ⟨_, _, rfl⟩
  | .Ptr _ => dsimp only [Ty.layout?]; split <;> exact ⟨_, _, rfl⟩
  | .PatternedPrim innerTy pat =>
    cases v <;> cases pat <;> simp [ValueValid] at hv
    · exact ty_layout?_sized_of_valid T prog innerTy (.Int _)
        (Ty.wf_patternedPrim T prog innerTy (.PatternedInt _) hwf) hv.1
    · exact ty_layout?_sized_of_valid T prog innerTy (.Ptr _)
        (Ty.wf_patternedPrim T prog innerTy .PatternedPtrNonNull hwf) hv.1
  | .Tuple _ _ unsized_field =>
    cases unsized_field with
    | some _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)
    | none => exact ⟨_, _, rfl⟩
  | .Array elem count =>
    obtain ⟨hcnt, _, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
    have hnn : 0 ≤ esz.bytes * count := Int.mul_nonneg (Int.natCast_nonneg _) hcnt
    have hsb : Size.fromBytes (esz.bytes * count) = some ⟨(esz.bytes * count).toNat⟩ := by
      simp [Size.fromBytes, hnn]
    exact ⟨⟨(esz.bytes * count).toNat⟩, eal, by
      have hn : ¬ (count < 0) := by omega
      simp [Ty.layout?, hn, helay, hsb]⟩
  | .Union _ _ size align => exact ⟨size, align, rfl⟩
  | .Enum _ _ _ size align => exact ⟨size, align, rfl⟩
  | .Slice _ | .TraitObject _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)
termination_by ty => sizeOf ty

theorem ty_layout_sized_of_valid (T : Type) [Target T] (prog : Program)
    (ty : Ty) {Prov : Type} (v : Value Prov)
    (hwf : ty.Wf T prog) (hv : ValueValid T prog v ty) :
    ∃ sz al, ty.layout? T = some (.Sized sz al) ∧ ty.layout T = .ret (.Sized sz al) := by
  obtain ⟨sz, al, hlay⟩ := ty_layout?_sized_of_valid T prog ty v hwf hv
  exact ⟨sz, al, hlay, Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay⟩

private theorem wf_tuple_head_size_le (head : TupleHeadLayout) :
    head.«end».raw ≤ head.headSizeAndAlign.1.raw :=
  Size.le_alignTo head.«end» head.align

def Target.WidePtrWf (T : Type) [Target T] : Prop :=
  (IntType.usizeTy T).align T = .ret (Target.ptrAlign T)

private theorem ptr_asWidePair_ret (T : Type) [Target T] (hwide : Target.WidePtrWf T)
    (ptr_ty : PtrType) (hk : ptr_ty.metaKind ≠ .None) :
    ∃ flds head, ptr_ty.asWidePair T = .ret (some (.Tuple flds head none)) ∧
      head.«end» = (Target.ptrSize T).mulNat 2 ∧ head.align = Target.ptrAlign T := by
  have hmul : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
    simp only [Size.mulM, Size.fromBytes, Size.bytes]
    have hnn : ¬ (_root_.Int.ofNat (Target.ptrSize T).raw * 2 < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]; congr 1
  have hwp_ex : ∃ res, ptr_ty.asWidePair T = .ret res := by
    have hsz_eq : (Target.ptrSize T == Target.ptrSize T) = true := by
      cases Target.ptrSize T with | mk n => exact beq_self_eq_true n
    have hal_eq : (Target.ptrAlign T == Target.ptrAlign T) = true := by
      cases Target.ptrAlign T with | mk n => exact beq_self_eq_true n
    unfold PtrType.asWidePair
    cases hmk : ptr_ty.metaKind
    · exact absurd hmk hk
    · simp only [PointerMetaKind.ty, Ty.layout, Bind.bind, Pure.pure, Specr.ITree.pure]
      change ∃ res, (Specr.ITree.bind (Specr.ITree.bind (IntType.align T (IntType.usizeTy T)) _) _) = Specr.ITree.ret res
      rw [hwide]
      simp only [LayoutStrategy.expectSize, LayoutStrategy.expectAlign, IntType.usizeTy,
        assertM, hmul, hsz_eq, hal_eq, ↓reduceIte, Pure.pure, Specr.ITree.pure, Specr.ITree.bind]
      exact ⟨_, rfl⟩
    · have hnone_eq : (PointerMetaKind.None == PointerMetaKind.None) = true := rfl
      simp only [PointerMetaKind.ty, Ty.layout, PtrType.metaKind, hnone_eq, ↓reduceIte,
        LayoutStrategy.expectSize, LayoutStrategy.expectAlign, assertM, hmul,
        hsz_eq, hal_eq, Bind.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.bind]
      exact ⟨_, rfl⟩
  rcases hwp_ex with ⟨res, hwp⟩
  rcases PtrType.asWidePair_spec T ptr_ty res hwp with ⟨_, h0⟩ | ⟨flds, head, rfl, _, hend, hal⟩
  · exact absurd h0 hk
  · exact ⟨flds, head, hwp, hend, hal⟩

private theorem encodePtr_ret_of_valid (T : Type) [Target T] (hwide : Target.WidePtrWf T)
    (prog : Program) {Prov : Type} (ptr : Pointer Prov) (ptr_ty : PtrType)
    (_hwf : (Ty.Ptr ptr_ty).Wf T prog) (hv : ValueValid T prog (.Ptr ptr) (.Ptr ptr_ty)) :
    ∃ bs, Ty.encode T (.Ptr ptr_ty) (.Ptr ptr) = .ret bs := by
  unfold ValueValid at hv
  rcases hv with ⟨hb, hmeta, _hsp⟩
  obtain ⟨bs0, _, henc0_ret, hlen0_u8⟩ := encodePtr_eq_ret T ptr.thin_pointer hb
  unfold Ty.encode
  cases hk : ptr_ty.metaKind with
  | None =>
    have hm_none : ptr.metadata.isNone = true := by
      rw [hk] at hmeta; cases hm : ptr.metadata <;> simp_all
    have hwp : ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hk]; rfl
    simp only [hwp, assertM, hm_none, ↓reduceIte, pure_bind]; rw [henc0_ret]; exact ⟨_, rfl⟩
  | ElementCount =>
    rw [hk] at hmeta
    cases hm : ptr.metadata with
    | none => rw [hm] at hmeta; exact False.elim hmeta
    | some pm =>
      cases pm with
      | VTablePointer _ => rw [hm] at hmeta; exact False.elim hmeta
      | ElementCount cnt =>
        rw [hm] at hmeta
        obtain ⟨bs1, _, henc1_ret, hlen1⟩ := encodeIntBytes_eq_ret T (IntType.usizeTy T) cnt hmeta
        obtain ⟨flds, head, hwp, hend, _⟩ := ptr_asWidePair_ret T hwide ptr_ty (by simp [hk])
        have hle_tot : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ head.headSizeAndAlign.1.raw := by
          have := wf_tuple_head_size_le head; rw [hend] at this; simp [Size.mulNat] at this; omega
        simp only [hwp, hm, PointerMetaKind.encodeAsValue, Bind.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.bind]
        change ∃ bs, Specr.ITree.bind (encodePtr T ptr.thin_pointer) _ = .ret bs
        rw [henc0_ret]; dsimp only [Specr.ITree.bind]
        have hle1 : Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 fun i b => AbstractByte.Init b
            (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).length := by
          simp [Size.ZERO, Size.bytes, SpecList.mapWithIdx, hlen0_u8, Size.bytesNat]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) hle1]
        rw [hk]; dsimp only; rw [henc1_ret]; dsimp only [Bind.bind, Specr.ITree.bind]
        have hle2 : (Target.ptrSize T).bytes.toNat +
            (bs1.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).length ≤
            ((List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).take
              Size.ZERO.bytes.toNat ++
              SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)) ++
              (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).drop
                (Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                  (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩))).length)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, SpecList.mapWithIdx, hlen0_u8, hlen1, IntType.usizeTy]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ (Target.ptrSize T).bytes (Int.natCast_nonneg _) hle2]
        exact ⟨_, rfl⟩
  | VTablePointer tn =>
    rw [hk] at hmeta
    cases hm : ptr.metadata with
    | none => rw [hm] at hmeta; exact False.elim hmeta
    | some pm =>
      cases pm with
      | ElementCount _ => rw [hm] at hmeta; exact False.elim hmeta
      | VTablePointer vptr =>
        rw [hm] at hmeta
        obtain ⟨bs1, _, henc1_ret, hlen1⟩ := encodePtr_eq_ret T vptr hmeta
        obtain ⟨flds, head, hwp, hend, _⟩ := ptr_asWidePair_ret T hwide ptr_ty (by simp [hk])
        have hle_tot : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ head.headSizeAndAlign.1.raw := by
          have := wf_tuple_head_size_le head; rw [hend] at this; simp [Size.mulNat] at this; omega
        simp only [hwp, hm, PointerMetaKind.encodeAsValue, Bind.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.bind]
        change ∃ bs, Specr.ITree.bind (encodePtr T ptr.thin_pointer) _ = .ret bs
        rw [henc0_ret]; dsimp only [Specr.ITree.bind]
        have hle1 : Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 fun i b => AbstractByte.Init b
            (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).length := by
          simp [Size.ZERO, Size.bytes, SpecList.mapWithIdx, hlen0_u8, Size.bytesNat]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) hle1]
        rw [hk]; dsimp only [ThinPointer.widen, assertM, Option.isNone_none, ↓reduceIte, Bind.bind, Specr.ITree.bind]
        rw [henc1_ret]; dsimp only [Bind.bind, Specr.ITree.bind]
        have hle2 : (Target.ptrSize T).bytes.toNat +
            (SpecList.mapWithIdx bs1 fun i b => AbstractByte.Init b
              (vptr.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            ((List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).take
              Size.ZERO.bytes.toNat ++
              SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)) ++
              (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).drop
                (Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                  (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩))).length)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, SpecList.mapWithIdx, hlen0_u8, hlen1]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ (Target.ptrSize T).bytes (Int.natCast_nonneg _) hle2]
        exact ⟨_, rfl⟩

private theorem forIn_union_encode_loop {Prov : Type} (size : Size)
    (l0 l : List ((Offset × Size) × List (AbstractByte Prov)))
    (hl : ∃ bs, bs ++ l = l0)
    (h : ∀ p ∈ l, p.1.2.bytes = SpecList.len p.2 ∧ p.1.1.bytes + p.1.2.bytes ≤ size.bytes)
    (bytes : SpecList (AbstractByte Prov)) (hlen : bytes.length = size.bytesNat) :
    ∃ res, List.forIn'.loop (m := PanicM) l0
      (fun ((offset, csize), data) _ __s => do
        assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
        let __x ← SpecList.writeSubsliceAtIndexM __s offset.bytes data
        Pure.pure (ForInStep.yield __x))
      l bytes hl = .ret res ∧ res.length = size.bytesNat := by
  induction l generalizing bytes with
  | nil => exact ⟨bytes, rfl, hlen⟩
  | cons p tl ih =>
    have hp := h p (by simp)
    have htl_mem : ∃ bs, bs ++ tl = l0 := by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [p], by simp⟩
    have ih_fn := fun b hb => ih htl_mem (fun q hq => h q (by simp [hq])) b hb
    rcases p with ⟨⟨off, csize⟩, data⟩; dsimp only at hp
    have hchk : (csize.bytes == SpecList.len data) = true := beq_iff_eq.mpr hp.1
    have hle : off.bytes.toNat + data.length ≤ bytes.length := by
      have hlen_d : data.length = csize.bytesNat := by
        have h1 := hp.1; simp only [SpecList.len, Size.bytes] at h1; exact Int.ofNat.inj h1.symm
      have hbd : off.raw + csize.raw ≤ size.raw := by
        have h2 := hp.2; simp only [Size.bytes, Int.ofNat_eq_natCast] at h2; omega
      simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast, hlen_d, hlen, Size.bytesNat]; omega
    have hw := writeSubsliceAtIndexM_eq_ret bytes data off.bytes (Int.natCast_nonneg _) hle
    have hlen_w : (bytes.take off.bytes.toNat ++ data ++ bytes.drop (off.bytes.toNat + data.length)).length =
        size.bytesNat := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    obtain ⟨res, hres, hres_len⟩ := ih_fn _ hlen_w
    refine ⟨res, ?_, hres_len⟩
    unfold List.forIn'.loop; dsimp only
    simp only [assertM, hchk, ↓reduceIte, Bind.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.bind, hw]
    exact hres

private theorem tupleFieldsValid_length (T : Type) [Target T] (prog : Program)
    {Prov : Type} (vals : List (Value Prov)) (fields : List (Offset × Ty))
    (h : TupleFieldsValid T prog vals fields) : vals.length = fields.length := by
  induction fields generalizing vals with
  | nil => cases vals <;> simp_all [TupleFieldsValid]
  | cons f fs ih =>
    cases vals with
    | nil => simp [TupleFieldsValid] at h
    | cons v vs =>
      unfold TupleFieldsValid at h; simp only [List.length_cons]
      exact congrArg Nat.succ (ih vs h.2)

private theorem wf_bind_ok_local {α β : Type} (x : WfM α) (f : α → WfM β) (r : β)
    (h : (x >>= f) = Except.ok r) : ∃ a, x = Except.ok a ∧ f a = Except.ok r := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem ensureWfPure_ok_local (b : Bool) (msg : String)
    (h : ensureWfPure b msg = Except.ok ()) : b = true := by
  unfold ensureWfPure at h; cases b with | false => cases h | true => rfl

private theorem forIn_step_wfM_ok {α : Type} (step : α → WfM (ForInStep Unit))
    (hd : ∀ a u, step a ≠ .ok (.done u)) :
    ∀ (l0 l : List α) (hl : ∃ bs, bs ++ l = l0),
      List.forIn'.loop (m := WfM) l0 (fun x _ () => step x) l () hl = .ok () →
      ∀ x ∈ l, step x = .ok (.yield ())
  | _, [], _, _, _, hmem => by cases hmem
  | l0, y :: ys, hl, hrun, x, hmem => by
    unfold List.forIn'.loop at hrun; dsimp only at hrun
    cases hy : step y with
    | error _ => simp [hy, Bind.bind, Except.bind] at hrun
    | ok s =>
      cases s with
      | done u => exact False.elim (hd y u hy)
      | yield _ =>
        simp only [hy, Bind.bind, Except.bind] at hrun
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hy
        · have htl : ∃ bs, bs ++ ys = l0 := by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [y], by simp⟩
          exact forIn_step_wfM_ok step hd l0 ys htl hrun x hrest

private theorem checkEnumVariantsWf_tagger (T : Type) [Target T] (prog : Program)
    (entries : List (_root_.Int × Variant)) (dt : IntType) (size : Size) (align : Align)
    (hen : Ty.checkEnumVariantsWf T prog entries dt size align = .ok ()) :
    ∀ d0 v0, (d0, v0) ∈ entries →
      ∀ e ∈ v0.tagger.entries, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw := by
  induction entries with
  | nil => intro _ _ hm; cases hm
  | cons entry rest ih =>
    intro d0 v0 hm
    unfold Ty.checkEnumVariantsWf at hen
    obtain ⟨_, _, hr1⟩ := wf_bind_ok_local _ _ _ hen
    obtain ⟨_, hv0, hr2⟩ := wf_bind_ok_local _ _ _ hr1
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hrest
    · rcases v0 with ⟨vty0, ⟨vt_entries⟩⟩
      unfold Ty.checkVariantWf at hv0
      obtain ⟨_, _, hv1⟩ := wf_bind_ok_local _ _ _ hv0
      dsimp only at hv1
      cases hlay : vty0.layout? T with
      | none => rw [hlay] at hv1; cases hv1
      | some lay =>
        rw [hlay] at hv1
        cases lay with
        | Sized vsz val =>
          dsimp only at hv1
          obtain ⟨_, _, hv2⟩ := wf_bind_ok_local _ _ _ hv1
          obtain ⟨_, _, hv3⟩ := wf_bind_ok_local _ _ _ hv2
          let step : Offset × IntType × _root_.Int → WfM (ForInStep Unit) := fun x => do
            x.2.1.checkWf
            ensureWfPure (x.2.1.canRepresent x.2.2) "Type::Enum: invalid tagger value"
            ensureWfPure (decide (x.1 + x.2.1.size ≤ size)) "Type::Enum tagger type size too big for enum"
            Pure.pure (ForInStep.yield ())
          have hnd : ∀ a u, step a ≠ .ok (.done u) := by
            intro a u hs
            obtain ⟨_, _, h1⟩ := wf_bind_ok_local _ _ _ hs
            obtain ⟨_, _, h2⟩ := wf_bind_ok_local _ _ _ h1
            obtain ⟨_, _, h3⟩ := wf_bind_ok_local _ _ _ h2
            cases h3
          obtain ⟨_, hfor, _⟩ := wf_bind_ok_local _ _ _ hv3
          have hloop : List.forIn'.loop (m := WfM) vt_entries (fun x _ () => step x)
              vt_entries () ⟨[], rfl⟩ = .ok () := hfor
          intro e he
          have hbe := forIn_step_wfM_ok step hnd vt_entries vt_entries ⟨[], rfl⟩ hloop e he
          obtain ⟨_, _, hb1⟩ := wf_bind_ok_local _ _ _ hbe
          obtain ⟨_, hb2, hb3⟩ := wf_bind_ok_local _ _ _ hb1
          obtain ⟨_, hb4, _⟩ := wf_bind_ok_local _ _ _ hb3
          exact ⟨ensureWfPure_ok_local _ _ hb2, of_decide_eq_true (ensureWfPure_ok_local _ _ hb4)⟩
        | _ => cases hv1
    · exact ih hr2 d0 v0 hrest

private theorem wf_enum_tagger (T : Type) [Target T] (prog : Program)
    (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (d : _root_.Int) (vty : Ty) (vtagger : SpecMap Offset (IntType × _root_.Int))
    (hget : variants.get d = some ⟨vty, vtagger⟩) :
    ∀ e ∈ vtagger.entries, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw := by
  have hwf' : Ty.checkWf T prog (.Enum variants dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum variants dt disc size align) with
    | error _ => rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, hrest1⟩ := wf_bind_ok_local _ _ _ hwf'
  obtain ⟨_, hen, _⟩ := wf_bind_ok_local _ _ _ hrest1
  unfold SpecMap.get at hget
  cases hf : variants.entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget
    have hmem_p := checkEnumVariantsWf_tagger T prog variants.entries dt size align hen p.1 p.2
      (List.mem_of_find?_eq_some hf)
    injection hget with hp; rw [hp] at hmem_p; exact hmem_p

private theorem list_mem_zip_swap {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (h : (a, b) ∈ xs.zip ys) : (b, a) ∈ ys.zip xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons _ _ ih =>
    cases ys with | nil => simp at h | cons _ _ =>
      simp only [List.zip_cons_cons, List.mem_cons] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | hrest; exact Or.inl rfl; exact Or.inr (ih hrest)

private theorem forIn_enum_encode_loop (T : Type) [Target T] {Prov : Type} (size : Size)
    (l0 l : List (Offset × IntType × _root_.Int)) (hl : ∃ bs, bs ++ l = l0)
    (h : ∀ e ∈ l, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw)
    (bytes : SpecList (AbstractByte Prov)) (hlen : bytes.length = size.bytesNat) :
    ∃ res, StateT.run
      (List.forIn'.loop (m := StateT (SpecList (AbstractByte Prov)) PanicM) l0
        (fun a _ () =>
          StateT.bind (StateT.lift (encodeIntBytes T a.2.1 (Prov := Prov) a.2.2)) fun bytes =>
            StateT.bind (StateT.bind (StateT.get : StateT (SpecList (AbstractByte Prov)) PanicM _) fun cur =>
                StateT.bind (StateT.lift (SpecList.writeSubsliceAtIndexM cur a.1.bytes bytes)) fun next =>
                  StateT.set next)
              fun _ => StateT.pure (ForInStep.yield ()))
        l () hl) bytes = .ret ((), res) ∧ res.length = size.bytesNat := by
  induction l generalizing bytes with
  | nil => exact ⟨bytes, rfl, hlen⟩
  | cons e tl ih =>
    have he := h e (by simp)
    have htl_mem : ∃ bs, bs ++ tl = l0 := by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [e], by simp⟩
    rcases e with ⟨off, ity, val⟩; dsimp only at he
    obtain ⟨bs_u8, _, henc_int, hlen_u8⟩ := encodeIntBytes_eq_ret T ity val (Prov := Prov) he.1
    let value_bytes : SpecList (AbstractByte Prov) := bs_u8.map (fun b => .Init b none)
    have hlen_vb : value_bytes.length = ity.size.bytesNat := by simp only [value_bytes, List.length_map, hlen_u8]
    have hle : off.bytes.toNat + value_bytes.length ≤ bytes.length := by
      simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast, hlen_vb, hlen, Size.bytesNat]; exact he.2
    have hw := writeSubsliceAtIndexM_eq_ret bytes value_bytes off.bytes (Int.natCast_nonneg _) hle
    have hlen_w : (bytes.take off.bytes.toNat ++ value_bytes ++ bytes.drop (off.bytes.toNat + value_bytes.length)).length =
        size.bytesNat := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    obtain ⟨res, hres, hres_len⟩ := ih htl_mem (fun q hq => h q (by simp [hq])) _ hlen_w
    refine ⟨res, ?_, hres_len⟩
    unfold List.forIn'.loop
    simp only [StateT.run, StateT.bind, StateT.pure, StateT.lift, Bind.bind, Pure.pure]
    rw [henc_int]; dsimp only [Specr.ITree.bind, Specr.ITree.pure, Pure.pure, StateT.get, StateT.set]
    rw [hw]; dsimp only [Specr.ITree.bind, Specr.ITree.pure, Pure.pure]; exact hres

private theorem ty_encode_union_ret (T : Type) [Target T] (prog : Program)
    {Prov : Type} (flds : Fields) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (chunk_data : List (List (AbstractByte Prov)))
    (hwf : (Ty.Union flds chunks size align).Wf T prog)
    (hv : ValueValid T prog (.Union chunk_data) (.Union flds chunks size align)) :
    ∃ bs, Ty.encode T (.Union flds chunks size align) (.Union chunk_data) = .ret bs := by
  unfold ValueValid at hv
  rcases hv with ⟨hlen, hchunks⟩
  obtain ⟨hbounds, _⟩ := Ty.wf_union T prog flds chunks size align hwf
  have hzip : ∀ p ∈ chunks.zip chunk_data,
      p.1.2.bytes = SpecList.len p.2 ∧ p.1.1.bytes + p.1.2.bytes ≤ size.bytes := by
    intro ⟨c, d⟩ hp
    have hb := hbounds c (List.of_mem_zip hp).1
    exact ⟨(hchunks (d, c) (list_mem_zip_swap hp)).symm, by
      simp only [Size.bytes, Int.ofNat_eq_natCast] at hb ⊢; omega⟩
  obtain ⟨res, hloop, _⟩ := forIn_union_encode_loop (Prov := Prov) size (chunks.zip chunk_data)
    (chunks.zip chunk_data) ⟨[], rfl⟩ hzip (List.replicate size.bytesNat .Uninit) (by simp [Size.bytesNat])
  have hlen_b : (SpecList.len chunk_data == SpecList.len chunks) = true := by simp [SpecList.len, hlen]
  refine ⟨res, ?_⟩
  unfold Ty.encode; dsimp only
  have hck : assertM (SpecList.len chunk_data == SpecList.len chunks)
      "encode of Type::Union: chunk count mismatch" = (Pure.pure () : PanicM Unit) := by
    simp [assertM, hlen_b]
  rw [hck]
  change Specr.ITree.bind (Specr.ITree.ret ()) (fun _ => Specr.ITree.bind (forIn (chunks.zip chunk_data) _ _) _) = _
  dsimp only [Specr.ITree.bind]
  change Specr.ITree.bind (List.forIn'.loop (m := PanicM) (chunks.zip chunk_data) _ (chunks.zip chunk_data) _ ⟨[], rfl⟩) _ = _
  erw [hloop]; rfl

mutual
  theorem ty_encode_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T)
      (prog : Program) {Prov : Type} (ty : Ty) (v : Value Prov)
      (hwf : ty.Wf T prog) (hv : ValueValid T prog v ty) :
      ∃ bs, ty.encode T v = .ret bs := by
    match ty with
    | .Bool => cases v <;> unfold ValueValid at hv <;> first | (unfold Ty.encode; exact ⟨_, rfl⟩) | exact False.elim hv
    | .Int int_ty =>
      cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
      rename_i i; obtain ⟨_, _, henc, _⟩ := encodeIntBytes_eq_ret T int_ty i hv; unfold Ty.encode; exact ⟨_, henc⟩
    | .Ptr ptr_ty =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      exact encodePtr_ret_of_valid T hwide prog _ ptr_ty hwf hv
    | .PatternedPrim innerTy pat =>
      unfold Ty.encode; cases v <;> cases pat <;> simp [ValueValid] at hv
      · exact ty_encode_exists T hwide prog innerTy (.Int _) (Ty.wf_patternedPrim T prog innerTy (.PatternedInt _) hwf) hv.1
      · exact ty_encode_exists T hwide prog innerTy (.Ptr _) (Ty.wf_patternedPrim T prog innerTy .PatternedPtrNonNull hwf) hv.1
    | .Tuple sized_fields head unsized_field =>
      cases unsized_field
      · cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
        rename_i vals
        have hlen : (SpecList.len vals == SpecList.len sized_fields) = true :=
          beq_iff_eq.mpr (by simp [SpecList.len, tupleFieldsValid_length T prog vals sized_fields hv])
        obtain ⟨hf_all, _⟩ := Ty.wf_tuple_none T prog sized_fields head hwf
        obtain ⟨bs, hbs⟩ := encodeTupleFields_exists T hwide prog sized_fields vals
          (List.replicate head.headSizeAndAlign.1.bytesNat .Uninit)
          (fun f hf => (hf_all f hf).1) (fun f hf => let ⟨sz, al, hl, _⟩ := (hf_all f hf).2; ⟨sz, al, hl⟩)
          (fun f hf sz al hl => by
            rcases (hf_all f hf).2 with ⟨sz', al', hl', hbd⟩
            rw [hl] at hl'; cases hl'; simp only [List.length_replicate, Size.bytesNat]
            exact Nat.le_trans hbd (wf_tuple_head_size_le head)) hv
        unfold Ty.encode; simp only [Option.isNone_none, assertM, hlen, ↓reduceIte, pure_bind]; exact ⟨bs, hbs⟩
      · cases v <;> unfold ValueValid at hv <;> exact False.elim hv
    | .Array elem count =>
      cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
      rename_i vals; rcases hv with ⟨hlen, hvals⟩
      obtain ⟨hcnt, hwelem, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
      obtain ⟨bs, hbs⟩ := encodeArrayElems_exists T hwide prog elem esz eal vals hwelem helay hvals
      unfold Ty.encode; rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) helay]
      simp only [assertM, beq_iff_eq.mpr hlen, ↓reduceIte, LayoutStrategy.expectSize, Pure.pure, Bind.bind,
        Specr.ITree.pure, Specr.ITree.bind]
      exact ⟨bs, hbs⟩
    | .Union flds chunks size align =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      exact ty_encode_union_ret T prog flds chunks size align _ hwf hv
    | .Enum variants dt disc size align =>
      cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
      rename_i discriminant data; dsimp only at hv
      cases hvar : variants.get discriminant with
      | none => rw [hvar] at hv; exact False.elim hv
      | some var =>
        rcases var with ⟨vty, vtagger⟩; rw [hvar] at hv
        have _hlt_ty : sizeOf vty < sizeOf (Ty.Enum variants dt disc size align) := by
          have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
          simp only [Variant.mk.sizeOf_spec, Ty.Enum.sizeOf_spec] at _hlt ⊢; omega
        obtain ⟨hvwf, val_al, hvlay⟩ := Ty.wf_enum T prog variants dt disc size align hwf discriminant ⟨vty, vtagger⟩ hvar
        obtain ⟨bytes0, hbytes0⟩ := ty_encode_exists T hwide prog vty data hvwf hv
        have hlen0 := Ty.encode_length prog vty data bytes0 size val_al hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr hbytes0)
        have htag := wf_enum_tagger T prog variants dt disc size align hwf discriminant vty vtagger hvar
        obtain ⟨res, hloop, _⟩ := forIn_enum_encode_loop T (Prov := Prov) size vtagger.entries vtagger.entries ⟨[], rfl⟩ htag bytes0 hlen0
        refine ⟨res, ?_⟩
        unfold Ty.encode
        split
        · rename_i heq_v; injection heq_v with hd hd2; subst hd hd2
          split
          · rename_i hnone; rw [hvar] at hnone; cases hnone
          · rename_i vty' vtagger' hvar'; rw [hvar] at hvar'; cases hvar'; rw [hbytes0]
            dsimp only [Specr.ITree.bind]; unfold encodeDiscriminant
            simp only [StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, forIn]
            change Specr.ITree.bind (Specr.ITree.bind (StateT.run (List.forIn'.loop (m := StateT (SpecList (AbstractByte Prov)) PanicM)
              vtagger.entries _ vtagger.entries () ⟨[], rfl⟩) bytes0) _) _ = _; erw [hloop]; rfl
        · rename_i habs; exact False.elim (habs _ _ rfl)
    | .Slice _ | .TraitObject _ => cases v <;> unfold ValueValid at hv <;> exact False.elim hv
  termination_by (sizeOf ty, 0)
  decreasing_by all_goals (apply Prod.Lex.left; first | exact _hlt_ty | (simp_wf; omega))

  theorem encodeTupleFields_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T)
      (prog : Program) {Prov : Type} (fields : List (Offset × Ty)) (vals : List (Value Prov))
      (bytes : SpecList (AbstractByte Prov))
      (hfwf : ∀ f ∈ fields, f.2.Wf T prog) (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
      (hbounds : ∀ f ∈ fields, ∀ sz al, f.2.layout? T = some (.Sized sz al) → f.1.raw + sz.raw ≤ bytes.length)
      (hval : TupleFieldsValid T prog vals fields) :
      ∃ res, Ty.encodeTupleFields T fields vals bytes = .ret res := by
    match fields, vals with
    | [], [] => unfold Ty.encodeTupleFields; exact ⟨bytes, rfl⟩
    | [], _ :: _ | _ :: _, [] => unfold TupleFieldsValid at hval; exact False.elim hval
    | (off, fty) :: fs, v :: vs =>
      unfold TupleFieldsValid at hval
      have hwf0 := hfwf (off, fty) (by simp); obtain ⟨fsz, fal, hlay0⟩ := hflay (off, fty) (by simp)
      obtain ⟨enc, henc⟩ := ty_encode_exists T hwide prog fty v hwf0 hval.1
      have helen := Ty.encode_length prog fty v enc fsz fal hwf0 hlay0 ((runPanic_eq_ok_iff _ _).mpr henc)
      have hbd0 := hbounds (off, fty) (by simp) fsz fal hlay0
      have hle : off.bytes.toNat + enc.length ≤ bytes.length := by
        simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast, helen] at hbd0 ⊢; omega
      have hw := writeSubsliceAtIndexM_eq_ret bytes enc off.bytes (Int.natCast_nonneg _) hle
      have hlen_w : (bytes.take off.bytes.toNat ++ enc ++ bytes.drop (off.bytes.toNat + enc.length)).length = bytes.length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      obtain ⟨res, hres⟩ := encodeTupleFields_exists T hwide prog fs vs _ (fun q hq => hfwf q (by simp [hq]))
        (fun q hq => hflay q (by simp [hq])) (fun q hq sz al hl => by rw [hlen_w]; exact hbounds q (by simp [hq]) sz al hl) hval.2
      refine ⟨res, ?_⟩; unfold Ty.encodeTupleFields; simp only [henc, hw, Bind.bind, Specr.ITree.bind]; exact hres
  termination_by (sizeOf fields, 0)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  theorem encodeArrayElems_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T)
      (prog : Program) {Prov : Type} (elem : Ty) (elem_size : Size) (elem_align : Align) (vals : List (Value Prov))
      (hwf : elem.Wf T prog) (helay : elem.layout? T = some (.Sized elem_size elem_align))
      (hval : ArrayElemsValid T prog elem vals) :
      ∃ res, Ty.encodeArrayElems T elem elem_size vals = .ret res := by
    match vals with
    | [] => unfold Ty.encodeArrayElems; exact ⟨[], rfl⟩
    | v :: vs =>
      unfold ArrayElemsValid at hval
      obtain ⟨enc, henc⟩ := ty_encode_exists T hwide prog elem v hwf hval.1
      have helen := Ty.encode_length prog elem v enc elem_size elem_align hwf helay ((runPanic_eq_ok_iff _ _).mpr henc)
      have hlen_b : (enc.len == elem_size.bytes) = true := by simp [SpecList.len, Size.bytes, helen]
      obtain ⟨rest, hrest⟩ := encodeArrayElems_exists T hwide prog elem elem_size elem_align vs hwf helay hval.2
      refine ⟨enc ++ rest, ?_⟩; unfold Ty.encodeArrayElems
      simp only [henc, assertM, hlen_b, ↓reduceIte, hrest, Bind.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.bind]
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

end LayoutAndEncode

end MiniRust.Iris

namespace MiniRust

mutual
  /-- Computable check that values of type `ty` contain no safe pointers (making `checkValueDerefLang` memory-free). -/
  def Ty.hasNoSafePtrs : Ty → _root_.Bool
    | .Int _ | .Bool | .Union _ _ _ _ => true
    | .Ptr ptr_ty => ptr_ty.safePointee.isNone
    | .PatternedPrim innerTy _ => innerTy.hasNoSafePtrs
    | .Tuple sized_fields _ none => Ty.hasNoSafePtrsFields sized_fields
    | .Tuple _ _ (some _) => false
    | .Array elem _ => elem.hasNoSafePtrs
    | .Enum ⟨entries⟩ _ _ _ _ => Ty.hasNoSafePtrsVariants entries
    | .Slice _ | .TraitObject _ => false
  termination_by ty => (sizeOf ty, 0)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  def Ty.hasNoSafePtrsFields : List (Offset × Ty) → _root_.Bool
    | [] => true
    | (_, fty) :: rest => fty.hasNoSafePtrs && Ty.hasNoSafePtrsFields rest
  termination_by fields => (sizeOf fields, 0)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  def Ty.hasNoSafePtrsVariants : List (_root_.Int × Variant) → _root_.Bool
    | [] => true
    | (_, ⟨vty, _⟩) :: rest => vty.hasNoSafePtrs && Ty.hasNoSafePtrsVariants rest
  termination_by vars => (sizeOf vars, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      apply Prod.Lex.left; simp_wf; omega
end

end MiniRust

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

section DerefCheckWP

private theorem hasNoSafePtrsVariants_get {variants : SpecMap _root_.Int Variant} {d : _root_.Int}
    {v : Variant} (h : variants.get d = some v) (hall : Ty.hasNoSafePtrsVariants variants.entries = true) :
    v.ty.hasNoSafePtrs = true := by
  cases variants with | mk entries =>
  have hall_mem : ∀ p ∈ entries, p.2.ty.hasNoSafePtrs = true := by
    intro p hp
    clear h; revert hall
    induction entries with
    | nil => cases hp
    | cons hd tl ih =>
      rcases hd with ⟨k, ⟨vty, vtag⟩⟩
      intro hall
      simp only [Ty.hasNoSafePtrsVariants, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hall.1
      · exact ih htl hall.2
  simp only [SpecMap.get] at h
  cases hfind : entries.find? (fun x => compare x.1 d == Ordering.eq) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h; cases h
    exact hall_mem p (List.mem_of_find?_eq_some hfind)

/-- Fractional or persistent allocation liveness witnessing in-bounds pointer offset / dereferenceability (NO byte ownership needed). -/
def ptr_inbounds_alive (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (offset : Int) (dq : DFrac) : IProp GF :=
  if offset = 0 then iprop(emp)
  else
    let beginAddr := if offset > 0 then ptr.addr else ptr.addr + offset
    let lenBytes := offset.natAbs
    iprop(∃ id kind base_addr alloc_sz alloc_al,
      ⌜ptr.provenance = some (id, ()) ∧
        0 ≤ beginAddr - base_addr ∧
        (beginAddr - base_addr) + (lenBytes : Int) ≤ alloc_sz.bytes⌝ ∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_alive (T := T) id kind alloc_sz dq)

theorem iwp_checkPtrDerefLang_nonSafe {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType)
    (hsp : ptr_ty.safePointee = none) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
  unfold GlobalEnv.checkPtrDerefLang; rw [hsp]
  rw [embedLangStep_pure]
  iintro _; iapply wpi_pure; itrivial

theorem iwp_checkPtrDerefLang_zst {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout ptr.metadata = .ret size)
    (hz : size.isZero = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
  iintro _
  unfold GlobalEnv.checkPtrDerefLang; rw [hsp]; dsimp only
  have h1 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure size := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz]; rfl
  rw [h1, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (triggerMem (.isDereferenceable ptr.thin_pointer size)))
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_isDereferenceable_zero (T := T) (H := langH T SpawnOblig NoErrPost)
    Ms Ms ptr.thin_pointer size hz)
  imodintro
  have htrue : (ensureElseUb true "Value::Ptr: non-dereferenceable safe pointer" : LangStepM (BasicMem T) Unit).run =
      .ret (.ok ()) := rfl
  rw [htrue, embedLangStep_ret_ok]
  iapply wpi_pure; itrivial

theorem iwp_checkPtrDerefLang_alive {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (dq : DFrac)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout ptr.metadata = .ret size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hge : 0 ≤ ptr.thin_pointer.addr - base_addr)
    (hle : (ptr.thin_pointer.addr - base_addr) + size.bytes ≤ alloc_sz.bytes) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_alive (T := T) id kind alloc_sz dq ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => alloc_alive (T := T) id kind alloc_sz dq }} := by
  iintro ⟨#Hinfo, Halive⟩
  unfold GlobalEnv.checkPtrDerefLang; rw [hsp]; dsimp only
  have h1 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure size := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz]; rfl
  rw [h1, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (triggerMem (.isDereferenceable ptr.thin_pointer size)))
  rw [embedLangStep_triggerMem]
  have htrue : (ensureElseUb true "Value::Ptr: non-dereferenceable safe pointer" : LangStepM (BasicMem T) Unit).run =
      .ret (.ok ()) := rfl
  by_cases hz : size.isZero = true
  · iapply (wpi_mem_isDereferenceable_zero (T := T) (H := langH T SpawnOblig NoErrPost)
      Ms Ms ptr.thin_pointer size hz)
    imodintro
    rw [htrue, embedLangStep_ret_ok]
    iapply wpi_pure; iexact Halive
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    iapply (wpi_mem_isDereferenceable_alive (T := T) (H := langH T SpawnOblig NoErrPost)
      Ms Ms ptr.thin_pointer size id kind base_addr alloc_sz alloc_al dq hnz hprov hge hle) $$ Hinfo Halive
    iintro Halive'
    imodintro
    rw [htrue, embedLangStep_ret_ok]
    iapply wpi_pure; iexact Halive'

theorem iwp_checkValueDerefLang_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (i : Int) (int_ty : IntType) (D : IProp GF) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Int i) (.Int int_ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D }} := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

theorem iwp_checkValueDerefLang_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (b : Bool) (D : IProp GF) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Bool b) .Bool).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D }} := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

theorem iwp_checkValueDerefLang_union {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (data : SpecList (SpecList (AbstractByte (BasicProvenance Unit))))
    (flds : SpecList (Offset × Ty)) (chunks : SpecList (Offset × Size)) (sz : Size) (al : Align) (D : IProp GF) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Union data) (.Union flds chunks sz al)).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D }} := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

theorem iwp_checkValueDerefLang_ptr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr ptr) (.Ptr ptr_ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  unfold GlobalEnv.checkValueDerefLang; exact h

theorem iwp_checkValueDerefLang_patterned {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) (innerTy : Ty) (pat : PrimPattern)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang val innerTy).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang val (.PatternedPrim innerTy pat)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hrun : (env.checkValueDerefLang val (.PatternedPrim innerTy pat)).run =
      (env.checkValueDerefLang val innerTy).run := by
    cases val <;> (conv => lhs; arg 1; unfold GlobalEnv.checkValueDerefLang)
  rw [hrun]; exact h

theorem iwp_checkValueDerefLang_tuple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (vals : SpecList (Value (BasicProvenance Unit)))
    (sized_fields : SpecList (Offset × Ty)) (layout : TupleHeadLayout)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ WPi (embedLangStep tid (env.checkTupleFieldsDerefLang vals sized_fields).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Tuple vals) (.Tuple sized_fields layout none)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  unfold GlobalEnv.checkValueDerefLang; exact h

theorem iwp_checkTupleFieldsDerefLang_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (D : IProp GF) :
    D ⊢ WPi (embedLangStep tid (env.checkTupleFieldsDerefLang [] []).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D }} := by
  iintro HD; unfold GlobalEnv.checkTupleFieldsDerefLang
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

theorem iwp_checkTupleFieldsDerefLang_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit)) (vs : List (Value (BasicProvenance Unit)))
    (off : Offset) (fty : Ty) (rest : List (Offset × Ty)) (D D' D'' : IProp GF)
    (h1 : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v fty).run) @>
      langH T SpawnOblig NoErrPost; Ms {{ fun () => D' }})
    (h2 : D' ⊢ WPi (embedLangStep tid (env.checkTupleFieldsDerefLang vs rest).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D'' }}) :
    D ⊢ WPi (embedLangStep tid (env.checkTupleFieldsDerefLang (v :: vs) ((off, fty) :: rest)).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D'' }} := by
  iintro HD; unfold GlobalEnv.checkTupleFieldsDerefLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := h1 $$ HD
  iapply wpi_wand $$ H1
  iintro %u HD'; cases u
  iapply h2 $$ HD'

theorem iwp_checkValueDerefLang_array {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (vals : SpecList (Value (BasicProvenance Unit))) (elem : Ty) (count : Int)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ WPi (embedLangStep tid (env.checkArrayValsDerefLang elem vals).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Tuple vals) (.Array elem count)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  unfold GlobalEnv.checkValueDerefLang; exact h

theorem iwp_checkArrayValsDerefLang_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (elem : Ty) (D : IProp GF) :
    D ⊢ WPi (embedLangStep tid (env.checkArrayValsDerefLang elem []).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D }} := by
  iintro HD; unfold GlobalEnv.checkArrayValsDerefLang
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

theorem iwp_checkArrayValsDerefLang_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (elem : Ty) (v : Value (BasicProvenance Unit))
    (vs : List (Value (BasicProvenance Unit))) (D D' D'' : IProp GF)
    (h1 : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v elem).run) @>
      langH T SpawnOblig NoErrPost; Ms {{ fun () => D' }})
    (h2 : D' ⊢ WPi (embedLangStep tid (env.checkArrayValsDerefLang elem vs).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D'' }}) :
    D ⊢ WPi (embedLangStep tid (env.checkArrayValsDerefLang elem (v :: vs)).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D'' }} := by
  iintro HD; unfold GlobalEnv.checkArrayValsDerefLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := h1 $$ HD
  iapply wpi_wand $$ H1
  iintro %u HD'; cases u
  iapply h2 $$ HD'

theorem iwp_checkValueDerefLang_enum {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator) (sz : Size) (al : Align)
    (vty : Ty) (vtagger : SpecMap Offset (IntType × Int)) (D : IProp GF) (Φ : Unit → IProp GF)
    (hvar : variants.get d = some ⟨vty, vtagger⟩)
    (h : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang data vty).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Variant d data) (.Enum variants dt disc sz al)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hrun : (env.checkValueDerefLang (.Variant d data) (.Enum variants dt disc sz al)).run =
      (env.checkValueDerefLang data vty).run := by
    conv => lhs; arg 1; unfold GlobalEnv.checkValueDerefLang
    split
    · simp_all
    · next v' hvar' => rw [hvar] at hvar'; cases hvar'; rfl
  rw [hrun]; exact h

mutual
  theorem iwp_checkValueDerefLang_of_noSafePtrs {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
      (env : GlobalEnv (BasicMem T))
      (val : Value (BasicProvenance Unit)) (ty : Ty)
      (hno : ty.hasNoSafePtrs = true) :
      val_valid T env val ty ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang val ty).run) @>
          langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
    match ty with
    | .Int int_ty =>
      cases val <;> simp only [val_valid]
      case Int i =>
        iintro _; iapply (iwp_checkValueDerefLang_int SpawnOblig TermPost tid env i int_ty iprop(emp)); itrivial
      all_goals (iintro %hf; cases hf)
    | .Bool =>
      cases val <;> simp only [val_valid]
      case Bool b =>
        iintro _; iapply (iwp_checkValueDerefLang_bool SpawnOblig TermPost tid env b iprop(emp)); itrivial
      all_goals (iintro %hf; cases hf)
    | .Union fields chunks sz al =>
      cases val <;> simp only [val_valid]
      case Union chunk_data =>
        iintro _; iapply (iwp_checkValueDerefLang_union SpawnOblig TermPost tid env chunk_data fields chunks sz al iprop(emp)); itrivial
      all_goals (iintro %hf; cases hf)
    | .Ptr ptr_ty =>
      cases val <;> simp only [val_valid]
      case Ptr ptr =>
        simp only [Ty.hasNoSafePtrs, Option.isNone_iff_eq_none] at hno
        iintro _
        iapply (iwp_checkValueDerefLang_ptr SpawnOblig TermPost tid env ptr ptr_ty iprop(emp) (fun () => iprop(emp))
          (iwp_checkPtrDerefLang_nonSafe SpawnOblig TermPost tid env ptr ptr_ty hno))
        itrivial
      all_goals (iintro %hf; cases hf)
    | .PatternedPrim innerTy pat =>
      conv => lhs; unfold val_valid
      iintro ⟨Hv, _⟩
      simp only [Ty.hasNoSafePtrs] at hno
      iapply (iwp_checkValueDerefLang_patterned SpawnOblig TermPost tid env val innerTy pat _ _
        (iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig TermPost tid env val innerTy hno))
      iexact Hv
    | .Tuple sized_fields layout none =>
      cases val <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨_, Hfs⟩
        simp only [Ty.hasNoSafePtrs] at hno
        iapply (iwp_checkValueDerefLang_tuple SpawnOblig TermPost tid env vals sized_fields layout _ _
          (iwp_checkTupleFieldsDerefLang_of_noSafePtrs SpawnOblig TermPost tid env vals sized_fields hno))
        iexact Hfs
      all_goals (iintro %hf; cases hf)
    | .Tuple _ _ (some _) | .Slice _ | .TraitObject _ =>
      simp only [Ty.hasNoSafePtrs] at hno; cases hno
    | .Array elem count =>
      cases val <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨_, Hes⟩
        simp only [Ty.hasNoSafePtrs] at hno
        iapply (iwp_checkValueDerefLang_array SpawnOblig TermPost tid env vals elem count _ _
          (iwp_checkArrayValsDerefLang_of_noSafePtrs SpawnOblig TermPost tid env elem vals hno))
        iexact Hes
      all_goals (iintro %hf; cases hf)
    | .Enum variants dt disc sz al =>
      cases val <;> simp only [val_valid]
      case Variant d data =>
        cases hvar : variants.get d with
        | none => iintro %hf; cases hf
        | some var =>
          rcases var with ⟨vty, vtagger⟩
          have _hlt : sizeOf vty < sizeOf variants := by
            have h0 := SpecMap.get_sizeOf_lt variants d hvar
            simp only [Variant.mk.sizeOf_spec] at h0; omega
          unfold Ty.hasNoSafePtrs at hno
          have hvty : vty.hasNoSafePtrs = true := hasNoSafePtrsVariants_get hvar hno
          exact iwp_checkValueDerefLang_enum SpawnOblig TermPost tid env d data variants dt disc sz al vty vtagger _ _ hvar
            (iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig TermPost tid env data vty hvty)
      all_goals (iintro %hf; cases hf)
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  theorem iwp_checkTupleFieldsDerefLang_of_noSafePtrs {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
      (env : GlobalEnv (BasicMem T))
      (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty))
      (hno : Ty.hasNoSafePtrsFields fields = true) :
      tuple_fields_valid T env vals fields ⊢
        WPi (embedLangStep tid (env.checkTupleFieldsDerefLang vals fields).run) @>
          langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
    match vals, fields with
    | [], [] =>
      iintro _; iapply (iwp_checkTupleFieldsDerefLang_nil SpawnOblig TermPost tid env iprop(emp)); itrivial
    | [], _ :: _ | _ :: _, [] => simp only [tuple_fields_valid]; iintro %hf; cases hf
    | v :: vs, (off, fty) :: rest =>
      simp only [tuple_fields_valid]
      simp only [Ty.hasNoSafePtrsFields, Bool.and_eq_true] at hno
      iintro ⟨Hv, Hrest⟩
      iapply (iwp_checkTupleFieldsDerefLang_cons SpawnOblig TermPost tid env v vs off fty rest
        (iprop(val_valid T env v fty ∗ tuple_fields_valid T env vs rest))
        (tuple_fields_valid T env vs rest) iprop(emp)
        (by
          iintro ⟨Hv', Hrest'⟩
          ihave H1 := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := Ms) env v fty hno.1 $$ Hv'
          iapply wpi_wand $$ H1
          iintro %u _; cases u; iexact Hrest')
        (iwp_checkTupleFieldsDerefLang_of_noSafePtrs SpawnOblig TermPost tid env vs rest hno.2))
      isplitl [Hv]; · iexact Hv
      · iexact Hrest
  termination_by (sizeOf fields, 0)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  theorem iwp_checkArrayValsDerefLang_of_noSafePtrs {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
      (env : GlobalEnv (BasicMem T))
      (elem : Ty) (vals : List (Value (BasicProvenance Unit)))
      (hno : elem.hasNoSafePtrs = true) :
      array_elems_valid T env elem vals ⊢
        WPi (embedLangStep tid (env.checkArrayValsDerefLang elem vals).run) @>
          langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
    match vals with
    | [] =>
      iintro _; iapply (iwp_checkArrayValsDerefLang_nil SpawnOblig TermPost tid env elem iprop(emp)); itrivial
    | v :: vs =>
      simp only [array_elems_valid]
      iintro ⟨Hv, Hrest⟩
      iapply (iwp_checkArrayValsDerefLang_cons SpawnOblig TermPost tid env elem v vs
        (iprop(val_valid T env v elem ∗ array_elems_valid T env elem vs))
        (array_elems_valid T env elem vs) iprop(emp)
        (by
          iintro ⟨Hv', Hrest'⟩
          ihave H1 := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := Ms) env v elem hno $$ Hv'
          iapply wpi_wand $$ H1
          iintro %u _; cases u; iexact Hrest')
        (iwp_checkArrayValsDerefLang_of_noSafePtrs SpawnOblig TermPost tid env elem vs hno))
      isplitl [Hv]; · iexact Hv
      · iexact Hrest
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

end DerefCheckWP

section PlacePointsToWP

private instance instLawfulBEqBasicProv : LawfulBEq (BasicProvenance Unit) where
  rfl {a} := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    change (x == x) && true = true; simp
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨xa⟩, ⟨⟩⟩; rcases b with ⟨⟨xb⟩, ⟨⟩⟩
    have heq : ((xa == xb) && true) = true := h
    simp only [Bool.and_true, beq_iff_eq] at heq; cases heq; rfl

private theorem beq_eq_of_lawful {α : Type} (b1 b2 : BEq α)
    (h1 : @LawfulBEq α b1) (h2 : @LawfulBEq α b2) : b1 = b2 := by
  cases b1 with | mk f1 => cases b2 with | mk f2 =>
  congr 1; funext a b; apply Bool.eq_iff_iff.mpr
  exact (@beq_iff_eq α ⟨f1⟩ h1 a b).trans (@beq_iff_eq α ⟨f2⟩ h2 a b).symm

theorem place_pts_to_uninit (T : Type) [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩
  iexists bs; iexact Hraw

private theorem place_pts_raw_unfold (T : Type) [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      iprop(∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ size, ∃ align,
        ⌜p.aligned = true ∧
          p.ptr.thin_pointer.provenance = some (id, ()) ∧
          off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
          ty.layout? T = some (.Sized size align) ∧
          ty.layout T = .ret (.Sized size align) ∧
          align.isAligned p.ptr.thin_pointer.addr = true ∧
          bs.length = size.bytesNat⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off dq bs) := by
  unfold place_pts_raw; exact .rfl

private def typedLoadCont {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ty : Ty)
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) :
    LangStepM (BasicMem T) (Value (BasicProvenance Unit)) := do
  match ← liftM (OptionT.run (Ty.decode T ty bytes)) with
  | some val =>
    liftM (env.checkValue val ty)
    env.checkValueDerefLang val ty
    return val
  | none =>
    throwUb s!"load at type {reprStr ty} but the data in memory violates the language invariant"

private theorem typedLoadLang_eq_of_layout {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (size : Size) (align : Align) (hlay : ty.layout T = .ret (.Sized size align)) :
    env.typedLoadLang ptr ty Align.ONE .None =
      (triggerMem (.load ptr size Align.ONE .None) >>= typedLoadCont env ty) := by
  unfold GlobalEnv.typedLoadLang typedLoadCont
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) ty) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized size align) "the callers ensure `ty` is sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  rw [h1, pure_bind, h2, pure_bind]
  congr 1; funext bytes; congr 1
  · have hbeq : @instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _) =
        (inferInstance : BEq (BasicProvenance Unit)) :=
      beq_eq_of_lawful _ _ inferInstance instLawfulBEqBasicProv
    simp only [Memory.T, Memory.Provenance] at *
    rw [hbeq]
  · funext opt; cases opt <;> rfl

private theorem typedLoadCont_decode_some_run_eq {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ty : Ty)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit))
    (hdec : OptionT.run (Ty.decode T ty bs) = .ret (some v))
    (hck : (env.checkValue v ty).run = .ret (.ok ())) :
    (typedLoadCont env ty bs).run = (do env.checkValueDerefLang v ty; return v).run := by
  unfold typedLoadCont
  have h1 : (liftM (OptionT.run (Ty.decode T ty bs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = pure (some v) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (OptionT.run (Ty.decode T ty bs))) = _; rw [hdec]; rfl
  have h2 : (liftM (env.checkValue v ty) : LangStepM (BasicMem T) Unit) = pure () := by
    change Specr.ITree.liftPanic (ExceptT.run (env.checkValue v ty)) = _; rw [hck]; rfl
  rw [h1, pure_bind]; dsimp only; rw [h2, pure_bind]

/-- Typed memory load WP rule for arbitrary `dq : DFrac`, threading a framed dereferenceability side condition `D`. -/
theorem iwp_placeLoad {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (D : IProp GF)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    place_pts T env p dq v ty ∗ D ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ place_pts T env p dq v ty ∗ D }} := by
  iintro ⟨Hp, HD⟩
  icases (place_pts_decode T env p dq v ty hwf) $$ Hp with ⟨%bs, ⟨%henc, %hdec⟩, Hraw, #Hv⟩
  ihave %hck := val_valid_checkValue env v ty $$ Hv
  icases (place_pts_raw_unfold T env p dq bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
  rw [placeLoadLang_aligned _ _ _ hpa, typedLoadLang_eq_of_layout env p.ptr.thin_pointer ty size align hlay_ret]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤
    (triggerMem (.load p.ptr.thin_pointer size Align.ONE .None)))
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_load_na (T := T) (H := langH T SpawnOblig NoErrPost) ⊤
    p.ptr.thin_pointer size Align.ONE)
  unfold basicMem_load_spec
  isplitr; · ipureintro; exact hal1
  have hcont : alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      val_valid T env v ty -∗
      alloc_slice_pts (T := T) id off dq bs -∗ D -∗
      |={⊤}=> WPi (embedLangStep tid (typedLoadCont env ty bs).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ place_pts T env p dq v ty ∗ D }} := by
    iintro #Hinfo' #Hv' Hsl HD'
    imodintro
    rw [typedLoadCont_decode_some_run_eq env ty bs v hdec hck]
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.checkValueDerefLang v ty))
    ihave Hdf := hDeref $$ HD'
    iapply wpi_wand $$ Hdf
    iintro %u HD_f; cases u
    rw [embedLangStep_pure]
    iapply wpi_pure
    isplitr; · ipureintro; rfl
    isplitl [Hsl]
    · unfold place_pts place_pts_raw
      iexists bs; isplitr; · ipureintro; exact henc
      isplitl [Hsl]
      · iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
        isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
        isplitr; · iexact Hinfo'
        iexact Hsl
      · iexact Hv'
    · iexact HD_f
  by_cases hz : size.isZero = true
  · have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by simp [Size.isZero, Size.bytesNat] at hz ⊢; omega))
    ileft; isplitr; · ipureintro; exact hz
    subst hbs_nil
    iapply hcont $$ Hinfo Hv Hslice HD
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, dq, bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hsl
    iapply hcont $$ Hinfo Hv Hsl HD

/-- Convenience `iwp_placeLoad` for types with `ty.hasNoSafePtrs = true` (requiring `emp`). -/
theorem iwp_placeLoad_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    place_pts T env p dq v ty ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ place_pts T env p dq v ty }} := by
  iintro Hp
  icases (show place_pts T env p dq v ty ⊢@{IProp GF}
      place_pts T env p dq v ty ∗ val_valid T env v ty from by
    unfold place_pts; iintro ⟨%bs, %henc, Hraw, #Hv⟩
    isplitl [Hraw]
    · iexists bs; isplitr; · ipureintro; exact henc
      isplitl [Hraw]
      · iexact Hraw
      · iexact Hv
    · iexact Hv) $$ Hp with ⟨Hp', #Hv⟩
  ihave Hwp := iwp_placeLoad SpawnOblig TermPost tid env p dq v ty (val_valid T env v ty) hwf
    (by
      iintro #Hv'
      ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv'
      iapply wpi_wand $$ Hdf
      iintro %u _; cases u; iexact Hv') $$ [Hp']
  · isplitl [Hp']
    · iexact Hp'
    · iexact Hv
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hp'', _⟩
  isplitr; · ipureintro; exact hres
  iexact Hp''

private theorem typedStoreLang_eq_bind_enc {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (val : Value (BasicProvenance Unit)) (ty : Ty)
    (new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (henc : Ty.encode T ty val = .ret new_bs) :
    env.typedStoreLang ptr val ty Align.ONE .None =
      (liftM (ResultPanicM.isOk (env.checkValue val ty)) >>= fun ok =>
        (liftM (assertM ok "trying to store ill-formed value for type") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        triggerMem (.store ptr new_bs Align.ONE .None)) := by
  unfold GlobalEnv.typedStoreLang
  congr 1; funext ok; congr 1; funext _
  have h1 : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T)) ty val) :
      LangStepM (BasicMem T) (SpecList (AbstractByte (Memory.Provenance (BasicMem T))))) = pure new_bs := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.encode T ty val)) = _
    rw [henc]; rfl
  rw [h1, pure_bind]

/-- Typed store WP given an explicit encoding `new_bs` and full ownership `place_pts_raw`. -/
theorem iwp_placeStore_raw_enc {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (old_bs new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog)
    (henc : Ty.encode T ty v = .ret new_bs) :
    val_valid T env v ty ∗ place_pts_raw T env p (.own 1) old_bs ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(place_pts_raw T env p (.own 1) new_bs ty ∗ val_valid T env v ty) }} := by
  iintro ⟨#Hv, Hraw⟩
  ihave %hisok := val_valid_isOk env v ty $$ Hv
  icases (place_pts_raw_unfold T env p (.own 1) old_bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  have hnew_len : new_bs.length = size.bytesNat := by
    have h1 := Ty.encode_length env.prog ty v new_bs size align hwf hlay_opt ((runPanic_eq_ok_iff _ _).mpr henc)
    exact h1.trans rfl
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
  have hisok_lift : (liftM (ResultPanicM.isOk (env.checkValue v ty)) : LangStepM (BasicMem T) Bool) =
      Pure.pure true := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hisok]; rfl
  have hassert : (liftM (assertM true "trying to store ill-formed value for type") :
      LangStepM (BasicMem T) Unit) = pure () := rfl
  rw [placeStoreLang_aligned _ _ _ _ hpa, typedStoreLang_eq_bind_enc env p.ptr.thin_pointer v ty new_bs henc,
    hisok_lift, pure_bind, hassert, pure_bind, embedLangStep_triggerMem]
  iapply (wpi_mem_store_na (T := T) (H := langH T SpawnOblig TermPost) ⊤
    p.ptr.thin_pointer new_bs Align.ONE)
  unfold basicMem_store_spec
  isplitr; · ipureintro; exact hal1
  by_cases hnil : new_bs = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [← hnew_len, hnil]; rfl))
    ileft; isplitr; · ipureintro; exact hnil
    subst hnil hold_nil
    imodintro
    isplitl [Hslice]
    · unfold place_pts_raw
      iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr; · iexact Hinfo
      iexact Hslice
    · iexact Hv
  · iright; isplitr; · ipureintro; exact hnil
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen.trans hnew_len.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    imodintro
    isplitl [Hslice']
    · unfold place_pts_raw
      iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hnew_len⟩
      isplitr; · iexact Hinfo
      iexact Hslice'
    · iexact Hv

/-- Typed memory store WP from `val_valid` and raw `place_pts_raw` with full ownership `.own 1`. -/
theorem iwp_placeStore_raw {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_raw T env p (.own 1) old_bs ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => place_pts T env p (.own 1) v ty }} := by
  iintro ⟨Hv, Hraw⟩
  icases (val_valid_imp_ValueValid T env v ty) $$ Hv with ⟨%hvv, Hv⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty v hwf hvv
  ihave Hwp := iwp_placeStore_raw_enc SpawnOblig TermPost tid env p old_bs new_bs v ty hwf henc $$ [Hv Hraw]
  · isplitl [Hv]; · iexact Hv
    · iexact Hraw
  iapply wpi_wand $$ Hwp
  iintro %u ⟨Hraw', Hv'⟩; cases u
  unfold place_pts
  iexists new_bs; isplitr; · ipureintro; exact henc
  isplitl [Hraw']; · iexact Hraw'
  · iexact Hv'

/-- Typed memory store WP from uninitialized `place_pts_uninit` with full ownership `.own 1`. -/
theorem iwp_placeStore_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_uninit T env p (.own 1) ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => place_pts T env p (.own 1) v ty }} := by
  iintro ⟨Hv, Huninit⟩
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(∃ old_bs, place_pts_raw T env p (.own 1) old_bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%old_bs, Hraw⟩
  iapply (iwp_placeStore_raw hwide SpawnOblig TermPost tid env p old_bs v ty hwf) $$ [Hv Hraw]
  isplitl [Hv]; · iexact Hv
  · iexact Hraw

/-- Typed memory store WP overwriting an existing `place_pts` with full ownership `.own 1`. -/
theorem iwp_placeStore {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (v_old v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts T env p (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => place_pts T env p (.own 1) v ty }} := by
  iintro ⟨Hv, Hpts⟩
  ihave Huninit := place_pts_to_uninit T env p (.own 1) v_old ty $$ Hpts
  iapply (iwp_placeStore_uninit hwide SpawnOblig TermPost tid env p v ty hwf) $$ [Hv Huninit]
  isplitl [Hv]; · iexact Hv
  · iexact Huninit

/-- Typed memory store WP returning both `place_pts` and a duplicate `val_valid` token. -/
theorem iwp_placeStore_valid {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (v_old v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts T env p (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(place_pts T env p (.own 1) v ty ∗ val_valid T env v ty) }} := by
  iintro ⟨#Hv, Hpts⟩
  ihave Hwp := iwp_placeStore hwide SpawnOblig TermPost tid env p v_old v ty hwf $$ [Hpts]
  · isplitr; · iexact Hv
    · iexact Hpts
  iapply wpi_wand $$ Hwp
  iintro %u Hpts'; cases u
  isplitl [Hpts']; · iexact Hpts'
  · iexact Hv

end PlacePointsToWP

section PlaceAndValueExprWP

theorem iwp_ptrOffsetInboundsLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (offset : Int) (dq : DFrac)
    (hoff : SpecInt.inBounds offset .Signed (Target.ptrSize T) = true)
    (hres : SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize T) = true) :
    ptr_inbounds_alive T ptr offset dq ⊢
      WPi (embedLangStep tid (env.ptrOffsetInboundsLang ptr offset).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ p', ⌜p' = { addr := ptr.addr + offset, provenance := ptr.provenance }⌝ ∗
          ptr_inbounds_alive T ptr offset dq }} := by
  iintro Halive
  have ha1 : (liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize (Memory.T (BasicMem T))))
      "ptr_offset_inbounds: offset out of isize") : LangStepM (BasicMem T) Unit) = pure () := by
    simp [Memory.T, hoff, assertM]
  have ha2 : (liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize (Memory.T (BasicMem T))))
      "ptr_offset_inbounds: ptr + offset out of usize") : LangStepM (BasicMem T) Unit) = pure () := by
    simp [Memory.T, hres, assertM]
  have htail : ∀ (m : LangStepM (BasicMem T) Unit),
      (m >>= fun _ =>
        (liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize (Memory.T (BasicMem T))))
          "ptr_offset_inbounds: offset out of isize") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        (liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize (Memory.T (BasicMem T))))
          "ptr_offset_inbounds: ptr + offset out of usize") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))) =
      (m >>= fun _ =>
        pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))) := by
    intro m; congr 1; funext _; rw [ha1, pure_bind, ha2, pure_bind]
  by_cases hz : offset = 0
  · subst hz
    have hgt : ¬ ((0 : Int) > 0) := by omega
    have hsz : Size.fromBytes 0 = some ⟨0⟩ := by simp [Size.fromBytes]
    have hrun : (env.ptrOffsetInboundsLang ptr 0).run =
        (triggerMem (.dereferenceable { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩) >>= fun _ =>
          pure ({ addr := ptr.addr + 0, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))).run := by
      unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang
      rw [htail]; simp [hgt, Option.unwrapM, hsz]
    rw [hrun]
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
      (triggerMem (.dereferenceable { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩)))
    rw [embedLangStep_triggerMem]
    iapply (wpi_mem_dereferenceable_zero (T := T) (H := langH T SpawnOblig NoErrPost)
      Ms Ms { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩ rfl)
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    isplitr; · ipureintro; rfl
    iexact Halive
  · unfold ptr_inbounds_alive; simp only [hz, ↓reduceIte]
    icases Halive with ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hprov, %hge, %hle⟩, #Hinfo, Halive⟩
    by_cases hpos : offset > 0
    · have hsz : Size.fromBytes offset = some ⟨offset.toNat⟩ := by simp [Size.fromBytes]; omega
      have hnz : (⟨offset.toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
      have hrun : (env.ptrOffsetInboundsLang ptr offset).run =
          (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩) >>= fun () =>
            pure { addr := ptr.addr + offset, provenance := ptr.provenance }).run := by
        unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang
        rw [htail]; simp [hpos, Option.unwrapM, hsz, pure_bind]
      rw [hrun]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
        (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩)))
      rw [embedLangStep_triggerMem]
      have hlen_pos : (⟨offset.toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
        simp only [Size.bytes, Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ offset)]
        exact Int.toNat_of_nonneg (by omega : 0 ≤ offset)
      iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T SpawnOblig NoErrPost)
        Ms Ms ptr ⟨offset.toNat⟩ id kind base_addr alloc_sz alloc_al dq hnz hprov
        (by simpa [hpos] using hge) (by rw [hlen_pos]; simpa [hpos] using hle)) $$ Hinfo Halive
      iintro Halive'
      imodintro
      rw [embedLangStep_pure]
      iapply wpi_pure
      isplitr; · ipureintro; rfl
      iexists id, kind, base_addr, alloc_sz, alloc_al
      isplitr; · ipureintro; exact ⟨hprov, hge, hle⟩
      isplitr; · iexact Hinfo
      iexact Halive'
    · have hneg : offset < 0 := by omega
      have hsz : Size.fromBytes (-offset) = some ⟨(-offset).toNat⟩ := by simp [Size.fromBytes]; omega
      have hnz : (⟨(-offset).toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
      have hrun : (env.ptrOffsetInboundsLang ptr offset).run =
          (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩) >>=
            fun () => pure { addr := ptr.addr + offset, provenance := ptr.provenance }).run := by
        unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang
        rw [htail]; simp [hpos, Option.unwrapM, hsz, pure_bind]
      rw [hrun]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
        (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩)))
      rw [embedLangStep_triggerMem]
      have hlen_neg : (⟨(-offset).toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
        simp only [Size.bytes, Int.ofNat_natAbs_of_nonpos (by omega : offset ≤ 0)]
        exact Int.toNat_of_nonneg (by omega : 0 ≤ -offset)
      iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T SpawnOblig NoErrPost)
        Ms Ms { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩
        id kind base_addr alloc_sz alloc_al dq hnz hprov
        (by simpa [hpos] using hge) (by rw [hlen_neg]; simpa [hpos] using hle)) $$ Hinfo Halive
      iintro Halive'
      imodintro
      rw [embedLangStep_pure]
      iapply wpi_pure
      isplitr; · ipureintro; rfl
      iexists id, kind, base_addr, alloc_sz, alloc_al
      isplitr; · ipureintro; exact ⟨hprov, hge, hle⟩
      isplitr; · iexact Hinfo
      iexact Halive'

theorem iwp_evalPlace_local {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (name : LocalName) (frame : StackFrame (BasicMem T)) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit))
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalPlaceLang env (.Local name)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), self)⌝ }} := by
  rw [evalPlaceLang_local _ _ _ _ _ _ hcur hfty hget, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

theorem iwp_evalPlace_deref_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr) (ty : Ty)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, opTy), th1) => iprop(∃ ptr ptr_type tyLay tyAlign,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = none ∧
          ty.layout T = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
        Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Deref operand ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalValueLang env operand))
  ihave H1 := hval $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%ptr, %ptr_type, %tyLay, %tyAlign, ⟨%hv, %ho, %hsafe, %hlay, %hal⟩, HΦ⟩
  rcases res with ⟨⟨val, opTy⟩, th1⟩
  subst hv ho
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have hl2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM (BasicMem T) Align) = pure tyAlign := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (env.computeAlign tyLay ptr.metadata)) = _; rw [hal]; rfl
  dsimp only; rw [hsafe]; dsimp only; rw [hl1, pure_bind, hl2, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalPlace_deref_safe {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr) (ty : Ty)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, opTy), th1) => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign dq,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
          env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧
          pAlign.isAligned ptr.thin_pointer.addr = true ∧
          env.computeSize pointee.layout ptr.metadata = .ret pSize ∧
          ty.layout T = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
        ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ∗
        (ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq -∗
          Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Deref operand ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalValueLang env operand))
  ihave H1 := hval $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%ptr, %ptr_type, %pointee, %pAlign, %pSize, %tyLay, %tyAlign, %dq,
    ⟨%hv, %ho, %hsafe, %hpal, %hpal_ok, %hpsz, %hlay, %hal⟩, Halive, Hwand⟩
  rcases res with ⟨⟨val, opTy⟩, th1⟩
  subst hv ho
  have h1 : (liftM (env.computeAlign pointee.layout ptr.metadata) : LangStepM (BasicMem T) Align) = pure pAlign := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hpal]; rfl
  have h2 : (liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr) "evalPlace Deref: unaligned safe pointer") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hpal_ok, assertM]
  have h3 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure pSize := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hpsz]; rfl
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have hl2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM (BasicMem T) Align) = pure tyAlign := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (env.computeAlign tyLay ptr.metadata)) = _; rw [hal]; rfl
  dsimp only; rw [hsafe]; dsimp only; rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  have htail : ∀ (k : Unit → LangStepM (BasicMem T) ((Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T))),
      (k = fun _ => do
        let tyLay' ← liftM (ty.layout (Memory.T (BasicMem T)))
        let tyAlign' ← liftM (env.computeAlign tyLay' ptr.metadata)
        pure (({ ptr := ptr, aligned := tyAlign'.isAligned ptr.thin_pointer.addr }, ty), th1)) →
      (triggerMem (.dereferenceable ptr.thin_pointer pSize) >>= k : LangStepM (BasicMem T) _).run =
      (triggerMem (.dereferenceable ptr.thin_pointer pSize) >>= fun () =>
        pure (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1) :
          LangStepM (BasicMem T) _).run := by
    intro k hk; subst hk; congr 2; funext _; rw [hl1, pure_bind, hl2, pure_bind]
  rw [htail _ rfl]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (triggerMem (.dereferenceable ptr.thin_pointer pSize)))
  rw [embedLangStep_triggerMem]
  by_cases hzp : pSize.isZero = true
  · iapply (wpi_mem_dereferenceable_zero (T := T) (H := langH T SpawnOblig NoErrPost)
      Ms Ms ptr.thin_pointer pSize hzp)
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    iapply Hwand $$ Halive
  · have hnz : pSize.isZero = false := Bool.eq_false_iff.mpr hzp
    have hne0 : pSize.bytes ≠ 0 := by simp [Size.isZero, Size.bytes] at hzp ⊢; omega
    have hpos : pSize.bytes > 0 := by simp [Size.isZero, Size.bytes] at hzp ⊢; omega
    unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]
    icases Halive with ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al,
      ⟨%hprov, %hge, %hle⟩, #Hinfo, Halive⟩
    iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T SpawnOblig NoErrPost)
      Ms Ms ptr.thin_pointer pSize id kind base_addr alloc_sz alloc_al dq hnz hprov hge
      (by simpa [Size.bytes] using hle)) $$ Hinfo Halive
    iintro Halive'
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    iapply Hwand
    iexists id, kind, base_addr, alloc_sz, alloc_al
    isplitr; · ipureintro; exact ⟨hprov, hge, hle⟩
    isplitr; · iexact Hinfo
    iexact Halive'

theorem iwp_evalPlace_field {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (field : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env rootExpr).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((root, ty), th1) => iprop(∃ sized_fields headLay unsized offset field_ty tyLay totalSize fieldLay dq,
        ⌜ty = .Tuple sized_fields headLay unsized ∧
          field ≥ 0 ∧ field < SpecList.len sized_fields ∧
          SpecList.indexAtM sized_fields field = .ret (offset, field_ty) ∧
          ty.layout T = .ret tyLay ∧ env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
          offset ≤ totalSize ∧ field_ty.layout T = .ret fieldLay ∧
          SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
          let ptr_off : ThinPointer (BasicProvenance Unit) :=
            { addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance }
          let ptr' := if !fieldLay.isSized then ptr_off.widen root.ptr.metadata else ptr_off.widen none
          Φ (({ root with ptr := ptr' }, field_ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Field rootExpr field)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalPlaceLang env rootExpr))
  ihave H1 := hroot $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%sized_fields, %headLay, %unsized, %offset, %field_ty, %tyLay, %totalSize, %fieldLay, %dq,
    ⟨%hty, %hge, %hlt, %hidx, %hlay, %hsz, %hle, %hflay, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  rcases res with ⟨⟨root, ty⟩, th1⟩
  subst hty
  have hcond : (field ≥ 0 && field < SpecList.len sized_fields) = true := by simp [hge, hlt]
  have h0 : (liftM (SpecList.indexAtM sized_fields field) : LangStepM (BasicMem T) (Offset × Ty)) =
      pure (offset, field_ty) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hidx]; rfl
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Tuple sized_fields headLay unsized)) :
      LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.layout T _)) = _; rw [hlay]; rfl
  have h2 : (liftM (env.computeSize tyLay root.ptr.metadata) : LangStepM (BasicMem T) Size) = pure totalSize := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (env.computeSize tyLay root.ptr.metadata)) = _; rw [hsz]; rfl
  have h3 : (liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
  have h4 : (liftM (field_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure fieldLay := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (field_ty.layout T)) = _; rw [hflay]; rfl
  dsimp only; rw [hcond]; simp only [↓reduceIte]; rw [h0, pure_bind]
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes))
  ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := Ms) env
    root.ptr.thin_pointer offset.bytes dq hinb_off hinb_res $$ Hslice
  iapply wpi_wand $$ H2
  iintro %p' ⟨%hp', Hslice'⟩
  subst hp'
  rw [h4, pure_bind, embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Hslice'

theorem iwp_evalPlace_index {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env rootExpr).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((root, ty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env indexExpr).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((idxVal, _), th2) => iprop(∃ elem_ty count index elemLay elem_size offset tyLay totalSize dq,
            ⌜ty = .Array elem_ty count ∧ idxVal = .Int index ∧ 0 ≤ index ∧ index < count ∧
              elem_ty.layout T = .ret elemLay ∧
              elemLay.expectSize "WF ensures array & slice elements are sized" = .ret elem_size ∧
              elem_size.mulM index = .ret offset ∧
              ty.layout T = .ret tyLay ∧ env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
              offset ≤ totalSize ∧
              SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
            (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
              let ptr' : ThinPointer (BasicProvenance Unit) :=
                { addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance }
              Φ (({ root with ptr := ptr'.widen none }, elem_ty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Index rootExpr indexExpr)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalPlaceLang env rootExpr))
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hstep1
  rcases res1 with ⟨⟨root, ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th1.evalValueLang env indexExpr))
  iapply wpi_wand $$ Hstep1
  iintro %res2 ⟨%elem_ty, %count, %index, %elemLay, %elem_size, %offset, %tyLay, %totalSize, %dq,
    ⟨%hty, %hidx, %hge, %hlt, %helay, %hesz, %hmul, %hlay, %hsz, %hle, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  rcases res2 with ⟨⟨idxVal, _⟩, th2⟩
  subst hty hidx
  have h0 : (decide (index < 0) || decide (index ≥ count)) = false := by simp; omega
  have h1 : (liftM (elem_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure elemLay := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (elem_ty.layout T)) = _; rw [helay]; rfl
  have h2 : (liftM (elemLay.expectSize "WF ensures array & slice elements are sized") :
      LangStepM (BasicMem T) Size) = pure elem_size := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hesz]; rfl
  have h3 : (liftM (elem_size.mulM index) : LangStepM (BasicMem T) Size) = pure offset := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hmul]; rfl
  have h4 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Array elem_ty count)) :
      LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.layout T _)) = _; rw [hlay]; rfl
  have h5 : (liftM (env.computeSize tyLay root.ptr.metadata) : LangStepM (BasicMem T) Size) = pure totalSize := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (env.computeSize tyLay root.ptr.metadata)) = _; rw [hsz]; rfl
  have h6 : (liftM (assertM (offset ≤ totalSize)
      "sanity check: the indexed offset should not be outside what the type allows.") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
  dsimp only; rw [pure_bind]; dsimp only; rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind, h5, pure_bind, h6, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes))
  ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := Ms) env
    root.ptr.thin_pointer offset.bytes dq hinb_off hinb_res $$ Hslice
  iapply wpi_wand $$ H2
  iintro %p' ⟨%hp', Hslice'⟩
  subst hp'
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Hslice'

theorem iwp_evalValue_constant_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (i : Int) (ty : Ty) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.Int i) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ((.Int i, ty), self)⌝ }} := by
  rw [evalValueLang_constant_int, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

theorem iwp_evalValue_constant_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (b : Bool) (ty : Ty) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.Bool b) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ((.Bool b, ty), self)⌝ }} := by
  rw [evalValueLang_constant_bool, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

theorem iwp_evalValue_load {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (source : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env source).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ dq v D,
        ⌜ty.Wf T env.prog ∧
          (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
            langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        place_pts T env p dq v ty ∗ D ∗ (place_pts T env p dq v ty ∗ D -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.Load source)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (self.evalPlaceLang env source))
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%dq, %v, %D, %⟨hwf, hDeref⟩, Hp, HD, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.placeLoadLang p ty))
  ihave Hld := iwp_placeLoad SpawnOblig NoErrPost tid env p dq v ty D hwf hDeref $$ [Hp HD]
  · isplitl [Hp]
    · iexact Hp
    · iexact HD
  iapply wpi_wand $$ Hld
  iintro %val ⟨%hval, Hp', HD'⟩; subst hval
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  isplitl [Hp']
  · iexact Hp'
  · iexact HD'

theorem iwp_evalValue_load_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (source : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env source).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ dq v, ⌜ty.Wf T env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
        place_pts T env p dq v ty ∗ (place_pts T env p dq v ty -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.Load source)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (self.evalPlaceLang env source))
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%dq, %v, %⟨hwf, hno⟩, Hp, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.placeLoadLang p ty))
  ihave Hld := iwp_placeLoad_noSafePtrs SpawnOblig NoErrPost tid env p dq v ty hwf hno $$ Hp
  iapply wpi_wand $$ Hld
  iintro %val ⟨%hval, Hp'⟩; subst hval
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Hp'

theorem iwp_evalValue_load_local {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (name : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : Value (BasicProvenance Unit))
    (D : IProp GF)
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Load (.Local name))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((v, ty), self)⌝ ∗
          place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D }} := by
  iintro ⟨Hp, HD⟩
  iapply (iwp_evalValue_load SpawnOblig TermPost tid self env (.Local name) _
    (iprop(place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D)))
  · iintro ⟨Hp', HD'⟩
    rw [evalPlaceLang_local _ _ _ _ _ _ hcur hfty hget, embedLangStep_pure]
    iapply wpi_pure
    iexists dq, v, D
    isplitr; · ipureintro; exact ⟨hwf, hDeref⟩
    isplitl [Hp']; · iexact Hp'
    isplitl [HD']; · iexact HD'
    iintro ⟨Hp'', HD''⟩; isplitr; · ipureintro; rfl
    isplitl [Hp'']
    · iexact Hp''
    · iexact HD''
  · isplitl [Hp]
    · iexact Hp
    · iexact HD

theorem iwp_evalValue_load_local_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (name : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : Value (BasicProvenance Unit))
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Load (.Local name))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((v, ty), self)⌝ ∗
          place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty }} := by
  iintro Hp
  iapply (iwp_evalValue_load_noSafePtrs SpawnOblig TermPost tid self env (.Local name) _
    (place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty))
  · iintro Hp'
    rw [evalPlaceLang_local _ _ _ _ _ _ hcur hfty hget, embedLangStep_pure]
    iapply wpi_pure
    iexists dq, v
    isplitr; · ipureintro; exact ⟨hwf, hno⟩
    isplitl [Hp']; · iexact Hp'
    iintro Hp''; isplitr; · ipureintro; rfl
    · iexact Hp''
  · iexact Hp

private theorem list_indexAtM_append_singleton {α : Type} (init : List α) (x : α) :
    SpecList.indexAtM (init ++ [x]) (Int.ofNat (init ++ [x]).length - 1) = .ret x := by
  have hlen : Int.ofNat (init ++ [x]).length - 1 = Int.ofNat init.length := by simp [List.length_append]
  rw [hlen]; unfold SpecList.indexAtM
  have hge : decide (Int.ofNat init.length ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hget : (init ++ [x])[init.length]? = some x := by simp
  simp only [assertM, hge, ↓reduceIte, Option.unwrapM, Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure]
  change (match (init ++ [x])[init.length]? with | some a => Specr.ITree.ret a | none => _) = _
  rw [hget]

private theorem list_set_append_singleton {α : Type} (init : List α) (x y : α) :
    (init ++ [x]).set (Int.ofNat (init ++ [x]).length - 1).toNat y = init ++ [y] := by
  have hlen : (Int.ofNat (init ++ [x]).length - 1).toNat = init.length := by simp [List.length_append]
  rw [hlen]; induction init with | nil => rfl | cons a rest ih => simp [ih]

private theorem mutateAtM_append_singleton_eq {M α : Type} [Memory M]
    (init : List (StackFrame M)) (frame : StackFrame M)
    (f : StackFrame M → LangStepM M (α × StackFrame M)) :
    (SpecList.mutateAtM (init ++ [frame]) (SpecList.len (init ++ [frame]) - 1) f).run =
      (f frame >>= fun (a, frame') =>
        pure (a, init ++ [frame']) : LangStepM M (α × SpecList (StackFrame M))).run := by
  unfold SpecList.mutateAtM SpecList.len
  have hidx_lift :
      (Specr.ITree.liftPanic (E := LangStepSig M)
        (Functor.map Except.ok (SpecList.indexAtM (init ++ [frame]) (Int.ofNat (init ++ [frame]).length - 1)))) =
      (.ret (.ok frame) : Specr.ITree (LangStepSig M) (Except TerminationInfo (StackFrame M))) := by
    rw [list_indexAtM_append_singleton]; rfl
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift]
  change Specr.ITree.bind (Specr.ITree.liftPanic (Functor.map Except.ok _)) _ = _
  rw [hidx_lift]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
  congr 1; funext x; cases x with
  | error e => rfl
  | ok p =>
    rcases p with ⟨a, frame'⟩
    simp only [Specr.ITree.pure, Pure.pure, ExceptT.pure, ExceptT.bindCont, list_set_append_singleton]

theorem iwp_mutateCurFrame {T α : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms Me : CoPset}
    (self : Thread (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (hstack : self.stack = init ++ [frame])
    (f : StackFrame (BasicMem T) → LangStepM (BasicMem T) (α × StackFrame (BasicMem T)))
    (Φ : α × Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hf : P ⊢ WPi (embedLangStep tid (f frame).run) @>
      langH T SpawnOblig NoErrPost; Ms, Me
      {{ fun (a, frame') => Φ (a, { self with stack := init ++ [frame'] }) }}) :
    P ⊢ WPi (embedLangStep tid (self.mutateCurFrame f).run) @>
      langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro HP
  unfold Thread.mutateCurFrame
  have hne : (init ++ [frame]).isEmpty = false := by cases init <;> rfl
  rw [hstack]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Me Me
    (SpecList.mutateAtM (init ++ [frame]) (SpecList.len (init ++ [frame]) - 1) f))
  rw [mutateAtM_append_singleton_eq]
  iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Me Me (f frame))
  ihave H1 := hf $$ HP
  iapply wpi_wand $$ H1
  iintro %res HΦ
  rcases res with ⟨a, frame'⟩
  rw [embedLangStep_pure]
  iapply wpi_pure
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexact HΦ

theorem iwp_evalValue_addrOf {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (target : PlaceExpr) (ptr_ty : PtrType)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env target).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((p, _), th1) => iprop(∃ init frame D,
        ⌜th1.stack = init ++ [frame] ∧
          (D ⊢ WPi (embedLangStep tid (env.checkPtrDerefLang p.ptr ptr_ty).run) @>
            langH T SpawnOblig NoErrPost; Ms {{ fun () => D }})⌝ ∗
        ptr_valid T env p.ptr ptr_ty ∗ D ∗
        (ptr_valid T env p.ptr ptr_ty ∗ D -∗ Φ ((.Ptr p.ptr, .Ptr ptr_ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.AddrOf target ptr_ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  rw [evalValueLang_addrOf_eq]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalPlaceLang env target))
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%init, %frame, %D, %⟨hstack, hDeref⟩, #Hpv, HD, Hwand⟩
  rcases res with ⟨⟨p, _⟩, th1⟩
  ihave %hck := ptr_valid_checkPtr env p.ptr ptr_ty $$ Hpv
  have hck_lift : (liftM (env.checkValue (.Ptr p.ptr) (.Ptr ptr_ty)) : LangStepM (BasicMem T) Unit) = pure () := by
    change Specr.ITree.liftPanic (ExceptT.run (env.checkValue (.Ptr p.ptr) (.Ptr ptr_ty))) = _
    have hcv : (env.checkValue (.Ptr p.ptr) (.Ptr ptr_ty)).run = .ret (.ok ()) := by
      conv => lhs; arg 1; unfold GlobalEnv.checkValue
      exact hck
    rw [hcv]; rfl
  dsimp only
  rw [hck_lift, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (env.checkPtrDerefLang p.ptr ptr_ty))
  ihave Hdf := hDeref $$ HD
  iapply wpi_wand $$ Hdf
  iintro %u HD'; cases u
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) th1 init frame hstack _ _
    (iprop(ptr_valid T env p.ptr ptr_ty ∗ D ∗ (ptr_valid T env p.ptr ptr_ty ∗ D -∗ Φ ((.Ptr p.ptr, .Ptr ptr_ty), th1)))))
  · iintro ⟨#Hpv', HD'', Hwand'⟩
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    rw [embedLangStep_triggerMem]
    iapply (wpi_mem_retagPtr (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms)
    imodintro
    have hfr : ({ frame with extra := () } : StackFrame (BasicMem T)) = frame := by cases frame; rfl
    have hth : ({ th1 with stack := init ++ [{ frame with extra := () }] } : Thread (BasicMem T)) = th1 := by
      rw [hfr, ← hstack]
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure
    rw [hth]; iapply Hwand'
    isplitr; · iexact Hpv'
    iexact HD''
  · isplitr; · iexact Hpv
    isplitl [HD']
    · iexact HD'
    · iexact Hwand

theorem iwp_evalValueList_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueListLang env []).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ([], self)⌝ }} := by
  rw [evalValueListLang_nil, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

theorem iwp_evalValueList_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (e : ValueExpr) (rest : List ValueExpr)
    (Φ : List (Value (BasicProvenance Unit)) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env e).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueListLang env rest).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun (vs, th2) => Φ (v :: vs, th2) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueListLang env (e :: rest)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  rw [evalValueListLang_cons]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hrest
  rcases res1 with ⟨⟨v, _⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hrest
  iintro %res2 HΦ
  rcases res2 with ⟨vs, th2⟩
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalValue_tuple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (exprs : List ValueExpr) (ty : Ty)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hvals : P ⊢ WPi (embedLangStep tid (self.evalValueListLang env exprs).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun (vals, th1) => Φ ((.Tuple vals, ty), th1) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.Tuple exprs ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  rw [evalValueLang_tuple]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hvals $$ HP
  iapply wpi_wand $$ H1
  iintro %res HΦ
  rcases res with ⟨vals, th1⟩
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalValue_variant {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hdata : P ⊢ WPi (embedLangStep tid (self.evalValueLang env data).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => Φ ((.Variant discriminant v, enum_ty), th1) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.Variant discriminant data enum_ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hdata $$ HP
  iapply wpi_wand $$ H1
  iintro %res HΦ
  rcases res with ⟨⟨v, _⟩, th1⟩
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalValue_unOp_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (op : IntUnOp) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, ty), th1) => iprop(∃ i res int_ty ret_ty,
        ⌜v = .Int i ∧ ty = .Int int_ty ∧
          ret_ty = (match op with | .CountOnes => ⟨.Unsigned, Size.fromBytesConst 4⟩ | _ => int_ty) ∧
          GlobalEnv.evalIntUnOp op i int_ty = .ret (.ok res) ∧
          ret_ty.canRepresent res = true⌝ ∗
        Φ ((.Int res, .Int ret_ty), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Int op) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%i, %res, %int_ty, %ret_ty, ⟨%hv, %hty, %hret, %hev, %hrep⟩, HΦ⟩
  rcases res1 with ⟨⟨v, ty⟩, th1⟩
  subst hv hty
  dsimp only
  rw [evalUnOpLang_int env op i res int_ty ret_ty hret hev hrep, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalValue_binOp_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (op : IntBinOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ l r res int_ty,
            ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
              GlobalEnv.evalIntBinOp op l r int_ty = .ret (.ok res)⌝ ∗
            Φ ((.Int (int_ty.bringInBounds res), .Int int_ty), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Int op) left right)).run) @>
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
  iintro %res2 ⟨%l, %r, %res, %int_ty, ⟨%hlv, %hlty, %hrv, %hev⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hlty hrv
  dsimp only
  rw [evalBinOpLang_int env op l r res int_ty rty hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalValue_ptrOffset_inbounds {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ ptr off dq,
            ⌜lv = .Ptr (ptr.widen none) ∧ rv = .Int off ∧
              SpecInt.inBounds off .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (ptr.addr + off) .Unsigned (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T ptr off dq ∗
            (ptr_inbounds_alive T ptr off dq -∗
              Φ ((.Ptr (({ addr := ptr.addr + off, provenance := ptr.provenance } :
                ThinPointer (BasicProvenance Unit)).widen none), lty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.PtrOffset true) left right)).run) @>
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
  iintro %res2 ⟨%ptr, %off, %dq, ⟨%hlv, %hrv, %hoff, %hres⟩, Hslice, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hrv
  dsimp only
  rw [evalBinOpLang_ptrOffset_inbounds env ptr off lty rty]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
  ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := Ms) env ptr off dq hoff hres $$ Hslice
  iapply wpi_wand $$ H2
  iintro %ptr' ⟨%hp', Hslice'⟩
  subst hp'
  rw [embedLangStep_pure]
  iapply wpi_pure
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Hslice'

end PlaceAndValueExprWP

end MiniRust.Iris
