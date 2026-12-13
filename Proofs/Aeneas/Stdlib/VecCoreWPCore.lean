/-
  Core `Vec<T, Global> ↔ List α` Weakest-Precondition Proofs (`Aeneas.Stdlib.VecCoreWPCore`).

  Companion to `Proofs.Aeneas.Stdlib.VecCoreBaseWPCore` (`M69a1`), providing Section 4
  (`Vec::new`, `Vec::with_capacity`, `Vec::len`, `Vec::is_empty`, `Vec::capacity`,
  `Vec::as_slice` / `Deref`, `Vec::as_mut_slice` / `DerefMut`).
  (`Vec::clear` and silent sanity canaries live in `Proofs.Aeneas.Stdlib.VecClearWPCore`.)
-/
import Proofs.Aeneas.Stdlib.VecCoreBaseWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.ITree _root_.Aeneas.IrisWP

local notation "ByteVal" => _root_.LLBC.ByteVal

section CoreVecSpecsAndWPs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

section VecNewAndWithCapProofs

theorem vec_indexAtM_append_add {α : Type} (pre xs : SpecList α) (k : Nat) :
    SpecList.indexAtM (pre ++ xs) (Int.ofNat pre.length + Int.ofNat k) = SpecList.indexAtM xs (Int.ofNat k) := by
  have h1 : Int.ofNat (List.length pre) + Int.ofNat k = Int.ofNat (List.length pre + k) := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [h1]
  simp only [SpecList.indexAtM]
  have hd1 : decide ((0 : Int) ≤ Int.ofNat (List.length pre + k)) = true := by
    rw [Int.ofNat_eq_natCast]; exact _root_.decide_eq_true (Int.natCast_nonneg _)
  have hd2 : decide ((0 : Int) ≤ Int.ofNat k) = true := by
    rw [Int.ofNat_eq_natCast]; exact _root_.decide_eq_true (Int.natCast_nonneg _)
  have hto1 : (Int.ofNat (List.length pre + k)).toNat = List.length pre + k := Int.toNat_natCast _
  have hto2 : (Int.ofNat k).toNat = k := Int.toNat_natCast _
  rw [hd1, hd2, hto1, hto2, List.getElem?_append_right (Nat.le_add_right pre.length k), Nat.add_sub_cancel_left]

omit [LLBCBaseGS GF] in
private theorem vec_raw_to_vec_tail_cfg
    (TermPost : TerminationInfo → IProp GF)
    (func : Function) (bound : LocalName) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (t1 t2 t3 t4 t5 : LocalName) (b1 : BbName) (preB1 : SpecList Statement) (id0 id1 id2 id3 id4 id5 : AllocId)
    (pt1 pt2 pt3 pt4 pt5 : ThinPointer (BasicProvenance Unit))
    (rawPtr : MrThinPtr) (capVal : Int) (restLocals : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (fr_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hret : func.ret = ln 0) (hf0 : func.locals.get (ln 0) = some (vecCanonTy X86_64))
    (hf1 : func.locals.get t1 = some vecRawCanonTy) (hf2 : func.locals.get t2 = some stdNonNullThinTy)
    (hf3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hf4 : func.locals.get t4 = some u64Ty)
    (hf5 : func.locals.get t5 = some u64Ty)
    (hwf0 : (vecCanonTy X86_64).Wf X86_64 pc.env.prog) (hwf1 : vecRawCanonTy.Wf X86_64 pc.env.prog)
    (hwf2 : stdNonNullThinTy.Wf X86_64 pc.env.prog) (hwf3 : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog)
    (hwf4 : u64Ty.Wf X86_64 pc.env.prog) (hwf5 : u64Ty.Wf X86_64 pc.env.prog)
    (ht_ge : ∀ t ∈ [t1, t2, t3, t4, t5], compare bound t ≠ .gt)
    (hdiff : t5 ≠ t4 ∧ t5 ≠ t3 ∧ t5 ≠ t2 ∧ t5 ≠ t1 ∧ t4 ≠ t3 ∧ t4 ≠ t2 ∧ t4 ≠ t1 ∧ t3 ≠ t2 ∧ t3 ≠ t1 ∧ t2 ≠ t1 ∧
      t5 ≠ ln 0 ∧ t4 ≠ ln 0 ∧ t3 ≠ ln 0 ∧ t2 ≠ ln 0 ∧ t1 ≠ ln 0)
    (hrest_ne : ∀ loc ∈ restLocals.map Prod.fst, loc ∉ [t1, t2, t3, t4, t5, ln 0])
    (hlive : LiveLocals bound fr_locs ((t5, pt5) :: (t4, pt4) :: (t3, pt3) :: (t2, pt2) :: (t1, pt1) :: (ln 0, ret_ptr) :: restLocals))
    (hbb1 : func.blocks.get b1 = some ⟨preB1 ++
      [.Assign (.Local t2) (.Load (.Field (.Local t1) 0)),
       .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t2))),
       .Assign (.Local t4) (.Load (.Field (.Local t1) 1)),
       .Assign (.Local t5) (.Constant (.Int 0) u64Ty),
       .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t3), .Load (.Local t4), .Load (.Local t5)] (vecCanonTy X86_64)),
       .StorageDead t5, .StorageDead t4, .StorageDead t3, .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : pt1.provenance = some (id1, ())) (hprov2 : pt2.provenance = some (id2, ()))
    (hprov3 : pt3.provenance = some (id3, ())) (hprov4 : pt4.provenance = some (id4, ())) (hprov5 : pt5.provenance = some (id5, ()))
    (hinb1 : 0 < pt1.addr ∧ (⟨3⟩ : Align).isAligned pt1.addr = true ∧
      SpecInt.inBounds (pt1.addr + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hraw_inb : SpecInt.inBounds rawPtr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hraw_nz : rawPtr.addr ≠ 0) (hcap_rep : u64IntTy.canRepresent capVal = true)
    (Post : MrValue → IProp GF) :
    let fr : StackFrame (BasicMem X86_64) :=
      { func := func, locals := fr_locs, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
        next_block := b1, next_stmt := Int.ofNat preB1.length, extra := () }
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr ⟨24⟩ ⟨3⟩ ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (vecCanonTy X86_64) ∗
      stackSlotTok X86_64 id1 .Stack pt1.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
        (vecRawCanonMrVal (rawPtr.widen none) capVal) vecRawCanonTy ∗
      stackSlotTok X86_64 id2 .Stack pt2.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts_uninit X86_64 pc.env { ptr := pt2.widen none, aligned := true } (.own 1) stdNonNullThinTy ∗
      stackSlotTok X86_64 id3 .Stack pt3.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts_uninit X86_64 pc.env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      stackSlotTok X86_64 id4 .Stack pt4.addr (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64)) ∗
      live_place_pts_uninit X86_64 pc.env { ptr := pt4.widen none, aligned := true } (.own 1) u64Ty ∗
      stackSlotTok X86_64 id5 .Stack pt5.addr (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64)) ∗
      live_place_pts_uninit X86_64 pc.env { ptr := pt5.widen none, aligned := true } (.own 1) u64Ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (vecCanonTy X86_64) ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post ret_val -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val (vecCanonTy X86_64) -∗
        threadWP pc.env TermPost tid caller_th') ∗
      listSep (live_local_slot_res X86_64 pc.env func) restLocals ∗
      Post (vecCanonMrVal (rawPtr.widen none) capVal 0) ⊢
      cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro fr
  have ht1_ge := ht_ge t1 (by simp); have ht2_ge := ht_ge t2 (by simp)
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
  have hflds_al := vecRawCanonTy_field_aligned pt1 hinb1.2.1
  have hflds_inb := vecRawCanonTy_field_inbounds pt1 hinb1.1 hinb1.2.2
  have hrl_rem : ∀ (x : LocalName) (px : ThinPointer (BasicProvenance Unit))
      (l : List (LocalName × ThinPointer (BasicProvenance Unit))),
      (∀ q ∈ l, q.1 ≠ x) → removeLocal x ((x, px) :: l) = l := by
    intro x px l hq; rw [std_removeLocal_cons_eq]
    induction l with
    | nil => rfl
    | cons hd tl ih => rw [std_removeLocal_cons_ne (hq hd (by simp))]; exact congrArg (hd :: ·) (ih (fun q hqm => hq q (by simp [hqm])))
  have hne_st : ∀ k : Nat, k < 10 → (Int.ofNat preB1.length + Int.ofNat k == SpecList.len (preB1 ++
      ([.Assign (.Local t2) (.Load (.Field (.Local t1) 0)),
        .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t2))),
        .Assign (.Local t4) (.Load (.Field (.Local t1) 1)),
        .Assign (.Local t5) (.Constant (.Int 0) u64Ty),
        .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t3), .Load (.Local t4), .Load (.Local t5)] (vecCanonTy X86_64)),
        .StorageDead t5, .StorageDead t4, .StorageDead t3, .StorageDead t2, .StorageDead t1] : SpecList Statement))) = false := by
    intro k hk; simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
    exact beq_false_of_ne (by omega)
  have hst : ∀ k : Nat, Int.ofNat preB1.length + Int.ofNat k + 1 = Int.ofNat preB1.length + Int.ofNat (k + 1) := by
    intro k; simp only [Int.ofNat_eq_natCast]; omega
  iintro ⟨Htok0, Hun0, Htok1, Hpt1, Htok2, Hun2, Htok3, Hun3, Htok4, Hun4, Htok5, Hun5, Hdst', Hcont', Hrest, Hpost⟩
  icases stackSlotTok_to_live_place_inbounds id1 .Stack pt1.addr ⟨16⟩ ⟨3⟩ $$ Htok1 with ⟨Htok1, #Hinb1_raw⟩
  have hinb1_cast : live_place_inbounds (GF := GF) X86_64
      { ptr := ({ addr := pt1.addr, provenance := some (id1, ()) } : MrThinPtr).widen none, aligned := true } ⟨16⟩ ⊢
      live_place_inbounds X86_64 { ptr := pt1.widen none, aligned := true } ⟨16⟩ := by
    rcases pt1 with ⟨pa1, pp1⟩; simp only at hprov1; subst pp1; exact .rfl
  ihave #Hinb1 := hinb1_cast $$ Hinb1_raw
  have hst0 : Int.ofNat preB1.length = Int.ofNat preB1.length + Int.ofNat 0 := by
    simp only [Int.ofNat_eq_natCast]; omega
  let frOf (k : Nat) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
    { func := func, locals := locs, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := b1, next_stmt := Int.ofNat preB1.length + Int.ofNat k, extra := () }
  have hfr_step : ∀ k locs, { frOf k locs with next_stmt := (frOf k locs).next_stmt + 1 } = frOf (k + 1) locs := by
    intro k locs; simp only [frOf, hst k]
  have hfr_dead : ∀ k l1 l2,
      ({ func := (frOf k l1).func, locals := l2, stack_pop_action := (frOf k l1).stack_pop_action,
         next_block := (frOf k l1).next_block, next_stmt := (frOf k l1).next_stmt + 1, extra := (frOf k l1).extra } :
        StackFrame (BasicMem X86_64)) = frOf (k + 1) l2 := by
    intro k l1 l2; simp only [frOf, hst k]
  have hfr0 : fr = frOf 0 fr_locs := by simp [fr, frOf]
  rw [hfr0]
  iapply (live_wp_assign_field_load_local_uninit widePtrWf_X86_64 (s := t1) (field := 0) (foff := Size.ZERO)
    (field_ty := stdNonNullThinTy) (totalSz := ⟨16⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := ⟨3⟩)
    (vals := [.Ptr (rawPtr.widen none), .Int capVal]) (v_f := .Ptr (rawPtr.widen none)))
  { exact hbb1 }; { exact hne_st 0 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
  { exact hf2 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hwf2 }
  { exact stdNonNullThinTy_hasNoSafePtrs }; { rfl }; { rfl }; { exact vecRawCanonTy_layout? }
  { rfl }; { decide }; { decide }; { exact hflds_inb.1 }; { exact hflds_al }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt1]; { dsimp only [vecRawCanonMrVal, vecRawCanonTy]; iexact Hpt1 }; isplitr; { iexact Hinb1 }
  iintro Hpt2 Hpt1 _
  rw [hfr_step 0]
  iapply (std_live_wp_assign_transmute_nonNull_to_rawPtr_uninit widePtrWf_X86_64
    (new_ptr_ty := .Raw .None) (thin_ptr := rawPtr))
  { exact hbb1 }; { exact hne_st 1 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
  { exact hf3 }; { exact hlive.get (by live_mem) }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hwf2 }
  { rfl }; { rfl }; { intro _ h; cases h }; { intro h; cases h }; { exact hraw_inb }; { exact hraw_nz }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt3 Hpt2
  rw [hfr_step 1]
  iapply (live_wp_assign_field_load_local_uninit widePtrWf_X86_64 (s := t1) (field := 1) (foff := ⟨8⟩)
    (field_ty := u64Ty) (totalSz := ⟨16⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := min ⟨3⟩ (Target.intMaxAlign X86_64))
    (vals := [.Ptr (rawPtr.widen none), .Int capVal]) (v_f := .Int capVal))
  { exact hbb1 }; { exact hne_st 2 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
  { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hwf4 }
  { exact ty_hasNoSafePtrs_u64 }; { rfl }; { rfl }; { exact vecRawCanonTy_layout? }
  { exact ty_layout_u64_X86_64 }; { decide }; { decide }; { exact hflds_inb.2 }; { exact hflds_al }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt1]; { iexact Hpt1 }; isplitr; { iexact Hinb1 }
  iintro Hpt4 Hpt1 _
  rw [hfr_step 2]
  iapply (live_wp_assign_const_int_uninit widePtrWf_X86_64)
  { exact hbb1 }; { exact hne_st 3 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf5 }; { exact hrep0 }
  inext; isplitl [Hun5]; { iexact Hun5 }; iintro Hpt5
  rw [hfr_step 3]
  iapply (vec_live_wp_assign_tuple3_uninit pc.env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ (ln 0) t3 t4 t5 (vecCanonTy X86_64) (.Ptr (.Raw .None)) u64Ty u64Ty
    ret_ptr pt3 pt4 pt5 (.own 1) (.own 1) (.own 1) (.Ptr (rawPtr.widen none)) (.Int capVal) (.Int 0))
  { exact hbb1 }; { exact hne_st 4 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
  { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hf5 }; { exact hlive.get (by live_mem) }
  { exact hwf0 }; { exact hwf3 }; { exact hwf4 }; { exact hwf5 }
  { exact ty_hasNoSafePtrs_rawPtr .None }; { exact ty_hasNoSafePtrs_u64 }; { exact ty_hasNoSafePtrs_u64 }
  { iintro #_
    have hvv := vecCanonTy_val_valid (GF := GF) pc.env (rawPtr.widen none) capVal 0 rfl hraw_inb hcap_rep hrep0
    unfold vecCanonMrVal at hvv; iapply hvv }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitl [Hpt5]; { iexact Hpt5 }
  iintro Hp0 Hpt3 Hpt4 Hpt5
  rw [hfr_step 4]
  rcases hdiff with ⟨hne54, hne53, hne52, hne51, hne43, hne42, hne41, hne32, hne31, hne21, hne50, hne40, hne30, hne20, hne10⟩
  have h5_ne : ∀ q ∈ ((t4, pt4) :: (t3, pt3) :: (t2, pt2) :: (t1, pt1) :: (ln 0, ret_ptr) :: restLocals), q.1 ≠ t5 := by
    rintro ⟨k, pk⟩ hk; simp only [List.mem_cons] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hkr
    · exact hne54.symm
    · exact hne53.symm
    · exact hne52.symm
    · exact hne51.symm
    · exact hne50.symm
    · exact fun he => hrest_ne k (List.mem_map.mpr ⟨(k, pk), hkr, rfl⟩) (by dsimp only at he; subst he; simp)
  have h4_ne : ∀ q ∈ ((t3, pt3) :: (t2, pt2) :: (t1, pt1) :: (ln 0, ret_ptr) :: restLocals), q.1 ≠ t4 := by
    rintro ⟨k, pk⟩ hk; simp only [List.mem_cons] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hkr
    · exact hne43.symm
    · exact hne42.symm
    · exact hne41.symm
    · exact hne40.symm
    · exact fun he => hrest_ne k (List.mem_map.mpr ⟨(k, pk), hkr, rfl⟩) (by dsimp only at he; subst he; simp)
  have h3_ne : ∀ q ∈ ((t2, pt2) :: (t1, pt1) :: (ln 0, ret_ptr) :: restLocals), q.1 ≠ t3 := by
    rintro ⟨k, pk⟩ hk; simp only [List.mem_cons] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hkr
    · exact hne32.symm
    · exact hne31.symm
    · exact hne30.symm
    · exact fun he => hrest_ne k (List.mem_map.mpr ⟨(k, pk), hkr, rfl⟩) (by dsimp only at he; subst he; simp)
  have h2_ne : ∀ q ∈ ((t1, pt1) :: (ln 0, ret_ptr) :: restLocals), q.1 ≠ t2 := by
    rintro ⟨k, pk⟩ hk; simp only [List.mem_cons] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hkr
    · exact hne21.symm
    · exact hne20.symm
    · exact fun he => hrest_ne k (List.mem_map.mpr ⟨(k, pk), hkr, rfl⟩) (by dsimp only at he; subst he; simp)
  have h1_ne : ∀ q ∈ ((ln 0, ret_ptr) :: restLocals), q.1 ≠ t1 := by
    rintro ⟨k, pk⟩ hk; simp only [List.mem_cons] at hk
    rcases hk with ⟨rfl, rfl⟩ | hkr
    · exact hne10.symm
    · exact fun he => hrest_ne k (List.mem_map.mpr ⟨(k, pk), hkr, rfl⟩) (by dsimp only at he; subst he; simp)
  have h0_ne : ∀ q ∈ restLocals, q.1 ≠ ln 0 := fun q hqr he =>
    hrest_ne q.1 (List.mem_map.mpr ⟨q, hqr, rfl⟩) (by simp [he])
  have hlay_rawp : (Ty.Ptr (.Raw .None)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := rfl
  have hlay_nn : stdNonNullThinTy.layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := rfl
  have hlay_u64m : u64Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64))) := rfl
  obtain ⟨l4, hr5, hl4⟩ := hlive.remove ht5_ge (by live_mem); rw [hrl_rem t5 pt5 _ h5_ne] at hl4
  iapply (live_wp_storageDead (loc := t5) (locals' := l4)); { exact hbb1 }; { exact hne_st 5 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }; { exact hf5 }; { exact hlay_u64m }; { exact hr5 }; { exact hprov5 }
  inext; isplitl [Htok5]; { iexact Htok5 }; isplitl [Hpt5]; { iexact Hpt5 }
  rw [hfr_dead _ fr_locs l4]
  obtain ⟨l3, hr4, hl3⟩ := hl4.remove ht4_ge (by live_mem); rw [hrl_rem t4 pt4 _ h4_ne] at hl3
  iapply (live_wp_storageDead (loc := t4) (locals' := l3)); { exact hbb1 }; { exact hne_st 6 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }; { exact hf4 }; { exact hlay_u64m }; { exact hr4 }; { exact hprov4 }
  inext; isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }
  rw [hfr_dead _ l4 l3]
  obtain ⟨l2, hr3, hl2⟩ := hl3.remove ht3_ge (by live_mem); rw [hrl_rem t3 pt3 _ h3_ne] at hl2
  iapply (live_wp_storageDead (loc := t3) (locals' := l2)); { exact hbb1 }; { exact hne_st 7 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }; { exact hf3 }; { exact hlay_rawp }; { exact hr3 }; { exact hprov3 }
  inext; isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }
  rw [hfr_dead _ l3 l2]
  obtain ⟨l1, hr2, hl1⟩ := hl2.remove ht2_ge (by live_mem); rw [hrl_rem t2 pt2 _ h2_ne] at hl1
  iapply (live_wp_storageDead (loc := t2) (locals' := l1)); { exact hbb1 }; { exact hne_st 8 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }; { exact hf2 }; { exact hlay_nn }; { exact hr2 }; { exact hprov2 }
  inext; isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }
  rw [hfr_dead _ l2 l1]
  have hpt1_fold : live_place_pts (GF := GF) X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
      (Value.Tuple [.Ptr (rawPtr.widen none), .Int capVal])
      (.Tuple [(Size.ZERO, stdNonNullThinTy), (⟨8⟩, u64Ty)] ⟨⟨16⟩, ⟨3⟩, none⟩ none) ⊢
      live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
        (vecRawCanonMrVal (rawPtr.widen none) capVal) vecRawCanonTy := .rfl
  ihave Hpt1 := hpt1_fold $$ Hpt1
  obtain ⟨l0, hr1, hl0⟩ := hl1.remove ht1_ge (by live_mem); rw [hrl_rem t1 pt1 _ h1_ne] at hl0
  iapply (live_wp_storageDead (loc := t1) (locals' := l0)); { exact hbb1 }; { exact hne_st 9 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }; { exact hf1 }; { exact vecRawCanonTy_layout? }; { exact hr1 }; { exact hprov1 }
  inext; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }
  rw [hfr_dead _ l1 l0]
  rw [show 4 + 1 + 1 + 1 + 1 + 1 + 1 = 10 from rfl]
  have hlen_b1 : ((Int.ofNat preB1.length + Int.ofNat 10) == SpecList.len (preB1 ++
      ([.Assign (.Local t2) (.Load (.Field (.Local t1) 0)),
        .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t2))),
        .Assign (.Local t4) (.Load (.Field (.Local t1) 1)),
        .Assign (.Local t5) (.Constant (.Int 0) u64Ty),
        .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t3), .Load (.Local t4), .Load (.Local t5)] (vecCanonTy X86_64)),
        .StorageDead t5, .StorageDead t4, .StorageDead t3, .StorageDead t2, .StorageDead t1] : SpecList Statement))) = true := by
    simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
    exact beq_iff_eq.mpr (by omega)
  have hpost_un : Post (vecCanonMrVal (rawPtr.widen none) capVal 0) ⊢
      Post (.Tuple [.Ptr (rawPtr.widen none), .Int capVal, .Int 0]) := .rfl
  ihave Hpost := hpost_un $$ Hpost
  iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := ⟨24⟩) (ret_al := ⟨3⟩) (Post := Post))
  { exact hbb1 }; { exact hlen_b1 }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hl0.get (by live_mem) }
  { rw [hret]; exact hl0.perm_ret restLocals (by live_mem) (hrl_rem (ln 0) ret_ptr _ h0_ne) }
  { exact hprov0 }; { exact vecCanonTy_layout? }; { exact hwf0 }; { exact vecCanonTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
  iframe Hrest Hpost

/-- End-to-end CFG verification of `Vec::<T>::new()` calling `RawVec::<T, Global>::new_in()`
    and setting `len := 0` (`vecNewLFnSpec`), working unconditionally for both ZST `Vec<()>`
    and non-ZST `Vec<T>`. -/
theorem lfn_spec_vecNew (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_concr : ∀ (γt : LLBCThreadId) (v : LLBCVal) (mv : MrValue),
      (∃ ptr cap len, extractVecFields? v = some (ptr, cap, len) ∧ mv = vecCanonMrVal ptr cap len ∧
        SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.metadata = none ∧ u64IntTy.canRepresent cap = true ∧ u64IntTy.canRepresent len = true) →
      ⊢@{IProp GF} vecSem.concretizes v mv ∗ vecSem.ownNoAddr γt v)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hal : elemAl.log2 < 64)
    (func rawNewFn : Function) (rawNewName : FnName) (rawNewPtr : ThinPointer (BasicProvenance Unit))
    (t1 t2 t3 t4 t5 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = []) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t1, t2, t3, t4, t5], compare (ln 1) t ≠ .gt)
    (ht_nodup : [ln 0, t1, t2, t3, t4, t5].Nodup)
    (hf0 : func.locals.get (ln 0) = some (vecCanonTy X86_64)) (hf1 : func.locals.get t1 = some vecRawCanonTy)
    (hf2 : func.locals.get t2 = some stdNonNullThinTy) (hf3 : func.locals.get t3 = some (.Ptr (.Raw .None)))
    (hf4 : func.locals.get t4 = some u64Ty) (hf5 : func.locals.get t5 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t1],
      .Call (.Constant (.FnPointer rawNewName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t1) (some w1) uw1, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t1) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5,
       .Assign (.Local t2) (.Load (.Field (.Local t1) 0)),
       .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t2))),
       .Assign (.Local t4) (.Load (.Field (.Local t1) 1)),
       .Assign (.Local t5) (.Constant (.Int 0) u64Ty),
       .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t3), .Load (.Local t4), .Load (.Local t5)] (vecCanonTy X86_64)),
       .StorageDead t5, .StorageDead t4, .StorageDead t3, .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hrn_ptr : pc.env.fn_ptrs.get rawNewName = some rawNewPtr)
    (hrn_from : (pc.env.fnFromPtr (.Ptr (rawNewPtr.widen none))).run = .ret (.ok rawNewFn))
    (hrn_wf : Function.Wf X86_64 rawNewFn pc.env.prog) (hrn_vsz : rawNewFn.localsValidSize X86_64 = true)
    (hrn_conv : func.calling_convention = rawNewFn.calling_convention)
    (hrn_ret : rawNewFn.locals.get rawNewFn.ret = some vecRawCanonTy) (hrn_args : rawNewFn.args = []) :
    lfn_spec pc TermPost rawNewFn (rawVecNewInFullLFnSpec elemAl) ⊢@{IProp GF}
      lfn_spec pc TermPost func (vecNewLFnSpec H_T elemSz elemAl vecSem br hZst) := by
  iintro #Hrn_wp
  unfold vecNewLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ihave #Hrn_live : live_fn_spec pc.env TermPost rawNewFn
      (fun a => iprop((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)) $$ []
  · iapply (lfn_spec_to_live_fn_spec_frame (pc := pc) TermPost rawNewFn (rawVecNewInFullLFnSpec elemAl) γt F
      (fun a => iprop(⌜a = []⌝ ∗ NaPool γt (↑unsyncN)))
      (fun rv => iprop(⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝ ∗ NaPool γt (↑unsyncN)))
      (fun _ => .rfl) (fun _ => .rfl))
    unfold lfn_spec lfn_wp live_fn_wp; iexact Hrn_wp
  have ht1_ge := ht_ge t1 (by simp); have ht2_ge := ht_ge t2 (by simp)
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have hne01 := vec_nodup_get_ne ht_nodup 0 1; have hne02 := vec_nodup_get_ne ht_nodup 0 2
  have hne03 := vec_nodup_get_ne ht_nodup 0 3; have hne04 := vec_nodup_get_ne ht_nodup 0 4; have hne05 := vec_nodup_get_ne ht_nodup 0 5
  have hne12 := vec_nodup_get_ne ht_nodup 1 2; have hne13 := vec_nodup_get_ne ht_nodup 1 3
  have hne14 := vec_nodup_get_ne ht_nodup 1 4; have hne15 := vec_nodup_get_ne ht_nodup 1 5
  have hne23 := vec_nodup_get_ne ht_nodup 2 3; have hne24 := vec_nodup_get_ne ht_nodup 2 4; have hne25 := vec_nodup_get_ne ht_nodup 2 5
  have hne34 := vec_nodup_get_ne ht_nodup 3 4; have hne35 := vec_nodup_get_ne ht_nodup 3 5; have hne45 := vec_nodup_get_ne ht_nodup 4 5
  have hwf0 : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : vecRawCanonTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdNonNullThinTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hwf5 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hsz_16 : Target.validSize X86_64 ⟨16⟩ = true := by decide
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
  obtain ⟨hpos, hrep⟩ := isValidVecAlign_pos_lt64 hal
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%hargs_eq, Hna⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F) ∗
        live_fn_spec pc.env TermPost rawNewFn
          (fun a => iprop((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
          (fun rv => iprop((⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))))
      (fun rv => iprop((vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_0 pc.env TermPost func (ln 1) (vecCanonTy X86_64) ⟨24⟩ ⟨3⟩ _ _
      hargs (by rw [hret]; exact hf0) (by rw [hret]; decide) rfl ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' id0 fr' hlive hprov0
    iintro ⟨⟨⟨⟨%_, Hna'⟩, Hpool'⟩, #Hrn_live⟩, Htok0, Hun0, Hdst', Hcont'⟩
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    iapply (live_wp_storageLive_fresh (loc := t1))
    { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact vecRawCanonTy_layout? }
    { exact hlive.get_none (std_hasLocal_cons_ne hne01 (std_hasLocal_nil _)) }; { exact hsz_16 }
    inext; iintro %id1 %addr1 %hb1 Htok1 Hun1
    let pt1 : ThinPointer (BasicProvenance Unit) := { addr := addr1, provenance := some (id1, ()) }
    have hlive1 := (hlive.insert_fresh (loc := t1) pt1 ht1_ge (std_hasLocal_cons_ne hne01 (std_hasLocal_nil _))).2
    iapply (vec_live_wp_call_0 pc.env TermPost tid' _ (callers' ++ [caller_fr']) _ up' _
      rawNewName (.Ptr .FnPtr) func.calling_convention t1 w1 uw1 rawNewFn rawNewPtr pt1 vecRawCanonTy
      (fun a => iprop((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)))
    { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive1.get (by live_mem) }
    { exact hrn_ptr }; { exact hrn_from }; { exact hrn_wf }; { exact hrn_vsz }
    { exact hrn_conv }; { exact hrn_ret }; { exact checkAbiCompatibility_vecRawCanonTy }; { exact hrn_args }
    inext; isplitl [Hun1]; { iexact Hun1 }
    isplitl [Hna' Hpool']
    · isplitr [Hpool']
      · isplitr; · ipureintro; rfl
        iexact Hna'
      · iexact Hpool'
    isplitr; · iexact Hrn_live
    iintro %rv ⟨⟨%hrv, Hna''⟩, Hpool''⟩ _ Hpt1
    subst hrv; dsimp only [StackFrame.jumpToBlock]
    std_opt_val_goto widePtrWf_X86_64 hlive1 hwf1 Hpt1 vecRawCanonTy_hasNoSafePtrs at hbbW1, hf1, hw1
    std_sl_hl hlive1 pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb1, hf2, hsz_8
    std_sl_hl hlive1 pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb1, hf3, hsz_8
    std_sl_hl hlive1 pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hsz_8
    std_sl_hl hlive1 pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hf5, hsz_8
    have hpt1_d : live_place_pts (GF := GF) X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
        (vecRawCanonMrVal (vecDanglingPtr elemAl) 0) vecRawCanonTy ⊢
        live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
          (vecRawCanonMrVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0) vecRawCanonTy := .rfl
    ihave Hpt1 := hpt1_d $$ Hpt1
    have hstmt4 : (0 : Int) + 1 + 1 + 1 + 1 = Int.ofNat ([Statement.StorageLive t2, Statement.StorageLive t3, Statement.StorageLive t4, Statement.StorageLive t5] : SpecList Statement).length := rfl
    rw [hstmt4]
    iapply (vec_raw_to_vec_tail_cfg TermPost func (ln 1) tid' callers' caller_fr' nb' ub' caller_ret_ptr' ret_ptr' up'
      t1 t2 t3 t4 t5 b1 [.StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5]
      id0 id1 id2 id3 id4 id5 pt1 pt2 pt3 pt4 pt5 ⟨elemAl.bytes, none⟩ 0 [] _
      hret hf0 hf1 hf2 hf3 hf4 hf5 hwf0 hwf1 hwf2 hwf3 hwf4 hwf5 ht_ge
      ⟨hne45.symm, hne35.symm, hne25.symm, hne15.symm, hne34.symm, hne24.symm, hne14.symm, hne23.symm, hne13.symm, hne12.symm,
        hne05.symm, hne04.symm, hne03.symm, hne02.symm, hne01.symm⟩
      (by intro loc h; cases h) hlive1 hbb1 hprov0 rfl hprov2 hprov3 hprov4 hprov5 hb1 hrep (Int.ne_of_gt hpos) hrep0
      (fun rv => iprop((vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hun0]; { iexact Hun0 }
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hun2]; { iexact Hun2 }
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }
    isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4]; { iexact Hun4 }
    isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5]; { iexact Hun5 }
    isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
    isplitr [Hna'' Hpool'']; · (unfold listSep; itrivial)
    isplitr [Hna'' Hpool'']
    · have hex_d : extractVecFields? (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0) =
          some ((({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none), 0, 0) := rfl
      have hpc : ⊢@{IProp GF} vecSem.concretizes (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0)
            (vecCanonMrVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0) ∗
          vecSem.ownNoAddr γt (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0) :=
        h_concr γt _ _ ⟨({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none, 0, 0, hex_d, rfl, hrep, rfl, hrep0, hrep0⟩
      iapply (vecHiTyRelWithSem_hiOwnVal_of_rel H_T elemSz elemAl vecSem br hZst γt []
        (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0)
        (vecCanonMrVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0))
      isplitr
      · ihave ⟨H1, _⟩ := hpc; iexact H1
      isplitr
      · ihave ⟨_, H2⟩ := hpc; iexact H2
      iapply (vecOwnRel_dangling_empty H_T elemSz elemAl hal γt hex_d)
    iframe Hna'' Hpool''
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hna Hpool Hrn_live] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hrn_live]
    · isplitr [Hpool]
      · isplitr
        · ipureintro; exact hargs_eq
        · iexact Hna
      · iexact Hpool
    · try unfold live_fn_spec live_fn_wp
      iexact Hrn_live
  · iintro %rv %cth %hj ⟨Hpost, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hpost Hna' Hp'] Hpt
    · ipureintro; exact hj
    · iframe Hpost Hna' Hp'

/-- `Vec::with_capacity(cap)` safe branch (`vecWithCapSafeBound ... = true`), covering
    `cap == 0`, ZST `elemSz == 0`, and non-ZST `0 < cap` heap allocation via `rawVecWithCapInFullLFnSpec`. -/
theorem lfn_spec_vecWithCapacity_safe
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_concr : ∀ (γt : LLBCThreadId) (v : LLBCVal) (mv : MrValue),
      (∃ ptr cap len, extractVecFields? v = some (ptr, cap, len) ∧ mv = vecCanonMrVal ptr cap len ∧
        SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.metadata = none ∧ u64IntTy.canRepresent cap = true ∧ u64IntTy.canRepresent len = true) →
      ⊢@{IProp GF} vecSem.concretizes v mv ∗ vecSem.ownNoAddr γt v)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hal : elemAl.log2 < 64)
    (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c → (bufTyOf c).layout? X86_64 = some (.Sized ⟨c * elemSz.bytesNat⟩ elemAl))
    (cap : Usize64) (hsafe : vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true)
    (Ψ : List H_T.HiTy → IProp GF)
    (func rawWithCapFn : Function) (rawWithCapName : FnName) (rawWithCapPtr : ThinPointer (BasicProvenance Unit))
    (a1 rawCap t1 t2 t3 t4 t5 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01_a : ln 0 ≠ a1)
    (ht_ge : ∀ t ∈ [t1, t2, t3, t4, t5], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, a1, t1, t2, t3, t4, t5].Nodup)
    (hf0 : func.locals.get (ln 0) = some (vecCanonTy X86_64)) (hfa1 : func.locals.get a1 = some u64Ty)
    (hf1 : func.locals.get t1 = some vecRawCanonTy) (hf2 : func.locals.get t2 = some stdNonNullThinTy)
    (hf3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hf4 : func.locals.get t4 = some u64Ty) (hf5 : func.locals.get t5 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t1],
      .Call (.Constant (.FnPointer rawWithCapName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local a1)] (.Local t1) (some w1) uw1, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t1) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5,
       .Assign (.Local t2) (.Load (.Field (.Local t1) 0)),
       .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t2))),
       .Assign (.Local t4) (.Load (.Field (.Local t1) 1)),
       .Assign (.Local t5) (.Constant (.Int 0) u64Ty),
       .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t3), .Load (.Local t4), .Load (.Local t5)] (vecCanonTy X86_64)),
       .StorageDead t5, .StorageDead t4, .StorageDead t3, .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hrw_ptr : pc.env.fn_ptrs.get rawWithCapName = some rawWithCapPtr)
    (hrw_from : (pc.env.fnFromPtr (.Ptr (rawWithCapPtr.widen none))).run = .ret (.ok rawWithCapFn))
    (hrw_wf : Function.Wf X86_64 rawWithCapFn pc.env.prog) (hrw_vsz : rawWithCapFn.localsValidSize X86_64 = true)
    (hrw_conv : func.calling_convention = rawWithCapFn.calling_convention)
    (hrw_ret : rawWithCapFn.locals.get rawWithCapFn.ret = some vecRawCanonTy)
    (hrw_args : rawWithCapFn.args = [rawCap]) (hrw_a1 : rawWithCapFn.locals.get rawCap = some u64Ty) :
    lfn_spec pc TermPost rawWithCapFn (rawVecWithCapInFullLFnSpec pc TermPost elemSz elemAl bufTyOf cap) ⊢@{IProp GF}
      lfn_spec pc TermPost func (vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst cap Ψ) := by
  iintro #Hrw_wp
  unfold vecWithCapacityLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ihave #Hrw_live : live_fn_spec pc.env TermPost rawWithCapFn
      (fun a => iprop((⌜a = [(.Int cap.val, u64Ty)]⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((rawVecWithCapPost pc elemSz elemAl bufTyOf cap rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)) $$ []
  · iapply (lfn_spec_to_live_fn_spec_frame (pc := pc) TermPost rawWithCapFn
      (rawVecWithCapInFullLFnSpec pc TermPost elemSz elemAl bufTyOf cap) γt F
      (fun a => iprop(⌜a = [(.Int cap.val, u64Ty)]⌝ ∗ NaPool γt (↑unsyncN)))
      (fun rv => iprop(rawVecWithCapPost pc elemSz elemAl bufTyOf cap rv ∗ NaPool γt (↑unsyncN)))
      (fun a => by
        dsimp only [rawVecWithCapInFullLFnSpec, withUnsyncNaPool]
        by_cases hzo : elemSz.bytesNat == 0 ∨ cap.toNat == 0
        · simp only [hzo, ↓reduceIte]; exact BI.sep_mono_left BI.sep_emp.2
        · simp only [hzo, ↓reduceIte, hsafe]; exact BI.sep_mono_left BI.sep_emp.2)
      (fun _ => .rfl))
    unfold lfn_spec lfn_wp live_fn_wp; iexact Hrw_wp
  have ht1_ge := ht_ge t1 (by simp); have ht2_ge := ht_ge t2 (by simp)
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have hne01_v := vec_nodup_get_ne ht_nodup 0 1; have hne02 := vec_nodup_get_ne ht_nodup 0 2; have hne03 := vec_nodup_get_ne ht_nodup 0 3
  have hne04 := vec_nodup_get_ne ht_nodup 0 4; have hne05 := vec_nodup_get_ne ht_nodup 0 5; have hne06 := vec_nodup_get_ne ht_nodup 0 6
  have hne12 := vec_nodup_get_ne ht_nodup 1 2; have hne13 := vec_nodup_get_ne ht_nodup 1 3; have hne14 := vec_nodup_get_ne ht_nodup 1 4
  have hne15 := vec_nodup_get_ne ht_nodup 1 5; have hne16 := vec_nodup_get_ne ht_nodup 1 6
  have hne23 := vec_nodup_get_ne ht_nodup 2 3; have hne24 := vec_nodup_get_ne ht_nodup 2 4; have hne25 := vec_nodup_get_ne ht_nodup 2 5; have hne26 := vec_nodup_get_ne ht_nodup 2 6
  have hne34 := vec_nodup_get_ne ht_nodup 3 4; have hne35 := vec_nodup_get_ne ht_nodup 3 5; have hne36 := vec_nodup_get_ne ht_nodup 3 6
  have hne45 := vec_nodup_get_ne ht_nodup 4 5; have hne46 := vec_nodup_get_ne ht_nodup 4 6; have hne56 := vec_nodup_get_ne ht_nodup 5 6
  have hwf0 : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hwf1 : vecRawCanonTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdNonNullThinTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hwf5 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hsz_16 : Target.validSize X86_64 ⟨16⟩ = true := by decide
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
  have hcap_rep : u64IntTy.canRepresent cap.val = true := by
    rw [UScalar.val_eq_toNat]; exact x86_64_usize_canRepresent_ofNat cap.toNat_lt
  obtain ⟨hpos, hrep⟩ := isValidVecAlign_pos_lt64 hal
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%hargs_eq, Hna, Hwp⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (by rw [vec_with_capacity_itree_safe hsafe, wpWith_pure] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_with_capacity_itree (Eff := Eff) (rustLayoutOfSized elemSz elemAl) cap) Ψ ⊢@{IProp GF} |={⊤}=> Ψ []) $$ Hwp with Hψ
  imodintro
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = [(.Int cap.val, u64Ty)]⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F) ∗
        live_fn_spec pc.env TermPost rawWithCapFn
          (fun a => iprop((⌜a = [(.Int cap.val, u64Ty)]⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
          (fun rv => iprop((rawVecWithCapPost pc elemSz elemAl bufTyOf cap rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))))
      (fun rv => iprop(⌜vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true⌝ ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 (vecCanonTy X86_64) u64Ty ⟨24⟩ ⟨8⟩ ⟨3⟩ (min ⟨3⟩ (Target.intMaxAlign X86_64)) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01_a) rfl ty_layout_u64_X86_64 ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 v1 ty1 fr' hlive hprova0 hprovaa1 _ _ _ _
    iintro ⟨⟨⟨⟨%ha1_eq, Hna'⟩, Hpool'⟩, #Hrw_live⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    iapply (live_wp_storageLive_fresh (loc := t1))
    { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact vecRawCanonTy_layout? }
    { exact hlive.get_none (std_hasLocal_cons_ne hne02 (std_hasLocal_cons_ne hne12 (std_hasLocal_nil _))) }; { exact hsz_16 }
    inext; iintro %id1 %addr1 %hb1 Htok1 Hun1
    let pt1 : ThinPointer (BasicProvenance Unit) := { addr := addr1, provenance := some (id1, ()) }
    have hlive1 := (hlive.insert_fresh (loc := t1) pt1 ht1_ge (std_hasLocal_cons_ne hne02 (std_hasLocal_cons_ne hne12 (std_hasLocal_nil _)))).2
    iapply (std_live_wp_call_1 widePtrWf_X86_64 (argLocCal := rawCap)
      (Pre := fun a => iprop((⌜a = [(.Int cap.val, u64Ty)]⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (Post := fun rv => iprop((rawVecWithCapPost pc elemSz elemAl bufTyOf cap rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)))
    { exact hbb0 }; { rfl }; { rfl }; { exact hfa1 }; { exact hlive1.get (by live_mem) }; { exact hwfa1 }; { exact ty_hasNoSafePtrs_u64 }
    { exact hf1 }; { exact hlive1.get (by live_mem) }; { exact hrw_ptr }; { exact hrw_from }; { exact hrw_wf }; { exact hrw_vsz }
    { exact hrw_conv }; { exact hrw_ret }; { exact checkAbiCompatibility_vecRawCanonTy }; { exact hrw_args }; { exact hrw_a1 }; { exact std_abi_self_u64 }
    inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hpa1]; { iexact Hpa1 }
    isplitl [Hna' Hpool']
    · isplitr [Hpool']
      · isplitr; · ipureintro; rfl
        iexact Hna'
      · iexact Hpool'
    isplitr; · iexact Hrw_live
    iintro %rv ⟨⟨Hpost_rw, Hna''⟩, Hpool''⟩ _ Hpt1 Hpa1_un
    dsimp only [StackFrame.jumpToBlock]
    std_opt_val_goto widePtrWf_X86_64 hlive1 hwf1 Hpt1 vecRawCanonTy_hasNoSafePtrs at hbbW1, hf1, hw1
    std_sl_hl hlive1 pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb1, hf2, hsz_8
    std_sl_hl hlive1 pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb1, hf3, hsz_8
    std_sl_hl hlive1 pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hsz_8
    std_sl_hl hlive1 pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hf5, hsz_8
    ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1 Hpa1_un]
    · (iapply (live_local_slot_res_of_uninit pc.env func a1 pa1 ida1 ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign X86_64)) u64Ty hfa1 ty_layout_u64_X86_64 hprovaa1)
       iframe Htoka1 Hpa1_un)
    have hstmt4 : (0 : Int) + 1 + 1 + 1 + 1 = Int.ofNat ([Statement.StorageLive t2, Statement.StorageLive t3, Statement.StorageLive t4, Statement.StorageLive t5] : SpecList Statement).length := rfl
    have htail : ∀ (rawPtr : MrThinPtr) (capVal : Int),
        SpecInt.inBounds rawPtr.addr .Unsigned (Target.ptrSize X86_64) = true →
        rawPtr.addr ≠ 0 → u64IntTy.canRepresent capVal = true →
        stackSlotTok X86_64 id0 .Stack ret_ptr'.addr ⟨24⟩ ⟨3⟩ ∗
          live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) (vecCanonTy X86_64) ∗
          stackSlotTok X86_64 id1 .Stack pt1.addr ⟨16⟩ ⟨3⟩ ∗
          live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
            (vecRawCanonMrVal (rawPtr.widen none) capVal) vecRawCanonTy ∗
          stackSlotTok X86_64 id2 .Stack pt2.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
          live_place_pts_uninit X86_64 pc.env { ptr := pt2.widen none, aligned := true } (.own 1) stdNonNullThinTy ∗
          stackSlotTok X86_64 id3 .Stack pt3.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
          live_place_pts_uninit X86_64 pc.env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
          stackSlotTok X86_64 id4 .Stack pt4.addr (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64)) ∗
          live_place_pts_uninit X86_64 pc.env { ptr := pt4.widen none, aligned := true } (.own 1) u64Ty ∗
          stackSlotTok X86_64 id5 .Stack pt5.addr (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64)) ∗
          live_place_pts_uninit X86_64 pc.env { ptr := pt5.widen none, aligned := true } (.own 1) u64Ty ∗
          live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) (vecCanonTy X86_64) ∗
          (∀ ret_val caller_th',
            ⌜({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem X86_64)).jumpToBlock nb' = .ret caller_th'⌝ -∗
            (⌜vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] ret_val ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F) -∗
            live_place_pts X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) ret_val (vecCanonTy X86_64) -∗
            threadWP pc.env TermPost tid' caller_th') ∗
          live_local_slot_res X86_64 pc.env func (a1, pa1) ∗
          ((vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] (vecCanonMrVal (rawPtr.widen none) capVal 0) ∗
            NaPool γt (↑unsyncN) ∗ NaPool γt F) ⊢
          cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
            { stack := (callers' ++ [caller_fr']) ++
                [{ func := func,
                   locals := (((((fr_locals.insertOnly t1 pt1).insertOnly t2 pt2).insertOnly t3 pt3).insertOnly t4 pt4).insertOnly t5 pt5),
                   stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
                   next_block := b1, next_stmt := (0 : Int) + 1 + 1 + 1 + 1, extra := () }],
              state := .Enabled, unwind_payloads := up' } := by
      intro rawPtr capVal hraw_inb hraw_nz hcap_val_rep
      rw [hstmt4]
      iintro ⟨Htok0, Hun0, Htok1, Hpt1, Htok2, Hun2, Htok3, Hun3, Htok4, Hun4, Htok5, Hun5, Hdst', Hcont', Hslot_a1, Hpost, Hna'', Hpool''⟩
      iapply (vec_raw_to_vec_tail_cfg TermPost func (ln 2) tid' callers' caller_fr' nb' ub' caller_ret_ptr' ret_ptr' up'
        t1 t2 t3 t4 t5 b1 [.StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5]
        id0 id1 id2 id3 id4 id5 pt1 pt2 pt3 pt4 pt5 rawPtr capVal [(a1, pa1)] _
        hret hf0 hf1 hf2 hf3 hf4 hf5 hwf0 hwf1 hwf2 hwf3 hwf4 hwf5 ht_ge
        ⟨hne56.symm, hne46.symm, hne36.symm, hne26.symm, hne45.symm, hne35.symm, hne25.symm, hne34.symm, hne24.symm, hne23.symm,
          hne06.symm, hne05.symm, hne04.symm, hne03.symm, hne02.symm⟩
        (by intro loc hm h
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm h
            subst hm; rcases h with h | h | h | h | h | h
            · exact hne12 h
            · exact hne13 h
            · exact hne14 h
            · exact hne15 h
            · exact hne16 h
            · exact hne01_v h.symm)
        hlive1 hbb1 hprova0 rfl hprov2 hprov3 hprov4 hprov5 hb1 hraw_inb hraw_nz hcap_val_rep
        (fun rv => iprop(⌜vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hun0]; { iexact Hun0 }
      isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hun2]; { iexact Hun2 }
      isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }
      isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4]; { iexact Hun4 }
      isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5]; { iexact Hun5 }
      isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
      isplitl [Hslot_a1]; · (simp only [listSep]; isplitl [Hslot_a1]; { iexact Hslot_a1 }; itrivial)
      isplitr; · (ipureintro; exact hsafe)
      iframe Hpost Hna'' Hpool''
    by_cases hzo : elemSz.bytesNat = 0 ∨ cap.toNat = 0
    · have hzo_b : (elemSz.bytesNat == 0 ∨ cap.toNat == 0) = true := by rcases hzo with h | h <;> simp [h]
      have hpost_rw : rawVecWithCapPost (GF := GF) pc elemSz elemAl bufTyOf cap rv ⊢
          iprop(⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝) := by
        unfold rawVecWithCapPost; simp only [hzo_b, ↓reduceIte]; exact .rfl
      icases hpost_rw $$ Hpost_rw with %hrv; subst hrv
      have hpt1_d : live_place_pts (GF := GF) X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
          (vecRawCanonMrVal (vecDanglingPtr elemAl) 0) vecRawCanonTy ⊢
          live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1)
            (vecRawCanonMrVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0) vecRawCanonTy := .rfl
      ihave Hpt1 := hpt1_d $$ Hpt1
      iapply (htail ⟨elemAl.bytes, none⟩ 0 hrep (Int.ne_of_gt hpos) hrep0)
      iframe Htok0 Hun0 Htok1 Hpt1 Htok2 Hun2 Htok3 Hun3 Htok4 Hun4 Htok5 Hun5 Hdst' Hcont' Hslot_a1 Hna'' Hpool''
      have hex_d : extractVecFields? (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0) =
          some ((({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none), 0, 0) := rfl
      have hpc : ⊢@{IProp GF} vecSem.concretizes (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0)
            (vecCanonMrVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0) ∗
          vecSem.ownNoAddr γt (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0) :=
        h_concr γt _ _ ⟨({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none, 0, 0, hex_d, rfl, hrep, rfl, hrep0, hrep0⟩
      iapply (vecHiTyRelWithSem_hiOwnVal_of_rel H_T elemSz elemAl vecSem br hZst γt []
        (vecCanonLLBCVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0)
        (vecCanonMrVal (({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none) 0 0))
      isplitr; · (ihave ⟨H1, _⟩ := hpc; iexact H1)
      isplitr; · (ihave ⟨_, H2⟩ := hpc; iexact H2)
      iapply (vecOwnRel_dangling_empty H_T elemSz elemAl hal γt hex_d)
    · have hzo_f : (elemSz.bytesNat == 0 ∨ cap.toNat == 0) = false := by
        cases h1 : (elemSz.bytesNat == 0) <;> cases h2 : (cap.toNat == 0) <;> simp_all
      have hnz : elemSz.bytesNat ≠ 0 := fun hz => hzo (Or.inl hz)
      have hcap_pos : 0 < cap.toNat := Nat.pos_of_ne_zero (fun hc => hzo (Or.inr hc))
      have hpost_rw : rawVecWithCapPost (GF := GF) pc elemSz elemAl bufTyOf cap rv ⊢
          ∃ (aid : AllocId) (ptr : MrThinPtr) (allocSz : Size),
            ⌜rv = vecRawCanonMrVal (ptr.widen none) cap.val ∧
              0 < ptr.addr ∧ elemAl.isAligned ptr.addr = true ∧
              SpecInt.inBounds (ptr.addr + allocSz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
              SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
              ptr.provenance = some (aid, ()) ∧
              allocSz.bytesNat = cap.toNat * elemSz.bytesNat ∧
              allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1)⌝ ∗
            stackSlotTok X86_64 aid .Heap ptr.addr allocSz elemAl ∗
            live_place_pts_uninit X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
              (bufTyOf cap.toNat) := by
        unfold rawVecWithCapPost; simp only [hzo_f, Bool.false_eq_true, ↓reduceIte, hsafe]; exact .rfl
      icases hpost_rw $$ Hpost_rw with
        ⟨%aid, %ptr, %allocSz, %⟨hrv, hpos_p, hal_p, hinb_end, hinb_addr, hprov_p, hsz_eq, hsz_max⟩, Htok_h, Hun_h⟩
      subst hrv
      iapply (htail ptr cap.val hinb_addr (Int.ne_of_gt hpos_p) hcap_rep)
      iframe Htok0 Hun0 Htok1 Hpt1 Htok2 Hun2 Htok3 Hun3 Htok4 Hun4 Htok5 Hun5 Hdst' Hcont' Hslot_a1 Hna'' Hpool''
      have hlay_b : (bufTyOf cap.toNat).layout? X86_64 = some (.Sized allocSz elemAl) := by
        have hb := hbufLay cap.toNat hcap_pos
        have hasz_eq : allocSz = ⟨cap.toNat * elemSz.bytesNat⟩ := by cases allocSz; subst hsz_eq; rfl
        rwa [hasz_eq]
      have hex_c : extractVecFields? (vecCanonLLBCVal (ptr.widen none) cap.val 0) =
          some (ptr.widen none, cap.val, 0) := rfl
      have hpc : ⊢@{IProp GF} vecSem.concretizes (vecCanonLLBCVal (ptr.widen none) cap.val 0)
            (vecCanonMrVal (ptr.widen none) cap.val 0) ∗
          vecSem.ownNoAddr γt (vecCanonLLBCVal (ptr.widen none) cap.val 0) :=
        h_concr γt _ _ ⟨ptr.widen none, cap.val, 0, hex_c, rfl, hinb_addr, rfl, hcap_rep, hrep0⟩
      iapply (vecHiTyRelWithSem_hiOwnVal_of_rel H_T elemSz elemAl vecSem br hZst
        γt [] (vecCanonLLBCVal (ptr.widen none) cap.val 0) (vecCanonMrVal (ptr.widen none) cap.val 0))
      isplitr; · (ihave ⟨H1, _⟩ := hpc; iexact H1)
      isplitr; · (ihave ⟨_, H2⟩ := hpc; iexact H2)
      iapply (vecOwnRel_of_heap_alloc H_T elemSz elemAl hal hnz γt aid ptr cap allocSz (bufTyOf cap.toNat)
        hcap_pos hsz_eq hsz_max hlay_b hpos_p hal_p hinb_end hprov_p rfl)
      iframe Htok_h Hun_h
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hna Hpool Hrw_live] Hret Hargs Hdst [Hcont Hψ]
  · ipureintro; exact hp
  · isplitr [Hrw_live]
    · isplitr [Hpool]
      · isplitr
        · ipureintro; exact hargs_eq
        · iexact Hna
      · iexact Hpool
    · try unfold live_fn_spec live_fn_wp
      iexact Hrw_live
  · iintro %rv %cth %hj ⟨%hsf, Hpost, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hpost Hna' Hψ Hp'] Hpt
    · ipureintro; exact hj
    · isplitl [Hpost Hna' Hψ]
      · isplitr; · (ipureintro; exact hsf)
        iframe Hpost Hna' Hψ
      · iexact Hp'

/-- `Vec::with_capacity(cap)` capacity-overflow branch (`vecWithCapSafeBound ... = false`)
    closing into `vecWithCapacityLFnSpec` from `ldiverging_fn_spec`. -/
theorem lfn_spec_vecWithCapacity_overflow
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (cap : Usize64)
    (hfail : vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = false)
    (Ψ : List H_T.HiTy → IProp GF) (func : Function) :
    ldiverging_fn_spec pc TermPost func (fun _ args => iprop(⌜args = [(.Int cap.val, u64Ty)]⌝ ∗ TermPost .Abort))
      ⊢@{IProp GF}
      lfn_spec pc TermPost func (vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst cap Ψ) := by
  unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp vecWithCapacityLFnSpec lfn_spec lfn_wp live_fn_wp
  iintro #Hdiv; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%harg, Hna, Hwp⟩, Hpool⟩ Hret Hargs Hdst _
  iapply threadWP_fupd
  imod (by rw [vec_with_capacity_itree_overflow hfail]
           dsimp only [_root_.Aeneas.ITree.panic]; rw [wpWith_term_eq] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_with_capacity_itree (Eff := Eff) (rustLayoutOfSized elemSz elemAl) cap) Ψ
      ⊢@{IProp GF} |={⊤}=> TermPost .Abort) $$ Hwp with Habort
  imodintro
  iapply Hdiv $$ %γt %F %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Habort Hpool] Hret Hargs
  · ipureintro; exact hp
  · isplitl [Habort]; · isplitr; · { ipureintro; exact harg }; iexact Habort
    iexact Hpool

end VecNewAndWithCapProofs

section VecSharedBorrowHelpers

omit [LLBCBaseGS GF] in
theorem vec_opt_validate_ref_local
    (TermPost : TerminationInfo → IProp GF)
    (func : Function) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (b0 : BbName) (pre_stmts tail_stmts : List Statement) (term : Terminator)
    (a1 : LocalName) (pa1 : ThinPointer (BasicProvenance Unit))
    (mutk : Mutability) (vecPt : PointeeInfo) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (dq_vec : DFrac) (p_vec : MrPlace) (mv_vec : MrValue)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++ tail_stmts, term, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true])
    (hfa1 : func.locals.get a1 = some (.Ptr (.Ref mutk vecPt)))
    (hwf_ref : (Ty.Ptr (.Ref mutk vecPt)).Wf X86_64 pc.env.prog)
    (hla1 : fr_locs.get a1 = some pa1)
    (hmeta : p_vec.ptr.metadata = none) :
    let refTy := Ty.Ptr (.Ref mutk vecPt)
    let fr : StackFrame (BasicMem X86_64) :=
      { func := func, locals := fr_locs, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
        next_block := b0, next_stmt := 0, extra := () }
    live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) refTy ∗
      live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
      (live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) refTy -∗
        live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) -∗
        live_place_inbounds X86_64 p_vec ⟨24⟩ -∗
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [{ fr with next_stmt := Int.ofNat pre_stmts.length }],
            state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro refTy fr
  rcases hpre with rfl | rfl
  · iintro ⟨Ha1, Hpvec, #Hinb, Hk⟩
    iapply Hk $$ Ha1 Hpvec Hinb
  · iintro ⟨Ha1, Hpvec, #Hinb, Hk⟩
    have hne : ((0 : Int) == SpecList.len ([Statement.Validate (.Local a1) true] ++ tail_stmts)) = false := by
      simp only [SpecList.len, List.length_cons, List.length_append, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hstmt0 : SpecList.indexAtM ([Statement.Validate (.Local a1) true] ++ tail_stmts) 0 =
        .ret (.Validate (.Local a1) true) := rfl
    iapply (cfg_region_wp_stmt pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr up _
      (.Validate (.Local a1) true) hbb0 hne hstmt0
      iprop(live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) refTy ∗
        (live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) ∗ live_place_inbounds X86_64 p_vec ⟨24⟩) ∗
        (live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) refTy -∗
          live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) -∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ -∗
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [{ fr with next_stmt := Int.ofNat [Statement.Validate (.Local a1) true].length }],
              state := .Enabled, unwind_payloads := up })) ?_)
    · iapply (iwp_evalStatement_validate_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Local a1) true _ _)
      iintro ⟨Ha1', ⟨Hpvec', #Hinb'⟩, Hk'⟩
      ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
        pc.env a1 fr refTy pa1 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr .Enabled up)
        hfa1 hla1 $$ []
      · itrivial
      iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres
      rcases res with ⟨⟨p', ty'⟩, th1⟩
      rcases Prod.mk.inj hres.symm with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta]; rfl
      have hder : iprop(live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) ∗
            live_place_inbounds X86_64 p_vec ⟨24⟩) ⊢
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_vec.ptr) refTy).run) @>
            langH X86_64 (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
            {{ fun () => iprop(live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) ∗
              live_place_inbounds X86_64 p_vec ⟨24⟩) }} := by
        iintro ⟨Hpv, #Hi⟩
        ihave Hwp := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
          (Ms := ⊤) pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) (.Ref mutk vecPt) vecPt
          ⟨24⟩ ⟨3⟩ rfl hsz_pt vecCanonTy_layout? $$ [Hpv]
        · iframe Hpv Hi
        iapply IrisITree.wpi_wand $$ Hwp; iintro %u Hpv'; cases u; iframe Hpv' Hi
      iexists .Ptr p_vec.ptr, iprop(live_place_pts X86_64 pc.env p_vec dq_vec mv_vec (vecCanonTy X86_64) ∗
        live_place_inbounds X86_64 p_vec ⟨24⟩)
      isplitr; · ipureintro; exact ⟨hwf_ref, widePtrWf_X86_64, ⟨callers ++ [caller_fr], fr, rfl⟩, hder⟩
      isplitl [Ha1']; · iexact Ha1'
      isplitl [Hpvec']; · iframe Hpvec' Hinb'
      iintro ⟨Ha1'', Hpvec'', #Hinb''⟩
      iexists (callers ++ [caller_fr]), fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      have h1_eq : (0 : Int) + 1 = Int.ofNat ([Statement.Validate (.Local a1) true] : List Statement).length := rfl
      rw [h1_eq]; iapply Hk' $$ Ha1'' Hpvec'' Hinb''
    · iframe Ha1 Hpvec Hinb Hk

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vec_live_place_pts_extract_aligned
    (env : GlobalEnv (BasicMem X86_64)) (p_vec : MrPlace) (dq : DFrac)
    (ptr : MrPtr) (cap len : Int) :
    live_place_pts X86_64 env p_vec dq (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ⊢@{IProp GF}
      ⌜(⟨3⟩ : Align).isAligned p_vec.ptr.thin_pointer.addr = true⌝ ∗
      live_place_pts X86_64 env p_vec dq (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) := by
  iintro Hpts
  icases live_place_pts_extract_layout env p_vec dq (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) $$ Hpts with
    ⟨%sz, %al, ⟨%hlay, _, %hal, _⟩, Hpts'⟩
  rw [vecCanonTy_layout?] at hlay
  injection hlay with h1; injection h1 with hsz hal_eq
  subst hsz hal_eq
  isplitr; · ipureintro; exact hal
  iexact Hpts'

private theorem vec_shr_field_load_return_cfg
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_shr : ∀ γt q p u, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).shrPlace γt q p u)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Immutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (field : Nat) (foff : Offset)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) (Int.ofNat field)))],
      .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true])
    (hfield : ([(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
      ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])[field]? = some (foff, .Int (IntType.usizeTy X86_64)))
    (hle : foff.raw ≤ 24) (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize X86_64) = true)
    (Post : LLBCThreadId → MrValue → IProp GF)
    (hpost : ∀ (γt : LLBCThreadId) (ptr : MrPtr) (cap len : Int),
      ⌜VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧
        (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap)⌝ -∗
      ([.Ptr ptr, .Int cap, .Int len][field]?.elim (iprop(⌜False⌝)) fun vf =>
        iprop(NaPool γt (↑unsyncN) ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ -∗ Post γt vf ∗ NaPool γt (↑unsyncN)))) :
    ⊢@{IProp GF} lfn_spec pc TermPost func
      (withUnsyncNaPool
        { Pre := fun γt args =>
            iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
                p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
                p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
              live_place_inbounds X86_64 p_vec ⟨24⟩)
          Post := Post }) := by
  subst callerPtrTy
  unfold withUnsyncNaPool lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  have hwf0 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : (Ty.Ptr (.Ref .Immutable vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hwf_vec : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := vecCanonTy_wf pc.env.prog
  have hlay_u64m : u64Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64))) := rfl
  have hlay_ref : (Ty.Ptr (.Ref .Immutable vecPt)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨⟨%⟨hargs_eq, hmeta, hal, _⟩, Hshr, #Hinb⟩, Hna⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hshr_conv : ∀ xs' ws' u',
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs' ws' u' ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs' ws' u' := fun xs' ws' u' => by
    unfold HiTyRel.shrHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_shr γt q p_vec u').mp; iexact Hp
    · iexact Hr
    · iapply (h_shr γt q p_vec u').mpr; iexact Hp
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref .Immutable vecPt))]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((Post γt rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 u64Ty (.Ptr (.Ref .Immutable vecPt))
      ⟨8⟩ (Target.ptrSize X86_64) (min ⟨3⟩ (Target.intMaxAlign X86_64)) (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      ty_layout_u64_X86_64 hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 v1 ty1 fr' hlive hprova0 hprovaa1 hcomp1 _ _ _
    iintro ⟨⟨⟨⟨%ha1_eq, Hshr', #Hinb'⟩, Hna'⟩, Hpool'⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases (hshr_conv xs ws u).mp $$ Hshr' with Hshr'
    icases vecHiTyRel_shrHiPlace_unpack H_T elemSz elemAl hZst γt q p_vec xs ws u $$ Hshr' with
      ⟨%ptr, %cap, %len, %⟨_, hhdr, _, hbr⟩, Hpvec, Hrest_shr⟩
    icases vec_live_place_pts_extract_aligned pc.env p_vec (.own q) ptr cap len $$ Hpvec with
      ⟨%hpv_al, Hpvec⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ .Return a1 pa1 .Immutable vecPt hpt_lay (.own q) p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne : (Int.ofNat pre_stmts.length == SpecList.len (pre_stmts ++
        [.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) (Int.ofNat field)))])) = false := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hstmt_fld : SpecList.indexAtM (pre_stmts ++
        [.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) (Int.ofNat field)))])
        (Int.ofNat pre_stmts.length) =
        .ret (.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) (Int.ofNat field)))) := by
      rw [← Int.add_zero (Int.ofNat pre_stmts.length)]; exact vec_indexAtM_append_add _ _ 0
    have hinbs_f := vecCanonTy_field_inbounds p_vec.ptr.thin_pointer hpv_pos hpv_inb
    have hget_m : ∃ vf, ([Value.Ptr ptr, .Int cap, .Int len] : List MrValue)[field]? = some vf := by
      have hlt : field < 3 := by
        rcases field with _ | _ | _ | _ <;> simp_all
      exact ⟨_, List.getElem?_eq_getElem (by simpa using hlt)⟩
    obtain ⟨vf, hvf⟩ := hget_m
    have hinb_addr : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + foff.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
      cases field with
      | zero => simp at hfield
      | succ f1 => cases f1 with
        | zero => simp at hfield; subst foff; exact hinbs_f.2.1
        | succ f2 => cases f2 with
          | zero => simp at hfield; subst foff; exact hinbs_f.2.2
          | succ _ => simp at hfield
    have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
      rcases p_vec with ⟨p, a⟩; dsimp only at hal; subst hal; rfl
    have hpt_al : (⟨3⟩ : Align).isAligned p_vec.ptr.thin_pointer.addr = true := hpv_al
    have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta]; rfl
    have hal_pt : pc.env.computeAlign vecPt.layout p_vec.ptr.metadata = .ret ⟨3⟩ := by
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta]; rfl
    have hlay_fld : u64Ty.layout? X86_64 = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign X86_64))) := ty_layout_u64_X86_64
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := ln 0) (r := a1)
      (ptr_ty := .Ref .Immutable vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩)
      (field := field) (foff := foff) (field_ty := .Int (IntType.usizeTy X86_64))
      (totalSz := ⟨24⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (dq_r := .own 1) (dq_p := .own q) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := vf))
    { exact hbb0 }; { exact hne }; { exact hstmt_fld }
    { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hfa1 }; { exact hlive.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwf0 }; { exact ty_hasNoSafePtrs_u64 }; { rfl }; { exact hmeta }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpt_al }; { exact hfield }
    { exact hvf }; { exact hlay_fld }; { exact hle }; { exact hinb_off }; { exact hinb_addr }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpt_al }
    inext; isplitl [Hun0]; { rw [show (.Int (IntType.usizeTy X86_64) : Ty) = u64Ty from rfl]; iexact Hun0 }
    isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [hp_vec_eq]; iexact Hpvec }
    isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp0 Ha1 Hpvec _
    have hlen_end : ((Int.ofNat pre_stmts.length + 1) == SpecList.len (pre_stmts ++
        [.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) (Int.ofNat field)))])) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_iff_eq.mpr (by omega)
    ihave Hshr_back : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u $$ [Hrest_shr Hpvec]
    · iapply (hshr_conv xs ws u).mpr
      iapply Hrest_shr; dsimp only [vecCanonMrVal, vecCanonTy]; rw [← hp_vec_eq]; iexact Hpvec
    have hpost_ent := hpost γt ptr cap len
    rw [hvf] at hpost_ent; dsimp only [Option.elim] at hpost_ent
    have hpost_spec : NaPool γt (↑unsyncN) ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
        live_place_inbounds X86_64 p_vec ⟨24⟩ ⊢ Post γt vf ∗ NaPool γt (↑unsyncN) := by
      iintro ⟨Hna'', Hsh, #Hi⟩
      ihave Hwand := hpost_ent $$ []
      · ipureintro; exact ⟨hhdr, hbr⟩
      iapply Hwand; iframe Hna'' Hsh Hi
    ihave Hpost_res := hpost_spec $$ [Hna' Hshr_back]
    · iframe Hna' Hshr_back Hinb'
    ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1 Ha1]
    · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
        (.Ptr p_vec.ptr) (.Ptr (.Ref .Immutable vecPt)) hfa1 hlay_ref hprovaa1)
      iframe Htoka1 Ha1
    iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := ⟨8⟩)
      (ret_al := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (Post := fun rv => iprop((Post γt rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)))
    { exact hbb0 }; { exact hlen_end }; { rfl }; { rfl }; { dsimp only; rw [hret]; exact hf0 }
    { dsimp only; rw [hret]; exact hlive.get (by live_mem) }
    { dsimp only; rw [hret]; exact hlive.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
    { exact hprova0 }; { exact ty_layout_u64_X86_64 }; { exact hwf0 }; { exact ty_hasNoSafePtrs_u64 }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { rw [show u64Ty = .Int (IntType.usizeTy X86_64) from rfl]; iexact Hp0 }
    isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
    isplitl [Hslot_a1]
    · unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial
    isplitl [Hpost_res]; { iexact Hpost_res }
    iexact Hpool'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Hna Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · isplitr [Hna]
      · isplitr; · ipureintro; exact hargs_eq
        iframe Hshr Hinb
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨Hpost_r, Hpool'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hpost_r Hpool'] Hpt
    · ipureintro; exact hj
    · iframe Hpost_r Hpool'

end VecSharedBorrowHelpers

section VecLenIsEmptyCapacityProofs

/-- End-to-end CFG verification of `Vec::<T>::len(&self) -> usize` (`vecLenLFnSpec`),
    unconditional for both ZST `Vec<()>` and non-ZST `Vec<T>` at arbitrary fraction `q : Qp`. -/
theorem lfn_spec_vecLen (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_shr : ∀ γt q p u, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).shrPlace γt q p u)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Immutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2))],
      .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (vecLenLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) := by
  have h16 : ((Target.ptrSize X86_64).mulNat 2).raw ≤ 24 := by decide
  have hinb16 : SpecInt.inBounds ((Target.ptrSize X86_64).mulNat 2).bytes .Signed (Target.ptrSize X86_64) = true := by decide
  refine .trans (vec_shr_field_load_return_cfg TermPost H_T elemSz elemAl vecSem br h_shr hZst
    callerPtrTy vecPt hcaller hpt_lay q p_vec xs ws u hpv_pos hpv_inb func a1 b0 pre_stmts
    2 ((Target.ptrSize X86_64).mulNat 2) hwf_fn hstart hargs hret ha1_lt hne01 hf0 hfa1 hbb0 hpre rfl h16 hinb16
    (fun γt rv => iprop(∃ n : Usize64,
      ⌜rv = .Int (Int.ofNat xs.length) ∧ n.toNat = xs.length ∧ n.val = Int.ofNat xs.length⌝ ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)) ?_) ?_
  · intro γt ptr cap len
    iintro %⟨hhdr, _⟩
    dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim]
    iintro ⟨Hna, Hshr, #Hi⟩
    have hlt : xs.length < 2^64 := by
      have hrep := hhdr.2.2.1
      rw [hhdr.1] at hrep
      simpa using (x86_64_usize_canRepresent_toNat_lt hrep).2
    isplitr [Hna]
    · iexists usize64OfNat xs.length hlt
      isplitr; · ipureintro; exact ⟨by rw [hhdr.1], usize64OfNat_toNat hlt, usize64OfNat_val hlt⟩
      iframe Hshr Hi
    · iexact Hna
  · unfold vecLenLFnSpec
    refine lfn_spec_mono pc TermPost func _ _ (fun γt args => ?_) (fun γt rv => ?_)
    · unfold withUnsyncNaPool; dsimp only
      iintro ⟨%hp, Hna, Hshr, #Hi⟩
      isplitr [Hna]
      · isplitr; · ipureintro; exact hp
        iframe Hshr Hi
      · iexact Hna
    · unfold withUnsyncNaPool; dsimp only
      iintro ⟨⟨%n, %hn, Hshr, #Hi⟩, Hna⟩
      iexists n; isplitr; · ipureintro; exact hn
      iframe Hna Hshr Hi

/-- End-to-end CFG verification of `Vec::<T>::capacity(&self) -> usize` (`vecCapacityLFnSpec`)
    for non-ZST `elemSz.bytesNat ≠ 0` (`self.cap`). -/
theorem lfn_spec_vecCapacity_nonZst (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_shr : ∀ γt q p u, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).shrPlace γt q p u)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hnz : elemSz.bytesNat ≠ 0)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Immutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 1))],
      .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (vecCapacityLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) := by
  have h8 : (Target.ptrSize X86_64).raw ≤ 24 := by decide
  have hinb8 : SpecInt.inBounds (Target.ptrSize X86_64).bytes .Signed (Target.ptrSize X86_64) = true := by decide
  refine .trans (vec_shr_field_load_return_cfg TermPost H_T elemSz elemAl vecSem br h_shr hZst
    callerPtrTy vecPt hcaller hpt_lay q p_vec xs ws u hpv_pos hpv_inb func a1 b0 pre_stmts
    1 (Target.ptrSize X86_64) hwf_fn hstart hargs hret ha1_lt hne01 hf0 hfa1 hbb0 hpre rfl h8 hinb8
    (fun γt rv => iprop(∃ capOut : Usize64,
      ⌜rv = .Int capOut.val ∧ vec_capacity_model (rustLayoutOfSized elemSz elemAl) xs capOut⌝ ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)) ?_) ?_
  · intro γt ptr cap len
    iintro %⟨hhdr, hbr⟩
    dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim]
    iintro ⟨Hna, Hshr, #Hi⟩
    obtain ⟨hcap_nn, hcap_lt⟩ := x86_64_usize_canRepresent_toNat_lt hhdr.2.2.2.1
    let capOut := usize64OfNat cap.toNat hcap_lt
    have hcap_eq : capOut.val = cap := by
      rw [usize64OfNat_val]; simp only [Int.ofNat_eq_natCast]; exact Int.toNat_of_nonneg hhdr.2.1
    have hmod : vec_capacity_model (rustLayoutOfSized elemSz elemAl) xs capOut := by
      apply vec_capacity_model_of_header (rustLayoutOfSized elemSz elemAl) elemSz elemAl rfl xs.length ptr cap len hhdr hbr capOut _ xs rfl
      simp [beq_false_of_ne hnz, hcap_eq]
    isplitr [Hna]
    · iexists capOut
      isplitr; · ipureintro; exact ⟨by rw [hcap_eq], hmod⟩
      iframe Hshr Hi
    · iexact Hna
  · unfold vecCapacityLFnSpec
    refine lfn_spec_mono pc TermPost func _ _ (fun γt args => ?_) (fun γt rv => ?_)
    · unfold withUnsyncNaPool; dsimp only
      iintro ⟨%hp, Hna, Hshr, #Hi⟩
      isplitr [Hna]
      · isplitr; · ipureintro; exact hp
        iframe Hshr Hi
      · iexact Hna
    · unfold withUnsyncNaPool; dsimp only
      iintro ⟨⟨%c, %hc, Hshr, #Hi⟩, Hna⟩
      iexists c; isplitr; · ipureintro; exact hc
      iframe Hna Hshr Hi

/-- End-to-end CFG verification of `Vec::<T>::capacity(&self) -> usize` (`vecCapacityLFnSpec`)
    for ZST `elemSz.bytesNat = 0` (`usize::MAX`). -/
theorem lfn_spec_vecCapacity_zst (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_shr : ∀ γt q p u, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).shrPlace γt q p u)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hz : elemSz.bytesNat = 0)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Immutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (func : Function) (a1 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++ [.Assign (.Local (ln 0)) (.Constant (.Int stdUsizeMax) u64Ty)],
      .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (vecCapacityLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) := by
  subst callerPtrTy
  unfold vecCapacityLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  have hwf0 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : (Ty.Ptr (.Ref .Immutable vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hlay_u64m : u64Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64))) := rfl
  have hlay_ref : (Ty.Ptr (.Ref .Immutable vecPt)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  have hlt_max : vecUsizeMaxNat < 2^64 := by unfold vecUsizeMaxNat; decide
  let capOut := usize64OfNat vecUsizeMaxNat hlt_max
  have hcap_val : capOut.val = stdUsizeMax := usize64OfNat_val hlt_max
  have hrep_max : u64IntTy.canRepresent stdUsizeMax = true := by
    rw [← vecUsizeMaxNat_eq_stdUsizeMax]; exact x86_64_usize_canRepresent_ofNat hlt_max
  have hmod : vec_capacity_model (rustLayoutOfSized elemSz elemAl) xs capOut :=
    (vec_capacity_model_zst hz).mpr hcap_val
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hmeta, hal, _⟩, Hna, Hshr, #Hinb⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hshr_conv : ∀ xs' ws' u',
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs' ws' u' ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs' ws' u' := fun xs' ws' u' => by
    unfold HiTyRel.shrHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_shr γt q p_vec u').mp; iexact Hp
    · iexact Hr
    · iapply (h_shr γt q p_vec u').mpr; iexact Hp
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref .Immutable vecPt))]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = .Int capOut.val⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 u64Ty (.Ptr (.Ref .Immutable vecPt))
      ⟨8⟩ (Target.ptrSize X86_64) (min ⟨3⟩ (Target.intMaxAlign X86_64)) (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      ty_layout_u64_X86_64 hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 v1 ty1 fr' hlive hprova0 hprovaa1 hcomp1 _ _ _
    iintro ⟨⟨⟨⟨%ha1_eq, Hshr', #Hinb'⟩, Hna'⟩, Hpool'⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases (hshr_conv xs ws u).mp $$ Hshr' with Hshr'
    icases vecHiTyRel_shrHiPlace_unpack H_T elemSz elemAl hZst γt q p_vec xs ws u $$ Hshr' with
      ⟨%ptr, %cap, %len, %_, Hpvec, Hrest_shr⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ .Return a1 pa1 .Immutable vecPt hpt_lay (.own q) p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne : (Int.ofNat pre_stmts.length == SpecList.len (pre_stmts ++
        [.Assign (.Local (ln 0)) (.Constant (.Int stdUsizeMax) u64Ty)])) = false := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hstmt0 : SpecList.indexAtM (pre_stmts ++ [.Assign (.Local (ln 0)) (.Constant (.Int stdUsizeMax) u64Ty)])
        (Int.ofNat pre_stmts.length) = .ret (.Assign (.Local (ln 0)) (.Constant (.Int stdUsizeMax) u64Ty)) := by
      rw [← Int.add_zero (Int.ofNat pre_stmts.length)]; exact vec_indexAtM_append_add _ _ 0
    dsimp only [fr']
    iapply (live_wp_assign_const_int_uninit widePtrWf_X86_64)
    { exact hbb0 }; { exact hne }; { exact hstmt0 }
    { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hrep_max }
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
    have hlen_end : ((Int.ofNat pre_stmts.length + 1) == SpecList.len (pre_stmts ++
        [.Assign (.Local (ln 0)) (.Constant (.Int stdUsizeMax) u64Ty)])) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_iff_eq.mpr (by omega)
    ihave Hshr_back : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u $$ [Hrest_shr Hpvec]
    · iapply (hshr_conv xs ws u).mpr; iapply Hrest_shr; iexact Hpvec
    ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1 Ha1]
    · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
        (.Ptr p_vec.ptr) (.Ptr (.Ref .Immutable vecPt)) hfa1 hlay_ref hprovaa1)
      iframe Htoka1 Ha1
    iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := ⟨8⟩)
      (ret_al := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (Post := fun rv => iprop((⌜rv = .Int capOut.val⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
    { exact hbb0 }; { exact hlen_end }; { rfl }; { rfl }; { dsimp only; rw [hret]; exact hf0 }
    { dsimp only; rw [hret]; exact hlive.get (by live_mem) }
    { dsimp only; rw [hret]; exact hlive.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
    { exact hprova0 }; { exact ty_layout_u64_X86_64 }; { exact hwf0 }; { exact ty_hasNoSafePtrs_u64 }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
    isplitl [Hslot_a1]
    · unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial
    isplitr [Hna' Hpool']
    · isplitr; · ipureintro; exact congrArg Value.Int hcap_val.symm
      iframe Hshr_back Hinb'
    · iframe Hna' Hpool'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Hna Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · isplitr [Hna]
      · isplitr; · ipureintro; exact hargs_eq
        iframe Hshr Hinb
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨⟨%hrv, Hshr', #Hinb'⟩, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hshr' Hna' Hp'] Hpt
    · ipureintro; exact hj
    · isplitr [Hp']
      · iexists capOut
        isplitr; · ipureintro; exact ⟨hrv, hmod⟩
        iframe Hna' Hshr' Hinb'
      · iexact Hp'

/-- End-to-end CFG verification of `Vec::<T>::is_empty(&self) -> bool` (`vecIsEmptyLFnSpec`),
    unconditional for both ZST `Vec<()>` and non-ZST `Vec<T>` at arbitrary fraction `q : Qp`. -/
theorem lfn_spec_vecIsEmpty (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_shr : ∀ γt q p u, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).shrPlace γt q p u)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Immutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 t1 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (hne02 : ln 0 ≠ t1) (hne12 : a1 ≠ t1)
    (hf0 : func.locals.get (ln 0) = some .Bool) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf1 : func.locals.get t1 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t1,
       .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Local (ln 0)) (.BinOp (.Rel .Eq) (.Load (.Local t1)) (.Constant (.Int 0) u64Ty)),
       .StorageDead t1], .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (vecIsEmptyLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) := by
  subst callerPtrTy
  unfold vecIsEmptyLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  have hwf0 : Ty.Bool.Wf X86_64 pc.env.prog := by rw [Ty.Wf, Ty.checkWf]; rfl
  have hwfa1 : (Ty.Ptr (.Ref .Immutable vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hwf1 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_vec : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := vecCanonTy_wf pc.env.prog
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
  have hlay_bool : Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_ref : (Ty.Ptr (.Ref .Immutable vecPt)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  have hlay_u64m : u64Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) (min ⟨(Size.fromBytesConst 8).bytes.toNat.log2⟩ (Target.intMaxAlign X86_64))) := rfl
  have hno_bool : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hrel_eq : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare (Int.ofNat xs.length) 0) =
      (.Bool xs.isEmpty, .Bool) := by
    cases xs with
    | nil => rfl
    | cons _ tl =>
      have hc : compare (Int.ofNat (tl.length + 1)) 0 = Ordering.gt := by
        change (if Int.ofNat (tl.length + 1) < 0 then Ordering.lt else if Int.ofNat (tl.length + 1) = 0 then Ordering.eq else Ordering.gt) = Ordering.gt
        have hgt : (0 : Int) < Int.ofNat (tl.length + 1) := Int.natCast_pos.mpr (Nat.succ_pos _)
        rw [ite_eq_right (fun h => absurd h (by omega)), ite_eq_right (fun h => absurd h (by omega))]
      change @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare (Int.ofNat (tl.length + 1)) 0) = (.Bool false, .Bool)
      rw [hc]; rfl
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hmeta, hal, _⟩, Hna, Hshr, #Hinb⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hshr_conv : ∀ xs' ws' u',
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs' ws' u' ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs' ws' u' := fun xs' ws' u' => by
    unfold HiTyRel.shrHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_shr γt q p_vec u').mp; iexact Hp
    · iexact Hr
    · iapply (h_shr γt q p_vec u').mpr; iexact Hp
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref .Immutable vecPt))]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = .Bool xs.isEmpty⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 .Bool (.Ptr (.Ref .Immutable vecPt))
      (Size.fromBytesConst 1) (Target.ptrSize X86_64) Align.ONE (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      hlay_bool hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 v1 ty1 fr' hlive hprova0 hprovaa1 _ _ _ _
    iintro ⟨⟨⟨⟨%ha1_eq, Hshr', #Hinb'⟩, Hna'⟩, Hpool'⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases (hshr_conv xs ws u).mp $$ Hshr' with Hshr'
    icases vecHiTyRel_shrHiPlace_unpack H_T elemSz elemAl hZst γt q p_vec xs ws u $$ Hshr' with
      ⟨%ptr, %cap, %len, %⟨_, hhdr, _, _⟩, Hpvec, Hrest_shr⟩
    icases vec_live_place_pts_extract_aligned pc.env p_vec (.own q) ptr cap len $$ Hpvec with
      ⟨%hpv_al, Hpvec⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ .Return a1 pa1 .Immutable vecPt hpt_lay (.own q) p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne_st : ∀ k : Nat, k < 4 → (Int.ofNat pre_stmts.length + Int.ofNat k == SpecList.len (pre_stmts ++
        ([.StorageLive t1,
          .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Local (ln 0)) (.BinOp (.Rel .Eq) (.Load (.Local t1)) (.Constant (.Int 0) u64Ty)),
          .StorageDead t1] : SpecList Statement))) = false := by
      intro k hk; simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hst : ∀ k : Nat, Int.ofNat pre_stmts.length + Int.ofNat k + 1 = Int.ofNat pre_stmts.length + Int.ofNat (k + 1) := by
      intro k; simp only [Int.ofNat_eq_natCast]; omega
    let frOf (k : Nat) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
      { func := func, locals := locs, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b0, next_stmt := Int.ofNat pre_stmts.length + Int.ofNat k, extra := () }
    dsimp only [fr']
    have hns0 : Int.ofNat pre_stmts.length = Int.ofNat pre_stmts.length + Int.ofNat 0 := (Int.add_zero _).symm
    rw [hns0]
    rw [show StackFrame.mk func fr_locals (.BackToCaller (some nb') ub' caller_ret_ptr') b0
        (Int.ofNat pre_stmts.length + Int.ofNat 0) () = frOf 0 fr_locals from rfl]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) (frOf 0 fr_locals) up' _ t1 u64Ty ⟨8⟩ ⟨3⟩)
    { exact hbb0 }; { exact hne_st 0 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf1 }; { exact ty_layout_u64_X86_64 }
    { exact hlive.get_none (std_hasLocal_cons_ne hne02 (std_hasLocal_cons_ne hne12 (std_hasLocal_nil _))) }; { exact hsz_8 }
    inext; iintro %id1 %addr1 %hb1 Htok1 Hun1
    let pt1 : ThinPointer (BasicProvenance Unit) := { addr := addr1, provenance := some (id1, ()) }
    have hlive1 := (hlive.insert_fresh (loc := t1) pt1 ht1_ge (std_hasLocal_cons_ne hne02 (std_hasLocal_cons_ne hne12 (std_hasLocal_nil _)))).2
    have hstep0 : ({ frOf 0 fr_locals with locals := fr_locals.insertOnly t1 pt1, next_stmt := (frOf 0 fr_locals).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 1 (fr_locals.insertOnly t1 pt1) := by simp [frOf]
    rw [hstep0]
    have hinbs_f := vecCanonTy_field_inbounds p_vec.ptr.thin_pointer hpv_pos hpv_inb
    have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
      rcases p_vec with ⟨p, a⟩; dsimp only at hal; subst hal; rfl
    have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta]; rfl
    have hal_pt : pc.env.computeAlign vecPt.layout p_vec.ptr.metadata = .ret ⟨3⟩ := by
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta]; rfl
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t1) (r := a1)
      (ptr_ty := .Ref .Immutable vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 2)
      (foff := (Target.ptrSize X86_64).mulNat 2) (field_ty := .Int (IntType.usizeTy X86_64))
      (totalSz := ⟨24⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (dq_r := .own 1) (dq_p := .own q) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Int len))
    { exact hbb0 }; { exact hne_st 1 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf1 }; { exact hlive1.get (by live_mem) }; { exact hfa1 }; { exact hlive1.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwf1 }; { exact ty_hasNoSafePtrs_u64 }; { rfl }; { exact hmeta }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }
    { rfl }; { exact ty_layout_u64_X86_64 }; { decide }; { decide }; { exact hinbs_f.2.2 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun1]; { rw [show (.Int (IntType.usizeTy X86_64) : Ty) = u64Ty from rfl]; iexact Hun1 }
    isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [hp_vec_eq]; iexact Hpvec }
    isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp1 Ha1 Hpvec _
    have hstep1 : ({ frOf 1 (fr_locals.insertOnly t1 pt1) with next_stmt := (frOf 1 (fr_locals.insertOnly t1 pt1)).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 2 (fr_locals.insertOnly t1 pt1) := by dsimp only [frOf]; rw [hst 1]
    rw [hstep1]
    have hlen_xs : len = Int.ofNat xs.length := hhdr.1
    rw [hlen_xs]
    iapply (std_live_wp_assign_relop_int_zero_uninit widePtrWf_X86_64 (dst := ln 0) (src := t1) (op := .Eq)
      (int_ty := IntType.usizeTy X86_64) (dq := .own 1) (x := Int.ofNat xs.length) (b := xs.isEmpty))
    { exact hbb0 }; { exact hne_st 2 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf0 }; { exact hlive1.get (by live_mem) }; { exact hf1 }; { exact hlive1.get (by live_mem) }
    { exact hwf0 }; { exact hwf1 }; { exact hrep0 }; { exact hrel_eq }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }
    iintro Hp0 Hp1
    have hstep2 : ({ frOf 2 (fr_locals.insertOnly t1 pt1) with next_stmt := (frOf 2 (fr_locals.insertOnly t1 pt1)).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 3 (fr_locals.insertOnly t1 pt1) := by dsimp only [frOf]; rw [hst 2]
    rw [hstep2]
    obtain ⟨l0, hr1, hl0⟩ := hlive1.remove ht1_ge (by live_mem)
    have hr1_eq : LLBC.removeLocal t1 ((t1, pt1) :: (ln 0, ret_ptr') :: [(a1, pa1)]) = [(ln 0, ret_ptr'), (a1, pa1)] := by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne02, std_removeLocal_cons_ne hne12, std_removeLocal_nil]
    rw [hr1_eq] at hl0
    iapply (live_wp_storageDead (loc := t1) (locals' := l0))
    { exact hbb0 }; { exact hne_st 3 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf1 }; { exact ty_layout_u64_X86_64 }; { exact hr1 }; { rfl }
    inext; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { rw [show u64Ty = .Int (IntType.usizeTy X86_64) from rfl]; iexact Hp1 }
    have hstep3 : ({ frOf 3 (fr_locals.insertOnly t1 pt1) with locals := l0, next_stmt := (frOf 3 (fr_locals.insertOnly t1 pt1)).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 4 l0 := by dsimp only [frOf]; rw [hst 3]
    rw [hstep3]
    have hlen_end : (Int.ofNat pre_stmts.length + Int.ofNat 4 == SpecList.len (pre_stmts ++
        ([.StorageLive t1,
          .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Local (ln 0)) (.BinOp (.Rel .Eq) (.Load (.Local t1)) (.Constant (.Int 0) u64Ty)),
          .StorageDead t1] : SpecList Statement))) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_iff_eq.mpr (by omega)
    ihave Hshr_back : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u $$ [Hrest_shr Hpvec]
    · iapply (hshr_conv xs ws u).mpr
      iapply Hrest_shr; dsimp only [vecCanonMrVal, vecCanonTy]; rw [← hp_vec_eq, ← hlen_xs]; iexact Hpvec
    ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1 Ha1]
    · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
        (.Ptr p_vec.ptr) (.Ptr (.Ref .Immutable vecPt)) hfa1 hlay_ref hprovaa1)
      iframe Htoka1 Ha1
    iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := Size.fromBytesConst 1) (ret_al := Align.ONE)
      (rest := [(a1, pa1)])
      (Post := fun rv => iprop((⌜rv = .Bool xs.isEmpty⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
    { exact hbb0 }; { exact hlen_end }; { rfl }; { rfl }; { rw [hret]; exact hf0 }
    { rw [hret]; exact hl0.get (by live_mem) }
    { rw [hret]; exact hl0.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
    { exact hprova0 }; { exact hlay_bool }; { exact hwf0 }; { exact hno_bool }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
    isplitl [Hslot_a1]
    · unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial
    isplitr [Hna' Hpool']
    · isplitr; · ipureintro; rfl
      iframe Hshr_back Hinb'
    · iframe Hna' Hpool'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Hna Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · isplitr [Hna]
      · isplitr; · ipureintro; exact hargs_eq
        iframe Hshr Hinb
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨⟨%hrv, Hshr', #Hinb'⟩, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hshr' Hna' Hp'] Hpt
    · ipureintro; exact hj
    · isplitr [Hp']
      · isplitr; · ipureintro; exact hrv
        iframe Hna' Hshr' Hinb'
      · iexact Hp'

end VecLenIsEmptyCapacityProofs

section VecSliceAndClearProofs

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vec_sliceRef_layout? (mutk : Mutability) (pointee : PointeeInfo)
    (elemSz : Size) (elemAl : Align) (hsl : pointee.layout = .Slice elemSz elemAl) :
    (Ty.Ptr (.Ref mutk pointee)).layout? X86_64 =
      some (.Sized ((Target.ptrSize X86_64).mulNat 2) (Target.ptrAlign X86_64)) := by
  have hmk : (PtrType.Ref mutk pointee).metaKind = .ElementCount := by
    simp [PtrType.metaKind, hsl, LayoutStrategy.metaKind]
  unfold Ty.layout?
  rw [ite_eq_right (by simp [hmk])]

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vec_sliceRef_abi_self (mutk : Mutability) (pointee : PointeeInfo)
    (elemSz : Size) (elemAl : Align) (hsl : pointee.layout = .Slice elemSz elemAl) :
    checkAbiCompatibility (.Ptr (.Ref mutk pointee)) (.Ptr (.Ref mutk pointee)) = .ret true := by
  have hmk : (PtrType.Ref mutk pointee).metaKind = .ElementCount := by
    simp [PtrType.metaKind, hsl, LayoutStrategy.metaKind]
  rw [checkAbiCompatibility.eq_def]
  simp [hmk]
  rfl

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vec_elemCount_inBounds_signed {elemSz : Size} {elemAl : Align}
    {xsLen cap : Nat} {allocSz : Size}
    (hal : 1 ≤ elemAl.bytesNat)
    (hcap : xsLen = 0 ∨ (xsLen ≤ cap ∧ allocSz.bytesNat = cap * elemSz.bytesNat ∧
      allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1))) :
    SpecInt.inBounds (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes .Signed (Target.ptrSize X86_64) = true := by
  rcases hcap with rfl | ⟨hle, hasz, hmax⟩
  · rw [Nat.mul_zero]; decide
  · have hmul : elemSz.bytesNat * xsLen ≤ allocSz.bytesNat := by
      rw [hasz, Nat.mul_comm]; exact Nat.mul_le_mul_right elemSz.bytesNat hle
    have hmax_nat : allocSz.bytesNat ≤ 2^63 - 1 := by
      have hal1 : (1 : Int) ≤ elemAl.bytes := by
        change (1 : Int) ≤ Int.ofNat elemAl.bytesNat; exact Int.ofNat_le.mpr hal
      have hmax' : (allocSz.raw : Int) ≤ 9223372036854775807 - (elemAl.bytes - 1) := by
        simpa [Size.bytes, vecIsizeMax] using hmax
      change allocSz.raw ≤ 2^63 - 1; omega
    have hlt : (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes < Int.ofNat (2 ^ 63) := by
      change Int.ofNat (elemSz.bytesNat * xsLen) < Int.ofNat (2 ^ 63)
      exact Int.ofNat_lt.mpr (by omega)
    have hnn : 0 ≤ (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes := Int.natCast_nonneg _
    have h63 : (Target.ptrSize X86_64).raw * 8 - 1 = 63 := rfl
    have h64 : (Target.ptrSize X86_64).raw * 8 = 64 := rfl
    have h2 : (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes < Int.ofNat (2 ^ ((Target.ptrSize X86_64).raw * 8 - 1)) := by
      rw [h63]; exact hlt
    have hM : (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes < Int.ofNat (2 ^ ((Target.ptrSize X86_64).raw * 8)) := by
      rw [h64]; have h63_64 : Int.ofNat (2 ^ 63) < Int.ofNat (2 ^ 64) := by decide
      exact Int.lt_trans hlt h63_64
    unfold SpecInt.inBounds SpecInt.bringInBounds
    have hnz : (Target.ptrSize X86_64).isZero = false := rfl
    have heq : ((⟨elemSz.bytesNat * xsLen⟩ : Size).bytes).emod (Int.ofNat (2 ^ ((Target.ptrSize X86_64).raw * 8))) =
        (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes := Int.emod_eq_of_lt hnn hM
    simp only [hnz, Bool.not_false, Bool.true_and, beq_iff_eq, heq]
    have hnot : ¬ (⟨elemSz.bytesNat * xsLen⟩ : Size).bytes ≥ Int.ofNat (2 ^ ((Target.ptrSize X86_64).raw * 8 - 1)) :=
      Int.not_le.mpr h2
    exact (ite_eq_right (fun h => absurd h hnot)).symm

/-- Reversible `ptr_inbounds_alive` accessor for shared slice `(sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace`
    across mask `E ⊆ ⊤` (used by `Vec::as_slice`). -/
def VecSliceShrInboundsAcc (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (sliceSem : SemTyInterp X86_64 GF pc)
    (sbr : SliceSemBridge pc H_T.semInterp sliceSem) (E : CoPset) : Prop :=
  ∀ (γt : LLBCThreadId) (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
    (sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs ws (.slice us) ∗
      live_place_inbounds X86_64 p_slice ⟨xs.length * elemSz.bytesNat⟩ ⊢@{IProp GF}
      |={⊤, E}=> ∃ dq_al : DFrac,
        ptr_inbounds_alive X86_64 p_slice.ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al ∗
        (ptr_inbounds_alive X86_64 p_slice.ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al ={E, ⊤}=∗
          (sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs ws (.slice us))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Automatic `VecSliceShrInboundsAcc ... ⊤` for any `UnsafeCell`-free `H_T` whose `shrPlace`
    unpacks to `live_place_pts` (all scalars, `bool`, `char`, `()`, `Box`, `Vec`, `Arc`, ADTs). -/
theorem vecSliceShrInboundsAcc_of_shrCopy (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (sliceSem : SemTyInterp X86_64 GF pc)
    (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (hsz_eq : sbr.elem_sz = elemSz) (hal_eq : sbr.elem_al = elemAl)
    (hShrCopy : ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (u : LLBCVal),
      H_T.semInterp.shrPlace γt q p u ⊢@{IProp GF}
        ∃ mv : MrValue,
          live_place_pts X86_64 pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty ∗
          (live_place_pts X86_64 pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty -∗
            H_T.semInterp.shrPlace γt q p u)) :
    VecSliceShrInboundsAcc H_T elemSz sliceSem sbr ⊤ := by
  intro γt q p_slice xs ws us
  have helay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl) := by
    rw [← hsz_eq, ← hal_eq]; exact sbr.elem_layout
  by_cases hzero : xs.length * elemSz.bytesNat = 0
  · iintro ⟨Hsl, _⟩
    have hmul0 : (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes = 0 := by
      have h0 : elemSz.bytesNat * xs.length = 0 := by rw [Nat.mul_comm]; exact hzero
      change Int.ofNat (elemSz.bytesNat * xs.length) = 0; rw [h0]; rfl
    imodintro; iexists .discard
    isplitr [Hsl]
    · unfold ptr_inbounds_alive; rw [hmul0]; simp only [↓reduceIte]; itrivial
    · iintro _; imodintro; iexact Hsl
  · have hx_pos : 0 < xs.length := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hsz_pos : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    iintro ⟨Hsl, #Hinb⟩
    unfold HiTyRel.shrHiPlace
    dsimp only [sliceHiTyRelWithSem, sliceShrRel]
    icases Hsl with ⟨⟨%hwlen, HshrRel⟩, Hspl⟩
    icases (sbr.shrPlace_slice_iff γt q p_slice us).mp $$ Hspl with Hspl'
    iunfold sliceShrPlace at Hspl'
    icases Hspl' with ⟨%hp_pure, Helems⟩
    ihave %hz_len := BigSepL2.bigSepL2_length $$ HshrRel
    have hus_len : us.length = xs.length := by
      have hz : (xs.zip ws).length = min xs.length ws.length := List.length_zip; omega
    cases us with
    | nil => simp only [List.length_nil] at hus_len; omega
    | cons u0 us_tl =>
      rw [BigSepL.bigSepL_cons.to_eq]
      icases Helems with ⟨Hu0, Hu_tl⟩
      icases (hShrCopy γt q (sliceElemPlace p_slice sbr.elem_sz 0) u0) $$ Hu0 with ⟨%mv0, Hpts0, Hclose_u0⟩
      icases live_place_pts_with_alive_acc pc.env (sliceElemPlace p_slice sbr.elem_sz 0) (.own q) mv0
          H_T.semInterp.resolvedTy.ty elemSz elemAl helay hsz_pos $$ Hpts0 with
        ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, _⟩, #Hinfo0, Hraw0, Hal0, Hclose_pts0⟩
      have hinb_unfold : live_place_inbounds (T := X86_64) (GF := GF) p_slice ⟨xs.length * elemSz.bytesNat⟩ =
          iprop(∃ id kind ba asz aal,
            ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
              0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
              (p_slice.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.bytesNat⟩ : Size).bytes ≤ asz.bytes⌝ ∗
            alloc_info (T := X86_64) id kind ba asz aal) := by
        unfold live_place_inbounds; exact ite_eq_right (fun h => absurd h hzero)
      have hinb' : live_place_inbounds (T := X86_64) (GF := GF) p_slice ⟨xs.length * elemSz.bytesNat⟩ ⊢
          iprop(∃ id kind ba asz aal,
            ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
              0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
              (p_slice.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.bytesNat⟩ : Size).bytes ≤ asz.bytes⌝ ∗
            alloc_info (T := X86_64) id kind ba asz aal) := by rw [hinb_unfold]
      icases hinb' $$ Hinb with ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1⟩
      have hprov0' : p_slice.ptr.thin_pointer.provenance = some (id0, ()) := by
        simpa [sliceElemPlace_provenance] using hprov0
      have hid_eq : id0 = id1 := by rw [hprov0'] at hprov1; cases hprov1; rfl
      subst hid_eq
      ihave %heq_info := alloc_info_agree (T := X86_64) id0 kind0 kind1 ba0 ba1 asz0 asz1 aal0 aal1 $$ Hinfo0 Hinfo1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_info
      have htot_gt : (0 : Int) < (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes := by
        change (0 : Int) < Int.ofNat (elemSz.bytesNat * xs.length)
        exact Int.natCast_pos.mpr (Nat.mul_pos hsz_pos hx_pos)
      have htot_ne : (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes ≠ 0 := Int.ne_of_gt htot_gt
      have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := X86_64) (GF := GF)
            p_slice.ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq' : IProp GF) =
          iprop(∃ id kind ba asz aal,
            ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
              0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
              (p_slice.ptr.thin_pointer.addr - ba) + ((⟨elemSz.bytesNat * xs.length⟩ : Size).bytes.natAbs : Int) ≤ asz.bytes⌝ ∗
            alloc_info (T := X86_64) id kind ba asz aal ∗
            alloc_alive (T := X86_64) id kind asz dq') := by
        intro dq'; unfold ptr_inbounds_alive; simp only [htot_ne, htot_gt, ↓reduceIte]
      let dq_al := scaleDFrac (.own q) (qpMulNat elemSz.bytesNat hsz_pos (qp_nat_inv_default asz0.bytesNat))
      imodintro; iexists dq_al
      isplitl [Hal0]
      · rw [hpi_eq dq_al]
        have hnatabs : (((⟨elemSz.bytesNat * xs.length⟩ : Size).bytes).natAbs : Int) =
            (⟨xs.length * elemSz.bytesNat⟩ : Size).bytes := by
          change ((Int.ofNat (elemSz.bytesNat * xs.length)).natAbs : Int) = Int.ofNat (xs.length * elemSz.bytesNat)
          exact congrArg Int.ofNat (Nat.mul_comm _ _)
        iexists id0, kind0, ba0, asz0, aal0
        isplitr; · ipureintro; exact ⟨hprov1, hge1, hnatabs ▸ hle1⟩
        iframe Hinfo1 Hal0
      · rw [hpi_eq dq_al]
        iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
        have hid' : id0 = id' := by rw [hprov0'] at hprov'; cases hprov'; rfl
        subst hid'
        ihave %heq' := alloc_info_agree (T := X86_64) id0 kind0 k' ba0 ba' asz0 asz' aal0 aal' $$ Hinfo1 Hi'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
        ihave Hpts0' := Hclose_pts0 $$ Hraw0 Hal'
        ihave Hu0' := Hclose_u0 $$ Hpts0'
        imodintro
        isplitl [HshrRel]
        · isplitr; · ipureintro; exact hwlen
          iexact HshrRel
        · iapply (sbr.shrPlace_slice_iff γt q p_slice (u0 :: us_tl)).mpr
          dsimp only [sliceShrPlace]
          isplitr; · ipureintro; exact hp_pure
          rw [BigSepL.bigSepL_cons.to_eq]
          iframe Hu0' Hu_tl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unconditional `ptr_inbounds_alive` accessor for ANY owned slice `(sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace`
    (including `Cell<T>` / `SpinMutex<T>`), using `H_T.hi_load_val_hiPlace` + `H_T.hi_store_val_hiPlace_top` on element `0`. -/
theorem vec_sliceOwn_ptr_inbounds_acc (H_T : HiTyRel X86_64 GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (elemSz : Size) (elemAl : Align)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (hsz_eq : sbr.elem_sz = elemSz) (hal_eq : sbr.elem_al = elemAl)
    (γt : LLBCThreadId) (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) :
    (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs (.slice vs) ∗
      live_place_inbounds X86_64 p_slice ⟨xs.length * elemSz.bytesNat⟩ ⊢@{IProp GF}
      ∃ dq_al : DFrac,
        ptr_inbounds_alive X86_64 p_slice.ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al ∗
        (ptr_inbounds_alive X86_64 p_slice.ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al ={⊤}=∗
          ∃ vs' : List LLBCVal, ⌜vs'.length = xs.length⌝ ∗
            (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs (.slice vs')) := by
  have helay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl) := by
    rw [← hsz_eq, ← hal_eq]; exact sbr.elem_layout
  by_cases hzero : xs.length * elemSz.bytesNat = 0
  · iintro ⟨Hsl, _⟩
    icases slice_ownHiPlace_meta_withSem H_T sliceSem sbr γt p_slice xs vs $$ Hsl with ⟨⟨%hlen, _⟩, Hsl⟩
    have hmul0 : (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes = 0 := by
      have h0 : elemSz.bytesNat * xs.length = 0 := by rw [Nat.mul_comm]; exact hzero
      change Int.ofNat (elemSz.bytesNat * xs.length) = 0; rw [h0]; rfl
    iexists .discard
    isplitr [Hsl]
    · unfold ptr_inbounds_alive; rw [hmul0]; simp only [↓reduceIte]; itrivial
    · iintro _; imodintro; iexists vs; isplitr; · ipureintro; exact hlen
      iexact Hsl
  · have hx_pos : 0 < xs.length := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hsz_pos : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    iintro ⟨Hsl, #Hinb⟩
    icases slice_ownHiPlace_meta_withSem H_T sliceSem sbr γt p_slice xs vs $$ Hsl with ⟨⟨%hlen, _⟩, Hsl⟩
    have hvs_pos : 0 < vs.length := hlen ▸ hx_pos
    icases slice_ownHiPlace_index_acc_withSem H_T sliceSem sbr γt p_slice xs vs (i := 0) hvs_pos $$ Hsl with
      ⟨%hix0, H0, Hrestore0⟩
    icases H_T.hi_load_val_hiPlace γt (sliceElemPlace p_slice sbr.elem_sz 0) (xs[0]'hix0) (vs[0]'hvs_pos) hsized $$ H0 with
      ⟨%mv0, Hpts0, _, Hmv0⟩
    icases live_place_pts_with_alive_acc pc.env (sliceElemPlace p_slice sbr.elem_sz 0) (.own 1) mv0
        H_T.semInterp.resolvedTy.ty elemSz elemAl helay hsz_pos $$ Hpts0 with
      ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, _⟩, #Hinfo0, Hraw0, Hal0, Hclose_pts0⟩
    have hinb_unfold : live_place_inbounds (T := X86_64) (GF := GF) p_slice ⟨xs.length * elemSz.bytesNat⟩ =
        iprop(∃ id kind ba asz aal,
          ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
            (p_slice.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.bytesNat⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := X86_64) id kind ba asz aal) := by
      unfold live_place_inbounds; exact ite_eq_right (fun h => absurd h hzero)
    have hinb' : live_place_inbounds (T := X86_64) (GF := GF) p_slice ⟨xs.length * elemSz.bytesNat⟩ ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
            (p_slice.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.bytesNat⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := X86_64) id kind ba asz aal) := by rw [hinb_unfold]
    icases hinb' $$ Hinb with ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1⟩
    have hprov0' : p_slice.ptr.thin_pointer.provenance = some (id0, ()) := by
      simpa [sliceElemPlace_provenance] using hprov0
    have hid_eq : id0 = id1 := by rw [hprov0'] at hprov1; cases hprov1; rfl
    subst hid_eq
    ihave %heq_info := alloc_info_agree (T := X86_64) id0 kind0 kind1 ba0 ba1 asz0 asz1 aal0 aal1 $$ Hinfo0 Hinfo1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_info
    have htot_gt : (0 : Int) < (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes := by
      change (0 : Int) < Int.ofNat (elemSz.bytesNat * xs.length)
      exact Int.natCast_pos.mpr (Nat.mul_pos hsz_pos hx_pos)
    have htot_ne : (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes ≠ 0 := Int.ne_of_gt htot_gt
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := X86_64) (GF := GF)
          p_slice.ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq' : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
            (p_slice.ptr.thin_pointer.addr - ba) + ((⟨elemSz.bytesNat * xs.length⟩ : Size).bytes.natAbs : Int) ≤ asz.bytes⌝ ∗
          alloc_info (T := X86_64) id kind ba asz aal ∗
          alloc_alive (T := X86_64) id kind asz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [htot_ne, htot_gt, ↓reduceIte]
    let dq_al := scaleDFrac (.own 1) (qpMulNat elemSz.bytesNat hsz_pos (qp_nat_inv_default asz0.bytesNat))
    iexists dq_al
    isplitl [Hal0]
    · rw [hpi_eq dq_al]
      have hnatabs : (((⟨elemSz.bytesNat * xs.length⟩ : Size).bytes).natAbs : Int) =
          (⟨xs.length * elemSz.bytesNat⟩ : Size).bytes := by
        change ((Int.ofNat (elemSz.bytesNat * xs.length)).natAbs : Int) = Int.ofNat (xs.length * elemSz.bytesNat)
        exact congrArg Int.ofNat (Nat.mul_comm _ _)
      iexists id0, kind0, ba0, asz0, aal0
      isplitr; · ipureintro; exact ⟨hprov1, hge1, hnatabs ▸ hle1⟩
      iframe Hinfo1 Hal0
    · rw [hpi_eq dq_al]
      iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
      have hid' : id0 = id' := by rw [hprov0'] at hprov'; cases hprov'; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := X86_64) id0 kind0 k' ba0 ba' asz0 asz' aal0 aal' $$ Hinfo1 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      ihave Hpts0' := Hclose_pts0 $$ Hraw0 Hal'
      imod hi_store_val_hiPlace_top H_T γt (sliceElemPlace p_slice sbr.elem_sz 0) (xs[0]'hix0) mv0 hsized $$
        [Hpts0' Hmv0] with ⟨%v0', H0'⟩
      · iframe Hpts0' Hmv0
      imodintro
      iexists (vs.set 0 v0')
      isplitr; · ipureintro; simp [hlen]
      have hrestore_eq :
          (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice (xs.set 0 (xs[0]'hix0)) (.slice (vs.set 0 v0')) =
          (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs (.slice (vs.set 0 v0')) := by
        rw [List.set_getElem_self hix0]
      rw [← hrestore_eq]
      iapply Hrestore0 $$ %(xs[0]'hix0) %v0' H0'

/-- Shared CFG verification core for both `Vec::as_slice` (`mutk = .Immutable, dq_vec = .own q`)
    and `Vec::as_mut_slice` (`mutk = .Mutable, dq_vec = .own 1`), reading `(ptr, len)` from
    `*a1` and returning `.BinOp (.ConstructWidePointer (.Ref mutk slPointee)) ptr len`. -/
private theorem vec_as_slice_common_cfg (TermPost : TerminationInfo → IProp GF)
    (elemSz : Size) (elemAl : Align) (mutk : Mutability) (dq_vec : DFrac)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref mutk vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (p_vec : MrPlace) (xsLen : Nat)
    (slPointee : PointeeInfo) (hsl_pt : slPointee.layout = .Slice elemSz elemAl)
    (hsl_inh : slPointee.inhabited = true)
    (func : Function) (a1 t1 t2 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (ht_nodup : [ln 0, a1, t1, t2].Nodup)
    (hf0 : func.locals.get (ln 0) = some (.Ptr (.Ref mutk slPointee)))
    (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf1 : func.locals.get t1 = some (.Ptr (.Raw .None))) (hf2 : func.locals.get t2 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t1, .StorageLive t2,
       .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
       .Assign (.Local t2) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Local (ln 0)) (.BinOp (.ConstructWidePointer (.Ref mutk slPointee)) (.Load (.Local t1)) (.Load (.Local t2))),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true])
    (ptr : MrPtr) (cap len : Int)
    (PreRest : LLBCThreadId → IProp GF) (DSlice : LLBCThreadId → MrPlace → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF)
    (hmeta_v : p_vec.ptr.metadata = none) (hal_v : p_vec.aligned = true)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_meta : ptr.metadata = none)
    (_hhdr_len : len = Int.ofNat xsLen) (hrep_len : u64IntTy.canRepresent len = true)
    (hptr_nz : ptr.thin_pointer.addr ≠ 0) (hptr_al : elemAl.isAligned ptr.thin_pointer.addr = true)
    (hptr_inb : SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hsz_inb : SpecInt.inBounds (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes .Signed (Target.ptrSize X86_64) = true)
    (hprep : ∀ γt,
      let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
      live_place_pts X86_64 pc.env p_vec dq_vec (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗ PreRest γt
        ⊢@{IProp GF} DSlice γt p_slice)
    (hacc : ∀ (γt : LLBCThreadId) (_tid' : ThreadId),
      let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
      DSlice γt p_slice ⊢@{IProp GF}
        |={⊤}=> ∃ dq_al : DFrac,
          ptr_inbounds_alive X86_64 ptr.thin_pointer (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes dq_al ∗
          (ptr_inbounds_alive X86_64 ptr.thin_pointer (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes dq_al ={⊤}=∗
            DSlice γt p_slice))
    (hderef : ∀ γt tid',
      let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
      DSlice γt p_slice ⊢
        WPi (embedLangStep tid' (pc.env.checkValueDerefLang (.Ptr p_slice.ptr) (.Ptr (.Ref mutk slPointee))).run) @>
          langH X86_64 (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
          {{ fun () => DSlice γt p_slice }})
    (hpost : ∀ γt,
      let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
      DSlice γt p_slice ⊢@{IProp GF} Post γt (.Ptr p_slice.ptr)) :
    ⊢@{IProp GF} lfn_spec pc TermPost func
      (withUnsyncNaPool
        { Pre := fun γt args =>
            iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)]⌝ ∗
              live_place_pts X86_64 pc.env p_vec dq_vec (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗
              live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ PreRest γt)
          Post := Post }) := by
  subst callerPtrTy
  unfold withUnsyncNaPool lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  have hwf0 : (Ty.Ptr (.Ref mutk slPointee)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : (Ty.Ptr (.Ref mutk vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hwf1 : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf_vec : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := vecCanonTy_wf pc.env.prog
  have hlay_ret := vec_sliceRef_layout? mutk slPointee elemSz elemAl hsl_pt
  have hlay_ref : (Ty.Ptr (.Ref mutk vecPt)).layout? X86_64 =
      some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hsz_ptr : Target.validSize X86_64 (Target.ptrSize X86_64) = true := by decide
  have hne02 := vec_nodup_get_ne ht_nodup 0 2; have hne03 := vec_nodup_get_ne ht_nodup 0 3
  have hne12 := vec_nodup_get_ne ht_nodup 1 2; have hne13 := vec_nodup_get_ne ht_nodup 1 3
  have hne23 := vec_nodup_get_ne ht_nodup 2 3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne02 hne03 hne12 hne13 hne23
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨⟨%hargs_eq, Hpvec_in, #Hinb_in, Hrest_in⟩, Hna⟩, Hpool⟩ Hret Hargs Hdst Hcont
  let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref mutk vecPt))]⌝ ∗
          live_place_pts X86_64 pc.env p_vec dq_vec (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ PreRest γt) ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((Post γt rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 (.Ptr (.Ref mutk slPointee)) (.Ptr (.Ref mutk vecPt))
      ((Target.ptrSize X86_64).mulNat 2) (Target.ptrSize X86_64) (Target.ptrAlign X86_64) (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      hlay_ret hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 v1 ty1 fr' hlive hprova0 hprovaa1 _ _ _ _
    iintro ⟨⟨⟨⟨%ha1_eq, Hpvec, #Hinb', Hrest⟩, Hna'⟩, Hpool'⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases vec_live_place_pts_extract_aligned pc.env p_vec dq_vec ptr cap len $$ Hpvec with ⟨%hpv_al, Hpvec⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ .Return a1 pa1 mutk vecPt hpt_lay dq_vec p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta_v)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne_st : ∀ k : Nat, k < 7 → (Int.ofNat pre_stmts.length + Int.ofNat k == SpecList.len (pre_stmts ++
        ([.StorageLive t1, .StorageLive t2,
          .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
          .Assign (.Local t2) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Local (ln 0)) (.BinOp (.ConstructWidePointer (.Ref mutk slPointee)) (.Load (.Local t1)) (.Load (.Local t2))),
          .StorageDead t2, .StorageDead t1] : SpecList Statement))) = false := by
      intro k hk; simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hst : ∀ k : Nat, Int.ofNat pre_stmts.length + Int.ofNat k + 1 = Int.ofNat pre_stmts.length + Int.ofNat (k + 1) := by
      intro k; simp only [Int.ofNat_eq_natCast]; omega
    let frOf (k : Nat) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
      { func := func, locals := locs, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b0, next_stmt := Int.ofNat pre_stmts.length + Int.ofNat k, extra := () }
    dsimp only [fr']
    rw [show Int.ofNat pre_stmts.length = Int.ofNat pre_stmts.length + Int.ofNat 0 from (Int.add_zero _).symm]
    rw [show StackFrame.mk func fr_locals (.BackToCaller (some nb') ub' caller_ret_ptr') b0
        (Int.ofNat pre_stmts.length + Int.ofNat 0) () = frOf 0 fr_locals from rfl]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) (frOf 0 fr_locals) up' _ t1 (.Ptr (.Raw .None)) (Target.ptrSize X86_64) (Target.ptrAlign X86_64))
    { exact hbb0 }; { exact hne_st 0 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf1 }; { exact std_rawPtr_layout?_none X86_64 }
    { exact hlive.get_none (std_hasLocal_cons_ne hne02 (std_hasLocal_cons_ne hne12 (std_hasLocal_nil _))) }; { exact hsz_ptr }
    inext; iintro %id1 %addr1 %hb1 Htok1 Hun1
    let pt1 : ThinPointer (BasicProvenance Unit) := { addr := addr1, provenance := some (id1, ()) }
    have hlive1 := (hlive.insert_fresh (loc := t1) pt1 ht1_ge (std_hasLocal_cons_ne hne02 (std_hasLocal_cons_ne hne12 (std_hasLocal_nil _)))).2
    have hstep0 : ({ frOf 0 fr_locals with locals := fr_locals.insertOnly t1 pt1, next_stmt := (frOf 0 fr_locals).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 1 (fr_locals.insertOnly t1 pt1) := by dsimp only [frOf]; rw [hst 0]
    rw [hstep0]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) (frOf 1 (fr_locals.insertOnly t1 pt1)) up' _ t2 u64Ty ⟨8⟩ ⟨3⟩)
    { exact hbb0 }; { exact hne_st 1 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf2 }; { exact ty_layout_u64_X86_64 }
    { exact hlive1.get_none (std_hasLocal_cons_ne hne23 (std_hasLocal_cons_ne hne03 (std_hasLocal_cons_ne hne13 (std_hasLocal_nil _)))) }; { exact hsz_8 }
    inext; iintro %id2 %addr2 %hb2 Htok2 Hun2
    let pt2 : ThinPointer (BasicProvenance Unit) := { addr := addr2, provenance := some (id2, ()) }
    have hlive2 := (hlive1.insert_fresh (loc := t2) pt2 ht2_ge (std_hasLocal_cons_ne hne23 (std_hasLocal_cons_ne hne03 (std_hasLocal_cons_ne hne13 (std_hasLocal_nil _))))).2
    let fr1 := frOf 1 (fr_locals.insertOnly t1 pt1)
    let locs2 := (fr_locals.insertOnly t1 pt1).insertOnly t2 pt2
    have hstep1 : ({ fr1 with locals := locs2, next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem X86_64)) =
        frOf 2 locs2 := by dsimp only [fr1, frOf]; rw [hst 1]
    rw [hstep1]
    have hinbs_f := vecCanonTy_field_inbounds p_vec.ptr.thin_pointer hpv_pos hpv_inb
    have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
      rcases p_vec with ⟨p, a⟩; dsimp only at hal_v; subst hal_v; rfl
    have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
    have hal_pt : pc.env.computeAlign vecPt.layout p_vec.ptr.metadata = .ret ⟨3⟩ := by
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
    -- Step 2: t1 := (*a1).0
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t1) (r := a1)
      (ptr_ty := .Ref mutk vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 0)
      (foff := Size.ZERO) (field_ty := .Ptr (.Raw .None))
      (totalSz := ⟨24⟩) (fieldSz := Target.ptrSize X86_64) (totalAl := ⟨3⟩) (fieldAl := Target.ptrAlign X86_64)
      (dq_r := .own 1) (dq_p := dq_vec) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Ptr ptr))
    { exact hbb0 }; { exact hne_st 2 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf1 }; { exact hlive2.get (by live_mem) }; { exact hfa1 }; { exact hlive2.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwf1 }; { exact ty_hasNoSafePtrs_rawPtr .None }; { rfl }; { exact hmeta_v }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }
    { rfl }; { exact std_rawPtr_layout?_none X86_64 }; { decide }; { decide }; { exact hinbs_f.1 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [hp_vec_eq]; iexact Hpvec }
    isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp1 Ha1 Hpvec _
    have hstep2 : ({ frOf 2 locs2 with next_stmt := (frOf 2 locs2).next_stmt + 1 } : StackFrame (BasicMem X86_64)) =
        frOf 3 locs2 := by dsimp only [frOf]; rw [hst 2]
    rw [hstep2]
    -- Step 3: t2 := (*a1).2
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t2) (r := a1)
      (ptr_ty := .Ref mutk vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 2)
      (foff := (Target.ptrSize X86_64).mulNat 2) (field_ty := .Int (IntType.usizeTy X86_64))
      (totalSz := ⟨24⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (dq_r := .own 1) (dq_p := dq_vec) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Int len))
    { exact hbb0 }; { exact hne_st 3 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf2 }; { exact hlive2.get (by live_mem) }; { exact hfa1 }; { exact hlive2.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwf2 }; { exact ty_hasNoSafePtrs_u64 }; { rfl }; { exact hmeta_v }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }
    { rfl }; { exact ty_layout_u64_X86_64 }; { decide }; { decide }; { exact hinbs_f.2.2 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun2]; { rw [show (.Int (IntType.usizeTy X86_64) : Ty) = u64Ty from rfl]; iexact Hun2 }
    isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { iexact Hpvec }
    isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp2 Ha1 Hpvec _
    have hstep3 : ({ frOf 3 locs2 with next_stmt := (frOf 3 locs2).next_stmt + 1 } : StackFrame (BasicMem X86_64)) =
        frOf 4 locs2 := by dsimp only [frOf]; rw [hst 3]
    rw [hstep3]
    -- Recombine Hpvec + Hrest into DSlice γt p_slice before ConstructWidePointer
    ihave Hdsl : DSlice γt p_slice $$ [Hpvec Hrest]
    · iapply (hprep γt); isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [← hp_vec_eq]; iexact Hpvec }; iexact Hrest
    -- Step 4: ln 0 := ConstructWidePointer (Load t1) (Load t2)
    have hptr_widen : ptr = ptr.thin_pointer.widen none := by
      rcases ptr with ⟨tp, m⟩; dsimp only at hptr_meta; subst hptr_meta; rfl
    let P_ass : IProp GF := iprop(
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) (.Ptr (.Ref mutk slPointee)) ∗
      live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) ∗
      live_place_pts X86_64 pc.env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int len) (.Int (IntType.usizeTy X86_64)) ∗
      DSlice γt p_slice ∗
      (live_place_pts X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) (.Ptr p_slice.ptr) (.Ptr (.Ref mutk slPointee)) -∗
        live_place_pts X86_64 pc.env { ptr := pt1.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) -∗
        live_place_pts X86_64 pc.env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int len) (.Int (IntType.usizeTy X86_64)) -∗
        (|={⊤}=> DSlice γt p_slice) -∗
        cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
          { stack := (callers' ++ [caller_fr']) ++ [{ frOf 4 locs2 with next_stmt := (frOf 4 locs2).next_stmt + 1 }],
            state := .Enabled, unwind_payloads := up' }))
    have hassign : ▷ P_ass ⊢
          cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
            { stack := (callers' ++ [caller_fr']) ++ [frOf 4 locs2], state := .Enabled, unwind_payloads := up' } := by
      refine live_wp_assign_place_uninit pc.env TermPost tid' (fun _ _ => iprop(False))
        (callers' ++ [caller_fr']) (frOf 4 locs2) up' _ (.Local (ln 0))
        (.BinOp (.ConstructWidePointer (.Ref mutk slPointee)) (.Load (.Local t1)) (.Load (.Local t2))) _
        hbb0 (hne_st 4 (by omega)) (by dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl) ?_
      iintro ⟨Hun0', Hp1', Hp2', Hdsl', Hk⟩
      ihave Hpl0 := iwp_evalPlace_local (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid' (Ms := ⊤)
        { stack := (callers' ++ [caller_fr']) ++ [frOf 4 locs2], state := .Enabled, unwind_payloads := up' }
        pc.env (ln 0) (frOf 4 locs2) (.Ptr (.Ref mutk slPointee)) ret_ptr'
        (Thread.curFrame_append_singleton (callers' ++ [caller_fr']) (frOf 4 locs2) .Enabled up')
        hf0 (hlive2.get (by live_mem))
      iapply IrisITree.wpi_wand $$ [Hpl0]; · iapply Hpl0; itrivial
      iintro %r0 %hr0; subst hr0; dsimp only
      iapply (iwp_evalValue_constructWidePointer_slice_safe (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
        _ pc.env (.Ref mutk slPointee) slPointee elemSz elemAl (.Load (.Local t1)) (.Load (.Local t2)) rfl hsl_pt _ P_ass)
      · iintro ⟨Hun0'', Hp1'', Hp2'', Hdsl'', Hk''⟩
        ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
          { stack := (callers' ++ [caller_fr']) ++ [frOf 4 locs2], state := .Enabled, unwind_payloads := up' }
          pc.env (frOf 4 locs2) t1 (.Ptr (.Raw .None)) pt1 (.own 1) (.Ptr ptr)
          (Thread.curFrame_append_singleton (callers' ++ [caller_fr']) (frOf 4 locs2) .Enabled up')
          hf1 (hlive2.get (by live_mem)) hwf1 (ty_hasNoSafePtrs_rawPtr .None) $$ Hp1''
        iapply IrisITree.wpi_wand $$ Hld1; iintro %r1 ⟨%hr1, Hp1'''⟩; subst hr1; dsimp only
        ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
          { stack := (callers' ++ [caller_fr']) ++ [frOf 4 locs2], state := .Enabled, unwind_payloads := up' }
          pc.env (frOf 4 locs2) t2 (.Int (IntType.usizeTy X86_64)) pt2 (.own 1) (.Int len)
          (Thread.curFrame_append_singleton (callers' ++ [caller_fr']) (frOf 4 locs2) .Enabled up')
          hf2 (hlive2.get (by live_mem)) hwf2 ty_hasNoSafePtrs_u64 $$ Hp2''
        iapply fupd_wpi
        imod hacc γt tid' $$ Hdsl'' with ⟨%dq_al, Hpi, Hclose_sl⟩
        imodintro
        iapply IrisITree.wpi_wand $$ Hld2; iintro %r2 ⟨%hr2, Hp2'''⟩; subst hr2; dsimp only
        iexists ptr.thin_pointer, len, dq_al
        isplitr
        · ipureintro; exact ⟨congrArg Value.Ptr hptr_widen, rfl, hptr_inb, hrep_len, hsz_inb, hptr_nz, hptr_al, hsl_inh⟩
        isplitl [Hpi]; · iexact Hpi
        iintro Hpi'
        isplitr; · ipureintro; exact ⟨rfl, widePtrWf_X86_64, hwf0⟩
        isplitl [Hun0'']; · iexact Hun0''
        isplitr
        · unfold val_valid ptr_valid
          isplitr; · ipureintro; exact hptr_inb
          isplitr; · ipureintro; simp [PtrType.metaKind, hsl_pt, LayoutStrategy.metaKind]; exact hrep_len
          have hnn : 0 ≤ len := (x86_64_usize_canRepresent_iff len).mp hrep_len |>.1
          have hmul : elemSz.mulM len = .ret ⟨elemSz.bytesNat * len.toNat⟩ := by
            unfold Size.mulM Size.fromBytes
            have hnot_lt : ¬ (elemSz.bytes * len < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hnn)
            simp only [hnot_lt, ↓reduceIte, Option.unwrapM, Pure.pure]
            congr 1; congr 1; change (elemSz.bytes * len).toNat = elemSz.bytesNat * len.toNat
            have heq_mul : elemSz.bytes * len = Int.ofNat (elemSz.bytesNat * len.toNat) := by
              rw [← Int.toNat_of_nonneg hnn]
              exact (Int.natCast_mul elemSz.bytesNat len.toNat).symm
            rw [heq_mul]; rfl
          have hcomp_sz : pc.env.computeSize slPointee.layout (some (.ElementCount len)) = .ret ⟨elemSz.bytesNat * len.toNat⟩ := by
            unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hsl_pt]; dsimp only
            rw [hmul]; rfl
          have hcomp_al : pc.env.computeAlign slPointee.layout (some (.ElementCount len)) = .ret elemAl := by
            unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hsl_pt]; dsimp only
            rw [hmul]; rfl
          dsimp only [PtrType.safePointee]
          iexists ⟨elemSz.bytesNat * len.toNat⟩, elemAl
          ipureintro; exact ⟨hcomp_sz, hcomp_al, hsz_inb, hptr_nz, hptr_al, hsl_inh⟩
        iintro Hp0'; iexists (callers' ++ [caller_fr']), (frOf 4 locs2)
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        iapply Hk'' $$ Hp0' Hp1''' Hp2'''
        iapply Hclose_sl; iexact Hpi'
      · dsimp only [P_ass]; iframe Hun0' Hp1' Hp2' Hdsl' Hk
    iapply hassign
    inext
    isplitl [Hun0]; · iexact Hun0
    isplitl [Hp1]; · iexact Hp1
    isplitl [Hp2]; · iexact Hp2
    isplitl [Hdsl]; · iexact Hdsl
    iintro Hp0 Hp1 Hp2 Hdsl_fupd
    iapply cfg_region_wp_fupd
    imod Hdsl_fupd with Hdsl
    imodintro
    have hstep4 : ({ frOf 4 locs2 with next_stmt := (frOf 4 locs2).next_stmt + 1 } : StackFrame (BasicMem X86_64)) =
        frOf 5 locs2 := by dsimp only [frOf]; rw [hst 4]
    rw [hstep4]
    -- Step 5: StorageDead t2
    obtain ⟨locs1, hr2, hlive_1⟩ := hlive2.remove ht2_ge (by live_mem)
    have hr2_eq : LLBC.removeLocal t2 ((t2, pt2) :: (t1, pt1) :: (ln 0, ret_ptr') :: [(a1, pa1)]) =
        [(t1, pt1), (ln 0, ret_ptr'), (a1, pa1)] := by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne23, std_removeLocal_cons_ne hne03,
        std_removeLocal_cons_ne hne13, std_removeLocal_nil]
    rw [hr2_eq] at hlive_1
    iapply (live_wp_storageDead (loc := t2) (locals' := locs1))
    { exact hbb0 }; { exact hne_st 5 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf2 }; { exact ty_layout_u64_X86_64 }; { exact hr2 }; { rfl }
    inext; isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { rw [show u64Ty = .Int (IntType.usizeTy X86_64) from rfl]; iexact Hp2 }
    have hstep5 : ({ frOf 5 locs2 with locals := locs1, next_stmt := (frOf 5 locs2).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 6 locs1 := by dsimp only [frOf]; rw [hst 5]
    rw [hstep5]
    -- Step 6: StorageDead t1
    obtain ⟨locs0, hr1, hlive_0⟩ := hlive_1.remove ht1_ge (by live_mem)
    have hr1_eq : LLBC.removeLocal t1 ((t1, pt1) :: (ln 0, ret_ptr') :: [(a1, pa1)]) =
        [(ln 0, ret_ptr'), (a1, pa1)] := by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne02, std_removeLocal_cons_ne hne12, std_removeLocal_nil]
    rw [hr1_eq] at hlive_0
    iapply (live_wp_storageDead (loc := t1) (locals' := locs0))
    { exact hbb0 }; { exact hne_st 6 (by omega) }; { dsimp only [frOf]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf1 }; { exact std_rawPtr_layout?_none X86_64 }; { exact hr1 }; { rfl }
    inext; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
    have hstep6 : ({ frOf 6 locs1 with locals := locs0, next_stmt := (frOf 6 locs1).next_stmt + 1 } :
        StackFrame (BasicMem X86_64)) = frOf 7 locs0 := by dsimp only [frOf]; rw [hst 6]
    rw [hstep6]
    have hlen_end : (Int.ofNat pre_stmts.length + Int.ofNat 7 == SpecList.len (pre_stmts ++
        ([.StorageLive t1, .StorageLive t2,
          .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
          .Assign (.Local t2) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Local (ln 0)) (.BinOp (.ConstructWidePointer (.Ref mutk slPointee)) (.Load (.Local t1)) (.Load (.Local t2))),
          .StorageDead t2, .StorageDead t1] : SpecList Statement))) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_iff_eq.mpr (by omega)
    ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1 Ha1]
    · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
        (.Ptr p_vec.ptr) (.Ptr (.Ref mutk vecPt)) hfa1 hlay_ref hprovaa1)
      iframe Htoka1 Ha1
    iapply (live_wp_return_fn_ptr_live widePtrWf_X86_64 (ret_sz := (Target.ptrSize X86_64).mulNat 2)
      (ret_al := Target.ptrAlign X86_64) (rest := [(a1, pa1)]) (D := DSlice γt p_slice)
      (Post := fun rv => iprop((Post γt rv ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)))
    { exact hbb0 }; { exact hlen_end }; { rfl }; { rfl }; { rw [hret]; exact hf0 }
    { rw [hret]; exact hlive_0.get (by live_mem) }
    { rw [hret]; exact hlive_0.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
    { exact hprova0 }; { exact hlay_ret }; { exact hwf0 }; { exact hderef γt tid' }
    isplitl [Hdsl]; · iexact Hdsl
    isplitl [Htok0]; · iexact Htok0
    isplitl [Hp0]; · iexact Hp0
    isplitl [Hdst']; · iexact Hdst'
    isplitl [Hcont']; · iexact Hcont'
    isplitl [Hslot_a1]; · (unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial)
    iintro Hdsl_ret
    isplitr [Hpool']; · isplitr [Hna']; { iapply (hpost γt); iexact Hdsl_ret }; { iexact Hna' }
    iexact Hpool'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpvec_in Hrest_in Hna Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · isplitr [Hna]
      · isplitr
        · ipureintro; exact hargs_eq
        · iframe Hpvec_in Hinb_in Hrest_in
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨Hpost_r, Hpool'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hpost_r Hpool'] Hpt
    · ipureintro; exact hj
    · iframe Hpost_r Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vecShrRel_elemCount_inBounds_signed (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    {ptr : MrPtr} {cap len : Int} (hex : extractVecFields? u = some (ptr, cap, len)) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ⌜SpecInt.inBounds (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes .Signed (Target.ptrSize X86_64) = true⌝ ∗
      vecShrRel H_T elemSz elemAl γt q xs ws u := by
  unfold vecShrRel; rw [hex]; dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
  by_cases hcz : cap == 0
  · simp only [hcz, ↓reduceIte]
    iintro ⟨⟨%hh, %hw⟩, %hle, %hxs, %hws⟩
    subst hxs hws
    have hlen0 : len.toNat = 0 := by rw [hh.1]; rfl
    isplitr
    · ipureintro; rw [hlen0]; exact vec_elemCount_inBounds_signed (elemAl := elemAl) (cap := cap.toNat) (allocSz := ⟨0⟩) (Nat.one_le_two_pow) (Or.inl rfl)
    · isplitr; · (ipureintro; exact ⟨hh, hw⟩)
      isplitr; · (ipureintro; exact hle)
      ipureintro; exact ⟨rfl, rfl⟩
  · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨⟨%hh, %hw⟩, %hle, %aid, %allocSz, %halloc, #Hi, Hun, He⟩
    have hle_nat : len.toNat ≤ cap.toNat := by
      have h1 := hh.1; have h2 := hh.2.1; simp only [Int.ofNat_eq_natCast] at h1 h2 hle; omega
    isplitr
    · ipureintro; exact vec_elemCount_inBounds_signed (Nat.one_le_two_pow) (Or.inr ⟨hle_nat, halloc.2.1, halloc.2.2.1⟩)
    · isplitr; · (ipureintro; exact ⟨hh, hw⟩)
      isplitr; · (ipureintro; exact hle)
      iexists aid, allocSz; isplitr; · (ipureintro; exact halloc)
      isplitr; · iexact Hi
      iframe Hun He

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vecOwnRel_elemCount_inBounds_signed (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal)
    {ptr : MrPtr} {cap len : Int} (hex : extractVecFields? v = some (ptr, cap, len)) :
    vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ⌜SpecInt.inBounds (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes .Signed (Target.ptrSize X86_64) = true⌝ ∗
      vecOwnRel H_T elemSz elemAl γt xs v := by
  unfold vecOwnRel; rw [hex]; dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
  by_cases hcz : cap == 0
  · simp only [hcz, ↓reduceIte]
    iintro ⟨%hh, %hle, %hxs⟩
    subst hxs
    have hlen0 : len.toNat = 0 := by rw [hh.1]; rfl
    isplitr
    · ipureintro; rw [hlen0]; exact vec_elemCount_inBounds_signed (elemAl := elemAl) (cap := cap.toNat) (allocSz := ⟨0⟩) (Nat.one_le_two_pow) (Or.inl rfl)
    · isplitr; · (ipureintro; exact hh)
      isplitr; · (ipureintro; exact hle)
      ipureintro; rfl
  · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%hh, %hle, %aid, %allocSz, %halloc, #Hi, Hun, He⟩
    have hle_nat : len.toNat ≤ cap.toNat := by
      have h1 := hh.1; have h2 := hh.2.1; simp only [Int.ofNat_eq_natCast] at h1 h2 hle; omega
    isplitr
    · ipureintro; exact vec_elemCount_inBounds_signed (Nat.one_le_two_pow) (Or.inr ⟨hle_nat, halloc.2.1, halloc.2.2.1⟩)
    · isplitr; · (ipureintro; exact hh)
      isplitr; · (ipureintro; exact hle)
      iexists aid, allocSz; isplitr; · (ipureintro; exact halloc)
      isplitr; · iexact Hi
      iframe Hun He

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecHiTyRel_shrHiPlace_split_rel (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (q : Qp) (p_vec : MrPlace)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs ws u ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? u = some (ptr, cap, len) ∧
          VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧ ws.length = xs.length ∧
          (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap) ∧
          SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
        vecShrRel H_T elemSz elemAl γt q xs ws u ∗
        live_place_pts X86_64 pc.env p_vec (.own q) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) := by
  unfold HiTyRel.shrHiPlace; dsimp only [vecHiTyRel, vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨Hsr, Hpl⟩
  icases vecShrRel_extract_header H_T elemSz elemAl γt q xs ws u $$ Hsr with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hwlen, hbr⟩, Hsr'⟩
  obtain ⟨fs, rfl⟩ := extractVecFields?_is_tuple hex
  have hlo : (LLBCVal.tuple fs).hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex).2.1
  have hty_res : (vecResolvedTy X86_64).ty = vecCanonTy X86_64 := rfl
  irevert Hpl; dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
  rw [ite_eq_right (fun h => absurd h (by simp [hlo])), hty_res]
  iintro ⟨%mv, Hpts, %hp1, _⟩
  rcases hp1 with ⟨ptr', cap', len', hex', rfl, hinb', _⟩
  rw [hex] at hex'; cases hex'
  iexists ptr, cap, len
  isplitr; · ipureintro; exact ⟨hex, hhdr, hwlen, hbr, hinb'⟩
  isplitl [Hsr']; · iexact Hsr'
  dsimp only [vecCanonMrVal]; iexact Hpts

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecHiTyRel_shrHiPlace_join_rel (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (q : Qp) (p_vec : MrPlace)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    {ptr : MrPtr} {cap len : Int}
    (hex : extractVecFields? u = some (ptr, cap, len))
    (hhdr : VecHeaderPure X86_64 elemAl ptr cap len xs.length)
    (hinb : SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ∗
      live_place_pts X86_64 pc.env p_vec (.own q) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64)
      ⊢@{IProp GF} (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs ws u := by
  unfold HiTyRel.shrHiPlace; dsimp only [vecHiTyRel, vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  obtain ⟨fs, rfl⟩ := extractVecFields?_is_tuple hex
  have hlo : (LLBCVal.tuple fs).hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex).2.1
  have hty_res : (vecResolvedTy X86_64).ty = vecCanonTy X86_64 := rfl
  dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
  rw [ite_eq_right (fun h => absurd h (by simp [hlo])), hty_res]
  iintro ⟨Hsr, Hpts⟩
  isplitl [Hsr]; · iexact Hsr
  iexists vecCanonMrVal ptr cap len
  isplitl [Hpts]; · iexact Hpts
  isplitr
  · ipureintro; exact ⟨ptr, cap, len, hex, rfl, hinb, hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩
  · ipureintro; exact ⟨vecCanonMrVal ptr cap len, ptr, cap, len, hex, rfl, hinb, hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecHiTyRel_ownHiPlace_split_rel (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) :
    (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs v ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? v = some (ptr, cap, len) ∧
          VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧
          (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap) ∧
          SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
        vecOwnRel H_T elemSz elemAl γt xs v ∗
        live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) := by
  unfold HiTyRel.ownHiPlace; dsimp only [vecHiTyRel, vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨Hown, Hpl⟩
  icases vecOwnRel_extract_header H_T elemSz elemAl γt xs v $$ Hown with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hbr⟩, Hown'⟩
  obtain ⟨fs, rfl⟩ := extractVecFields?_is_tuple hex
  have hlo : (LLBCVal.tuple fs).hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex).2.1
  have hty_res : (vecResolvedTy X86_64).ty = vecCanonTy X86_64 := rfl
  irevert Hpl; dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
  rw [ite_eq_right (fun h => absurd h (by simp [hlo])), hty_res]
  iintro ⟨%mv, Hpts, %hp1, _⟩
  rcases hp1 with ⟨ptr', cap', len', hex', rfl, hinb', _⟩
  rw [hex] at hex'; cases hex'
  iexists ptr, cap, len
  isplitr; · ipureintro; exact ⟨hex, hhdr, hbr, hinb'⟩
  isplitl [Hown']; · iexact Hown'
  dsimp only [vecCanonMrVal]; iexact Hpts

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecHiTyRel_ownHiPlace_join_rel (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    {ptr : MrPtr} {cap len : Int}
    (hex : extractVecFields? v = some (ptr, cap, len))
    (hhdr : VecHeaderPure X86_64 elemAl ptr cap len xs.length)
    (hinb : SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true) :
    vecOwnRel H_T elemSz elemAl γt xs v ∗
      live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64)
      ⊢@{IProp GF} (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs v := by
  unfold HiTyRel.ownHiPlace; dsimp only [vecHiTyRel, vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  obtain ⟨fs, rfl⟩ := extractVecFields?_is_tuple hex
  have hlo : (LLBCVal.tuple fs).hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex).2.1
  have hty_res : (vecResolvedTy X86_64).ty = vecCanonTy X86_64 := rfl
  dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
  rw [ite_eq_right (fun h => absurd h (by simp [hlo])), hty_res]
  iintro ⟨Hown, Hpts⟩
  isplitl [Hown]; · iexact Hown
  iexists vecCanonMrVal ptr cap len
  isplitl [Hpts]; · iexact Hpts
  isplitr
  · ipureintro; exact ⟨ptr, cap, len, hex, rfl, hinb, hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩
  · ipureintro; exact ⟨vecCanonMrVal ptr cap len, ptr, cap, len, hex, rfl, hinb, hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩

/-- End-to-end CFG verification of `Vec::<T>::as_slice(&self) -> &[T]` /
    `<Vec<T> as Deref>::deref(&self) -> &[T]` (`vecAsSliceLFnSpec`) for non-ZST `elemSz.bytesNat ≠ 0`
    at arbitrary fraction `q : Qp`. -/
theorem lfn_spec_vecAsSlice (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_shr : ∀ γt q p u, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).shrPlace γt q p u)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hnz : elemSz.bytesNat ≠ 0)
    (sliceSem : SemTyInterp X86_64 GF pc)
    (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (hsl_pt : sliceSem.resolvedTy.pointee.layout = .Slice elemSz elemAl)
    (hsl_inh : sliceSem.resolvedTy.pointee.inhabited = true)
    (hShrAcc : VecSliceShrInboundsAcc H_T elemSz sliceSem sbr ⊤)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Immutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (Ψ : List H_T.HiTy → IProp GF)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 t1 t2 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (ht_nodup : [ln 0, a1, t1, t2].Nodup)
    (hf0 : func.locals.get (ln 0) = some (shrRefTy sliceSem.resolvedTy.pointee))
    (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf1 : func.locals.get t1 = some (.Ptr (.Raw .None))) (hf2 : func.locals.get t2 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t1, .StorageLive t2,
       .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
       .Assign (.Local t2) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Local (ln 0)) (.BinOp (.ConstructWidePointer (.Ref .Immutable sliceSem.resolvedTy.pointee)) (.Load (.Local t1)) (.Load (.Local t2))),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func
      (vecAsSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy q p_vec xs ws u Ψ) := by
  unfold vecAsSliceLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hsz_e, hal_e, hmeta_v, hal_v, _⟩, Hna, Hshr, #Hinb, Hwp⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (by rw [vec_as_slice_itree_nonZst xs (Nat.pos_of_ne_zero hnz), wpWith_pure] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_as_slice_itree (Eff := Eff) (rustLayoutOfSized elemSz elemAl) xs) Ψ
      ⊢@{IProp GF} |={⊤}=> Ψ xs) $$ Hwp with Hψ
  imodintro
  have hshr_conv :
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs ws u := by
    unfold HiTyRel.shrHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_shr γt q p_vec u).mp; iexact Hp
    · iexact Hr
    · iapply (h_shr γt q p_vec u).mpr; iexact Hp
  icases hshr_conv.mp $$ Hshr with Hshr
  icases vecHiTyRel_shrHiPlace_split_rel H_T elemSz elemAl hZst γt q p_vec xs ws u $$ Hshr with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hwlen, hbr, hptr_inb⟩, Hsr, Hpvec⟩
  have hle : len ≤ cap := by simpa [beq_false_of_ne hnz] using hbr
  icases vecShrRel_slice_inbounds H_T elemSz elemAl hnz γt q xs ws u $$ Hsr with
    ⟨%ptr', %cap', %len', %⟨hex', _, _, _⟩, #Hinb_sl, Hsr⟩
  rw [hex] at hex'; cases hex'
  icases vecShrRel_elemCount_inBounds_signed H_T elemSz elemAl hnz γt q xs ws u hex $$ Hsr with ⟨%hsz_inb, Hsr⟩
  let ws_sl := ws.map Prod.snd
  let us_sl := ws.map Prod.fst
  let PreRest : LLBCThreadId → IProp GF := fun _ =>
    iprop(vecShrRel H_T elemSz elemAl γt q xs ws u ∗
      live_place_inbounds X86_64 { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        ⟨xs.length * elemSz.bytesNat⟩ ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
  let DSlice : LLBCThreadId → MrPlace → IProp GF := fun _ ps =>
    iprop((sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q ps xs ws_sl (.slice us_sl) ∗
      live_place_inbounds X86_64 ps ⟨xs.length * elemSz.bytesNat⟩ ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
      ((sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q ps xs ws_sl (.slice us_sl) -∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u))
  let PostCore : LLBCThreadId → MrValue → IProp GF := fun _ rv =>
    iprop(∃ (ptr0 : MrPtr) (cap0 len0 : Int),
      ⌜rv = .Ptr (ptr0.thin_pointer.widen (some (.ElementCount len0))) ∧
        extractVecFields? u = some (ptr0, cap0, len0) ∧
        VecHeaderPure X86_64 elemAl ptr0 cap0 len0 xs.length ∧ ws.length = xs.length ∧ 0 < elemSz.bytesNat⌝ ∗
      (let p_sl0 : MrPlace := { ptr := ptr0.thin_pointer.widen (some (.ElementCount len0)), aligned := true }
       iprop((sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_sl0 xs ws_sl (.slice us_sl) ∗
         live_place_inbounds X86_64 p_sl0 ⟨xs.length * elemSz.bytesNat⟩ ∗
         ((sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_sl0 xs ws_sl (.slice us_sl) -∗
           (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
           live_place_inbounds X86_64 p_vec ⟨24⟩))))
  have hcfg := vec_as_slice_common_cfg TermPost elemSz elemAl .Immutable (.own q)
    callerPtrTy vecPt hcaller hpt_lay p_vec xs.length
    sliceSem.resolvedTy.pointee hsl_pt hsl_inh func a1 t1 t2 b0 pre_stmts
    hwf_fn hstart hargs hret ha1_lt hne01 ht1_ge ht2_ge ht_nodup hf0 hfa1 hf1 hf2 hbb0 hpre
    ptr cap len PreRest DSlice PostCore hmeta_v hal_v hpv_pos hpv_inb
    hhdr.2.2.2.2.2.1 hhdr.1 hhdr.2.2.1 (Int.ne_of_gt hhdr.2.2.2.2.1) hhdr.2.2.2.2.2.2.2 hptr_inb hsz_inb
    (fun _ => by
      dsimp only [PreRest, DSlice]
      iintro ⟨Hpvec', Hsr', #Hi_sl, #Hi_v⟩
      have hnz' : sbr.elem_sz.bytesNat ≠ 0 := hsz_e.symm ▸ hnz
      have hsr_rw : vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
          vecShrRel H_T sbr.elem_sz sbr.elem_al γt q xs ws u := by rw [hsz_e, hal_e]
      ihave Hsr_b := hsr_rw $$ Hsr'
      icases vecShrRel_to_sliceShrHiPlace H_T sliceSem sbr hnz' γt q xs ws u $$ Hsr_b with
        ⟨%p2, %c2, %l2, %⟨hex2, _, _, _⟩, Hsl, Hwand⟩
      rw [hex] at hex2; cases hex2
      isplitl [Hsl]; · iexact Hsl
      isplitr; · iexact Hi_sl
      isplitr; · iexact Hi_v
      iintro Hsl'
      iapply hshr_conv.mpr
      iapply (vecHiTyRel_shrHiPlace_join_rel H_T elemSz elemAl hZst γt q p_vec xs ws u hex hhdr hptr_inb)
      isplitr [Hpvec']
      · iapply (show vecShrRel H_T sbr.elem_sz sbr.elem_al γt q xs ws u ⊢@{IProp GF}
            vecShrRel H_T elemSz elemAl γt q xs ws u from by rw [hsz_e, hal_e])
        iapply Hwand; iexact Hsl'
      · iexact Hpvec')
    (fun _ _ => by
      dsimp only [DSlice]
      iintro ⟨Hsl, #Hi_sl, #Hi_v, Hwand⟩
      have hel_sz_eq : (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes = (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes := by
        rw [hhdr.1]; simp
      imod hShrAcc γt q { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
          xs ws_sl us_sl $$ [Hsl] with ⟨%dq_al, Hpi, Hclose_sl⟩
      · isplitl [Hsl]; · iexact Hsl
        iexact Hi_sl
      imodintro; iexists dq_al
      isplitl [Hpi]; · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; rw [hel_sz_eq]; iexact Hpi
      iintro Hpi'
      imod Hclose_sl $$ [Hpi'] with Hsl'
      · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; rw [← hel_sz_eq]; iexact Hpi'
      imodintro; isplitl [Hsl']; · iexact Hsl'
      isplitr; · iexact Hi_sl
      isplitr; · iexact Hi_v
      iexact Hwand)
    (fun _ tid' => by
      dsimp only [DSlice]
      iintro ⟨Hsl, #Hi_sl, #Hi_v, Hwand⟩
      have hlen_nat : len.toNat = xs.length := by rw [hhdr.1]; rfl
      have hnn : 0 ≤ len := (x86_64_usize_canRepresent_iff len).mp hhdr.2.2.1 |>.1
      have hmul : elemSz.mulM len = .ret ⟨elemSz.bytesNat * len.toNat⟩ := by
        unfold Size.mulM Size.fromBytes
        have hnot_lt : ¬ (elemSz.bytes * len < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hnn)
        simp only [hnot_lt, ↓reduceIte, Option.unwrapM, Pure.pure]
        congr 1; congr 1; change (elemSz.bytes * len).toNat = elemSz.bytesNat * len.toNat
        have heq_mul : elemSz.bytes * len = Int.ofNat (elemSz.bytesNat * len.toNat) := by
          rw [← Int.toNat_of_nonneg hnn]
          exact (Int.natCast_mul elemSz.bytesNat len.toNat).symm
        rw [heq_mul]; rfl
      have hsz_sl : pc.env.computeSize sliceSem.resolvedTy.pointee.layout
          (ptr.thin_pointer.widen (some (.ElementCount len))).metadata =
          .ret ⟨elemSz.bytesNat * xs.length⟩ := by
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hsl_pt]
        dsimp only [ThinPointer.widen, Pointer.metadata]; rw [hmul, hlen_nat]; rfl
      iapply fupd_wpi
      imod hShrAcc γt q { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
          xs ws_sl us_sl $$ [Hsl] with ⟨%dq_al, Hpi, Hclose_sl⟩
      · isplitl [Hsl]; · iexact Hsl
        iexact Hi_sl
      imodintro
      ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
        (Ms := ⊤) pc.env (ptr.thin_pointer.widen (some (.ElementCount len))) (.Ref .Immutable sliceSem.resolvedTy.pointee)
        (ptr_inbounds_alive X86_64 ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al)
        (fun () => ptr_inbounds_alive X86_64 ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al)
        (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
          pc.env (ptr.thin_pointer.widen (some (.ElementCount len))) (.Ref .Immutable sliceSem.resolvedTy.pointee)
          sliceSem.resolvedTy.pointee ⟨elemSz.bytesNat * xs.length⟩ dq_al rfl hsz_sl) $$ [Hpi]
      · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; iexact Hpi
      iapply IrisITree.wpi_fupd
      iapply IrisITree.wpi_wand $$ Hwp
      iintro %u' Hpi'; cases u'
      imod Hclose_sl $$ [Hpi'] with Hsl'
      · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; iexact Hpi'
      imodintro; isplitl [Hsl']; · iexact Hsl'
      isplitr; · iexact Hi_sl
      isplitr; · iexact Hi_v
      iexact Hwand)
    (fun _ => by
      dsimp only [DSlice, PostCore]
      iintro ⟨Hsl, #Hi_sl, #Hi_v, Hwand⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hex, hhdr, hwlen, Nat.pos_of_ne_zero hnz⟩
      isplitl [Hsl]; · iexact Hsl
      isplitr; · iexact Hi_sl
      iintro Hsl'
      isplitl [Hsl' Hwand]; { iapply Hwand; iexact Hsl' }; iexact Hi_v)
  ihave Hcfg := hcfg
  iunfold lfn_spec at Hcfg; iunfold lfn_wp at Hcfg; iunfold live_fn_wp at Hcfg
  iapply Hcfg $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpvec Hsr Hna Hpool] Hret Hargs Hdst [Hcont Hψ]
  · ipureintro; exact hp
  · unfold withUnsyncNaPool; dsimp only [PreRest]
    isplitr [Hpool]
    · isplitr [Hna]
      · isplitr
        · ipureintro; exact hargs_eq
        · iframe Hpvec Hinb Hsr Hinb_sl
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨Hpost_r, Hpool'⟩ Hpt
    iunfold withUnsyncNaPool at Hpost_r
    icases Hpost_r with ⟨⟨%p0, %c0, %l0, %hp0, Hsl0, #Hi0, Hwand0⟩, Hna'⟩
    iapply Hcont $$ %rv %cth [] [Hsl0 Hwand0 Hna' Hψ Hpool'] Hpt
    · ipureintro; exact hj
    · isplitr [Hpool']
      · iexists p0, c0, l0; isplitr; · ipureintro; exact hp0
        iframe Hna' Hsl0 Hi0 Hwand0 Hψ
      · iexact Hpool'

/-- ZST `elemSz.bytesNat = 0` abort branch of `Vec::<T>::as_slice` (`vecAsSliceLFnSpec`)
    closing cleanly from `ldiverging_fn_spec`. -/
theorem lfn_spec_vecAsSlice_zst_abort (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hz : elemSz.bytesNat = 0)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (Ψ : List H_T.HiTy → IProp GF) (func : Function) :
    ldiverging_fn_spec pc TermPost func
        (fun _ args => iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)]⌝ ∗ TermPost .Abort))
      ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecAsSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy q p_vec xs ws u Ψ) := by
  unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp vecAsSliceLFnSpec lfn_spec lfn_wp live_fn_wp
  iintro #Hdiv; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%harg, Hna, Hshr, #Hinb, Hwp⟩, Hpool⟩ Hret Hargs Hdst _
  iapply threadWP_fupd
  imod (by have hz' : (rustLayoutOfSized elemSz elemAl).size = 0 := hz
           rw [vec_as_slice_itree_zst xs hz']
           dsimp only [_root_.Aeneas.ITree.panic]; rw [wpWith_term_eq] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_as_slice_itree (Eff := Eff) (rustLayoutOfSized elemSz elemAl) xs) Ψ
      ⊢@{IProp GF} |={⊤}=> TermPost .Abort) $$ Hwp with Habort
  imodintro
  iapply Hdiv $$ %γt %F %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Habort Hpool] Hret Hargs
  · ipureintro; exact hp
  · isplitl [Habort]; · isplitr; · { ipureintro; exact harg.1 }; iexact Habort
    iexact Hpool

/-- End-to-end CFG verification of `Vec::<T>::as_mut_slice(&mut self) -> &mut [T]` /
    `<Vec<T> as DerefMut>::deref_mut(&mut self) -> &mut [T]` (`vecAsMutSliceLFnSpec`) for
    non-ZST `elemSz.bytesNat ≠ 0`. -/
theorem lfn_spec_vecAsMutSlice (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_own : ∀ γt p v', vecSem.ownPlace γt p v' ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).ownPlace γt p v')
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hnz : elemSz.bytesNat ≠ 0)
    (sliceSem : SemTyInterp X86_64 GF pc)
    (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (hsl_pt : sliceSem.resolvedTy.pointee.layout = .Slice elemSz elemAl)
    (hsl_inh : sliceSem.resolvedTy.pointee.inhabited = true)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Mutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (Ψ : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 t1 t2 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (ht_nodup : [ln 0, a1, t1, t2].Nodup)
    (hf0 : func.locals.get (ln 0) = some (mutRefTy sliceSem.resolvedTy.pointee))
    (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf1 : func.locals.get t1 = some (.Ptr (.Raw .None))) (hf2 : func.locals.get t2 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t1, .StorageLive t2,
       .Assign (.Local t1) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
       .Assign (.Local t2) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Local (ln 0)) (.BinOp (.ConstructWidePointer (.Ref .Mutable sliceSem.resolvedTy.pointee)) (.Load (.Local t1)) (.Load (.Local t2))),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func
      (vecAsMutSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy p_vec xs v Ψ) := by
  unfold vecAsMutSliceLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hsz_e, hal_e, hmeta_v, hal_v, _⟩, Hna, Hown, #Hinb, Hwp⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (by rw [vec_as_mut_slice_itree_nonZst xs (Nat.pos_of_ne_zero hnz), wpWith_pure] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_as_mut_slice_itree (Eff := Eff) (rustLayoutOfSized elemSz elemAl) xs) Ψ
      ⊢@{IProp GF} |={⊤}=> Ψ (xs, fun xs' => if xs'.length == xs.length then Pure.pure xs' else _root_.Aeneas.ITree.panic)) $$ Hwp with Hψ
  imodintro
  have hown_conv : ∀ xs' : List H_T.HiTy,
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs' v := fun xs' => by
    unfold HiTyRel.ownHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_own γt p_vec v).mp; iexact Hp
    · iexact Hr
    · iapply (h_own γt p_vec v).mpr; iexact Hp
  icases (hown_conv xs).mp $$ Hown with Hown
  icases vecHiTyRel_ownHiPlace_split_rel H_T elemSz elemAl hZst γt p_vec xs v $$ Hown with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hbr, hptr_inb⟩, Hown_r, Hpvec⟩
  have hle : len ≤ cap := by simpa [beq_false_of_ne hnz] using hbr
  icases vecOwnRel_slice_inbounds H_T elemSz elemAl hnz γt xs v $$ Hown_r with
    ⟨%ptr', %cap', %len', %⟨hex', _, _⟩, #Hinb_sl, Hown_r⟩
  rw [hex] at hex'; cases hex'
  icases vecOwnRel_elemCount_inBounds_signed H_T elemSz elemAl hnz γt xs v hex $$ Hown_r with ⟨%hsz_inb, Hown_r⟩
  let PreRest : LLBCThreadId → IProp GF := fun _ =>
    iprop(vecOwnRel H_T elemSz elemAl γt xs v ∗
      live_place_inbounds X86_64 { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        ⟨xs.length * elemSz.bytesNat⟩ ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
  let DSlice : LLBCThreadId → MrPlace → IProp GF := fun _ ps =>
    iprop((∃ vs0 : List LLBCVal, ⌜vs0.length = xs.length⌝ ∗
        (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt ps xs (.slice vs0)) ∗
      live_place_inbounds X86_64 ps ⟨xs.length * elemSz.bytesNat⟩ ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
      (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
        (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt ps xs' (.slice vs') -∗
        ⌜xs'.length = xs.length⌝ ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v))
  let PostCore : LLBCThreadId → MrValue → IProp GF := fun _ rv =>
    iprop(∃ (ptr0 : MrPtr) (cap0 len0 : Int) (vs0 : List LLBCVal),
      ⌜rv = .Ptr (ptr0.thin_pointer.widen (some (.ElementCount len0))) ∧
        extractVecFields? v = some (ptr0, cap0, len0) ∧
        VecHeaderPure X86_64 elemAl ptr0 cap0 len0 xs.length ∧ 0 < elemSz.bytesNat ∧ vs0.length = xs.length⌝ ∗
      (let p_sl0 : MrPlace := { ptr := ptr0.thin_pointer.widen (some (.ElementCount len0)), aligned := true }
       iprop((sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_sl0 xs (.slice vs0) ∗
         live_place_inbounds X86_64 p_sl0 ⟨xs.length * elemSz.bytesNat⟩ ∗
         (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
           (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_sl0 xs' (.slice vs') -∗
           ⌜xs'.length = xs.length⌝ ∗
           (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v ∗
           live_place_inbounds X86_64 p_vec ⟨24⟩))))
  have hcfg := vec_as_slice_common_cfg TermPost elemSz elemAl .Mutable (.own 1)
    callerPtrTy vecPt hcaller hpt_lay p_vec xs.length
    sliceSem.resolvedTy.pointee hsl_pt hsl_inh func a1 t1 t2 b0 pre_stmts
    hwf_fn hstart hargs hret ha1_lt hne01 ht1_ge ht2_ge ht_nodup hf0 hfa1 hf1 hf2 hbb0 hpre
    ptr cap len PreRest DSlice PostCore hmeta_v hal_v hpv_pos hpv_inb
    hhdr.2.2.2.2.2.1 hhdr.1 hhdr.2.2.1 (Int.ne_of_gt hhdr.2.2.2.2.1) hhdr.2.2.2.2.2.2.2 hptr_inb hsz_inb
    (fun _ => by
      dsimp only [PreRest, DSlice]
      iintro ⟨Hpvec', Hown', #Hi_sl, #Hi_v⟩
      have hnz' : sbr.elem_sz.bytesNat ≠ 0 := hsz_e.symm ▸ hnz
      have hown_rw : vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
          vecOwnRel H_T sbr.elem_sz sbr.elem_al γt xs v := by rw [hsz_e, hal_e]
      ihave Hown_b := hown_rw $$ Hown'
      icases vecOwnRel_to_sliceOwnHiPlace H_T sliceSem sbr hnz' γt xs v $$ Hown_b with
        ⟨%p2, %c2, %l2, %vs0, %⟨hex2, _, _, hvs_len⟩, Hsl, Hwand⟩
      rw [hex] at hex2; cases hex2
      isplitl [Hsl]
      · iexists vs0; isplitr; · ipureintro; exact hvs_len
        iexact Hsl
      isplitr; · iexact Hi_sl
      isplitr; · iexact Hi_v
      iintro %xs' %vs' Hsl'
      icases slice_ownHiPlace_meta_withSem H_T sliceSem sbr γt _ xs' vs' $$ Hsl' with ⟨⟨%hlv, %hsp'⟩, Hsl'⟩
      have hlen_eq : xs'.length = xs.length := by
        have hm1 : ({ ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true } : MrPlace).ptr.metadata =
            some (.ElementCount (Int.ofNat vs'.length)) := hsp'.1
        have hm2 : ({ ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true } : MrPlace).ptr.metadata =
            some (.ElementCount len) := rfl
        rw [hm2] at hm1; injection hm1 with h1; injection h1 with h2
        rw [← hlv]; exact Int.ofNat.inj (h2.symm.trans hhdr.1)
      have hhdr' : VecHeaderPure X86_64 elemAl ptr cap len xs'.length := ⟨by rw [hlen_eq]; exact hhdr.1, hhdr.2⟩
      isplitr; · ipureintro; exact hlen_eq
      iapply (hown_conv xs').mpr
      iapply (vecHiTyRel_ownHiPlace_join_rel H_T elemSz elemAl hZst γt p_vec xs' v hex hhdr' hptr_inb)
      isplitr [Hpvec']
      · iapply (show vecOwnRel H_T sbr.elem_sz sbr.elem_al γt xs' v ⊢@{IProp GF}
            vecOwnRel H_T elemSz elemAl γt xs' v from by rw [hsz_e, hal_e])
        iapply Hwand $$ %xs' %vs' Hsl'
      · iexact Hpvec')
    (fun _ _ => by
      dsimp only [DSlice]
      iintro ⟨⟨%vs0, %_, Hsl⟩, #Hi_sl, #Hi_v, Hwand⟩
      have hel_sz_eq : (⟨elemSz.bytesNat * len.toNat⟩ : Size).bytes = (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes := by
        rw [hhdr.1]; simp
      icases vec_sliceOwn_ptr_inbounds_acc H_T hsized elemSz elemAl sliceSem sbr hsz_e hal_e
          γt { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true } xs vs0 $$ [Hsl] with
        ⟨%dq_al, Hpi, Hclose_sl⟩
      · iframe Hsl Hi_sl
      imodintro; iexists dq_al
      isplitl [Hpi]; · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; rw [hel_sz_eq]; iexact Hpi
      iintro Hpi'
      imod Hclose_sl $$ [Hpi'] with ⟨%vs1, %hvs1, Hsl'⟩
      · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; rw [← hel_sz_eq]; iexact Hpi'
      imodintro
      isplitr [Hwand]
      · iexists vs1; isplitr; { ipureintro; exact hvs1 }; iexact Hsl'
      isplitr; · iexact Hi_sl
      isplitr; · iexact Hi_v
      iexact Hwand)
    (fun _ tid' => by
      dsimp only [DSlice]
      iintro ⟨⟨%vs0, %_, Hsl⟩, #Hi_sl, #Hi_v, Hwand⟩
      have hlen_nat : len.toNat = xs.length := by rw [hhdr.1]; rfl
      have hnn : 0 ≤ len := (x86_64_usize_canRepresent_iff len).mp hhdr.2.2.1 |>.1
      have hmul : elemSz.mulM len = .ret ⟨elemSz.bytesNat * len.toNat⟩ := by
        unfold Size.mulM Size.fromBytes
        have hnot_lt : ¬ (elemSz.bytes * len < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hnn)
        simp only [hnot_lt, ↓reduceIte, Option.unwrapM, Pure.pure]
        congr 1; congr 1; change (elemSz.bytes * len).toNat = elemSz.bytesNat * len.toNat
        have heq_mul : elemSz.bytes * len = Int.ofNat (elemSz.bytesNat * len.toNat) := by
          rw [← Int.toNat_of_nonneg hnn]
          exact (Int.natCast_mul elemSz.bytesNat len.toNat).symm
        rw [heq_mul]; rfl
      have hsz_sl : pc.env.computeSize sliceSem.resolvedTy.pointee.layout
          (ptr.thin_pointer.widen (some (.ElementCount len))).metadata =
          .ret ⟨elemSz.bytesNat * xs.length⟩ := by
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hsl_pt]
        dsimp only [ThinPointer.widen, Pointer.metadata]; rw [hmul, hlen_nat]; rfl
      icases vec_sliceOwn_ptr_inbounds_acc H_T hsized elemSz elemAl sliceSem sbr hsz_e hal_e
          γt { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true } xs vs0 $$ [Hsl] with
        ⟨%dq_al, Hpi, Hclose_sl⟩
      · iframe Hsl Hi_sl
      ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
        (Ms := ⊤) pc.env (ptr.thin_pointer.widen (some (.ElementCount len))) (.Ref .Mutable sliceSem.resolvedTy.pointee)
        (ptr_inbounds_alive X86_64 ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al)
        (fun () => ptr_inbounds_alive X86_64 ptr.thin_pointer (⟨elemSz.bytesNat * xs.length⟩ : Size).bytes dq_al)
        (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
          pc.env (ptr.thin_pointer.widen (some (.ElementCount len))) (.Ref .Mutable sliceSem.resolvedTy.pointee)
          sliceSem.resolvedTy.pointee ⟨elemSz.bytesNat * xs.length⟩ dq_al rfl hsz_sl) $$ [Hpi]
      · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; iexact Hpi
      iapply IrisITree.wpi_fupd
      iapply IrisITree.wpi_wand $$ Hwp
      iintro %u' Hpi'; cases u'
      imod Hclose_sl $$ [Hpi'] with ⟨%vs1, %hvs1, Hsl'⟩
      · dsimp only [ThinPointer.widen, Pointer.thin_pointer]; iexact Hpi'
      imodintro
      isplitr [Hwand]
      · iexists vs1; isplitr; { ipureintro; exact hvs1 }; iexact Hsl'
      isplitr; · iexact Hi_sl
      isplitr; · iexact Hi_v
      iexact Hwand)
    (fun _ => by
      dsimp only [DSlice, PostCore]
      iintro ⟨⟨%vs0, %hvs0, Hsl⟩, #Hi_sl, #Hi_v, Hwand⟩
      iexists ptr, cap, len, vs0
      isplitr; · ipureintro; exact ⟨rfl, hex, hhdr, Nat.pos_of_ne_zero hnz, hvs0⟩
      isplitl [Hsl]; · iexact Hsl
      isplitr; · iexact Hi_sl
      iintro %xs' %vs' Hsl'
      icases Hwand $$ %xs' %vs' Hsl' with ⟨%hlen_eq, Hown_back⟩
      isplitr; · ipureintro; exact hlen_eq
      iframe Hown_back Hi_v)
  ihave Hcfg := hcfg
  iunfold lfn_spec at Hcfg; iunfold lfn_wp at Hcfg; iunfold live_fn_wp at Hcfg
  iapply Hcfg $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpvec Hown_r Hna Hpool] Hret Hargs Hdst [Hcont Hψ]
  · ipureintro; exact hp
  · unfold withUnsyncNaPool; dsimp only [PreRest]
    isplitr [Hpool]
    · isplitr [Hna]
      · isplitr
        · ipureintro; exact hargs_eq
        · iframe Hpvec Hinb Hown_r Hinb_sl
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨Hpost_r, Hpool'⟩ Hpt
    iunfold withUnsyncNaPool at Hpost_r
    icases Hpost_r with ⟨⟨%p0, %c0, %l0, %vs0, %hp0, Hsl0, #Hi0, Hwand0⟩, Hna'⟩
    iapply Hcont $$ %rv %cth [] [Hsl0 Hwand0 Hna' Hψ Hpool'] Hpt
    · ipureintro; exact hj
    · isplitr [Hpool']
      · iexists p0, c0, l0, vs0; isplitr; · ipureintro; exact hp0
        iframe Hna' Hsl0 Hi0 Hwand0 Hψ
      · iexact Hpool'

/-- ZST `elemSz.bytesNat = 0` abort branch of `Vec::<T>::as_mut_slice` (`vecAsMutSliceLFnSpec`)
    closing cleanly from `ldiverging_fn_spec`. -/
theorem lfn_spec_vecAsMutSlice_zst_abort (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hz : elemSz.bytesNat = 0)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (callerPtrTy : PtrType) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (Ψ : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (func : Function) :
    ldiverging_fn_spec pc TermPost func
        (fun _ args => iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)]⌝ ∗ TermPost .Abort))
      ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecAsMutSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy p_vec xs v Ψ) := by
  unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp vecAsMutSliceLFnSpec lfn_spec lfn_wp live_fn_wp
  iintro #Hdiv; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%harg, Hna, Hown, #Hinb, Hwp⟩, Hpool⟩ Hret Hargs Hdst _
  iapply threadWP_fupd
  imod (by have hz' : (rustLayoutOfSized elemSz elemAl).size = 0 := hz
           rw [vec_as_mut_slice_itree_zst xs hz']
           dsimp only [_root_.Aeneas.ITree.panic]; rw [wpWith_term_eq] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_as_mut_slice_itree (Eff := Eff) (rustLayoutOfSized elemSz elemAl) xs) Ψ
      ⊢@{IProp GF} |={⊤}=> TermPost .Abort) $$ Hwp with Habort
  imodintro
  iapply Hdiv $$ %γt %F %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Habort Hpool] Hret Hargs
  · ipureintro; exact hp
  · isplitl [Habort]; · isplitr; · { ipureintro; exact harg.1 }; iexact Habort
    iexact Hpool

end VecSliceAndClearProofs

end CoreVecSpecsAndWPs

end Aeneas.Stdlib

