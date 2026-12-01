import MiniRust.Iris.ParAdequacy
import MiniRust.Iris.CallWP
import MiniRust.Iris.CfgWP
import MiniRust.Iris.PlaceAlgebra
import MiniRust.Iris.PlaceAlgebraSeq
import MiniRust.Iris.ExprWP
import MiniRust.Iris.IntrinsicWP
import MiniRust.RunSoundness

/-!
# End-to-End Showcases: Recursive Calls & Slice Operations (`ShowcaseCallsSlices`)

Implements Milestones 7B Showcases 1 and 3 using the MiniRust Iris program logic:

1. **Showcase 1 (`recCallProg`)**: Multi-function recursive `sum_to(n : i32) -> i32` using
   `BinOp.Rel`, `UnOp.Cast (.Transmute u8)`, `BinOp.IntWithOverflow .Sub / .Add`,
   `PlaceExpr.Field` tuple extraction (`place_pts_tuple_field_acc_read`), `Constant.FnPointer`,
   and `Terminator.Call`, verified via `par_prog_fn_specs_sound` (Löb induction),
   `par_cfg_region_wp`, and `minirust_iris_par_verify_io_step_gen` (`recCallProg_safe_io`).

2. **Showcase 3 (`sliceOpsProg`)**: Stack `[i32; 2]` array initialized via `ValueExpr.Tuple`,
   widened via `BinOp.ConstructWidePointer`, inspected with `UnOp.GetThinPointer`,
   `UnOp.GetMetadata`, `UnOp.ComputeSize (.Slice i32)`, and `UnOp.ComputeAlign (.Slice i32)`,
   indexed via `PlaceExpr.Index (PlaceExpr.Deref slicePtr) 1` (`iwp_evalPlace_index_slice` +
   `slice_pts_of_array` + `slice_pts_elem_acc_read`), checked with `BinOp.Rel` +
   `Intrinsic.Assume`, printed with `Intrinsic.PrintStdout`, cleaned up, and verified end-to-end
   via `minirust_iris_par_verify_io_step_gen` (`sliceOpsProg_safe_io`).
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section SharedHelpers

private abbrev scPtr := ThinPointer (BasicProvenance Unit)
private abbrev scPlace (p : scPtr) : Place (BasicProvenance Unit) :=
  { ptr := p.widen none, aligned := true }

private abbrev scI32Ty : Ty := .Int { signed := .Signed, size := Size.fromBytesConst 4 }
private abbrev scU8Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 1 }
private abbrev scUsizeTy : Ty := IntType.usizeTy X86_64 |> Ty.Int
private abbrev scRawPtrTy : Ty := .Ptr (.Raw .None)
private abbrev scSlicePtrTy : Ty := .Ptr (.Raw .ElementCount)
private abbrev scFnPtrTy : Ty := .Ptr .FnPtr
private abbrev scArr2Ty : Ty := .Array scI32Ty 2
private abbrev scI32OvfTy : Ty :=
  .Tuple [(Size.ZERO, scI32Ty), (Size.fromBytesConst 4, .Bool)]
    ⟨Size.fromBytesConst 8, ⟨2⟩, none⟩ none

private abbrev scSz1 : Size := Size.fromBytesConst 1
private abbrev scSz4 : Size := Size.fromBytesConst 4
private abbrev scSz8 : Size := Size.fromBytesConst 8
private abbrev scAl1 : Align := ⟨0⟩
private abbrev scAl4 : Align := ⟨2⟩
private abbrev scAl8 : Align := ⟨3⟩

private def scBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

private theorem sc_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem sc_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) : P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem sc_unit_wf (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl

private theorem sc_i32_wf (prog : Program) : scI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf scI32Ty Ty.checkWf; rfl

private theorem sc_u8_wf (prog : Program) : scU8Ty.Wf X86_64 prog := by
  unfold Ty.Wf scU8Ty Ty.checkWf; rfl

private theorem sc_usize_wf (prog : Program) : scUsizeTy.Wf X86_64 prog := by
  unfold Ty.Wf scUsizeTy Ty.checkWf IntType.usizeTy; rfl

private theorem sc_rawPtr_wf (prog : Program) : scRawPtrTy.Wf X86_64 prog := by
  unfold Ty.Wf scRawPtrTy Ty.checkWf PtrType.checkWf; rfl

private theorem sc_slicePtr_wf (prog : Program) : scSlicePtrTy.Wf X86_64 prog := by
  unfold Ty.Wf scSlicePtrTy Ty.checkWf PtrType.checkWf; rfl

private theorem sc_arr2_wf (prog : Program) : scArr2Ty.Wf X86_64 prog := by
  unfold Ty.Wf scArr2Ty Ty.checkWf; rfl

private theorem sc_i32Ovf_wf (prog : Program) : scI32OvfTy.Wf X86_64 prog := by
  unfold Ty.Wf scI32OvfTy Ty.checkWf; rfl

private theorem sc_i32_noSafe : scI32Ty.hasNoSafePtrs = true := by
  unfold scI32Ty Ty.hasNoSafePtrs; rfl

private theorem sc_u8_noSafe : scU8Ty.hasNoSafePtrs = true := by
  unfold scU8Ty Ty.hasNoSafePtrs; rfl

private theorem sc_usize_noSafe : scUsizeTy.hasNoSafePtrs = true := by
  unfold scUsizeTy Ty.hasNoSafePtrs; rfl

private theorem sc_rawPtr_noSafe : scRawPtrTy.hasNoSafePtrs = true := by
  unfold scRawPtrTy Ty.hasNoSafePtrs; rfl

private theorem sc_slicePtr_noSafe : scSlicePtrTy.hasNoSafePtrs = true := by
  unfold scSlicePtrTy Ty.hasNoSafePtrs; rfl

private theorem sc_i32Ovf_noSafe : scI32OvfTy.hasNoSafePtrs = true := by
  unfold scI32OvfTy scI32Ty; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]

private theorem sc_i32_withOverflow :
    ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).withOverflow X86_64 =
      .ret scI32OvfTy := rfl

private theorem sc_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem sc_valValid_i32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) scI32Ty := by
  iintro _; unfold val_valid; ipureintro; exact hi

private theorem sc_valValid_usize {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : (IntType.usizeTy X86_64).canRepresent i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) scUsizeTy := by
  iintro _; unfold val_valid; ipureintro; exact hi

private theorem sc_valValid_i32Ovf {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int) (b : Bool)
    (hi : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Tuple [.Int i, .Bool b]) scI32OvfTy := by
  iintro _
  unfold val_valid
  isplitr; · ipureintro; rfl
  rw [tuple_fields_valid.eq_def]
  isplitr; · unfold val_valid; ipureintro; exact hi
  rw [tuple_fields_valid.eq_def]
  isplitr; · unfold val_valid; itrivial
  rw [tuple_fields_valid.eq_def]; itrivial

private theorem sc_valValid_arr2 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (a b : Int)
    (ha : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent a = true)
    (hb : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent b = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Tuple [.Int a, .Int b]) scArr2Ty := by
  iintro _
  unfold val_valid
  isplitr; · ipureintro; rfl
  rw [array_elems_valid.eq_def]
  isplitr; · unfold val_valid; ipureintro; exact ha
  rw [array_elems_valid.eq_def]
  isplitr; · unfold val_valid; ipureintro; exact hb
  rw [array_elems_valid.eq_def]; itrivial

private theorem sc_inbounds_of_add {addr : Int} {k : Int} (hk : 0 ≤ k) (hpos : 0 < addr)
    (hinb : SpecInt.inBounds (addr + k) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have hps : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  simp [hps, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero] at hinb ⊢
  change addr + k = (addr + k) % 18446744073709551616 at hinb
  change addr = addr % 18446744073709551616
  have hm : (0 : Int) < 18446744073709551616 := by decide
  have hlt := Int.emod_lt_of_pos (addr + k) hm
  rw [← hinb] at hlt
  exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

private theorem sc_inbounds_add_le {addr k n : Int} (hpos : 0 < addr) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hinb : SpecInt.inBounds (addr + n) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds (addr + k) .Unsigned (Target.ptrSize X86_64) = true := by
  have hps : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  simp [hps, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero] at hinb ⊢
  change addr + n = (addr + n) % 18446744073709551616 at hinb
  change addr + k = (addr + k) % 18446744073709551616
  have hm : (0 : Int) < 18446744073709551616 := by decide
  have hlt := Int.emod_lt_of_pos (addr + n) hm
  rw [← hinb] at hlt
  exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

private theorem sc_valValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : scPtr)
    (hinb : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) scRawPtrTy := by
  iintro _; unfold val_valid ptr_valid
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; exact trivial
  dsimp only [PtrType.safePointee]; itrivial

private theorem sc_valValid_slicePtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : scPtr) (cnt : Int)
    (hinb : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hcnt : (IntType.usizeTy X86_64).canRepresent cnt = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (p.widen (some (.ElementCount cnt)))) scSlicePtrTy := by
  iintro _; unfold val_valid ptr_valid
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; exact hcnt
  dsimp only [PtrType.safePointee]; itrivial

private theorem sc_unit_uninit_to_pts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit)) :
    place_pts_uninit X86_64 env p (.own 1) unitTy ⊢@{IProp GF}
      place_pts X86_64 env p (.own 1) unitValue unitTy := by
  unfold place_pts_uninit place_pts place_pts_raw
  iintro ⟨%bs, Hraw⟩
  icases Hraw with ⟨%id, %kind, %baddr, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %hl, %h5, %h6, %hlen⟩, #Hinfo, Hsl⟩
  have hsz : sz = Size.ZERO :=
    (LayoutStrategy.Sized.inj (Option.some.inj (hl.symm.trans (rfl : unitTy.layout? X86_64 = _)))).1
  subst hsz
  have hnil : bs = [] := by cases bs with | nil => rfl | cons _ _ => cases hlen
  subst hnil
  iexists []
  isplitr
  · ipureintro
    unfold Ty.encode unitTy unitValue
    simp [assertM, SpecList.len, Size.bytesNat, Ty.encodeTupleFields]; rfl
  isplitl [Hsl]
  · iexists id, kind, baddr, asz, aal, off, Size.ZERO, al
    isplitr; · ipureintro; exact ⟨h1, h2, h3, hl, h5, h6, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hsl
  · iapply (sc_valValid_unit env); itrivial

private theorem sc_iwp_wand_of {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {P : IProp GF} {Φ Ψ : α → IProp GF}
    (ht : P ⊢ iwp_itree H TermPost t Φ) :
    ⊢ P -∗ (∀ x, Φ x -∗ Ψ x) -∗ iwp_itree H TermPost t Ψ := by
  iintro HP Hk
  ihave Hw := ht $$ HP
  ihave Hf := iwp_itree_frame_r H TermPost t Φ (iprop(∀ x, Φ x -∗ Ψ x)) $$ Hk Hw
  iapply iwp_itree_mono $$ Hf
  intro x; iintro ⟨Hφ, Hk⟩; iapply Hk $$ Hφ

private theorem sc_iwp_wand_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ Ψ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) :
    (∀ x, Φ x -∗ Ψ x) ⊢ iwp_itree H TermPost t Ψ := by
  iintro Hk; iapply (sc_iwp_wand_of ht) $$ [] Hk; itrivial

private theorem sc_mapStateM_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM [] th fun arg t => t.evalValueLang env arg).run Φ := by
  dsimp only [SpecList.mapStateM, ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro

private theorem sc_mapStateM_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (e : ValueExpr) (es : List ValueExpr)
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th.evalValueLang env e).run
      (fun (v, th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
          (SpecList.mapStateM es th1 fun arg t => t.evalValueLang env arg).run
          (fun (vs, th2) => Φ (v :: vs, th2))) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM (e :: es) th fun arg t => t.evalValueLang env arg).run Φ := by
  have hcons : SpecList.mapStateM (e :: es) th (fun arg t => t.evalValueLang env arg) = (do
      let (b, s1) ← th.evalValueLang env e
      let (bs, s2) ← SpecList.mapStateM es s1 fun arg t => t.evalValueLang env arg
      Pure.pure (b :: bs, s2)) := rfl
  rw [hcons]
  iintro H1
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ H1
  intro (v, th1); iintro H2
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ H2
  intro (vs, th2); iintro Hφ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; iexact Hφ

private theorem sc_par_thread_steps_to_cfg_region
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (th : Thread (BasicMem X86_64)) :
    par_thread_steps env (basicMem_iHandler X86_64 LeakPost) TermPost tid th ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits th := by
  unfold par_cfg_region_wp region_wp_of
  iintro H _
  iexact H

private theorem sc_storageLive_step
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (locals' : SpecMap LocalName scPtr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc))
    (hfty : fr.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove loc = (none, locals'))
    (hsz : Target.validSize X86_64 sz = true) :
    iprop(∀ (id : AllocId) (addr : Address),
      ⌜addr > 0 ∧ al.isAligned addr = true ∧
        SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ -∗
      alloc_info (T := X86_64) id .Stack addr sz al -∗
      alloc_alive (T := X86_64) id .Stack sz (.own 1) -∗
      place_pts_uninit X86_64 env (scPlace { addr := addr, provenance := some (id, ()) }) (.own 1) ty -∗
      ▷ par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [{ fr with
            locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) },
            next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up }) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hcont
  iapply (par_cfg_region_wp_stmt_wp env LeakPost TermPost tid exits callers fr up blk (.StorageLive loc)
    hblk hne hstmt)
  have hlay_ret : ty.layout X86_64 = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay_opt
  iapply (sc_iwp_wand_of (iwp_evalStatement_storageLive (parConcHandler X86_64 env LeakPost TermPost tid)
    NoErrPost (LeakPost := LeakPost)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc ty sz al locals' rfl hfty hlay_ret hrem hsz)) $$ []
  · itrivial
  iintro %th1 ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth1⟩, Hinfo, Halive, Hslice⟩
  subst hth1
  let ptr : scPtr := { addr := addr, provenance := some (id, ()) }
  iexists callers, { fr with locals := locals'.insertOnly loc ptr }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  ihave ⟨#Hinfo1, #Hinfo2⟩ :=
    (Iris.BI.persistent_sep_dup (P := alloc_info (T := X86_64) id .Stack addr sz al)) $$ Hinfo
  iapply Hcont $$ [] Hinfo1 Halive [Hslice]
  · ipureintro; exact ⟨hgt, hal, hinb⟩
  · unfold place_pts_uninit place_pts_raw scPlace
    iexists (List.replicate sz.bytesNat .Uninit), id, .Stack, addr, sz, al, ⟨0⟩, sz, al
    isplitr
    · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay_ret, hal, List.length_replicate⟩
    isplitr; · iexact Hinfo2
    iexact Hslice

private theorem sc_storageDead_step
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (ptr : scPtr) (id : AllocId) (locals' : SpecMap LocalName scPtr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      alloc_alive (T := X86_64) id .Stack sz (.own 1) ∗
      place_pts_uninit X86_64 env (scPlace ptr) (.own 1) ty ∗
      ▷ par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up } ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hlay_ret : ty.layout X86_64 = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay_opt
  iintro ⟨#Hinfo, Halive, Hu, Hcont⟩
  unfold place_pts_uninit place_pts_raw scPlace
  icases Hu with ⟨%bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al',
    ⟨%halign, %hprov', %hoff', %hlay', %_, %_, %hlen⟩, #Hinfo', Hsl⟩
  have hid : id' = id := by simpa [hprov, ThinPointer.widen] using hprov'.symm
  subst id'
  have hszal : sz' = sz ∧ al' = al :=
    LayoutStrategy.Sized.inj (Option.some.inj (hlay'.symm.trans hlay_opt))
  rcases hszal with ⟨hsz_eq, hal_eq⟩
  subst sz' al'
  ihave ⟨%hk', %hba', %hasz', %haal'⟩ :=
    alloc_info_agree (T := X86_64) id .Stack k' ptr.addr ba' sz asz' al aal' $$ Hinfo Hinfo'
  subst hk' hba' hasz' haal'
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1; simpa [Size.bytes, ThinPointer.widen] using hoff'
  subst hoff0
  iapply (par_cfg_region_wp_stmt_wp env LeakPost TermPost tid exits callers fr up blk (.StorageDead loc)
    hblk hne hstmt)
  iapply (sc_iwp_wand_of (iwp_evalStatement_storageDead (parConcHandler X86_64 env LeakPost TermPost tid)
    NoErrPost (LeakPost := LeakPost)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc ty sz al ptr locals' id bs rfl hfty hlay_ret hrem hprov hlen)) $$
    [Halive Hsl]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hsl
  iintro %th1 %hth1
  subst hth1
  iexists callers, { fr with locals := locals' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexact Hcont

private theorem sc_assign_local_step
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (src : ValueExpr)
    (ty : Ty) (ptr : scPtr) (P : IProp GF) (Q : Value (BasicProvenance Unit) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local loc) src))
    (hfty : fr.func.locals.get loc = some ty)
    (hloc : fr.locals.get loc = some ptr)
    (hwf : ty.Wf X86_64 env.prog)
    (hsrc : P ⊢ iwp_itree (lang_iHandler X86_64 (parConcHandler X86_64 env LeakPost TermPost tid) LeakPost)
      NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem X86_64)).evalValueLang env src).run
      (fun ((v, vty), th1) => iprop(⌜vty = ty ∧
          th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
        val_valid X86_64 env v ty ∗ Q v))) :
    place_pts_uninit X86_64 env (scPlace ptr) (.own 1) ty ∗ P ∗
      (∀ v, place_pts X86_64 env (scPlace ptr) (.own 1) v ty ∗ Q v -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
            state := .Enabled, unwind_payloads := up }) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hu, HP, Hcont⟩
  iapply (par_cfg_region_wp_stmt_wp env LeakPost TermPost tid exits callers fr up blk
    (.Assign (.Local loc) src) hblk hne hstmt)
  iapply (iwp_evalStatement_assign (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
    (LeakPost := LeakPost) _ env _ _ _ iprop(place_pts_uninit X86_64 env (scPlace ptr) (.own 1) ty ∗ P ∗
      (∀ v, place_pts X86_64 env (scPlace ptr) (.own 1) v ty ∗ Q v -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
            state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hu', HP', Hcont'⟩
    iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env LeakPost TermPost tid)
      NoErrPost (LeakPost := LeakPost)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      env loc fr ty ptr (Thread.curFrame_append_singleton _ _ _ _) hfty hloc))
    iintro %res %hpl
    rcases res with ⟨⟨pl, pl_ty⟩, th1⟩
    injection hpl with hpt hth1; injection hpt with hpl hty; subst hpl hty hth1; dsimp only
    iapply (sc_iwp_wand_of hsrc) $$ HP'
    iintro %res ⟨⟨%hvty, %hth1⟩, Hv, HQ⟩
    rcases res with ⟨⟨v, vty⟩, th2⟩
    dsimp only at hvty hth1
    subst hvty th2
    isplitr; · ipureintro; exact ⟨rfl, sc_widePtrWf, hwf⟩
    isplitl [Hu']; · iexact Hu'
    isplitl [Hv]; · iexact Hv
    iintro Hpts
    iexists callers, fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply Hcont' $$ [Hpts HQ]
    · isplitl [Hpts]
      · iexact Hpts
      · iexact HQ
  · isplitl [Hu]; · iexact Hu
    isplitl [HP]; · iexact HP
    iexact Hcont

private theorem sc_assume_step
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (condExpr : ValueExpr) (retLoc : LocalName) (nb : BbName)
    (retPtr : scPtr) (P Q : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Assume [condExpr] (.Local retLoc) (some nb))
    (hfty : fr.func.locals.get retLoc = some unitTy)
    (hloc : fr.locals.get retLoc = some retPtr)
    (hcond : P ⊢ iwp_itree (lang_iHandler X86_64 (parConcHandler X86_64 env LeakPost TermPost tid) LeakPost)
      NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem X86_64)).evalValueLang env condExpr).run
      (fun ((v, _), th1) => iprop(⌜v = .Bool true ∧
          th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗ Q))) :
    place_pts_uninit X86_64 env (scPlace retPtr) (.own 1) unitTy ∗ P ∗
      (place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy ∗ Q -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hru, HP, Hcont⟩
  iapply par_cfg_region_wp_step
  iapply (iwp_stepLang_terminator (parConcHandler X86_64 env LeakPost TermPost tid) TermPost
    (LeakPost := LeakPost) callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic sc_widePtrWf (parConcHandler X86_64 env LeakPost TermPost tid)
    TermPost (LeakPost := LeakPost) _ env _ _ _ _ _
    iprop(place_pts_uninit X86_64 env (scPlace retPtr) (.own 1) unitTy ∗ P ∗
      (place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy ∗ Q -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hru', HP', Hcont'⟩
    iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env LeakPost TermPost tid)
      NoErrPost (LeakPost := LeakPost)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      env retLoc fr unitTy retPtr (Thread.curFrame_append_singleton _ _ _ _) hfty hloc))
    iintro %res %hrpl
    rcases res with ⟨⟨rpl, rty⟩, th1⟩
    injection hrpl with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
    iapply (sc_mapStateM_cons (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
      (LeakPost := LeakPost) env)
    iapply (sc_iwp_wand_of hcond) $$ HP'
    iintro %res ⟨⟨%hv, %hth1⟩, HQ⟩
    rcases res with ⟨⟨v, vty⟩, th2⟩
    dsimp only at hv hth1
    have hth2 : th2 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
      cases th2; cases hth1; simp_all
    subst hth2 hv
    iapply (sc_mapStateM_nil (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
      (LeakPost := LeakPost) env)
    dsimp only
    iapply (sc_iwp_wand_emp (iwp_evalIntrinsic_assume
      (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env vty))
    iintro %res %hass
    rcases res with ⟨val, th3⟩
    injection hass with hval hth3; subst hval hth3; dsimp only
    iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
    isplitr; · ipureintro; exact ⟨sc_unit_wf env.prog, Thread.jumpToBlock_append_singleton _ _ _ _ _⟩
    isplitr
    · change ⊢ val_valid X86_64 env unitValue unitTy
      iapply (sc_valValid_unit env); itrivial
    isplitl [Hru']; · iexact Hru'
    iintro Hrp
    isplitr; · ipureintro; rfl
    iapply Hcont' $$ [Hrp HQ]
    isplitl [Hrp]
    · iapply (show place_pts X86_64 env (scPlace retPtr) (.own 1) (.Tuple []) unitTy ⊢@{IProp GF}
          place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy from .rfl)
      iexact Hrp
    · iexact HQ
  · isplitl [Hru]; · iexact Hru
    isplitl [HP]; · iexact HP
    iexact Hcont

private theorem sc_exit_step
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (retLoc : LocalName) (nextBlk : Option BbName) (retPtr : scPtr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Exit [] (.Local retLoc) nextBlk)
    (hfty : fr.func.locals.get retLoc = some unitTy)
    (hloc : fr.locals.get retLoc = some retPtr) :
    (TermPost .MachineStop ∧ LeakPost) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstop
  iapply par_cfg_region_wp_step
  iapply (iwp_stepLang_terminator (parConcHandler X86_64 env LeakPost TermPost tid) TermPost
    (LeakPost := LeakPost) callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  unfold Thread.evalTerminatorLang
  dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (parConcHandler X86_64 env LeakPost TermPost tid) LeakPost) TermPost)
  iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env LeakPost TermPost tid)
    NoErrPost (LeakPost := LeakPost)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env retLoc fr unitTy retPtr (Thread.curFrame_append_singleton _ _ _ _) hfty hloc))
  iintro %res %hrpl
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hrpl with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (parConcHandler X86_64 env LeakPost TermPost tid) LeakPost) TermPost)
  iapply (sc_mapStateM_nil (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
    (LeakPost := LeakPost) env)
  dsimp only
  iapply (iwp_itree_bind (lang_iHandler X86_64 (parConcHandler X86_64 env LeakPost TermPost tid) LeakPost) TermPost)
  iapply (iwp_evalIntrinsic_exit (parConcHandler X86_64 env LeakPost TermPost tid) TermPost
    (LeakPost := LeakPost) _ env [] unitTy)
  iexact Hstop

private theorem sc_printStdout_i32_step
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (argLoc retLoc : LocalName) (nb : BbName)
    (argPtr retPtr : scPtr) (n : Int) (s : String)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PrintStdout [.Load (.Local argLoc)] (.Local retLoc) (some nb))
    (hfty_ret : fr.func.locals.get retLoc = some unitTy)
    (hloc_ret : fr.locals.get retLoc = some retPtr)
    (hfty_arg : fr.func.locals.get argLoc = some scI32Ty)
    (hloc_arg : fr.locals.get argLoc = some argPtr) :
    place_pts_uninit X86_64 env (scPlace retPtr) (.own 1) unitTy ∗
      place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int n) scI32Ty ∗
      output_is env.stdout s ∗
      (place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy -∗
        place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int n) scI32Ty -∗
        output_is env.stdout (s ++ evalPrintOutput [(.Int n, scI32Ty)]) -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hru, Harg, Hout, Hcont⟩
  iapply par_cfg_region_wp_step
  iapply (iwp_stepLang_terminator (parConcHandler X86_64 env LeakPost TermPost tid) TermPost
    (LeakPost := LeakPost) callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic sc_widePtrWf (parConcHandler X86_64 env LeakPost TermPost tid)
    TermPost (LeakPost := LeakPost) _ env _ _ _ _ _
    iprop(place_pts_uninit X86_64 env (scPlace retPtr) (.own 1) unitTy ∗
      place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int n) scI32Ty ∗
      output_is env.stdout s ∗
      (place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy -∗
        place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int n) scI32Ty -∗
        output_is env.stdout (s ++ evalPrintOutput [(.Int n, scI32Ty)]) -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hru', Harg', Hout', Hcont'⟩
    iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env LeakPost TermPost tid)
      NoErrPost (LeakPost := LeakPost)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      env retLoc fr unitTy retPtr (Thread.curFrame_append_singleton _ _ _ _) hfty_ret hloc_ret))
    iintro %res %hrpl
    rcases res with ⟨⟨rpl, rty⟩, th1⟩
    injection hrpl with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
    iapply (sc_mapStateM_cons (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
      (LeakPost := LeakPost) env)
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      env fr argLoc scI32Ty argPtr (.own 1) (.Int n)
      (Thread.curFrame_append_singleton _ _ _ _) hfty_arg hloc_arg
      (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Harg'
    iintro %res ⟨%ha0, Harg''⟩
    rcases res with ⟨a0, th2⟩
    injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
    iapply (sc_mapStateM_nil (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
      (LeakPost := LeakPost) env)
    dsimp only
    iapply (sc_iwp_wand_of (iwp_evalIntrinsic_printStdout
      (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      env [(.Int n, scI32Ty)] (fun p hp => by simp at hp; subst hp; exact Or.inl ⟨n, rfl⟩) s)) $$
      Hout'
    iintro %res ⟨%hpr, Hout''⟩
    rcases res with ⟨val, th3⟩
    injection hpr with hval hth3; subst hval hth3; dsimp only
    iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
    isplitr; · ipureintro; exact ⟨sc_unit_wf env.prog, Thread.jumpToBlock_append_singleton _ _ _ _ _⟩
    isplitr
    · change ⊢ val_valid X86_64 env unitValue unitTy
      iapply (sc_valValid_unit env); itrivial
    isplitl [Hru']; · iexact Hru'
    iintro Hrp
    isplitr; · ipureintro; rfl
    iapply Hcont' $$ Hrp Harg'' Hout''
  · isplitl [Hru]; · iexact Hru
    isplitl [Harg]; · iexact Harg
    isplitl [Hout]; · iexact Hout
    iexact Hcont

private theorem sc_evalValue_load_i32Ovf_field0
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (th : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (loc : LocalName) (ptr : scPtr) (v0 : Int) (b1 : Bool)
    (hcur : th.curFrame = .ret fr)
    (hfty : fr.func.locals.get loc = some scI32OvfTy)
    (hloc : fr.locals.get loc = some ptr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    place_pts X86_64 env (scPlace ptr) (.own 1) (.Tuple [.Int v0, .Bool b1]) scI32OvfTy ⊢
      iwp_itree (lang_iHandler X86_64 (parConcHandler X86_64 env LeakPost TermPost tid) LeakPost)
        NoErrPost (th.evalValueLang env (.Load (.Field (.Local loc) 0))).run
        (fun res => iprop(⌜res = ((.Int v0, scI32Ty), th)⌝ ∗
          place_pts X86_64 env (scPlace ptr) (.own 1) (.Tuple [.Int v0, .Bool b1]) scI32OvfTy)) := by
  iintro Hpts
  icases (show place_pts X86_64 env (scPlace ptr) (.own 1) (.Tuple [.Int v0, .Bool b1]) scI32OvfTy ⊢@{IProp GF}
      iprop(⌜scAl4.isAligned ptr.addr = true⌝ ∗
        place_pts X86_64 env (scPlace ptr) (.own 1) (.Tuple [.Int v0, .Bool b1]) scI32OvfTy) from by
      unfold place_pts place_pts_raw scPlace
      iintro ⟨%bs, %henc, ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al',
        ⟨%h1, %h2, %h3, %hl', %h5, %hal', %h7⟩, #Hi, Hs⟩, Hv⟩
      have hal_eq : al' = scAl4 :=
        (LayoutStrategy.Sized.inj (Option.some.inj (hl'.symm.trans (rfl : scI32OvfTy.layout? X86_64 = _)))).2
      subst hal_eq
      isplitr; · ipureintro; simpa [ThinPointer.widen] using hal'
      iexists bs; isplitr; · ipureintro; exact henc
      isplitr [Hv]
      · iexists id', k', ba', asz', aal', off', sz', scAl4
        isplitr; · ipureintro; exact ⟨h1, h2, h3, hl', h5, hal', h7⟩
        isplitr; · iexact Hi
        iexact Hs
      iexact Hv) $$ Hpts with ⟨%hal, Hpts⟩
  have haligned : ∀ f ∈ [(Size.ZERO, scI32Ty), (scSz4, Ty.Bool)], ∀ fsz fal,
      f.2.layout? X86_64 = some (.Sized fsz fal) →
      fal.isAligned ((scPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro f hf fsz fal hflay
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · have hfeq : fal = scAl4 := (LayoutStrategy.Sized.inj (Option.some.inj hflay)).2.symm
      subst hfeq; simpa [scPlace, Size.ZERO, Size.bytes, ThinPointer.widen] using hal
    · have hfeq : fal = scAl1 := (LayoutStrategy.Sized.inj (Option.some.inj hflay)).2.symm
      subst hfeq; unfold Align.isAligned scAl1; simp [Align.bytes, Align.bytesNat]; exact Int.emod_one _
  ihave ⟨%v_i, %hv_i, Hf0, Hback⟩ := place_pts_tuple_field_acc_read X86_64 env (scPlace ptr) (.own 1)
    [.Int v0, .Bool b1] [(Size.ZERO, scI32Ty), (scSz4, .Bool)]
    ⟨scSz8, scAl4, none⟩ 0 Size.ZERO scI32Ty (sc_i32Ovf_wf env.prog) haligned rfl $$ Hpts
  have hv0_eq : v_i = .Int v0 := Option.some.inj hv_i.symm
  subst hv0_eq
  iapply (iwp_evalValue_load_noSafePtrs (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
    (LeakPost := LeakPost) th env (.Field (.Local loc) 0) _
    iprop(place_pts X86_64 env (placeOffset (scPlace ptr) Size.ZERO) (.own 1) (.Int v0) scI32Ty ∗
      (place_pts X86_64 env (placeOffset (scPlace ptr) Size.ZERO) (.own 1) (.Int v0) scI32Ty -∗
        place_pts X86_64 env (scPlace ptr) (.own 1) (.Tuple [.Int v0, .Bool b1]) scI32OvfTy)))
  · iintro ⟨Hf0', Hback'⟩
    iapply (iwp_evalPlace_field (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost
      (LeakPost := LeakPost) th env (.Local loc) 0 _
      iprop(place_pts X86_64 env (placeOffset (scPlace ptr) Size.ZERO) (.own 1) (.Int v0) scI32Ty ∗
        (place_pts X86_64 env (placeOffset (scPlace ptr) Size.ZERO) (.own 1) (.Int v0) scI32Ty -∗
          place_pts X86_64 env (scPlace ptr) (.own 1) (.Tuple [.Int v0, .Bool b1]) scI32OvfTy)))
    · iintro ⟨Hf0'', Hback''⟩
      iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env LeakPost TermPost tid)
        NoErrPost (LeakPost := LeakPost) th env loc fr scI32OvfTy ptr hcur hfty hloc))
      iintro %res %hpl
      rcases res with ⟨⟨pl, pl_ty⟩, th1⟩
      injection hpl with hpt hth1; injection hpt with hpl hty; subst hpl hty hth1; dsimp only
      iexists [(Size.ZERO, scI32Ty), (scSz4, .Bool)], ⟨scSz8, scAl4, none⟩, none, Size.ZERO, scI32Ty,
        (.Sized scSz8 scAl4), scSz8, (.Sized scSz4 scAl4), DFrac.discard
      isplitr
      · ipureintro
        exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using hinb⟩
      isplitr
      · unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial
      iintro _
      have hpo : placeOffset (scPlace ptr) Size.ZERO = scPlace ptr :=
        placeOffset_zero (scPlace ptr) rfl
      have hzb : Size.ZERO.bytes = 0 := rfl
      have hsc_eta : ({ ptr := ThinPointer.widen ⟨ptr.addr, ptr.provenance⟩ none, aligned := true } :
          Place (BasicProvenance Unit)) = scPlace ptr := rfl
      simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hzb, ThinPointer.widen, Int.add_zero]
      rw [← show scPlace ptr = { ptr := { thin_pointer := ⟨ptr.addr, ptr.provenance⟩, metadata := none }, aligned := true } from hsc_eta]
      iexists (.own 1), (.Int v0)
      isplitr; · ipureintro; exact ⟨sc_i32_wf env.prog, sc_i32_noSafe⟩
      isplitl [Hf0'']
      · iapply (show place_pts X86_64 env (placeOffset (scPlace ptr) Size.ZERO) (.own 1) (.Int v0) scI32Ty ⊢@{IProp GF}
            place_pts X86_64 env (scPlace ptr) (.own 1) (.Int v0) scI32Ty from by rw [hpo])
        iexact Hf0''
      iintro Hf0'''
      isplitr; · ipureintro; rfl
      iapply Hback''
      iapply (show place_pts X86_64 env (scPlace ptr) (.own 1) (.Int v0) scI32Ty ⊢@{IProp GF}
          place_pts X86_64 env (placeOffset (scPlace ptr) Size.ZERO) (.own 1) (.Int v0) scI32Ty from by rw [hpo])
      iexact Hf0'''
    · isplitl [Hf0']; · iexact Hf0'
      iexact Hback'
  · isplitl [Hf0]; · iexact Hf0
    iexact Hback

private def scLoc (n : UInt32) : LocalName := ⟨⟨n⟩⟩
private def scFn (n : UInt32) : FnName := ⟨⟨n⟩⟩

end SharedHelpers

section Showcase1RecCall

private def recMainName : FnName := scFn 0
private def recSumToName : FnName := scFn 1

/-- Recursive helper `sum_to(n : i32) -> i32`:
`if n <= 0 { 0 } else { n + sum_to(n - 1) }`.
Exercises `BinOp.Rel .Le`, `UnOp.Cast (.Transmute u8)`, `Terminator.Switch`,
`BinOp.IntWithOverflow .Sub` / `.Add`, `PlaceExpr.Field`, and recursive
`Terminator.Call` via `Constant.FnPointer`. -/
private def recSumToFn : Function :=
  { locals :=
      ⟨[ (scLoc 0, scI32Ty)
       , (scLoc 1, scI32Ty)
       , (scLoc 2, scU8Ty)
       , (scLoc 3, scI32OvfTy)
       , (scLoc 4, scI32Ty)
       , (scLoc 5, scI32OvfTy) ]⟩
  , args := [scLoc 1]
  , ret := scLoc 0
  , calling_convention := .Rust
  , blocks :=
      ⟨[ (scBb 0,
           { statements :=
               [ .StorageLive (scLoc 2)
               , .Assign (.Local (scLoc 2))
                   (.UnOp (.Cast (.Transmute scU8Ty))
                     (.BinOp (.Rel .Le) (.Load (.Local (scLoc 1))) (.Constant (.Int 0) scI32Ty))) ]
           , terminator := .Switch (.Load (.Local (scLoc 2))) ⟨[(0, scBb 2)]⟩ (scBb 1)
           , kind := .Regular })
       , (scBb 1,
           { statements :=
               [ .StorageDead (scLoc 2)
               , .Assign (.Local (scLoc 0)) (.Constant (.Int 0) scI32Ty) ]
           , terminator := .Return
           , kind := .Regular })
       , (scBb 2,
           { statements :=
               [ .StorageDead (scLoc 2)
               , .StorageLive (scLoc 3)
               , .Assign (.Local (scLoc 3))
                   (.BinOp (.IntWithOverflow .Sub) (.Load (.Local (scLoc 1))) (.Constant (.Int 1) scI32Ty))
               , .StorageLive (scLoc 4) ]
           , terminator := .Call (.Constant (.FnPointer recSumToName) scFnPtrTy) .Rust
               [.ByValue (.Load (.Field (.Local (scLoc 3)) 0))] (.Local (scLoc 4))
               (some (scBb 3)) none
           , kind := .Regular })
       , (scBb 3,
           { statements :=
               [ .StorageDead (scLoc 3)
               , .StorageLive (scLoc 5)
               , .Assign (.Local (scLoc 5))
                   (.BinOp (.IntWithOverflow .Add) (.Load (.Local (scLoc 1))) (.Load (.Local (scLoc 4))))
               , .StorageDead (scLoc 4)
               , .Assign (.Local (scLoc 0)) (.Load (.Field (.Local (scLoc 5)) 0))
               , .StorageDead (scLoc 5) ]
           , terminator := .Return
           , kind := .Regular }) ]⟩
  , start := scBb 0
  , implicit_writes := false }

private def recMainFn : Function :=
  { locals :=
      ⟨[ (scLoc 0, unitTy)
       , (scLoc 1, scI32Ty)
       , (scLoc 2, .Bool)
       , (scLoc 3, unitTy) ]⟩
  , args := []
  , ret := scLoc 0
  , calling_convention := .C
  , blocks :=
      ⟨[ (scBb 0,
           { statements := [.StorageLive (scLoc 1)]
           , terminator := .Call (.Constant (.FnPointer recSumToName) scFnPtrTy) .Rust
               [.ByValue (.Constant (.Int 3) scI32Ty)] (.Local (scLoc 1))
               (some (scBb 1)) none
           , kind := .Regular })
       , (scBb 1,
           { statements :=
               [ .StorageLive (scLoc 2)
               , .Assign (.Local (scLoc 2))
                   (.BinOp (.Rel .Eq) (.Load (.Local (scLoc 1))) (.Constant (.Int 6) scI32Ty))
               , .StorageLive (scLoc 3) ]
           , terminator := .Intrinsic .Assume [.Load (.Local (scLoc 2))] (.Local (scLoc 3)) (some (scBb 2))
           , kind := .Regular })
       , (scBb 2,
           { statements := [.StorageDead (scLoc 2)]
           , terminator := .Intrinsic .PrintStdout [.Load (.Local (scLoc 1))] (.Local (scLoc 3)) (some (scBb 3))
           , kind := .Regular })
       , (scBb 3,
           { statements :=
               [ .StorageDead (scLoc 3)
               , .StorageDead (scLoc 1) ]
           , terminator := .Intrinsic .Exit [] (.Local (scLoc 0)) none
           , kind := .Regular }) ]⟩
  , start := scBb 0
  , implicit_writes := false }

def recCallProg : Program :=
  { functions := ⟨[(recMainName, recMainFn), (recSumToName, recSumToFn)]⟩
  , start := recMainName
  , globals := ⟨[]⟩
  , traits := ⟨[]⟩
  , vtables := ⟨[]⟩ }

def recCallExpectedStdout : String := "6\n"

def recCallTermOk (ti : TerminationInfo) (out err : String) : Prop :=
  match ti with
  | .MachineStop | .MemoryLeak => out = recCallExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

private def recCallTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout recCallExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(⌜True⌝)
  | _ => iprop(⌜False⌝)

private theorem recCallTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ recCallTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜recCallTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold recCallTermPost recCallTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err recCallExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold recCallTermPost recCallTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold recCallTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

private def recSumToNat : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + recSumToNat n

private theorem recSumToNat_mul_two (n : Nat) : 2 * recSumToNat n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold recSumToNat
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

private theorem recSumToNat_le (n : Nat) (hn : n ≤ 100) : recSumToNat n ≤ 5050 := by
  have h1 := recSumToNat_mul_two n
  have h2 : n * (n + 1) ≤ 100 * 101 := Nat.mul_le_mul hn (by omega)
  omega

private theorem rec_list_perm_two {α : Type} (a b : α) (xs : List α)
    (h : List.Perm xs [a, b]) : xs = [a, b] ∨ xs = [b, a] := by
  have hlen := h.length_eq
  rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
  have hx : x ∈ [a, b] := h.subset List.mem_cons_self
  have hy : y ∈ [a, b] := h.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha : a ∈ [x, y] := h.symm.subset List.mem_cons_self
  have hb : b ∈ [x, y] := h.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hx hy ha hb
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

private def recSumToSpec {GF : BundledGFunctors} [BasicMemGS X86_64 GF] (n : Nat) : FnSpecEntry GF :=
  { func := recSumToFn
  , Pre := fun args => iprop(⌜args = [(.Int n, scI32Ty)] ∧ n ≤ 100⌝)
  , Post := fun ret => iprop(⌜ret = .Int (recSumToNat n : Int)⌝) }

private theorem rec_locals_bb0_live2 (L : SpecMap LocalName scPtr) {rp np p2 : scPtr}
    (hL : L.entries = [(scLoc 0, rp), (scLoc 1, np)] ∨ L.entries = [(scLoc 1, np), (scLoc 0, rp)]) :
    L.remove (scLoc 2) = (none, L) ∧
      (L.insertOnly (scLoc 2) p2).get (scLoc 2) = some p2 ∧
      (L.insertOnly (scLoc 2) p2).get (scLoc 1) = some np ∧
      (L.insertOnly (scLoc 2) p2).remove (scLoc 2) = (some p2, L) := by
  rcases L with ⟨es⟩; dsimp only at hL
  rcases hL with h | h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem rec_locals_bb2_live34 (L : SpecMap LocalName scPtr) {rp np p3 p4 p5 : scPtr}
    (hL : L.entries = [(scLoc 0, rp), (scLoc 1, np)] ∨ L.entries = [(scLoc 1, np), (scLoc 0, rp)]) :
    L.remove (scLoc 3) = (none, L) ∧
      (L.insertOnly (scLoc 3) p3).get (scLoc 3) = some p3 ∧
      (L.insertOnly (scLoc 3) p3).get (scLoc 1) = some np ∧
      (L.insertOnly (scLoc 3) p3).remove (scLoc 4) = (none, L.insertOnly (scLoc 3) p3) ∧
      ((L.insertOnly (scLoc 3) p3).insertOnly (scLoc 4) p4).get (scLoc 4) = some p4 ∧
      ((L.insertOnly (scLoc 3) p3).insertOnly (scLoc 4) p4).get (scLoc 3) = some p3 ∧
      ((L.insertOnly (scLoc 3) p3).insertOnly (scLoc 4) p4).remove (scLoc 3) =
        (some p3, L.insertOnly (scLoc 4) p4) ∧
      (L.insertOnly (scLoc 4) p4).remove (scLoc 5) = (none, L.insertOnly (scLoc 4) p4) ∧
      ((L.insertOnly (scLoc 4) p4).insertOnly (scLoc 5) p5).get (scLoc 5) = some p5 ∧
      ((L.insertOnly (scLoc 4) p4).insertOnly (scLoc 5) p5).get (scLoc 1) = some np ∧
      ((L.insertOnly (scLoc 4) p4).insertOnly (scLoc 5) p5).get (scLoc 4) = some p4 ∧
      ((L.insertOnly (scLoc 4) p4).insertOnly (scLoc 5) p5).remove (scLoc 4) =
        (some p4, L.insertOnly (scLoc 5) p5) ∧
      (L.insertOnly (scLoc 5) p5).get (scLoc 0) = some rp ∧
      (L.insertOnly (scLoc 5) p5).get (scLoc 5) = some p5 ∧
      (L.insertOnly (scLoc 5) p5).remove (scLoc 5) = (some p5, L) := by
  rcases L with ⟨es⟩; dsimp only at hL
  rcases hL with h | h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rec_i32_canRepresent (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 6000) :
    ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent x = true := by
  simp only [IntType.canRepresent, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero,
    Size.fromBytesConst]
  have he : x.emod 4294967296 = x := Int.emod_eq_of_lt h0 (by omega)
  simp [he]; omega

private theorem rec_i32_inBounds (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 6000) :
    SpecInt.inBounds x .Signed scSz4 = true :=
  rec_i32_canRepresent x h0 h1

private theorem rec_sumTo_return
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (caller_fr fr_ret : StackFrame (BasicMem X86_64))
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr n_ptr : scPtr) (rid nid : AllocId)
    (ret_i expected : Int)
    (hrprov : ret_ptr.provenance = some (rid, ()))
    (hnprov : n_ptr.provenance = some (nid, ()))
    (_hnpos : 0 < n_ptr.addr) (_hnal : scAl4.isAligned n_ptr.addr = true)
    (hblk : fr_ret.func.blocks.get fr_ret.next_block = some blk)
    (heq : (fr_ret.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr_ret.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr_ret.func.locals.get fr_ret.func.ret = some scI32Ty)
    (hloc : fr_ret.locals.get fr_ret.func.ret = some ret_ptr)
    (hfn : fr_ret.func = recSumToFn)
    (hperm : fr_ret.locals.entries = [(scLoc 0, ret_ptr), (scLoc 1, n_ptr)] ∨
             fr_ret.locals.entries = [(scLoc 1, n_ptr), (scLoc 0, ret_ptr)])
    (hexp : ret_i = expected) :
    alloc_info (T := X86_64) rid .Stack ret_ptr.addr scSz4 scAl4 ∗
      alloc_alive (T := X86_64) rid .Stack scSz4 (.own 1) ∗
      place_pts X86_64 env (scPlace ret_ptr) (.own 1) (.Int ret_i) scI32Ty ∗
      alloc_info (T := X86_64) nid .Stack n_ptr.addr scSz4 scAl4 ∗
      alloc_alive (T := X86_64) nid .Stack scSz4 (.own 1) ∗
      place_pts_uninit X86_64 env (scPlace n_ptr) (.own 1) scI32Ty ∗
      place_pts_uninit X86_64 env (scPlace caller_ret_ptr) (.own 1) scI32Ty ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = ITree.ret caller_th'⌝ -∗
          ⌜ret_val = Value.Int expected⌝ -∗
            place_pts X86_64 env (scPlace caller_ret_ptr) (DFrac.own 1) ret_val scI32Ty -∗
              par_thread_steps env (basicMem_iHandler X86_64 LeakPost) TermPost tid caller_th') ⊢
      par_cfg_region_wp env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
        { stack := (callers ++ [caller_fr]) ++ [fr_ret], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨#Hrinfo, Hralive, Hret_val, #Hninfo, Hnalive, Hn_uninit, Hcret, Hcont⟩
  have Hloc_n :
      alloc_info (T := X86_64) nid .Stack n_ptr.addr scSz4 scAl4 ∗
      alloc_alive (T := X86_64) nid .Stack scSz4 (.own 1) ∗
      place_pts_uninit X86_64 env (scPlace n_ptr) (.own 1) scI32Ty ⊢@{IProp GF}
      listSep (local_slot_res X86_64 env fr_ret.func) [(scLoc 1, n_ptr)] := by
    iintro ⟨#Hni, Hna, Hnu'⟩
    rw [hfn]
    unfold listSep local_slot_res
    isplitl [Hna Hnu']
    · iexists nid, scSz4, scAl4, scI32Ty
      isplitr; · ipureintro; exact ⟨rfl, rfl, hnprov⟩
      isplitr; · iexact Hni
      isplitl [Hna]; · iexact Hna
      iexact Hnu'
    unfold listSep; itrivial
  ihave Hn_slot := Hloc_n $$ [Hnalive Hn_uninit]
  · isplitr; · iexact Hninfo
    isplitl [Hnalive]; · iexact Hnalive
    iexact Hn_uninit
  have hret_loc : fr_ret.func.ret = scLoc 0 := by rw [hfn]; rfl
  obtain ⟨pref, suff, hentries, hps_eq⟩ :
      ∃ pref suff, fr_ret.locals.entries = pref ++ (fr_ret.func.ret, ret_ptr) :: suff ∧
        pref ++ suff = [(scLoc 1, n_ptr)] := by
    rcases hperm with h | h
    · exact ⟨[], [(scLoc 1, n_ptr)], by simpa [hret_loc] using h, rfl⟩
    · exact ⟨[(scLoc 1, n_ptr)], [], by simpa [hret_loc] using h, rfl⟩
  rw [← hps_eq, List.append_assoc, show [caller_fr] ++ [fr_ret] = [caller_fr, fr_ret] from rfl]
  iapply (par_cfg_region_wp_return_backToCaller sc_widePtrWf env LeakPost TermPost tid
    (fun _ _ => iprop(⌜False⌝)) caller_fr fr_ret callers up blk nb ub
    caller_ret_ptr ret_ptr scI32Ty (.Int ret_i) pref suff iprop(⌜True⌝)
    hblk heq hterm hpop hret hloc hentries (sc_i32_wf env.prog) _)
  · iintro _
    unfold GlobalEnv.checkValueDerefLang
    simp
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; itrivial
  · isplitr; · itrivial
    isplitl [Hralive]
    · iexists rid, scSz4, scAl4
      isplitr; · ipureintro; exact ⟨hrprov, rfl⟩
      isplitr; · iexact Hrinfo
      iexact Hralive
    isplitl [Hret_val]; · iexact Hret_val
    isplitl [Hn_slot]; · iexact Hn_slot
    isplitl [Hcret]; · iexact Hcret
    iintro _ Hcret'
    imodintro
    iapply sc_par_thread_steps_to_cfg_region
    iapply Hcont
    · ipureintro; exact Thread.jumpToBlock_append_singleton _ _ _ _ _
    · ipureintro; exact rfl
    · rw [← hexp]; iexact Hcret'

private theorem recSumToFn_wf : Function.Wf X86_64 recSumToFn recCallProg := by
  unfold Function.Wf; cbv

private theorem recSumToFn_validSize : Function.localsValidSize X86_64 recSumToFn = true := by
  decide

private theorem rec_sumTo_specs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (sumFnPtr : scPtr)
    (hprog : env.prog = recCallProg)
    (hfn_ptr : env.fn_ptrs.get recSumToName = some sumFnPtr)
    (hfn_from : (env.fnFromPtr (.Ptr (sumFnPtr.widen none))).run = .ret (.ok recSumToFn)) :
    ⊢ ∀ n : Nat, par_fn_spec env TermPost (LeakPost := LeakPost)
        (recSumToSpec (GF := GF) n).func (recSumToSpec (GF := GF) n).Pre
        (recSumToSpec (GF := GF) n).Post := by
  iapply (par_prog_fn_specs_sound (env := env) (TermPost := TermPost) (LeakPost := LeakPost)
    (specs := recSumToSpec (GF := GF)))
  imodintro
  iintro #IH %n %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  unfold par_fn_wp recSumToSpec
  dsimp only
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    ⟨%hst, %hret_ty, %hfunc, %hspa, %hnb, %hns, %hextra, %hperm, %hlen_args, %hlen_ptrs⟩
    ⟨%hargs, %hn⟩ Hret Hargs Hcret Hcont
  subst st args
  rcases arg_ptrs with _ | ⟨n_ptr, _ | _⟩
  · simp at hlen_ptrs
  · have hret_eq : callee_ret_ty = scI32Ty := by
      have : recSumToFn.locals.get recSumToFn.ret = some scI32Ty := rfl
      exact Option.some.inj (hret_ty.symm.trans this)
    subst callee_ret_ty
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] from by simp [List.append_assoc]]
    iapply (par_cfg_region_wp_adequacy (env := env) (LeakPost := LeakPost) (TermPost := TermPost)
      (tid := tid) (exits := fun _ _ => iprop(⌜False⌝)))
    isplitl [Hret Hargs Hcret Hcont]
    · let L0 := callee_fr.locals
      have hperm_cases := rec_list_perm_two (scLoc 0, ret_ptr) (scLoc 1, n_ptr) L0.entries hperm
      let fr0 : StackFrame (BasicMem X86_64) :=
        { func := recSumToFn
        , locals := L0
        , stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr
        , next_block := scBb 0
        , next_stmt := 0
        , extra := () }
      have hfr_eq : callee_fr = fr0 := by
        cases callee_fr; simp only at hfunc hspa hnb hns hextra; simp [fr0, L0, hfunc, hspa, hnb, hns, hextra]; rfl
      rw [hfr_eq]
      irevert Hret Hargs
      unfold frame_ret_pts frame_args_pts
      rw [show List.zip recSumToFn.args ([n_ptr].zip [(Value.Int ↑n, scI32Ty)]) =
        [(scLoc 1, (n_ptr, (Value.Int ↑n, scI32Ty)))] from rfl]
      unfold listSep frame_arg_pts
      dsimp only
      iintro ⟨%rid, %rsz, %ral, ⟨%hrloc, %hrprov, %hrpos, %hral, %hrlay⟩, #Hrinfo, Hralive, Hru⟩
        ⟨⟨%nid, %nsz, %nal, %nty, ⟨%hnloc, %hnfty, %hnabi, %hnprov, %hnpos, %hnal, %hnlay⟩, #Hninfo, Hnalive, Hnpts⟩, _⟩
      have hnty_eq : nty = scI32Ty := by
        have : recSumToFn.locals.get (scLoc 1) = some scI32Ty := rfl
        exact Option.some.inj (hnfty.symm.trans this)
      subst nty
      have hrszal : rsz = scSz4 ∧ ral = scAl4 :=
        LayoutStrategy.Sized.inj (Option.some.inj (hrlay.symm.trans rfl))
      rcases hrszal with ⟨hrsz_eq, hral_eq⟩; subst rsz ral
      have hnszal : nsz = scSz4 ∧ nal = scAl4 :=
        LayoutStrategy.Sized.inj (Option.some.inj (hnlay.symm.trans rfl))
      rcases hnszal with ⟨hnsz_eq, hnal_eq⟩; subst nsz nal
      -- `bb0`, stmt 0: `StorageLive 2` (`scU8Ty`)
      have hrem2_none : L0.remove (scLoc 2) = (none, L0) :=
        (rec_locals_bb0_live2 L0 hperm_cases (p2 := ret_ptr)).1
      iapply (sc_storageLive_step env LeakPost TermPost tid _ (callers ++ [caller_fr]) fr0 up
        _ (scLoc 2) scU8Ty scSz1 scAl1 L0 rfl rfl rfl rfl rfl hrem2_none (by decide))
      iintro %id2 %addr2 ⟨%hpos2, %hal2, %hinb2⟩ #Hinfo2 Halive2 Hu2
      imodintro
      let p2 : scPtr := { addr := addr2, provenance := some (id2, ()) }
      have ⟨_, hget2_L2, hget1_L2, hrem2_L2⟩ := rec_locals_bb0_live2 L0 hperm_cases (p2 := p2)
      let fr_bb0_1 : StackFrame (BasicMem X86_64) :=
        { fr0 with locals := L0.insertOnly (scLoc 2) { addr := addr2, provenance := some (id2, ()) },
                   next_stmt := fr0.next_stmt + 1 }
      -- `bb0`, stmt 1: `Assign (Local 2) (Transmute u8 (Le (Load 1) 0))`
      iapply (sc_assign_local_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
        (callers ++ [caller_fr]) fr_bb0_1 up
        _ (scLoc 2) _ scU8Ty p2
        (place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int n) scI32Ty)
        (fun v => iprop(⌜v = .Int (if decide ((n : Int) ≤ 0) then 1 else 0)⌝ ∗
          place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int n) scI32Ty))
        rfl rfl rfl rfl hget2_L2 (sc_u8_wf env.prog))
      · apply iwp_evalValue_unOp_cast_transmute_bool_to_u8
        apply iwp_evalValue_binOp_rel_int
        iintro Hnpts
        iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
          (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
          { stack := (callers ++ [caller_fr]) ++ [fr_bb0_1], state := .Enabled, unwind_payloads := up }
          env fr_bb0_1 (scLoc 1) scI32Ty n_ptr (.own 1) (.Int n)
          (Thread.curFrame_append_singleton _ _ _ _) rfl hget1_L2
          (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Hnpts
        iintro %r1 ⟨%hr1, Hnpts⟩
        rcases r1 with ⟨⟨lv, lty⟩, th1⟩
        injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
        iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
          (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
          { stack := (callers ++ [caller_fr]) ++ [fr_bb0_1], state := .Enabled, unwind_payloads := up }
          env 0 scI32Ty))
        iintro %r2 %hr2
        rcases r2 with ⟨⟨rv, rty⟩, th2⟩
        injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
        iexists { signed := .Signed, size := Size.fromBytesConst 4 }, n, 0
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
        iexists (decide ((n : Int) ≤ 0))
        isplitr
        · ipureintro
          unfold GlobalEnv.evalRelOp
          cases n with
          | zero => simp [compare, compareOfLessAndEq]
          | succ k =>
              have hlt : ¬ ((↑k + 1 : Int) < 0) := by omega
              have heq : ¬ ((↑k + 1 : Int) = 0) := by omega
              have hle : ¬ ((↑k + 1 : Int) ≤ 0) := by omega
              simp [compare, compareOfLessAndEq, hlt, heq, hle]
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · unfold val_valid; ipureintro; cases (decide ((n : Int) ≤ 0)) <;> decide
        isplitr; · ipureintro; rfl
        iexact Hnpts
      isplitl [Hu2]; · iexact Hu2
      isplitl [Hnpts]; · iexact Hnpts
      iintro %_ ⟨Hp2_done, %hv2_eq, Hnpts⟩
      subst hv2_eq
      imodintro
      -- `bb0`, terminator: `Switch (Load 2) [(0, bb2)] bb1`
      cases n with
      | zero =>
          -- `bb1` (`n = 0`): `StorageDead 2`, `Assign 0 0`, `Return`
          iapply (par_cfg_region_wp_switch_wp env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) { fr_bb0_1 with next_stmt := fr_bb0_1.next_stmt + 1 } up
            _ _ _ _ rfl (by simp [fr_bb0_1, fr0]; rfl) rfl)
          iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
              (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
              { stack := (callers ++ [caller_fr]) ++ [{ fr_bb0_1 with next_stmt := fr_bb0_1.next_stmt + 1 }],
                state := .Enabled, unwind_payloads := up }
              env { fr_bb0_1 with next_stmt := fr_bb0_1.next_stmt + 1 } (scLoc 2) scU8Ty p2 (.own 1)
              (.Int (if decide ((↑(0 : Nat) : Int) ≤ 0) = true then 1 else 0))
              (Thread.curFrame_append_singleton _ _ _ _) rfl hget2_L2
              (sc_u8_wf env.prog) sc_u8_noSafe)) $$ Hp2_done
          iintro %rs ⟨%hrs, Hp2_done⟩
          rcases rs with ⟨⟨sv, sty⟩, ths⟩
          injection hrs with hs1 hs2; injection hs1 with hsv hsty; subst sv sty hs2
          let fr_bb0_sw : StackFrame (BasicMem X86_64) :=
            { fr_bb0_1 with next_stmt := fr_bb0_1.next_stmt + 1 }
          let th_sw : Thread (BasicMem X86_64) :=
            { stack := (callers ++ [caller_fr]) ++ [fr_bb0_sw.jumpToBlock (scBb 1)]
            , state := .Enabled
            , unwind_payloads := up }
          iexists 1
          iexists th_sw
          isplitr
          · ipureintro
            refine ⟨rfl, ?_, rfl⟩
            exact Thread.jumpToBlock_append_singleton _ _ _ _ _
          imodintro
          -- Now at `scBb 1`: `StorageDead 2`
          have Hp2_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p2) (.own 1)
            (.Int (if decide ((↑(0 : Nat) : Int) ≤ 0) = true then 1 else 0)) scU8Ty
          ihave Hu2' := Hp2_u $$ Hp2_done
          iapply (sc_storageDead_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) _ up
            _ (scLoc 2) scU8Ty scSz1 scAl1 p2 id2 L0 rfl rfl rfl rfl rfl hrem2_L2 rfl)
          isplitr; · iexact Hinfo2
          isplitl [Halive2]; · iexact Halive2
          isplitl [Hu2']; · iexact Hu2'
          imodintro
          -- `bb1`, stmt 1: `Assign (Local 0) 0`
          have hget0_L0 : L0.get (scLoc 0) = some ret_ptr := hrloc
          let fr_bb1_1 : StackFrame (BasicMem X86_64) :=
            { fr_bb0_sw.jumpToBlock (scBb 1) with
                locals := L0
                next_stmt := (fr_bb0_sw.jumpToBlock (scBb 1)).next_stmt + 1 }
          iapply (sc_assign_local_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr_bb1_1 up
            _ (scLoc 0) _ scI32Ty ret_ptr iprop(⌜True⌝) (fun v => iprop(⌜v = .Int 0⌝))
            rfl rfl rfl rfl hget0_L0 (sc_i32_wf env.prog))
          · iintro _
            iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
              (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
              _ env 0 scI32Ty))
            iintro %rc %hrc
            rcases rc with ⟨⟨vc, vtc⟩, thc⟩
            injection hrc with hc1 hc2; injection hc1 with hvc hvtc; subst vc vtc hc2
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            isplitr
            · unfold val_valid; ipureintro; decide
            ipureintro; rfl
          isplitl [Hru]; · iexact Hru
          isplitr; · itrivial
          iintro %_ ⟨Hret_val, %hret_v⟩
          subst hret_v
          imodintro
          -- `bb1`, terminator: `Return`
          have Hnu := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace n_ptr) (.own 1) (.Int 0) scI32Ty
          ihave Hn_uninit := Hnu $$ Hnpts
          let fr_ret : StackFrame (BasicMem X86_64) :=
            { fr_bb1_1 with next_stmt := fr_bb1_1.next_stmt + 1 }
          iapply (rec_sumTo_return env LeakPost TermPost tid caller_fr fr_ret callers up
            _ nb ub caller_ret_ptr ret_ptr n_ptr rid nid 0 (recSumToNat 0 : Int)
            hrprov hnprov hnpos hnal rfl
            (by simp [fr_ret, fr_bb1_1, fr_bb0_sw, fr_bb0_1, fr0]; rfl) rfl rfl rfl hrloc rfl
            hperm_cases rfl)
          isplitr; · iexact Hrinfo
          isplitl [Hralive]; · iexact Hralive
          isplitl [Hret_val]; · iexact Hret_val
          isplitr; · iexact Hninfo
          isplitl [Hnalive]; · iexact Hnalive
          isplitl [Hn_uninit]; · iexact Hn_uninit
          isplitl [Hcret]; · iexact Hcret
          iexact Hcont
      | succ k =>
          -- `bb0`, terminator `Switch` -> `bb2`
          let fr_bb0_sw : StackFrame (BasicMem X86_64) :=
            { fr_bb0_1 with next_stmt := fr_bb0_1.next_stmt + 1 }
          iapply (par_cfg_region_wp_switch_wp env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr_bb0_sw up
            _ _ _ _ rfl (by simp [fr_bb0_sw, fr_bb0_1, fr0]; rfl) rfl)
          iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
              (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
              { stack := (callers ++ [caller_fr]) ++ [fr_bb0_sw], state := .Enabled, unwind_payloads := up }
              env fr_bb0_sw (scLoc 2) scU8Ty p2 (.own 1)
              (.Int (if decide ((↑(k + 1) : Int) ≤ 0) = true then 1 else 0))
              (Thread.curFrame_append_singleton _ _ _ _) rfl hget2_L2
              (sc_u8_wf env.prog) sc_u8_noSafe)) $$ Hp2_done
          iintro %rs ⟨%hrs, Hp2_done⟩
          rcases rs with ⟨⟨sv, sty⟩, ths⟩
          injection hrs with hs1 hs2; injection hs1 with hsv hsty; subst sv sty hs2
          have hk_false : (if decide ((↑(k + 1) : Int) ≤ 0) = true then (1 : Int) else 0) = 0 := by
            simp
          let th_sw : Thread (BasicMem X86_64) :=
            { stack := (callers ++ [caller_fr]) ++ [fr_bb0_sw.jumpToBlock (scBb 2)]
            , state := .Enabled
            , unwind_payloads := up }
          iexists 0
          iexists th_sw
          isplitr
          · ipureintro
            refine ⟨by rw [hk_false], ?_, rfl⟩
            exact Thread.jumpToBlock_append_singleton _ _ _ _ _
          imodintro
          -- `bb2`, stmt 0: `StorageDead 2`
          have Hp2_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p2) (.own 1)
            (.Int (if decide ((↑(k + 1) : Int) ≤ 0) = true then 1 else 0)) scU8Ty
          ihave Hu2' := Hp2_u $$ Hp2_done
          iapply (sc_storageDead_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) _ up
            _ (scLoc 2) scU8Ty scSz1 scAl1 p2 id2 L0 rfl rfl rfl rfl rfl hrem2_L2 rfl)
          isplitr; · iexact Hinfo2
          isplitl [Halive2]; · iexact Halive2
          isplitl [Hu2']; · iexact Hu2'
          imodintro
          -- `bb2`, stmt 1: `StorageLive 3` (`scI32OvfTy`)
          have hrem3_none : L0.remove (scLoc 3) = (none, L0) :=
            (rec_locals_bb2_live34 L0 hperm_cases (p3 := ret_ptr) (p4 := ret_ptr) (p5 := ret_ptr)).1
          let fr_bb2_1 : StackFrame (BasicMem X86_64) :=
            { fr_bb0_sw.jumpToBlock (scBb 2) with
                locals := L0
                next_stmt := (fr_bb0_sw.jumpToBlock (scBb 2)).next_stmt + 1 }
          iapply (sc_storageLive_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr_bb2_1 up
            _ (scLoc 3) scI32OvfTy scSz8 scAl4 L0 rfl
            (by simp [fr_bb2_1, fr_bb0_sw, fr_bb0_1, fr0, StackFrame.jumpToBlock]; decide)
            rfl rfl rfl hrem3_none (by decide))
          iintro %id3 %addr3 ⟨%hpos3, %hal3, %hinb3⟩ #Hinfo3 Halive3 Hu3
          imodintro
          let p3 : scPtr := { addr := addr3, provenance := some (id3, ()) }
          have ⟨_, hget3_L3, hget1_L3, hrem4_none, hget4_L34, hget3_L34, hrem3_L34,
                hrem5_none, hget5_L45, hget1_L45, hget4_L45, hrem4_L45, hget0_L5, hget5_L5, hrem5_L5⟩ :=
            rec_locals_bb2_live34 L0 hperm_cases (p3 := p3) (p4 := ret_ptr) (p5 := ret_ptr)
          let fr_bb2_2 : StackFrame (BasicMem X86_64) :=
            { fr_bb2_1 with
                locals := L0.insertOnly (scLoc 3) { addr := addr3, provenance := some (id3, ()) }
                next_stmt := fr_bb2_1.next_stmt + 1 }
          -- `bb2`, stmt 2: `Assign 3 (IntWithOverflow Sub (Load 1) 1)`
          iapply (sc_assign_local_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr_bb2_2 up
            _ (scLoc 3) _ scI32OvfTy p3
            (place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int ↑(k + 1)) scI32Ty)
            (fun v => iprop(⌜v = .Tuple [.Int ↑k, .Bool false]⌝ ∗
              place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int ↑(k + 1)) scI32Ty))
            rfl (by simp [fr_bb2_2, fr_bb2_1, fr_bb0_sw, fr_bb0_1, fr0, StackFrame.jumpToBlock]; decide)
            rfl rfl hget3_L3 (sc_i32Ovf_wf env.prog))
          · apply iwp_evalValue_binOp_intWithOverflow
            iintro Hnpts
            iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
              (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
              { stack := (callers ++ [caller_fr]) ++ [fr_bb2_2], state := .Enabled, unwind_payloads := up }
              env fr_bb2_2 (scLoc 1) scI32Ty n_ptr (.own 1) (.Int ↑(k + 1))
              (Thread.curFrame_append_singleton _ _ _ _) rfl hget1_L3
              (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Hnpts
            iintro %r1 ⟨%hr1, Hnpts⟩
            rcases r1 with ⟨⟨lv, lty⟩, th1⟩
            injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
            iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
              (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
              { stack := (callers ++ [caller_fr]) ++ [fr_bb2_2], state := .Enabled, unwind_payloads := up }
              env 1 scI32Ty))
            iintro %r2 %hr2
            rcases r2 with ⟨⟨rv, rty⟩, th2⟩
            injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
            iexists ↑(k + 1), 1, { signed := .Signed, size := Size.fromBytesConst 4 }, scI32OvfTy
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, sc_i32_withOverflow⟩
            have hsub_eq : ((↑(k + 1) : Int) - 1) = ↑k := by omega
            have hk_rep : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent ↑k = true :=
              rec_i32_canRepresent ↑k (by omega) (by omega)
            have hk_bib : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).bringInBounds ↑k = ↑k :=
              specInt_bringInBounds_eq_of_inBounds hk_rep
            dsimp only
            rw [hsub_eq, hk_rep, hk_bib, Bool.not_true]
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            isplitr
            · iapply (sc_valValid_i32Ovf env ↑k false hk_rep); itrivial
            isplitr; · ipureintro; rfl
            iexact Hnpts
          isplitl [Hu3]; · iexact Hu3
          isplitl [Hnpts]; · iexact Hnpts
          iintro %_ ⟨Hp3, %hv3_eq, Hnpts⟩
          subst hv3_eq
          imodintro
          -- `bb2`, stmt 3: `StorageLive 4` (`scI32Ty`)
          let fr_bb2_3 : StackFrame (BasicMem X86_64) :=
            { fr_bb2_2 with next_stmt := fr_bb2_2.next_stmt + 1 }
          iapply (sc_storageLive_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr_bb2_3 up
            _ (scLoc 4) scI32Ty scSz4 scAl4 (L0.insertOnly (scLoc 3) p3) rfl
            (by simp [fr_bb2_3, fr_bb2_2, fr_bb2_1, fr_bb0_sw, fr_bb0_1, fr0, StackFrame.jumpToBlock]; decide)
            rfl rfl rfl hrem4_none (by decide))
          iintro %id4 %addr4 ⟨%hpos4, %hal4, %hinb4⟩ #Hinfo4 Halive4 Hu4
          imodintro
          let p4 : scPtr := { addr := addr4, provenance := some (id4, ()) }
          have ⟨_, _, _, _, hget4_L34', hget3_L34', hrem3_L34',
                hrem5_none', hget5_L45', hget1_L45', hget4_L45', hrem4_L45', hget0_L5', hget5_L5', hrem5_L5'⟩ :=
            rec_locals_bb2_live34 L0 hperm_cases (p3 := p3) (p4 := p4) (p5 := ret_ptr)
          let fr_bb2_call : StackFrame (BasicMem X86_64) :=
            { fr_bb2_3 with
                locals := (L0.insertOnly (scLoc 3) p3).insertOnly (scLoc 4) { addr := addr4, provenance := some (id4, ()) }
                next_stmt := fr_bb2_3.next_stmt + 1 }
          -- `bb2`, terminator: `Call`
          iapply (par_cfg_region_wp_call sc_widePtrWf env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr_bb2_call up _ _ _ _ _ (scBb 3) none
            recSumToFn (recSumToSpec (GF := GF) k).Pre (recSumToSpec (GF := GF) k).Post
            iprop((∀ i : Nat, par_fn_spec env TermPost (LeakPost := LeakPost)
                recSumToFn (fun args => iprop(⌜args = [(.Int ↑i, scI32Ty)] ∧ i ≤ 100⌝))
                (fun ret => iprop(⌜ret = .Int ↑(recSumToNat i)⌝))) ∗
              alloc_info (T := X86_64) id3 .Stack addr3 scSz8 scAl4 ∗
              alloc_info (T := X86_64) id4 .Stack addr4 scSz4 scAl4 ∗
              alloc_info (T := X86_64) rid .Stack ret_ptr.addr scSz4 scAl4 ∗
              alloc_info (T := X86_64) nid .Stack n_ptr.addr scSz4 scAl4 ∗
              place_pts_uninit X86_64 env (scPlace p4) (.own 1) scI32Ty ∗
              place_pts X86_64 env (scPlace p3) (.own 1) (.Tuple [.Int ↑k, .Bool false]) scI32OvfTy ∗
              alloc_alive (T := X86_64) id3 .Stack scSz8 (.own 1) ∗
              alloc_alive (T := X86_64) id4 .Stack scSz4 (.own 1) ∗
              alloc_alive (T := X86_64) rid .Stack scSz4 (.own 1) ∗
              place_pts_uninit X86_64 env (scPlace ret_ptr) (.own 1) scI32Ty ∗
              alloc_alive (T := X86_64) nid .Stack scSz4 (.own 1) ∗
              place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int ↑(k + 1)) scI32Ty ∗
              place_pts_uninit X86_64 env (scPlace caller_ret_ptr) (.own 1) scI32Ty ∗
              (∀ ret_val caller_th',
                ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
                    Thread (BasicMem X86_64)).jumpToBlock nb = ITree.ret caller_th'⌝ -∗
                  ⌜ret_val = Value.Int ↑(recSumToNat (k + 1))⌝ -∗
                    place_pts X86_64 env (scPlace caller_ret_ptr) (DFrac.own 1) ret_val scI32Ty -∗
                      par_thread_steps env (basicMem_iHandler X86_64 LeakPost) TermPost tid caller_th'))
            rfl (by simp [fr_bb2_call, fr_bb2_3, fr_bb2_2, fr_bb2_1, fr_bb0_sw, fr_bb0_1, fr0, StackFrame.jumpToBlock]; decide) rfl)
          · iintro ⟨#IH', #Hinfo3', #Hinfo4', #Hrinfo', #Hninfo', Hu4', Hp3', Halive3', Halive4', Hralive', Hru', Hnalive', Hnpts', Hcret', Hcont'⟩
            iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env LeakPost TermPost tid)
              NoErrPost (LeakPost := LeakPost)
              { stack := (callers ++ [caller_fr]) ++ [fr_bb2_call], state := .Enabled, unwind_payloads := up }
              env (scLoc 4) fr_bb2_call scI32Ty p4
              (Thread.curFrame_append_singleton _ _ _ _) rfl hget4_L34'))
            iintro %rpl %hrpl
            rcases rpl with ⟨⟨rpl, rty⟩, th1⟩
            injection hrpl with h1 h2; injection h1 with hrpl hrty; subst rpl rty h2
            isplitl [Hu4']; · iexact Hu4'
            iintro Hu4''
            iapply (sc_iwp_wand_emp (iwp_evalValue_constant_fnPointer
              (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
              { stack := (callers ++ [caller_fr]) ++ [fr_bb2_call], state := .Enabled, unwind_payloads := up }
              env recSumToName scFnPtrTy sumFnPtr hfn_ptr))
            iintro %rfp %hrfp
            rcases rfp with ⟨⟨fpv, fpt⟩, th2⟩
            injection hrfp with hfp1 hfp2; injection hfp1 with hfpv hfpt; subst fpv fpt hfp2
            isplitr; · ipureintro; exact hfn_from
            unfold evalArgsWP Thread.evalArgumentLang
            dsimp only
            iapply (sc_iwp_wand_of (sc_evalValue_load_i32Ovf_field0 env LeakPost TermPost tid
              { stack := (callers ++ [caller_fr]) ++ [fr_bb2_call], state := .Enabled, unwind_payloads := up }
              fr_bb2_call (scLoc 3) p3 ↑k false
              (Thread.curFrame_append_singleton _ _ _ _) rfl hget3_L34'
              (sc_inbounds_of_add (by decide) hpos3 hinb3))) $$ Hp3'
            iintro %ra ⟨%hra, Hp3''⟩
            rcases ra with ⟨⟨av, aty⟩, th3⟩
            injection hra with ha1 ha2; injection ha1 with hav haty; subst av aty ha2
            dsimp only [evalArgsWP]
            iexists scI32Ty, p4, (callers ++ [caller_fr]), fr_bb2_call, up
            isplitr
            · ipureintro
              refine ⟨by rw [hprog]; exact recSumToFn_wf, recSumToFn_validSize, rfl, rfl,
                hnabi, rfl, ?_, rfl, rfl⟩
              intro loc cval cty hmem
              simp only [recSumToFn, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
              rcases hmem with ⟨rfl, rfl, rfl⟩
              exact ⟨scI32Ty, rfl, hnabi, sc_i32_wf env.prog⟩
            isplitr
            · unfold listSep
              isplitr
              · unfold val_valid; ipureintro; exact rec_i32_canRepresent ↑k (by omega) (by omega)
              · unfold listSep; itrivial
            isplitr
            · imodintro
              dsimp only [recSumToSpec]
              iapply IH'
            isplitr
            · dsimp only [recSumToSpec]; ipureintro; exact ⟨rfl, by omega⟩
            isplitl [Hu4'']; · iexact Hu4''
            iintro %ret_val %caller_th' %hjmp
            dsimp only [recSumToSpec]
            iintro %hret_eq Hp4
            subst hret_eq
            have hth' : caller_th' =
                { stack := (callers ++ [caller_fr]) ++ [fr_bb2_call.jumpToBlock (scBb 3)],
                  state := .Enabled, unwind_payloads := up } := by
              have h1 := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_bb2_call .Enabled up (scBb 3)
              rw [h1] at hjmp; exact (ITree.ret.inj hjmp).symm
            subst caller_th'
            -- `bb3`, stmt 0: `StorageDead 3`
            have Hp3_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p3) (.own 1)
              (.Tuple [.Int ↑k, .Bool false]) scI32OvfTy
            ihave Hu3' := Hp3_u $$ Hp3''
            iapply (sc_storageDead_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
              (callers ++ [caller_fr]) (fr_bb2_call.jumpToBlock (scBb 3)) up
              _ (scLoc 3) scI32OvfTy scSz8 scAl4 p3 id3 (L0.insertOnly (scLoc 4) p4) rfl
              (by simp [StackFrame.jumpToBlock]; decide) rfl rfl rfl hrem3_L34' rfl)
            isplitr; · iexact Hinfo3'
            isplitl [Halive3']; · iexact Halive3'
            isplitl [Hu3']; · iexact Hu3'
            imodintro
            -- `bb3`, stmt 1: `StorageLive 5` (`scI32OvfTy`)
            let fr_bb3_1 : StackFrame (BasicMem X86_64) :=
              { fr_bb2_call.jumpToBlock (scBb 3) with
                  locals := L0.insertOnly (scLoc 4) p4
                  next_stmt := (fr_bb2_call.jumpToBlock (scBb 3)).next_stmt + 1 }
            iapply (sc_storageLive_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
              (callers ++ [caller_fr]) fr_bb3_1 up
              _ (scLoc 5) scI32OvfTy scSz8 scAl4 (L0.insertOnly (scLoc 4) p4) rfl
              (by simp [fr_bb3_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl hrem5_none' (by decide))
            iintro %id5 %addr5 ⟨%hpos5, %hal5, %hinb5⟩ #Hinfo5 Halive5 Hu5
            imodintro
            let p5 : scPtr := { addr := addr5, provenance := some (id5, ()) }
            have ⟨_, _, _, _, _, _, _, _, hget5_L45'', hget1_L45'', hget4_L45'', hrem4_L45'',
                  hget0_L5'', hget5_L5'', hrem5_L5''⟩ :=
              rec_locals_bb2_live34 L0 hperm_cases (p3 := p3) (p4 := p4) (p5 := p5)
            let fr_bb3_2 : StackFrame (BasicMem X86_64) :=
              { fr_bb3_1 with
                  locals := (L0.insertOnly (scLoc 4) p4).insertOnly (scLoc 5) { addr := addr5, provenance := some (id5, ()) }
                  next_stmt := fr_bb3_1.next_stmt + 1 }
            -- `bb3`, stmt 2: `Assign 5 (IntWithOverflow Add (Load 1) (Load 4))`
            iapply (sc_assign_local_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
              (callers ++ [caller_fr]) fr_bb3_2 up
              _ (scLoc 5) _ scI32OvfTy p5
              iprop(place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int ↑(k + 1)) scI32Ty ∗
               place_pts X86_64 env (scPlace p4) (.own 1) (.Int ↑(recSumToNat k)) scI32Ty)
              (fun v => iprop(⌜v = .Tuple [.Int ↑(recSumToNat (k + 1)), .Bool false]⌝ ∗
                place_pts X86_64 env (scPlace n_ptr) (.own 1) (.Int ↑(k + 1)) scI32Ty ∗
                place_pts X86_64 env (scPlace p4) (.own 1) (.Int ↑(recSumToNat k)) scI32Ty))
              rfl (by simp [fr_bb3_2, fr_bb3_1, StackFrame.jumpToBlock]; decide) rfl rfl hget5_L45''
              (sc_i32Ovf_wf env.prog))
            · apply iwp_evalValue_binOp_intWithOverflow
              iintro ⟨Hnpts', Hp4⟩
              iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
                (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
                { stack := (callers ++ [caller_fr]) ++ [fr_bb3_2], state := .Enabled, unwind_payloads := up }
                env fr_bb3_2 (scLoc 1) scI32Ty n_ptr (.own 1) (.Int ↑(k + 1))
                (Thread.curFrame_append_singleton _ _ _ _) rfl hget1_L45''
                (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Hnpts'
              iintro %r1 ⟨%hr1, Hnpts'⟩
              rcases r1 with ⟨⟨lv, lty⟩, th1⟩
              injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
              iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
                (parConcHandler X86_64 env LeakPost TermPost tid) NoErrPost (LeakPost := LeakPost)
                { stack := (callers ++ [caller_fr]) ++ [fr_bb3_2], state := .Enabled, unwind_payloads := up }
                env fr_bb3_2 (scLoc 4) scI32Ty p4 (.own 1) (.Int ↑(recSumToNat k))
                (Thread.curFrame_append_singleton _ _ _ _) rfl hget4_L45''
                (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Hp4
              iintro %r2 ⟨%hr2, Hp4⟩
              rcases r2 with ⟨⟨rv, rty⟩, th2⟩
              injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
              iexists ↑(k + 1), ↑(recSumToNat k), { signed := .Signed, size := Size.fromBytesConst 4 }, scI32OvfTy
              isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, sc_i32_withOverflow⟩
              have hadd_eq : ((↑(k + 1) : Int) + ↑(recSumToNat k)) = ↑(recSumToNat (k + 1)) := by
                change (↑(k + 1) : Int) + ↑(recSumToNat k) = ↑((k + 1) + recSumToNat k)
                omega
              have hsk_le : recSumToNat (k + 1) ≤ 5050 := recSumToNat_le (k + 1) hn
              have hsk_rep : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent
                  ↑(recSumToNat (k + 1)) = true :=
                rec_i32_canRepresent ↑(recSumToNat (k + 1)) (by omega) (by omega)
              have hsk_bib : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).bringInBounds
                  ↑(recSumToNat (k + 1)) = ↑(recSumToNat (k + 1)) :=
                specInt_bringInBounds_eq_of_inBounds hsk_rep
              dsimp only
              rw [hadd_eq, hsk_rep, hsk_bib, Bool.not_true]
              isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              isplitr
              · iapply (sc_valValid_i32Ovf env ↑(recSumToNat (k + 1)) false hsk_rep); itrivial
              isplitr; · ipureintro; rfl
              isplitl [Hnpts']
              · iexact Hnpts'
              · iexact Hp4
            isplitl [Hu5]; · iexact Hu5
            isplitl [Hnpts' Hp4]
            · isplitl [Hnpts']
              · iexact Hnpts'
              · iexact Hp4
            iintro %_ ⟨Hp5, %hv5_eq, Hnpts', Hp4⟩
            subst hv5_eq
            imodintro
            -- `bb3`, stmt 3: `StorageDead 4`
            let fr_bb3_3 : StackFrame (BasicMem X86_64) :=
              { fr_bb3_2 with next_stmt := fr_bb3_2.next_stmt + 1 }
            have Hp4_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p4) (.own 1)
              (.Int ↑(recSumToNat k)) scI32Ty
            ihave Hu4''' := Hp4_u $$ Hp4
            iapply (sc_storageDead_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
              (callers ++ [caller_fr]) fr_bb3_3 up
              _ (scLoc 4) scI32Ty scSz4 scAl4 p4 id4 (L0.insertOnly (scLoc 5) p5) rfl
              (by simp [fr_bb3_3, fr_bb3_2, fr_bb3_1, StackFrame.jumpToBlock]; decide)
              rfl rfl rfl hrem4_L45'' rfl)
            isplitr; · iexact Hinfo4'
            isplitl [Halive4']; · iexact Halive4'
            isplitl [Hu4''']; · iexact Hu4'''
            imodintro
            -- `bb3`, stmt 4: `Assign 0 (Load (Field (Local 5) 0))`
            let fr_bb3_4 : StackFrame (BasicMem X86_64) :=
              { fr_bb3_3 with locals := L0.insertOnly (scLoc 5) p5, next_stmt := fr_bb3_3.next_stmt + 1 }
            iapply (sc_assign_local_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
              (callers ++ [caller_fr]) fr_bb3_4 up
              _ (scLoc 0) _ scI32Ty ret_ptr
              (place_pts X86_64 env (scPlace p5) (.own 1) (.Tuple [.Int ↑(recSumToNat (k + 1)), .Bool false]) scI32OvfTy)
              (fun v => iprop(⌜v = .Int ↑(recSumToNat (k + 1))⌝ ∗
                place_pts X86_64 env (scPlace p5) (.own 1) (.Tuple [.Int ↑(recSumToNat (k + 1)), .Bool false]) scI32OvfTy))
              rfl (by simp [fr_bb3_4, fr_bb3_3, fr_bb3_2, fr_bb3_1, StackFrame.jumpToBlock]; decide)
              rfl rfl hget0_L5'' (sc_i32_wf env.prog))
            · iintro Hp5
              iapply (sc_iwp_wand_of (sc_evalValue_load_i32Ovf_field0 env LeakPost TermPost tid
                { stack := (callers ++ [caller_fr]) ++ [fr_bb3_4], state := .Enabled, unwind_payloads := up }
                fr_bb3_4 (scLoc 5) p5 ↑(recSumToNat (k + 1)) false
                (Thread.curFrame_append_singleton _ _ _ _) rfl hget5_L5''
                (sc_inbounds_of_add (by decide) hpos5 hinb5))) $$ Hp5
              iintro %r5 ⟨%hr5, Hp5⟩
              rcases r5 with ⟨⟨v5, ty5⟩, th5⟩
              injection hr5 with h5a h5b; injection h5a with hv5 hty5; subst v5 ty5 h5b
              isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              isplitr
              · iapply (sc_valValid_i32 env ↑(recSumToNat (k + 1))
                  (rec_i32_canRepresent _ (by omega) (by have := recSumToNat_le (k + 1) hn; omega))); itrivial
              isplitr; · ipureintro; rfl
              iexact Hp5
            isplitl [Hru']; · iexact Hru'
            isplitl [Hp5]; · iexact Hp5
            iintro %_ ⟨Hret_val, %hret_eq, Hp5⟩
            subst hret_eq
            imodintro
            -- `bb3`, stmt 5: `StorageDead 5`
            let fr_bb3_5 : StackFrame (BasicMem X86_64) :=
              { fr_bb3_4 with next_stmt := fr_bb3_4.next_stmt + 1 }
            have Hp5_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p5) (.own 1)
              (.Tuple [.Int ↑(recSumToNat (k + 1)), .Bool false]) scI32OvfTy
            ihave Hu5' := Hp5_u $$ Hp5
            iapply (sc_storageDead_step env LeakPost TermPost tid (fun _ _ => iprop(⌜False⌝))
              (callers ++ [caller_fr]) fr_bb3_5 up
              _ (scLoc 5) scI32OvfTy scSz8 scAl4 p5 id5 L0 rfl
              (by simp [fr_bb3_5, fr_bb3_4, fr_bb3_3, fr_bb3_2, fr_bb3_1, StackFrame.jumpToBlock]; decide)
              rfl rfl rfl hrem5_L5'' rfl)
            isplitr; · iexact Hinfo5
            isplitl [Halive5]; · iexact Halive5
            isplitl [Hu5']; · iexact Hu5'
            imodintro
            -- `bb3`, terminator: `Return`
            have Hnu := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace n_ptr) (.own 1)
              (.Int ↑(k + 1)) scI32Ty
            ihave Hn_uninit := Hnu $$ Hnpts'
            let fr_ret : StackFrame (BasicMem X86_64) :=
              { fr_bb3_5 with locals := L0, next_stmt := fr_bb3_5.next_stmt + 1 }
            iapply (rec_sumTo_return env LeakPost TermPost tid caller_fr fr_ret callers up
              _ nb ub caller_ret_ptr ret_ptr n_ptr rid nid
              ↑(recSumToNat (k + 1)) ↑(recSumToNat (k + 1))
              hrprov hnprov hnpos hnal rfl
              (by simp [fr_ret, fr_bb3_5, fr_bb3_4, fr_bb3_3, fr_bb3_2, fr_bb3_1, StackFrame.jumpToBlock]; rfl)
              rfl rfl rfl hrloc rfl hperm_cases rfl)
            isplitr; · iexact Hrinfo'
            isplitl [Hralive']; · iexact Hralive'
            isplitl [Hret_val]; · iexact Hret_val
            isplitr; · iexact Hninfo'
            isplitl [Hnalive']; · iexact Hnalive'
            isplitl [Hn_uninit]; · iexact Hn_uninit
            isplitl [Hcret']; · iexact Hcret'
            iexact Hcont'
          · isplitr; · iexact IH
            isplitr; · iexact Hinfo3
            isplitr; · iexact Hinfo4
            isplitr; · iexact Hrinfo
            isplitr; · iexact Hninfo
            isplitl [Hu4]; · iexact Hu4
            isplitl [Hp3]; · iexact Hp3
            isplitl [Halive3]; · iexact Halive3
            isplitl [Halive4]; · iexact Halive4
            isplitl [Hralive]; · iexact Hralive
            isplitl [Hru]; · iexact Hru
            isplitl [Hnalive]; · iexact Hnalive
            isplitl [Hnpts]; · iexact Hnpts
            isplitl [Hcret]; · iexact Hcret
            iexact Hcont
    · iintro %_ %_ %_ %h; cases h
  · simp at hlen_ptrs

private theorem rec_fnFromPtr_sumTo {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem X86_64)) (retPtr : scPtr) (retId : AllocId)
    (hpost : MachineNewPost X86_64 recCallProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries ⊢@{IProp GF}
      ∃ sumFnPtr,
        ⌜m₀.toGlobalEnv.fn_ptrs.get recSumToName = some sumFnPtr ∧
          0 < sumFnPtr.addr ∧
          (m₀.toGlobalEnv.fnFromPtr (.Ptr (sumFnPtr.widen none))).run = .ret (.ok recSumToFn)⌝ := by
  have hentries : m₀.toGlobalEnv.prog.functions.entries =
      [(recMainName, recMainFn), (recSumToName, recSumToFn)] := by
    change m₀.prog.functions.entries = _; rw [hpost.prog_eq]; rfl
  rw [hentries]
  dsimp only [listSep, fn_init_res]
  iintro ⟨⟨%ptr0, %id0, ⟨%hget0, %hprov0, _⟩, _, Hal0⟩,
    ⟨%ptr1, %id1, ⟨%hget1, %hprov1, %hpos1⟩, _, Hal1⟩, _⟩
  by_cases hne_ptr : ptr0 = ptr1
  · subst hne_ptr
    have hid : id0 = id1 := by
      have : (some (id0, ()) : Option (AllocId × Unit)) = some (id1, ()) := hprov0.symm.trans hprov1
      exact (Prod.mk.inj (Option.some.inj this)).1
    subst hid
    icombine Hal0 Hal1 gives %hv
    exfalso
    have h1 : (1 : Qp) + 1 ≤ 1 := hv
    have h2 : ((1 : Qp) : Rat) + ((1 : Qp) : Rat) ≤ ((1 : Qp) : Rat) := h1
    have hone : ((1 : Qp) : Rat) = 1 := by simp
    rw [hone] at h2
    exact absurd h2 (by decide +kernel)
  iexists ptr1
  ipureintro
  refine ⟨hget1, hpos1, ?_⟩
  have hfn : m₀.toGlobalEnv.fnFromPtr (.Ptr (ptr1.widen none)) = .ret (.ok recSumToFn) := by
    refine fnFromPtr_of_fn_ptrs_dom m₀.toGlobalEnv recSumToName recSumToFn ptr1 ?_ hget1 ?_ ?_
    · change m₀.prog.functions.get recSumToName = some recSumToFn; rw [hpost.prog_eq]; rfl
    · intro ⟨a', pr'⟩
      rcases ptr1 with ⟨a1, pr1⟩
      change (a' == a1 && pr' == pr1) = true ↔ _
      simp only [Bool.and_eq_true, beq_iff_eq]
      cases pr' with
      | none => cases pr1 <;> simp
      | some p' =>
        rcases p' with ⟨⟨id'⟩, ⟨⟩⟩
        cases pr1 with
        | none => simp
        | some p1 => rcases p1 with ⟨⟨id1'⟩, ⟨⟩⟩; simp
    · intro name ptr' hmem hpeq
      subst hpeq
      rcases hpost.fn_ptrs_dom name ptr' hmem with ⟨hg', f0, hf0⟩
      have hcases : name = recMainName ∨ name = recSumToName := by
        change recCallProg.functions.get name = some f0 at hf0
        unfold recCallProg at hf0
        rcases name with ⟨⟨s⟩⟩
        by_cases h0 : s = 0
        · left; simp [h0]; rfl
        · by_cases h1 : s = 1
          · right; simp [h1]; rfl
          · exfalso
            have hgetn : (SpecMap.mk [(recMainName, recMainFn), (recSumToName, recSumToFn)]).get ⟨⟨s⟩⟩ = none := by
              unfold SpecMap.get List.find?
              have hc0 : (compare recMainName ⟨⟨s⟩⟩ == .eq) = false := by
                simp only [beq_eq_false_iff_ne]; intro hc
                exact h0 (by cases (Std.LawfulEqOrd.eq_of_compare hc : recMainName = ⟨⟨s⟩⟩); rfl)
              have hc1 : (compare recSumToName ⟨⟨s⟩⟩ == .eq) = false := by
                simp only [beq_eq_false_iff_ne]; intro hc
                exact h1 (by cases (Std.LawfulEqOrd.eq_of_compare hc : recSumToName = ⟨⟨s⟩⟩); rfl)
              simp [hc0, hc1]
            change (SpecMap.mk [(recMainName, recMainFn), (recSumToName, recSumToFn)]).get ⟨⟨s⟩⟩ = some f0 at hf0
            rw [hgetn] at hf0; cases hf0
      rcases hcases with rfl | rfl
      · exact absurd (Option.some.inj (hget0.symm.trans hg')) hne_ptr
      · rfl
  rw [hfn]; rfl

private theorem recMain_bb0_to_exit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr sumFnPtr : scPtr)
    (hprog : env.prog = recCallProg)
    (hfn_ptr : env.fn_ptrs.get recSumToName = some sumFnPtr)
    (hfn_from : (env.fnFromPtr (.Ptr (sumFnPtr.widen none))).run = .ret (.ok recSumToFn))
    (hstdout : env.stdout = .Stdout) :
    place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (recCallTermPost (GF := GF) .MemoryLeak))
        (recCallTermPost (GF := GF)) 0
        { stack :=
            [{ func := recMainFn
             , locals := SpecMap.empty.insertOnly (scLoc 0) retPtr
             , stack_pop_action := .BottomOfStack
             , next_block := scBb 0
             , next_stmt := 0
             , extra := () }]
        , state := .Enabled
        , unwind_payloads := [] } := by
  iintro ⟨Hret_pts, Hout, Herr⟩
  let L0 : SpecMap LocalName scPtr := SpecMap.empty.insertOnly (scLoc 0) retPtr
  let fr0 : StackFrame (BasicMem X86_64) :=
    { func := recMainFn
    , locals := L0
    , stack_pop_action := .BottomOfStack
    , next_block := scBb 0
    , next_stmt := 0
    , extra := () }
  iapply (par_cfg_region_wp_adequacy (env := env) (LeakPost := recCallTermPost .MemoryLeak)
    (TermPost := recCallTermPost) (tid := 0) (exits := fun _ _ => iprop(⌜False⌝)))
  isplitl [Hret_pts Hout Herr]
  rotate_left
  · iintro %_ %_ %_ %h; cases h
  have hth0_eq :
      ({ stack :=
          [{ func := recMainFn
           , locals := L0
           , stack_pop_action := .BottomOfStack
           , next_block := scBb 0
           , next_stmt := 0
           , extra := () }]
       , state := .Enabled
       , unwind_payloads := [] } : Thread (BasicMem X86_64)) =
      { stack := ([] : SpecList _) ++ [fr0], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hth0_eq]
  -- `bb0`, stmt 0: `StorageLive 1` (`scI32Ty`)
  iapply (sc_storageLive_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr0 [] _ (scLoc 1) scI32Ty scSz4 scAl4 L0 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id1 %addr1 ⟨%hpos1, %hal1, %hinb1⟩ #Hinfo1 Halive1 Hu1
  imodintro
  let p1 : scPtr := { addr := addr1, provenance := some (id1, ()) }
  let L1 : SpecMap LocalName scPtr := L0.insertOnly (scLoc 1) { addr := addr1, provenance := some (id1, ()) }
  let fr_bb0_1 : StackFrame (BasicMem X86_64) :=
    { fr0 with locals := L1, next_stmt := fr0.next_stmt + 1 }
  -- `bb0`, terminator: `Call sum_to(3)`
  iapply (par_cfg_region_wp_call sc_widePtrWf env (recCallTermPost .MemoryLeak) recCallTermPost 0
    (fun _ _ => iprop(⌜False⌝)) [] fr_bb0_1 [] _ _ _ _ _ (scBb 1) none
    recSumToFn (recSumToSpec (GF := GF) 3).Pre (recSumToSpec (GF := GF) 3).Post
    iprop(alloc_info (T := X86_64) id1 .Stack addr1 scSz4 scAl4 ∗
      alloc_alive (T := X86_64) id1 .Stack scSz4 (.own 1) ∗
      place_pts_uninit X86_64 env (scPlace p1) (.own 1) scI32Ty ∗
      place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "")
    rfl (by rfl) rfl)
  · iintro ⟨#Hinfo1', Halive1', Hu1', Hret_pts', Hout', Herr'⟩
    iapply (sc_iwp_wand_emp (iwp_evalPlace_local (parConcHandler X86_64 env (recCallTermPost .MemoryLeak) recCallTermPost 0)
      NoErrPost (LeakPost := recCallTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr_bb0_1], state := .Enabled, unwind_payloads := [] }
      env (scLoc 1) fr_bb0_1 scI32Ty p1
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl))
    iintro %rpl %hrpl
    rcases rpl with ⟨⟨rpl, rty⟩, th1⟩
    injection hrpl with h1 h2; injection h1 with hrpl hrty; subst rpl rty h2
    isplitl [Hu1']; · iexact Hu1'
    iintro Hu1''
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_fnPointer
      (parConcHandler X86_64 env (recCallTermPost .MemoryLeak) recCallTermPost 0) NoErrPost
      (LeakPost := recCallTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr_bb0_1], state := .Enabled, unwind_payloads := [] }
      env recSumToName scFnPtrTy sumFnPtr hfn_ptr))
    iintro %rfp %hrfp
    rcases rfp with ⟨⟨fpv, fpt⟩, th2⟩
    injection hrfp with hfp1 hfp2; injection hfp1 with hfpv hfpt; subst fpv fpt hfp2
    isplitr; · ipureintro; exact hfn_from
    unfold evalArgsWP Thread.evalArgumentLang
    dsimp only
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (recCallTermPost .MemoryLeak) recCallTermPost 0) NoErrPost
      (LeakPost := recCallTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr_bb0_1], state := .Enabled, unwind_payloads := [] }
      env 3 scI32Ty))
    iintro %ra %hra
    rcases ra with ⟨⟨av, aty⟩, th3⟩
    injection hra with ha1 ha2; injection ha1 with hav haty; subst av aty ha2
    dsimp only [evalArgsWP]
    iexists scI32Ty, p1, [], fr_bb0_1, []
    have hnabi : checkAbiCompatibility scI32Ty scI32Ty = .ret true := by cbv
    have hsumSpec : ⊢@{IProp GF} ∀ n : Nat,
        par_fn_spec env recCallTermPost (LeakPost := recCallTermPost .MemoryLeak) recSumToFn
          (fun args => iprop(⌜args = [(.Int ↑n, scI32Ty)] ∧ n ≤ 100⌝))
          (fun ret => iprop(⌜ret = .Int ↑(recSumToNat n)⌝)) :=
      rec_sumTo_specs env (recCallTermPost .MemoryLeak) recCallTermPost sumFnPtr hprog hfn_ptr hfn_from
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact recSumToFn_wf, recSumToFn_validSize, rfl, rfl,
        hnabi, rfl, ?_, rfl, rfl⟩
      intro loc cval cty hmem
      simp only [recSumToFn, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨scI32Ty, rfl, hnabi, sc_i32_wf env.prog⟩
    isplitr
    · unfold listSep
      isplitr
      · unfold val_valid; ipureintro; exact rec_i32_canRepresent 3 (by omega) (by omega)
      · unfold listSep; itrivial
    isplitr
    · imodintro
      dsimp only [recSumToSpec]
      iapply hsumSpec
    isplitr
    · dsimp only [recSumToSpec]; ipureintro; exact ⟨rfl, by decide⟩
    isplitl [Hu1'']; · iexact Hu1''
    iintro %ret_val %caller_th' %hjmp
    dsimp only [recSumToSpec]
    iintro %hret_eq Hp1
    subst hret_eq
    have hth' : caller_th' =
        { stack := ([] : SpecList _) ++ [fr_bb0_1.jumpToBlock (scBb 1)],
          state := .Enabled, unwind_payloads := [] } := by
      have h1 := Thread.jumpToBlock_append_singleton ([] : SpecList (StackFrame (BasicMem X86_64))) fr_bb0_1 .Enabled [] (scBb 1)
      rw [h1] at hjmp; exact (ITree.ret.inj hjmp).symm
    subst caller_th'
    -- `bb1`, stmt 0: `StorageLive 2` (`.Bool`)
    iapply (sc_storageLive_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] (fr_bb0_1.jumpToBlock (scBb 1)) [] _ (scLoc 2) .Bool scSz1 scAl1 L1
      rfl rfl rfl rfl rfl rfl (by decide))
    iintro %id2 %addr2 ⟨%hpos2, %hal2, %hinb2⟩ #Hinfo2 Halive2 Hu2
    imodintro
    let p2 : scPtr := { addr := addr2, provenance := some (id2, ()) }
    let L2 : SpecMap LocalName scPtr := L1.insertOnly (scLoc 2) { addr := addr2, provenance := some (id2, ()) }
    let fr_bb1_1 : StackFrame (BasicMem X86_64) :=
      { fr_bb0_1.jumpToBlock (scBb 1) with
          locals := L2
          next_stmt := (fr_bb0_1.jumpToBlock (scBb 1)).next_stmt + 1 }
    have hbool_wf : Ty.Wf X86_64 env.prog .Bool := by rw [hprog]; decide
    -- `bb1`, stmt 1: `Assign 2 (Eq (Load 1) 6)`
    iapply (sc_assign_local_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] fr_bb1_1 [] _ (scLoc 2) _ .Bool p2
      (place_pts X86_64 env (scPlace p1) (.own 1) (.Int ↑(recSumToNat 3)) scI32Ty)
      (fun v => iprop(⌜v = .Bool true⌝ ∗
        place_pts X86_64 env (scPlace p1) (.own 1) (.Int ↑(recSumToNat 3)) scI32Ty))
      rfl (by simp [fr_bb1_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl hbool_wf)
    · apply iwp_evalValue_binOp_rel_int
      iintro Hp1'
      iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
        (parConcHandler X86_64 env (recCallTermPost .MemoryLeak) recCallTermPost 0) NoErrPost
        (LeakPost := recCallTermPost .MemoryLeak)
        { stack := ([] : SpecList _) ++ [fr_bb1_1], state := .Enabled, unwind_payloads := [] }
        env fr_bb1_1 (scLoc 1) scI32Ty p1 (.own 1) (.Int ↑(recSumToNat 3))
        (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
        (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Hp1'
      iintro %r1 ⟨%hr1, Hp1'⟩
      rcases r1 with ⟨⟨lv, lty⟩, th1⟩
      injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
      iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
        (parConcHandler X86_64 env (recCallTermPost .MemoryLeak) recCallTermPost 0) NoErrPost
        (LeakPost := recCallTermPost .MemoryLeak)
        { stack := ([] : SpecList _) ++ [fr_bb1_1], state := .Enabled, unwind_payloads := [] }
        env 6 scI32Ty))
      iintro %r2 %hr2
      rcases r2 with ⟨⟨rv, rty⟩, th2⟩
      injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
      iexists { signed := .Signed, size := Size.fromBytesConst 4 }, ↑(recSumToNat 3), 6
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
      rw [show GlobalEnv.evalRelOp .Eq (compare (↑(recSumToNat 3) : Int) 6) = (.Bool true, .Bool) from rfl]
      dsimp only
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitr; · unfold val_valid; ipureintro; decide
      isplitr; · ipureintro; rfl
      iexact Hp1'
    isplitl [Hu2]; · iexact Hu2
    isplitl [Hp1]; · iexact Hp1
    iintro %v2 ⟨Hp2, %hv2, Hp1⟩
    subst hv2
    imodintro
    let fr_bb1_2 : StackFrame (BasicMem X86_64) :=
      { fr_bb1_1 with next_stmt := fr_bb1_1.next_stmt + 1 }
    -- `bb1`, stmt 2: `StorageLive 3` (`unitTy`)
    iapply (sc_storageLive_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] fr_bb1_2 [] _ (scLoc 3) unitTy Size.ZERO Align.ONE L2
      rfl (by simp [fr_bb1_2, fr_bb1_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl rfl (by decide))
    iintro %id3 %addr3 ⟨%hpos3, %hal3, %hinb3⟩ #Hinfo3 Halive3 Hu3
    imodintro
    let p3 : scPtr := { addr := addr3, provenance := some (id3, ()) }
    let L3 : SpecMap LocalName scPtr := L2.insertOnly (scLoc 3) { addr := addr3, provenance := some (id3, ()) }
    let fr_bb1_3 : StackFrame (BasicMem X86_64) :=
      { fr_bb1_2 with locals := L3, next_stmt := fr_bb1_2.next_stmt + 1 }
    -- `bb1`, terminator: `Assume (Load 2) -> (Local 3)`
    iapply (sc_assume_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] fr_bb1_3 [] _ (.Load (.Local (scLoc 2))) (scLoc 3) (scBb 2) p3
      (place_pts X86_64 env (scPlace p2) (.own 1) (.Bool true) .Bool)
      (place_pts X86_64 env (scPlace p2) (.own 1) (.Bool true) .Bool)
      rfl (by simp [fr_bb1_3, fr_bb1_2, fr_bb1_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl)
    · iintro Hp2'
      iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
        (parConcHandler X86_64 env (recCallTermPost .MemoryLeak) recCallTermPost 0) NoErrPost
        (LeakPost := recCallTermPost .MemoryLeak)
        { stack := ([] : SpecList _) ++ [fr_bb1_3], state := .Enabled, unwind_payloads := [] }
        env fr_bb1_3 (scLoc 2) .Bool p2 (.own 1) (.Bool true)
        (Thread.curFrame_append_singleton _ _ _ _) rfl rfl hbool_wf (by cbv))) $$ Hp2'
      iintro %r ⟨%hr, Hp2''⟩
      rcases r with ⟨⟨rv, rty⟩, th1⟩
      injection hr with h1 h2; injection h1 with hrv hrty; subst rv rty h2
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iexact Hp2''
    isplitl [Hu3]; · iexact Hu3
    isplitl [Hp2]; · iexact Hp2
    iintro ⟨Hp3, Hp2⟩
    imodintro
    -- `bb2`, stmt 0: `StorageDead 2`
    have Hp2_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p2) (.own 1) (.Bool true) .Bool
    ihave Hu2 := Hp2_u $$ Hp2
    let L2' : SpecMap LocalName scPtr := (L3.remove (scLoc 2)).2
    iapply (sc_storageDead_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] (fr_bb1_3.jumpToBlock (scBb 2)) [] _ (scLoc 2) .Bool scSz1 scAl1 p2 id2 L2'
      rfl rfl rfl rfl rfl rfl rfl)
    isplitr; · iexact Hinfo2
    isplitl [Halive2]; · iexact Halive2
    isplitl [Hu2]; · iexact Hu2
    imodintro
    let fr_bb2_1 : StackFrame (BasicMem X86_64) :=
      { fr_bb1_3.jumpToBlock (scBb 2) with
          locals := L2'
          next_stmt := (fr_bb1_3.jumpToBlock (scBb 2)).next_stmt + 1 }
    -- `bb2`, terminator: `PrintStdout (Load 1) -> (Local 3)`
    have Hp3_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p3) (.own 1) unitValue unitTy
    ihave Hu3' := Hp3_u $$ Hp3
    have hstr : "" ++ evalPrintOutput [(.Int ↑(recSumToNat 3), scI32Ty)] = recCallExpectedStdout := by
      rfl
    have hpr := sc_printStdout_i32_step env (recCallTermPost (GF := GF) .MemoryLeak)
      (recCallTermPost (GF := GF)) 0 (fun _ _ => iprop(⌜False⌝))
      [] fr_bb2_1 [] _ (scLoc 1) (scLoc 3) (scBb 3) p1 p3 ↑(recSumToNat 3) ""
      rfl (by simp [fr_bb2_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl rfl rfl
    rw [hstdout, hstr] at hpr
    iapply hpr
    isplitl [Hu3']; · iexact Hu3'
    isplitl [Hp1]; · iexact Hp1
    isplitl [Hout']; · iexact Hout'
    iintro Hp3' Hp1' Hout''
    imodintro
    -- `bb3`, stmt 0: `StorageDead 3`
    have Hp3_u' := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p3) (.own 1) unitValue unitTy
    ihave Hu3'' := Hp3_u' $$ Hp3'
    let L3' : SpecMap LocalName scPtr := (L2'.remove (scLoc 3)).2
    iapply (sc_storageDead_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] (fr_bb2_1.jumpToBlock (scBb 3)) [] _ (scLoc 3) unitTy Size.ZERO Align.ONE p3 id3 L3'
      rfl rfl rfl rfl rfl rfl rfl)
    isplitr; · iexact Hinfo3
    isplitl [Halive3]; · iexact Halive3
    isplitl [Hu3'']; · iexact Hu3''
    imodintro
    -- `bb3`, stmt 1: `StorageDead 1`
    let fr_bb3_1 : StackFrame (BasicMem X86_64) :=
      { fr_bb2_1.jumpToBlock (scBb 3) with
          locals := L3'
          next_stmt := (fr_bb2_1.jumpToBlock (scBb 3)).next_stmt + 1 }
    have Hp1_u := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p1) (.own 1)
      (.Int ↑(recSumToNat 3)) scI32Ty
    ihave Hu1''' := Hp1_u $$ Hp1'
    let L1' : SpecMap LocalName scPtr := (L3'.remove (scLoc 1)).2
    iapply (sc_storageDead_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] fr_bb3_1 [] _ (scLoc 1) scI32Ty scSz4 scAl4 p1 id1 L1'
      rfl (by simp [fr_bb3_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl rfl rfl)
    isplitr; · iexact Hinfo1'
    isplitl [Halive1']; · iexact Halive1'
    isplitl [Hu1''']; · iexact Hu1'''
    imodintro
    -- `bb3`, terminator: `Exit`
    let fr_bb3_2 : StackFrame (BasicMem X86_64) :=
      { fr_bb3_1 with locals := L1', next_stmt := fr_bb3_1.next_stmt + 1 }
    iapply (sc_exit_step env (recCallTermPost .MemoryLeak) recCallTermPost 0 (fun _ _ => iprop(⌜False⌝))
      [] fr_bb3_2 [] _ (scLoc 0) none retPtr rfl
      (by simp [fr_bb3_2, fr_bb3_1, StackFrame.jumpToBlock]; decide) rfl rfl rfl)
    unfold recCallTermPost
    isplit
    · isplitl [Hout'']; · iexact Hout''
      iexact Herr'
    · isplitl [Hout'']; · iexact Hout''
      iexact Herr'
  · isplitr; · iexact Hinfo1
    isplitl [Halive1]; · iexact Halive1
    isplitl [Hu1]; · iexact Hu1
    isplitl [Hret_pts]; · iexact Hret_pts
    isplitl [Hout]; · iexact Hout
    iexact Herr

theorem recCallProg_wf : recCallProg.Wf X86_64 := by
  have h : Program.checkWf X86_64 recCallProg = .ok () := by cbv
  simp [Program.Wf, h]; rfl

theorem recCallProg_initOk : recCallProg.InitOk X86_64 := by
  unfold Program.InitOk
  rw [show Except.isOk (Program.checkWf X86_64 recCallProg) = true from recCallProg_wf]
  cbv

theorem recCallProg_noInt2Ptr : recCallProg.noInt2Ptr = true := by
  decide

theorem recCallProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) recCallTermOk "" ""
      (Machine.new (BasicMem X86_64) recCallProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (hlc := .hasNoLC) (GF := MiniRustParGF)
    recCallProg recCallProg_initOk
    (fun [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
         [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF] => recCallTermPost)
    recCallTermOk
    (fun info out err => recCallTermPost_sound info out err)
    (by intro _ _ _ _; unfold recCallTermPost; ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres _ _ Hout Herr
      have hsf : start_fn = recMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : recCallProg.functions.get recCallProg.start = some recMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq; rw [hsf] at h0
        have h1 : recMainFn.locals.get recMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ =
          ({ stack :=
              [{ func := recMainFn
               , locals := SpecMap.empty.insertOnly (scLoc 0) retPtr
               , stack_pop_action := .BottomOfStack
               , next_block := scBb 0
               , next_stmt := 0
               , extra := () }]
           , state := .Enabled
           , unwind_payloads := [] } : Thread (BasicMem X86_64)) := by
        cases t₀
        have hst := hpost.t0_state_eq; have hsk := hpost.t0_stack_eq; have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw; rw [hst, hsk, huw, hsf]; rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (scPlace retPtr) (.own 1) ret_ty ∗
          listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _, Hfns, _⟩
        isplitl [HretU]; · iexact HretU
        iexact Hfns
      ihave ⟨HretU, Hfns⟩ := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv (scPlace retPtr) (.own 1) ret_ty ⊢@{IProp MiniRustParGF}
          place_pts X86_64 m₀.toGlobalEnv (scPlace retPtr) (.own 1) unitValue unitTy := by
        rw [hrty]; exact sc_unit_uninit_to_pts m₀.toGlobalEnv (scPlace retPtr)
      ihave Hrp := hunit $$ HretU
      ihave ⟨%sumFnPtr, %hfn_ptr, %_, %hfn_from⟩ :=
        rec_fnFromPtr_sumTo m₀ start_fn ret_ty t₀ retPtr retId hpost $$ Hfns
      iapply (recMain_bb0_to_exit m₀.toGlobalEnv retPtr sumFnPtr hpost.prog_eq hfn_ptr hfn_from hpost.stdout_eq)
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

theorem recCallProg_exec_safe (seed maxSteps : Nat) :
    let r := runBasicProgramPure X86_64 recCallProg seed maxSteps
    (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
      (∀ info, r.outcome = .Terminated info → recCallTermOk info r.stdout r.stderr) ∧
      ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
        r.stdout = recCallExpectedStdout ∧ r.stderr = "") := by
  have h := runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 recCallProg
    recCallProg_noInt2Ptr recCallProg_safe_io seed maxSteps
  refine ⟨h.1, h.2, fun hterm => ?_⟩
  rcases hterm with hms | hml
  · exact h.2 .MachineStop hms
  · exact h.2 .MemoryLeak hml

end Showcase1RecCall

section Showcase3SliceOps

private abbrev scSz16 : Size := Size.fromBytesConst 16

private def sliceMainName : FnName := scFn 0

private def sliceMainFn : Function :=
  { locals :=
      ⟨[ (scLoc 0, unitTy)
       , (scLoc 1, scArr2Ty)
       , (scLoc 2, scRawPtrTy)
       , (scLoc 3, scSlicePtrTy)
       , (scLoc 4, scUsizeTy)
       , (scLoc 5, scUsizeTy)
       , (scLoc 6, scUsizeTy)
       , (scLoc 7, scRawPtrTy)
       , (scLoc 8, scI32Ty)
       , (scLoc 9, .Bool)
       , (scLoc 10, unitTy) ]⟩
  , args := []
  , ret := scLoc 0
  , calling_convention := .C
  , blocks :=
      ⟨[ (scBb 0,
           { statements :=
               [ .StorageLive (scLoc 1)
               , .Assign (.Local (scLoc 1))
                   (.Tuple [.Constant (.Int 10) scI32Ty, .Constant (.Int 32) scI32Ty] scArr2Ty)
               , .StorageLive (scLoc 2)
               , .Assign (.Local (scLoc 2)) (.AddrOf (.Local (scLoc 1)) (.Raw .None))
               , .StorageLive (scLoc 3)
               , .Assign (.Local (scLoc 3))
                   (.BinOp (.ConstructWidePointer (.Raw .ElementCount))
                     (.Load (.Local (scLoc 2))) (.Constant (.Int 2) scUsizeTy))
               , .StorageLive (scLoc 4)
               , .Assign (.Local (scLoc 4)) (.UnOp .GetMetadata (.Load (.Local (scLoc 3))))
               , .StorageLive (scLoc 5)
               , .Assign (.Local (scLoc 5)) (.UnOp (.ComputeSize (.Slice scI32Ty)) (.Load (.Local (scLoc 4))))
               , .StorageLive (scLoc 6)
               , .Assign (.Local (scLoc 6)) (.UnOp (.ComputeAlign (.Slice scI32Ty)) (.Load (.Local (scLoc 4))))
               , .StorageLive (scLoc 7)
               , .Assign (.Local (scLoc 7)) (.UnOp .GetThinPointer (.Load (.Local (scLoc 3))))
               , .StorageLive (scLoc 8)
               , .Assign (.Local (scLoc 8))
                   (.Load (.Index (.Deref (.Load (.Local (scLoc 3))) (.Slice scI32Ty))
                     (.Constant (.Int 1) scUsizeTy)))
               , .StorageLive (scLoc 9)
               , .Assign (.Local (scLoc 9))
                   (.BinOp (.Rel .Eq) (.Load (.Local (scLoc 4))) (.Constant (.Int 2) scUsizeTy))
               , .StorageLive (scLoc 10) ]
           , terminator := .Intrinsic .Assume [.Load (.Local (scLoc 9))] (.Local (scLoc 10)) (some (scBb 1))
           , kind := .Regular })
       , (scBb 1,
           { statements :=
               [ .Assign (.Local (scLoc 9))
                   (.BinOp (.Rel .Eq) (.Load (.Local (scLoc 5))) (.Constant (.Int 8) scUsizeTy)) ]
           , terminator := .Intrinsic .Assume [.Load (.Local (scLoc 9))] (.Local (scLoc 10)) (some (scBb 2))
           , kind := .Regular })
       , (scBb 2,
           { statements :=
               [ .Assign (.Local (scLoc 9))
                   (.BinOp (.Rel .Eq) (.Load (.Local (scLoc 6))) (.Constant (.Int 4) scUsizeTy)) ]
           , terminator := .Intrinsic .Assume [.Load (.Local (scLoc 9))] (.Local (scLoc 10)) (some (scBb 3))
           , kind := .Regular })
       , (scBb 3,
           { statements :=
               [ .Assign (.Local (scLoc 9))
                   (.BinOp (.Rel .Eq) (.Load (.Local (scLoc 7))) (.Load (.Local (scLoc 2)))) ]
           , terminator := .Intrinsic .Assume [.Load (.Local (scLoc 9))] (.Local (scLoc 10)) (some (scBb 4))
           , kind := .Regular })
       , (scBb 4,
           { statements :=
               [ .Assign (.Local (scLoc 9))
                   (.BinOp (.Rel .Eq) (.Load (.Local (scLoc 8))) (.Constant (.Int 32) scI32Ty)) ]
           , terminator := .Intrinsic .Assume [.Load (.Local (scLoc 9))] (.Local (scLoc 10)) (some (scBb 5))
           , kind := .Regular })
       , (scBb 5,
           { statements :=
               [ .StorageDead (scLoc 9)
               , .StorageDead (scLoc 7)
               , .StorageDead (scLoc 6)
               , .StorageDead (scLoc 5)
               , .StorageDead (scLoc 4)
               , .StorageDead (scLoc 3)
               , .StorageDead (scLoc 2)
               , .StorageDead (scLoc 1) ]
           , terminator := .Intrinsic .PrintStdout [.Load (.Local (scLoc 8))] (.Local (scLoc 10)) (some (scBb 6))
           , kind := .Regular })
       , (scBb 6,
           { statements :=
               [ .StorageDead (scLoc 10)
               , .StorageDead (scLoc 8) ]
           , terminator := .Intrinsic .Exit [] (.Local (scLoc 0)) none
           , kind := .Regular }) ]⟩
  , start := scBb 0
  , implicit_writes := false }

def sliceOpsProg : Program :=
  { functions := ⟨[(sliceMainName, sliceMainFn)]⟩
  , start := sliceMainName
  , globals := ⟨[]⟩
  , traits := ⟨[]⟩
  , vtables := ⟨[]⟩ }

def sliceOpsExpectedStdout : String := "32\n"

def sliceOpsTermOk (ti : TerminationInfo) (out err : String) : Prop :=
  match ti with
  | .MachineStop | .MemoryLeak => out = sliceOpsExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

private def sliceOpsTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout sliceOpsExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(⌜True⌝)
  | _ => iprop(⌜False⌝)

private theorem sliceOpsTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ sliceOpsTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜sliceOpsTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold sliceOpsTermPost sliceOpsTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err sliceOpsExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold sliceOpsTermPost sliceOpsTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold sliceOpsTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

private def sliceLocs10 (retPtr p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : scPtr) :
    SpecMap LocalName scPtr :=
  ⟨[ (scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4)
   , (scLoc 5, p5), (scLoc 6, p6), (scLoc 7, p7), (scLoc 8, p8), (scLoc 9, p9), (scLoc 10, p10) ]⟩

private theorem slice_assume_eq_usize_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64))
    (blk : BasicBlock) (argLoc : LocalName) (nextBb : BbName)
    (argPtr p9 p10 : scPtr) (v : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hzero : fr.next_stmt = 0)
    (hlen : blk.statements =
      [.Assign (.Local (scLoc 9)) (.BinOp (.Rel .Eq) (.Load (.Local argLoc)) (.Constant (.Int v) scUsizeTy))])
    (hterm : blk.terminator = .Intrinsic .Assume [.Load (.Local (scLoc 9))] (.Local (scLoc 10)) (some nextBb))
    (hfarg : fr.func.locals.get argLoc = some scUsizeTy)
    (hf9 : fr.func.locals.get (scLoc 9) = some .Bool)
    (hf10 : fr.func.locals.get (scLoc 10) = some unitTy)
    (hlarg : fr.locals.get argLoc = some argPtr)
    (hl9 : fr.locals.get (scLoc 9) = some p9)
    (hl10 : fr.locals.get (scLoc 10) = some p10)
    (hprog : env.prog = sliceOpsProg) :
    place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool ∗
      place_pts X86_64 env (scPlace p10) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int v) scUsizeTy ∗
      (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool -∗
        place_pts X86_64 env (scPlace p10) (.own 1) unitValue unitTy -∗
        place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int v) scUsizeTy -∗
        par_cfg_region_wp env (sliceOpsTermPost (GF := GF) .MemoryLeak) (sliceOpsTermPost (GF := GF)) 0
          (fun _ _ => iprop(⌜False⌝))
          { stack := ([] : SpecList _) ++ [fr.jumpToBlock nextBb], state := .Enabled, unwind_payloads := [] }) ⊢
      par_cfg_region_wp env (sliceOpsTermPost (GF := GF) .MemoryLeak) (sliceOpsTermPost (GF := GF)) 0
        (fun _ _ => iprop(⌜False⌝))
        { stack := ([] : SpecList _) ++ [fr], state := .Enabled, unwind_payloads := [] } := by
  iintro ⟨Hp9, Hp10, Harg, Hcont⟩
  have hbool_wf : Ty.Wf X86_64 env.prog .Bool := by rw [hprog]; decide
  have hbool_ns : Ty.Bool.hasNoSafePtrs = true := by cbv
  have hne : (fr.next_stmt == blk.statements.len) = false := by rw [hzero, hlen]; rfl
  have hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local (scLoc 9)) (.BinOp (.Rel .Eq) (.Load (.Local argLoc)) (.Constant (.Int v) scUsizeTy))) := by
    rw [hzero, hlen]; rfl
  have hu9 := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p9) (.own 1) (.Bool true) .Bool
  ihave Hu9 := hu9 $$ Hp9
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr [] blk (scLoc 9) _ .Bool p9
    (place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int v) scUsizeTy)
    (fun bv => iprop(⌜bv = .Bool true⌝ ∗ place_pts X86_64 env (scPlace argPtr) (.own 1) (.Int v) scUsizeTy))
    hblk hne hstmt hf9 hl9 hbool_wf)
  · apply iwp_evalValue_binOp_rel_int
    iintro Harg'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr], state := .Enabled, unwind_payloads := [] }
      env fr argLoc scUsizeTy argPtr (.own 1) (.Int v)
      (Thread.curFrame_append_singleton _ _ _ _) hfarg hlarg
      (sc_usize_wf env.prog) sc_usize_noSafe)) $$ Harg'
    iintro %r1 ⟨%hr1, Harg'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr], state := .Enabled, unwind_payloads := [] }
      env v scUsizeTy))
    iintro %r2 %hr2
    rcases r2 with ⟨⟨rv, rty⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
    iexists IntType.usizeTy X86_64, v, v
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    have hcmp : compare v v = .eq := by simp
    rw [hcmp]
    dsimp only [GlobalEnv.evalRelOp]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · unfold val_valid; ipureintro; decide
    isplitr; · ipureintro; rfl
    iexact Harg'
  isplitl [Hu9]; · iexact Hu9
  isplitl [Harg]; · iexact Harg
  iintro %bv ⟨Hp9', %hbv, Harg''⟩
  subst hbv
  imodintro
  let fr1 : StackFrame (BasicMem X86_64) := { fr with next_stmt := fr.next_stmt + 1 }
  have hu10 := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p10) (.own 1) unitValue unitTy
  ihave Hu10 := hu10 $$ Hp10
  have heq1 : (fr1.next_stmt == blk.statements.len) = true := by
    simp [fr1, hzero, hlen]; rfl
  iapply (sc_assume_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr1 [] blk (.Load (.Local (scLoc 9))) (scLoc 10) nextBb p10
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    hblk heq1 hterm hf10 hl10)
  · iintro Hp9''
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr1], state := .Enabled, unwind_payloads := [] }
      env fr1 (scLoc 9) .Bool p9 (.own 1) (.Bool true)
      (Thread.curFrame_append_singleton _ _ _ _) hf9 hl9 hbool_wf hbool_ns)) $$ Hp9''
    iintro %r ⟨%hr, Hp9'''⟩
    rcases r with ⟨⟨rv, rty⟩, th1⟩
    injection hr with h1 h2; injection h1 with hrv hrty; subst rv rty h2
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iexact Hp9'''
  isplitl [Hu10]; · iexact Hu10
  isplitl [Hp9']; · iexact Hp9'
  iintro ⟨Hp10', Hp9''⟩
  have hjmp : fr1.jumpToBlock nextBb = fr.jumpToBlock nextBb := rfl
  rw [hjmp]
  imodintro
  ihave H1 := Hcont $$ Hp9'' Hp10' Harg''
  iexact H1

private theorem sliceMain_bb1_to_exit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : scPtr)
    (id1 id2 id3 id4 id5 id6 id7 id8 id9 id10 : AllocId)
    (hprog : env.prog = sliceOpsProg) (hstdout : env.stdout = .Stdout)
    (hp1 : p1.provenance = some (id1, ())) (hp2 : p2.provenance = some (id2, ()))
    (hp3 : p3.provenance = some (id3, ())) (hp4 : p4.provenance = some (id4, ()))
    (hp5 : p5.provenance = some (id5, ())) (hp6 : p6.provenance = some (id6, ()))
    (hp7 : p7.provenance = some (id7, ())) (hp8 : p8.provenance = some (id8, ()))
    (hp9 : p9.provenance = some (id9, ())) (hp10 : p10.provenance = some (id10, ())) :
    alloc_info (T := X86_64) id1 .Stack p1.addr scSz8 scAl4 ∗
    alloc_alive (T := X86_64) id1 .Stack scSz8 (.own 1) ∗
    place_pts X86_64 env (scPlace p1) (.own 1) (.Tuple [.Int 10, .Int 32]) scArr2Ty ∗
    alloc_info (T := X86_64) id2 .Stack p2.addr scSz8 scAl8 ∗
    alloc_alive (T := X86_64) id2 .Stack scSz8 (.own 1) ∗
    place_pts X86_64 env (scPlace p2) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy ∗
    alloc_info (T := X86_64) id3 .Stack p3.addr scSz16 scAl8 ∗
    alloc_alive (T := X86_64) id3 .Stack scSz16 (.own 1) ∗
    place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy ∗
    alloc_info (T := X86_64) id4 .Stack p4.addr scSz8 scAl8 ∗
    alloc_alive (T := X86_64) id4 .Stack scSz8 (.own 1) ∗
    place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy ∗
    alloc_info (T := X86_64) id5 .Stack p5.addr scSz8 scAl8 ∗
    alloc_alive (T := X86_64) id5 .Stack scSz8 (.own 1) ∗
    place_pts X86_64 env (scPlace p5) (.own 1) (.Int 8) scUsizeTy ∗
    alloc_info (T := X86_64) id6 .Stack p6.addr scSz8 scAl8 ∗
    alloc_alive (T := X86_64) id6 .Stack scSz8 (.own 1) ∗
    place_pts X86_64 env (scPlace p6) (.own 1) (.Int 4) scUsizeTy ∗
    alloc_info (T := X86_64) id7 .Stack p7.addr scSz8 scAl8 ∗
    alloc_alive (T := X86_64) id7 .Stack scSz8 (.own 1) ∗
    place_pts X86_64 env (scPlace p7) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy ∗
    alloc_info (T := X86_64) id8 .Stack p8.addr scSz4 scAl4 ∗
    alloc_alive (T := X86_64) id8 .Stack scSz4 (.own 1) ∗
    place_pts X86_64 env (scPlace p8) (.own 1) (.Int 32) scI32Ty ∗
    alloc_info (T := X86_64) id9 .Stack p9.addr scSz1 scAl1 ∗
    alloc_alive (T := X86_64) id9 .Stack scSz1 (.own 1) ∗
    place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool ∗
    alloc_info (T := X86_64) id10 .Stack p10.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := X86_64) id10 .Stack Size.ZERO (.own 1) ∗
    place_pts X86_64 env (scPlace p10) (.own 1) unitValue unitTy ∗
    output_is .Stdout "" ∗
    output_is .Stderr "" ⊢
      par_cfg_region_wp env (sliceOpsTermPost (GF := GF) .MemoryLeak) (sliceOpsTermPost (GF := GF)) 0
        (fun _ _ => iprop(⌜False⌝))
        { stack := ([] : SpecList _) ++
            [{ func := sliceMainFn
             , locals := sliceLocs10 retPtr p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
             , stack_pop_action := .BottomOfStack
             , next_block := scBb 1
             , next_stmt := 0
             , extra := () }]
        , state := .Enabled
        , unwind_payloads := [] } := by
  iintro ⟨#Hinfo1, Hal1, Hp1, #Hinfo2, Hal2, Hp2, #Hinfo3, Hal3, Hp3, #Hinfo4, Hal4, Hp4,
    #Hinfo5, Hal5, Hp5, #Hinfo6, Hal6, Hp6, #Hinfo7, Hal7, Hp7, #Hinfo8, Hal8, Hp8,
    #Hinfo9, Hal9, Hp9, #Hinfo10, Hal10, Hp10, Hout, Herr⟩
  let L := sliceLocs10 retPtr p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  let fr1 : StackFrame (BasicMem X86_64) :=
    { func := sliceMainFn, locals := L, stack_pop_action := .BottomOfStack
    , next_block := scBb 1, next_stmt := 0, extra := () }
  -- `bb1`: check `sz (loc 5) == 8`
  iapply (slice_assume_eq_usize_step env fr1 _ (scLoc 5) (scBb 2) p5 p9 p10 8
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hprog)
  isplitl [Hp9]; · iexact Hp9
  isplitl [Hp10]; · iexact Hp10
  isplitl [Hp5]; · iexact Hp5
  iintro Hp9 Hp10 Hp5
  -- `bb2`: check `al (loc 6) == 4`
  iapply (slice_assume_eq_usize_step env (fr1.jumpToBlock (scBb 2)) _ (scLoc 6) (scBb 3) p6 p9 p10 4
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hprog)
  isplitl [Hp9]; · iexact Hp9
  isplitl [Hp10]; · iexact Hp10
  isplitl [Hp6]; · iexact Hp6
  iintro Hp9 Hp10 Hp6
  -- `bb3`: check `thin (loc 7) == thin (loc 2)` via `iwp_evalValue_binOp_rel_thinPtr`
  let fr3 := (fr1.jumpToBlock (scBb 2)).jumpToBlock (scBb 3)
  have hbool_wf : Ty.Wf X86_64 env.prog .Bool := by rw [hprog]; decide
  have hbool_ns : Ty.Bool.hasNoSafePtrs = true := by cbv
  have hu9_3 := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p9) (.own 1) (.Bool true) .Bool
  ihave Hu9_3 := hu9_3 $$ Hp9
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr3 [] _ (scLoc 9) _ .Bool p9
    iprop(place_pts X86_64 env (scPlace p7) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy ∗
     place_pts X86_64 env (scPlace p2) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy)
    (fun bv => iprop(⌜bv = .Bool true⌝ ∗
      place_pts X86_64 env (scPlace p7) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy ∗
      place_pts X86_64 env (scPlace p2) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy))
    rfl rfl rfl rfl rfl hbool_wf)
  · apply iwp_evalValue_binOp_rel_thinPtr
    iintro ⟨Hp7', Hp2'⟩
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr3], state := .Enabled, unwind_payloads := [] }
      env fr3 (scLoc 7) scRawPtrTy p7 (.own 1) (.Ptr (p1.widen none))
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_rawPtr_wf env.prog) sc_rawPtr_noSafe)) $$ Hp7'
    iintro %r1 ⟨%hr1, Hp7'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr3], state := .Enabled, unwind_payloads := [] }
      env fr3 (scLoc 2) scRawPtrTy p2 (.own 1) (.Ptr (p1.widen none))
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_rawPtr_wf env.prog) sc_rawPtr_noSafe)) $$ Hp2'
    iintro %r2 ⟨%hr2, Hp2'⟩
    rcases r2 with ⟨⟨rv, rty⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
    iexists (.Raw .None), p1, p1
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    have hcmp : compare p1.addr p1.addr = .eq := by simp
    rw [hcmp]
    dsimp only [GlobalEnv.evalRelOp]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · unfold val_valid; ipureintro; decide
    isplitr; · ipureintro; rfl
    isplitl [Hp7']; · iexact Hp7'
    iexact Hp2'
  isplitl [Hu9_3]; · iexact Hu9_3
  isplitl [Hp7 Hp2]
  · isplitl [Hp7]; · iexact Hp7
    iexact Hp2
  iintro %bv ⟨Hp9, %hbv, Hp7, Hp2⟩
  subst hbv
  imodintro
  let fr3_1 : StackFrame (BasicMem X86_64) := { fr3 with next_stmt := fr3.next_stmt + 1 }
  have hu10_3 := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p10) (.own 1) unitValue unitTy
  ihave Hu10_3 := hu10_3 $$ Hp10
  iapply (sc_assume_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr3_1 [] _ (.Load (.Local (scLoc 9))) (scLoc 10) (scBb 4) p10
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    rfl (by simp [fr3_1, fr3, StackFrame.jumpToBlock]; decide) rfl rfl rfl)
  · iintro Hp9'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr3_1], state := .Enabled, unwind_payloads := [] }
      env fr3_1 (scLoc 9) .Bool p9 (.own 1) (.Bool true)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl hbool_wf hbool_ns)) $$ Hp9'
    iintro %r ⟨%hr, Hp9''⟩
    rcases r with ⟨⟨rv, rty⟩, th1⟩
    injection hr with h1 h2; injection h1 with hrv hrty; subst rv rty h2
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iexact Hp9''
  isplitl [Hu10_3]; · iexact Hu10_3
  isplitl [Hp9]; · iexact Hp9
  iintro ⟨Hp10, Hp9⟩
  imodintro
  -- `bb4`: check `elem1 (loc 8) == 32`
  let fr4 := fr3_1.jumpToBlock (scBb 4)
  have hu9_4 := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p9) (.own 1) (.Bool true) .Bool
  ihave Hu9_4 := hu9_4 $$ Hp9
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr4 [] _ (scLoc 9) _ .Bool p9
    (place_pts X86_64 env (scPlace p8) (.own 1) (.Int 32) scI32Ty)
    (fun bv => iprop(⌜bv = .Bool true⌝ ∗ place_pts X86_64 env (scPlace p8) (.own 1) (.Int 32) scI32Ty))
    rfl rfl rfl rfl rfl hbool_wf)
  · apply iwp_evalValue_binOp_rel_int
    iintro Hp8'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr4], state := .Enabled, unwind_payloads := [] }
      env fr4 (scLoc 8) scI32Ty p8 (.own 1) (.Int 32)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_i32_wf env.prog) sc_i32_noSafe)) $$ Hp8'
    iintro %r1 ⟨%hr1, Hp8'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr4], state := .Enabled, unwind_payloads := [] }
      env 32 scI32Ty))
    iintro %r2 %hr2
    rcases r2 with ⟨⟨rv, rty⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
    iexists { signed := .Signed, size := Size.fromBytesConst 4 }, 32, 32
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    rw [show GlobalEnv.evalRelOp .Eq (compare (32 : Int) 32) = (.Bool true, .Bool) from rfl]
    dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · unfold val_valid; ipureintro; decide
    isplitr; · ipureintro; rfl
    iexact Hp8'
  isplitl [Hu9_4]; · iexact Hu9_4
  isplitl [Hp8]; · iexact Hp8
  iintro %bv ⟨Hp9, %hbv, Hp8⟩
  subst hbv
  imodintro
  let fr4_1 : StackFrame (BasicMem X86_64) := { fr4 with next_stmt := fr4.next_stmt + 1 }
  have hu10_4 := place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p10) (.own 1) unitValue unitTy
  ihave Hu10_4 := hu10_4 $$ Hp10
  iapply (sc_assume_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr4_1 [] _ (.Load (.Local (scLoc 9))) (scLoc 10) (scBb 5) p10
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    rfl (by simp [fr4_1, fr4, StackFrame.jumpToBlock]; decide) rfl rfl rfl)
  · iintro Hp9'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr4_1], state := .Enabled, unwind_payloads := [] }
      env fr4_1 (scLoc 9) .Bool p9 (.own 1) (.Bool true)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl hbool_wf hbool_ns)) $$ Hp9'
    iintro %r ⟨%hr, Hp9''⟩
    rcases r with ⟨⟨rv, rty⟩, th1⟩
    injection hr with h1 h2; injection h1 with hrv hrty; subst rv rty h2
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iexact Hp9''
  isplitl [Hu10_4]; · iexact Hu10_4
  isplitl [Hp9]; · iexact Hp9
  iintro ⟨Hp10, Hp9⟩
  imodintro
  -- `bb5`: `StorageDead` 9, 7, 6, 5, 4, 3, 2, 1
  let fr5 : StackFrame (BasicMem X86_64) :=
    { func := sliceMainFn, locals := L, stack_pop_action := .BottomOfStack
    , next_block := scBb 5, next_stmt := 0, extra := () }
  rw [show fr4_1.jumpToBlock (scBb 5) = fr5 from rfl]
  ihave Hu9 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p9) (.own 1) (.Bool true) .Bool) $$ Hp9
  let L_9 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4),
      (scLoc 5, p5), (scLoc 6, p6), (scLoc 7, p7), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5 [] _ (scLoc 9) .Bool scSz1 scAl1 p9 id9 L_9 rfl rfl rfl rfl rfl rfl hp9)
  isplitr; · iexact Hinfo9
  isplitl [Hal9]; · iexact Hal9
  isplitl [Hu9]; · iexact Hu9
  imodintro
  let fr5_1 : StackFrame (BasicMem X86_64) := { fr5 with locals := L_9, next_stmt := 1 }
  rw [show ({ fr5 with locals := L_9, next_stmt := fr5.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_1 from rfl]
  ihave Hu7 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p7) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy) $$ Hp7
  let L_7 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4),
      (scLoc 5, p5), (scLoc 6, p6), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_1 [] _ (scLoc 7) scRawPtrTy scSz8 scAl8 p7 id7 L_7 rfl rfl rfl rfl rfl rfl hp7)
  isplitr; · iexact Hinfo7
  isplitl [Hal7]; · iexact Hal7
  isplitl [Hu7]; · iexact Hu7
  imodintro
  let fr5_2 : StackFrame (BasicMem X86_64) := { fr5_1 with locals := L_7, next_stmt := 2 }
  rw [show ({ fr5_1 with locals := L_7, next_stmt := fr5_1.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_2 from rfl]
  ihave Hu6 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p6) (.own 1) (.Int 4) scUsizeTy) $$ Hp6
  let L_6 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4),
      (scLoc 5, p5), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_2 [] _ (scLoc 6) scUsizeTy scSz8 scAl8 p6 id6 L_6 rfl rfl rfl rfl rfl rfl hp6)
  isplitr; · iexact Hinfo6
  isplitl [Hal6]; · iexact Hal6
  isplitl [Hu6]; · iexact Hu6
  imodintro
  let fr5_3 : StackFrame (BasicMem X86_64) := { fr5_2 with locals := L_6, next_stmt := 3 }
  rw [show ({ fr5_2 with locals := L_6, next_stmt := fr5_2.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_3 from rfl]
  ihave Hu5 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p5) (.own 1) (.Int 8) scUsizeTy) $$ Hp5
  let L_5 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4),
      (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_3 [] _ (scLoc 5) scUsizeTy scSz8 scAl8 p5 id5 L_5 rfl rfl rfl rfl rfl rfl hp5)
  isplitr; · iexact Hinfo5
  isplitl [Hal5]; · iexact Hal5
  isplitl [Hu5]; · iexact Hu5
  imodintro
  let fr5_4 : StackFrame (BasicMem X86_64) := { fr5_3 with locals := L_5, next_stmt := 4 }
  rw [show ({ fr5_3 with locals := L_5, next_stmt := fr5_3.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_4 from rfl]
  ihave Hu4 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p4) (.own 1) (.Int 2) scUsizeTy) $$ Hp4
  let L_4 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_4 [] _ (scLoc 4) scUsizeTy scSz8 scAl8 p4 id4 L_4 rfl rfl rfl rfl rfl rfl hp4)
  isplitr; · iexact Hinfo4
  isplitl [Hal4]; · iexact Hal4
  isplitl [Hu4]; · iexact Hu4
  imodintro
  let fr5_5 : StackFrame (BasicMem X86_64) := { fr5_4 with locals := L_4, next_stmt := 5 }
  rw [show ({ fr5_4 with locals := L_4, next_stmt := fr5_4.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_5 from rfl]
  ihave Hu3 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p3) (.own 1)
    (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy) $$ Hp3
  let L_3 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_5 [] _ (scLoc 3) scSlicePtrTy scSz16 scAl8 p3 id3 L_3 rfl rfl rfl rfl rfl rfl hp3)
  isplitr; · iexact Hinfo3
  isplitl [Hal3]; · iexact Hal3
  isplitl [Hu3]; · iexact Hu3
  imodintro
  let fr5_6 : StackFrame (BasicMem X86_64) := { fr5_5 with locals := L_3, next_stmt := 6 }
  rw [show ({ fr5_5 with locals := L_3, next_stmt := fr5_5.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_6 from rfl]
  ihave Hu2 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p2) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy) $$ Hp2
  let L_2 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_6 [] _ (scLoc 2) scRawPtrTy scSz8 scAl8 p2 id2 L_2 rfl rfl rfl rfl rfl rfl hp2)
  isplitr; · iexact Hinfo2
  isplitl [Hal2]; · iexact Hal2
  isplitl [Hu2]; · iexact Hu2
  imodintro
  let fr5_7 : StackFrame (BasicMem X86_64) := { fr5_6 with locals := L_2, next_stmt := 7 }
  rw [show ({ fr5_6 with locals := L_2, next_stmt := fr5_6.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_7 from rfl]
  ihave Hu1 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p1) (.own 1)
    (.Tuple [.Int 10, .Int 32]) scArr2Ty) $$ Hp1
  let L_1 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 8, p8), (scLoc 10, p10)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_7 [] _ (scLoc 1) scArr2Ty scSz8 scAl4 p1 id1 L_1 rfl rfl rfl rfl rfl rfl hp1)
  isplitr; · iexact Hinfo1
  isplitl [Hal1]; · iexact Hal1
  isplitl [Hu1]; · iexact Hu1
  imodintro
  let fr5_8 : StackFrame (BasicMem X86_64) := { fr5_7 with locals := L_1, next_stmt := 8 }
  rw [show ({ fr5_7 with locals := L_1, next_stmt := fr5_7.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5_8 from rfl]
  -- `bb5` terminator: `PrintStdout (Load 8) -> (Local 10)`
  ihave Hu10_5 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p10) (.own 1) unitValue unitTy) $$ Hp10
  have hstr : "" ++ evalPrintOutput [(.Int 32, scI32Ty)] = sliceOpsExpectedStdout := by rfl
  have hpr := sc_printStdout_i32_step env (sliceOpsTermPost (GF := GF) .MemoryLeak)
    (sliceOpsTermPost (GF := GF)) 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5_8 [] _ (scLoc 8) (scLoc 10) (scBb 6) p8 p10 32 ""
    rfl rfl rfl rfl rfl rfl rfl
  rw [hstdout, hstr] at hpr
  iapply hpr
  isplitl [Hu10_5]; · iexact Hu10_5
  isplitl [Hp8]; · iexact Hp8
  isplitl [Hout]; · iexact Hout
  iintro Hp10 Hp8 Hout
  imodintro
  -- `bb6`: `StorageDead` 10, 8, `Exit`
  let fr6 : StackFrame (BasicMem X86_64) :=
    { func := sliceMainFn, locals := L_1, stack_pop_action := .BottomOfStack
    , next_block := scBb 6, next_stmt := 0, extra := () }
  rw [show fr5_8.jumpToBlock (scBb 6) = fr6 from rfl]
  ihave Hu10_6 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p10) (.own 1) unitValue unitTy) $$ Hp10
  let L_10 : SpecMap LocalName scPtr := ⟨[(scLoc 0, retPtr), (scLoc 8, p8)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr6 [] _ (scLoc 10) unitTy Size.ZERO Align.ONE p10 id10 L_10 rfl rfl rfl rfl rfl rfl hp10)
  isplitr; · iexact Hinfo10
  isplitl [Hal10]; · iexact Hal10
  isplitl [Hu10_6]; · iexact Hu10_6
  imodintro
  let fr6_1 : StackFrame (BasicMem X86_64) := { fr6 with locals := L_10, next_stmt := 1 }
  rw [show ({ fr6 with locals := L_10, next_stmt := fr6.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr6_1 from rfl]
  ihave Hu8 := (place_pts_to_uninit (T := X86_64) (GF := GF) env (scPlace p8) (.own 1) (.Int 32) scI32Ty) $$ Hp8
  let L_8 : SpecMap LocalName scPtr := ⟨[(scLoc 0, retPtr)]⟩
  iapply (sc_storageDead_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr6_1 [] _ (scLoc 8) scI32Ty scSz4 scAl4 p8 id8 L_8 rfl rfl rfl rfl rfl rfl hp8)
  isplitr; · iexact Hinfo8
  isplitl [Hal8]; · iexact Hal8
  isplitl [Hu8]; · iexact Hu8
  imodintro
  let fr6_2 : StackFrame (BasicMem X86_64) := { fr6_1 with locals := L_8, next_stmt := 2 }
  rw [show ({ fr6_1 with locals := L_8, next_stmt := fr6_1.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr6_2 from rfl]
  iapply (sc_exit_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr6_2 [] _ (scLoc 0) none retPtr rfl rfl rfl rfl rfl)
  unfold sliceOpsTermPost
  isplit
  · isplitl [Hout]; · iexact Hout
    iexact Herr
  · isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem sliceMain_bb0_to_exit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : scPtr)
    (hprog : env.prog = sliceOpsProg) (hstdout : env.stdout = .Stdout) :
    place_pts X86_64 env (scPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (sliceOpsTermPost (GF := GF) .MemoryLeak))
        (sliceOpsTermPost (GF := GF)) 0
        { stack :=
            [{ func := sliceMainFn
             , locals := SpecMap.empty.insertOnly (scLoc 0) retPtr
             , stack_pop_action := .BottomOfStack
             , next_block := scBb 0
             , next_stmt := 0
             , extra := () }]
        , state := .Enabled
        , unwind_payloads := [] } := by
  iintro ⟨Hret_pts, Hout, Herr⟩
  let L0 : SpecMap LocalName scPtr := ⟨[(scLoc 0, retPtr)]⟩
  let fr0 : StackFrame (BasicMem X86_64) :=
    { func := sliceMainFn, locals := L0, stack_pop_action := .BottomOfStack
    , next_block := scBb 0, next_stmt := 0, extra := () }
  iapply (par_cfg_region_wp_adequacy (env := env) (LeakPost := sliceOpsTermPost .MemoryLeak)
    (TermPost := sliceOpsTermPost) (tid := 0) (exits := fun _ _ => iprop(⌜False⌝)))
  isplitl [Hret_pts Hout Herr]
  rotate_left
  · iintro %_ %_ %_ %h; cases h
  have hth0_eq :
      ({ stack :=
          [{ func := sliceMainFn
           , locals := SpecMap.empty.insertOnly (scLoc 0) retPtr
           , stack_pop_action := .BottomOfStack
           , next_block := scBb 0
           , next_stmt := 0
           , extra := () }]
       , state := .Enabled
       , unwind_payloads := [] } : Thread (BasicMem X86_64)) =
      { stack := ([] : SpecList _) ++ [fr0], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hth0_eq]
  -- `bb0`, stmt 0: `StorageLive 1` (`scArr2Ty`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr0 [] _ (scLoc 1) scArr2Ty scSz8 scAl4 L0 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id1 %addr1 ⟨%hpos1, %hal1, %hinb1⟩ #Hinfo1 Hal1 Hu1
  imodintro
  have hhinb1 : SpecInt.inBounds addr1 .Unsigned (Target.ptrSize X86_64) = true :=
    sc_inbounds_of_add (by decide) hpos1 hinb1
  have hhinb1_4 : SpecInt.inBounds (addr1 + 4) .Unsigned (Target.ptrSize X86_64) = true :=
    sc_inbounds_add_le hpos1 (by decide) (by decide) hinb1
  let p1 : scPtr := { addr := addr1, provenance := some (id1, ()) }
  let L1 : SpecMap LocalName scPtr := ⟨[(scLoc 0, retPtr), (scLoc 1, p1)]⟩
  let fr1 : StackFrame (BasicMem X86_64) := { fr0 with locals := L1, next_stmt := 1 }
  have hfr1 : ({ fr0 with locals := L0.insertOnly (scLoc 1) { addr := addr1, provenance := some (id1, ()) }, next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr1 := rfl
  rw [hfr1]
  -- `bb0`, stmt 1: `Assign 1 (Tuple [10, 32])`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr1 [] _ (scLoc 1) _ scArr2Ty p1 emp
    (fun v => iprop(⌜v = .Tuple [.Int 10, .Int 32]⌝))
    rfl rfl rfl rfl rfl (sc_arr2_wf env.prog))
  · apply iwp_evalValue_tuple
    apply iwp_evalValueList_cons
    iintro _
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr1], state := .Enabled, unwind_payloads := [] }
      env 10 scI32Ty))
    iintro %r1 %hr1
    rcases r1 with ⟨⟨v1, ty1⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hv1 hty1; subst v1 ty1 h2
    apply iwp_evalValueList_cons
    iintro _
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr1], state := .Enabled, unwind_payloads := [] }
      env 32 scI32Ty))
    iintro %r2 %hr2
    rcases r2 with ⟨⟨v2, ty2⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hv2 hty2; subst v2 ty2 h2'
    iapply (sc_iwp_wand_emp (iwp_evalValueList_nil
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr1], state := .Enabled, unwind_payloads := [] } env))
    iintro %r3 %hr3
    rcases r3 with ⟨vs3, th3⟩
    injection hr3 with hvs3 hth3; subst vs3 th3; dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply (sc_valValid_arr2 env 10 32 (by decide) (by decide)); itrivial
    · ipureintro; rfl
  isplitl [Hu1]; · iexact Hu1
  isplitr; · itrivial
  iintro %v1 ⟨Hp1, %hv1⟩
  subst hv1
  imodintro
  let fr2 : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := 2 }
  rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr2 from rfl]
  -- `bb0`, stmt 2: `StorageLive 2` (`scRawPtrTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr2 [] _ (scLoc 2) scRawPtrTy scSz8 scAl8 L1 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id2 %addr2 ⟨%hpos2, %hal2, %hinb2⟩ #Hinfo2 Hal2 Hu2
  imodintro
  let p2 : scPtr := { addr := addr2, provenance := some (id2, ()) }
  let L2 : SpecMap LocalName scPtr := ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2)]⟩
  let fr3 : StackFrame (BasicMem X86_64) := { fr2 with locals := L2, next_stmt := 3 }
  have hfr3 : ({ fr2 with locals := L1.insertOnly (scLoc 2) { addr := addr2, provenance := some (id2, ()) }, next_stmt := fr2.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr3 := rfl
  rw [hfr3]
  -- `bb0`, stmt 3: `Assign 2 (AddrOf (Local 1) (Raw None))`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr3 [] _ (scLoc 2) _ scRawPtrTy p2 emp
    (fun v => iprop(⌜v = .Ptr (p1.widen none)⌝))
    rfl rfl rfl rfl rfl (sc_rawPtr_wf env.prog))
  · apply iwp_evalValue_addrOf
    iintro _
    iapply (sc_iwp_wand_emp (iwp_evalPlace_local
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr3], state := .Enabled, unwind_payloads := [] }
      env (scLoc 1) fr3 scArr2Ty p1 (Thread.curFrame_append_singleton _ _ _ _) rfl rfl))
    iintro %rp %hrp
    rcases rp with ⟨⟨rpl, rty⟩, th1⟩
    injection hrp with h1 h2; injection h1 with hrpl hrty; subst rpl rty h2
    iexists [], fr3, iprop(emp)
    isplitr
    · ipureintro; refine ⟨rfl, ?_⟩
      exact iwp_checkPtrDerefLang_nonSafe
        (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0)
        NoErrPost (LeakPost := sliceOpsTermPost .MemoryLeak) env (p1.widen none) (.Raw .None) rfl
    isplitr
    · unfold ptr_valid
      isplitr; · ipureintro; exact hhinb1
      isplitr; · ipureintro; exact trivial
      dsimp only [PtrType.safePointee]; itrivial
    isplitr; · itrivial
    iintro ⟨_, _⟩
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · unfold val_valid ptr_valid
      isplitr; · ipureintro; exact hhinb1
      isplitr; · ipureintro; exact trivial
      dsimp only [PtrType.safePointee]; itrivial
    · ipureintro; rfl
  isplitl [Hu2]; · iexact Hu2
  isplitr; · itrivial
  iintro %v2 ⟨Hp2, %hv2⟩
  subst hv2
  imodintro
  let fr4 : StackFrame (BasicMem X86_64) := { fr3 with next_stmt := 4 }
  rw [show ({ fr3 with next_stmt := fr3.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr4 from rfl]
  -- `bb0`, stmt 4: `StorageLive 3` (`scSlicePtrTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr4 [] _ (scLoc 3) scSlicePtrTy scSz16 scAl8 L2 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id3 %addr3 ⟨%hpos3, %hal3, %hinb3⟩ #Hinfo3 Hal3 Hu3
  imodintro
  let p3 : scPtr := { addr := addr3, provenance := some (id3, ()) }
  let L3 : SpecMap LocalName scPtr := ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3)]⟩
  let fr5 : StackFrame (BasicMem X86_64) := { fr4 with locals := L3, next_stmt := 5 }
  have hfr5 : ({ fr4 with locals := L2.insertOnly (scLoc 3) { addr := addr3, provenance := some (id3, ()) }, next_stmt := fr4.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr5 := rfl
  rw [hfr5]
  -- `bb0`, stmt 5: `Assign 3 (ConstructWidePointer (Load 2) 2)`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr5 [] _ (scLoc 3) _ scSlicePtrTy p3
    (place_pts X86_64 env (scPlace p2) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy)
    (fun v => iprop(⌜v = .Ptr (p1.widen (some (.ElementCount 2)))⌝ ∗
      place_pts X86_64 env (scPlace p2) (.own 1) (.Ptr (p1.widen none)) scRawPtrTy))
    rfl rfl rfl rfl rfl (sc_slicePtr_wf env.prog))
  · apply iwp_evalValue_constructWidePointer_slice_raw (hmk := rfl) (hsafe := rfl)
    iintro Hp2'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr5], state := .Enabled, unwind_payloads := [] }
      env fr5 (scLoc 2) scRawPtrTy p2 (.own 1) (.Ptr (p1.widen none))
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_rawPtr_wf env.prog) sc_rawPtr_noSafe)) $$ Hp2'
    iintro %r1 ⟨%hr1, Hp2'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr5], state := .Enabled, unwind_payloads := [] }
      env 2 scUsizeTy))
    iintro %r2 %hr2
    rcases r2 with ⟨⟨rv, rty⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
    iexists p1, 2
    isplitr; · ipureintro; exact ⟨rfl, rfl, hhinb1, by decide⟩
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply (sc_valValid_slicePtr env p1 2 hhinb1 (by decide)); itrivial
    isplitr; · ipureintro; rfl
    iexact Hp2'
  isplitl [Hu3]; · iexact Hu3
  isplitl [Hp2]; · iexact Hp2
  iintro %v3 ⟨Hp3, %hv3, Hp2⟩
  subst hv3
  imodintro
  let fr6 : StackFrame (BasicMem X86_64) := { fr5 with next_stmt := 6 }
  rw [show ({ fr5 with next_stmt := fr5.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr6 from rfl]
  -- `bb0`, stmt 6: `StorageLive 4` (`scUsizeTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr6 [] _ (scLoc 4) scUsizeTy scSz8 scAl8 L3 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id4 %addr4 ⟨%hpos4, %hal4, %hinb4⟩ #Hinfo4 Hal4 Hu4
  imodintro
  let p4 : scPtr := { addr := addr4, provenance := some (id4, ()) }
  let L4 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4)]⟩
  let fr7 : StackFrame (BasicMem X86_64) := { fr6 with locals := L4, next_stmt := 7 }
  have hfr7 : ({ fr6 with locals := L3.insertOnly (scLoc 4) { addr := addr4, provenance := some (id4, ()) }, next_stmt := fr6.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr7 := rfl
  rw [hfr7]
  -- `bb0`, stmt 7: `Assign 4 (GetMetadata (Load 3))`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr7 [] _ (scLoc 4) _ scUsizeTy p4
    (place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy)
    (fun v => iprop(⌜v = .Int 2⌝ ∗
      place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy))
    rfl rfl rfl rfl rfl (sc_usize_wf env.prog))
  · apply iwp_evalValue_unOp_getMetadata
    iintro Hp3'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr7], state := .Enabled, unwind_payloads := [] }
      env fr7 (scLoc 3) scSlicePtrTy p3 (.own 1) (.Ptr (p1.widen (some (.ElementCount 2))))
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_slicePtr_wf env.prog) sc_slicePtr_noSafe)) $$ Hp3'
    iintro %r1 ⟨%hr1, Hp3'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iexists (p1.widen (some (.ElementCount 2))), (.Raw .ElementCount), 2
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by decide⟩
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · iapply (sc_valValid_usize env 2 (by decide)); itrivial
    isplitr; · ipureintro; rfl
    iexact Hp3'
  isplitl [Hu4]; · iexact Hu4
  isplitl [Hp3]; · iexact Hp3
  iintro %v4 ⟨Hp4, %hv4, Hp3⟩
  subst hv4
  imodintro
  let fr8 : StackFrame (BasicMem X86_64) := { fr7 with next_stmt := 8 }
  rw [show ({ fr7 with next_stmt := fr7.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr8 from rfl]
  -- `bb0`, stmt 8: `StorageLive 5` (`scUsizeTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr8 [] _ (scLoc 5) scUsizeTy scSz8 scAl8 L4 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id5 %addr5 ⟨%hpos5, %hal5, %hinb5⟩ #Hinfo5 Hal5 Hu5
  imodintro
  let p5 : scPtr := { addr := addr5, provenance := some (id5, ()) }
  let L5 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3), (scLoc 4, p4), (scLoc 5, p5)]⟩
  let fr9 : StackFrame (BasicMem X86_64) := { fr8 with locals := L5, next_stmt := 9 }
  have hfr9 : ({ fr8 with locals := L4.insertOnly (scLoc 5) { addr := addr5, provenance := some (id5, ()) }, next_stmt := fr8.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr9 := rfl
  rw [hfr9]
  -- `bb0`, stmt 9: `Assign 5 (ComputeSize (Slice i32) (Load 4))`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr9 [] _ (scLoc 5) _ scUsizeTy p5
    (place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy)
    (fun v => iprop(⌜v = .Int 8⌝ ∗ place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy))
    rfl rfl rfl rfl rfl (sc_usize_wf env.prog))
  · apply iwp_evalValue_unOp_computeSize_slice
    iintro Hp4'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr9], state := .Enabled, unwind_payloads := [] }
      env fr9 (scLoc 4) scUsizeTy p4 (.own 1) (.Int 2)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_usize_wf env.prog) sc_usize_noSafe)) $$ Hp4'
    iintro %r1 ⟨%hr1, Hp4'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iexists 2, scSz4, scAl4
    isplitr; · ipureintro; exact ⟨rfl, by decide, rfl⟩
    rw [show scSz4.bytes * 2 = 8 from rfl]
    dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · iapply (sc_valValid_usize env 8 (by decide)); itrivial
    isplitr; · ipureintro; rfl
    iexact Hp4'
  isplitl [Hu5]; · iexact Hu5
  isplitl [Hp4]; · iexact Hp4
  iintro %v5 ⟨Hp5, %hv5, Hp4⟩
  subst hv5
  imodintro
  let fr10 : StackFrame (BasicMem X86_64) := { fr9 with next_stmt := 10 }
  rw [show ({ fr9 with next_stmt := fr9.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr10 from rfl]
  -- `bb0`, stmt 10: `StorageLive 6` (`scUsizeTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr10 [] _ (scLoc 6) scUsizeTy scSz8 scAl8 L5 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id6 %addr6 ⟨%hpos6, %hal6, %hinb6⟩ #Hinfo6 Hal6 Hu6
  imodintro
  let p6 : scPtr := { addr := addr6, provenance := some (id6, ()) }
  let L6 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3),
      (scLoc 4, p4), (scLoc 5, p5), (scLoc 6, p6)]⟩
  let fr11 : StackFrame (BasicMem X86_64) := { fr10 with locals := L6, next_stmt := 11 }
  have hfr11 : ({ fr10 with locals := L5.insertOnly (scLoc 6) { addr := addr6, provenance := some (id6, ()) }, next_stmt := fr10.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr11 := rfl
  rw [hfr11]
  -- `bb0`, stmt 11: `Assign 6 (ComputeAlign (Slice i32) (Load 4))`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr11 [] _ (scLoc 6) _ scUsizeTy p6
    (place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy)
    (fun v => iprop(⌜v = .Int 4⌝ ∗ place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy))
    rfl rfl rfl rfl rfl (sc_usize_wf env.prog))
  · apply iwp_evalValue_unOp_computeAlign_slice
    iintro Hp4'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr11], state := .Enabled, unwind_payloads := [] }
      env fr11 (scLoc 4) scUsizeTy p4 (.own 1) (.Int 2)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_usize_wf env.prog) sc_usize_noSafe)) $$ Hp4'
    iintro %r1 ⟨%hr1, Hp4'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iexists 2, scSz4, scAl4
    isplitr; · ipureintro; exact ⟨rfl, by decide, rfl⟩
    rw [show scAl4.bytes = 4 from rfl]
    dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · iapply (sc_valValid_usize env 4 (by decide)); itrivial
    isplitr; · ipureintro; rfl
    iexact Hp4'
  isplitl [Hu6]; · iexact Hu6
  isplitl [Hp4]; · iexact Hp4
  iintro %v6 ⟨Hp6, %hv6, Hp4⟩
  subst hv6
  imodintro
  let fr12 : StackFrame (BasicMem X86_64) := { fr11 with next_stmt := 12 }
  rw [show ({ fr11 with next_stmt := fr11.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr12 from rfl]
  -- `bb0`, stmt 12: `StorageLive 7` (`scRawPtrTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr12 [] _ (scLoc 7) scRawPtrTy scSz8 scAl8 L6 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id7 %addr7 ⟨%hpos7, %hal7, %hinb7⟩ #Hinfo7 Hal7 Hu7
  imodintro
  let p7 : scPtr := { addr := addr7, provenance := some (id7, ()) }
  let L7 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3),
      (scLoc 4, p4), (scLoc 5, p5), (scLoc 6, p6), (scLoc 7, p7)]⟩
  let fr13 : StackFrame (BasicMem X86_64) := { fr12 with locals := L7, next_stmt := 13 }
  have hfr13 : ({ fr12 with locals := L6.insertOnly (scLoc 7) { addr := addr7, provenance := some (id7, ()) }, next_stmt := fr12.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr13 := rfl
  rw [hfr13]
  -- `bb0`, stmt 13: `Assign 7 (GetThinPointer (Load 3))`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr13 [] _ (scLoc 7) _ scRawPtrTy p7
    (place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy)
    (fun v => iprop(⌜v = .Ptr (p1.widen none)⌝ ∗
      place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy))
    rfl rfl rfl rfl rfl (sc_rawPtr_wf env.prog))
  · apply iwp_evalValue_unOp_getThinPointer
    iintro Hp3'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr13], state := .Enabled, unwind_payloads := [] }
      env fr13 (scLoc 3) scSlicePtrTy p3 (.own 1) (.Ptr (p1.widen (some (.ElementCount 2))))
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_slicePtr_wf env.prog) sc_slicePtr_noSafe)) $$ Hp3'
    iintro %r1 ⟨%hr1, Hp3'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iexists (p1.widen (some (.ElementCount 2))), (.Raw .ElementCount)
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    rw [show ({ p1.widen (some (.ElementCount 2)) with metadata := none } : Pointer (BasicProvenance Unit)) =
      p1.widen none from rfl]
    dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · iapply (sc_valValid_rawPtr env p1 hhinb1); itrivial
    isplitr; · ipureintro; rfl
    iexact Hp3'
  isplitl [Hu7]; · iexact Hu7
  isplitl [Hp3]; · iexact Hp3
  iintro %v7 ⟨Hp7, %hv7, Hp3⟩
  subst hv7
  imodintro
  let fr14 : StackFrame (BasicMem X86_64) := { fr13 with next_stmt := 14 }
  rw [show ({ fr13 with next_stmt := fr13.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr14 from rfl]
  -- `bb0`, stmt 14: `StorageLive 8` (`scI32Ty`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr14 [] _ (scLoc 8) scI32Ty scSz4 scAl4 L7 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id8 %addr8 ⟨%hpos8, %hal8, %hinb8⟩ #Hinfo8 Hal8 Hu8
  imodintro
  let p8 : scPtr := { addr := addr8, provenance := some (id8, ()) }
  let L8 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3),
      (scLoc 4, p4), (scLoc 5, p5), (scLoc 6, p6), (scLoc 7, p7), (scLoc 8, p8)]⟩
  let fr15 : StackFrame (BasicMem X86_64) := { fr14 with locals := L8, next_stmt := 15 }
  have hfr15 : ({ fr14 with locals := L7.insertOnly (scLoc 8) { addr := addr8, provenance := some (id8, ()) }, next_stmt := fr14.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr15 := rfl
  rw [hfr15]
  -- `bb0`, stmt 15: `Assign 8 (Load (Index (Deref (Load 3) (Slice i32)) 1))`
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr15 [] _ (scLoc 8) _ scI32Ty p8
    iprop(alloc_info (T := X86_64) id1 .Stack addr1 scSz8 scAl4 ∗
      place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy ∗
      place_pts X86_64 env (scPlace p1) (.own 1) (.Tuple [.Int 10, .Int 32]) scArr2Ty ∗
      alloc_alive (T := X86_64) id1 .Stack scSz8 (.own 1))
    (fun v => iprop(⌜v = .Int 32⌝ ∗
      place_pts X86_64 env (scPlace p3) (.own 1) (.Ptr (p1.widen (some (.ElementCount 2)))) scSlicePtrTy ∗
      place_pts X86_64 env (scPlace p1) (.own 1) (.Tuple [.Int 10, .Int 32]) scArr2Ty ∗
      alloc_alive (T := X86_64) id1 .Stack scSz8 (.own 1)))
    rfl rfl rfl rfl rfl (sc_i32_wf env.prog))
  · apply iwp_evalValue_load_noSafePtrs
    apply iwp_evalPlace_index_slice
    apply iwp_evalPlace_deref_raw
    iintro ⟨#Hinfo1', Hp3', Hp1', Hal1'⟩
    ihave Hsl1 := slice_pts_of_array X86_64 env (scPlace p1) (.own 1) [.Int 10, .Int 32] scI32Ty 2
      (sc_arr2_wf env.prog) $$ Hp1'
    icases (slice_pts_elem_acc_read X86_64 env
      { scPlace p1 with ptr := (scPlace p1).ptr.thin_pointer.widen (some (.ElementCount 2)) } (.own 1)
      [.Int 10, .Int 32] scI32Ty scSz4 scAl4 1 (.Int 32) (sc_i32_wf env.prog) rfl rfl) $$ Hsl1 with
      ⟨Helem1, Hclose_sl⟩
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr15], state := .Enabled, unwind_payloads := [] }
      env fr15 (scLoc 3) scSlicePtrTy p3 (.own 1) (.Ptr (p1.widen (some (.ElementCount 2))))
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_slicePtr_wf env.prog) sc_slicePtr_noSafe)) $$ Hp3'
    iintro %r1 ⟨%hr1, Hp3'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iexists (p1.widen (some (.ElementCount 2))), (.Raw .ElementCount), (.Slice scSz4 scAl4), scAl4
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr15], state := .Enabled, unwind_payloads := [] }
      env 1 scUsizeTy))
    iintro %r2 %hr2
    rcases r2 with ⟨⟨rv, rty⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
    iexists scI32Ty, 2, 1, scSz4, scAl4, (.own 1)
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, by decide, by decide, rfl, by decide, hhinb1_4⟩
    isplitl [Hal1']
    · unfold ptr_inbounds_alive
      simp only [show ¬ (scSz4.bytes * 1 = 0) from by decide,
        show scSz4.bytes * 1 > 0 from by decide, ↓reduceIte]
      iexists id1, .Stack, addr1, scSz8, scAl4
      isplitr
      · ipureintro
        simp [ThinPointer.widen, p1]
        decide
      isplitr; · iexact Hinfo1'
      iexact Hal1'
    iintro Hinb'
    dsimp only
    have h_al1 : scAl4.isAligned (p1.widen (some (.ElementCount 2))).thin_pointer.addr = true := hal1
    rw [h_al1]
    let p_idx : scPtr :=
      ⟨(p1.widen (some (.ElementCount 2))).thin_pointer.addr + scSz4.bytes * 1,
       (p1.widen (some (.ElementCount 2))).thin_pointer.provenance⟩
    have hidx_eq : (⟨p_idx.widen none, true⟩ : Place (BasicProvenance Unit)) =
        placeOffset { scPlace p1 with ptr := (scPlace p1).ptr.thin_pointer.widen (some (.ElementCount 2)) }
          ⟨1 * scSz4.raw⟩ := by
      simp [p_idx, placeOffset, p1, ThinPointer.widen, scSz4, Size.fromBytesConst]
    rw [hidx_eq]
    iexists (.own 1), (.Int 32)
    isplitr; · ipureintro; exact ⟨sc_i32_wf env.prog, sc_i32_noSafe⟩
    isplitl [Helem1]; · iexact Helem1
    iintro Helem1'
    ihave Hsl1' := Hclose_sl $$ Helem1'
    ihave Hp1'' := (slice_pts_iff_array X86_64 env (scPlace p1) (.own 1) [.Int 10, .Int 32] scI32Ty 2
      (sc_arr2_wf env.prog)).mpr $$ Hsl1'
    have Hal1'' : ⊢@{IProp GF} alloc_info (T := X86_64) id1 .Stack addr1 scSz8 scAl4 -∗
        ptr_inbounds_alive X86_64 (p1.widen (some (.ElementCount 2))).thin_pointer (scSz4.bytes * 1) (.own 1) -∗
        alloc_alive (T := X86_64) id1 .Stack scSz8 (.own 1) := by
      unfold ptr_inbounds_alive
      simp only [show ¬ (scSz4.bytes * 1 = 0) from by decide,
        show scSz4.bytes * 1 > 0 from by decide, ↓reduceIte]
      iintro #Hia ⟨%id', %k', %ba', %sz', %al', ⟨%hpr, _, _⟩, #Hia', Hal'⟩
      have hid' : id' = id1 := (Prod.mk.inj (Option.some.inj hpr)).1.symm
      subst id'
      ihave ⟨%hk, _, %hsz, _⟩ := alloc_info_agree id1 .Stack k' addr1 ba' scSz8 sz' scAl4 al' $$ Hia Hia'
      subst k' sz'
      iexact Hal'
    ihave Hal1''' := Hal1'' $$ Hinfo1' Hinb'
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · iapply (sc_valValid_i32 env 32 (by decide)); itrivial
    isplitr; · ipureintro; rfl
    isplitl [Hp3']; · iexact Hp3'
    isplitl [Hp1'']; · iexact Hp1''
    iexact Hal1'''
  isplitl [Hu8]; · iexact Hu8
  isplitl [Hp3 Hp1 Hal1]
  · isplitr; · iexact Hinfo1
    isplitl [Hp3]; · iexact Hp3
    isplitl [Hp1]; · iexact Hp1
    iexact Hal1
  iintro %v8 ⟨Hp8, %hv8, Hp3, Hp1, Hal1⟩
  subst hv8
  imodintro
  let fr16 : StackFrame (BasicMem X86_64) := { fr15 with next_stmt := 16 }
  rw [show ({ fr15 with next_stmt := fr15.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr16 from rfl]
  -- `bb0`, stmt 16: `StorageLive 9` (`.Bool`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr16 [] _ (scLoc 9) .Bool scSz1 scAl1 L8 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id9 %addr9 ⟨%hpos9, %hal9, %hinb9⟩ #Hinfo9 Hal9 Hu9
  imodintro
  let p9 : scPtr := { addr := addr9, provenance := some (id9, ()) }
  let L9 : SpecMap LocalName scPtr :=
    ⟨[(scLoc 0, retPtr), (scLoc 1, p1), (scLoc 2, p2), (scLoc 3, p3),
      (scLoc 4, p4), (scLoc 5, p5), (scLoc 6, p6), (scLoc 7, p7), (scLoc 8, p8), (scLoc 9, p9)]⟩
  let fr17 : StackFrame (BasicMem X86_64) := { fr16 with locals := L9, next_stmt := 17 }
  have hfr17 : ({ fr16 with locals := L8.insertOnly (scLoc 9) { addr := addr9, provenance := some (id9, ()) }, next_stmt := fr16.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr17 := rfl
  rw [hfr17]
  -- `bb0`, stmt 17: `Assign 9 (Eq (Load 4) 2)`
  have hbool_wf : Ty.Wf X86_64 env.prog .Bool := by rw [hprog]; decide
  have hbool_ns : Ty.Bool.hasNoSafePtrs = true := by cbv
  iapply (sc_assign_local_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr17 [] _ (scLoc 9) _ .Bool p9
    (place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy)
    (fun bv => iprop(⌜bv = .Bool true⌝ ∗ place_pts X86_64 env (scPlace p4) (.own 1) (.Int 2) scUsizeTy))
    rfl rfl rfl rfl rfl hbool_wf)
  · apply iwp_evalValue_binOp_rel_int
    iintro Hp4'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr17], state := .Enabled, unwind_payloads := [] }
      env fr17 (scLoc 4) scUsizeTy p4 (.own 1) (.Int 2)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl
      (sc_usize_wf env.prog) sc_usize_noSafe)) $$ Hp4'
    iintro %r1 ⟨%hr1, Hp4'⟩
    rcases r1 with ⟨⟨lv, lty⟩, th1⟩
    injection hr1 with h1 h2; injection h1 with hlv hlty; subst lv lty h2
    iapply (sc_iwp_wand_emp (iwp_evalValue_constant_int
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr17], state := .Enabled, unwind_payloads := [] }
      env 2 scUsizeTy))
    iintro %r2 %hr2
    rcases r2 with ⟨⟨rv, rty⟩, th2⟩
    injection hr2 with h1' h2'; injection h1' with hrv hrty; subst rv rty h2'
    iexists IntType.usizeTy X86_64, 2, 2
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    rw [show GlobalEnv.evalRelOp .Eq (compare (2 : Int) 2) = (.Bool true, .Bool) from rfl]
    dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · unfold val_valid; ipureintro; decide
    isplitr; · ipureintro; rfl
    iexact Hp4'
  isplitl [Hu9]; · iexact Hu9
  isplitl [Hp4]; · iexact Hp4
  iintro %bv ⟨Hp9, %hbv, Hp4⟩
  subst hbv
  imodintro
  let fr18 : StackFrame (BasicMem X86_64) := { fr17 with next_stmt := 18 }
  rw [show ({ fr17 with next_stmt := fr17.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr18 from rfl]
  -- `bb0`, stmt 18: `StorageLive 10` (`unitTy`)
  iapply (sc_storageLive_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr18 [] _ (scLoc 10) unitTy Size.ZERO Align.ONE L9 rfl rfl rfl rfl rfl rfl (by decide))
  iintro %id10 %addr10 ⟨%hpos10, %hal10, %hinb10⟩ #Hinfo10 Hal10 Hu10
  imodintro
  let p10 : scPtr := { addr := addr10, provenance := some (id10, ()) }
  let L10 := sliceLocs10 retPtr p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  let fr19 : StackFrame (BasicMem X86_64) := { fr18 with locals := L10, next_stmt := 19 }
  have hfr19 : ({ fr18 with locals := L9.insertOnly (scLoc 10) { addr := addr10, provenance := some (id10, ()) }, next_stmt := fr18.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr19 := rfl
  rw [hfr19]
  -- `bb0`, terminator: `Assume (Load 9) -> (Local 10) (some bb1)`
  iapply (sc_assume_step env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0 (fun _ _ => iprop(⌜False⌝))
    [] fr19 [] _ (.Load (.Local (scLoc 9))) (scLoc 10) (scBb 1) p10
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    (place_pts X86_64 env (scPlace p9) (.own 1) (.Bool true) .Bool)
    rfl rfl rfl rfl rfl)
  · iintro Hp9'
    iapply (sc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs
      (parConcHandler X86_64 env (sliceOpsTermPost .MemoryLeak) sliceOpsTermPost 0) NoErrPost
      (LeakPost := sliceOpsTermPost .MemoryLeak)
      { stack := ([] : SpecList _) ++ [fr19], state := .Enabled, unwind_payloads := [] }
      env fr19 (scLoc 9) .Bool p9 (.own 1) (.Bool true)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl hbool_wf hbool_ns)) $$ Hp9'
    iintro %r ⟨%hr, Hp9''⟩
    rcases r with ⟨⟨rv, rty⟩, th1⟩
    injection hr with h1 h2; injection h1 with hrv hrty; subst rv rty h2
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iexact Hp9''
  isplitl [Hu10]; · iexact Hu10
  isplitl [Hp9]; · iexact Hp9
  iintro ⟨Hp10, Hp9⟩
  imodintro
  rw [show fr19.jumpToBlock (scBb 1) =
    { func := sliceMainFn, locals := L10, stack_pop_action := .BottomOfStack
    , next_block := scBb 1, next_stmt := 0, extra := () } from rfl]
  iapply (sliceMain_bb1_to_exit env retPtr p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    id1 id2 id3 id4 id5 id6 id7 id8 id9 id10 hprog hstdout rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  isplitr; · iexact Hinfo1
  isplitl [Hal1]; · iexact Hal1
  isplitl [Hp1]; · iexact Hp1
  isplitr; · iexact Hinfo2
  isplitl [Hal2]; · iexact Hal2
  isplitl [Hp2]; · iexact Hp2
  isplitr; · iexact Hinfo3
  isplitl [Hal3]; · iexact Hal3
  isplitl [Hp3]; · iexact Hp3
  isplitr; · iexact Hinfo4
  isplitl [Hal4]; · iexact Hal4
  isplitl [Hp4]; · iexact Hp4
  isplitr; · iexact Hinfo5
  isplitl [Hal5]; · iexact Hal5
  isplitl [Hp5]; · iexact Hp5
  isplitr; · iexact Hinfo6
  isplitl [Hal6]; · iexact Hal6
  isplitl [Hp6]; · iexact Hp6
  isplitr; · iexact Hinfo7
  isplitl [Hal7]; · iexact Hal7
  isplitl [Hp7]; · iexact Hp7
  isplitr; · iexact Hinfo8
  isplitl [Hal8]; · iexact Hal8
  isplitl [Hp8]; · iexact Hp8
  isplitr; · iexact Hinfo9
  isplitl [Hal9]; · iexact Hal9
  isplitl [Hp9]; · iexact Hp9
  isplitr; · iexact Hinfo10
  isplitl [Hal10]; · iexact Hal10
  isplitl [Hp10]; · iexact Hp10
  isplitl [Hout]; · iexact Hout
  iexact Herr

theorem sliceOpsProg_wf : sliceOpsProg.Wf X86_64 := by
  have h : Program.checkWf X86_64 sliceOpsProg = .ok () := by cbv
  simp [Program.Wf, h]; rfl

theorem sliceOpsProg_initOk : sliceOpsProg.InitOk X86_64 := by
  unfold Program.InitOk
  rw [show Except.isOk (Program.checkWf X86_64 sliceOpsProg) = true from sliceOpsProg_wf]
  cbv

theorem sliceOpsProg_noInt2Ptr : sliceOpsProg.noInt2Ptr = true := by
  decide

theorem sliceOpsProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) sliceOpsTermOk "" ""
      (Machine.new (BasicMem X86_64) sliceOpsProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (hlc := .hasNoLC) (GF := MiniRustParGF)
    sliceOpsProg sliceOpsProg_initOk
    (fun [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
         [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF] => sliceOpsTermPost)
    sliceOpsTermOk
    (fun info out err => sliceOpsTermPost_sound info out err)
    (by intro _ _ _ _; unfold sliceOpsTermPost; ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres _ _ Hout Herr
      have hsf : start_fn = sliceMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : sliceOpsProg.functions.get sliceOpsProg.start = some sliceMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq; rw [hsf] at h0
        have h1 : sliceMainFn.locals.get sliceMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ =
          ({ stack :=
              [{ func := sliceMainFn
               , locals := SpecMap.empty.insertOnly (scLoc 0) retPtr
               , stack_pop_action := .BottomOfStack
               , next_block := scBb 0
               , next_stmt := 0
               , extra := () }]
           , state := .Enabled
           , unwind_payloads := [] } : Thread (BasicMem X86_64)) := by
        cases t₀
        have hst := hpost.t0_state_eq; have hsk := hpost.t0_stack_eq; have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw; rw [hst, hsk, huw, hsf]; rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (scPlace retPtr) (.own 1) ret_ty := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _⟩
        iexact HretU
      ihave HretU := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv (scPlace retPtr) (.own 1) ret_ty ⊢@{IProp MiniRustParGF}
          place_pts X86_64 m₀.toGlobalEnv (scPlace retPtr) (.own 1) unitValue unitTy := by
        rw [hrty]; exact sc_unit_uninit_to_pts m₀.toGlobalEnv (scPlace retPtr)
      ihave Hrp := hunit $$ HretU
      iapply (sliceMain_bb0_to_exit m₀.toGlobalEnv retPtr hpost.prog_eq hpost.stdout_eq)
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

theorem sliceOpsProg_exec_safe (seed maxSteps : Nat) :
    let r := runBasicProgramPure X86_64 sliceOpsProg seed maxSteps
    (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
      (∀ info, r.outcome = .Terminated info → sliceOpsTermOk info r.stdout r.stderr) ∧
      ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
        r.stdout = sliceOpsExpectedStdout ∧ r.stderr = "") := by
  have h := runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 sliceOpsProg
    sliceOpsProg_noInt2Ptr sliceOpsProg_safe_io seed maxSteps
  refine ⟨h.1, h.2, fun hterm => ?_⟩
  rcases hterm with hms | hml
  · exact h.2 .MachineStop hms
  · exact h.2 .MemoryLeak hml

end Showcase3SliceOps

end MiniRust.Iris
