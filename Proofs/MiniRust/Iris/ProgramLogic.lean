import Proofs.MiniRust.Iris.ParAdequacy
import Proofs.MiniRust.Iris.LangWP

/-! # Top-Level Closed `IrisITree` Showcases (`MiniRust.Iris.ProgramLogic`)

Provides closed, parameter-free `IrisITree` whole-program adequacy proofs via
`ParAdequacy.minirust_iris_verify_step` and `LangWP` for two state-manipulating programs:
1. `heapAndStackShowcaseProg`: stack locals (`StorageLive`/`StorageDead`), heap allocation
   (`Intrinsic.Allocate`), raw-pointer write & read (`Assign`/`Deref`/`Load`), heap deallocation
   (`Intrinsic.Deallocate`), and clean exit (`Intrinsic.Exit`).
2. `langWpShowcaseProg`: stack locals, integer store/load, `StorageDead`, and `Intrinsic.Exit`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Iris.Std _root_.IrisITree
open Specr MiniRust

namespace MiniRust.Iris

section SharedShowcaseHelpers

private abbrev PlPtr := ThinPointer (BasicProvenance Unit)

private abbrev plPlace (ptr : PlPtr) : Place (BasicProvenance Unit) :=
  { ptr := ptr.widen none, aligned := true }

private abbrev plSz4 : Size := Size.fromBytesConst 4
private abbrev plSz8 : Size := Size.fromBytesConst 8
private abbrev plAl4 : Align := ⟨2⟩
private abbrev plAl8 : Align := ⟨3⟩

private theorem pl_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem pl_i32Ty_wf_any (prog : Program) : (Ty.Int IntType.I32).Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf IntType.checkWf; rfl

private theorem pl_rawPtrTy_wf_any (prog : Program) : (Ty.Ptr (.Raw .None)).Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf; rfl

private theorem pl_unitTy_wf_any (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl

private theorem pl_i32_noSafe : (Ty.Int IntType.I32).hasNoSafePtrs = true := by
  unfold Ty.hasNoSafePtrs; rfl

private theorem pl_rawPtr_noSafe : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by
  unfold Ty.hasNoSafePtrs; rfl

private theorem pl_valValid_42 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int 42) (.Int IntType.I32) := by
  iintro _; unfold val_valid; ipureintro; decide

private theorem pl_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem pl_valValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (ptr : PlPtr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (ptr.widen none)) (.Ptr (.Raw .None)) := by
  iintro _
  unfold val_valid ptr_valid
  dsimp only [ThinPointer.widen, PtrType.metaKind, PtrType.safePointee]
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; trivial
  itrivial

private theorem pl_inBounds_of_add4 (addr : Int) (hgt : addr > 0)
    (hinb : SpecInt.inBounds (addr + plSz4.bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have hm : Int.ofNat (2 ^ ((Target.ptrSize X86_64).raw * 8)) = (2 ^ 64 : Int) := by decide
  have hlt : Int.emod (addr + 4) (2 ^ 64 : Int) < (2 ^ 64 : Int) :=
    Int.emod_lt_of_pos (addr + 4) (by decide)
  have heq : addr + 4 = Int.emod (addr + 4) (2 ^ 64 : Int) := by
    have h4 : plSz4.bytes = 4 := rfl
    rw [h4] at hinb
    simp only [SpecInt.inBounds, SpecInt.bringInBounds, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hinb
    rw [hinb.1] at hinb
    have h2 := hinb.2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [hm] at h2
    exact h2
  have haddr_lt : addr < (2 ^ 64 : Int) := by omega
  have hzero : (Target.ptrSize X86_64).isZero = false := by decide
  simp only [SpecInt.inBounds, SpecInt.bringInBounds, hzero, Bool.not_false, Bool.true_and,
    beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
  rw [hm]
  exact (Int.emod_eq_of_lt (by omega) haddr_lt).symm

private theorem pl_place_pts_to_slice {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (kind : AllocationKind)
    (ptr : PlPtr) (sz : Size) (al : Align) (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) :
    alloc_info (T := X86_64) id kind ptr.addr sz al ∗
      place_pts X86_64 env (plPlace ptr) (.own 1) v ty ⊢@{IProp GF}
      ∃ bs, ⌜bs.length = sz.bytesNat⌝ ∗ alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) bs := by
  iintro ⟨#Hinfo, Hpts⟩
  unfold place_pts place_pts_raw plPlace
  icases Hpts with ⟨%bs, _, ⟨%id', %kind', %ba, %asz, %aal, %off, %size, %align,
    ⟨_, %hprov', %hoff, %hlay', _, _, %hlen⟩, #Hinfo', Hslice⟩, _⟩
  dsimp only [ThinPointer.widen] at hprov' hoff
  rw [hprov] at hprov'
  injection hprov' with hpair
  injection hpair with hid
  subst hid
  ihave %hagree := alloc_info_agree (T := X86_64) id kind' kind ba ptr.addr asz sz aal al $$ Hinfo' Hinfo
  rcases hagree with ⟨rfl, rfl, rfl, rfl⟩
  rw [Int.sub_self] at hoff
  have hoff0 : off = ⟨0⟩ := by cases off; simp [Size.bytes] at hoff; subst hoff; rfl
  subst hoff0
  rw [hlay] at hlay'
  injection hlay' with hlay''
  injection hlay'' with hsz _
  subst hsz
  iexists bs
  isplitr; · ipureintro; exact hlen
  iexact Hslice

private theorem pl_slice_to_place_pts_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (kind : AllocationKind)
    (addr : Int) (sz : Size) (al : Align) (ty : Ty)
    (hal : al.isAligned addr = true)
    (hlay_opt : ty.layout? X86_64 = some (.Sized sz al)) :
    alloc_info (T := X86_64) id kind addr sz al ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) ⊢@{IProp GF}
      place_pts_uninit X86_64 env
        (plPlace { addr := addr, provenance := some (id, ()) }) (.own 1) ty := by
  have hlay : ty.layout X86_64 = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay_opt
  iintro ⟨#Hinfo, Hslice⟩
  unfold place_pts_uninit place_pts_raw plPlace
  iexists (List.replicate sz.bytesNat .Uninit)
  iexists id, kind, addr, sz, al, ⟨0⟩, sz, al
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay, hal, List.length_replicate⟩
  isplitr; · iexact Hinfo
  iexact Hslice

private theorem pl_step_stmt
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt) :
    ⊢@{IProp GF} WPi (embedLangStep 0
      (({ stack := [fr], state := .Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).evalStatementLang env stmt).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
      {{ th1, ∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
        threadWP env TermOkModLeakPost 0
          { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] } }} -∗
    threadWP env TermOkModLeakPost 0
      { stack := [fr], state := .Enabled, unwind_payloads := [] } := by
  iintro H
  iapply threadWP_step; inext
  iapply (iwp_stepLang_stmt_singleton (threadWP env TermOkModLeakPost) TermOkModLeakPost 0
    fr .Enabled [] env blk stmt hblk hne hstmt _ _ ?_) $$ H
  iintro H1
  iapply wpi_wand $$ H1
  iintro %th1 ⟨%init1, %fr1, ⟨%hsk, %hst⟩, Hnext⟩
  iexists init1, fr1
  isplitr; · ipureintro; exact hsk
  dsimp only
  rw [hst]
  iexact Hnext

private theorem pl_step_term
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) :
    ⊢@{IProp GF} WPi (embedLangStep 0
      (({ stack := [fr], state := .Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).evalTerminatorLang env blk.terminator).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) TermOkModLeakPost; ⊤
      {{ th', ⌜th'.state = .Enabled⌝ ∗ threadWP env TermOkModLeakPost 0 th' }} -∗
    threadWP env TermOkModLeakPost 0
      { stack := [fr], state := .Enabled, unwind_payloads := [] } := by
  iintro H
  iapply threadWP_step; inext
  iapply (iwp_stepLang_terminator_singleton (threadWP env TermOkModLeakPost) TermOkModLeakPost 0
    fr .Enabled [] env blk hblk heq _ _ ?_) $$ H
  iintro H1
  iapply wpi_wand $$ H1
  iintro %th' ⟨%hst, Hnext⟩
  rw [hst]; iexact Hnext

private theorem pl_assign
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (self : Thread (BasicMem X86_64))
    (dst : PlaceExpr) (src : ValueExpr) (Φ : Thread (BasicMem X86_64) → IProp GF) :
    WPi (embedLangStep 0 (self.evalPlaceLang env dst).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
      {{ fun ((p, ty_dst), th1) =>
        WPi (embedLangStep 0 (th1.evalValueLang env src).run) @>
          langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
          {{ fun ((v, ty_src), th2) =>
            iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧ ty_dst.Wf X86_64 env.prog⌝ ∗
              place_pts_uninit X86_64 env p (.own 1) ty_dst ∗ val_valid X86_64 env v ty_dst ∗
              (place_pts X86_64 env p (.own 1) v ty_dst -∗ Φ th2)) }} }} -∗
    WPi (embedLangStep 0 (self.evalStatementLang env (.Assign dst src)).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤ {{ Φ }} := by
  iintro H
  iapply (iwp_evalStatement_assign (threadWP env TermOkModLeakPost) NoErrPost 0 self env dst src Φ _
    (by iintro H'; iexact H')) $$ H

private theorem pl_deref_raw
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (self : Thread (BasicMem X86_64))
    (operand : ValueExpr) (ty : Ty)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem X86_64) → IProp GF) :
    WPi (embedLangStep 0 (self.evalValueLang env operand).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
      {{ fun ((val, opTy), th1) => iprop(∃ ptr ptr_type tyLay tyAlign,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = none ∧
          ty.layout X86_64 = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
        Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1)) }} -∗
    WPi (embedLangStep 0 (self.evalPlaceLang env (.Deref operand ty)).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤ {{ Φ }} := by
  iintro H
  iapply (iwp_evalPlace_deref_raw (threadWP env TermOkModLeakPost) NoErrPost 0 self env operand ty Φ _
    (by iintro H'; iexact H')) $$ H

private theorem pl_load_noSafe
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (self : Thread (BasicMem X86_64))
    (source : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem X86_64) → IProp GF) :
    WPi (embedLangStep 0 (self.evalPlaceLang env source).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ dq v, ⌜ty.Wf X86_64 env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
        place_pts X86_64 env p dq v ty ∗ (place_pts X86_64 env p dq v ty -∗ Φ ((v, ty), th1))) }} -∗
    WPi (embedLangStep 0 (self.evalValueLang env (.Load source)).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤ {{ Φ }} := by
  iintro H
  iapply (iwp_evalValue_load_noSafePtrs (threadWP env TermOkModLeakPost) NoErrPost 0 self env source Φ _
    (by iintro H'; iexact H')) $$ H

private theorem pl_intrinsic
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (self : Thread (BasicMem X86_64))
    (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (Φ : Thread (BasicMem X86_64) → IProp GF) :
    WPi (embedLangStep 0 (self.evalPlaceLang env ret_expr).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep 0
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep 0
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run) @>
              langH X86_64 (threadWP env TermOkModLeakPost) NoErrPost; ⊤
              {{ fun (value, th3) =>
                iprop(∃ th4, ⌜ret_ty.Wf X86_64 env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
                  val_valid X86_64 env value ret_ty ∗
                  place_pts_uninit X86_64 env ret_place (.own 1) ret_ty ∗
                  (place_pts X86_64 env ret_place (.own 1) value ret_ty -∗ Φ th4)) }} }} }} -∗
    WPi (embedLangStep 0
      (self.evalTerminatorLang env (.Intrinsic intrinsic arguments ret_expr (some nb))).run) @>
      langH X86_64 (threadWP env TermOkModLeakPost) TermOkModLeakPost; ⊤ {{ Φ }} := by
  iintro H
  iapply (iwp_evalTerminator_intrinsic pl_widePtrWf (threadWP env TermOkModLeakPost) TermOkModLeakPost 0
    self env intrinsic arguments ret_expr nb Φ _ (by iintro H'; iexact H')) $$ H

private theorem pl_exit_step
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (blk : BasicBlock)
    (retLoc : LocalName) (retPtr : PlPtr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Exit [] (.Local retLoc) (some nb))
    (hfty : fr.func.locals.get retLoc = some unitTy)
    (hloc : fr.locals.get retLoc = some retPtr) :
    (emp : IProp GF) ⊢
      threadWP env TermOkModLeakPost 0 { stack := [fr], state := .Enabled, unwind_payloads := [] } := by
  iintro _
  iapply threadWP_step; inext
  iapply (iwp_stepLang_terminator_singleton (threadWP env TermOkModLeakPost) TermOkModLeakPost 0
    fr .Enabled [] env blk hblk heq _ (emp : IProp GF) ?_)
  · iintro _
    rw [hterm, evalTerminatorLang_intrinsic]
    iapply (wpi_lang_noErr_bind (threadWP env TermOkModLeakPost) TermOkModLeakPost 0 ⊤ ⊤ ⊤)
    ihave Hpl := iwp_evalPlace_local (threadWP env TermOkModLeakPost) NoErrPost 0
      { stack := [fr], state := .Enabled, unwind_payloads := [] }
      env retLoc fr unitTy retPtr rfl hfty hloc $$ []
    · itrivial
    iapply wpi_wand $$ Hpl
    iintro %res %hp
    rcases res with ⟨⟨p, ty⟩, th1⟩
    injection hp with hpt hth1
    injection hpt with hp_eq hty_eq
    subst hp_eq hty_eq hth1
    dsimp only
    have hargs : (SpecList.mapStateM ([] : List ValueExpr)
        ({ stack := [fr], state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64))
        (fun arg th => th.evalValueLang env arg) :
        LangStepM (BasicMem X86_64)
          (SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem X86_64))) =
      Pure.pure ([], { stack := [fr], state := .Enabled, unwind_payloads := [] }) := rfl
    rw [hargs, pure_bind]
    dsimp only
    rw [embedLangStep_bind]
    iapply (wpi_bind (A := Value (BasicProvenance Unit) × Thread (BasicMem X86_64)))
    iapply (iwp_evalIntrinsic_exit (threadWP env TermOkModLeakPost) TermOkModLeakPost 0)
    isplit
    · unfold TermOkModLeakPost; ipureintro; trivial
    · unfold TermOkModLeakPost; ipureintro; trivial
  itrivial

end SharedShowcaseHelpers

/-! ## Section 1: `heapAndStackShowcaseProg` -/

section HeapAndStackShowcase

private def showcaseFnName : FnName := ⟨⟨0⟩⟩
private def showcaseRetLoc : LocalName := ⟨⟨0⟩⟩
private def showcasePtrLoc : LocalName := ⟨⟨1⟩⟩
private def showcaseValLoc : LocalName := ⟨⟨2⟩⟩
private def showcaseBb0 : BbName := ⟨⟨0⟩⟩
private def showcaseBb1 : BbName := ⟨⟨1⟩⟩
private def showcaseBb2 : BbName := ⟨⟨2⟩⟩

private abbrev rawPtrTy : Ty := .Ptr (.Raw .None)
private abbrev i32Ty : Ty := .Int IntType.I32
private abbrev usizeTy64 : Ty := .Int (IntType.usizeTy X86_64)

private def showcaseBb0Block : BasicBlock := {
  statements := [.StorageLive showcasePtrLoc, .StorageLive showcaseValLoc]
  terminator := .Intrinsic .Allocate
    [.Constant (.Int 4) usizeTy64, .Constant (.Int 4) usizeTy64]
    (.Local showcasePtrLoc) (some showcaseBb1)
  kind := .Regular
}

private def showcaseBb1Block : BasicBlock := {
  statements := [
    .Assign (.Deref (.Load (.Local showcasePtrLoc)) i32Ty) (.Constant (.Int 42) i32Ty),
    .Assign (.Local showcaseValLoc) (.Load (.Deref (.Load (.Local showcasePtrLoc)) i32Ty))
  ]
  terminator := .Intrinsic .Deallocate
    [.Load (.Local showcasePtrLoc), .Constant (.Int 4) usizeTy64, .Constant (.Int 4) usizeTy64]
    (.Local showcaseRetLoc) (some showcaseBb2)
  kind := .Regular
}

private def showcaseBb2Block : BasicBlock := {
  statements := [.StorageDead showcaseValLoc, .StorageDead showcasePtrLoc]
  terminator := .Intrinsic .Exit [] (.Local showcaseRetLoc) (some showcaseBb2)
  kind := .Regular
}

private def showcaseMainFn : Function := {
  locals := { entries := [
    (showcaseRetLoc, unitTy),
    (showcasePtrLoc, rawPtrTy),
    (showcaseValLoc, i32Ty)
  ] }
  args := []
  ret := showcaseRetLoc
  calling_convention := .C
  blocks := { entries := [
    (showcaseBb0, showcaseBb0Block),
    (showcaseBb1, showcaseBb1Block),
    (showcaseBb2, showcaseBb2Block)
  ] }
  start := showcaseBb0
  implicit_writes := false
}

/-- State-manipulating showcase MiniRust program exercising stack locals (`StorageLive`/`StorageDead`),
heap allocation (`Intrinsic.Allocate`), heap write & read via raw pointer deref (`Assign`/`Deref`/`Load`),
heap deallocation (`Intrinsic.Deallocate`), and clean termination (`Intrinsic.Exit`). -/
def heapAndStackShowcaseProg : Program := {
  functions := { entries := [(showcaseFnName, showcaseMainFn)] }
  start := showcaseFnName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

/-- `heapAndStackShowcaseProg` passes `Program.checkWf X86_64` via `cbv` (0 `native_decide`). -/
theorem heapAndStackShowcaseProg_wf : heapAndStackShowcaseProg.checkWf X86_64 = .ok () := by
  cbv

/-- `heapAndStackShowcaseProg` passes `Program.InitOk X86_64` via `cbv`. -/
theorem heapAndStackShowcaseProg_initOk : heapAndStackShowcaseProg.InitOk X86_64 = true := by
  cbv

private def mkHsFrame (bb : BbName) (stmt : Int) (locals : SpecMap LocalName PlPtr) :
    StackFrame (BasicMem X86_64) := {
  func := showcaseMainFn
  locals := locals
  stack_pop_action := .BottomOfStack
  next_block := bb
  next_stmt := stmt
  extra := ()
}

private def mkHsThread (bb : BbName) (stmt : Int) (locals : SpecMap LocalName PlPtr) :
    Thread (BasicMem X86_64) := {
  stack := [mkHsFrame bb stmt locals]
  state := .Enabled
  unwind_payloads := []
}

private def mkHsLocs1 (retPtr : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(showcaseRetLoc, retPtr)] }

private def mkHsLocs2 (retPtr ptrPtr : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(showcaseRetLoc, retPtr), (showcasePtrLoc, ptrPtr)] }

private def mkHsLocs3 (retPtr ptrPtr valPtr : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(showcaseRetLoc, retPtr), (showcasePtrLoc, ptrPtr), (showcaseValLoc, valPtr)] }

private theorem mkHsThread_succ (bb : BbName) (n m : Int) (locs : SpecMap LocalName PlPtr) (h : n + 1 = m) :
    ({ stack := [] ++ [{ mkHsFrame bb n locs with next_stmt := (mkHsFrame bb n locs).next_stmt + 1 }],
       state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)) =
    { stack := [mkHsFrame bb m locs], state := .Enabled, unwind_payloads := [] } := by
  subst h; rfl

private theorem hs_thread_wp
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : PlPtr) :
    place_pts_uninit X86_64 env (plPlace retPtr) (.own 1) unitTy ⊢@{IProp GF}
      threadWP env TermOkModLeakPost 0 (mkHsThread showcaseBb0 0 (mkHsLocs1 retPtr)) := by
  iintro HretU
  -- Step 1: bb0, stmt 0: StorageLive showcasePtrLoc
  dsimp only [mkHsThread]
  iapply (pl_step_stmt env (mkHsFrame showcaseBb0 0 (mkHsLocs1 retPtr))
    showcaseBb0Block (.StorageLive showcasePtrLoc) rfl rfl rfl)
  ihave Hsl := iwp_evalStatement_storageLive (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb0 0 (mkHsLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkHsFrame showcaseBb0 0 (mkHsLocs1 retPtr))
    showcasePtrLoc rawPtrTy plSz8 plAl8 (mkHsLocs1 retPtr) rfl rfl rfl rfl (by decide) $$ []
  · itrivial
  iapply wpi_wand $$ Hsl
  iintro %th1 ⟨%ptrId, %ptrAddr, ⟨_, %hptrAl, _, %hth1⟩, #HptrInfo, HptrAlive, HptrSlice⟩
  subst hth1
  let ptrPtr : PlPtr := { addr := ptrAddr, provenance := some (ptrId, ()) }
  ihave HptrU := pl_slice_to_place_pts_uninit env ptrId .Stack ptrAddr plSz8 plAl8 rawPtrTy hptrAl rfl
    $$ [HptrSlice]
  · isplitr; · iexact HptrInfo
    iexact HptrSlice
  iexists [], (mkHsFrame showcaseBb0 0 (mkHsLocs2 retPtr ptrPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkHsThread_succ showcaseBb0 0 1 _ rfl]
  -- Step 2: bb0, stmt 1: StorageLive showcaseValLoc
  iapply (pl_step_stmt env (mkHsFrame showcaseBb0 1 (mkHsLocs2 retPtr ptrPtr))
    showcaseBb0Block (.StorageLive showcaseValLoc) rfl rfl rfl)
  ihave Hsl2 := iwp_evalStatement_storageLive (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb0 1 (mkHsLocs2 retPtr ptrPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkHsFrame showcaseBb0 1 (mkHsLocs2 retPtr ptrPtr))
    showcaseValLoc i32Ty plSz4 plAl4 (mkHsLocs2 retPtr ptrPtr) rfl rfl rfl rfl (by decide) $$ []
  · itrivial
  iapply wpi_wand $$ Hsl2
  iintro %th2 ⟨%valId, %valAddr, ⟨_, %hvalAl, _, %hth2⟩, #HvalInfo, HvalAlive, HvalSlice⟩
  subst hth2
  let valPtr : PlPtr := { addr := valAddr, provenance := some (valId, ()) }
  ihave HvalU := pl_slice_to_place_pts_uninit env valId .Stack valAddr plSz4 plAl4 i32Ty hvalAl rfl
    $$ [HvalSlice]
  · isplitr; · iexact HvalInfo
    iexact HvalSlice
  iexists [], (mkHsFrame showcaseBb0 1 (mkHsLocs3 retPtr ptrPtr valPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkHsThread_succ showcaseBb0 1 2 _ rfl]
  -- Step 3: bb0, terminator: Allocate [4, 4] ptr -> bb1
  iapply (pl_step_term env (mkHsFrame showcaseBb0 2 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcaseBb0Block rfl rfl)
  ieval (dsimp only [showcaseBb0Block])
  iapply pl_intrinsic
  ihave Hpl := iwp_evalPlace_local (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb0 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env showcasePtrLoc (mkHsFrame showcaseBb0 2 (mkHsLocs3 retPtr ptrPtr valPtr))
    rawPtrTy ptrPtr rfl rfl rfl $$ []
  · itrivial
  iapply wpi_wand $$ Hpl
  iintro %res1 %hres1
  rcases res1 with ⟨⟨p_dst, ty_dst⟩, th_a⟩
  injection hres1 with hpt htha; injection hpt with hp_eq hty_eq
  subst hp_eq hty_eq htha
  ieval (dsimp only)
  have hargs_eval :
      (SpecList.mapStateM [.Constant (.Int 4) usizeTy64, .Constant (.Int 4) usizeTy64]
        ({ stack := [mkHsFrame showcaseBb0 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled,
           unwind_payloads := [] } : Thread (BasicMem X86_64))
        fun arg th => th.evalValueLang env arg).run =
      .ret (.ok ([(.Int 4, usizeTy64), (.Int 4, usizeTy64)],
        { stack := [mkHsFrame showcaseBb0 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled,
          unwind_payloads := [] })) := by
    simp only [SpecList.mapStateM, evalValueLang_constant_int, pure_bind]
    rfl
  rw [hargs_eval, embedLangStep_ret_ok]
  iapply wpi_pure
  ihave Hal := iwp_evalIntrinsic_allocate (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb0 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env 4 4 usizeTy64 usizeTy64 (.Raw .None) plSz4 plAl4 rfl (by decide) rfl (by decide) $$ []
  · itrivial
  iapply wpi_wand $$ Hal
  iintro %res2 ⟨%heapId, %heapAddr, ⟨%hgt, %hheapAl, %hinb, %hres2⟩, #HheapInfo, HheapAlive, HheapSlice⟩
  rcases res2 with ⟨val_al, th_b⟩
  injection hres2 with hval_eq hthb_eq
  subst hval_eq hthb_eq
  ieval (dsimp only)
  let heapPtr : PlPtr := { addr := heapAddr, provenance := some (heapId, ()) }
  ihave HheapU := pl_slice_to_place_pts_uninit env heapId .Heap heapAddr plSz4 plAl4 i32Ty hheapAl rfl
    $$ [HheapSlice]
  · isplitr; · iexact HheapInfo
    iexact HheapSlice
  iexists (mkHsThread showcaseBb1 0 (mkHsLocs3 retPtr ptrPtr valPtr))
  isplitr; · ipureintro; exact ⟨pl_rawPtrTy_wf_any env.prog, rfl⟩
  isplitr; · iapply (pl_valValid_rawPtr env heapPtr (pl_inBounds_of_add4 heapAddr hgt hinb)); itrivial
  isplitl [HptrU]; · iexact HptrU
  iintro HptrPts
  isplitr; · ipureintro; rfl
  -- Step 4: bb1, stmt 0: *ptr = 42
  ieval (dsimp only [mkHsThread])
  iapply (pl_step_stmt env (mkHsFrame showcaseBb1 0 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcaseBb1Block (.Assign (.Deref (.Load (.Local showcasePtrLoc)) i32Ty) (.Constant (.Int 42) i32Ty))
    rfl rfl rfl)
  iapply pl_assign
  iapply pl_deref_raw
  ihave Hld := iwp_evalValue_load_local_noSafePtrs (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 0 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env (mkHsFrame showcaseBb1 0 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcasePtrLoc rawPtrTy ptrPtr (.own 1) (.Ptr (heapPtr.widen none))
    rfl rfl rfl (pl_rawPtrTy_wf_any env.prog) pl_rawPtr_noSafe $$ HptrPts
  iapply wpi_wand $$ Hld
  iintro %res_ld ⟨%hres_ld, HptrPts⟩
  rcases res_ld with ⟨⟨v_ld, ty_ld⟩, th_ld⟩
  injection hres_ld with hvt hthld; injection hvt with hv_eq hty_eq
  subst hv_eq hty_eq hthld
  ieval (dsimp only)
  iexists (heapPtr.widen none), (.Raw .None), (.Sized plSz4 plAl4), plAl4
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  ihave Hc42 := iwp_evalValue_constant_int (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 0 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env 42 i32Ty $$ []
  · itrivial
  iapply wpi_wand $$ Hc42
  iintro %res_c %hres_c
  rcases res_c with ⟨⟨v_c, ty_c⟩, th_c⟩
  injection hres_c with hvt hthc; injection hvt with hv_eq hty_eq
  subst hv_eq hty_eq hthc
  ieval (dsimp only)
  have hal_eq : plAl4.isAligned (heapPtr.widen none).thin_pointer.addr = true := hheapAl
  isplitr; · ipureintro; exact ⟨rfl, pl_widePtrWf, pl_i32Ty_wf_any env.prog⟩
  isplitl [HheapU]; · rw [hal_eq]; iexact HheapU
  isplitr; · iapply pl_valValid_42; itrivial
  rw [hal_eq]
  iintro HheapPts
  iexists [], (mkHsFrame showcaseBb1 0 (mkHsLocs3 retPtr ptrPtr valPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkHsThread_succ showcaseBb1 0 1 _ rfl]
  -- Step 5: bb1, stmt 1: val = *ptr
  iapply (pl_step_stmt env (mkHsFrame showcaseBb1 1 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcaseBb1Block (.Assign (.Local showcaseValLoc) (.Load (.Deref (.Load (.Local showcasePtrLoc)) i32Ty)))
    rfl rfl rfl)
  iapply pl_assign
  ihave Hplv := iwp_evalPlace_local (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 1 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env showcaseValLoc (mkHsFrame showcaseBb1 1 (mkHsLocs3 retPtr ptrPtr valPtr))
    i32Ty valPtr rfl rfl rfl $$ []
  · itrivial
  iapply wpi_wand $$ Hplv
  iintro %res_pv %hres_pv
  rcases res_pv with ⟨⟨pv, tyv⟩, th_pv⟩
  injection hres_pv with hpt hthpv; injection hpt with hp_eq hty_eq
  subst hp_eq hty_eq hthpv
  ieval (dsimp only)
  iapply pl_load_noSafe
  iapply pl_deref_raw
  ihave Hldp := iwp_evalValue_load_local_noSafePtrs (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 1 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env (mkHsFrame showcaseBb1 1 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcasePtrLoc rawPtrTy ptrPtr (.own 1) (.Ptr (heapPtr.widen none))
    rfl rfl rfl (pl_rawPtrTy_wf_any env.prog) pl_rawPtr_noSafe $$ HptrPts
  iapply wpi_wand $$ Hldp
  iintro %res_ldp ⟨%hres_ldp, HptrPts⟩
  rcases res_ldp with ⟨⟨v_ldp, ty_ldp⟩, th_ldp⟩
  injection hres_ldp with hvt hthldp; injection hvt with hv_eq hty_eq
  subst hv_eq hty_eq hthldp
  ieval (dsimp only)
  iexists (heapPtr.widen none), (.Raw .None), (.Sized plSz4 plAl4), plAl4
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  iexists (.own 1), (.Int 42)
  isplitr; · ipureintro; exact ⟨pl_i32Ty_wf_any env.prog, pl_i32_noSafe⟩
  isplitl [HheapPts]; · rw [hal_eq]; iexact HheapPts
  rw [hal_eq]
  iintro HheapPts
  isplitr; · ipureintro; exact ⟨rfl, pl_widePtrWf, pl_i32Ty_wf_any env.prog⟩
  isplitl [HvalU]; · iexact HvalU
  isplitr; · iapply pl_valValid_42; itrivial
  iintro HvalPts
  iexists [], (mkHsFrame showcaseBb1 1 (mkHsLocs3 retPtr ptrPtr valPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkHsThread_succ showcaseBb1 1 2 _ rfl]
  -- Step 6: bb1, terminator: Deallocate [ptr, 4, 4] ret -> bb2
  iapply (pl_step_term env (mkHsFrame showcaseBb1 2 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcaseBb1Block rfl rfl)
  ieval (dsimp only [showcaseBb1Block])
  iapply pl_intrinsic
  ihave Hplr := iwp_evalPlace_local (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env showcaseRetLoc (mkHsFrame showcaseBb1 2 (mkHsLocs3 retPtr ptrPtr valPtr))
    unitTy retPtr rfl rfl rfl $$ []
  · itrivial
  iapply wpi_wand $$ Hplr
  iintro %res_r %hres_r
  rcases res_r with ⟨⟨pr, tyr⟩, thr⟩
  injection hres_r with hpt hthr; injection hpt with hp_eq hty_eq
  subst hp_eq hty_eq hthr
  ieval (dsimp only [SpecList.mapStateM])
  iapply (wpi_lang_noErr_bind (threadWP env TermOkModLeakPost) NoErrPost 0 ⊤ ⊤ ⊤)
  ihave Hldp2 := iwp_evalValue_load_local_noSafePtrs (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env (mkHsFrame showcaseBb1 2 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcasePtrLoc rawPtrTy ptrPtr (.own 1) (.Ptr (heapPtr.widen none))
    rfl rfl rfl (pl_rawPtrTy_wf_any env.prog) pl_rawPtr_noSafe $$ HptrPts
  iapply wpi_wand $$ Hldp2
  iintro %res_p2 ⟨%hres_p2, HptrPts⟩
  rcases res_p2 with ⟨⟨vp2, typ2⟩, thp2⟩
  injection hres_p2 with hvt hthp2; injection hvt with hv_eq hty_eq
  subst hv_eq hty_eq hthp2
  ieval (dsimp only)
  ieval (simp only [evalValueLang_constant_int, pure_bind])
  rw [embedLangStep_pure]
  iapply wpi_pure
  icases (pl_place_pts_to_slice env heapId .Heap heapPtr plSz4 plAl4 (.Int 42) i32Ty rfl rfl)
    $$ [HheapPts] with ⟨%bs_h, %hlen_h, HheapSlice2⟩
  · isplitr; · iexact HheapInfo
    iexact HheapPts
  ihave Hde := iwp_evalIntrinsic_deallocate (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb1 2 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env heapPtr 4 4 rawPtrTy usizeTy64 usizeTy64 plSz4 plAl4 heapId bs_h
    rfl (by decide) rfl hlen_h $$ [HheapAlive HheapSlice2]
  · isplitr; · iexact HheapInfo
    isplitl [HheapAlive]; · iexact HheapAlive
    iexact HheapSlice2
  iapply wpi_wand $$ Hde
  iintro %res_de %hres_de
  rcases res_de with ⟨v_de, th_de⟩
  injection hres_de with hv_eq hthde
  subst hv_eq hthde
  ieval (dsimp only)
  iexists (mkHsThread showcaseBb2 0 (mkHsLocs3 retPtr ptrPtr valPtr))
  isplitr; · ipureintro; exact ⟨pl_unitTy_wf_any env.prog, rfl⟩
  isplitr; · iapply pl_valValid_unit; itrivial
  isplitl [HretU]; · iexact HretU
  iintro _
  isplitr; · ipureintro; rfl
  -- Step 7: bb2, stmt 0: StorageDead showcaseValLoc
  ieval (dsimp only [mkHsThread])
  icases (pl_place_pts_to_slice env valId .Stack valPtr plSz4 plAl4 (.Int 42) i32Ty rfl rfl)
    $$ [HvalPts] with ⟨%bs_v, %hlen_v, HvalSlice2⟩
  · isplitr; · iexact HvalInfo
    iexact HvalPts
  iapply (pl_step_stmt env (mkHsFrame showcaseBb2 0 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcaseBb2Block (.StorageDead showcaseValLoc) rfl rfl rfl)
  ihave Hsdv := iwp_evalStatement_storageDead (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb2 0 (mkHsLocs3 retPtr ptrPtr valPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkHsFrame showcaseBb2 0 (mkHsLocs3 retPtr ptrPtr valPtr))
    showcaseValLoc i32Ty plSz4 plAl4 valPtr (mkHsLocs2 retPtr ptrPtr) valId bs_v
    rfl rfl rfl rfl rfl hlen_v $$ [HvalAlive HvalSlice2]
  · isplitr; · iexact HvalInfo
    isplitl [HvalAlive]; · iexact HvalAlive
    iexact HvalSlice2
  iapply wpi_wand $$ Hsdv
  iintro %th_sdv %hthsdv; subst hthsdv
  iexists [], (mkHsFrame showcaseBb2 0 (mkHsLocs2 retPtr ptrPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkHsThread_succ showcaseBb2 0 1 _ rfl]
  -- Step 8: bb2, stmt 1: StorageDead showcasePtrLoc
  icases (pl_place_pts_to_slice env ptrId .Stack ptrPtr plSz8 plAl8
      (.Ptr (heapPtr.widen none)) rawPtrTy rfl rfl)
    $$ [HptrPts] with ⟨%bs_p, %hlen_p, HptrSlice2⟩
  · isplitr; · iexact HptrInfo
    iexact HptrPts
  iapply (pl_step_stmt env (mkHsFrame showcaseBb2 1 (mkHsLocs2 retPtr ptrPtr))
    showcaseBb2Block (.StorageDead showcasePtrLoc) rfl rfl rfl)
  ihave Hsdp := iwp_evalStatement_storageDead (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkHsFrame showcaseBb2 1 (mkHsLocs2 retPtr ptrPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkHsFrame showcaseBb2 1 (mkHsLocs2 retPtr ptrPtr))
    showcasePtrLoc rawPtrTy plSz8 plAl8 ptrPtr (mkHsLocs1 retPtr) ptrId bs_p
    rfl rfl rfl rfl rfl hlen_p $$ [HptrAlive HptrSlice2]
  · isplitr; · iexact HptrInfo
    isplitl [HptrAlive]; · iexact HptrAlive
    iexact HptrSlice2
  iapply wpi_wand $$ Hsdp
  iintro %th_sdp %hthsdp; subst hthsdp
  iexists [], (mkHsFrame showcaseBb2 1 (mkHsLocs1 retPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkHsThread_succ showcaseBb2 1 2 _ rfl]
  -- Step 9: bb2, terminator: Exit
  iapply (pl_exit_step env (mkHsFrame showcaseBb2 2 (mkHsLocs1 retPtr))
    showcaseBb2Block showcaseRetLoc retPtr showcaseBb2 rfl rfl rfl rfl rfl)
  itrivial

/-- Closed, parameter-free `IrisITree` adequacy for `heapAndStackShowcaseProg` (`Machine.step`). -/
theorem heapAndStackShowcaseProg_iris_safe_step :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem X86_64) heapAndStackShowcaseProg () .Stdout .Stderr).run :=
  minirust_iris_verify_step heapAndStackShowcaseProg heapAndStackShowcaseProg_initOk
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro ⟨%hpost, Hres⟩
      have hsf : start_fn = showcaseMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : heapAndStackShowcaseProg.functions.get heapAndStackShowcaseProg.start = some showcaseMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq
        rw [hsf] at h0
        have h1 : showcaseMainFn.locals.get showcaseMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = mkHsThread showcaseBb0 0 (mkHsLocs1 retPtr) := by
        cases t₀
        have hst := hpost.t0_state_eq
        have hsk := hpost.t0_stack_eq
        have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw
        rw [hst, hsk, huw, hsf]
        rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (plPlace retPtr) (.own 1) ret_ty := by
        unfold prog_init_resources; iintro ⟨_, _, HretU, _⟩; iexact HretU
      ihave HretU := hunfold $$ Hres
      iapply (hs_thread_wp m₀.toGlobalEnv retPtr)
      rw [← hrty]; iexact HretU)

/-- Closed, parameter-free `IrisITree` adequacy for `heapAndStackShowcaseProg` (`Machine.SafeProgramModLeak`). -/
theorem heapAndStackShowcaseProg_iris_safe_modLeak :
    Machine.SafeProgramModLeak (BasicMem X86_64) heapAndStackShowcaseProg () :=
  heapAndStackShowcaseProg_iris_safe_step

end HeapAndStackShowcase

/-! ## Section 2: `langWpShowcaseProg` -/

section LangWpShowcase

private def lwFnName : FnName := ⟨⟨0⟩⟩
private def lwRetLoc : LocalName := ⟨⟨0⟩⟩
private def lwXLoc : LocalName := ⟨⟨1⟩⟩
private def lwYLoc : LocalName := ⟨⟨2⟩⟩
private def lwBb0 : BbName := ⟨⟨0⟩⟩
private abbrev lwI32Ty : Ty := .Int IntType.I32

private def lwBb0Block : BasicBlock := {
  statements := [
    .StorageLive lwXLoc,
    .Assign (.Local lwXLoc) (.Constant (.Int 42) lwI32Ty),
    .StorageLive lwYLoc,
    .Assign (.Local lwYLoc) (.Load (.Local lwXLoc)),
    .StorageDead lwXLoc
  ]
  terminator := .Intrinsic .Exit [] (.Local lwRetLoc) (some lwBb0)
  kind := .Regular
}

private def lwMainFn : Function := {
  locals := { entries := [
    (lwRetLoc, unitTy),
    (lwXLoc, lwI32Ty),
    (lwYLoc, lwI32Ty)
  ] }
  args := []
  ret := lwRetLoc
  calling_convention := .C
  blocks := { entries := [(lwBb0, lwBb0Block)] }
  start := lwBb0
  implicit_writes := false
}

/-- State-manipulating showcase program verified directly using `LangWP` statement/load/store/exit rules. -/
def langWpShowcaseProg : Program := {
  functions := { entries := [(lwFnName, lwMainFn)] }
  start := lwFnName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

/-- `langWpShowcaseProg` passes `Program.checkWf X86_64` via `cbv` (0 `native_decide`). -/
theorem langWpShowcaseProg_wf : langWpShowcaseProg.checkWf X86_64 = .ok () := by
  cbv

/-- `langWpShowcaseProg` passes `Program.InitOk X86_64` via `cbv`. -/
theorem langWpShowcaseProg_initOk : langWpShowcaseProg.InitOk X86_64 = true := by
  cbv

private def mkLwLocs1 (retPtr : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(lwRetLoc, retPtr)] }

private def mkLwLocs2 (retPtr p1 : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(lwRetLoc, retPtr), (lwXLoc, p1)] }

private def mkLwLocs3 (retPtr p1 p2 : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(lwRetLoc, retPtr), (lwXLoc, p1), (lwYLoc, p2)] }

private def mkLwLocs1Y (retPtr p2 : PlPtr) : SpecMap LocalName PlPtr :=
  { entries := [(lwRetLoc, retPtr), (lwYLoc, p2)] }

private def mkLwFrame (stmt : Int) (locals : SpecMap LocalName PlPtr) : StackFrame (BasicMem X86_64) := {
  func := lwMainFn
  locals := locals
  stack_pop_action := .BottomOfStack
  next_block := lwBb0
  next_stmt := stmt
  extra := ()
}

private def mkLwThread (stmt : Int) (locals : SpecMap LocalName PlPtr) : Thread (BasicMem X86_64) := {
  stack := [mkLwFrame stmt locals]
  state := .Enabled
  unwind_payloads := []
}

private theorem mkLwThread_succ (n m : Int) (locs : SpecMap LocalName PlPtr) (h : n + 1 = m) :
    ({ stack := [] ++ [{ mkLwFrame n locs with next_stmt := (mkLwFrame n locs).next_stmt + 1 }],
       state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)) =
    { stack := [mkLwFrame m locs], state := .Enabled, unwind_payloads := [] } := by
  subst h; rfl

private theorem lw_thread_wp
    {GF : BundledGFunctors} [InvGS GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : PlPtr) :
    (emp : IProp GF) ⊢
      threadWP env TermOkModLeakPost 0 (mkLwThread 0 (mkLwLocs1 retPtr)) := by
  iintro _
  -- Step 1: stmt 0: StorageLive lwXLoc
  dsimp only [mkLwThread]
  iapply (pl_step_stmt env (mkLwFrame 0 (mkLwLocs1 retPtr)) lwBb0Block (.StorageLive lwXLoc) rfl rfl rfl)
  ihave Hsl := iwp_evalStatement_storageLive (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 0 (mkLwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkLwFrame 0 (mkLwLocs1 retPtr))
    lwXLoc lwI32Ty plSz4 plAl4 (mkLwLocs1 retPtr) rfl rfl rfl rfl (by decide) $$ []
  · itrivial
  iapply wpi_wand $$ Hsl
  iintro %th1 ⟨%xId, %xAddr, ⟨_, %hxAl, _, %hth1⟩, #HxInfo, HxAlive, HxSlice⟩
  subst hth1
  let xPtr : PlPtr := { addr := xAddr, provenance := some (xId, ()) }
  ihave HxU := pl_slice_to_place_pts_uninit env xId .Stack xAddr plSz4 plAl4 lwI32Ty hxAl rfl
    $$ [HxSlice]
  · isplitr; · iexact HxInfo
    iexact HxSlice
  iexists [], (mkLwFrame 0 (mkLwLocs2 retPtr xPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkLwThread_succ 0 1 _ rfl]
  -- Step 2: stmt 1: x = 42
  iapply (pl_step_stmt env (mkLwFrame 1 (mkLwLocs2 retPtr xPtr)) lwBb0Block
    (.Assign (.Local lwXLoc) (.Constant (.Int 42) lwI32Ty)) rfl rfl rfl)
  iapply pl_assign
  ihave Hpl := iwp_evalPlace_local (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 1 (mkLwLocs2 retPtr xPtr)], state := .Enabled, unwind_payloads := [] }
    env lwXLoc (mkLwFrame 1 (mkLwLocs2 retPtr xPtr)) lwI32Ty xPtr rfl rfl rfl $$ []
  · itrivial
  iapply wpi_wand $$ Hpl
  iintro %res1 %hres1
  rcases res1 with ⟨⟨p1, ty1⟩, th_a⟩
  injection hres1 with hpt htha; injection hpt with hp_eq hty_eq
  subst hp_eq hty_eq htha
  ieval (dsimp only)
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 1 (mkLwLocs2 retPtr xPtr)], state := .Enabled, unwind_payloads := [] }
    env 42 lwI32Ty $$ []
  · itrivial
  iapply wpi_wand $$ Hc
  iintro %res2 %hres2
  rcases res2 with ⟨⟨v2, ty2⟩, th_b⟩
  injection hres2 with hvt hthb; injection hvt with hv_eq hty_eq
  subst hv_eq hty_eq hthb
  ieval (dsimp only)
  isplitr; · ipureintro; exact ⟨rfl, pl_widePtrWf, pl_i32Ty_wf_any env.prog⟩
  isplitl [HxU]; · iexact HxU
  isplitr; · iapply pl_valValid_42; itrivial
  iintro HxPts
  iexists [], (mkLwFrame 1 (mkLwLocs2 retPtr xPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkLwThread_succ 1 2 _ rfl]
  -- Step 3: stmt 2: StorageLive lwYLoc
  iapply (pl_step_stmt env (mkLwFrame 2 (mkLwLocs2 retPtr xPtr)) lwBb0Block (.StorageLive lwYLoc) rfl rfl rfl)
  ihave Hsly := iwp_evalStatement_storageLive_place_pts_uninit (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 2 (mkLwLocs2 retPtr xPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkLwFrame 2 (mkLwLocs2 retPtr xPtr))
    lwYLoc lwI32Ty plSz4 plAl4 (mkLwLocs2 retPtr xPtr) rfl rfl rfl rfl (by decide) $$ []
  · itrivial
  iapply wpi_wand $$ Hsly
  iintro %th_y ⟨%yId, %yAddr, ⟨_, _, _, %hthy⟩, _, HyU⟩
  subst hthy
  let yPtr : PlPtr := { addr := yAddr, provenance := some (yId, ()) }
  iexists [], (mkLwFrame 2 (mkLwLocs3 retPtr xPtr yPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkLwThread_succ 2 3 _ rfl]
  -- Step 4: stmt 3: y = x
  iapply (pl_step_stmt env (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)) lwBb0Block
    (.Assign (.Local lwYLoc) (.Load (.Local lwXLoc))) rfl rfl rfl)
  iapply pl_assign
  ihave Hply := iwp_evalPlace_local (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled, unwind_payloads := [] }
    env lwYLoc (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)) lwI32Ty yPtr rfl rfl rfl $$ []
  · itrivial
  iapply wpi_wand $$ Hply
  iintro %res_y %hres_y
  rcases res_y with ⟨⟨py, tyy⟩, th_py⟩
  injection hres_y with hpt hthpy; injection hpt with hp_eq hty_eq
  subst hp_eq hty_eq hthpy
  ieval (dsimp only)
  ihave Hldx := iwp_evalValue_load_local_noSafePtrs (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled, unwind_payloads := [] }
    env (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)) lwXLoc lwI32Ty xPtr (.own 1) (.Int 42)
    rfl rfl rfl (pl_i32Ty_wf_any env.prog) pl_i32_noSafe $$ HxPts
  iapply wpi_wand $$ Hldx
  iintro %res_lx ⟨%hres_lx, HxPts⟩
  rcases res_lx with ⟨⟨vlx, tylx⟩, th_lx⟩
  injection hres_lx with hvt hthlx; injection hvt with hv_eq hty_eq
  subst hv_eq hty_eq hthlx
  ieval (dsimp only)
  isplitr; · ipureintro; exact ⟨rfl, pl_widePtrWf, pl_i32Ty_wf_any env.prog⟩
  isplitl [HyU]; · iexact HyU
  isplitr; · iapply pl_valValid_42; itrivial
  iintro _
  iexists [], (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkLwThread_succ 3 4 _ rfl]
  -- Step 5: stmt 4: StorageDead lwXLoc
  icases (pl_place_pts_to_slice env xId .Stack xPtr plSz4 plAl4 (.Int 42) lwI32Ty rfl rfl)
    $$ [HxPts] with ⟨%bs_x, %hlen_x, HxSlice2⟩
  · isplitr; · iexact HxInfo
    iexact HxPts
  iapply (pl_step_stmt env (mkLwFrame 4 (mkLwLocs3 retPtr xPtr yPtr)) lwBb0Block (.StorageDead lwXLoc) rfl rfl rfl)
  ihave Hsdx := iwp_evalStatement_storageDead (threadWP env TermOkModLeakPost) NoErrPost 0
    { stack := [mkLwFrame 4 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled, unwind_payloads := [] }
    env [] (mkLwFrame 4 (mkLwLocs3 retPtr xPtr yPtr))
    lwXLoc lwI32Ty plSz4 plAl4 xPtr (mkLwLocs1Y retPtr yPtr) xId bs_x
    rfl rfl rfl rfl rfl hlen_x $$ [HxAlive HxSlice2]
  · isplitr; · iexact HxInfo
    isplitl [HxAlive]; · iexact HxAlive
    iexact HxSlice2
  iapply wpi_wand $$ Hsdx
  iintro %th_sdx %hthsdx; subst hthsdx
  iexists [], (mkLwFrame 4 (mkLwLocs1Y retPtr yPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [mkLwThread_succ 4 5 _ rfl]
  -- Step 6: terminator: Exit
  iapply (pl_exit_step env (mkLwFrame 5 (mkLwLocs1Y retPtr yPtr))
    lwBb0Block lwRetLoc retPtr lwBb0 rfl rfl rfl rfl rfl)
  itrivial

/-- Closed, parameter-free `IrisITree` adequacy for `langWpShowcaseProg` (`Machine.step`). -/
theorem langWpShowcaseProg_iris_safe_step :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem X86_64) langWpShowcaseProg () .Stdout .Stderr).run :=
  minirust_iris_verify_step langWpShowcaseProg langWpShowcaseProg_initOk
    (fun m₀ start_fn _ret_ty t₀ retPtr _retId => by
      iintro ⟨%hpost, _⟩
      have hsf : start_fn = lwMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : langWpShowcaseProg.functions.get langWpShowcaseProg.start = some lwMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = mkLwThread 0 (mkLwLocs1 retPtr) := by
        cases t₀
        have hst := hpost.t0_state_eq
        have hsk := hpost.t0_stack_eq
        have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw
        rw [hst, hsk, huw, hsf]
        rfl
      rw [ht0]
      iapply (lw_thread_wp m₀.toGlobalEnv retPtr); itrivial)

/-- Closed, parameter-free `IrisITree` adequacy for `langWpShowcaseProg` (`Machine.SafeProgramModLeak`). -/
theorem langWpShowcaseProg_iris_safe_modLeak :
    Machine.SafeProgramModLeak (BasicMem X86_64) langWpShowcaseProg () :=
  langWpShowcaseProg_iris_safe_step

end LangWpShowcase

end MiniRust.Iris
