/-
  LLBC Expression & Statement Value-Level Weakest Preconditions (`LLBC/ExprValWP.lean`).

  Wave 3B Part 1: re-exports `Proofs.LLBC.ExprValCoreWP` (Sections 2–4: `locOwn`-level
  `Move`/`Copy`/pointer-peek `Load`, fresh-place borrowing, `Assign`/`Deinit`/`GetDiscriminant`)
  and provides **Section 5**: polymorphic `ConstInst`, `ValueListInst`, and `ValueInst`
  (`lowerConst?` / `lowerValueList?` / `lowerValue?` / `lowerUnOpExpr?` / `lowerBinOpExpr?`)
  wrappers over `κ.monoEnv`.
-/
import Proofs.LLBC.ExprValCoreWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 5: Polymorphic `ConstInst`, `ValueListInst`, & `ValueInst` Wrappers -/

section PolyConstAndValueWrappers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### 5.1 `ConstInst` Wrappers -/

private theorem lval_constInst_loadGlobal_core (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T))
    (gName : GlobalName) (ty : Ty)
    (basePtr : ThinPointer (BasicProvenance Unit)) (tyLay : LayoutStrategy) (tyAlign : Align)
    (dq : DFrac) (v_g : MrValue) (D : IProp GF)
    (hmk : ty.metaKind = .None)
    (hptr : pc.env.global_ptrs.get gName = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : ty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v_g ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    live_place_pts T pc.env resPlace dq v_g ty -∗
    D -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self
      (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
        (.Ptr (.Raw .None))) ty))
      (fun mv mty => iprop(⌜mv = v_g ∧ mty = ty⌝ ∗
        live_place_pts T pc.env resPlace dq v_g ty ∗ D)) := by
  intro resPlace
  iintro Hpts HD
  iapply (lval_load_live κ γt γf SpawnOblig TermPost tid self _ _
    iprop(live_place_pts T pc.env resPlace dq v_g ty ∗ D) ?_)
  · iintro ⟨Hpts', HD'⟩
    rw [← hmk]
    have hpl : (emp : IProp GF) ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F F self
          (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
            (.Ptr (.Raw ty.metaKind))) ty)
          (fun p mty => iprop(⌜p = resPlace ∧ mty = ty⌝)) :=
      lplace_global κ γt γf SpawnOblig NoErrPost tid self gName ty basePtr tyLay tyAlign hptr hinb hlay hal
    iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F₁ := F) (F₂ := F)
      (Φ := fun p mty => iprop(⌜p = resPlace ∧ mty = ty⌝))) $$ [Hpts' HD'] []
    · iintro %p %mty ⟨%hp, %hmty⟩
      subst hp hmty
      iexists dq, v_g, D
      isplitr; · ipureintro; exact ⟨hwf, hDeref⟩
      isplitl [Hpts']; · iexact Hpts'
      isplitl [HD']; · iexact HD'
      iintro ⟨Hpts'', HD''⟩; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hpts'' HD''
    · iapply hpl; itrivial
  · iframe Hpts HD

theorem lval_constInst_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {b : Bool} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Bool b) ty mvExpr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Bool b ∧ mty = .Bool⌝)) := by
  cases hc with
  | bool => exact lval_const_bool κ γt γf SpawnOblig TermPost tid self b .Bool

theorem lval_constInst_intPlain (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {v : Int} {it : IntType} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Int v it) ty mvExpr)
    (hnp : ∀ t p, ty ≠ .PatternedPrim t p) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int v ∧ mty = ty⌝)) := by
  cases hc with
  | intPlain => exact lval_const_int κ γt γf SpawnOblig TermPost tid self v ty
  | intPatterned => exact absurd rfl (hnp _ _)

theorem lval_constInst_intPatterned (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {v : Int} {it innerTy : IntType} {niches : SpecList (Int × Int)} {al : Align}
    {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Int v it)
      (.PatternedPrim (.Int innerTy) (.PatternedInt niches)) mvExpr)
    (hal : innerTy.align T = .ret al)
    (hrep : innerTy.canRepresent v = true)
    (hniche : niches.any (fun (s, e) => s ≤ v && v < e) = false) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty =>
          iprop(⌜mv = .Int v ∧ mty = .PatternedPrim (.Int innerTy) (.PatternedInt niches)⌝)) := by
  cases hc with
  | intPlain _ _ _ hnp => exact absurd rfl (hnp _ _)
  | intPatterned _ _ _ _ innerTy' hinner =>
    dsimp only at hinner; cases hinner
    refine lval_cast_transmute_int_to_patterned κ γt γf SpawnOblig TermPost tid self innerTy niches
      (.Constant (.Int v) (.Int innerTy)) _ _ ?_
    iintro _
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mv mty => iprop(⌜mv = .Int v ∧ mty = .Int innerTy⌝)))
    · iintro %mv %mty ⟨%hmv, %hmty⟩
      iexists v, al
      isplitr; · ipureintro; exact ⟨hmv, hmty, hal, hrep, hniche⟩
      ipureintro; exact ⟨rfl, rfl⟩
    · iapply (lval_const_int κ γt γf SpawnOblig NoErrPost tid self v (.Int innerTy))
      itrivial

theorem lval_constInst_varBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {vid : Nat} {n : Int} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Var 0 vid) .Bool mvExpr)
    (hget : κ.monoEnv.constArgs[vid]? = some n) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Bool (n != 0) ∧ mty = .Bool⌝)) := by
  cases hc with
  | varBool _ n' hget' =>
    rw [hget] at hget'; injection hget' with hn; subst hn
    exact lval_const_bool κ γt γf SpawnOblig TermPost tid self (n != 0) .Bool
  | varNonBool _ _ _ hne => exact absurd rfl hne

theorem lval_constInst_varNonBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {vid : Nat} {n : Int} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Var 0 vid) ty mvExpr)
    (hne : ty ≠ .Bool) (hnp : ∀ t p, ty ≠ .PatternedPrim t p)
    (hget : κ.monoEnv.constArgs[vid]? = some n) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int n ∧ mty = ty⌝)) := by
  cases hc with
  | varBool => exact absurd rfl hne
  | varNonBool _ n' _ _ _ hget' =>
    rw [hget] at hget'; injection hget' with hn; subst hn
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self n ty
  | varPatterned => exact absurd rfl (hnp _ _)

theorem lval_constInst_varPatterned (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {vid : Nat} {n : Int} {innerTy : IntType}
    {niches : SpecList (Int × Int)} {al : Align} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Var 0 vid)
      (.PatternedPrim (.Int innerTy) (.PatternedInt niches)) mvExpr)
    (hget : κ.monoEnv.constArgs[vid]? = some n)
    (hal : innerTy.align T = .ret al)
    (hrep : innerTy.canRepresent n = true)
    (hniche : niches.any (fun (s, e) => s ≤ n && n < e) = false) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty =>
          iprop(⌜mv = .Int n ∧ mty = .PatternedPrim (.Int innerTy) (.PatternedInt niches)⌝)) := by
  cases hc with
  | varNonBool _ _ _ _ hnp => exact absurd rfl (hnp _ _)
  | varPatterned _ n' _ _ innerTy' hinner hget' =>
    dsimp only at hinner; cases hinner
    rw [hget] at hget'; injection hget' with hn; subst hn
    refine lval_cast_transmute_int_to_patterned κ γt γf SpawnOblig TermPost tid self innerTy niches
      (.Constant (.Int n) (.Int innerTy)) _ _ ?_
    iintro _
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mv mty => iprop(⌜mv = .Int n ∧ mty = .Int innerTy⌝)))
    · iintro %mv %mty ⟨%hmv, %hmty⟩
      iexists n, al
      isplitr; · ipureintro; exact ⟨hmv, hmty, hal, hrep, hniche⟩
      ipureintro; exact ⟨rfl, rfl⟩
    · iapply (lval_const_int κ γt γf SpawnOblig NoErrPost tid self n (.Int innerTy))
      itrivial

theorem lval_constInst_sizeOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {sz : Int} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.SizeOf pty) ty mvExpr)
    (hres : resolveConstInt? T pc.bundle κ.monoEnv (.SizeOf pty) = .ok sz) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int sz ∧ mty = ty⌝)) := by
  cases hc with
  | sizeOf _ sz' _ hres' =>
    rw [hres] at hres'; injection hres' with hsz; subst hsz
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self sz ty

theorem lval_constInst_alignOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {al : Int} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AlignOf pty) ty mvExpr)
    (hres : resolveConstInt? T pc.bundle κ.monoEnv (.AlignOf pty) = .ok al) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int al ∧ mty = ty⌝)) := by
  cases hc with
  | alignOf _ al' _ hres' =>
    rw [hres] at hres'; injection hres' with hal; subst hal
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self al ty

theorem lval_constInst_offsetOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {adtTy : PolyTyId} {vIdx? : Option Nat} {fIdx : Nat}
    {off : Int} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.OffsetOf adtTy vIdx? fIdx) ty mvExpr)
    (hres : resolveConstInt? T pc.bundle κ.monoEnv (.OffsetOf adtTy vIdx? fIdx) = .ok off) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int off ∧ mty = ty⌝)) := by
  cases hc with
  | offsetOf _ _ _ off' _ hres' =>
    rw [hres] at hres'; injection hres' with hoff; subst hoff
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self off ty

theorem lval_constInst_fnPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {funId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.FnPtr funId tArgs cArgs trArgs) ty mvExpr)
    (hptr : ∀ fnName,
      CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv
        (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName) →
      ∃ fnPtr, pc.env.fn_ptrs.get fnName = some fnPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(∃ fnName fnPtr,
          ⌜CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv
              (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName) ∧
            pc.env.fn_ptrs.get fnName = some fnPtr ∧
            mv = .Ptr (fnPtr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | fnPtr _ _ _ _ _ fnName hcal =>
    obtain ⟨fnPtr, hfn⟩ := hptr fnName hcal
    iintro Hemp
    ihave H := lval_const_fnPointer κ γt γf SpawnOblig TermPost tid self fnName ty fnPtr hfn $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists fnName, fnPtr
    ipureintro; exact ⟨hcal, hfn, hmv, hmty⟩

theorem lval_constInst_traitFnPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {tr mid : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {selfTy? : Option PolyTyId} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.TraitFnPtr tr mid tArgs cArgs trArgs selfTy?) ty mvExpr)
    (hptr : ∀ fnName,
      CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv
        (.Trait tr mid tArgs cArgs trArgs selfTy?) (some fnName) →
      ∃ fnPtr, pc.env.fn_ptrs.get fnName = some fnPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(∃ fnName fnPtr,
          ⌜CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv
              (.Trait tr mid tArgs cArgs trArgs selfTy?) (some fnName) ∧
            pc.env.fn_ptrs.get fnName = some fnPtr ∧
            mv = .Ptr (fnPtr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | traitFnPtr _ _ _ _ _ _ _ fnName hcal =>
    obtain ⟨fnPtr, hfn⟩ := hptr fnName hcal
    iintro Hemp
    ihave H := lval_const_fnPointer κ γt γf SpawnOblig TermPost tid self fnName ty fnPtr hfn $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists fnName, fnPtr
    ipureintro; exact ⟨hcal, hfn, hmv, hmty⟩

theorem lval_constInst_ptrNoProv (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {addr : Int} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.PtrNoProvenance addr) ty mvExpr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty =>
          let ptr : MrThinPtr := { addr := addr, provenance := none }
          iprop(⌜mv = .Ptr (ptr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | ptrNoProv => exact lval_const_ptrWithoutProvenance κ γt γf SpawnOblig TermPost tid self addr ty

theorem lval_constInst_globalRef (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {ty : Ty} {mvExpr : ValueExpr}
    {basePtr : ThinPointer (BasicProvenance Unit)} {tyLay : LayoutStrategy} {tyAlign : Align}
    {dq : DFrac} {v_g : MrValue} {D : IProp GF}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GlobalRef declId tArgs cArgs) ty mvExpr)
    (hptr : pc.env.global_ptrs.get ⟨mkName declId⟩ = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : ty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v_g ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    live_place_pts T pc.env resPlace dq v_g ty -∗
    D -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self mvExpr
      (fun mv mty => iprop(⌜mv = v_g ∧ mty = ty⌝ ∗
        live_place_pts T pc.env resPlace dq v_g ty ∗ D)) := by
  cases hc with
  | globalRef _ _ _ _ gName hmk _ hgname =>
    subst hgname
    exact lval_constInst_loadGlobal_core κ γt γf SpawnOblig TermPost tid self ⟨mkName declId⟩ ty
      basePtr tyLay tyAlign dq v_g D hmk hptr hinb hlay hal hwf hDeref

theorem lval_constInst_vtablePtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {globalId tid' : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.VTablePtr globalId tid' tArgs cArgs trArgs) ty mvExpr)
    (hptr : ∀ vtName vt, pc.env.prog.vtables.get vtName = some vt →
      ∃ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(∃ vtEnv vtName vt vtPtr,
          ⌜(∃ rTys mConsts rTrs,
              tArgs.mapM (resolvePoly? T pc.bundle κ.monoEnv · true) = .ok rTys ∧
              cArgs.mapM (resolveConstInt? T pc.bundle κ.monoEnv) = .ok mConsts ∧
              trArgs.mapM (resolveTraitRef? T pc.bundle κ.monoEnv) = .ok rTrs ∧
              vtEnv.tyArgs = rTys ∧ vtEnv.constArgs = mConsts ∧ vtEnv.traitArgs = rTrs) ∧
            tbl.vtOfKey { globalId, env := vtEnv } = some vtName ∧
            pc.env.prog.vtables.get vtName = some vt ∧
            pc.env.vtable_ptrs.get vtName = some vtPtr ∧
            mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | vtablePtr _ _ _ _ _ vtEnv _ vtName vt hvtEnv hvtKey hprog =>
    obtain ⟨vtPtr, hvptr⟩ := hptr vtName vt hprog
    iintro Hemp
    ihave H := lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hvptr $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists vtEnv, vtName, vt, vtPtr
    ipureintro; exact ⟨hvtEnv, hvtKey, hprog, hvptr, hmv, hmty⟩

theorem lval_constInst_traitVtablePtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {trId tid' : Nat} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.TraitVTablePtr trId tid') ty mvExpr)
    (hptr : ∀ vtName vt, pc.env.prog.vtables.get vtName = some vt →
      ∃ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(∃ implId vtEnv vtName vt vtPtr,
          ⌜resolveTraitRef? T pc.bundle κ.monoEnv trId =
              .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) ∧
            ((∃ timpl vtGid, findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.vtableGlobalId = some vtGid ∧
                tbl.vtOfKey { globalId := vtGid, env := vtEnv } = some vtName) ∨
              (∃ timpl, findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.vtableGlobalId = none ∧
                tbl.synthVtOf implId vtEnv = some vtName)) ∧
            pc.env.prog.vtables.get vtName = some vt ∧
            pc.env.vtable_ptrs.get vtName = some vtPtr ∧
            mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | traitVtablePtrImpl _ _ implId vtEnv _ vtGid vtName vt htr hsome hvtKey hprog =>
    obtain ⟨timpl, hfind, hgid⟩ := hsome
    obtain ⟨vtPtr, hvptr⟩ := hptr vtName vt hprog
    iintro Hemp
    ihave H := lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hvptr $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists implId, vtEnv, vtName, vt, vtPtr
    ipureintro
    exact ⟨htr, Or.inl ⟨timpl, vtGid, hfind, hgid, hvtKey⟩, hprog, hvptr, hmv, hmty⟩
  | traitVtablePtrSynth _ _ implId vtEnv _ vtName vt htr hnone hsynthKey hprog =>
    obtain ⟨timpl, hfind, hnone'⟩ := hnone
    obtain ⟨vtPtr, hvptr⟩ := hptr vtName vt hprog
    iintro Hemp
    ihave H := lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hvptr $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists implId, vtEnv, vtName, vt, vtPtr
    ipureintro
    exact ⟨htr, Or.inr ⟨timpl, hfind, hnone', hsynthKey⟩, hprog, hvptr, hmv, hmty⟩

theorem lval_constInst_traitVtablePtrImpl (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {trId tid' : Nat} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.TraitVTablePtr trId tid') ty mvExpr)
    (himpl : ∃ implId implTys implConsts implTrs timpl vtGid,
      resolveTraitRef? T pc.bundle κ.monoEnv trId = .ok (.Impl implId implTys implConsts implTrs) ∧
      findTraitImpl? pc.bundle implId = .ok timpl ∧
      timpl.vtableGlobalId = some vtGid)
    (hptr : ∀ vtName vt, pc.env.prog.vtables.get vtName = some vt →
      ∃ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(∃ implId vtEnv vtGid vtName vt vtPtr,
          ⌜resolveTraitRef? T pc.bundle κ.monoEnv trId =
              .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) ∧
            (∃ timpl, findTraitImpl? pc.bundle implId = .ok timpl ∧
              timpl.vtableGlobalId = some vtGid) ∧
            tbl.vtOfKey { globalId := vtGid, env := vtEnv } = some vtName ∧
            pc.env.prog.vtables.get vtName = some vt ∧
            pc.env.vtable_ptrs.get vtName = some vtPtr ∧
            mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | traitVtablePtrImpl _ _ implId vtEnv _ vtGid vtName vt htr hsome hvtKey hprog =>
    obtain ⟨vtPtr, hvptr⟩ := hptr vtName vt hprog
    iintro Hemp
    ihave H := lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hvptr $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists implId, vtEnv, vtGid, vtName, vt, vtPtr
    ipureintro; exact ⟨htr, hsome, hvtKey, hprog, hvptr, hmv, hmty⟩
  | traitVtablePtrSynth _ _ implId' vtEnv' _ _ _ htr' hnone' =>
    obtain ⟨implId, _, _, _, timpl, vtGid, htr, hfind, hsome⟩ := himpl
    obtain ⟨timpl', hfind', hnone⟩ := hnone'
    rw [htr] at htr'; injection htr' with himpl_eq
    injection himpl_eq with hid _ _ _
    subst hid
    rw [hfind] at hfind'; injection hfind' with htimpl
    subst htimpl
    rw [hsome] at hnone; cases hnone

theorem lval_constInst_traitVtablePtrSynth (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {trId tid' : Nat} {ty : Ty} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.TraitVTablePtr trId tid') ty mvExpr)
    (hsynth : ∃ implId implTys implConsts implTrs timpl,
      resolveTraitRef? T pc.bundle κ.monoEnv trId = .ok (.Impl implId implTys implConsts implTrs) ∧
      findTraitImpl? pc.bundle implId = .ok timpl ∧
      timpl.vtableGlobalId = none)
    (hptr : ∀ vtName vt, pc.env.prog.vtables.get vtName = some vt →
      ∃ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(∃ implId vtEnv vtName vt vtPtr,
          ⌜resolveTraitRef? T pc.bundle κ.monoEnv trId =
              .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) ∧
            (∃ timpl, findTraitImpl? pc.bundle implId = .ok timpl ∧
              timpl.vtableGlobalId = none) ∧
            tbl.synthVtOf implId vtEnv = some vtName ∧
            pc.env.prog.vtables.get vtName = some vt ∧
            pc.env.vtable_ptrs.get vtName = some vtPtr ∧
            mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  cases hc with
  | traitVtablePtrImpl _ _ implId' vtEnv' _ _ _ _ htr' hsome' =>
    obtain ⟨implId, _, _, _, timpl, htr, hfind, hnone⟩ := hsynth
    obtain ⟨timpl', hfind', hsome⟩ := hsome'
    rw [htr] at htr'; injection htr' with himpl_eq
    injection himpl_eq with hid _ _ _
    subst hid
    rw [hfind] at hfind'; injection hfind' with htimpl
    subst htimpl
    rw [hnone] at hsome; cases hsome
  | traitVtablePtrSynth _ _ implId vtEnv _ vtName vt htr hnone hsynthKey hprog =>
    obtain ⟨vtPtr, hvptr⟩ := hptr vtName vt hprog
    iintro Hemp
    ihave H := lval_const_vtablePointer_pure κ γt γf SpawnOblig TermPost tid self vtName ty vtPtr hvptr $$ Hemp
    iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
    iintro %mv %mty ⟨%hmv, %hmty⟩
    iexists implId, vtEnv, vtName, vt, vtPtr
    ipureintro; exact ⟨htr, hnone, hsynthKey, hprog, hvptr, hmv, hmty⟩

theorem lval_constInst_traitConstEvalBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {trId cid : Nat} {n : Int} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.TraitConst trId cid) .Bool mvExpr)
    (heval : ∃ implId implTys implConsts implTrs timpl gref g,
      resolveTraitRef? T pc.bundle κ.monoEnv trId = .ok (.Impl implId implTys implConsts implTrs) ∧
      findTraitImpl? pc.bundle implId = .ok timpl ∧
      timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
      pc.bundle.globals.find? (·.id == gref.2.declId) = some g ∧
      g.bytes = none ∧
      evalSizedTypePropInt? T g.name implTys .Bool = some n) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Bool (n != 0) ∧ mty = .Bool⌝)) := by
  obtain ⟨implId, implTys, implConsts, implTrs, timpl, gref, g, htr, hfind, hcfind, hgfind, hbytes, hev⟩ := heval
  cases hc with
  | traitConstEvalBool _ _ n' hex =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', _, hev'⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1 h2; subst h1 h2
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    rcases hev' with ⟨_, _, hev''⟩
    rw [hev] at hev''; injection hev'' with hn; subst hn
    exact lval_const_bool κ γt γf SpawnOblig TermPost tid self (n != 0) .Bool
  | traitConstEvalNonBool _ _ _ _ hne => exact absurd rfl hne
  | traitConstGlobal _ _ _ _ _ hex =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', hsome, _⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1; subst h1
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    simp [hbytes] at hsome

theorem lval_constInst_traitConstEvalNonBool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {trId cid : Nat} {ty : Ty} {n : Int} {mvExpr : ValueExpr}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.TraitConst trId cid) ty mvExpr)
    (hne : ty ≠ .Bool)
    (heval : ∃ implId implTys implConsts implTrs timpl gref g,
      resolveTraitRef? T pc.bundle κ.monoEnv trId = .ok (.Impl implId implTys implConsts implTrs) ∧
      findTraitImpl? pc.bundle implId = .ok timpl ∧
      timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
      pc.bundle.globals.find? (·.id == gref.2.declId) = some g ∧
      g.bytes = none ∧
      evalSizedTypePropInt? T g.name implTys ty = some n) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int n ∧ mty = ty⌝)) := by
  obtain ⟨implId, implTys, implConsts, implTrs, timpl, gref, g, htr, hfind, hcfind, hgfind, hbytes, hev⟩ := heval
  cases hc with
  | traitConstEvalBool => exact absurd rfl hne
  | traitConstEvalNonBool _ _ _ n' _ hex =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', _, hev'⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1 h2; subst h1 h2
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    rcases hev' with ⟨_, _, hev''⟩
    rw [hev] at hev''; injection hev'' with hn; subst hn
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self n ty
  | traitConstGlobal _ _ _ _ _ hex =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', hsome, _⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1; subst h1
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    simp [hbytes] at hsome

theorem lval_constInst_traitConstGlobal (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {trId cid : Nat} {ty : Ty} {grefId : Nat} {mvExpr : ValueExpr}
    {basePtr : ThinPointer (BasicProvenance Unit)} {tyLay : LayoutStrategy} {tyAlign : Align}
    {dq : DFrac} {v_g : MrValue} {D : IProp GF}
    (hc : ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv (.TraitConst trId cid) ty mvExpr)
    (hglob : ∃ implId implTys implConsts implTrs timpl gref g,
      resolveTraitRef? T pc.bundle κ.monoEnv trId = .ok (.Impl implId implTys implConsts implTrs) ∧
      findTraitImpl? pc.bundle implId = .ok timpl ∧
      timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
      pc.bundle.globals.find? (·.id == gref.2.declId) = some g ∧
      g.bytes.isSome = true ∧
      grefId = gref.2.declId)
    (hptr : pc.env.global_ptrs.get ⟨mkName grefId⟩ = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : ty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v_g ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    live_place_pts T pc.env resPlace dq v_g ty -∗
    D -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self mvExpr
      (fun mv mty => iprop(⌜mv = v_g ∧ mty = ty⌝ ∗
        live_place_pts T pc.env resPlace dq v_g ty ∗ D)) := by
  obtain ⟨implId, implTys, implConsts, implTrs, timpl, gref, g, htr, hfind, hcfind, hgfind, hsome, hgid⟩ := hglob
  cases hc with
  | traitConstEvalBool _ _ _ hex =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', hnone, _⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1; subst h1
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    simp [hnone] at hsome
  | traitConstEvalNonBool _ _ _ _ _ hex =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', hnone, _⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1; subst h1
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    simp [hnone] at hsome
  | traitConstGlobal _ _ _ grefId' gName hex hmk _ hgname =>
    obtain ⟨implId', implTys', implConsts', implTrs', timpl', gref', g',
      htr', hfind', hcfind', hgfind', _, hgid'⟩ := hex
    rw [htr] at htr'; injection htr' with heq; injection heq with h1; subst h1
    rw [hfind] at hfind'; injection hfind' with htimpl; subst htimpl
    rw [hcfind] at hcfind'; injection hcfind' with hgref; subst hgref
    rw [hgfind] at hgfind'; injection hgfind' with hg; subst hg
    have hid_eq : grefId' = grefId := hgid'.trans hgid.symm
    subst hid_eq hgname
    exact lval_constInst_loadGlobal_core κ γt γf SpawnOblig TermPost tid self ⟨mkName grefId'⟩ ty
      basePtr tyLay tyAlign dq v_g D hmk hptr hinb hlay hal hwf hDeref

/-! ### 5.2 `ValueListInst` & `ValueInst` Wrappers -/

theorem lvalList_valueListInst_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {mvsExpr : List ValueExpr}
    (hvs : ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv [] mvsExpr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F F self mvsExpr
        (fun vals => iprop(⌜vals = []⌝)) := by
  cases hvs with
  | nil => exact LValListWP_nil κ γt γf SpawnOblig TermPost tid self

theorem lvalList_valueListInst_cons (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {v : PolyValueExpr} {vs : List PolyValueExpr} {mvsExpr : List ValueExpr}
    (hvs : ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv (v :: vs) mvsExpr)
    (Φ : List MrValue → IProp GF) (P : IProp GF)
    (hstep : ∀ mv mvs,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv v mv →
      ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv vs mvs →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mv
          (fun val _ =>
            LValListWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mvs
              (fun vals => Φ (val :: vals)))) :
    P ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self mvsExpr Φ := by
  cases hvs with
  | cons _ _ mv mvs hvi hvs' =>
    exact LValListWP_cons κ γt γf SpawnOblig TermPost tid self mv mvs Φ P (hstep mv mvs hvi hvs')

theorem lval_valueInst_constantEnumInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {disc : Int} {it : IntType} {pty : PolyTyId}
    {variants : SpecMap Int Variant} {dt : IntType} {d : Discriminator} {sz : Size} {al : Align}
    {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Constant (.Int disc it) pty) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Enum variants dt d sz al)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Variant disc (.Tuple []) ∧ mty = .Enum variants dt d sz al⌝)) := by
  cases hv with
  | constantEnumInt _ _ _ variants' dt' d' sz' al' var hres' =>
    rw [hres] at hres'; injection hres' with heq; injection heq with h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    refine lval_variant κ γt γf SpawnOblig TermPost tid self disc (.Tuple [] var.ty)
      (.Enum variants dt d sz al) _ _ ?_
    refine lval_tuple κ γt γf SpawnOblig NoErrPost tid self [] var.ty _ _ ?_
    iintro _
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
    · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
    · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
      itrivial
  | constantUnitInt _ _ _ _ _ hres' =>
    rw [hres] at hres'; cases hres'
  | constant _ _ mTy' _ hres' hnot =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨hnotE, _⟩ | ⟨hnotInt, _⟩
    · exact absurd rfl (hnotE variants dt d sz al)
    · exact absurd rfl (hnotInt disc it)

theorem lval_valueInst_constantEnumVar (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {vid : Nat} {disc : Int} {pty : PolyTyId}
    {variants : SpecMap Int Variant} {dt : IntType} {d : Discriminator} {sz : Size} {al : Align}
    {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Constant (.Var 0 vid) pty) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Enum variants dt d sz al))
    (hget : κ.monoEnv.constArgs[vid]? = some disc) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Variant disc (.Tuple []) ∧ mty = .Enum variants dt d sz al⌝)) := by
  cases hv with
  | constantEnumVar _ disc' _ variants' dt' d' sz' al' var hres' hget' =>
    rw [hres] at hres'; injection hres' with heq; injection heq with h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rw [hget] at hget'; injection hget' with hdisc; subst hdisc
    refine lval_variant κ γt γf SpawnOblig TermPost tid self disc (.Tuple [] var.ty)
      (.Enum variants dt d sz al) _ _ ?_
    refine lval_tuple κ γt γf SpawnOblig NoErrPost tid self [] var.ty _ _ ?_
    iintro _
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
    · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
    · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
      itrivial
  | constantUnitVar _ _ _ _ _ hres' =>
    rw [hres] at hres'; cases hres'
  | constant _ _ mTy' _ hres' hnot =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨hnotE, _⟩ | ⟨_, hnotVar⟩
    · exact absurd rfl (hnotE variants dt d sz al)
    · exact absurd rfl (hnotVar 0 vid)

theorem lval_valueInst_constantUnitInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {v : Int} {it : IntType} {pty : PolyTyId}
    {hl : TupleHeadLayout} {ut : Option Ty} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Constant (.Int v it) pty) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Tuple [] hl ut)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = .Tuple [] hl ut⌝)) := by
  cases hv with
  | constantEnumInt _ _ _ _ _ _ _ _ _ hres' =>
    rw [hres] at hres'; cases hres'
  | constantUnitInt _ _ _ hl' ut' hres' =>
    rw [hres] at hres'; injection hres' with heq; injection heq with _ h1 h2
    subst h1 h2
    refine lval_tuple κ γt γf SpawnOblig TermPost tid self [] (.Tuple [] hl ut) _ _ ?_
    iintro _
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
    · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
    · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
      itrivial
  | constant _ _ mTy' _ hres' hnot =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨_, hnotU⟩ | ⟨hnotInt, _⟩
    · exact absurd rfl (hnotU hl ut)
    · exact absurd rfl (hnotInt v it)

theorem lval_valueInst_constantUnitVar (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {depth vid : Nat} {pty : PolyTyId}
    {hl : TupleHeadLayout} {ut : Option Ty} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Constant (.Var depth vid) pty) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Tuple [] hl ut)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = .Tuple [] hl ut⌝)) := by
  cases hv with
  | constantEnumVar _ _ _ _ _ _ _ _ _ hres' =>
    rw [hres] at hres'; cases hres'
  | constantUnitVar _ _ _ hl' ut' hres' =>
    rw [hres] at hres'; injection hres' with heq; injection heq with _ h1 h2
    subst h1 h2
    refine lval_tuple κ γt γf SpawnOblig TermPost tid self [] (.Tuple [] hl ut) _ _ ?_
    iintro _
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
    · iintro %mvs %hmvs; subst hmvs; ipureintro; exact ⟨rfl, rfl⟩
    · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self)
      itrivial
  | constant _ _ mTy' _ hres' hnot =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨_, hnotU⟩ | ⟨_, hnotVar⟩
    · exact absurd rfl (hnotU hl ut)
    · exact absurd rfl (hnotVar depth vid)

theorem lval_valueInst_constant (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {c : PolyConst} {pty : PolyTyId} {mTy : Ty} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Constant c pty) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok mTy)
    (hnot : ((∀ variants dt d sz al, mTy ≠ .Enum variants dt d sz al) ∧
        (∀ hl ut, mTy ≠ .Tuple [] hl ut)) ∨
      ((∀ v it, c ≠ .Int v it) ∧ (∀ depth vid, c ≠ .Var depth vid)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hconst : ∀ mv,
      ConstInst T pc.bundle pc.env.prog tbl κ.monoEnv c mTy mv →
      P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mv Φ) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | constantEnumInt _ _ _ variants dt d sz al _ hres' =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨hnotE, _⟩ | ⟨hnotInt, _⟩
    · exact absurd rfl (hnotE variants dt d sz al)
    · exact absurd rfl (hnotInt _ _)
  | constantEnumVar _ _ _ variants dt d sz al _ hres' =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨hnotE, _⟩ | ⟨_, hnotVar⟩
    · exact absurd rfl (hnotE variants dt d sz al)
    · exact absurd rfl (hnotVar 0 _)
  | constantUnitInt _ _ _ hl ut hres' =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨_, hnotU⟩ | ⟨hnotInt, _⟩
    · exact absurd rfl (hnotU hl ut)
    · exact absurd rfl (hnotInt _ _)
  | constantUnitVar _ _ _ hl ut hres' =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    rcases hnot with ⟨_, hnotU⟩ | ⟨_, hnotVar⟩
    · exact absurd rfl (hnotU hl ut)
    · exact absurd rfl (hnotVar _ _)
  | constant _ _ mTy' _ hres' _ hc =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    exact hconst mvExpr hc

theorem lval_valueInst_tuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {elems : List PolyValueExpr} {pty : PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Tuple elems pty) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hvals : ∀ mElems mTy,
      resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok mTy →
      ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv elems mElems →
      P ⊢@{IProp GF}
        LValListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mElems
          (fun vals => Φ (.Tuple vals) mTy)) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | tuple _ _ mElems mTy hres hvs =>
    exact lval_tuple κ γt γf SpawnOblig TermPost tid self mElems mTy Φ P (hvals mElems mTy hres hvs)

theorem lvalList_replicate_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (mVal : ValueExpr) (Ψ : MrValue → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal
        (fun mv _ => iprop(Ψ mv ∗ P))) :
    ∀ k : Nat, P ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig NoErrPost tid E F F self (List.replicate k mVal)
        (fun vals => iprop(⌜vals.length = k⌝ ∗ listSep Ψ vals ∗ P))
  | 0 => by
    simp only [List.replicate_zero]
    iintro HP
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun vals => iprop(⌜vals = []⌝))) $$ [HP] []
    · iintro %vals %hvals; subst hvals
      isplitr; · ipureintro; exact rfl
      isplitr; · unfold listSep; itrivial
      iexact HP
    · iapply (LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self); itrivial
  | k + 1 => by
    simp only [List.replicate_succ]
    refine LValListWP_cons κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F) (F₃ := F)
      self mVal (List.replicate k mVal) _ _ ?_
    iintro HP
    ihave H1 := hval $$ HP
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
    iintro %mv %_ ⟨HΨ, HP'⟩
    ihave H2 := lvalList_replicate_acc κ γt γf SpawnOblig tid self mVal Ψ P hval k $$ HP'
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [HΨ] H2
    iintro %mvs ⟨%hlen, Hmvs, HP''⟩
    isplitr; · ipureintro; simp [hlen]
    isplitl [HΨ Hmvs]
    · simp only [listSep]; isplitl [HΨ]; iexact HΨ; iexact Hmvs
    · iexact HP''

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem listSep_eq_replicate {elemVal : MrValue} :
    ∀ (vals : List MrValue),
      listSep (GF := GF) (fun mv => iprop(⌜mv = elemVal⌝)) vals ⊢@{IProp GF}
        ⌜vals = List.replicate vals.length elemVal⌝
  | [] => by iintro _; ipureintro; rfl
  | v :: vs => by
    unfold listSep
    iintro ⟨%hv, Hvs⟩
    subst hv
    ihave %hvs := listSep_eq_replicate vs $$ Hvs
    ipureintro
    simpa [List.replicate_succ] using hvs

theorem lval_valueInst_repeat_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {val : PolyValueExpr} {count : PolyConst} {pty : PolyTyId}
    {n : Int} {mTy : Ty} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Repeat val count pty) mvExpr)
    (hresTy : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok mTy)
    (hresN : resolveConstInt? T pc.bundle κ.monoEnv count = .ok n)
    (Ψ : MrValue → IProp GF) (P : IProp GF)
    (hval : ∀ mVal,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv val mVal →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal
          (fun mv _ => iprop(Ψ mv ∗ P))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop((∃ vals,
          ⌜mv = .Tuple vals ∧ vals.length = n.toNat ∧ mty = mTy⌝ ∗ listSep Ψ vals) ∗ P)) := by
  cases hv with
  | «repeat» _ _ _ mVal n' mTy' hresTy' hresN' _ hvi =>
    rw [hresTy] at hresTy'; injection hresTy' with hmty; subst hmty
    rw [hresN] at hresN'; injection hresN' with hn; subst hn
    refine lval_tuple κ γt γf SpawnOblig TermPost tid self (List.replicate n.toNat mVal) mTy _ P ?_
    iintro HP
    ihave Hrep := lvalList_replicate_acc κ γt γf SpawnOblig tid (E := E) (F := F) self
      mVal Ψ P (hval mVal hvi) n.toNat $$ HP
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F) (F₂ := F)
      (Φ := fun mvs => iprop(⌜mvs.length = n.toNat⌝ ∗ listSep Ψ mvs ∗ P))) $$ [] Hrep
    iintro %vals ⟨%hlen, Hvals, HP'⟩
    isplitl [Hvals]
    · iexists vals
      isplitr; · ipureintro; exact ⟨rfl, hlen, rfl⟩
      iexact Hvals
    · iexact HP'

theorem lval_valueInst_repeat (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {val : PolyValueExpr} {count : PolyConst} {pty : PolyTyId}
    {n : Int} {mTy : Ty} {mvExpr : ValueExpr} {elemVal : MrValue}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Repeat val count pty) mvExpr)
    (hresTy : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok mTy)
    (hresN : resolveConstInt? T pc.bundle κ.monoEnv count = .ok n)
    (P : IProp GF)
    (hval : ∀ mVal,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv val mVal →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal
          (fun mv _ => iprop(⌜mv = elemVal⌝ ∗ P))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Tuple (List.replicate n.toNat elemVal) ∧ mty = mTy⌝ ∗ P)) := by
  iintro HP
  ihave Hacc := lval_valueInst_repeat_acc κ γt γf SpawnOblig TermPost tid self hv hresTy hresN
    (fun mv => iprop(⌜mv = elemVal⌝)) P hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hacc
  iintro %mv %mty ⟨⟨%vals, ⟨%hmv, %hlen, %hmty⟩, Hvals⟩, HP'⟩
  ihave %hrep := listSep_eq_replicate vals $$ Hvals
  rw [hlen] at hrep
  subst hrep
  isplitr; · ipureintro; exact ⟨hmv, hmty⟩
  iexact HP'

theorem lval_valueInst_repeat_pure (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {val : PolyValueExpr} {count : PolyConst} {pty : PolyTyId}
    {n : Int} {mTy : Ty} {mvExpr : ValueExpr} {elemVal : MrValue}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Repeat val count pty) mvExpr)
    (hresTy : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok mTy)
    (hresN : resolveConstInt? T pc.bundle κ.monoEnv count = .ok n)
    (hval : ∀ mVal,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv val mVal →
      (emp : IProp GF) ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal (fun mv _ => iprop(⌜mv = elemVal⌝))) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Tuple (List.replicate n.toNat elemVal) ∧ mty = mTy⌝)) := by
  iintro Hemp
  have hval' : ∀ mVal,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv val mVal →
      (emp : IProp GF) ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F F self mVal
          (fun mv _ => iprop(⌜mv = elemVal⌝ ∗ emp)) := by
    intro mVal hvi
    iintro Hemp'
    ihave H := hval mVal hvi $$ Hemp'
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H
    iintro %mv %_ %hmv
    isplitr
    · ipureintro; exact hmv
    · itrivial
  ihave H := lval_valueInst_repeat κ γt γf SpawnOblig TermPost tid self hv hresTy hresN emp hval' $$ Hemp
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] H
  iintro %mv %mty ⟨%hm, _⟩; ipureintro; exact hm

theorem lval_valueInst_variantTuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {adtId variantIdx : Nat} {elems : List PolyValueExpr}
    {enumTy pty : PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Variant adtId variantIdx (.Tuple elems pty) enumTy) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hvals : ∀ mEnumTy variantTy disc mElems,
      resolvePolyTy? T pc.bundle κ.monoEnv enumTy = .ok mEnumTy →
      variantDiscriminant? pc.bundle adtId variantIdx = .ok disc →
      (∃ variants dt d sz al var, mEnumTy = .Enum variants dt d sz al ∧
        variants.get disc = some var ∧ variantTy = var.ty) →
      ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv elems mElems →
      P ⊢@{IProp GF}
        LValListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mElems
          (fun vals => Φ (.Variant disc (.Tuple vals)) mEnumTy)) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | variantTuple _ _ _ _ _ mEnumTy variantTy disc mElems hres hdisc hex hvs =>
    refine lval_variant κ γt γf SpawnOblig TermPost tid self disc (.Tuple mElems variantTy) mEnumTy Φ P ?_
    exact lval_tuple κ γt γf SpawnOblig NoErrPost tid self mElems variantTy
      (fun v _ => Φ (.Variant disc v) mEnumTy) P (hvals mEnumTy variantTy disc mElems hres hdisc hex hvs)
  | variantOther _ _ _ _ _ _ _ hnotTup => exact absurd rfl (hnotTup elems pty)

theorem lval_valueInst_variantOther (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {adtId variantIdx : Nat} {data : PolyValueExpr}
    {enumTy : PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Variant adtId variantIdx data enumTy) mvExpr)
    (hnotTup : ∀ elems pty, data ≠ .Tuple elems pty)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hdata : ∀ mEnumTy disc mData,
      resolvePolyTy? T pc.bundle κ.monoEnv enumTy = .ok mEnumTy →
      variantDiscriminant? pc.bundle adtId variantIdx = .ok disc →
      (∃ variants dt d sz al var, mEnumTy = .Enum variants dt d sz al ∧
        variants.get disc = some var) →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv data mData →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mData
          (fun v _ => Φ (.Variant disc v) mEnumTy)) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | variantTuple _ _ elems _ pty => exact absurd rfl (hnotTup elems pty)
  | variantOther _ _ _ _ mEnumTy disc mData _ hres hdisc hex hvi =>
    exact lval_variant κ γt γf SpawnOblig TermPost tid self disc mData mEnumTy Φ P
      (hdata mEnumTy disc mData hres hdisc hex hvi)

theorem lval_valueInst_union (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (hwide : Target.WidePtrWf T)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {field : Nat} {expr : PolyValueExpr} {unionTy : PolyTyId}
    {fields : List (Offset × Ty)} {chunks : List (Offset × Size)} {size : Size} {align : Align}
    {offset : Offset} {expr_ty : Ty} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Union field expr unionTy) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv unionTy = .ok (.Union fields chunks size align))
    (hwf : (Ty.Union fields chunks size align).Wf T pc.env.prog)
    (hfget : fields[field]? = some (offset, expr_ty))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hexpr : ∀ mExpr,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv expr mExpr →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mExpr
          (fun v _ => iprop(
            val_valid T pc.env v expr_ty ∗
            (∀ (enc data1 : List ByteVal),
              ⌜expr_ty.encode T v = .ret enc ∧
                data1 = (List.replicate size.bytesNat .Uninit).take offset.bytesNat ++ enc ++
                  (List.replicate size.bytesNat .Uninit).drop (offset.bytesNat + enc.length)⌝ -∗
              (let chunkData := chunks.map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat
               iprop(val_valid T pc.env (.Union chunkData) (.Union fields chunks size align) -∗
                 Φ (.Union chunkData) (.Union fields chunks size align))))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | union _ _ _ mExpr mTy hres' hvi =>
    rw [hres] at hres'; injection hres' with heq; subst heq
    have hge : (0 : Int) ≤ Int.ofNat field := Int.natCast_nonneg field
    have hfget' : fields[(Int.ofNat field).toNat]? = some (offset, expr_ty) := by
      simpa only [Int.ofNat_eq_natCast, Int.toNat_natCast] using hfget
    exact lval_union κ γt γf hwide SpawnOblig TermPost tid self (Int.ofNat field) mExpr fields chunks
      size align offset expr_ty hwf hge hfget' Φ P (hexpr mExpr hvi)

/-! #### `GetDiscriminant` Wrappers -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem valueInst_getDiscriminant_inv (κ : InstCtx T GF pc sem) {tbl : MonoTables}
    {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al)) :
    ∃ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace ∧
      mvExpr = .GetDiscriminant mPlace := by
  cases hv with
  | getDiscriminant _ _ mPlace hpl => exact ⟨mPlace, hpl, rfl⟩
  | getDiscriminantNonEnum _ ptId mPt mPlace _ hres hnotEnum =>
    obtain ⟨variants, dt, d, sz, al, hEnum⟩ := hEnumTy ptId rfl
    rw [hres] at hEnum; injection hEnum with heq
    exact absurd heq (hnotEnum variants dt d sz al)

theorem lval_valueInst_getDiscriminant (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hdisc : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.GetDiscriminant mPlace) Φ) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact hdisc mPlace hpl

theorem lval_valueInst_getDiscriminant_loc
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p_sub ty_sub => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub rty_sub v_sub
              variants discr_ty disc size align,
            ⌜ty_sub = rty_sub.ty ∧
              rty_sub.ty = .Enum variants discr_ty disc size align ∧
              TyApp.TraitRefsWf T pc.env.prog t_sub ∧
              TyApp.resolve? T pc κ t_sub false 64 = .ok rty_sub ∧
              rty_sub.ty.Wf T pc.env.prog ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
              v_sub.hasOuterLoan = false ∧
              v_sub.hasNoBot = true ∧
              v_sub.hasNoOuterUnsafeCell = true ∧
              (rty_sub.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true)⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            live_place_inbounds T p_sub size ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
            (∀ (d : Int) (data : MrValue),
              locOwn (GF := GF) γf (.alloc id) pty v_loc -∗
              concretizesApp κ t_sub v_sub (.Variant d data) 64 -∗
              Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact lval_getDiscriminant_loc hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_getDiscriminant_loc_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p_sub ty_sub => iprop(∃ id pty v ba sz₀ al₀ rty_sub
              variants discr_ty disc size align,
            ⌜p_sub = stackPlace id ba ∧
              ty_sub = rty_sub.ty ∧
              rty_sub.ty = .Enum variants discr_ty disc size align ∧
              κ.resolvePoly? pty false 64 = .ok rty_sub ∧
              rty_sub.ty.Wf T pc.env.prog ∧
              size.bytesNat ≤ sz₀.bytesNat ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds ba .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (ba + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
              v.hasOuterLoan = false ∧
              v.hasNoBot = true ∧
              v.hasNoOuterUnsafeCell = true ∧
              (rty_sub.pointee.freeze = true ∨ v.hasNoOuterAdt = true)⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            live_place_inbounds T p_sub size ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            (∀ (d : Int) (data : MrValue),
              locOwn (GF := GF) γf (.alloc id) pty v -∗
              concretizesPoly κ pty v (.Variant d data) -∗
              Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact lval_getDiscriminant_loc_root hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P
    (hplace mPlace hpl)

theorem lval_valueInst_getDiscriminant_shr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p_sub ty_sub => iprop(∃ (q : Qp) (t_sub : TyApp) (rty_sub : ResolvedTy) (v_sh : LLBCVal)
              (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator)
              (size : Size) (align : Align),
            ⌜ty_sub = rty_sub.ty ∧
              rty_sub.ty = .Enum variants discr_ty disc size align ∧
              rty_sub.ty.Wf T pc.env.prog ∧
              IsShrCopyApp κ t_sub rty_sub ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_inbounds T p_sub size ∗
            (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
            (∀ (d : Int) (data : MrValue),
              (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
              concretizesApp κ t_sub v_sh (.Variant d data) 64 -∗
              (evalTyAppPreds κ t_sub).ownNoAddr γt v_sh -∗
              Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact lval_getDiscriminant_shr κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_getDiscriminant_loanShr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p_sub ty_sub => iprop(∃ (q : Qp) (ℓ : Loan) (t_sub : TyApp) (rty_sub : ResolvedTy)
              (v_sh : LLBCVal) (variants : SpecMap Int Variant) (discr_ty : IntType)
              (disc : Discriminator) (size : Size) (align : Align),
            ⌜ty_sub = rty_sub.ty ∧
              rty_sub.ty = .Enum variants discr_ty disc size align ∧
              rty_sub.ty.Wf T pc.env.prog ∧
              IsShrCopyApp κ t_sub rty_sub ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            (ℓ ↦addr p_sub) ∗
            live_place_inbounds T p_sub size ∗
            loanShrAppTok κ γt q ℓ t_sub v_sh ∗
            (∀ (d : Int) (data : MrValue),
              loanShrAppTok κ γt q ℓ t_sub v_sh -∗
              concretizesApp κ t_sub v_sh (.Variant d data) 64 -∗
              (evalTyAppPreds κ t_sub).ownNoAddr γt v_sh -∗
              Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact lval_getDiscriminant_loanShr κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_getDiscriminant_shr_acc
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p_sub ty_sub => iprop(∃ (q : Qp) (t_sub : TyApp) (rty_sub : ResolvedTy) (v_sh : LLBCVal)
              (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator)
              (size : Size) (align : Align),
            ⌜ty_sub = rty_sub.ty ∧
              rty_sub.ty = .Enum variants discr_ty disc size align ∧
              rty_sub.ty.Wf T pc.env.prog ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_inbounds T p_sub size ∗
            (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
            ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
              ∃ (dq : DFrac) (mv : MrValue),
                live_place_pts T pc.env p_sub dq mv rty_sub.ty ∗
                (∀ (d : Int) (data : MrValue),
                  ⌜mv = .Variant d data⌝ -∗
                  live_place_pts T pc.env p_sub dq (.Variant d data) rty_sub.ty -∗
                  (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
                  ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
                    Φ (.Int d) (.Int discr_ty))))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact lval_getDiscriminant_shr_acc κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_getDiscriminant_loanShr_acc
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {placeTy? : Option PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place placeTy?) mvExpr)
    (hEnumTy : ∀ ptId, placeTy? = some ptId →
      ∃ variants dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum variants dt d sz al))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p_sub ty_sub => iprop(∃ (q : Qp) (ℓ : Loan) (t_sub : TyApp) (rty_sub : ResolvedTy)
              (v_sh : LLBCVal) (variants : SpecMap Int Variant) (discr_ty : IntType)
              (disc : Discriminator) (size : Size) (align : Align),
            ⌜ty_sub = rty_sub.ty ∧
              rty_sub.ty = .Enum variants discr_ty disc size align ∧
              rty_sub.ty.Wf T pc.env.prog ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            (ℓ ↦addr p_sub) ∗
            live_place_inbounds T p_sub size ∗
            loanShrAppTok κ γt q ℓ t_sub v_sh ∗
            ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh -∗
              ∃ (dq : DFrac) (mv : MrValue),
                live_place_pts T pc.env p_sub dq mv rty_sub.ty ∗
                (∀ (d : Int) (data : MrValue),
                  ⌜mv = .Variant d data⌝ -∗
                  live_place_pts T pc.env p_sub dq (.Variant d data) rty_sub.ty -∗
                  (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sh ∗
                  (loanShrAppTok κ γt q ℓ t_sub v_sh -∗
                    Φ (.Int d) (.Int discr_ty))))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  obtain ⟨mPlace, hpl, rfl⟩ := valueInst_getDiscriminant_inv κ hv hEnumTy
  exact lval_getDiscriminant_loanShr_acc κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_getDiscriminantNonEnum (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {ptId : PolyTyId} {mPt : Ty} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.GetDiscriminant place (some ptId)) mvExpr)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok mPt)
    (hnotEnum : ∀ variants dt d sz al, mPt ≠ .Enum variants dt d sz al) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int 0 ∧ mty = .Int u8IntTy⌝)) := by
  cases hv with
  | getDiscriminant _ _ _ _ hex =>
    rcases hex with hnone | ⟨ptId', variants, dt, d, sz, al, hsome, hEnum⟩
    · cases hnone
    · cases hsome; rw [hres] at hEnum; injection hEnum with heq
      exact absurd heq (hnotEnum variants dt d sz al)
  | getDiscriminantNonEnum =>
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self 0 (.Int { signed := .Unsigned, size := ⟨1⟩ })

/-! #### `Load` Wrappers (`Move`, `Copy`, `&mut T`/`Box<T>` Pointer-Peek) -/

theorem lval_valueInst_load (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hload : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Load mPlace) Φ) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl => exact hload mPlace hpl

theorem lval_valueInst_load_move_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
            ⌜ty' = rty'.ty ∧
              TyApp.TraitRefsWf T pc.env.prog t' ∧
              TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
              rty'.ty.Wf T pc.env.prog ∧
              v_sub.hasOuterLoan = false ∧
              v_sub.hasNoBot = true ∧
              v_sub.hasNoOuterUnsafeCell = true ∧
              rty'.pointee.layout.isSized = true ∧
              (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
              (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                    (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            D ∗
            (∀ (mv : MrValue) (v' : LLBCVal),
              ⌜setHole v hole .bot = some v'⌝ -∗
              locOwn (GF := GF) γf (.alloc id) pty v' -∗
              concretizesApp κ t' v_sub mv 64 -∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
              D -∗
              Φ mv rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_move_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_move_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ rty D,
            ⌜p' = stackPlace id ba ∧
              ty' = rty.ty ∧
              κ.resolvePoly? pty false 64 = .ok rty ∧
              rty.ty.Wf T pc.env.prog ∧
              v.hasOuterLoan = false ∧
              v.hasNoBot = true ∧
              v.hasNoOuterUnsafeCell = true ∧
              rty.pointee.layout.isSized = true ∧
              (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) ∧
              (∀ mv, iprop(concretizesPoly κ pty v mv ∗
                  ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun () => iprop(concretizesPoly κ pty v mv ∗
                    ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            D ∗
            (∀ (mv : MrValue),
              locOwn (GF := GF) γf (.alloc id) pty .bot -∗
              concretizesPoly κ pty v mv -∗
              ownValNoAddr κ γt pty v -∗
              D -∗
              Φ mv rty.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_move_root hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_copy_hole
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub D,
            ⌜ty' = rty'.ty ∧
              TyApp.TraitRefsWf T pc.env.prog t' ∧
              TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
              rty'.ty.Wf T pc.env.prog ∧
              IsCopyApp κ t' ∧
              v_sub.hasOuterLoan = false ∧
              v_sub.hasNoBot = true ∧
              v_sub.hasNoOuterUnsafeCell = true ∧
              rty'.pointee.layout.isSized = true ∧
              (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
              (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                    (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            D ∗
            (∀ (mv : MrValue),
              locOwn (GF := GF) γf (.alloc id) pty v -∗
              concretizesApp κ t' v_sub mv 64 -∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
              D -∗
              Φ mv rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_copy_hole hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_copy_root
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ rty D,
            ⌜p' = stackPlace id ba ∧
              ty' = rty.ty ∧
              κ.resolvePoly? pty false 64 = .ok rty ∧
              rty.ty.Wf T pc.env.prog ∧
              IsCopyPoly κ pty ∧
              v.hasOuterLoan = false ∧
              v.hasNoBot = true ∧
              v.hasNoOuterUnsafeCell = true ∧
              rty.pointee.layout.isSized = true ∧
              (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) ∧
              (∀ mv, iprop(concretizesPoly κ pty v mv ∗
                  ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun () => iprop(concretizesPoly κ pty v mv ∗
                    ownValNoAddr κ γt pty v ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            D ∗
            (∀ (mv : MrValue),
              locOwn (GF := GF) γf (.alloc id) pty v -∗
              concretizesPoly κ pty v mv -∗
              ownValNoAddr κ γt pty v -∗
              D -∗
              Φ mv rty.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_copy_root hFuel hSemWf κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_copy_shr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ (q : Qp) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal) (D : IProp GF),
            ⌜ty' = rty'.ty ∧
              rty'.ty.Wf T pc.env.prog ∧
              IsShrCopyApp κ t' rty' ∧
              (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗
                    (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
            (evalTyAppPreds κ t').shrPlace γt q p' v_sh ∗
            D ∗
            (∀ mv,
              (evalTyAppPreds κ t').shrPlace γt q p' v_sh -∗
              concretizesApp κ t' v_sh mv 64 -∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
              D -∗
              Φ mv rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_copy_shr κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_copy_loanShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ (q : Qp) (ℓ : Loan) (t' : TyApp) (rty' : ResolvedTy)
              (v_sh : LLBCVal) (D : IProp GF),
            ⌜ty' = rty'.ty ∧
              rty'.ty.Wf T pc.env.prog ∧
              IsShrCopyApp κ t' rty' ∧
              (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗
                    (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
            (ℓ ↦addr p') ∗
            loanShrAppTok κ γt q ℓ t' v_sh ∗
            D ∗
            (∀ mv,
              loanShrAppTok κ γt q ℓ t' v_sh -∗
              concretizesApp κ t' v_sh mv 64 -∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
              D -∗
              Φ mv rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_copy_loanShr κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_borrowMut_hole (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole refId tyApps cArgs trArgs
              inner rty' pointee ℓ v_in,
            ⌜ty' = rty'.ty ∧
              getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
              TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rty' ∧
              rty'.ty = .Ptr (.Ref .Mutable pointee) ∧
              rty'.ty.Wf T pc.env.prog⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
              (.poly refId tyApps cArgs trArgs) p' (.borrowMut ℓ v_in) ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            (∀ p_pointee : MrPlace,
              (ℓ ↦addr p_pointee) -∗
              (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_pointee v_in -∗
              ∃ pSize dq,
                ⌜pc.env.computeSize pointee.layout p_pointee.ptr.metadata = .ret pSize⌝ ∗
                ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_pointee v_in)) ∗
            (∀ p_pointee : MrPlace,
              locOwn (GF := GF) γf (.alloc id) pty v -∗
              (ℓ ↦addr p_pointee) -∗
              concretizesApp κ (.poly refId tyApps cArgs trArgs)
                (.borrowMut ℓ v_in) (.Ptr p_pointee.ptr) 64 -∗
              Φ (.Ptr p_pointee.ptr) rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_load_borrowMut_hole κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_borrowMut_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ inner rty' pointee ℓ v_in,
            ⌜p' = stackPlace id ba ∧
              ty' = rty'.ty ∧
              getPolyTy? pc.bundle pty = .ok (.Ref .Mutable inner) ∧
              κ.resolvePoly? pty false 64 = .ok rty' ∧
              rty'.ty = .Ptr (.Ref .Mutable pointee) ∧
              rty'.ty.Wf T pc.env.prog ∧
              v = .borrowMut ℓ v_in⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            (∀ p_pointee : MrPlace,
              (ℓ ↦addr p_pointee) -∗
              ownValPlace κ γt p_pointee inner v_in -∗
              ∃ pSize dq,
                ⌜pc.env.computeSize pointee.layout p_pointee.ptr.metadata = .ret pSize⌝ ∗
                ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_pointee.ptr.thin_pointer pSize.bytes dq -∗
                  ownValPlace κ γt p_pointee inner v_in)) ∗
            (∀ p_pointee : MrPlace,
              locOwn (GF := GF) γf (.alloc id) pty v -∗
              (ℓ ↦addr p_pointee) -∗
              concretizesPoly κ pty v (.Ptr p_pointee.ptr) -∗
              Φ (.Ptr p_pointee.ptr) rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_load_borrowMut_root κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_box_hole (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole boxId tyApps cArgs trArgs
              inner alloc? rty' pointee p_box inner_v,
            ⌜ty' = rty'.ty ∧
              getPolyTy? pc.bundle boxId = .ok (.Box inner alloc?) ∧
              TyApp.resolve? T pc κ (.poly boxId tyApps cArgs trArgs) false 64 = .ok rty' ∧
              rty'.ty = .Ptr (.Box pointee) ∧
              rty'.ty.Wf T pc.env.prog⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v hole
              (.poly boxId tyApps cArgs trArgs) p' (.box p_box inner_v) ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            (∀ (sz : Size) (al : Align),
              ⌜(match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
                | .ok irty => irty.ty.layout? T = some (.Sized sz al)
                | .error _ => False) ∧ p_box.ptr.metadata = none⌝ -∗
              live_place_inbounds T p_box sz -∗
              (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_box inner_v -∗
              ∃ pSize dq,
                ⌜pc.env.computeSize pointee.layout p_box.ptr.metadata = .ret pSize⌝ ∗
                ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_box inner_v)) ∗
            (locOwn (GF := GF) γf (.alloc id) pty v -∗
              concretizesApp κ (.poly boxId tyApps cArgs trArgs)
                (.box p_box inner_v) (.Ptr p_box.ptr) 64 -∗
              Φ (.Ptr p_box.ptr) rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_load_box_hole κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

theorem lval_valueInst_load_box_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {place : PolyPlaceExpr} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Load place) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mPlace,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv false place mPlace →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mPlace
          (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ inner alloc? rty' pointee p_box inner_v,
            ⌜p' = stackPlace id ba ∧
              ty' = rty'.ty ∧
              getPolyTy? pc.bundle pty = .ok (.Box inner alloc?) ∧
              κ.resolvePoly? pty false 64 = .ok rty' ∧
              rty'.ty = .Ptr (.Box pointee) ∧
              rty'.ty.Wf T pc.env.prog ∧
              v = .box p_box inner_v⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            locOwn (GF := GF) γf (.alloc id) pty v ∗
            (∀ (sz : Size) (al : Align),
              ⌜(match κ.resolvePoly? inner false 64 with
                | .ok irty => irty.ty.layout? T = some (.Sized sz al)
                | .error _ => False) ∧ p_box.ptr.metadata = none⌝ -∗
              live_place_inbounds T p_box sz -∗
              ownValPlace κ γt p_box inner inner_v -∗
              ∃ pSize dq,
                ⌜pc.env.computeSize pointee.layout p_box.ptr.metadata = .ret pSize⌝ ∗
                ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_box.ptr.thin_pointer pSize.bytes dq -∗
                  ownValPlace κ γt p_box inner inner_v)) ∗
            (locOwn (GF := GF) γf (.alloc id) pty v -∗
              concretizesPoly κ pty v (.Ptr p_box.ptr) -∗
              Φ (.Ptr p_box.ptr) rty'.ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mvExpr Φ := by
  cases hv with
  | load _ mPlace hpl =>
    exact lval_load_box_root κ γt γf SpawnOblig TermPost tid self mPlace Φ P (hplace mPlace hpl)

/-! #### `AddrOf` Wrappers (Fresh, Existing, Subborrow, Raw) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem valueInst_addrOf_inv (κ : InstCtx T GF pc sem) {tbl : MonoTables}
    {target : PolyPlaceExpr} {ptrTy : PolyTyId} {pt : PtrType} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr pt)) :
    ∃ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget ∧
      mvExpr = .AddrOf mTarget pt := by
  cases hv with
  | addrOf _ _ mTarget pt' hpl hres =>
    rw [hptrTy] at hres; injection hres with heq; injection heq with hpt; subst hpt
    exact ⟨mTarget, hpl, rfl⟩

theorem lval_valueInst_addrOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (haddr : ∀ mTarget pt,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr pt) →
      P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.AddrOf mTarget pt) Φ) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  cases hv with
  | addrOf _ _ mTarget pt hpl hres => exact haddr mTarget pt hpl hres

theorem lval_valueInst_addrOf_shr_fresh
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz0 : κ.ShareStepsZero) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Immutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
              refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true ∧
              ShareableApp κ t_sub ∧
              v_sub.hasNoLoans = true ∧
              v_sub.hasNoBot = true ∧
              getPolyTy? pc.bundle refId = .ok (.Ref .Immutable inner) ∧
              TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
              rtyRef.ty = .Ptr (.Ref .Immutable pointee)⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
            ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
            (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
              ⌜ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
              (ℓ ↦addr p_sub) -∗
              locOwn (GF := GF) γf (.alloc id) pty v' -∗
              loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
              concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowShr ℓ) (.Ptr p_sub.ptr) 64 -∗
              (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowShr ℓ) -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_shr_fresh hShareWf κ hz0 γt γf SpawnOblig TermPost tid self mTarget pointee
    Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_reserved_fresh (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Mutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
              refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true ∧
              getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
              TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
              rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
            ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
            (∀ (ℓ : Loan) (v_loan : LLBCVal),
              ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
              (ℓ ↦addr p_sub) -∗
              locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
              loanMutAppTok κ γt ℓ t_sub v_sub -∗
              concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
              (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_reserved_fresh κ γt γf SpawnOblig TermPost tid self mTarget pointee
    Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_mut_fresh (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Mutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole v_sub
              refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true ∧
              getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
              TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
              rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole
              (.poly inner tyApps cArgs trArgs) p_sub v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
            ((evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p_sub v_sub)) ∗
            (∀ (ℓ : Loan) (v_loan : LLBCVal),
              ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
              (ℓ ↦addr p_sub) -∗
              locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
              concretizesApp κ (.poly refId tyApps cArgs trArgs)
                (.borrowMut ℓ v_sub) (.Ptr p_sub.ptr) 64 -∗
              (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt
                (.borrowMut ℓ v_sub) -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_mut_fresh κ γt γf SpawnOblig TermPost tid self mTarget pointee
    Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_twoPhase_reserved_fresh
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz0 : κ.ShareStepsZero) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Mutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub
              refId tyApps cArgs trArgs inner rtyRef pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true ∧
              ShareableApp κ t_sub ∧
              v_sub.hasNoLoans = true ∧
              v_sub.hasNoBot = true ∧
              getPolyTy? pc.bundle refId = .ok (.Ref .Mutable inner) ∧
              TyApp.resolve? T pc κ (.poly refId tyApps cArgs trArgs) false 64 = .ok rtyRef ∧
              rtyRef.ty = .Ptr (.Ref .Mutable pointee)⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
            ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
            (∀ (ℓ : Loan) (v_sh v' : LLBCVal),
              ⌜ShareRel v_sub v_sh ∧ setHole v_loc hole (.loanShr ℓ v_sh) = some v'⌝ -∗
              (ℓ ↦addr p_sub) -∗
              locOwn (GF := GF) γf (.alloc id) pty v' -∗
              loanShrAppTok κ γt 1 ℓ t_sub v_sh -∗
              concretizesApp κ (.poly refId tyApps cArgs trArgs) (.borrowRes ℓ) (.Ptr p_sub.ptr) 64 -∗
              (evalTyAppPreds κ (.poly refId tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_twoPhase_reserved_fresh hShareWf κ hz0 γt γf SpawnOblig TermPost tid
    self mTarget pointee Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_raw (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {mk : PointerMetaKind} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Raw mk)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p _ => iprop(
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match (generalizing := false) mk, p.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False)⌝ ∗
            Φ (.Ptr p.ptr) (.Ptr (.Raw mk))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_raw κ γt γf SpawnOblig TermPost tid self mTarget mk Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_mut_borrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Mutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true⌝ ∗
            alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
            ((evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ t_sub).ownPlace γt p_sub v_sub)) ∗
            (∀ (ℓ : Loan) (v_loan : LLBCVal),
              ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
              (ℓ ↦addr p_sub) -∗
              locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
              loanMutAppTok κ γt ℓ t_sub v_sub -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_mut_borrow κ γt γf SpawnOblig TermPost tid self mTarget pointee
    Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_shr_existing_tok
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Immutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ q ℓ t_sub v_sub pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true⌝ ∗
            (ℓ ↦addr p_sub) ∗
            loanShrAppTok κ γt q ℓ t_sub v_sub ∗
            ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sub)) ∗
            (loanShrAppTok κ γt q ℓ t_sub v_sub -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_shr_existing_tok κ γt γf SpawnOblig TermPost tid self mTarget pointee
    Φ P (hplace mTarget hpl)

theorem lval_valueInst_addrOf_shr_subborrow
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {target : PolyPlaceExpr} {ptrTy : PolyTyId}
    {pointee : PointeeInfo} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AddrOf target ptrTy) mvExpr)
    (hptrTy : resolvePolyTy? T pc.bundle κ.monoEnv ptrTy = .ok (.Ptr (.Ref .Immutable pointee)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : ∀ mTarget,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv true target mTarget →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mTarget
          (fun p_sub _ => iprop(∃ q ℓ p_root pty v_root hole t_sub v_sub pSize pAlign,
            ⌜self.stack ≠ [] ∧
              SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match pointee.layout.metaKind, p_sub.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
              pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
              SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
              p_sub.ptr.thin_pointer.addr ≠ 0 ∧
              pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
              pointee.inhabited = true⌝ ∗
            (ℓ ↦addr p_root) ∗
            HasHolePlace κ (TyApp.ofPoly κ pty) p_root v_root hole t_sub p_sub v_sub ∗
            loanShrTok κ γt q ℓ pty v_root ∗
            ((evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sub -∗
              ∃ dq, ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
                (ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
                  (evalTyAppPreds κ t_sub).shrPlace γt q p_sub v_sub)) ∗
            (∀ ℓ' : Loan,
              (ℓ' ↦addr p_sub) -∗
              loanShrAppTok κ γt q ℓ' t_sub v_sub -∗
              (loanShrAppTok κ γt q ℓ' t_sub v_sub -∗ loanShrTok κ γt q ℓ pty v_root) -∗
              Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mvExpr Φ := by
  obtain ⟨mTarget, hpl, rfl⟩ := valueInst_addrOf_inv κ hv hptrTy
  exact lval_addrOf_shr_subborrow κ γt γf SpawnOblig TermPost tid self mTarget pointee
    Φ P (hplace mTarget hpl)

/-! #### `SizeOf` & `AlignOf` `ValueInst` Wrappers -/

theorem lval_valueInst_sizeOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {sz : Int} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.SizeOf pty) mvExpr)
    (hres : resolveConstInt? T pc.bundle κ.monoEnv (.SizeOf pty) = .ok sz) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int sz ∧ mty = .Int (IntType.usizeTy T)⌝)) := by
  cases hv with
  | sizeOf _ sz' hres' =>
    rw [hres] at hres'; injection hres' with hsz; subst hsz
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self sz (.Int (IntType.usizeTy T))

theorem lval_valueInst_alignOf (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {al : Int} {mvExpr : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.AlignOf pty) mvExpr)
    (hres : resolveConstInt? T pc.bundle κ.monoEnv (.AlignOf pty) = .ok al) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
        (fun mv mty => iprop(⌜mv = .Int al ∧ mty = .Int (IntType.usizeTy T)⌝)) := by
  cases hv with
  | alignOf _ al' hres' =>
    rw [hres] at hres'; injection hres' with hal; subst hal
    exact lval_const_int κ γt γf SpawnOblig TermPost tid self al (.Int (IntType.usizeTy T))

/-! ### 5.3 Polymorphic Unary & Binary Operations (`lowerUnOpExpr?` / `lowerBinOpExpr?`) -/

theorem lval_valueInst_unOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {iop : IntUnOp} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.Int iop) operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ i out int_ty ret_ty,
            ⌜v = .Int i ∧ ty = .Int int_ty ∧
              ret_ty = (match (generalizing := false) iop with | .CountOnes => ⟨.Unsigned, Size.fromBytesConst 4⟩ | _ => int_ty) ∧
              GlobalEnv.evalIntUnOp iop i int_ty = .ret (.ok out) ∧
              ret_ty.canRepresent out = true⌝ ∗
            Φ (.Int out) (.Int ret_ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_unOp_int κ γt γf SpawnOblig TermPost tid self iop mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_boolNot (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp .BoolNot operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ b : Bool, ⌜v = .Bool b ∧ ty = .Bool⌝ ∗ Φ (.Bool (!b)) .Bool))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    refine lval_binOp_rel_bool κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self .Eq
      mOperand (.Constant (.Bool false) .Bool) Φ P ?_
    iintro HP
    ihave H1 := hop mOperand hvi $$ HP
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
    iintro %lv %lty ⟨%b, ⟨%hlv, %hlty⟩, HΦ⟩
    have hfalse : (emp : IProp GF) ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₂ self (.Constant (.Bool false) .Bool)
          (fun mv mty => iprop(⌜mv = .Bool false ∧ mty = .Bool⌝)) :=
      lval_const_bool κ γt γf SpawnOblig NoErrPost tid self false .Bool
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid (E := E) (F₁ := F₂) (F₂ := F₂)
      (Φ := fun mv mty => iprop(⌜mv = .Bool false ∧ mty = .Bool⌝))) $$ [HΦ] []
    · iintro %rv %rty ⟨%hrv, %hrty⟩
      iexists b, false
      isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv⟩
      irevert HΦ
      cases b <;> dsimp only
      · rw [show (!false) = true from rfl,
          show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Eq .eq) = (.Bool true, .Bool) from rfl]
        iintro H; iexact H
      · rw [show (!true) = false from rfl,
          show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Eq .gt) = (.Bool false, .Bool) from rfl]
        iintro H; iexact H
    · iapply hfalse; itrivial

theorem lval_valueInst_unOp_cast_intToInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {it : IntType} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.Cast (.IntToInt it)) operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ i, ⌜v = .Int i⌝ ∗ Φ (.Int (it.bringInBounds i)) (.Int it)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_cast_intToInt κ γt γf SpawnOblig TermPost tid self it mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_cast_transmute (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {targetTy : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.Cast (.Transmute pty)) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok targetTy)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val D,
            ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
              targetTy.layout T = .ret (.Sized sz newAl) ∧
              old_ty.encode T v = .ret bytes ∧
              OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
              (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
                langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
            val_valid T pc.env raw_val targetTy ∗ D ∗
            (val_valid T pc.env raw_val targetTy ∗ D -∗ Φ raw_val targetTy)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_cast_transmute κ γt γf SpawnOblig TermPost tid self targetTy mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_cast_rawPtrCast_thin
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {srcPointee destPty : PolyTyId} {srcMk : PointerMetaKind}
    {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.UnOp (.Cast (.RawPtrCast srcPointee destPty)) operand) res)
    (hsrc : resolveMetaKind? T pc.bundle κ.monoEnv srcPointee = .ok srcMk)
    (hsrc_ne : srcMk ≠ .None)
    (hdest : resolvePolyTy? T pc.bundle κ.monoEnv destPty = .ok (.Ptr (.Raw .None)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty⌝ ∗
            Φ (.Ptr { ptr with metadata := none }) (.Ptr (.Raw .None))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    rw [hsrc, hdest] at hlow
    have hcond : (srcMk != .None && (Ty.Ptr (.Raw .None) == Ty.Ptr (.Raw .None))) = true := by
      simp [hsrc_ne]
    simp only [Bind.bind, Except.bind, hcond, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_getThinPointer κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_cast_rawPtrCast_transmute
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {srcPointee destPty : PolyTyId} {srcMk : PointerMetaKind} {destTy : Ty}
    {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.UnOp (.Cast (.RawPtrCast srcPointee destPty)) operand) res)
    (hsrc : resolveMetaKind? T pc.bundle κ.monoEnv srcPointee = .ok srcMk)
    (hdest : resolvePolyTy? T pc.bundle κ.monoEnv destPty = .ok destTy)
    (helse : srcMk = .None ∨ destTy ≠ .Ptr (.Raw .None))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val D,
            ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
              destTy.layout T = .ret (.Sized sz newAl) ∧
              old_ty.encode T v = .ret bytes ∧
              OptionT.run (destTy.decode T bytes) = .ret (some raw_val) ∧
              (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang raw_val destTy).run) @>
                langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
            val_valid T pc.env raw_val destTy ∗ D ∗
            (val_valid T pc.env raw_val destTy ∗ D -∗ Φ raw_val destTy)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    rw [hsrc, hdest] at hlow
    have hcond : (srcMk != .None && (destTy == Ty.Ptr (.Raw .None))) = false := by
      rcases helse with rfl | hne
      · simp
      · simp [hne]
    simp only [Bind.bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_cast_transmute κ γt γf SpawnOblig TermPost tid self destTy mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_getThinPointer (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp .GetThinPointer operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty⌝ ∗
            Φ (.Ptr { ptr with metadata := none }) (.Ptr (.Raw .None))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_getThinPointer κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_getMetadata (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp .GetMetadata operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty count,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .ElementCount ∧
              ptr.metadata = some (.ElementCount count) ∧
              (IntType.usizeTy T).canRepresent count = true⌝ ∗
            Φ (.Int count) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_getMetadata κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_getMetadata_vtable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp .GetMetadata operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty traitName vtPtr vt,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .VTablePointer traitName ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
              vt.trait_name = traitName⌝ ∗
            (val_valid T pc.env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) -∗
              Φ (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_getMetadata_vtable κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_getMetadata_thin (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp .GetMetadata operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .None ∧
              ptr.metadata = none⌝ ∗
            Φ (.Tuple []) MiniRust.unitTy))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_getMetadata_thin κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_getUserMetadata_vtable
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {destPty : PolyTyId} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.GetUserMetadata destPty) operand) res)
    (hdest : resolvePolyTy? T pc.bundle κ.monoEnv destPty =
      .ok (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty traitName vtPtr vt,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .VTablePointer traitName ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vtPtr.addr ≠ 0 ∧
              (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
              vt.trait_name = traitName⌝ ∗
            Φ (.Ptr (ThinPointer.widen vtPtr none))
              (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    rw [hdest] at hlow
    simp only [Bind.bind, Except.bind, beq_self_eq_true, ↓reduceIte,
      Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    refine lval_cast_transmute_rawPtr_to_rawNonNull κ γt γf SpawnOblig TermPost tid self
      (.UnOp .GetMetadata mOperand) Φ P ?_
    refine lval_getMetadata_vtable κ γt γf SpawnOblig NoErrPost tid self mOperand _ P ?_
    iintro HP
    ihave H1 := hop mOperand hvi $$ HP
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
    iintro %v %ty ⟨%ptr, %ptr_ty, %traitName, %vtPtr, %vt,
      ⟨%hv_eq, %hty_eq, %hmk, %hmeta, %hinb, %hnz, %hfrom, %htrait⟩, HΦ⟩
    iexists ptr, ptr_ty, traitName, vtPtr, vt
    isplitr [HΦ]; · ipureintro; exact ⟨hv_eq, hty_eq, hmk, hmeta, hinb, hfrom, htrait⟩
    iintro _
    iexists (.VTablePtr traitName), vtPtr
    isplitr [HΦ]; · ipureintro; exact ⟨rfl, rfl, rfl, hinb, hnz⟩
    iexact HΦ

theorem lval_valueInst_unOp_getUserMetadata_slice
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {destPty : PolyTyId} {destTy : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.GetUserMetadata destPty) operand) res)
    (hdest : resolvePolyTy? T pc.bundle κ.monoEnv destPty = .ok destTy)
    (hne : destTy ≠ .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty count,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .ElementCount ∧
              ptr.metadata = some (.ElementCount count) ∧
              (IntType.usizeTy T).canRepresent count = true⌝ ∗
            Φ (.Int count) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    rw [hdest] at hlow
    have hbf : (destTy == Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) = false := by
      simp [hne]
    simp only [Bind.bind, Except.bind, hbf, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_getMetadata κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_getUserMetadata_thin
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {destPty : PolyTyId} {destTy : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.GetUserMetadata destPty) operand) res)
    (hdest : resolvePolyTy? T pc.bundle κ.monoEnv destPty = .ok destTy)
    (hne : destTy ≠ .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .None ∧
              ptr.metadata = none⌝ ∗
            Φ (.Tuple []) MiniRust.unitTy))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    rw [hdest] at hlow
    have hbf : (destTy == Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) = false := by
      simp [hne]
    simp only [Bind.bind, Except.bind, hbf, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_getMetadata_thin κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_vtableMethodLookup (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {methodId : Nat} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.VTableMethodLookup methodId) operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v op_ty => iprop(∃ ptr ptr_ty vt fnName fnPtr,
            ⌜v = .Ptr ptr ∧ op_ty = .Ptr ptr_ty ∧
              pc.env.vtableLookup ptr.thin_pointer = .ret vt ∧
              vt.methods.get ⟨mkName methodId⟩ = some fnName ∧
              pc.env.fn_ptrs.get fnName = some fnPtr ∧
              SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              fnPtr.addr ≠ 0⌝ ∗
            (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
              Φ (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_vtableMethodLookup κ γt γf SpawnOblig TermPost tid self ⟨mkName methodId⟩ mOperand Φ P
      (hop mOperand hvi)

theorem lval_valueInst_unOp_vtableMethodLookup_of_vtableFromPtr
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {methodId : Nat} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.VTableMethodLookup methodId) operand) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v op_ty => iprop(∃ ptr ptr_ty vt fnName fnPtr,
            ⌜v = .Ptr ptr ∧ op_ty = .Ptr ptr_ty ∧
              (pc.env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt) ∧
              vt.methods.get ⟨mkName methodId⟩ = some fnName ∧
              pc.env.fn_ptrs.get fnName = some fnPtr ∧
              SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              fnPtr.addr ≠ 0⌝ ∗
            (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
              Φ (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    simp [lowerUnOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_vtableMethodLookup_of_vtableFromPtr κ γt γf SpawnOblig TermPost tid self
      ⟨mkName methodId⟩ mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_computeSize_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {ty : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeSize pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok ty)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ sz al,
            ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
            Φ (.Int sz.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeSize_sized κ γt γf SpawnOblig TermPost tid self ty mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_computeAlign_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {ty : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeAlign pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok ty)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ sz al,
            ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
            Φ (.Int al.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeAlign_sized κ γt γf SpawnOblig TermPost tid self ty mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_computeSize_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {elem_ty : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeSize pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Slice elem_ty))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ count elem_size elem_align,
            ⌜v = .Int count ∧ 0 ≤ count ∧
              elem_ty.layout T = .ret (.Sized elem_size elem_align)⌝ ∗
            Φ (.Int (elem_size.bytes * count)) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeSize_slice κ γt γf SpawnOblig TermPost tid self elem_ty mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_computeAlign_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {elem_ty : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeAlign pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Slice elem_ty))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ count elem_size elem_align,
            ⌜v = .Int count ∧ 0 ≤ count ∧
              elem_ty.layout T = .ret (.Sized elem_size elem_align)⌝ ∗
            Φ (.Int elem_align.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeAlign_slice κ γt γf SpawnOblig TermPost tid self elem_ty mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_computeSize_traitObject
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {traitName : TraitName}
    {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeSize pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.TraitObject traitName))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ vtPtr vt,
            ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
              pc.env.vtableLookup vtPtr = .ret vt⌝ ∗
            Φ (.Int vt.size.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeSize_traitObject κ γt γf SpawnOblig TermPost tid self traitName mOperand Φ P
      (hop mOperand hvi)

theorem lval_valueInst_unOp_computeAlign_traitObject
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {traitName : TraitName}
    {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeAlign pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.TraitObject traitName))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ vtPtr vt,
            ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
              pc.env.vtableLookup vtPtr = .ret vt⌝ ∗
            Φ (.Int vt.align.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeAlign_traitObject κ γt γf SpawnOblig TermPost tid self traitName mOperand Φ P
      (hop mOperand hvi)

theorem lval_valueInst_unOp_computeSize_dstTuple
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {sizedFields : SpecList (Offset × Ty)}
    {head : TupleHeadLayout} {unsizedTy : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeSize pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Tuple sizedFields head (some unsizedTy)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ metaVal tailLay tailSize tailAlign,
            ⌜unsizedTy.metaKind.decodeValue v = .ret (some metaVal) ∧
              unsizedTy.layout T = .ret tailLay ∧
              tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign)⌝ ∗
            Φ (.Int (head.fullSizeAndAlign tailSize tailAlign).1.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeSize_dstTuple κ γt γf SpawnOblig TermPost tid self sizedFields head unsizedTy
      mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_unOp_computeAlign_dstTuple
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {sizedFields : SpecList (Offset × Ty)}
    {head : TupleHeadLayout} {unsizedTy : Ty} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.ComputeAlign pty) operand) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Tuple sizedFields head (some unsizedTy)))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v _ => iprop(∃ metaVal tailLay tailSize tailAlign,
            ⌜unsizedTy.metaKind.decodeValue v = .ret (some metaVal) ∧
              unsizedTy.layout T = .ret tailLay ∧
              tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign)⌝ ∗
            Φ (.Int (head.fullSizeAndAlign tailSize tailAlign).2.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_computeAlign_dstTuple κ γt γf SpawnOblig TermPost tid self sizedFields head unsizedTy
      mOperand Φ P (hop mOperand hvi)

theorem lval_valueInst_binOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {iop : IntBinOp} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.Int iop) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ l r out int_ty,
                ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                  GlobalEnv.evalIntBinOp iop l r int_ty = .ret (.ok out)⌝ ∗
                Φ (.Int (int_ty.bringInBounds out)) (.Int int_ty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_binOp_int κ γt γf SpawnOblig TermPost tid self iop mLeft mRight Φ P (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_intWithOverflow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {iop : IntBinOpWithOverflow} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.IntWithOverflow iop) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ l r int_ty ty,
                ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                  int_ty.withOverflow T = .ret ty⌝ ∗
                let raw := match (generalizing := false) iop with | .Add => l + r | .Sub => l - r | .Mul => l * r
                let overflow := !int_ty.canRepresent raw
                let out := int_ty.bringInBounds raw
                Φ (.Tuple [.Int out, .Bool overflow]) ty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_binOp_intWithOverflow κ γt γf SpawnOblig TermPost tid self iop mLeft mRight Φ P
      (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_rel (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {rop : RelOp} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.Rel rop) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ ord,
                ⌜(∃ int_ty l r, lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r ∧ ord = compare l r) ∨
                 (∃ l r, lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r ∧
                   ord = (match l, r with
                     | false, false | true, true => .eq
                     | false, true => .lt
                     | true, false => .gt)) ∨
                 (∃ ptr_ty l r, lty = .Ptr ptr_ty ∧ lv = .Ptr l ∧ rv = .Ptr r ∧
                   GlobalEnv.comparePtr l r = .ret ord)⌝ ∗
                Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rop ord).1
                  (@GlobalEnv.evalRelOp (BasicProvenance Unit) rop ord).2)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_binOp_rel κ γt γf SpawnOblig TermPost tid self rop mLeft mRight Φ P
      (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_boolXor (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp .BoolXor left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ l r : Bool,
                ⌜lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r⌝ ∗
                Φ (.Bool (l != r)) .Bool)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    refine lval_binOp_rel_bool κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self .Ne mLeft mRight Φ P ?_
    iintro HP
    ihave H1 := hstep mLeft mRight hvl hvr $$ HP
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
    iintro %lv %lty Hright
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
    iintro %rv %rty ⟨%l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
    iexists l, r
    isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv⟩
    irevert HΦ
    cases l <;> cases r <;> dsimp only
    · rw [show (false != false) = false from rfl,
        show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .eq) = (.Bool false, .Bool) from rfl]
      iintro H; iexact H
    · rw [show (false != true) = true from rfl,
        show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .lt) = (.Bool true, .Bool) from rfl]
      iintro H; iexact H
    · rw [show (true != false) = true from rfl,
        show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .gt) = (.Bool true, .Bool) from rfl]
      iintro H; iexact H
    · rw [show (true != true) = false from rfl,
        show (GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) .Ne .eq) = (.Bool false, .Bool) from rfl]
      iintro H; iexact H

private theorem evalIntBinOp_bitAnd_bool (l r : Bool) :
    GlobalEnv.evalIntBinOp .BitAnd (if l then 1 else 0) (if r then 1 else 0) u8IntTy =
      .ret (.ok (if l && r then 1 else 0)) := by
  cases l <;> cases r <;> rfl

private theorem evalIntBinOp_bitOr_bool (l r : Bool) :
    GlobalEnv.evalIntBinOp .BitOr (if l then 1 else 0) (if r then 1 else 0) u8IntTy =
      .ret (.ok (if l || r then 1 else 0)) := by
  cases l <;> cases r <;> rfl

theorem lval_valueInst_binOp_boolBitAnd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp .BoolBitAnd left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty => iprop(∃ l : Bool,
            ⌜lv = .Bool l ∧ lty = .Bool⌝ ∗
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv rty => iprop(∃ r : Bool,
                ⌜rv = .Bool r ∧ rty = .Bool⌝ ∗
                Φ (.Bool (l && r)) .Bool))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    refine lval_cast_transmute_u8_to_bool κ γt γf SpawnOblig TermPost tid self _ Φ P ?_
    refine lval_binOp_int κ γt γf SpawnOblig NoErrPost tid (F₂ := F₂) self .BitAnd _ _ _ P ?_
    refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mLeft _ P ?_
    iintro HP
    ihave H1 := hstep mLeft mRight hvl hvr $$ HP
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
    iintro %lv %lty ⟨%l, %hl, Hright⟩
    iexists l; isplitr [Hright]; · ipureintro; exact hl
    refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mRight _ _ ?_
    iintro Hright'
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright'
    iintro %rv %rty ⟨%r, %hr, HΦ⟩
    iexists r; isplitr [HΦ]; · ipureintro; exact hr
    iexists (if l then 1 else 0), (if r then 1 else 0), (if l && r then 1 else 0), u8IntTy
    isplitr [HΦ]
    · ipureintro; exact ⟨rfl, rfl, rfl, evalIntBinOp_bitAnd_bool l r⟩
    iexists (l && r)
    isplitr [HΦ]
    · ipureintro; constructor
      · cases l <;> cases r <;> rfl
      · rfl
    · iexact HΦ

theorem lval_valueInst_binOp_boolBitOr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp .BoolBitOr left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty => iprop(∃ l : Bool,
            ⌜lv = .Bool l ∧ lty = .Bool⌝ ∗
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv rty => iprop(∃ r : Bool,
                ⌜rv = .Bool r ∧ rty = .Bool⌝ ∗
                Φ (.Bool (l || r)) .Bool))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    refine lval_cast_transmute_u8_to_bool κ γt γf SpawnOblig TermPost tid self _ Φ P ?_
    refine lval_binOp_int κ γt γf SpawnOblig NoErrPost tid (F₂ := F₂) self .BitOr _ _ _ P ?_
    refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mLeft _ P ?_
    iintro HP
    ihave H1 := hstep mLeft mRight hvl hvr $$ HP
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
    iintro %lv %lty ⟨%l, %hl, Hright⟩
    iexists l; isplitr [Hright]; · ipureintro; exact hl
    refine lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig NoErrPost tid self mRight _ _ ?_
    iintro Hright'
    iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright'
    iintro %rv %rty ⟨%r, %hr, HΦ⟩
    iexists r; isplitr [HΦ]; · ipureintro; exact hr
    iexists (if l then 1 else 0), (if r then 1 else 0), (if l || r then 1 else 0), u8IntTy
    isplitr [HΦ]
    · ipureintro; exact ⟨rfl, rfl, rfl, evalIntBinOp_bitOr_bool l r⟩
    iexists (l || r)
    isplitr [HΦ]
    · ipureintro; constructor
      · cases l <;> cases r <;> rfl
      · rfl
    · iexact HΦ

theorem lval_valueInst_binOp_ptrOffset_inbounds (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.PtrOffset true) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ ptr off dq,
                ⌜lv = .Ptr (ptr.widen none) ∧ rv = .Int off ∧
                  SpecInt.inBounds off .Signed (Target.ptrSize T) = true ∧
                  SpecInt.inBounds (ptr.addr + off) .Unsigned (Target.ptrSize T) = true⌝ ∗
                ptr_inbounds_alive T ptr off dq ∗
                (ptr_inbounds_alive T ptr off dq -∗
                  Φ (.Ptr (({ addr := ptr.addr + off, provenance := ptr.provenance } :
                    MrThinPtr).widen none)) lty))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_ptrOffset_inbounds κ γt γf SpawnOblig TermPost tid self mLeft mRight Φ P
      (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_ptrOffset_wrapping (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.PtrOffset false) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv lty =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ ptr off,
                ⌜lv = .Ptr (ThinPointer.widen ptr none) ∧ rv = .Int off⌝ ∗
                Φ (.Ptr (ThinPointer.widen (ThinPointer.wrappingOffset T ptr off) none)) lty)))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_ptrOffset_wrapping κ γt γf SpawnOblig TermPost tid self mLeft mRight Φ P
      (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_ptrOffsetFrom_inbounds
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {nonneg : Bool} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.PtrOffsetFrom true nonneg) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv _ =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ leftPtr rightPtr dq,
                ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                  rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                  (nonneg = true → 0 ≤ ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) ∧
                  (ThinPointer.addr leftPtr = ThinPointer.addr rightPtr ∨
                    ThinPointer.provenance leftPtr = ThinPointer.provenance rightPtr)⌝ ∗
                ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq ∗
                (ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq -∗
                  Φ (.Int (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr))
                    (.Int { signed := .Signed, size := Target.ptrSize T })))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_ptrOffsetFrom_inbounds κ γt γf SpawnOblig TermPost tid self nonneg mLeft mRight Φ P
      (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_ptrOffsetFrom_wrapping
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {nonneg : Bool} {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.BinOp (.PtrOffsetFrom false nonneg) left right) res)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv _ =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ leftPtr rightPtr,
                ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                  rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                  (nonneg = true →
                    0 ≤ SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                      .Signed (Target.ptrSize T))⌝ ∗
                let distance := SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                  .Signed (Target.ptrSize T)
                Φ (.Int distance) (.Int { signed := .Signed, size := Target.ptrSize T }))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    simp [lowerBinOpExpr?, Pure.pure, Except.pure] at hlow
    subst hlow
    exact lval_ptrOffsetFrom_wrapping κ γt γf SpawnOblig TermPost tid self nonneg mLeft mRight Φ P
      (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_constructWidePointer_slice
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {fromUserMeta : Bool} {pt : PtrType}
    {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.BinOp (.ConstructWidePointer pty fromUserMeta) left right) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Ptr pt))
    (hmk : pt.metaKind = .ElementCount)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv _ =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv _ => iprop(∃ thin_ptr count D,
                ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
                  (D ⊢ WPi (embedLangStep tid
                      (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt).run) @>
                    langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
                ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt ∗ D ∗
                (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) pt ∗ D -∗
                  Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr pt)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    unfold lowerBinOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    dsimp only [Bind.bind, Except.bind] at hlow
    cases fromUserMeta <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hmk, Pure.pure, Except.pure, Except.ok.injEq] at hlow <;>
      · subst hlow
        exact lval_constructWidePointer_slice κ γt γf SpawnOblig TermPost tid self pt mLeft mRight hmk
          Φ P (hstep mLeft mRight hvl hvr)

theorem lval_valueInst_binOp_constructWidePointer_vtable
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T))
    {tbl : MonoTables} {pty : PolyTyId} {fromUserMeta : Bool}
    {pt : PtrType} {traitName : TraitName}
    {left right : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.BinOp (.ConstructWidePointer pty fromUserMeta) left right) res)
    (hres : resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok (.Ptr pt))
    (hmk : pt.metaKind = .VTablePointer traitName)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : ∀ mLeft mRight,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv left mLeft →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv right mRight →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mLeft
          (fun lv _ =>
            LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mRight
              (fun rv rty => iprop(∃ thin_ptr vtPtr D,
                ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
                  rv = .Ptr (ThinPointer.widen vtPtr none) ∧
                  (fromUserMeta = true →
                    rty = .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull ∧
                    SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                    ∃ vt, (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
                      vt.trait_name = traitName) ∧
                  (D ⊢ WPi (embedLangStep tid
                      (pc.env.checkPtrDerefLang
                        (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt).run) @>
                    langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
                ptr_valid T pc.env
                  (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt ∗ D ∗
                (ptr_valid T pc.env
                    (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) pt ∗ D -∗
                  Φ (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr pt)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self res Φ := by
  cases hv with
  | binOp _ _ _ mLeft mRight _ hvl hvr hlow =>
    unfold lowerBinOpExpr? at hlow; dsimp only at hlow; rw [hres] at hlow
    dsimp only [Bind.bind, Except.bind] at hlow
    cases fromUserMeta
    · simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hlow
      subst hlow
      refine lval_constructWidePointer_vtable κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self pt traitName
        mLeft mRight hmk Φ P ?_
      iintro HP
      ihave H1 := hstep mLeft mRight hvl hvr $$ HP
      iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
      iintro %lv %lty Hright
      iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
      iintro %rv %rty ⟨%thin_ptr, %vtPtr, %D, ⟨%hlv, %hrv, _, %hDeref⟩, #Hpv, HD, Hwand⟩
      iexists thin_ptr, vtPtr, D
      isplitr [HD Hwand]; · ipureintro; exact ⟨hlv, hrv, hDeref⟩
      isplitr [HD Hwand]; · iexact Hpv
      iframe HD Hwand
    · rw [hmk] at hlow
      simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hlow
      subst hlow
      refine lval_constructWidePointer_vtable κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self pt traitName
        mLeft (.UnOp (.Cast (.Transmute (.Ptr (.VTablePtr traitName)))) mRight) hmk Φ P ?_
      iintro HP
      ihave H1 := hstep mLeft mRight hvl hvr $$ HP
      iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
      iintro %lv %lty Hright
      refine lval_cast_transmute_rawNonNull_to_vtablePtr κ γt γf SpawnOblig NoErrPost tid self
        traitName mRight _ _ ?_
      iintro Hright'
      iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright'
      iintro %rv %rty ⟨%thin_ptr, %vtPtr, %D, ⟨%hlv, %hrv, %huser, %hDeref⟩, #Hpv, HD, Hwand⟩
      obtain ⟨hrty, hinb, vt, hfrom, htrait⟩ := huser rfl
      iexists vtPtr, vt
      isplitr [HD Hwand]; · ipureintro; exact ⟨hrv, hrty, hinb, hfrom, htrait⟩
      iexists thin_ptr, vtPtr, D
      isplitr [HD Hwand]; · ipureintro; exact ⟨hlv, rfl, hDeref⟩
      isplitr [HD Hwand]; · iexact Hpv
      iframe HD Hwand

end PolyConstAndValueWrappers

end LLBC
