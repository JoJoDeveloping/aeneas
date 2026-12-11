/-
  Wave 5 Flagship Showcase #1: Layout-Parametric Polymorphism (`swap<T>`), ZSTs,
  Two-Phase Reserved Borrows, Polymorphic `Option<T>` Enum Match, & Polymorphic
  Specification Composition (`LLBC/Showcases/PolySwapAndEnum.lean`).
  (Universal-oracle end-to-end adequacy for `mainPolyFun` lives in
  `LLBC/Showcases/PolySwapAndEnumAdequacy.lean`.)
-/
import Proofs.LLBC.Adequacy
import Proofs.LLBC.ExprValCoreWP

local stepindex Nat

namespace LLBC.Showcases.PolySwapAndEnum

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 1: Concrete `PolyBundle` (`swapShowcaseBundle`), `IdsWf`, & Universal-Oracle Foundations -/

section SwapBundleAndOracleFoundations

def scU32Int : IntType := { signed := .Unsigned, size := Size.fromBytesConst 4 }
def scU32Ty : MiniRust.Ty := .Int scU32Int

def tv0Id : PolyTyId := 0
def refMutTv0Id : PolyTyId := 1
def unitId : PolyTyId := 2
def u32Id : PolyTyId := 3
def refMutUnitId : PolyTyId := 4
def pairId : PolyTyId := 5
def refMutPairId : PolyTyId := 6
def optTv0Id : PolyTyId := 7
def refMutOptTv0Id : PolyTyId := 8
def optU32Id : PolyTyId := 9
def refMutOptU32Id : PolyTyId := 10

def pairDeclId : Nat := 0
def optDeclId : Nat := 1

def swapFunId : Nat := 0
def matchOptFunId : Nat := 1
def mainFunId : Nat := 2

def swapPolyFun : PolyFunction where
  id := swapFunId
  name := "swap"
  safety := .Safe
  numTypeVars := 1
  numConstVars := 0
  numTraitClauses := 0
  locals := [(0, unitId), (1, refMutTv0Id), (2, refMutTv0Id), (3, tv0Id)]
  args := [1, 2]
  ret := 0
  callingConvention := .Rust
  implicitWrites := false
  blocks := [
    (0, {
      statements := [
        .Validate (.Local 1) true,
        .Validate (.Local 2) true,
        .StorageLive 3,
        .Assign (.Local 3) (.Load (.Deref (.Load (.Local 1)) tv0Id)),
        .Assign (.Deref (.Load (.Local 1)) tv0Id) (.Load (.Deref (.Load (.Local 2)) tv0Id)),
        .Assign (.Deref (.Load (.Local 2)) tv0Id) (.Load (.Local 3)),
        .StorageDead 3,
        .Assign (.Local 0) (.Tuple [] unitId)
      ]
      terminator := .Return
      kind := .Regular
    })
  ]
  start := 0

def matchOptPolyFun : PolyFunction where
  id := matchOptFunId
  name := "match_option"
  safety := .Safe
  numTypeVars := 1
  numConstVars := 0
  numTraitClauses := 0
  locals := [(0, u32Id), (1, refMutOptTv0Id)]
  args := [1]
  ret := 0
  callingConvention := .Rust
  implicitWrites := false
  blocks := [
    (0, {
      statements := []
      terminator := .Switch (.GetDiscriminant (.Deref (.Load (.Local 1)) optTv0Id)) [(0, 1), (1, 2)] 1
      kind := .Regular
    }),
    (1, {
      statements := [.Assign (.Local 0) (.Constant (.Int 0 scU32Int) u32Id)]
      terminator := .Return
      kind := .Regular
    }),
    (2, {
      statements := [.Assign (.Local 0) (.Constant (.Int 1 scU32Int) u32Id)]
      terminator := .Return
      kind := .Regular
    })
  ]
  start := 0

def mainPolyFun : PolyFunction where
  id := mainFunId
  name := "main"
  safety := .Safe
  numTypeVars := 0
  numConstVars := 0
  numTraitClauses := 0
  locals := [
    (0, unitId),
    (1, unitId), (2, unitId), (3, refMutUnitId), (4, refMutUnitId), (5, unitId),
    (6, pairId), (7, pairId), (8, refMutPairId), (9, refMutPairId), (10, unitId),
    (11, optU32Id), (12, refMutOptU32Id), (13, u32Id)
  ]
  args := []
  ret := 0
  callingConvention := .Rust
  implicitWrites := false
  blocks := [
    (0, {
      statements := [
        .StorageLive 1,
        .Assign (.Local 1) (.Tuple [] unitId),
        .StorageLive 2,
        .Assign (.Local 2) (.Tuple [] unitId),
        .StorageLive 3,
        .Assign (.Local 3) (.AddrOf (.Local 1) refMutUnitId),
        .StorageLive 4,
        .Assign (.Local 4) (.AddrOf (.Local 2) refMutUnitId),
        .StorageLive 5
      ]
      terminator := .Call (.Fun { funId := swapFunId, typeArgs := [unitId], constArgs := [], traitRefs := [] })
        .Rust [.ByValue (.Load (.Local 3)), .ByValue (.Load (.Local 4))] (.Local 5) (some 1) none
      kind := .Regular
    }),
    (1, {
      statements := [
        .StorageDead 5,
        .StorageDead 4,
        .StorageDead 3,
        .StorageDead 2,
        .StorageDead 1,
        .StorageLive 6,
        .Assign (.Local 6) (.Tuple [.Constant (.Int 10 scU32Int) u32Id, .Constant (.Int 20 scU32Int) u32Id] pairId),
        .StorageLive 7,
        .Assign (.Local 7) (.Tuple [.Constant (.Int 30 scU32Int) u32Id, .Constant (.Int 40 scU32Int) u32Id] pairId),
        .StorageLive 8,
        .Assign (.Local 8) (.AddrOf (.Local 6) refMutPairId),
        .StorageLive 9,
        .Assign (.Local 9) (.AddrOf (.Local 7) refMutPairId),
        .StorageLive 10
      ]
      terminator := .Call (.Fun { funId := swapFunId, typeArgs := [pairId], constArgs := [], traitRefs := [] })
        .Rust [.ByValue (.Load (.Local 8)), .ByValue (.Load (.Local 9))] (.Local 10) (some 2) none
      kind := .Regular
    }),
    (2, {
      statements := [
        .StorageDead 10,
        .StorageDead 9,
        .StorageDead 8,
        .StorageDead 7,
        .StorageDead 6,
        .StorageLive 11,
        .Assign (.Local 11) (.Variant optDeclId 1 (.Tuple [.Constant (.Int 42 scU32Int) u32Id] u32Id) optU32Id),
        .StorageLive 12,
        .Assign (.Local 12) (.AddrOf (.Local 11) refMutOptU32Id),
        .StorageLive 13
      ]
      terminator := .Call (.Fun { funId := matchOptFunId, typeArgs := [u32Id], constArgs := [], traitRefs := [] })
        .Rust [.ByValue (.Load (.Local 12))] (.Local 13) (some 3) none
      kind := .Regular
    }),
    (3, {
      statements := [
        .StorageDead 13,
        .StorageDead 12,
        .StorageDead 11,
        .Assign (.Local 0) (.Tuple [] unitId)
      ]
      terminator := .Return
      kind := .Regular
    })
  ]
  start := 0

def swapShowcaseBundle : PolyBundle where
  crateName := "poly_swap_enum_showcase"
  targetTriple := "x86_64-unknown-linux-gnu"
  targetPtrBytes := 8
  cEnumMinBytes := 4
  polyTypes := #[
    .TypeVar 0 0,                 -- 0: T
    .Ref .Mutable 0,              -- 1: &mut T
    .FnDef,                       -- 2: ()
    .Int scU32Int,                -- 3: u32
    .Ref .Mutable 2,              -- 4: &mut ()
    .Adt pairDeclId [] [] [],     -- 5: Pair
    .Ref .Mutable 5,              -- 6: &mut Pair
    .Adt optDeclId [0] [] [],     -- 7: MyOption<T>
    .Ref .Mutable 7,              -- 8: &mut MyOption<T>
    .Adt optDeclId [3] [] [],     -- 9: MyOption<u32>
    .Ref .Mutable 9               -- 10: &mut MyOption<u32>
  ]
  monoTypes := #[]
  traitRefs := #[]
  oracle := { entries := [] }
  adts := #[
    {
      id := pairDeclId
      name := "Pair"
      numTypeVars := 0
      numConstVars := 0
      numTraitClauses := 0
      isUnsafeCell := false
      isBox := false
      kind := .Struct [u32Id, u32Id]
    },
    {
      id := optDeclId
      name := "MyOption"
      numTypeVars := 1
      numConstVars := 0
      numTraitClauses := 0
      isUnsafeCell := false
      isBox := false
      kind := .Enum [("None", 0, []), ("Some", 1, [tv0Id])]
    }
  ]
  traits := #[]
  traitImpls := #[]
  globals := #[]
  vtables := #[]
  functions := #[swapPolyFun, matchOptPolyFun, mainPolyFun]
  startFn := some mainFunId

theorem swapShowcaseBundle_idsWf : PolyBundle.IdsWf swapShowcaseBundle where
  locals_nodup := by
    intro pf hpf
    change pf ∈ [swapPolyFun, matchOptPolyFun, mainPolyFun] at hpf
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpf
    rcases hpf with rfl | rfl | rfl <;> decide
  locals_lt := by
    intro pf hpf p hp
    change pf ∈ [swapPolyFun, matchOptPolyFun, mainPolyFun] at hpf
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpf
    rcases hpf with rfl | rfl | rfl
    · revert p hp; decide
    · revert p hp; decide
    · revert p hp; decide
  blocks_nodup := by
    intro pf hpf
    change pf ∈ [swapPolyFun, matchOptPolyFun, mainPolyFun] at hpf
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpf
    rcases hpf with rfl | rfl | rfl <;> decide
  blocks_lt := by
    intro pf hpf p hp
    change pf ∈ [swapPolyFun, matchOptPolyFun, mainPolyFun] at hpf
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpf
    rcases hpf with rfl | rfl | rfl
    · revert p hp; decide
    · revert p hp; decide
    · revert p hp; decide
  globals_lt g hg := by simp [swapShowcaseBundle] at hg
  globals_nodup := by simp [swapShowcaseBundle]

theorem swapShowcase_bundlePolyTysWf (oracle : LayoutOracle) (prog : Program) :
    BundlePolyTysWf X86_64 prog { swapShowcaseBundle with oracle } where
  target_wf := by decide
  int_wf it hit := by
    change PolyTyDef.Int it ∈ swapShowcaseBundle.polyTypes.toList at hit
    have hit' : PolyTyDef.Int it ∈ [
        .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
        .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
        .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hit
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hit'
    rcases hit' with h | h | h | h | h | h | h | h | h | h | h <;> cases h
    decide
  dyn_trait_wf tid assocs isFreeze isUnpin _ hdyn := by
    change PolyTyDef.DynTrait tid assocs isFreeze isUnpin _ ∈ swapShowcaseBundle.polyTypes.toList at hdyn
    have hdyn' : PolyTyDef.DynTrait tid assocs isFreeze isUnpin _ ∈ [
        .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
        .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
        .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hdyn
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hdyn'
    rcases hdyn' with h | h | h | h | h | h | h | h | h | h | h <;> cases h
  vtable_ptr_wf tid hv := by
    change PolyTyDef.VTablePtr tid ∈ swapShowcaseBundle.polyTypes.toList at hv
    have hv' : PolyTyDef.VTablePtr tid ∈ [
        .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
        .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
        .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hv
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hv'
    rcases hv' with h | h | h | h | h | h | h | h | h | h | h <;> cases h
  adt_vtable_wf adt _ hadt := by
    change adt ∈ swapShowcaseBundle.adts.toList at hadt
    have hadt' : adt ∈ [swapShowcaseBundle.adts[0], swapShowcaseBundle.adts[1]] := hadt
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hadt'
    rcases hadt' with rfl | rfl <;> simp [swapShowcaseBundle, pairDeclId, optDeclId] at *
  pattern_wf base pat hpat := by
    change PolyTyDef.Pattern base (some pat) ∈ swapShowcaseBundle.polyTypes.toList at hpat
    have hpat' : PolyTyDef.Pattern base (some pat) ∈ [
        .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
        .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
        .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hpat
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpat'
    rcases hpat' with h | h | h | h | h | h | h | h | h | h | h <;> cases h

theorem swapShowcase_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem getPolyTy?_swap_0 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 0 = Except.ok (.TypeVar 0 0) := rfl
private theorem getPolyTy?_swap_1 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 1 = Except.ok (.Ref .Mutable 0) := rfl
private theorem getPolyTy?_swap_2 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 2 = Except.ok .FnDef := rfl
private theorem getPolyTy?_swap_3 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 3 = Except.ok (.Int scU32Int) := rfl
private theorem getPolyTy?_swap_4 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 4 = Except.ok (.Ref .Mutable 2) := rfl
private theorem getPolyTy?_swap_5 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 5 = Except.ok (.Adt pairDeclId [] [] []) := rfl
private theorem getPolyTy?_swap_6 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 6 = Except.ok (.Ref .Mutable 5) := rfl
private theorem getPolyTy?_swap_7 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 7 = Except.ok (.Adt optDeclId [0] [] []) := rfl
private theorem getPolyTy?_swap_8 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 8 = Except.ok (.Ref .Mutable 7) := rfl
private theorem getPolyTy?_swap_9 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 9 = Except.ok (.Adt optDeclId [3] [] []) := rfl
private theorem getPolyTy?_swap_10 (o : LayoutOracle) : getPolyTy? { swapShowcaseBundle with oracle := o } 10 = Except.ok (.Ref .Mutable 9) := rfl

def pairAdtDecl : PolyAdtDecl :=
  { id := pairDeclId, name := "Pair", numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
    isUnsafeCell := false, isBox := false, kind := .Struct [u32Id, u32Id] }

def optAdtDecl : PolyAdtDecl :=
  { id := optDeclId, name := "MyOption", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
    isUnsafeCell := false, isBox := false, kind := .Enum [("None", 0, []), ("Some", 1, [tv0Id])] }

private theorem findAdt?_swap_0 (o : LayoutOracle) : findAdt? { swapShowcaseBundle with oracle := o } pairDeclId = Except.ok pairAdtDecl := rfl
private theorem findAdt?_swap_1 (o : LayoutOracle) : findAdt? { swapShowcaseBundle with oracle := o } optDeclId = Except.ok optAdtDecl := rfl

private theorem getPolyTy?_swap_ge11 (oracle : LayoutOracle) (id : Nat) :
    getPolyTy? { swapShowcaseBundle with oracle } (id + 11) =
      Except.error s!"invalid PolyTyId {id + 11}" := by
  unfold getPolyTy?
  have hlt : ¬(id + 11 < ({ swapShowcaseBundle with oracle } : PolyBundle).polyTypes.size) := by
    change ¬(id + 11 < 11); omega
  simp [hlt]
  rfl

private theorem resolvePoly?_ge11 (oracle : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle } env (id + 11) allowPo (m + 1) nst nnt =
      .error s!"invalid PolyTyId {id + 11}" := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_ge11]
  rfl

private theorem resolvePoly?_0_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 0 a (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 0 a 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_0]
  rfl

private theorem resolvePoly?_2_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 2 a (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 2 a 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_2]
  rfl

private theorem resolvePoly?_3_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 3 a (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 3 a 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_3]
  rfl

private theorem forIn_list_one_unit {α : Type} {x : α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (hx : f x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) :
    forIn [x] PUnit.unit f = Except.ok PUnit.unit := by
  simp only [List.forIn_cons, List.forIn_nil, hx, bind, Except.bind, Pure.pure, Except.pure]

private theorem forIn_list_two_unit {α : Type} {x y : α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (hx : f x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit))
    (hy : f y PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) :
    forIn [x, y] PUnit.unit f = Except.ok PUnit.unit := by
  simp only [List.forIn_cons, List.forIn_nil, hx, hy, bind, Except.bind, Pure.pure, Except.pure]

private theorem except_bind_ok_early {ε α β : Type} (a : α) (f : α → Except ε β) :
    Except.bind (Except.ok a) f = f a := rfl

private theorem sc_err_ne_ok {α : Type} {β : Prop} {e : String} {r : α}
    (h : (Except.error e : Except String α) = Except.ok r) : β :=
  nomatch h

private theorem sc_match_ok_elim {α β : Type} {x : Except String α}
    {k : α → Except String β} {r : β}
    (h : (match x with | Except.error err => Except.error err | Except.ok v => k v) = Except.ok r) :
    ∃ a, x = Except.ok a := by
  cases x with
  | error _ => dsimp only at h; exact sc_err_ne_ok h
  | ok a => exact ⟨a, rfl⟩

private theorem except_bind_eq_of_isError {α β : Type} {x : Except String α}
    {k1 k2 : α → Except String β} (herr : ∀ v, x ≠ Except.ok v) :
    Except.bind x k1 = Except.bind x k2 := by
  cases x with
  | error _ => rfl
  | ok v => exact False.elim (herr v rfl)

private theorem opt_eq_none_of_forall {α : Type} {o : Option α}
    (h : ∀ a, o = some a → False) : o = none := by
  cases o with
  | none => rfl
  | some a => exact False.elim (h a rfl)

private theorem except_bind_pure_right {ε α : Type} (m : Except ε α) :
    Except.bind m Except.ok = m := by
  cases m <;> rfl

private theorem forIn_opt_poTree (b : PolyBundle) (subEnv : MonoEnv) (k : Nat)
    (h0 : MiniRust.Poly.resolvePoly? X86_64 b subEnv 0 false (k + 1) true false =
          MiniRust.Poly.resolvePoly? X86_64 b subEnv 0 false 1 true false) :
    (do
      let mut vTrees : List (Int × List PointeeOnlyTree) := []
      for (_, disc, vfs) in [(("None" : String), (0 : Int), ([] : List PolyTyId)), ("Some", 1, [tv0Id])] do
        let mut fTrees : List PointeeOnlyTree := []
        for f in vfs do
          let ft := match MiniRust.Poly.resolvePoly? X86_64 b subEnv f false (k + 1) true false with
            | .ok rf => rf.poTree
            | .error _ => .pointeeOnly
          fTrees := fTrees ++ [ft]
        vTrees := vTrees ++ [(disc, fTrees)]
      return vTrees : Except String (List (Int × List PointeeOnlyTree))) =
    (do
      let mut vTrees : List (Int × List PointeeOnlyTree) := []
      for (_, disc, vfs) in [(("None" : String), (0 : Int), ([] : List PolyTyId)), ("Some", 1, [tv0Id])] do
        let mut fTrees : List PointeeOnlyTree := []
        for f in vfs do
          let ft := match MiniRust.Poly.resolvePoly? X86_64 b subEnv f false 1 true false with
            | .ok rf => rf.poTree
            | .error _ => .pointeeOnly
          fTrees := fTrees ++ [ft]
        vTrees := vTrees ++ [(disc, fTrees)]
      return vTrees) := by
  simp only [List.forIn_cons, List.forIn_nil, tv0Id, h0]

private theorem resolvePoly?_5_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 5 a (k + 2) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 5 a 2 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_5]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [findAdt?_swap_0]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure, pairAdtDecl]
  simp only [List.zipIdx_nil, List.forIn_nil]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure, List.map]
  have hpo : swapShowcaseBundle.hasPointeeOnly = false := rfl
  have hrc : swapShowcaseBundle.hasReprCEnum = false := rfl
  simp only [hpo, hrc, Bool.false_and, Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
  cases o.lookup? pairDeclId [] [] [] [] []
      (normNicheTrees []) (normDynAssocs []) (normDynAssocArgKeysList []) [] [] (normRawMarkers []) with
  | some _ => rfl
  | none =>
    have hu32 : (match MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }
        { tyArgs := [], constArgs := [], traitArgs := [], traitArgParents := normTraitArgParents [] }
        u32Id false (k + 1) false false with
        | .error err =>
          if Bool.or (err.startsWith "out-of-scope: dyn-assoc-trait-bound:")
              (err.startsWith "out-of-scope: custom-box-allocator:") = true then
            do (throw err : Except String PUnit); Pure.pure (ForInStep.yield PUnit.unit)
          else Pure.pure (ForInStep.yield PUnit.unit)
        | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok (.yield ()) := by
      unfold MiniRust.Poly.resolvePoly?; dsimp only [u32Id]; rw [getPolyTy?_swap_3]; rfl
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hu32 ⊢
    rw [forIn_list_two_unit hu32 hu32]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [ite_self]; rfl

private theorem resolvePoly?_7_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 7 a (k + 2) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 7 a 2 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_7]
  dsimp only [bind, Pure.pure, Except.pure]
  simp only [except_bind_ok_early]
  rw [findAdt?_swap_1]
  have hopt_def : optAdtDecl =
      { id := optDeclId, name := "MyOption", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Enum [("None", 0, []), ("Some", 1, [tv0Id])] } := rfl
  simp only [except_bind_ok_early, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil]
  have h0_k (b c d : Bool) := resolvePoly?_0_succ o env b k c d
  dsimp only [bind, Pure.pure, Except.pure] at h0_k
  rw [h0_k]
  cases MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 0
      (Bool.or a (!adtUsesTypeVarByValue { swapShowcaseBundle with oracle := o } optAdtDecl 0)) 1
      (Bool.and (Bool.and nst ({ swapShowcaseBundle with oracle := o } : PolyBundle).hasPointeeOnly)
        (adtUsesTypeVarByValue { swapShowcaseBundle with oracle := o } optAdtDecl 0 64 true)) true with
  | error err =>
    apply except_bind_eq_of_isError
    intro v hv
    dsimp only [bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
    split at hv
    · exact sc_err_ne_ok hv
    · rename_i step hstep
      split at hstep
      · split at hstep <;> exact sc_err_ne_ok hstep
      · exact sc_err_ne_ok hstep
  | ok r0 =>
    rw [hopt_def]
    dsimp only [bind, Pure.pure, Except.pure]
    simp only [except_bind_ok_early]
    dsimp only [List.nil_append, List.map]
    cases hlook0 : o.lookup? optDeclId [r0.ty] [] [r0.pointee] [] [r0.isPointeeOnly]
        (normNicheTrees [r0.nicheTree]) (normDynAssocs [r0.dynAssocs])
        (normDynAssocArgKeysList [r0.dynAssocArgKeys]) [r0.dynAssocValKeys]
        [r0.nominalKey] (normRawMarkers [r0.rawMarkersOpt]) with
    | some entry =>
      have hunp : (Bool.and (Bool.and (!false) (!false))
          (Bool.or (Bool.or (PolyUnpinRule.Structural == .Unknown) (PolyUnpinRule.Structural == .Unknown))
            (Bool.and (!false) (PolyUnpinRule.Structural == .Unknown))) = true) = False := by decide
      simp only [hunp, ↓reduceIte]
      cases Bool.and entry.pointeeOnly (!a)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases entry.pointeeInfo
        · rfl
        · cases nst
          · rfl
          · cases entry.pointeeOnly
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split
              · have hnot_op : (Bool.and (Bool.or false false)
                    (PolyAdtKind.Enum [("None", 0, []), ("Some", 1, [tv0Id])] == PolyAdtKind.Opaque) = true) = False := by
                  decide
                simp only [hnot_op, ↓reduceIte]
                have htv_po := forIn_opt_poTree { swapShowcaseBundle with oracle := o }
                  { tyArgs := [r0], constArgs := [], traitArgs := [],
                    traitArgParents := if (!(normTraitArgParents []).isEmpty) = true then normTraitArgParents [] else entry.resolvedTraitArgWitnesses }
                  k (resolvePoly?_0_succ o _ false k true false)
                dsimp only [bind, Pure.pure, Except.pure] at htv_po ⊢
                simp only [except_bind_pure_right] at htv_po
                exact congrArg (fun res => Except.bind res _) htv_po
              · rfl
            · rfl
      · rfl
    | none =>
      dsimp only [Except.bind]
      have htv0 : (match MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }
          { tyArgs := [r0], constArgs := [], traitArgs := [], traitArgParents := normTraitArgParents [] }
          tv0Id false (k + 1) false false with
          | .error err =>
            if Bool.or (err.startsWith "out-of-scope: dyn-assoc-trait-bound:")
                (err.startsWith "out-of-scope: custom-box-allocator:") = true then
              do (throw err : Except String PUnit); Pure.pure (ForInStep.yield PUnit.unit)
            else Pure.pure (ForInStep.yield PUnit.unit)
          | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok (.yield ()) := by
        unfold MiniRust.Poly.resolvePoly?; dsimp only [tv0Id]; rw [getPolyTy?_swap_0]
        dsimp only [bind, Except.bind, Pure.pure, Except.pure]
        have hg0 : ([r0] : List ResolvedTy)[0]? = some r0 := rfl
        rw [hg0]; dsimp only
        cases r0.isPointeeOnly
        · rfl
        · simp only [Bool.and_true, Bool.not_false, ↓reduceIte]
          dsimp only [throw, throwThe, MonadExceptOf.throw]; cbv
      dsimp only [bind, Except.bind, Pure.pure, Except.pure,
        List.foldl_cons, List.foldl_nil, List.nil_append] at htv0 ⊢
      rw [forIn_list_one_unit htv0]
      dsimp only [bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_self]; rfl

private theorem resolvePoly?_9_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 9 a (k + 2) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 9 a 2 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_swap_9]
  dsimp only [bind, Pure.pure, Except.pure]
  simp only [except_bind_ok_early]
  rw [findAdt?_swap_1]
  have hopt_def : optAdtDecl =
      { id := optDeclId, name := "MyOption", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Enum [("None", 0, []), ("Some", 1, [tv0Id])] } := rfl
  simp only [except_bind_ok_early, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil]
  have h3_k (b c d : Bool) := resolvePoly?_3_succ o env b k c d
  dsimp only [bind, Pure.pure, Except.pure] at h3_k
  rw [h3_k]
  cases h3 : MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o } env 3
      (Bool.or a (!adtUsesTypeVarByValue { swapShowcaseBundle with oracle := o } optAdtDecl 0)) 1
      (Bool.and (Bool.and nst ({ swapShowcaseBundle with oracle := o } : PolyBundle).hasPointeeOnly)
        (adtUsesTypeVarByValue { swapShowcaseBundle with oracle := o } optAdtDecl 0 64 true)) true with
  | error err =>
    exfalso; unfold MiniRust.Poly.resolvePoly? at h3; rw [getPolyTy?_swap_3] at h3; cases h3
  | ok r3 =>
    have hr3_po : r3.isPointeeOnly = false := by
      unfold MiniRust.Poly.resolvePoly? at h3; rw [getPolyTy?_swap_3] at h3
      cases h3; rfl
    rw [hopt_def]
    dsimp only [bind, Pure.pure, Except.pure]
    simp only [except_bind_ok_early]
    dsimp only [List.nil_append, List.map]
    cases hlook3 : o.lookup? optDeclId [r3.ty] [] [r3.pointee] [] [r3.isPointeeOnly]
        (normNicheTrees [r3.nicheTree]) (normDynAssocs [r3.dynAssocs])
        (normDynAssocArgKeysList [r3.dynAssocArgKeys]) [r3.dynAssocValKeys]
        [r3.nominalKey] (normRawMarkers [r3.rawMarkersOpt]) with
    | some entry =>
      have hunp : (Bool.and (Bool.and (!false) (!false))
          (Bool.or (Bool.or (PolyUnpinRule.Structural == .Unknown) (PolyUnpinRule.Structural == .Unknown))
            (Bool.and (!false) (PolyUnpinRule.Structural == .Unknown))) = true) = False := by decide
      simp only [hunp, ↓reduceIte]
      cases Bool.and entry.pointeeOnly (!a)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases entry.pointeeInfo
        · rfl
        · cases nst
          · rfl
          · cases entry.pointeeOnly
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split
              · have hnot_op : (Bool.and (Bool.or false false)
                    (PolyAdtKind.Enum [("None", 0, []), ("Some", 1, [tv0Id])] == PolyAdtKind.Opaque) = true) = False := by
                  decide
                simp only [hnot_op, ↓reduceIte]
                have htv_po := forIn_opt_poTree { swapShowcaseBundle with oracle := o }
                  { tyArgs := [r3], constArgs := [], traitArgs := [],
                    traitArgParents := if (!(normTraitArgParents []).isEmpty) = true then normTraitArgParents [] else entry.resolvedTraitArgWitnesses }
                  k (resolvePoly?_0_succ o _ false k true false)
                dsimp only [bind, Pure.pure, Except.pure] at htv_po ⊢
                simp only [except_bind_pure_right] at htv_po
                exact congrArg (fun res => Except.bind res _) htv_po
              · rfl
            · rfl
      · rfl
    | none =>
      dsimp only [Except.bind]
      have htv0 : (match MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }
          { tyArgs := [r3], constArgs := [], traitArgs := [], traitArgParents := normTraitArgParents [] }
          tv0Id false (k + 1) false false with
          | .error err =>
            if Bool.or (err.startsWith "out-of-scope: dyn-assoc-trait-bound:")
                (err.startsWith "out-of-scope: custom-box-allocator:") = true then
              do (throw err : Except String PUnit); Pure.pure (ForInStep.yield PUnit.unit)
            else Pure.pure (ForInStep.yield PUnit.unit)
          | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok (.yield ()) := by
        unfold MiniRust.Poly.resolvePoly?; dsimp only [tv0Id]; rw [getPolyTy?_swap_0]
        dsimp only [bind, Except.bind, Pure.pure, Except.pure]
        have hg0 : ([r3] : List ResolvedTy)[0]? = some r3 := rfl
        rw [hg0]; dsimp only
        rw [hr3_po]; rfl
      dsimp only [bind, Except.bind, Pure.pure, Except.pure,
        List.foldl_cons, List.foldl_nil, List.nil_append] at htv0 ⊢
      rw [forIn_list_one_unit htv0]
      dsimp only [bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_self]; rfl

private theorem resolvePoly?_step_oracle (oracle : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle } env id allowPo (m + 5) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle } env id allowPo 5 nst nnt := by
  match id with
  | 0 => exact (resolvePoly?_0_succ oracle env allowPo (m + 4) nst nnt).trans (resolvePoly?_0_succ oracle env allowPo 4 nst nnt).symm
  | 2 => exact (resolvePoly?_2_succ oracle env allowPo (m + 4) nst nnt).trans (resolvePoly?_2_succ oracle env allowPo 4 nst nnt).symm
  | 3 => exact (resolvePoly?_3_succ oracle env allowPo (m + 4) nst nnt).trans (resolvePoly?_3_succ oracle env allowPo 4 nst nnt).symm
  | 5 => exact (resolvePoly?_5_succ oracle env allowPo (m + 3) nst nnt).trans (resolvePoly?_5_succ oracle env allowPo 3 nst nnt).symm
  | 7 => exact (resolvePoly?_7_succ oracle env allowPo (m + 3) nst nnt).trans (resolvePoly?_7_succ oracle env allowPo 3 nst nnt).symm
  | 9 => exact (resolvePoly?_9_succ oracle env allowPo (m + 3) nst nnt).trans (resolvePoly?_9_succ oracle env allowPo 3 nst nnt).symm
  | 1 =>
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_swap_1]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_0_succ oracle env true (m + 3) false false, resolvePoly?_0_succ oracle env true 3 false false]
  | 4 =>
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_swap_4]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_2_succ oracle env true (m + 3) false false, resolvePoly?_2_succ oracle env true 3 false false]
  | 6 =>
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_swap_6]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_5_succ oracle env true (m + 2) false false, resolvePoly?_5_succ oracle env true 2 false false]
  | 8 =>
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_swap_8]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_7_succ oracle env true (m + 2) false false, resolvePoly?_7_succ oracle env true 2 false false]
  | 10 =>
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_swap_10]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_9_succ oracle env true (m + 2) false false, resolvePoly?_9_succ oracle env true 2 false false]
  | n + 11 =>
    rw [resolvePoly?_ge11 oracle env allowPo n (m + 4) nst nnt,
      resolvePoly?_ge11 oracle env allowPo n 4 nst nnt]

theorem swapShowcase_bundleFuelStable (oracle : LayoutOracle) :
    BundleFuelStable X86_64 { swapShowcaseBundle with oracle } := by
  intro env id allowPo fuel nst nnt r hge hres
  obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 5 := ⟨fuel - 5, by omega⟩
  rw [show m + 5 + 1 = (m + 1) + 5 from by omega,
    resolvePoly?_step_oracle oracle env allowPo id (m + 1) nst nnt,
    ← resolvePoly?_step_oracle oracle env allowPo id m nst nnt]
  exact hres

end SwapBundleAndOracleFoundations

/-! ## Section 2: Oracle-Parametric Layout Inversions & `ShareablePoly` Witnesses -/

section OracleAndStructInversions

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}

theorem getPolyTy?_eq_of_eq {b1 b2 : PolyBundle} (h : b1.polyTypes = b2.polyTypes)
    (id : PolyTyId) : getPolyTy? b1 id = getPolyTy? b2 id := by
  unfold getPolyTy?; rw [h]

theorem findAdt?_eq_of_eq {b1 b2 : PolyBundle} (h : b1.adts = b2.adts)
    (id : Nat) : findAdt? b1 id = findAdt? b2 id := by
  unfold findAdt?; rw [h]

theorem unitId_shareable (hpc : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) :
    ShareablePoly κ unitId := by
  intro t' hr
  cases hr with
  | refl _ =>
    intro rty _; rw [getPolyTy?_eq_of_eq hpc]; trivial
  | head hs _ =>
    generalize hteq : TyApp.ofPoly κ unitId = t0 at hs
    cases hs with
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _
    | adtAlias hgp _ _ _ _ _ | adtBox hgp _ _ _ _ _ _ _ | adtStruct hgp _ _ _ _ _ _ _ _ _
    | adtEnum hgp _ _ _ _ _ _ _ _ _ _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpc] at hgp
      cases hgp

theorem u32Id_shareable_app (hpc : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    ShareableApp κ (.poly u32Id tyApps cArgs trArgs) := by
  intro t' hr
  cases hr with
  | refl _ =>
    intro rty _; rw [getPolyTy?_eq_of_eq hpc]; trivial
  | head hs _ =>
    generalize hteq : TyApp.poly u32Id tyApps cArgs trArgs = t0 at hs
    cases hs with
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _
    | adtAlias hgp _ _ _ _ _ | adtBox hgp _ _ _ _ _ _ _ | adtStruct hgp _ _ _ _ _ _ _ _ _
    | adtEnum hgp _ _ _ _ _ _ _ _ _ _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpc] at hgp
      cases hgp

theorem u32Id_shareable (hpc : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) :
    ShareablePoly κ u32Id :=
  u32Id_shareable_app hpc κ _ _ _

theorem resolvePoly?_pair_inv
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ : InstCtx X86_64 GF pc sem) {fuel : Nat} {r : ResolvedTy}
    (hres : κ.resolvePoly? pairId false (fuel + 1) = .ok r) :
    ∃ sizedFields head,
      r.ty = .Tuple sizedFields head none ∧
      sizedFields.length = 2 ∧
      (∀ p ∈ sizedFields, p.2 = scU32Ty) ∧
      NonPackedTy X86_64 r.ty = true ∧
      r.ty.hasNoSafePtrs = true := by
  have hgp : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt : findAdt? pc.bundle pairDeclId = .ok pairAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  obtain ⟨rTys, mConsts, rTraits, rFields, sizedFields, head, unsizedField,
    _, hmap, hty, _, hlay, hwf, hnone, hsome, halign, _⟩ :=
    InstCtx.resolvePoly?_struct_inv κ hgp hadt rfl rfl hres
  have hm3 : (resolvePoly? X86_64 pc.bundle.withFreshClosures { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } u32Id).map (·.ty) =
      .ok scU32Ty := by
    unfold resolvePoly? MiniRust.Poly.resolvePoly?
    have hg3 : getPolyTy? pc.bundle.withFreshClosures u32Id = .ok (.Int scU32Int) := by
      change getPolyTy? pc.bundle u32Id = _
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    rw [hg3]; rfl
  rcases hmap' : List.mapM (fun id => resolvePoly? X86_64 pc.bundle.withFreshClosures { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } id) [u32Id, u32Id] with _ | rFs
  · rw [hmap'] at hmap; cases hmap
  · rw [hmap'] at hmap
    injection hmap with hrEq
    subst hrEq
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmap'
    rcases hr0 : resolvePoly? X86_64 pc.bundle.withFreshClosures { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } u32Id with _ | r0
    · rw [hr0] at hmap'; cases hmap'
    · rw [hr0] at hmap'
      dsimp only at hmap'
      injection hmap' with hrFsEq
      have hr0ty : r0.ty = scU32Ty := by
        rw [hr0] at hm3
        simp only [Except.map, Except.ok.injEq] at hm3
        exact hm3
      have hrFseq : rFs = [r0, r0] := hrFsEq.symm
      subst hrFseq
      have huf : unsizedField = none := by
        cases unsizedField with
        | none => rfl
        | some uf =>
          exfalso
          obtain ⟨hlt, _, _, hufEq⟩ := hsome uf rfl
          have huf_u32 : uf = scU32Ty := by
            rw [hufEq]
            rcases sizedFields with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
          subst huf_u32
          rw [hty] at hlay
          simp only [Ty.layout?] at hlay
          let scAl4 : Align := (Align.fromBytesConst 4).get (by decide)
          have hsc : scU32Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 4) scAl4) := by rfl
          rw [hsc] at hlay
          dsimp only at hlay
          injection hlay with hlEq
          have hpwf := hwf
          unfold PointeeInfo.checkWf at hpwf
          simp only [bind, Except.bind, ← hlEq, LayoutStrategy.checkWf, LayoutStrategy.isSized,
            ensureWfPure] at hpwf
          simp only [Bool.not_true, Bool.not_false] at hpwf
          rcases hth : TupleHeadLayout.checkWf X86_64 head with _ | _ <;> rw [hth] at hpwf
          · cases hpwf
          · simp only at hpwf
            split at hpwf
            · cases hpwf
            · rename_i heq
              split at heq <;> cases heq
      subst huf
      obtain ⟨hlen, hidx⟩ := hnone rfl
      have hlen2 : sizedFields.length = 2 := by simpa using hlen
      have hf2 : ∀ p ∈ sizedFields, p.2 = scU32Ty := by
        intro p hp
        obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
        rw [← hpi]
        have hi2 : i < [r0, r0].length := by simpa [hlen2] using hi
        rw [hidx i hi2 hi]
        rcases i with _ | _ | n
        · simp [hr0ty]
        · simp [hr0ty]
        · exfalso; simp only [List.length_cons, List.length_nil] at hi2; omega
      have hnp : NonPackedTy X86_64 r.ty = true := by
        rw [hty]
        unfold NonPackedTy
        rw [List.all_eq_true]
        intro ⟨off, fty⟩ hmem
        have hfty : fty = scU32Ty := hf2 (off, fty) hmem
        subst hfty
        let scAl4 : Align := (Align.fromBytesConst 4).get (by decide)
        have hsc : scU32Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 4) scAl4) := by rfl
        dsimp only
        rw [hsc]
        have hnoPack : ∀ p : Nat, pairAdtDecl.repr.alignModif ≠ some (.Pack p) := by
          intro p hp; cases hp
        obtain ⟨hle, hdvd⟩ := halign hnoPack off scU32Ty (Size.fromBytesConst 4) scAl4 hmem hsc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Align.isAligned, beq_iff_eq]
        refine ⟨hle, Int.emod_eq_zero_of_dvd hdvd⟩
      have hnosafe : r.ty.hasNoSafePtrs = true := by
        rw [hty]
        rcases sizedFields with _ | ⟨⟨o0, t0⟩, _ | ⟨⟨o1, t1⟩, _ | _⟩⟩
        · simp at hlen2
        · simp at hlen2
        · have hp0 : t0 = scU32Ty := hf2 (o0, t0) (by simp)
          have hp1 : t1 = scU32Ty := hf2 (o1, t1) (by simp)
          subst hp0; subst hp1
          simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, scU32Ty]
        · simp at hlen2
      exact ⟨sizedFields, head, hty, hlen2, hf2, hnp, hnosafe⟩

theorem pairId_shareable
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ : InstCtx X86_64 GF pc sem) :
    ShareablePoly κ pairId := by
  intro t' hr
  cases hr with
  | refl _ =>
    intro rty hres
    rw [getPolyTy?_eq_of_eq hpoly]
    intro adt hadt _ _ _ _
    change NonPackedTy X86_64 rty.ty = true
    have hres' : κ.resolvePoly? pairId false 64 = .ok rty := by
      have hof := TyApp.resolve?_ofPoly pc κ pairId false 64
      exact hof.symm.trans hres
    obtain ⟨_, _, _, _, _, hnp, _⟩ := resolvePoly?_pair_inv hpoly hadts κ hres'
    exact hnp
  | head hs hr' =>
    generalize hteq : TyApp.ofPoly κ pairId = t0 at hs
    cases hs with
    | adtStruct hgp _ _ hadt _ hsem _ _ hkind hmem =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      injection hgp with hpEq
      cases hpEq
      rw [findAdt?_eq_of_eq hadts] at hadt
      injection hadt with haEq
      subst haEq
      injection hkind with hfEq
      subst hfEq
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with h | h <;> rw [h] at hr' <;> exact u32Id_shareable_app hpoly κ _ _ _ _ hr'
    | adtAlias hgp _ _ hadt _ hkind | adtBox hgp _ _ hadt _ _ hkind _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      injection hgp with hpEq
      cases hpEq
      rw [findAdt?_eq_of_eq hadts] at hadt
      injection hadt with haEq
      subst haEq
      cases hkind
    | adtEnum hgp _ _ hadt _ _ _ _ hkind _ _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      injection hgp with hpEq
      cases hpEq
      rw [findAdt?_eq_of_eq hadts] at hadt
      injection hadt with haEq
      subst haEq
      cases hkind
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      cases hgp

theorem resolvePoly?_opt_enum_inv
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ : InstCtx X86_64 GF pc sem) {id : PolyTyId}
    (hid : (id = optTv0Id ∧ ∃ I, κ.tyArgs[0]? = some I) ∨ id = optU32Id)
    {fuel : Nat} {r : ResolvedTy}
    (hres : κ.resolvePoly? id false (fuel + 1) = .ok r) :
    ∃ vmap discTy disc size align,
      r.ty = .Enum vmap discTy disc size align ∧
      vmap.entries.length = 2 ∧
      r.pointee.layout = .Sized size align ∧
      Ty.Wf X86_64 pc.env.prog r.ty := by
  have hadt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  rcases hid with ⟨rfl, _⟩ | rfl
  · have hgp : getPolyTy? pc.bundle optTv0Id = .ok (.Adt optDeclId [0] [] []) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    obtain ⟨_, _, _, rVariants, vmap, discTy, disc, size, align,
      _, hmap, hty, hwf, _, hlay, _, hlen, _⟩ :=
      InstCtx.resolvePoly?_enum_inv κ hgp hadt rfl rfl hres
    have hrlen : rVariants.length = 2 := by
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmap
      cases h0 : resolvePoly? X86_64 pc.bundle.withFreshClosures { tyArgs := _, constArgs := _, traitArgs := _ } tv0Id with
      | error _ => rw [h0] at hmap; cases hmap
      | ok r0 =>
        rw [h0] at hmap
        injection hmap with heq
        simp [← heq]
    exact ⟨vmap, discTy, disc, size, align, hty, by omega, hlay, hwf⟩
  · have hgp : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    obtain ⟨_, _, _, rVariants, vmap, discTy, disc, size, align,
      _, hmap, hty, hwf, _, hlay, _, hlen, _⟩ :=
      InstCtx.resolvePoly?_enum_inv κ hgp hadt rfl rfl hres
    have hrlen : rVariants.length = 2 := by
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmap
      cases h0 : resolvePoly? X86_64 pc.bundle.withFreshClosures { tyArgs := _, constArgs := _, traitArgs := _ } tv0Id with
      | error _ => rw [h0] at hmap; cases hmap
      | ok r0 =>
        rw [h0] at hmap
        injection hmap with heq
        simp [← heq]
    exact ⟨vmap, discTy, disc, size, align, hty, by omega, hlay, hwf⟩

end OracleAndStructInversions

/-! ## Section 3: Part 1 — Generic `swap<T>` Verified ONCE & Instantiated at ZST + `u32` + `Pair` -/

section Part1Helpers

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]

private theorem swap_perm_cons_extract {α : Type _} {xs ys : List α} {x : α}
    (hperm : List.Perm xs (x :: ys)) :
    ∃ pref suff, xs = pref ++ x :: suff ∧ List.Perm (pref ++ suff) ys := by
  have hmem : x ∈ xs := hperm.symm.subset (List.mem_cons_self ..)
  rcases List.append_of_mem hmem with ⟨pref, suff, rfl⟩
  exact ⟨pref, suff, rfl, (List.perm_cons x).mp (List.perm_middle.symm.trans hperm)⟩

private theorem swap_mapEntriesUnique_of_nodup {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {entries : List (K × V)} (hnodup : (entries.map Prod.fst).Nodup) :
    mapEntriesUnique entries = true := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [mapEntriesUnique, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun p hp => ?_, ih hnodup.2⟩
    simp only [bne_iff_ne, ne_eq]
    intro hcmp
    exact hnodup.1 (by
      rw [Std.LawfulEqOrd.eq_of_compare hcmp]
      exact List.mem_map_of_mem (f := Prod.fst) hp)

private theorem swap_specMap_get_of_perm_nodup {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {entries ys : List (K × V)} (hperm : List.Perm entries ys)
    (hnodup : (ys.map Prod.fst).Nodup) {k : K} {v : V} (hmem : (k, v) ∈ ys) :
    (SpecMap.mk entries).get k = some v :=
  specMap_get_of_mem_unique (swap_mapEntriesUnique_of_nodup ((hperm.map Prod.fst).nodup_iff.mpr hnodup))
    (hperm.symm.subset hmem)

theorem swap_mk_localPlace {frame : StackFrame (BasicMem X86_64)} {x : Nat} {id : AllocId}
    {ba : Int} {ty : MiniRust.Ty} {sz : Size} {al : Align}
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hget : frame.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF} localPlace X86_64 frame x id ba ty sz al := by
  iintro #Hinfo
  unfold localPlace
  isplitr; · ipureintro; exact ⟨hfty, hget⟩
  iexact Hinfo

theorem swap_iwp_checkValueDeref_refMut_live
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac)
    (mv : MrValue) (pointee : PointeeInfo) (ty : MiniRust.Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hplay : pointee.layout = .Sized sz al)
    (hmeta : p.ptr.metadata = none) :
    iprop(live_place_pts X86_64 env p dq mv ty ∗ live_place_inbounds X86_64 p sz) ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable pointee))).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun _ => iprop(live_place_pts X86_64 env p dq mv ty ∗ live_place_inbounds X86_64 p sz) }} := by
  have hsp : (PtrType.Ref .Mutable pointee).safePointee = some pointee := rfl
  have hsz : env.computeSize pointee.layout p.ptr.metadata = .ret sz := by
    rw [hplay, hmeta]; rfl
  iintro ⟨Hp, #Hinb⟩
  ihave Hw := iwp_checkValueDerefLang_ptr_live (threadWP env TermPost) NoErrPost tid env
    p dq mv ty (.Ref .Mutable pointee) pointee sz al hsp hsz hlay $$ [Hp Hinb]
  · isplitl [Hp]; · iexact Hp
    iexact Hinb
  iapply wpi_wand $$ Hw
  iintro %_ Hp'
  isplitl [Hp']; · iexact Hp'
  iexact Hinb

private theorem live_place_pts_extract_enum_variant
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac) (mv : MrValue)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator) (sz : Size) (al : Align) :
    live_place_pts X86_64 env p dq mv (.Enum vmap dt disc sz al) ⊢@{IProp GF}
      ∃ d data, ⌜mv = .Variant d data⌝ ∗
        live_place_pts X86_64 env p dq (.Variant d data) (.Enum vmap dt disc sz al) := by
  iintro Hpts
  icases live_place_pts_extract_valid env p dq mv (.Enum vmap dt disc sz al) $$ Hpts with ⟨Hpts', Hv⟩
  cases mv with
  | Variant d data =>
    iexists d, data
    isplitr; · ipureintro; rfl
    iexact Hpts'
  | Int _ | Bool _ | Ptr _ | Tuple _ | Union _ =>
    iunfold val_valid at Hv
    iexfalso; iexact Hv

end Part1Helpers

private def ScCoreEq (r1 r2 : ResolvedTy) : Prop :=
  r2.ty = r1.ty ∧ r2.pointee = r1.pointee ∧ r2.isPointeeOnly = r1.isPointeeOnly ∧
  r2.isCycleStub = r1.isCycleStub ∧ r2.dynAssocs = r1.dynAssocs ∧
  r2.dynAssocArgKeys = r1.dynAssocArgKeys ∧ r2.dynAssocValKeys = r1.dynAssocValKeys ∧
  r2.nominalKey = r1.nominalKey ∧ r2.rawUnpin? = r1.rawUnpin? ∧
  r2.rawUnsafeUnpin? = r1.rawUnsafeUnpin?

private theorem sc_rawMarkersOpt_of_coreEq {r1 r2 : ResolvedTy} (h : ScCoreEq r1 r2) :
    ResolvedTy.rawMarkersOpt r2 = ResolvedTy.rawMarkersOpt r1 := by
  rcases h with ⟨_, hpt, _, _, _, _, _, _, hru, hruu⟩
  unfold ResolvedTy.rawMarkersOpt ResolvedTy.isRawUnpin ResolvedTy.isRawUnsafeUnpin
  rw [hpt, hru, hruu]

private theorem sc_except_bind_ok_val {ε α β : Type _} (a : α) (f : α → Except ε β) :
    Except.bind (.ok a) f = f a := rfl

private theorem sc_except_match_ok {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : Except.bind x f = Except.ok b) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases hx : x with
  | error _ => simp [hx, Except.bind] at h
  | ok a => simp [hx, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem sc_forIn_nil_apply {env2 : MonoEnv} {bundle : PolyBundle}
    {adt : PolyAdtDecl} {allowPo nst2 : Bool} {fuel' : Nat}
    {errHandler : String → Except String (ForInStep (List ResolvedTy))}
    {k : List ResolvedTy → Except String ResolvedTy} {P : ResolvedTy → Prop}
    (hk : ∃ r2, k [] = .ok r2 ∧ P r2) :
    ∃ r2, Except.bind (forIn ([] : List PolyTyId).zipIdx ([] : List ResolvedTy) fun x acc =>
      match MiniRust.Poly.resolvePoly? X86_64 bundle env2 x.1
          (allowPo || !adtUsesTypeVarByValue bundle adt x.2) fuel'
          (nst2 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt x.2 (includeZeroArray := true)) true with
      | Except.ok r => Except.bind (Pure.pure r) fun rArg =>
          Pure.pure (ForInStep.yield (acc ++ [rArg]))
      | Except.error err => errHandler err) k = Except.ok r2 ∧ P r2 := by
  simp only [List.zipIdx_nil, List.forIn_nil, Pure.pure, Except.pure, Except.bind]
  exact hk

private theorem sc_forIn_single_apply {id0 : PolyTyId} {env2 : MonoEnv} {bundle : PolyBundle}
    {adt : PolyAdtDecl} {allowPo nst2 : Bool} {fuel' : Nat} {ra2 : ResolvedTy}
    {errHandler : String → Except String (ForInStep (List ResolvedTy))}
    {k : List ResolvedTy → Except String ResolvedTy} {P : ResolvedTy → Prop}
    (hra2 : MiniRust.Poly.resolvePoly? X86_64 bundle env2 id0
        (allowPo || !adtUsesTypeVarByValue bundle adt 0) fuel'
        (nst2 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt 0 (includeZeroArray := true)) true = .ok ra2)
    (hk : ∃ r2, k [ra2] = .ok r2 ∧ P r2) :
    ∃ r2, Except.bind (forIn [id0].zipIdx ([] : List ResolvedTy) fun x acc =>
      match MiniRust.Poly.resolvePoly? X86_64 bundle env2 x.1
          (allowPo || !adtUsesTypeVarByValue bundle adt x.2) fuel'
          (nst2 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt x.2 (includeZeroArray := true)) true with
      | Except.ok r => Except.bind (Pure.pure r) fun rArg =>
          Pure.pure (ForInStep.yield (acc ++ [rArg]))
      | Except.error err => errHandler err) k = Except.ok r2 ∧ P r2 := by
  have heq : (forIn [id0].zipIdx ([] : List ResolvedTy) fun x acc =>
      match MiniRust.Poly.resolvePoly? X86_64 bundle env2 x.1
          (allowPo || !adtUsesTypeVarByValue bundle adt x.2) fuel'
          (nst2 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt x.2 (includeZeroArray := true)) true with
      | Except.ok r => Except.bind (Pure.pure r) fun rArg =>
          Pure.pure (ForInStep.yield (acc ++ [rArg]))
      | Except.error err => errHandler err) = Except.ok [ra2] := by
    simp only [List.zipIdx_cons, Nat.zero_add, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
      bind, Except.bind, Pure.pure, Except.pure, hra2, List.nil_append]
  rw [heq]; exact hk

private theorem sc_forIn_single_ok {id0 : PolyTyId} {env1 : MonoEnv} {bundle : PolyBundle}
    {adt : PolyAdtDecl} {allowPo nst1 : Bool} {fuel' : Nat} {rTys : List ResolvedTy}
    {errHandler : String → Except String (ForInStep (List ResolvedTy))}
    (herr : ∀ err, ∃ e, errHandler err = .error e)
    (h : (forIn [id0].zipIdx ([] : List ResolvedTy) fun (t, idx) acc =>
      match MiniRust.Poly.resolvePoly? X86_64 bundle env1 t
          (allowPo || !adtUsesTypeVarByValue bundle adt idx) fuel'
          (nst1 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true with
      | Except.ok r => Pure.pure (ForInStep.yield (acc ++ [r]))
      | Except.error err => errHandler err) = Except.ok rTys) :
    ∃ ra, MiniRust.Poly.resolvePoly? X86_64 bundle env1 id0
        (allowPo || !adtUsesTypeVarByValue bundle adt 0) fuel'
        (nst1 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt 0 (includeZeroArray := true)) true = .ok ra ∧
      rTys = [ra] := by
  simp only [List.zipIdx_cons, Nat.zero_add, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
    bind, Except.bind, Pure.pure, Except.pure] at h
  cases hr : MiniRust.Poly.resolvePoly? X86_64 bundle env1 id0 _ fuel' _ true with
  | ok ra =>
    rw [hr] at h; dsimp only at h; cases h; exact ⟨ra, rfl, rfl⟩
  | error err =>
    rw [hr] at h; dsimp only at h
    obtain ⟨e, he⟩ := herr err
    rw [he] at h
    cases h

private theorem sc_forIn_list_except_ok_yield {ε α β : Type} (xs : List α) (init : β) (f : α → β → β) :
    (forIn xs init (fun x acc => Except.ok (ForInStep.yield (f x acc))) : Except ε β) =
    .ok (xs.foldl (fun acc x => f x acc) init) := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil, Pure.pure, Except.pure, List.foldl_nil]
  | cons x xs ih =>
    simp only [List.forIn_cons, bind, Except.bind, List.foldl_cons]
    exact ih (f x init)

private theorem sc_forIn_punit_throw_ok {α β : Type _} {l : List α}
    {f : α → PUnit → Except String (ForInStep PUnit)} {k : PUnit → Except String β} {r : β}
    (hf : ∀ a u, (f a u = .ok (.yield u)) ∨ ∃ e, f a u = .error e)
    (h : Except.bind (forIn l PUnit.unit f) k = .ok r) :
    k PUnit.unit = .ok r := by
  induction l with
  | nil => simp only [List.forIn_nil, Pure.pure, Except.pure, Except.bind] at h; exact h
  | cons a l ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    rcases hf a PUnit.unit with hok | ⟨e, herr⟩
    · rw [hok] at h; dsimp only at h; exact ih h
    · rw [herr] at h; cases h

private def ScEnvEq (env1 env2 : MonoEnv) : Prop :=
  List.Forall₂ (fun a b => ScCoreEq a b ∧ b.nicheTree = a.nicheTree) env1.tyArgs env2.tyArgs ∧
  env1.constArgs = env2.constArgs ∧ env1.traitArgs = env2.traitArgs

private theorem sc_envEq_refl (env : MonoEnv) : ScEnvEq env env := by
  refine ⟨?_, rfl, rfl⟩
  induction env.tyArgs with
  | nil => exact .nil
  | cons x xs ih => exact .cons ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ ih

private theorem sc_envEq_nil : ScEnvEq { tyArgs := [], constArgs := [], traitArgs := [] }
    { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨.nil, rfl, rfl⟩

private theorem sc_envEq_get0 {env1 env2 : MonoEnv} (henv : ScEnvEq env1 env2)
    {r0 : ResolvedTy} (h : env1.tyArgs[0]? = some r0) :
    ∃ r0', env2.tyArgs[0]? = some r0' ∧ ScCoreEq r0 r0' ∧ r0'.nicheTree = r0.nicheTree := by
  cases hfa : env1.tyArgs with
  | nil => simp [hfa] at h
  | cons a1 as1 =>
    cases hfa2 : env2.tyArgs with
    | nil =>
      have h1 := henv.1; rw [hfa, hfa2] at h1; cases h1
    | cons a2 as2 =>
      have h1 := henv.1; rw [hfa, hfa2] at h1
      cases h1 with
      | cons ha _ =>
        simp only [hfa, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h; exact ⟨a2, rfl, ha⟩

private theorem resolvePoly?_swap_tv0_trees
    {bundle : PolyBundle} (hpoly : bundle.polyTypes = swapShowcaseBundle.polyTypes)
    {env1 env2 : MonoEnv} (henv : ScEnvEq env1 env2)
    (allowPo : Bool) (fuel : Nat) (nst1 nst2 : Bool) (r1 : ResolvedTy)
    (h : MiniRust.Poly.resolvePoly? X86_64 bundle env1 0 allowPo fuel nst1 true = .ok r1) :
    ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 0 allowPo fuel nst2 true = .ok r2 ∧
      ScCoreEq r1 r2 ∧ r2.nicheTree = r1.nicheTree := by
  cases fuel with
  | zero => simp [MiniRust.Poly.resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' =>
    have hgp : getPolyTy? bundle 0 = .ok (.TypeVar 0 0) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    unfold MiniRust.Poly.resolvePoly? at h ⊢
    rw [hgp] at h ⊢; dsimp only [bind, Except.bind] at h ⊢
    cases hta : env1.tyArgs[0]? with
    | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
    | some r0 =>
      rw [hta] at h; dsimp only at h
      obtain ⟨r0', hta2, hcore0, hnt0⟩ := sc_envEq_get0 henv hta
      rw [hta2]; dsimp only
      rcases hcore0 with ⟨hty0, hpt0, hpo0, hcs0, hda0, hdak0, hdvk0, hnk0, hru0, hruu0⟩
      rw [hpo0]
      by_cases hpo : (r0.isPointeeOnly && !allowPo) = true
      · simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hpo, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Pure.pure] at h ⊢
        unfold Except.pure at h
        cases h
        exact ⟨_, rfl, ⟨hty0, hpt0, rfl, hcs0, hda0, hdak0, hdvk0, hnk0, hru0, hruu0⟩, hnt0⟩

private theorem resolvePoly?_swap_u32_trees
    {bundle : PolyBundle} (hpoly : bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (env1 env2 : MonoEnv) (allowPo : Bool) (fuel : Nat) (nst1 nst2 : Bool) (r1 : ResolvedTy)
    (h : MiniRust.Poly.resolvePoly? X86_64 bundle env1 3 allowPo fuel nst1 true = .ok r1) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env2 3 allowPo fuel nst2 true = .ok r1 := by
  cases fuel with
  | zero => simp [MiniRust.Poly.resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' =>
    have hgp : getPolyTy? bundle 3 = .ok (.Int scU32Int) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    unfold MiniRust.Poly.resolvePoly? at h ⊢
    rw [hgp] at h ⊢; exact h

private theorem sc_if_throw_ok {α : Type} {c : Bool} {msg : String}
    {k : Except String α} {r : α}
    (h : (if c = true then
            match (throw msg : Except String Unit) with
            | Except.error err => Except.error err | Except.ok _ => k
          else k) = Except.ok r) :
    c = false ∧ k = Except.ok r := by
  cases c with
  | true =>
    dsimp only [↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
    exact sc_err_ne_ok h
  | false => exact ⟨rfl, h⟩

private theorem resolvePoly?_swap_false_false_refMut
    {bundle : PolyBundle} {fuel' : Nat} {env1 env2 : MonoEnv} {id inner : PolyTyId}
    {allowPo nst1 nnt1 : Bool} {r1 : ResolvedTy}
    (hgp : getPolyTy? bundle id = .ok (.Ref .Mutable inner))
    (hih : ∀ rPt1, MiniRust.Poly.resolvePoly? X86_64 bundle env1 inner true fuel' false false = .ok rPt1 →
      ∃ rPt2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 inner true fuel' false false = .ok rPt2 ∧
        ScCoreEq rPt1 rPt2)
    (h : MiniRust.Poly.resolvePoly? X86_64 bundle env1 id allowPo (fuel' + 1) nst1 nnt1 = .ok r1) :
    ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 id allowPo (fuel' + 1) false false = .ok r2 ∧
      ScCoreEq r1 r2 := by
  unfold MiniRust.Poly.resolvePoly? at h ⊢; rw [hgp] at h ⊢; dsimp only [bind] at h ⊢
  rw [sc_except_bind_ok_val] at h ⊢; dsimp only at h ⊢
  obtain ⟨rPt1, hpt1, hrest1⟩ := sc_except_match_ok h
  obtain ⟨rPt2, hpt2, hcore⟩ := hih rPt1 hpt1
  rw [hpt2]; try dsimp only [bind]
  rw [sc_except_bind_ok_val]
  rcases hcore with ⟨_, hpt_eq, _, hcs_eq, _, _, _, hnk_eq, _, _⟩
  rw [hpt_eq, hcs_eq, hnk_eq]
  obtain ⟨rSc, hsc, hret⟩ := sc_except_match_ok hrest1
  rw [hsc]; try dsimp only [bind] at hret ⊢
  rw [sc_except_bind_ok_val]
  change Except.ok _ = Except.ok r1 at hret
  cases hret
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem resolvePoly?_swap_false_false_pair
    {bundle : PolyBundle} (hpoly : bundle.polyTypes = swapShowcaseBundle.polyTypes)
    {fuel' : Nat} {env1 env2 : MonoEnv} {allowPo nst1 nnt1 : Bool} {r1 : ResolvedTy}
    (ih : ∀ (e1 e2 : MonoEnv) (id : PolyTyId) (a ns nn : Bool) (r : ResolvedTy),
      ScEnvEq e1 e2 → MiniRust.Poly.resolvePoly? X86_64 bundle e1 id a fuel' ns nn = .ok r →
      ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle e2 id a fuel' false false = .ok r2 ∧ ScCoreEq r r2)
    (h : MiniRust.Poly.resolvePoly? X86_64 bundle env1 5 allowPo (fuel' + 1) nst1 nnt1 = .ok r1) :
    ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 5 allowPo (fuel' + 1) false false = .ok r2 ∧
      ScCoreEq r1 r2 := by
  have hgp : getPolyTy? bundle 5 = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  unfold MiniRust.Poly.resolvePoly? at h ⊢; rw [hgp] at h ⊢
  dsimp only [bind] at h ⊢
  rw [sc_except_bind_ok_val] at h ⊢; try dsimp only at h ⊢
  cases hadt : findAdt? bundle pairDeclId with
  | error _ => simp [hadt, Except.bind] at h
  | ok adt =>
    rw [hadt] at h
    try dsimp only [bind] at h ⊢
    rw [sc_except_bind_ok_val] at h ⊢; try dsimp only at h ⊢
    obtain ⟨rTys1, hforT1, hrest1⟩ := sc_except_match_ok h
    have hr1 : rTys1 = [] := by
      simp only [List.zipIdx_nil, List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hforT1
      exact hforT1.symm
    subst hr1
    obtain ⟨mConsts1, hforC1, hrest2⟩ := sc_except_match_ok hrest1
    have hmc1 : mConsts1 = [] := by
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hforC1
      exact hforC1.symm
    subst hmc1
    obtain ⟨rTr1, hforTr1, hrest3⟩ := sc_except_match_ok hrest2
    have htr1 : rTr1 = ([], []) := by
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hforTr1
      exact hforTr1.symm
    subst htr1
    simp only [List.zipIdx_nil, List.forIn_nil, Pure.pure, Except.pure]
    rw [sc_except_bind_ok_val, sc_except_bind_ok_val, sc_except_bind_ok_val]
    cases hk : adt.kind with
    | Alias inner =>
      rw [hk] at hrest3; dsimp only at hrest3 ⊢
      exact ih _ _ inner allowPo nst1 nnt1 r1 sc_envEq_nil hrest3
    | Struct _ | Union _ | Enum _ | Opaque =>
      rw [hk] at hrest3; dsimp only [bind, Except.bind] at hrest3 ⊢
      obtain ⟨hunp, hrest3⟩ := sc_if_throw_ok hrest3
      rw [hunp]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hlook : bundle.oracle.lookup? pairDeclId (([] : List ResolvedTy).map (·.ty)) []
          (([] : List ResolvedTy).map (·.pointee)) [] (([] : List ResolvedTy).map (·.isPointeeOnly))
          (normNicheTrees (([] : List ResolvedTy).map (·.nicheTree)))
          (normDynAssocs (([] : List ResolvedTy).map (·.dynAssocs)))
          (normDynAssocArgKeysList (([] : List ResolvedTy).map (·.dynAssocArgKeys)))
          (([] : List ResolvedTy).map (·.dynAssocValKeys)) (([] : List ResolvedTy).map (·.nominalKey))
          (normRawMarkers (([] : List ResolvedTy).map ResolvedTy.rawMarkersOpt)) with
      | none =>
        rw [hlook] at hrest3
        dsimp only [bind, Except.bind] at hrest3
        obtain ⟨_, hrest3⟩ := sc_if_throw_ok hrest3
        dsimp only [forIn, forIn', List.forIn', List.forIn'.loop,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hrest3
        by_cases hf61 : fuel' ≥ 61
        · simp only [hf61, ↓reduceIte] at hrest3
          split at hrest3 <;> first | exact sc_err_ne_ok hrest3 | (split at hrest3 <;> exact sc_err_ne_ok hrest3)
        · simp only [hf61, ↓reduceIte] at hrest3
          split at hrest3 <;> exact sc_err_ne_ok hrest3
      | some entry =>
        rw [hlook] at hrest3; dsimp only at hrest3 ⊢
        by_cases hpo : (entry.pointeeOnly && !allowPo) = true
        · simp [hpo, throw, throwThe, MonadExceptOf.throw] at hrest3
        · simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hrest3 ⊢
          cases hpi : entry.pointeeInfo with
          | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest3
          | some pi =>
            rw [hpi] at hrest3; dsimp only [Pure.pure, Except.pure] at hrest3 ⊢
            simp only [sc_forIn_list_except_ok_yield,
              Bool.not_false, ↓reduceIte, List.zipIdx_nil, List.any_nil, List.head?_nil, Bool.or_false] at hrest3 ⊢
            cases hnst : nst1 <;>
              simp only [hnst, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hrest3
            · change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · cases hpo2 : entry.pointeeOnly <;>
                simp only [hpo2, ↓reduceIte, Bool.false_eq_true] at hrest3
              · cases hbc : (bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains pairDeclId) <;>
                  simp only [hbc, ↓reduceIte, Bool.false_eq_true] at hrest3
                · change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
                  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · split at hrest3 <;> (try dsimp only at hrest3) <;>
                    (try simp only [sc_except_bind_ok_val] at hrest3)
                  all_goals
                    change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
                    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
                exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem resolvePoly?_swap_false_false_opt1
    {bundle : PolyBundle} {fuel' : Nat} {env1 env2 : MonoEnv} {id argId : PolyTyId}
    {allowPo nst1 nnt1 : Bool} {r1 : ResolvedTy}
    (hgp : getPolyTy? bundle id = .ok (.Adt optDeclId [argId] [] []))
    (ih : ∀ (e1 e2 : MonoEnv) (id : PolyTyId) (a ns nn : Bool) (r : ResolvedTy),
      ScEnvEq e1 e2 → MiniRust.Poly.resolvePoly? X86_64 bundle e1 id a fuel' ns nn = .ok r →
      ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle e2 id a fuel' false false = .ok r2 ∧ ScCoreEq r r2)
    (harg : ∀ (argPo nstArg : Bool) (ra1 : ResolvedTy),
      MiniRust.Poly.resolvePoly? X86_64 bundle env1 argId argPo fuel' nstArg true = .ok ra1 →
      ∃ ra2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 argId argPo fuel' false true = .ok ra2 ∧
        ScCoreEq ra1 ra2 ∧ ra2.nicheTree = ra1.nicheTree)
    (h : MiniRust.Poly.resolvePoly? X86_64 bundle env1 id allowPo (fuel' + 1) nst1 nnt1 = .ok r1) :
    ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 id allowPo (fuel' + 1) false false = .ok r2 ∧
      ScCoreEq r1 r2 := by
  unfold MiniRust.Poly.resolvePoly? at h ⊢; rw [hgp] at h ⊢
  dsimp only [bind] at h ⊢
  rw [sc_except_bind_ok_val] at h ⊢; try dsimp only at h ⊢
  cases hadt : findAdt? bundle optDeclId with
  | error _ => simp [hadt, Except.bind] at h
  | ok adt =>
    rw [hadt] at h; try dsimp only [bind] at h ⊢
    rw [sc_except_bind_ok_val] at h ⊢; try dsimp only at h ⊢
    obtain ⟨rTys1, hforT1, hrest1⟩ := sc_except_match_ok h
    obtain ⟨ra1, hra1, hr1⟩ := sc_forIn_single_ok (fun err => by
      split
      · split
        · rename_i boxErr _
          exact ⟨boxErr, by simp [Except.bind, throw, throwThe, MonadExceptOf.throw]⟩
        · exact ⟨err, by simp [Except.bind, throw, throwThe, MonadExceptOf.throw]⟩
      · exact ⟨err, rfl⟩) hforT1
    subst hr1
    obtain ⟨mConsts1, hforC1, hrest2⟩ := sc_except_match_ok hrest1
    have hmc1 : mConsts1 = [] := by
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hforC1; exact hforC1.symm
    subst hmc1
    obtain ⟨rTr1, hforTr1, hrest3⟩ := sc_except_match_ok hrest2
    have htr1 : rTr1 = ([], []) := by
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hforTr1; exact hforTr1.symm
    subst htr1
    obtain ⟨ra2, hra2, hcore_a, hnt_a⟩ := harg _ _ ra1 hra1
    refine sc_forIn_single_apply (nst2 := false) hra2 ?_
    simp only [List.forIn_nil, Pure.pure, Except.pure]
    rw [sc_except_bind_ok_val, sc_except_bind_ok_val]
    cases hk : adt.kind with
    | Alias inner =>
      rw [hk] at hrest3; dsimp only at hrest3 ⊢
      exact ih { tyArgs := [ra1], constArgs := [], traitArgs := [] }
        { tyArgs := [ra2], constArgs := [], traitArgs := [] }
        inner allowPo nst1 nnt1 r1 ⟨.cons ⟨hcore_a, hnt_a⟩ .nil, rfl, rfl⟩ hrest3
    | Struct _ | Union _ | Enum _ | Opaque =>
      rw [hk] at hrest3; dsimp only [bind, Except.bind] at hrest3 ⊢
      obtain ⟨hunp, hrest3⟩ := sc_if_throw_ok hrest3
      rw [hunp]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hrm := sc_rawMarkersOpt_of_coreEq hcore_a
      rcases hcore_a with ⟨hty_a, hpt_a, hpo_a, hcs_a, hda_a, hdak_a, hdvk_a, hnk_a, _, _⟩
      have hm1 : ([ra2].map (·.ty)) = ([ra1].map (·.ty)) := by simp [hty_a]
      have hm2 : ([ra2].map (·.pointee)) = ([ra1].map (·.pointee)) := by simp [hpt_a]
      have hm3 : ([ra2].map (·.isPointeeOnly)) = ([ra1].map (·.isPointeeOnly)) := by simp [hpo_a]
      have hm4 : ([ra2].map (·.nicheTree)) = ([ra1].map (·.nicheTree)) := by simp [hnt_a]
      have hm5 : ([ra2].map (·.dynAssocs)) = ([ra1].map (·.dynAssocs)) := by simp [hda_a]
      have hm6 : ([ra2].map (·.dynAssocArgKeys)) = ([ra1].map (·.dynAssocArgKeys)) := by simp [hdak_a]
      have hm7 : ([ra2].map (·.dynAssocValKeys)) = ([ra1].map (·.dynAssocValKeys)) := by simp [hdvk_a]
      have hm8 : ([ra2].map (·.nominalKey)) = ([ra1].map (·.nominalKey)) := by simp [hnk_a]
      have hm9 : ([ra2].map ResolvedTy.rawMarkersOpt) = ([ra1].map ResolvedTy.rawMarkersOpt) := by simp [hrm]
      rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]
      cases hlook : bundle.oracle.lookup? optDeclId ([ra1].map (·.ty)) [] ([ra1].map (·.pointee)) [] ([ra1].map (·.isPointeeOnly))
          (normNicheTrees ([ra1].map (·.nicheTree))) (normDynAssocs ([ra1].map (·.dynAssocs)))
          (normDynAssocArgKeysList ([ra1].map (·.dynAssocArgKeys))) ([ra1].map (·.dynAssocValKeys)) ([ra1].map (·.nominalKey))
          (normRawMarkers ([ra1].map ResolvedTy.rawMarkersOpt)) with
      | none =>
        rw [hlook] at hrest3
        dsimp only [bind, Except.bind] at hrest3
        obtain ⟨_, hrest3⟩ := sc_if_throw_ok hrest3
        dsimp only [forIn, forIn', List.forIn', List.forIn'.loop,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hrest3
        by_cases hf61 : fuel' ≥ 61
        · simp only [hf61, ↓reduceIte] at hrest3
          split at hrest3 <;> first | exact sc_err_ne_ok hrest3 | (split at hrest3 <;> exact sc_err_ne_ok hrest3)
        · simp only [hf61, ↓reduceIte] at hrest3
          split at hrest3 <;> exact sc_err_ne_ok hrest3
      | some entry =>
        rw [hlook] at hrest3; dsimp only at hrest3 ⊢
        by_cases hpo : (entry.pointeeOnly && !allowPo) = true
        · simp [hpo, throw, throwThe, MonadExceptOf.throw] at hrest3
        · simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hrest3 ⊢
          cases hpi : entry.pointeeInfo with
          | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest3
          | some pi =>
            rw [hpi] at hrest3; dsimp only [Pure.pure, Except.pure] at hrest3 ⊢
            simp only [sc_forIn_list_except_ok_yield,
              Bool.not_false, ↓reduceIte, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil,
              List.head?_cons, Bool.or_false, hcs_a] at hrest3 ⊢
            cases hnst : nst1 <;>
              simp only [hnst, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hrest3
            · change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · cases hpo2 : entry.pointeeOnly <;>
                simp only [hpo2, ↓reduceIte, Bool.false_eq_true] at hrest3
              · cases hbc : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains optDeclId) ||
                    (adtUsesTypeVarByValue bundle adt 0 (includeZeroArray := true) &&
                      (ra1.isPointeeOnly || (ra1.poTree != PointeeOnlyTree.plain)))) <;>
                  simp only [hbc, ↓reduceIte, Bool.false_eq_true] at hrest3
                · change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
                  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · split at hrest3 <;> (try simp only [sc_except_bind_ok_val] at hrest3)
                  all_goals
                    change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
                    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · change Except.ok _ = Except.ok r1 at hrest3; cases hrest3
                exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem resolvePoly?_swap_false_false_aux
    {bundle : PolyBundle} (hpoly : bundle.polyTypes = swapShowcaseBundle.polyTypes) :
    ∀ (fuel : Nat) (env1 env2 : MonoEnv) (id : PolyTyId) (allowPo nst1 nnt1 : Bool) (r1 : ResolvedTy),
      ScEnvEq env1 env2 →
      MiniRust.Poly.resolvePoly? X86_64 bundle env1 id allowPo fuel nst1 nnt1 = .ok r1 →
      ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle env2 id allowPo fuel false false = .ok r2 ∧
        ScCoreEq r1 r2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro env1 env2 id allowPo nst1 nnt1 r1 _ h
    simp [MiniRust.Poly.resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    intro env1 env2 id allowPo nst1 nnt1 r1 henv h
    have hget_none : ∀ n, getPolyTy? bundle (n + 11) =
        .error s!"invalid PolyTyId {n + 11}" := by
      intro n
      unfold getPolyTy?
      rw [hpoly]
      have hlt : ¬(n + 11 < swapShowcaseBundle.polyTypes.size) := by
        show ¬(n + 11 < 11); exact Nat.not_lt_of_ge (Nat.le_add_left 11 n)
      simp [hlt]; rfl
    rcases id with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · -- 0: tv0Id = .TypeVar 0 0
      have hgp : getPolyTy? bundle 0 = .ok (.TypeVar 0 0) := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      unfold MiniRust.Poly.resolvePoly? at h ⊢
      rw [hgp] at h ⊢; dsimp only [bind, Except.bind] at h ⊢
      cases hta : env1.tyArgs[0]? with
      | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
      | some r0 =>
        rw [hta] at h; dsimp only at h
        obtain ⟨r0', hta2, hcore0, _⟩ := sc_envEq_get0 henv hta
        rw [hta2]; dsimp only
        rcases hcore0 with ⟨hty0, hpt0, hpo0, hcs0, hda0, hdak0, hdvk0, hnk0, hru0, hruu0⟩
        rw [hpo0]
        by_cases hpo : (r0.isPointeeOnly && !allowPo) = true
        · simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hpo, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Pure.pure] at h ⊢
          unfold Except.pure at h
          cases h
          exact ⟨_, rfl, hty0, hpt0, rfl, hcs0, hda0, hdak0, hdvk0, hnk0, hru0, hruu0⟩
    · -- 1: refMutTv0Id = .Ref .Mutable 0
      exact resolvePoly?_swap_false_false_refMut (by rw [getPolyTy?_eq_of_eq hpoly]; rfl)
        (fun rPt1 => ih env1 env2 0 true false false rPt1 henv) h
    · -- 2: unitId = .FnDef
      have hgp : getPolyTy? bundle 2 = .ok .FnDef := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      unfold MiniRust.Poly.resolvePoly? at h ⊢; rw [hgp] at h ⊢
      exact ⟨r1, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · -- 3: u32Id = .Int scU32Int
      have hgp : getPolyTy? bundle 3 = .ok (.Int scU32Int) := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      unfold MiniRust.Poly.resolvePoly? at h ⊢; rw [hgp] at h ⊢
      exact ⟨r1, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · -- 4: refMutUnitId = .Ref .Mutable 2
      exact resolvePoly?_swap_false_false_refMut (by rw [getPolyTy?_eq_of_eq hpoly]; rfl)
        (fun rPt1 => ih env1 env2 2 true false false rPt1 henv) h
    · -- 5: pairId = .Adt pairDeclId [] [] []
      exact resolvePoly?_swap_false_false_pair hpoly ih h
    · -- 6: refMutPairId = .Ref .Mutable 5
      exact resolvePoly?_swap_false_false_refMut (by rw [getPolyTy?_eq_of_eq hpoly]; rfl)
        (fun rPt1 => ih env1 env2 5 true false false rPt1 henv) h
    · -- 7: optTv0Id = .Adt optDeclId [tv0Id] [] []
      exact resolvePoly?_swap_false_false_opt1 (by rw [getPolyTy?_eq_of_eq hpoly]; rfl) ih
        (fun argPo nstArg ra1 hra1 => resolvePoly?_swap_tv0_trees hpoly henv argPo fuel' nstArg false ra1 hra1) h
    · -- 8: refMutOptTv0Id = .Ref .Mutable 7
      exact resolvePoly?_swap_false_false_refMut (by rw [getPolyTy?_eq_of_eq hpoly]; rfl)
        (fun rPt1 => ih env1 env2 7 true false false rPt1 henv) h
    · -- 9: optU32Id = .Adt optDeclId [u32Id] [] []
      exact resolvePoly?_swap_false_false_opt1 (by rw [getPolyTy?_eq_of_eq hpoly]; rfl) ih
        (fun argPo nstArg ra1 hra1 =>
          ⟨ra1, resolvePoly?_swap_u32_trees hpoly env1 env2 argPo fuel' nstArg false ra1 hra1,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩) h
    · -- 10: refMutOptU32Id = .Ref .Mutable 9
      exact resolvePoly?_swap_false_false_refMut (by rw [getPolyTy?_eq_of_eq hpoly]; rfl)
        (fun rPt1 => ih env1 env2 9 true false false rPt1 henv) h
    · -- n + 11: out of bounds
      unfold MiniRust.Poly.resolvePoly? at h
      rw [hget_none n] at h
      simp [bind, Except.bind] at h

private theorem resolvePoly?_swap_false_false
    {bundle : PolyBundle} (hpoly : bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (allowPo nst1 nnt1 : Bool) (r1 : ResolvedTy)
    (h : MiniRust.Poly.resolvePoly? X86_64 bundle env id allowPo fuel nst1 nnt1 = .ok r1) :
    ∃ r2, MiniRust.Poly.resolvePoly? X86_64 bundle env id allowPo fuel false false = .ok r2 ∧
      ScCoreEq r1 r2 :=
  resolvePoly?_swap_false_false_aux hpoly fuel env env id allowPo nst1 nnt1 r1 (sc_envEq_refl env) h

section Part1SpecsAndHelpers

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}

def swapValidInst (κ : InstCtx X86_64 GF pc sem) : Prop :=
  ∃ I, κ.tyArgs = [I] ∧ κ.constArgs = [] ∧ κ.traitArgs = []

/-- **Generic `swap<T>(&mut T, &mut T) -> ()` Polymorphic Specification**, verified ONCE
    for ALL `SemTyInterp` `I` (with `I.resolvedTy.ty.hasNoSafePtrs = true`) and ALL
    `LayoutOracle`s — instantiable identically at ZSTs `()`, scalars `u32`, and
    arbitrary `#[repr(Rust)]` structs `Pair` whose field order/padding are oracle-chosen.
    Parameterized by `PostGuard` to carry exact relational loan/value identity through calls. -/
noncomputable def swapPolySpec (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (PostGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF :=
      fun _ _ _ _ _ _ => iprop(emp)) :
    PolyFnSpec X86_64 GF pc sem where
  validInst κ := swapValidInst κ
  spec κ _ := {
    Pre := fun γt args =>
      match args, κ.tyArgs with
      | [(mv1, _), (mv2, _)], [I] =>
        iprop(∃ (ℓx ℓy : Loan) (vx vy : LLBCVal) (px py : MrPlace) (sz : Size) (al : Align),
          ⌜I.resolvedTy.isPointeeOnly = false ∧
            I.resolvedTy.ty.hasNoSafePtrs = true ∧
            I.resolvedTy.pointee.layout = .Sized sz al ∧
            ℓx ≠ ℓy ∧
            vx.hasOuterLoan = false ∧ vx.hasNoBot = true ∧ vx.hasNoOuterUnsafeCell = true ∧
            (I.resolvedTy.pointee.freeze = true ∨ vx.hasNoOuterAdt = true) ∧
            vy.hasOuterLoan = false ∧ vy.hasNoBot = true ∧ vy.hasNoOuterUnsafeCell = true ∧
            (I.resolvedTy.pointee.freeze = true ∨ vy.hasNoOuterAdt = true)⌝ ∗
          concretizesPoly κ refMutTv0Id (.borrowMut ℓx vx) mv1 ∗
          ownValNoAddr κ γt refMutTv0Id (.borrowMut ℓx vx) ∗
          concretizesPoly κ refMutTv0Id (.borrowMut ℓy vy) mv2 ∗
          ownValNoAddr κ γt refMutTv0Id (.borrowMut ℓy vy) ∗
          (ℓx ↦addr px) ∗ live_place_inbounds X86_64 px sz ∗
          (ℓy ↦addr py) ∗ live_place_inbounds X86_64 py sz ∗
          PostGuard κ γt ℓx ℓy vx vy)
      | _, _ => iprop(⌜False⌝)
    Post := fun γt rv =>
      match κ.tyArgs with
      | [I] =>
        iprop(∃ (ℓx ℓy : Loan) (vx vy : LLBCVal),
          ⌜rv = .Tuple [] ∧
            vx.hasOuterLoan = false ∧ vx.hasNoBot = true ∧ vx.hasNoOuterUnsafeCell = true ∧
            (I.resolvedTy.pointee.freeze = true ∨ vx.hasNoOuterAdt = true) ∧
            vy.hasOuterLoan = false ∧ vy.hasNoBot = true ∧ vy.hasNoOuterUnsafeCell = true ∧
            (I.resolvedTy.pointee.freeze = true ∨ vy.hasNoOuterAdt = true)⌝ ∗
          (ℓx ↦mut[κ, γt, tv0Id] vy) ∗
          (ℓy ↦mut[κ, γt, tv0Id] vx) ∗
          PostGuard κ γt ℓx ℓy vx vy)
      | _ => iprop(⌜False⌝)
  }

/-- Polymorphic specification for `match_option<T>(&mut MyOption<T>) -> u32`, parametric over
    ANY `SemTyInterp I` (including unsafe-pointer-containing types!) and ANY oracle-chosen
    enum representation (niche optimizations, arbitrary discriminants, arbitrary taggers). -/
noncomputable def matchOptionPolySpec (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (PostGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)) :
    PolyFnSpec X86_64 GF pc sem where
  validInst κ := swapValidInst κ
  spec κ _ := {
    Pre := fun γt args =>
      match args, κ.tyArgs with
      | [(mv, _)], [_I] =>
        iprop(∃ (ℓ : Loan) (v_opt : LLBCVal) (p_opt : MrPlace) (sz : Size) (al : Align)
          (r_opt : ResolvedTy),
          ⌜κ.resolvePoly? optTv0Id false 64 = .ok r_opt ∧
            r_opt.pointee.layout = .Sized sz al ∧
            SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds p_opt.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds (p_opt.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
            v_opt.hasOuterLoan = false ∧ v_opt.hasNoBot = true ∧ v_opt.hasNoOuterUnsafeCell = true ∧
            (r_opt.pointee.freeze = true ∨ v_opt.hasNoOuterAdt = true)⌝ ∗
          concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_opt) mv ∗
          ownValNoAddr κ γt refMutOptTv0Id (.borrowMut ℓ v_opt) ∗
          (ℓ ↦addr p_opt) ∗ live_place_inbounds X86_64 p_opt sz ∗
          PostGuard κ γt ℓ v_opt)
      | _, _ => iprop(⌜False⌝)
    Post := fun γt rv =>
      iprop(∃ (n d : Int) (data : MrValue) (ℓ : Loan) (v_opt : LLBCVal),
        ⌜rv = .Int n ∧ scU32Int.canRepresent n = true ∧
          (d = 1 → n = 1) ∧ (d ≠ 1 → n = 0)⌝ ∗
        concretizesPoly κ optTv0Id v_opt (.Variant d data) ∗
        (ℓ ↦mut[κ, γt, optTv0Id] v_opt) ∗
        PostGuard κ γt ℓ v_opt)
  }

/-- Polymorphic spec table for `swapShowcaseBundle`: maps `0 ↦ swap<T>`, `1 ↦ match_option<T>`. -/
noncomputable def swapShowcasePolySpecs (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF :=
      fun _ _ _ _ _ _ => iprop(emp))
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)) :
    PolySpecTable X86_64 GF pc sem
  | 0 => some (swapPolySpec pc sem SwapGuard)
  | 1 => some (matchOptionPolySpec pc sem OptGuard)
  | _ => none

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_unpack_refMut_loan
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId)
    {I : SemTyInterp X86_64 GF pc} (hI : κ.tyArgs = [I])
    {ℓ : Loan} {v_in : LLBCVal} {mv : MrValue} {p : MrPlace} {sz : Size} {al : Align}
    (hpo_false : I.resolvedTy.isPointeeOnly = false)
    (hlay : I.resolvedTy.pointee.layout = .Sized sz al)
    (hno : v_in.hasOuterLoan = false) (hbot : v_in.hasNoBot = true) (huc : v_in.hasNoOuterUnsafeCell = true)
    (hadt : I.resolvedTy.pointee.freeze = true ∨ v_in.hasNoOuterAdt = true) :
    concretizesPoly κ refMutTv0Id (.borrowMut ℓ v_in) mv ∗
      ownValNoAddr κ γt refMutTv0Id (.borrowMut ℓ v_in) ∗
      (ℓ ↦addr p) ⊢@{IProp GF}
      ∃ (mv_in : MrValue) (rty_T : ResolvedTy) (rty_ref : ResolvedTy),
        ⌜mv = .Ptr p.ptr ∧
          p.aligned = true ∧ p.ptr.metadata = none ∧
          κ.resolvePoly? tv0Id false 64 = .ok rty_T ∧
          κ.resolvePoly? refMutTv0Id false 64 = .ok rty_ref ∧
          rty_T.ty = I.resolvedTy.ty ∧ rty_T.pointee = I.resolvedTy.pointee ∧
          rty_ref.ty = .Ptr (.Ref .Mutable I.resolvedTy.pointee)⌝ ∗
        (ℓ ↦addr p) ∗
        live_place_pts X86_64 pc.env p (.own 1) mv_in I.resolvedTy.ty ∗
        I.concretizes v_in mv_in ∗
        I.ownNoAddr γt v_in := by
  have hgp_ref : getPolyTy? pc.bundle refMutTv0Id = .ok (.Ref .Mutable tv0Id) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_tv0 : κ.resolvePoly? tv0Id false 64 = .ok I.resolvedTy := by
    unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly?
    rw [hgp_tv0]
    simp only [bind, Except.bind, Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, InstCtx.monoEnv, hI, List.map_cons, List.getElem?_cons_zero, hpo_false, Bool.false_and]
    cases h : I.resolvedTy
    simp only [h] at hpo_false ⊢
    subst hpo_false
    rfl
  have hres_tv0_po : resolvePoly? X86_64 pc.bundle κ.monoEnv tv0Id true 63 false false =
      .ok { I.resolvedTy with nicheTree := .none, poTree := .plain } := by
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp_tv0]
    simp only [bind, Except.bind, Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, InstCtx.monoEnv, hI, List.map_cons, List.getElem?_cons_zero, Bool.not_true, Bool.and_false]
  have hpt_eq : I.resolvedTy.pointee =
      { layout := .Sized sz al,
        inhabited := I.resolvedTy.pointee.inhabited,
        unsafe_cells := I.resolvedTy.pointee.unsafe_cells,
        freeze := I.resolvedTy.pointee.freeze,
        unpin := I.resolvedTy.pointee.unpin } := by
    cases h : I.resolvedTy.pointee
    rw [h] at hlay; dsimp at hlay; subst hlay; rfl
  let rty_ref : ResolvedTy := {
    ty := .Ptr (.Ref .Mutable I.resolvedTy.pointee),
    pointee := {
      layout := .Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
      inhabited := I.resolvedTy.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
    },
    isCycleStub := I.resolvedTy.isCycleStub,
    nominalKey := .ref .Mutable I.resolvedTy.nominalKey
  }
  have hres_ref : κ.resolvePoly? refMutTv0Id false 64 = .ok rty_ref := by
    have hsr :
        MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv refMutTv0Id false 64 = .ok
          { ty := .Ptr (.Ref .Mutable {
              layout := .Sized sz al,
              inhabited := I.resolvedTy.pointee.inhabited,
              unsafe_cells := I.resolvedTy.pointee.unsafe_cells,
              freeze := I.resolvedTy.pointee.freeze,
              unpin := I.resolvedTy.pointee.unpin }),
            pointee := {
              layout := .Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64),
              inhabited := I.resolvedTy.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
            },
            isCycleStub := I.resolvedTy.isCycleStub,
            nominalKey := .ref .Mutable I.resolvedTy.nominalKey } := by
      unfold MiniRust.Poly.resolvePoly?
      rw [hgp_ref]
      simp only [bind, Except.bind, Pure.pure, Except.pure, hres_tv0_po]
      conv => lhs; rw [hpt_eq]
      rfl
    rw [← hpt_eq] at hsr
    exact hsr
  have hres_tv0_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ tv0Id) false 64 = .ok I.resolvedTy :=
    (TyApp.resolve?_ofPoly pc κ tv0Id false 64).trans hres_tv0
  have hres_ref_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ refMutTv0Id) false 64 = .ok rty_ref :=
    (TyApp.resolve?_ofPoly pc κ refMutTv0Id false 64).trans hres_ref
  have hrl_base : TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map .base) true 64 =
      .ok [I.resolvedTy] := by
    simpa [hI] using resolveList?_ofPoly_base κ 64
  have htrs_clause :
      TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map .clause) =
        .ok (κ.traitArgs.map (·.resolvedRef)) :=
    resolveTraitArgs?_ofPoly_clause κ
  have harg_0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (TyApp.base 0) := by
    simp [hI]
  iintro ⟨Hconc, Hno, #Haddr⟩
  rw [ownValNoAddr_refMut κ hres_ref hgp_ref γt ℓ v_in]
  icases Hno with ⟨%p', #Haddr', Hplace⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr' with %hp_eq
  subst p'
  have hne : v_in ≠ .bot := by intro h; subst h; cases hbot
  have hplace_eq : ownValPlace κ γt p tv0Id v_in = I.ownPlace γt p v_in := by
    change (evalTyAppPreds κ (TyApp.ofPoly κ tv0Id)).ownPlace γt p v_in = _
    dsimp only [TyApp.ofPoly] at hres_tv0_app ⊢
    rw [evalTyAppPreds_poly_ownPlace_typeVar κ hres_tv0_app hrl_base htrs_clause hgp_tv0 harg_0 γt p hne hno,
      evalTyAppPreds_base_ownPlace κ (I := I) (by simp [hI]) γt p v_in]
  have hsized : I.resolvedTy.pointee.layout.isSized = true := by
    rw [hlay]; rfl
  have hplace_ent : ownValPlace κ γt p tv0Id v_in ⊢@{IProp GF}
      ∃ mv_in, live_place_pts X86_64 pc.env p (.own 1) mv_in I.resolvedTy.ty ∗
        I.concretizes v_in mv_in ∗ I.ownNoAddr γt v_in := by
    rw [hplace_eq]
    exact (I.ownPlace_iff_ownVal γt p v_in hsized hno hbot huc hadt).1
  ihave Hplace'' := hplace_ent $$ Hplace
  icases Hplace'' with ⟨%mv_in, Hpts, #Hconc_in, Hno_in⟩
  have hconc_rw : concretizesPoly κ refMutTv0Id (.borrowMut ℓ v_in) mv =
      iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
        val_valid X86_64 pc.env (.Ptr p'.ptr) rty_ref.ty) := by
    unfold concretizesPoly TyApp.ofPoly
    rw [concretizesApp_poly]
    unfold concretizesPolyApp
    simp only [TyApp.polyWith, ↓reduceIte]
    dsimp only [TyApp.ofPoly] at hres_ref_app
    rw [hres_ref_app, hrl_base, htrs_clause, hgp_ref]
  have hconc_ent : concretizesPoly κ refMutTv0Id (.borrowMut ℓ v_in) mv ⊢@{IProp GF}
      ∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
        val_valid X86_64 pc.env (.Ptr p'.ptr) rty_ref.ty := by
    rw [hconc_rw]
  ihave Hconc' := hconc_ent $$ Hconc
  icases Hconc' with ⟨%p'', %hmv, #Haddr'', Hvv⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr'' with %hp_eq2
  subst p''
  have hmeta_ent : val_valid X86_64 pc.env (.Ptr p.ptr) rty_ref.ty ⊢@{IProp GF}
      ⌜p.ptr.metadata = none⌝ := by
    iintro Hvv'
    iunfold val_valid at Hvv'
    iunfold ptr_valid at Hvv'
    icases Hvv' with ⟨_, %hmk, _⟩
    ipureintro
    have hm_none : PtrType.metaKind (.Ref .Mutable I.resolvedTy.pointee) = .None := by
      simp [PtrType.metaKind, hlay, LayoutStrategy.metaKind]
    rw [hm_none] at hmk
    cases hm : p.ptr.metadata <;> simp [hm] at hmk ⊢
  ihave %hmeta := hmeta_ent $$ Hvv
  have halign_ent : live_place_pts X86_64 pc.env p (.own 1) mv_in I.resolvedTy.ty ⊢@{IProp GF}
      ⌜p.aligned = true⌝ ∗ live_place_pts X86_64 pc.env p (.own 1) mv_in I.resolvedTy.ty := by
    iintro H
    iunfold live_place_pts at H
    iunfold live_place_pts_raw at H
    icases H with ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp_raw, #Hi, Hsl⟩, Hv⟩
    isplitr
    · ipureintro; exact hp_raw.1
    iunfold live_place_pts
    iunfold live_place_pts_raw
    iexists bs
    isplitr
    · ipureintro; exact hdec
    isplitl [Hsl]
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr
      · ipureintro; exact hp_raw
      isplitr
      · iexact Hi
      · iexact Hsl
    · iexact Hv
  ihave ⟨%halign, Hpts'⟩ := halign_ent $$ Hpts
  iexists mv_in, I.resolvedTy, rty_ref
  isplitr
  · ipureintro
    refine ⟨hmv, halign, hmeta, hres_tv0, hres_ref, rfl, rfl, rfl⟩
  isplitl []
  · iexact Haddr
  isplitl [Hpts']
  · iexact Hpts'
  isplitl []
  · iexact Hconc_in
  · iexact Hno_in

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_resolvePoly?_unitId
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) :
    ∃ r_unit : ResolvedTy,
      κ.resolvePoly? unitId false 64 = .ok r_unit ∧
      r_unit.ty = MiniRust.unitTy ∧
      r_unit.pointee.layout = .Sized Size.ZERO Align.ONE := by
  have hgp : getPolyTy? pc.bundle unitId = .ok .FnDef := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres : κ.resolvePoly? unitId false 64 =
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv unitId false 64 := rfl
  have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv unitId false 64 =
      .ok {
        ty := MiniRust.unitTy,
        pointee := {
          layout := .Sized Size.ZERO Align.ONE,
          inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
        }
      } := by
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp]
    rfl
  exact ⟨_, hres.trans hr, rfl, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_refMut_ty_wf
    {pointee : PointeeInfo} {sz : Size} {al : Align}
    (hpwf : pointee.checkWf X86_64 pc.env.prog = .ok ())
    (hplay : pointee.layout = .Sized sz al) :
    (MiniRust.Ty.Ptr (.Ref .Mutable pointee)).Wf X86_64 pc.env.prog := by
  have hpt_eq : pointee =
      { layout := .Sized sz al,
        inhabited := pointee.inhabited,
        unsafe_cells := pointee.unsafe_cells,
        freeze := pointee.freeze,
        unpin := pointee.unpin } := by
    cases pointee; dsimp at hplay; subst hplay; rfl
  rw [MiniRust.Ty.Wf]
  unfold MiniRust.Ty.checkWf
  have hpwf' : (PtrType.Ref .Mutable pointee).checkWf X86_64 pc.env.prog = .ok () := hpwf
  simp only [hpwf', bind, Except.bind]
  conv => lhs; arg 1; arg 3; arg 1; arg 2; rw [hpt_eq]
  rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_unit_ty_wf :
    MiniRust.unitTy.Wf X86_64 pc.env.prog := by
  rw [MiniRust.Ty.Wf]
  rfl

omit [LLBCBaseGS GF] in
private theorem swap_iwp_checkValueDeref_unit
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (D : IProp GF) :
    D ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Tuple []) MiniRust.unitTy).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkTupleFieldsDerefLang
  dsimp only [MiniRust.unitTy]
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

theorem swap_lstmt_storageLive_uninit_live
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (init : List (StackFrame (BasicMem X86_64)))
    (frame : StackFrame (BasicMem X86_64)) (x : Nat) (ty : MiniRust.Ty)
    (sz : Size) (al : Align)
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hwf : ty.Wf X86_64 pc.env.prog)
    (hstack : self.stack = init ++ [frame])
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.StorageLive ⟨mkName x⟩)
        (fun th' => iprop(∃ (id : AllocId) (ba : Address),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
            th' = { self with stack := init ++ [{ frame with
              locals := frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) } }] }⌝ ∗
          stackSlotTok X86_64 id .Stack ba sz al ∗
          live_place_pts_uninit X86_64 pc.env
            { ptr := ({ addr := ba, provenance := some (id, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true } (.own 1) ty)) := by
  have hidx : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hrem : frame.locals.remove ⟨mkName x⟩ = (none, frame.locals) :=
    specMap_remove_none_of_get_none frame.locals ⟨mkName x⟩ hget
  have hsz : Target.validSize X86_64 sz = true :=
    ty_wf_layout_sized_validSize X86_64 pc.env.prog ty sz al hwf hlay
  unfold LStmtWP
  iintro Hemp Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_live (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env init frame ⟨mkName x⟩ ty sz al frame.locals hstack hidx hlay hrem hsz $$ Hemp
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, Htok, Huninit⟩
  iframe Hframe Hpool
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  isplitl [Htok]; · iexact Htok
  iexact Huninit

theorem swap_lstmt_storageDead_live
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (init : List (StackFrame (BasicMem X86_64)))
    (frame : StackFrame (BasicMem X86_64)) (x : Nat) (ty : MiniRust.Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : frame.locals.remove ⟨mkName x⟩ = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok X86_64 id .Stack ptr.addr sz al ∗
      live_place_pts X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.StorageDead ⟨mkName x⟩)
        (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  have hidx : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  unfold LStmtWP
  iintro ⟨Htok, Hpts⟩ Hframe Hpool
  ihave Hsd := iwp_evalStatement_storageDead_live (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env init frame ⟨mkName x⟩ ty sz al ptr locals' id v hstack hidx hlay hrem hprov $$
    [Htok Hpts]
  · iframe Htok Hpts
  iapply wpi_wand $$ Hsd
  iintro %th' %hth
  iframe Hframe Hpool
  ipureintro; exact hth

theorem swap_deref_local_live
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (frame : StackFrame (BasicMem X86_64))
    (x : Nat) (id_x : AllocId) (ba_x : Int) (pointee : PointeeInfo)
    (ptr_sz : Size) (ptr_al : Align)
    (px : MrPlace) (mvx : MrValue) (ty_T : MiniRust.Ty) (sz : Size) (al : Align)
    (hcur : self.curFrame = .ret frame)
    (hwf_ref : (MiniRust.Ty.Ptr (.Ref .Mutable pointee)).Wf X86_64 pc.env.prog)
    (hlay_T : ty_T.layout? X86_64 = some (.Sized sz al))
    (hplay : pointee.layout = .Sized sz al)
    (hmeta : px.ptr.metadata = none) :
    localPlace X86_64 frame x id_x ba_x (.Ptr (.Ref .Mutable pointee)) ptr_sz ptr_al -∗
    live_place_pts X86_64 pc.env (stackPlace id_x ba_x) (.own 1) (.Ptr px.ptr) (.Ptr (.Ref .Mutable pointee)) -∗
    live_place_pts X86_64 pc.env px (.own 1) mvx ty_T -∗
    live_place_inbounds X86_64 px sz -∗
    LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self
      (.Deref (.Load (.Local ⟨mkName x⟩)) ty_T)
      (fun p mty =>
        iprop(⌜p = px ∧ mty = ty_T⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_x ba_x) (.own 1) (.Ptr px.ptr) (.Ptr (.Ref .Mutable pointee)) ∗
          live_place_pts X86_64 pc.env px (.own 1) mvx ty_T)) := by
  iintro #Hloc Hpts_x Hpts_px #Hinb
  let D : IProp GF := iprop(live_place_pts X86_64 pc.env px (.own 1) mvx ty_T ∗ live_place_inbounds X86_64 px sz)
  have hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr px.ptr) (.Ptr (.Ref .Mutable pointee))).run) @>
      langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
    swap_iwp_checkValueDeref_refMut_live TermPost tid pc.env px (.own 1) mvx pointee ty_T sz al hlay_T hplay hmeta
  iapply (lplace_deref_ref_live_pts κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
    (.Load (.Local ⟨mkName x⟩)) ty_T _
    (iprop(localPlace X86_64 frame x id_x ba_x (.Ptr (.Ref .Mutable pointee)) ptr_sz ptr_al ∗
      live_place_pts X86_64 pc.env (stackPlace id_x ba_x) (.own 1) (.Ptr px.ptr) (.Ptr (.Ref .Mutable pointee)) ∗
      live_place_pts X86_64 pc.env px (.own 1) mvx ty_T ∗
      live_place_inbounds X86_64 px sz)) ?_)
  · iintro ⟨#Hloc', Hpx', Hptx', #Hinb'⟩
    ihave Hld := lval_load_local_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
      self frame x id_x ba_x (.Ptr (.Ref .Mutable pointee)) ptr_sz ptr_al (.own 1) (.Ptr px.ptr) D
      hcur hwf_ref hDeref $$ Hloc' Hpx' [Hptx']
    · isplitl [Hptx']; · iexact Hptx'
      iexact Hinb'
    iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld
    iintro %val %opTy ⟨%⟨hval, hop⟩, Hpx'', Hptx'', _⟩
    subst hval hop
    have hsp : (PtrType.Ref .Mutable pointee).safePointee = some pointee := rfl
    have hpal : pc.env.computeAlign pointee.layout px.ptr.metadata = .ret al := by
      rw [hplay, hmeta]; rfl
    have hpsz : pc.env.computeSize pointee.layout px.ptr.metadata = .ret sz := by
      rw [hplay, hmeta]; rfl
    have hlay_ret : ty_T.layout X86_64 = .ret (.Sized sz al) :=
      MiniRust.Ty.layout_eq_ret_of_layout? X86_64 ty_T (.Sized sz al) hlay_T
    have htal : pc.env.computeAlign (.Sized sz al) px.ptr.metadata = .ret al := by
      rw [hmeta]; rfl
    icases live_place_pts_extract_layout pc.env px (.own 1) mvx ty_T $$ Hptx'' with
      ⟨%sz0, %al0, ⟨%hlay0, _, %hal_ok, _⟩, Hptx'''⟩
    have hsz0 : sz0 = sz ∧ al0 = al := by rw [hlay_T] at hlay0; cases hlay0; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hsz0
    iexists .Ref .Mutable pointee, pointee, px, .own 1, mvx, ty_T, sz0, al0, .Sized sz0 al0, al0
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, hsp, hpal, hpsz, hlay_T, hlay_ret, htal, hal_ok⟩
    isplitl [Hptx''']; · iexact Hptx'''
    isplitr; · iexact Hinb'
    iintro Hptx_out
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Hpx'']; · iexact Hpx''
    iexact Hptx_out
  · isplitr; · iexact Hloc
    isplitl [Hpts_x]; · iexact Hpts_x
    isplitl [Hpts_px]; · iexact Hpts_px
    iexact Hinb

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_decode_ptr_metaKind_none (p1 p2 : PtrType)
    (h1 : p1.metaKind = .None) (h2 : p2.metaKind = .None)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) :
    MiniRust.Ty.decode X86_64 (.Ptr p1) bs = MiniRust.Ty.decode X86_64 (.Ptr p2) bs := by
  have hwp1 : p1.asWidePair X86_64 = .ret none := by simp [PtrType.asWidePair, h1]; rfl
  have hwp2 : p2.asWidePair X86_64 = .ret none := by simp [PtrType.asWidePair, h2]; rfl
  unfold MiniRust.Ty.decode
  rw [hwp1, hwp2]
  simp only [bind, OptionT.bind, liftM, monadLift, MonadLift.monadLift, OptionT.lift,
    OptionT.mk, Pure.pure, ITree.pure, ITree.bind]

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_decode_patternedPrim_elim (inner : MiniRust.Ty) (pat : PrimPattern)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ptr : MrPtr) :
    OptionT.run (MiniRust.Ty.decode X86_64 (.PatternedPrim inner pat) bs) =
      ITree.ret (some (Value.Ptr ptr)) →
    OptionT.run (MiniRust.Ty.decode X86_64 inner bs) = ITree.ret (some (Value.Ptr ptr)) := by
  intro hdec
  unfold MiniRust.Ty.decode at hdec
  change ITree.bind (OptionT.run (MiniRust.Ty.decode X86_64 inner bs)) _ =
    ITree.ret (some (Value.Ptr ptr)) at hdec
  cases hinner : OptionT.run (MiniRust.Ty.decode X86_64 inner bs) with
  | vis _ _ => rw [hinner] at hdec; simp only [ITree.bind] at hdec; cases hdec
  | ret ov =>
    rw [hinner] at hdec
    simp only [ITree.bind] at hdec
    cases ov with
    | none => cases hdec
    | some v =>
      cases v with
      | Ptr p0 =>
        cases pat with
        | PatternedPtrNonNull =>
          dsimp only at hdec
          split at hdec
          · cases hdec
          · cases hdec; rfl
        | PatternedInt _ => cases hdec
      | Int _ =>
        cases pat with
        | PatternedInt _ => dsimp only at hdec; split at hdec <;> cases hdec
        | PatternedPtrNonNull => cases hdec
      | Bool | Tuple _ | Union _ | Variant _ _ => cases hdec

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_decode_ptr_cast_abi_aux
    (n : Nat) (ty1 : MiniRust.Ty) (hle : sizeOf ty1 ≤ n)
    (pointee : PointeeInfo) (hmeta_none : pointee.layout.metaKind = .None)
    (hcompat : checkAbiCompatibility ty1 (.Ptr (.Ref .Mutable pointee)) = .ret true)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ptr : MrPtr) :
    OptionT.run (MiniRust.Ty.decode X86_64 ty1 bs) = ITree.ret (some (Value.Ptr ptr)) →
    OptionT.run (MiniRust.Ty.decode X86_64 (.Ptr (.Ref .Mutable pointee)) bs) =
      ITree.ret (some (Value.Ptr ptr)) := by
  induction n generalizing ty1 with
  | zero => cases ty1 <;> simp at hle
  | succ n ih =>
    cases ty1 with
    | Ptr p1 =>
      intro hdec
      unfold checkAbiCompatibility at hcompat
      change ITree.ret (p1.metaKind == (PtrType.Ref .Mutable pointee).metaKind) = ITree.ret true at hcompat
      have hp1_none : p1.metaKind = .None := by
        have hbeq : (p1.metaKind == (PtrType.Ref .Mutable pointee).metaKind) = true := ITree.ret.inj hcompat
        rw [beq_iff_eq] at hbeq; rw [hbeq]; simp [PtrType.metaKind, hmeta_none]
      rw [← swap_decode_ptr_metaKind_none p1 (.Ref .Mutable pointee) hp1_none (by simp [PtrType.metaKind, hmeta_none]) bs]
      exact hdec
    | PatternedPrim inner pat =>
      intro hdec
      unfold checkAbiCompatibility at hcompat
      have hle_in : sizeOf inner ≤ n := by simp at hle; omega
      exact ih inner hle_in hcompat (swap_decode_patternedPrim_elim inner pat bs ptr hdec)
    | Int _ | Bool | Tuple _ _ _ | Array _ _ | Union _ _ _ _ | Enum _ _ _ _ _ | Slice _ | TraitObject _ =>
      intro _; unfold checkAbiCompatibility at hcompat; cases hcompat

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_decode_ptr_cast_abi
    (ty1 : MiniRust.Ty) (pointee : PointeeInfo) (hmeta_none : pointee.layout.metaKind = .None)
    (hcompat : checkAbiCompatibility ty1 (.Ptr (.Ref .Mutable pointee)) = .ret true)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ptr : MrPtr) :
    OptionT.run (MiniRust.Ty.decode X86_64 ty1 bs) = ITree.ret (some (Value.Ptr ptr)) →
    OptionT.run (MiniRust.Ty.decode X86_64 (.Ptr (.Ref .Mutable pointee)) bs) =
      ITree.ret (some (Value.Ptr ptr)) :=
  swap_decode_ptr_cast_abi_aux (sizeOf ty1) ty1 (Nat.le_refl _) pointee hmeta_none hcompat bs ptr

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_live_place_pts_cast_ptr_abi
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (ptr : MrPtr)
    (ty1 : MiniRust.Ty) (pointee : PointeeInfo) (hmeta_none : pointee.layout.metaKind = .None)
    (hcompat : checkAbiCompatibility ty1 (.Ptr (.Ref .Mutable pointee)) = .ret true) :
    live_place_pts X86_64 env p (.own 1) (.Ptr ptr) ty1 ∗
      val_valid X86_64 env (.Ptr ptr) (.Ptr (.Ref .Mutable pointee)) ⊢@{IProp GF}
      live_place_pts X86_64 env p (.own 1) (.Ptr ptr) (.Ptr (.Ref .Mutable pointee)) := by
  have ⟨hlay1, hlay2⟩ := checkAbiCompatibility_layout X86_64 ty1 (.Ptr (.Ref .Mutable pointee)) hcompat
  iintro ⟨Hpts, Hvv⟩
  iunfold live_place_pts at Hpts
  iunfold live_place_pts_raw at Hpts
  icases Hpts with ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩, _⟩
  iunfold live_place_pts
  iunfold live_place_pts_raw
  iexists bs
  isplitr
  · ipureintro; exact swap_decode_ptr_cast_abi ty1 pointee hmeta_none hcompat bs ptr hdec
  isplitl [Hsl]
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay1.symm.trans hp.2.2.2.1, hlay2.symm.trans hp.2.2.2.2.1,
        hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
    isplitr; · iexact Hi
    iexact Hsl
  · iexact Hvv

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_val_valid_unit (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢@{IProp GF} val_valid X86_64 env (.Tuple []) MiniRust.unitTy := by
  iintro _
  simp only [val_valid, MiniRust.unitTy]
  isplitr
  · ipureintro; rfl
  · iunfold tuple_fields_valid; itrivial

private theorem swap_specMap_insertOnly_cons_local {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem swap_specMap_remove_cons_local {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem swap_specMap_remove_insertOnly_of_not_mem {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    (m.insertOnly k v).remove k = (some v, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    change (SpecMap.mk [(k, v)]).remove k = (some v, ⟨[]⟩)
    rw [swap_specMap_remove_cons_local, Std.ReflOrd.compare_self]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (List.mem_cons_self ..)
    have hnot_tl : ∀ p ∈ tl, p.1 ≠ k := fun p hp => hnot p (List.mem_cons_of_mem _ hp)
    have hih := ih hnot_tl
    have hins : ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v) =
        SpecMap.mk (((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries) := rfl
    rw [hins, swap_specMap_insertOnly_cons_local]
    cases hcmp : compare k ek with
    | lt =>
      rw [swap_specMap_remove_cons_local, Std.ReflOrd.compare_self]
    | eq =>
      exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      rw [swap_specMap_remove_cons_local, hcmp]
      dsimp only
      have hsub : SpecMap.mk ((SpecMap.mk tl).insertOnly k v).entries = (SpecMap.mk tl).insertOnly k v := rfl
      rw [hsub, hih]

private theorem swap_specMap_get_none_of_not_mem {K V : Type} [Ord K]
    [Std.LawfulEqOrd K] (m : SpecMap K V) (k : K) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    m.get k = none := by
  cases m with | mk entries =>
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (List.mem_cons_self ..)
    have hnc : (compare ek k == .eq) = false := by
      cases h : compare ek k <;> simp
      exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
    unfold SpecMap.get
    dsimp only
    simp only [List.find?_cons, hnc]
    exact ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp))

private theorem swap_lstmt_validate_local_refMut_live (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} {tbl : MonoTables} {mStmt : MiniRust.Statement}
    (self : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (x : Nat) (id : AllocId) (ba : Int)
    (px : MrPlace) (mvx : MrValue) (pointee_T : PointeeInfo) (ty_T : MiniRust.Ty)
    (sz_T : Size) (al_T : Align) (ty_ref : MiniRust.Ty) (sz_ref : Size) (al_ref : Align)
    (hcur : self.curFrame = .ret fr)
    (hstk : ∃ init frame, self.stack = init ++ [frame])
    (hwf_ref : ty_ref.Wf X86_64 pc.env.prog)
    (hwide : Target.WidePtrWf X86_64)
    (hty_ref : ty_ref = .Ptr (.Ref .Mutable pointee_T))
    (hlay_T : ty_T.layout? X86_64 = some (.Sized sz_T al_T))
    (hplay_T : pointee_T.layout = .Sized sz_T al_T)
    (hmeta : px.ptr.metadata = none)
    (hinst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv (.Validate (.Local x) true) mStmt) :
    localPlace X86_64 fr x id ba ty_ref sz_ref al_ref -∗
    live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) (.Ptr px.ptr) ty_ref -∗
    live_place_pts X86_64 pc.env px (.own 1) mvx ty_T -∗
    live_place_inbounds X86_64 px sz_T -∗
    LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mStmt
      (fun th' => iprop(⌜th' = self⌝ ∗
        live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) (.Ptr px.ptr) ty_ref ∗
        live_place_pts X86_64 pc.env px (.own 1) mvx ty_T)) := by
  iintro #Hlocal Hpts_slot Hpts_px #Hinb
  iapply (lstmt_poly_validate_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
    (.Local x) true
    (fun th' => iprop(⌜th' = self⌝ ∗
      live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) (.Ptr px.ptr) ty_ref ∗
      live_place_pts X86_64 pc.env px (.own 1) mvx ty_T))
    iprop(localPlace X86_64 fr x id ba ty_ref sz_ref al_ref ∗
      live_place_inbounds X86_64 px sz_T ∗
      live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) (.Ptr px.ptr) ty_ref ∗
      live_place_pts X86_64 pc.env px (.own 1) mvx ty_T)
    hinst)
  · intro mP hpi
    cases hpi with | «local» =>
    iintro ⟨#Hloc', #Hinb', Hpts_s, Hpts_p⟩
    ihave Hl := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
      self fr x id ba ty_ref sz_ref al_ref hcur $$ Hloc'
    iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
      [Hpts_s Hpts_p] Hl
    iintro %p %tp ⟨%hp, %htp⟩
    subst hp htp
    iexists (.Ptr px.ptr),
      iprop(live_place_pts X86_64 pc.env px (.own 1) mvx ty_T ∗ live_place_inbounds X86_64 px sz_T)
    isplitr
    · ipureintro
      refine ⟨hwf_ref, hwide, hstk, ?_⟩
      rw [hty_ref]
      exact swap_iwp_checkValueDeref_refMut_live TermPost tid pc.env px (.own 1) mvx
        pointee_T ty_T sz_T al_T hlay_T hplay_T hmeta
    isplitl [Hpts_s]; · iexact Hpts_s
    isplitl [Hpts_p]; · isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb'
    iintro ⟨Hpts_s', ⟨Hpts_p', _⟩⟩
    isplitr; · ipureintro; rfl
    isplitl [Hpts_s']; · iexact Hpts_s'
    iexact Hpts_p'
  · isplitr; · iexact Hlocal
    isplitr; · iexact Hinb
    isplitl [Hpts_slot]; · iexact Hpts_slot
    iexact Hpts_px

/-- **Generic `swap<T>` Verified ONCE for ALL `T` (`I.resolvedTy.ty.hasNoSafePtrs = true`) & ALL `LayoutOracle`s**:
    Using `LStmtsWP_sound` + `lplace_deref_ref_live_pts` + `lval_load_noSafePtrs_live` +
    `lcfg_return_live` directly on `LCfgWP`, proves `swapPolySpec` sound once and for all
    whenever `swapPolyFun` lowers via `StandardFunInst`. -/
theorem swapPolySpec_verified (TermPost : TerminationInfo → IProp GF)
    (PostGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (κ : InstCtx X86_64 GF pc sem) (tbl : MonoTables) (mfn : Function)
    (hvalid : swapValidInst κ)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv mfn) :
    ⌜pc.bundle.polyTypes = swapShowcaseBundle.polyTypes ∧ Target.WidePtrWf X86_64⌝ ⊢@{IProp GF}
      lfn_spec pc TermPost mfn ((swapPolySpec pc sem PostGuard).spec κ hvalid) := by
  iapply (lfn_spec_of_StandardFunInst κ TermPost tbl swapPolyFun mfn _
    iprop(⌜pc.bundle.polyTypes = swapShowcaseBundle.polyTypes ∧ Target.WidePtrWf X86_64⌝) hstd)
  iintro %γt %γf %F %tid %callers %caller_fr %callee_fr %nb %ub %caller_ret_ptr %ret_ptr
    %arg_ptrs %args %callee_ret_ty %st %up
    %⟨hst, hret_ty, hfr_eq, hpop, hstart, hstmt0, _, hperm, hargs_len, hptrs_len, _hsorted⟩
    %⟨hpoly, hwide⟩ Hpre Hret_pts Hargs_pts Hcaller_ret Hcont
  subst st
  cases args with
  | nil =>
    iunfold swapPolySpec at Hpre; icases Hpre with %hf; cases hf
  | cons a1 args1 =>
    rcases a1 with ⟨mv1, ty1⟩
    cases args1 with
    | nil =>
      iunfold swapPolySpec at Hpre; icases Hpre with %hf; cases hf
    | cons a2 args2 =>
      rcases a2 with ⟨mv2, ty2⟩
      cases args2 with
      | cons _ _ =>
        iunfold swapPolySpec at Hpre; icases Hpre with %hf; cases hf
      | nil =>
        cases hI : κ.tyArgs with
        | nil =>
          have hfalse : ((swapPolySpec pc sem PostGuard).spec κ hvalid).Pre γt [(mv1, ty1), (mv2, ty2)] =
              iprop(⌜False⌝) := by unfold swapPolySpec; simp only [hI]
          irevert Hpre; rw [hfalse]; iintro %hf; cases hf
        | cons I rest =>
          cases rest with
          | cons _ _ =>
            have hfalse : ((swapPolySpec pc sem PostGuard).spec κ hvalid).Pre γt [(mv1, ty1), (mv2, ty2)] =
                iprop(⌜False⌝) := by unfold swapPolySpec; simp only [hI]
            irevert Hpre; rw [hfalse]; iintro %hf; cases hf
          | nil =>
            have hpre_rw : ((swapPolySpec pc sem PostGuard).spec κ hvalid).Pre γt [(mv1, ty1), (mv2, ty2)] =
                iprop(∃ (ℓx ℓy : Loan) (vx vy : LLBCVal) (px py : MrPlace) (sz : Size) (al : Align),
                  ⌜I.resolvedTy.isPointeeOnly = false ∧
                    I.resolvedTy.ty.hasNoSafePtrs = true ∧
                    I.resolvedTy.pointee.layout = .Sized sz al ∧
                    ℓx ≠ ℓy ∧
                    vx.hasOuterLoan = false ∧ vx.hasNoBot = true ∧ vx.hasNoOuterUnsafeCell = true ∧
                    (I.resolvedTy.pointee.freeze = true ∨ vx.hasNoOuterAdt = true) ∧
                    vy.hasOuterLoan = false ∧ vy.hasNoBot = true ∧ vy.hasNoOuterUnsafeCell = true ∧
                    (I.resolvedTy.pointee.freeze = true ∨ vy.hasNoOuterAdt = true)⌝ ∗
                  concretizesPoly κ refMutTv0Id (.borrowMut ℓx vx) mv1 ∗
                  ownValNoAddr κ γt refMutTv0Id (.borrowMut ℓx vx) ∗
                  concretizesPoly κ refMutTv0Id (.borrowMut ℓy vy) mv2 ∗
                  ownValNoAddr κ γt refMutTv0Id (.borrowMut ℓy vy) ∗
                  (ℓx ↦addr px) ∗ live_place_inbounds X86_64 px sz ∗
                  (ℓy ↦addr py) ∗ live_place_inbounds X86_64 py sz ∗
                  PostGuard κ γt ℓx ℓy vx vy) := by
              unfold swapPolySpec; simp only [hI]
            irevert Hpre
            rw [hpre_rw]
            iintro ⟨%ℓx, %ℓy, %vx, %vy, %px, %py, %sz, %al,
              %⟨hpo_false, hno_safe, hplay, _hne_loan, hvx_no, hvx_bot, hvx_uc, hvx_adt, hvy_no, hvy_bot, hvy_uc, hvy_adt⟩,
              #Hconc1, Hno1, #Hconc2, Hno2, #Haddr_x, #Hinb_x, #Haddr_y, #Hinb_y, Hguard⟩
            cases arg_ptrs with
            | nil => simp at hptrs_len
            | cons arg1_ptr pt1 =>
              cases pt1 with
              | nil => simp at hptrs_len
              | cons arg2_ptr pt2 =>
                cases pt2 with
                | cons _ _ => simp at hptrs_len
                | nil =>
                  -- Unpack refMut loans via `swap_unpack_refMut_loan`
                  ihave Hx := swap_unpack_refMut_loan hpoly κ γt hI hpo_false hplay hvx_no hvx_bot hvx_uc hvx_adt $$
                    [Hno1]
                  · isplitr; · iexact Hconc1
                    isplitl [Hno1]; · iexact Hno1
                    iexact Haddr_x
                  icases Hx with ⟨%mvx, %rty_T, %rty_ref,
                    %⟨hmv1, _halign_x, hmeta_x, hres_tv0, hres_ref, htyT_eq, hptT_eq, htyRef_eq⟩,
                    _, Hpts_px, #Hconc_vx, Hno_vx⟩
                  ihave Hy := swap_unpack_refMut_loan hpoly κ γt hI hpo_false hplay hvy_no hvy_bot hvy_uc hvy_adt $$
                    [Hno2]
                  · isplitr; · iexact Hconc2
                    isplitl [Hno2]; · iexact Hno2
                    iexact Haddr_y
                  icases Hy with ⟨%mvy, %rty_T', %rty_ref',
                    %⟨hmv2, _halign_y, hmeta_y, hres_tv0', hres_ref', htyT_eq', hptT_eq', htyRef_eq'⟩,
                    _, Hpts_py, #Hconc_vy, Hno_vy⟩
                  have hrT_eq : rty_T' = rty_T := by rw [hres_tv0] at hres_tv0'; cases hres_tv0'; rfl
                  have hrRef_eq : rty_ref' = rty_ref := by rw [hres_ref] at hres_ref'; cases hres_ref'; rfl
                  subst hmv1 hmv2
                  -- Extract resolved types & locals from `hstd.locals_ok`
                  obtain ⟨r0, hres_0, hmfn_0⟩ := hstd.locals_ok 0 unitId (by simp [swapPolyFun])
                  obtain ⟨r1, hres_1, hmfn_1⟩ := hstd.locals_ok 1 refMutTv0Id (by simp [swapPolyFun])
                  obtain ⟨r2, hres_2, hmfn_2⟩ := hstd.locals_ok 2 refMutTv0Id (by simp [swapPolyFun])
                  obtain ⟨r3, hres_3, hmfn_3⟩ := hstd.locals_ok 3 tv0Id (by simp [swapPolyFun])
                  obtain ⟨r_unit, hres_unit, hunit_ty, _hunit_lay⟩ := swap_resolvePoly?_unitId hpoly κ
                  have hres_unit' : resolvePoly? X86_64 pc.bundle κ.monoEnv unitId false 64 = .ok r_unit := hres_unit
                  have hres_ref' : resolvePoly? X86_64 pc.bundle κ.monoEnv refMutTv0Id false 64 = .ok rty_ref := hres_ref
                  have hres_tv0' : resolvePoly? X86_64 pc.bundle κ.monoEnv tv0Id false 64 = .ok rty_T := hres_tv0
                  have hr0_eq : r0 = r_unit := by rw [hres_unit'] at hres_0; cases hres_0; rfl
                  have hr1_eq : r1 = rty_ref := by rw [hres_ref'] at hres_1; cases hres_1; rfl
                  have hr2_eq : r2 = rty_ref := by rw [hres_ref'] at hres_2; cases hres_2; rfl
                  have hr3_eq : r3 = rty_T := by rw [hres_tv0'] at hres_3; cases hres_3; rfl
                  rw [hr0_eq] at hmfn_0
                  rw [hr1_eq] at hmfn_1
                  rw [hr2_eq] at hmfn_2
                  rw [hr3_eq] at hmfn_3
                  have hunit_wf : MiniRust.unitTy.Wf X86_64 pc.env.prog := swap_unit_ty_wf
                  have hunit_lay : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
                  have hT_wf : I.resolvedTy.ty.Wf X86_64 pc.env.prog := I.tyWf.ty_wf
                  have hT_lay : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz al) :=
                    I.tyWf.layout_eq.trans (congrArg some hplay)
                  have href_wf : rty_ref.ty.Wf X86_64 pc.env.prog := by
                    rw [htyRef_eq]; exact swap_refMut_ty_wf I.tyWf.pointee_wf hplay
                  have href_meta_none : I.resolvedTy.pointee.layout.metaKind = .None := by
                    rw [hplay]; rfl
                  have hcal_ret : callee_ret_ty = MiniRust.unitTy := by
                    dsimp only [swapPolyFun] at hret_ty
                    rw [hmfn_0, hunit_ty] at hret_ty
                    cases hret_ty; rfl
                  subst hcal_ret
                  -- Unpack ret_ptr & arg1_ptr, arg2_ptr slots
                  iunfold live_frame_ret_pts at Hret_pts
                  icases Hret_pts with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _hpos0, _hal0, hlay0, _hinb0⟩, Htok0, Hpts0_u⟩
                  have hsz0_eq : sz0 = Size.ZERO ∧ al0 = Align.ONE := by
                    rw [hunit_lay] at hlay0; cases hlay0; exact ⟨rfl, rfl⟩
                  obtain ⟨rfl, rfl⟩ := hsz0_eq
                  irevert Hargs_pts
                  simp only [live_frame_args_pts, swapPolyFun, List.map_cons, List.map_nil,
                    List.zip_cons_cons, List.zip_nil_right, listSep]
                  iintro ⟨Harg1, Harg2, _⟩
                  iunfold live_frame_arg_pts at Harg1
                  icases Harg1 with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, hcompat1, hprov1, _, _, hlay1⟩, Htok1, Hpts1_raw⟩
                  iunfold live_frame_arg_pts at Harg2
                  icases Harg2 with ⟨%id2, %sz2, %al2, %cty2, %⟨hloc2, hfty2, hcompat2, hprov2, _, _, hlay2⟩, Htok2, Hpts2_raw⟩
                  have hcty1_eq : cty1 = rty_ref.ty := by
                    rw [hfr_eq] at hfty1; rw [hmfn_1] at hfty1; cases hfty1; rfl
                  have hcty2_eq : cty2 = rty_ref.ty := by
                    rw [hfr_eq] at hfty2; rw [hmfn_2] at hfty2; cases hfty2; rfl
                  subst hcty1_eq hcty2_eq
                  -- Extract val_valid for px.ptr and py.ptr from Hconc1, Hconc2
                  have hres_ref_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ refMutTv0Id) false 64 = .ok rty_ref :=
                    (TyApp.resolve?_ofPoly pc κ refMutTv0Id false 64).trans hres_ref
                  have hrl_base : TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map TyApp.base) true 64 =
                      .ok [I.resolvedTy] := by simpa [hI] using resolveList?_ofPoly_base κ 64
                  have htrs_clause :
                      TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map .clause) =
                        .ok (κ.traitArgs.map (·.resolvedRef)) := resolveTraitArgs?_ofPoly_clause κ
                  have hgp_ref : getPolyTy? pc.bundle refMutTv0Id = .ok (.Ref .Mutable tv0Id) := by
                    rw [getPolyTy?_eq_of_eq hpoly]; rfl
                  have hvv_of_conc : ∀ (ℓ' : Loan) (v' : LLBCVal) (p' : MrPlace),
                      concretizesPoly κ refMutTv0Id (.borrowMut ℓ' v') (.Ptr p'.ptr) ∗ (ℓ' ↦addr p') ⊢@{IProp GF}
                      val_valid X86_64 pc.env (.Ptr p'.ptr) rty_ref.ty := by
                    intro ℓ' v' p'
                    iintro ⟨Hc, #Ha⟩
                    have hconc_rw : concretizesPoly κ refMutTv0Id (.borrowMut ℓ' v') (.Ptr p'.ptr) =
                        iprop(∃ p0 : MrPlace, ⌜(.Ptr p'.ptr : MrValue) = .Ptr p0.ptr⌝ ∗ (ℓ' ↦addr p0) ∗
                          val_valid X86_64 pc.env (.Ptr p0.ptr) rty_ref.ty) := by
                      unfold concretizesPoly TyApp.ofPoly
                      rw [concretizesApp_poly]
                      unfold concretizesPolyApp
                      simp only [TyApp.polyWith, ↓reduceIte]
                      dsimp only [TyApp.ofPoly] at hres_ref_app
                      rw [hres_ref_app, hrl_base, htrs_clause, hgp_ref]
                    rw [hconc_rw]
                    icases Hc with ⟨%p0, _, #Ha', Hvv⟩
                    icases (loanAddrTok_agree_wand (GF := GF)) $$ Ha Ha' with %hp_eq
                    subst p0; iexact Hvv
                  ihave Hvv1 := hvv_of_conc ℓx vx px $$ [Hconc1 Haddr_x]
                  · isplitr; · iexact Hconc1
                    iexact Haddr_x
                  ihave Hvv2 := hvv_of_conc ℓy vy py $$ [Hconc2 Haddr_y]
                  · isplitr; · iexact Hconc2
                    iexact Haddr_y
                  have hcast1 : live_place_pts X86_64 pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) (.Ptr px.ptr) ty1 ∗
                      val_valid X86_64 pc.env (.Ptr px.ptr) rty_ref.ty ⊢@{IProp GF}
                      live_place_pts X86_64 pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) (.Ptr px.ptr) rty_ref.ty := by
                    rw [htyRef_eq]
                    exact swap_live_place_pts_cast_ptr_abi pc.env _ px.ptr ty1 I.resolvedTy.pointee
                      href_meta_none (by rw [← htyRef_eq]; exact hcompat1)
                  have hcast2 : live_place_pts X86_64 pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) (.Ptr py.ptr) ty2 ∗
                      val_valid X86_64 pc.env (.Ptr py.ptr) rty_ref.ty ⊢@{IProp GF}
                      live_place_pts X86_64 pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) (.Ptr py.ptr) rty_ref.ty := by
                    rw [htyRef_eq]
                    exact swap_live_place_pts_cast_ptr_abi pc.env _ py.ptr ty2 I.resolvedTy.pointee
                      href_meta_none (by rw [← htyRef_eq]; exact hcompat2)
                  ihave Hpts1 := hcast1 $$ [Hpts1_raw Hvv1]
                  · isplitl [Hpts1_raw]; · iexact Hpts1_raw
                    iexact Hvv1
                  ihave Hpts2 := hcast2 $$ [Hpts2_raw Hvv2]
                  · isplitl [Hpts2_raw]; · iexact Hpts2_raw
                    iexact Hvv2
                  -- Setup localPlaces for 0, 1, 2 on callee_fr
                  icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr Size.ZERO Align.ONE $$ Htok0 with
                    ⟨Htok0, #Hinfo0⟩
                  icases stackSlotTok_extract_info id1 .Stack arg1_ptr.addr sz1 al1 $$ Htok1 with
                    ⟨Htok1, #Hinfo1⟩
                  icases stackSlotTok_extract_info id2 .Stack arg2_ptr.addr sz2 al2 $$ Htok2 with
                    ⟨Htok2, #Hinfo2⟩
                  have hnodup : ((((⟨mkName 0⟩, ret_ptr) :: [⟨mkName 1⟩, ⟨mkName 2⟩].zip [arg1_ptr, arg2_ptr]) :
                      List (LocalName × ThinPointer (BasicProvenance Unit))).map Prod.fst).Nodup := by
                    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
                    decide
                  have hperm' : List.Perm callee_fr.locals.entries
                      ((⟨mkName 0⟩, ret_ptr) :: [⟨mkName 1⟩, ⟨mkName 2⟩].zip [arg1_ptr, arg2_ptr]) := by
                    simpa [swapPolyFun] using hperm
                  have hloc0' : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr :=
                    swap_specMap_get_of_perm_nodup hperm' hnodup (List.mem_cons_self ..)
                  have hloc1' : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr :=
                    swap_specMap_get_of_perm_nodup hperm' hnodup (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  have hloc2' : callee_fr.locals.get ⟨mkName 2⟩ = some arg2_ptr :=
                    swap_specMap_get_of_perm_nodup hperm' hnodup
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                  have hnot3 : ∀ p ∈ callee_fr.locals.entries, p.1 ≠ ⟨mkName 3⟩ := by
                    intro p hp heq
                    have hmem : p ∈ ((⟨mkName 0⟩, ret_ptr) :: [⟨mkName 1⟩, ⟨mkName 2⟩].zip [arg1_ptr, arg2_ptr]) :=
                      hperm'.subset hp
                    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
                    rcases hmem with rfl | rfl | rfl <;> simp [mkName] at heq
                  have hloc3_none : callee_fr.locals.get ⟨mkName 3⟩ = none :=
                    swap_specMap_get_none_of_not_mem callee_fr.locals ⟨mkName 3⟩ hnot3
                  have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
                    rcases ret_ptr with ⟨_, _⟩; dsimp only at hprov0; rw [hprov0]
                  have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (id1, ()) } := by
                    rcases arg1_ptr with ⟨_, _⟩; dsimp only at hprov1; rw [hprov1]
                  have harg2_ptr_eq : arg2_ptr = { addr := arg2_ptr.addr, provenance := some (id2, ()) } := by
                    rcases arg2_ptr with ⟨_, _⟩; dsimp only at hprov2; rw [hprov2]
                  have hstack0 : { ptr := ret_ptr.widen none, aligned := true } = stackPlace id0 ret_ptr.addr := by
                    rw [hret_ptr_eq]; rfl
                  have hstack1 : { ptr := arg1_ptr.widen none, aligned := true } = stackPlace id1 arg1_ptr.addr := by
                    rw [harg1_ptr_eq]; rfl
                  have hstack2 : { ptr := arg2_ptr.widen none, aligned := true } = stackPlace id2 arg2_ptr.addr := by
                    rw [harg2_ptr_eq]; rfl
                  ihave #Hlocal0 := swap_mk_localPlace (x := 0) (id := id0) (ba := ret_ptr.addr)
                    (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE)
                    (by rw [hfr_eq, hmfn_0, hunit_ty]) (hret_ptr_eq ▸ hloc0') $$ Hinfo0
                  ihave #Hlocal1 := swap_mk_localPlace (x := 1) (id := id1) (ba := arg1_ptr.addr)
                    (ty := rty_ref.ty) (sz := sz1) (al := al1)
                    (by rw [hfr_eq, hmfn_1]) (harg1_ptr_eq ▸ hloc1') $$ Hinfo1
                  ihave #Hlocal2 := swap_mk_localPlace (x := 2) (id := id2) (ba := arg2_ptr.addr)
                    (ty := rty_ref.ty) (sz := sz2) (al := al2)
                    (by rw [hfr_eq, hmfn_2]) (harg2_ptr_eq ▸ hloc2') $$ Hinfo2
                  -- Step directly on `LCfgWP` + `LStmtsWP_sound`
                  have hstart' : callee_fr.next_block = mfn.start := by
                    rw [hstart, hstd.start_eq]
                  have hstmt0' : callee_fr.next_stmt = 0 := hstmt0
                  have hstk_assoc : ({ stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } :
                        Thread (BasicMem X86_64)) =
                      { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } := by
                    simp
                  rw [hstk_assoc]
                  let hstd' := hstd
                  let pbb0 : PolyBasicBlock := {
                    statements := [
                      .Validate (.Local 1) true,
                      .Validate (.Local 2) true,
                      .StorageLive 3,
                      .Assign (.Local 3) (.Load (.Deref (.Load (.Local 1)) tv0Id)),
                      .Assign (.Deref (.Load (.Local 1)) tv0Id) (.Load (.Deref (.Load (.Local 2)) tv0Id)),
                      .Assign (.Deref (.Load (.Local 2)) tv0Id) (.Load (.Local 3)),
                      .StorageDead 3,
                      .Assign (.Local 0) (.Tuple [] unitId)
                    ]
                    terminator := .Return
                    kind := .Regular
                  }
                  obtain ⟨mbb, hmbb_get, hbi⟩ := hstd.blocks_ok 0 pbb0 (by simp [swapPolyFun, pbb0])
                  have hterm_ret : mbb.terminator = .Return := blockInst_return hbi
                  have hstmts_rel := hbi.stmts_ok.to_listRel_of_no_local_nonEntry_validate (by simp [pbb0])
                  rcases mbb with ⟨mStmts, mTerm, mKind⟩
                  dsimp only at hstmts_rel hterm_ret
                  have hbb_get' : mfn.blocks.get (bbNameOfNat 0) = some ⟨mStmts, mTerm, mKind⟩ := by
                    simpa [bbNameOfNat, mkName] using hmbb_get
                  have hat_stmt : ThreadAtStmt mfn 0 0
                      { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } := by
                    refine ⟨callers ++ [caller_fr], callee_fr, up, rfl, hfr_eq, ?_, hstmt0'⟩
                    rw [hstart', hstd.start_eq]; rfl
                  -- Unpack `ListRel (StmtInst ...)` on the 8 statements of `swapPolyFun` block 0
                  cases hstmts_rel with
                  | cons hst0 hrel1 =>
                  cases hrel1 with
                  | cons hst1 hrel2 =>
                    cases hrel2 with
                    | cons hst2 hrel3 =>
                    cases hrel3 with
                    | cons hst3 hrel4 =>
                    cases hrel4 with
                    | cons hst4 hrel5 =>
                    cases hrel5 with
                    | cons hst5 hrel6 =>
                    cases hrel6 with
                    | cons hst6 hrel7 =>
                    cases hrel7 with
                    | cons hst7 hrel8 =>
                    cases hrel8 with
                    | nil =>
                    rename_i ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7
                    let hbb_check := hmbb_get
                    have hres_ty_tv0 : resolvePolyTy? X86_64 pc.bundle κ.monoEnv tv0Id = .ok I.resolvedTy.ty := by
                      unfold resolvePolyTy?
                      have hr : resolvePoly? X86_64 pc.bundle κ.monoEnv tv0Id false 64 = .ok rty_T := hres_tv0
                      simp only [hr, htyT_eq, Functor.map, Except.map]
                    have hres_ty_unit : resolvePolyTy? X86_64 pc.bundle κ.monoEnv unitId = .ok MiniRust.unitTy := by
                      unfold resolvePolyTy?
                      have hr : resolvePoly? X86_64 pc.bundle κ.monoEnv unitId false 64 = .ok r_unit := hres_unit
                      simp only [hr, hunit_ty, Functor.map, Except.map]
                    cases hst2 with | storageLive =>
                    cases hst3 with | assign _ _ _ _ hdest3 hsrc3 =>
                    cases hdest3 with | «local» =>
                    cases hsrc3 with | load _ _ hder3 =>
                    cases hder3 with | deref _ _ _ mTy3 hop3 hrt3 =>
                    cases hop3 with | load _ _ hloc3 =>
                    cases hloc3 with | «local» =>
                    have hrt3' : mTy3 = I.resolvedTy.ty := by rw [hres_ty_tv0] at hrt3; cases hrt3; rfl
                    subst hrt3'
                    cases hst4 with | assign _ _ _ _ hdest4 hsrc4 =>
                    cases hdest4 with | deref _ _ _ mTy4d hop4d hrt4d =>
                    cases hop4d with | load _ _ hloc4d =>
                    cases hloc4d with | «local» =>
                    have hrt4d' : mTy4d = I.resolvedTy.ty := by rw [hres_ty_tv0] at hrt4d; cases hrt4d; rfl
                    subst hrt4d'
                    cases hsrc4 with | load _ _ hder4s =>
                    cases hder4s with | deref _ _ _ mTy4s hop4s hrt4s =>
                    cases hop4s with | load _ _ hloc4s =>
                    cases hloc4s with | «local» =>
                    have hrt4s' : mTy4s = I.resolvedTy.ty := by rw [hres_ty_tv0] at hrt4s; cases hrt4s; rfl
                    subst hrt4s'
                    cases hst5 with | assign _ _ _ _ hdest5 hsrc5 =>
                    cases hdest5 with | deref _ _ _ mTy5d hop5d hrt5d =>
                    cases hop5d with | load _ _ hloc5d =>
                    cases hloc5d with | «local» =>
                    have hrt5d' : mTy5d = I.resolvedTy.ty := by rw [hres_ty_tv0] at hrt5d; cases hrt5d; rfl
                    subst hrt5d'
                    cases hsrc5 with | load _ _ hloc5s =>
                    cases hloc5s with | «local» =>
                    cases hst6 with | storageDead =>
                    cases hst7 with | assign _ _ _ _ hdest7 hsrc7 =>
                    cases hdest7 with | «local» =>
                    cases hsrc7 with
                    | tuple _ _ _ mTy7 hrt7 hvl7 =>
                      cases hvl7 with | nil =>
                      have hrt7' : mTy7 = MiniRust.unitTy := by rw [hres_ty_unit] at hrt7; cases hrt7; rfl
                      subst hrt7'
                      let mStmts_concrete : List MiniRust.Statement := [
                        ms0, ms1,
                        .StorageLive ⟨mkName 3⟩,
                        .Assign (.Local ⟨mkName 3⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)),
                        .Assign (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)
                          (.Load (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty)),
                        .Assign (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty) (.Load (.Local ⟨mkName 3⟩)),
                        .StorageDead ⟨mkName 3⟩,
                        .Assign (.Local ⟨mkName 0⟩) (.Tuple [] MiniRust.unitTy)
                      ]
                      let mbb_ret : BasicBlock := ⟨mStmts_concrete, mTerm, mKind⟩
                      -- Execute `LStmtsWP_sound` on `mStmts_concrete`
                      iapply (LStmtsWP_sound κ γt γf TermPost tid _ mfn 0 mbb_ret hbb_get'
                        mStmts_concrete 0 _
                        (fun th => LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False)) th)
                        (Nat.zero_le _) rfl hat_stmt (fun _ _ => @BIBase.Entails.rfl (IProp GF) _ _))
                      -- Step 0: `.Validate (.Local 1) true`
                      unfold LStmtsWP
                      inext
                      have hcur0 : ({ stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } :
                          Thread (BasicMem X86_64)).curFrame = .ret callee_fr :=
                        Thread.curFrame_append_singleton ..
                      ihave Hval0 := swap_lstmt_validate_local_refMut_live κ γt γf TermPost tid
                        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
                        callee_fr 1 id1 arg1_ptr.addr px mvx I.resolvedTy.pointee I.resolvedTy.ty sz al
                        rty_ref.ty sz1 al1 hcur0 ⟨callers ++ [caller_fr], callee_fr, rfl⟩
                        href_wf hwide htyRef_eq hT_lay hplay hmeta_x hst0 $$
                        Hlocal1 [Hpts1] Hpts_px Hinb_x
                      · rw [← hstack1]; iexact Hpts1
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Htok2 Hpts2 Hno_vx Hpts_py Hno_vy Hcaller_ret Hcont Hguard] Hval0
                      iintro %th1 ⟨%hth1, Hpts1, Hpts_px⟩
                      have hblk0 : callee_fr.next_block = bbNameOfNat 0 := by
                        rw [hstart', hstd'.start_eq]; rfl
                      iexists (callers ++ [caller_fr]), callee_fr, up
                      isplitr; · ipureintro; exact ⟨hth1, hfr_eq, hblk0, hstmt0⟩
                      -- Step 1: `.Validate (.Local 2) true`
                      unfold LStmtsWP
                      inext
                      let fr1' := { callee_fr with next_stmt := (0 : Int) + 1 }
                      have hcur1 : ({ stack := (callers ++ [caller_fr]) ++ [fr1'], state := .Enabled, unwind_payloads := up } :
                          Thread (BasicMem X86_64)).curFrame = .ret fr1' :=
                        Thread.curFrame_append_singleton ..
                      ihave #Hlocal2_1 :=
                        (swap_mk_localPlace (x := 2) (id := id2) (ba := arg2_ptr.addr) (ty := rty_ref.ty) (sz := sz2) (al := al2)
                          (by change callee_fr.func.locals.get ⟨mkName 2⟩ = some rty_ref.ty; rw [hfr_eq, hmfn_2])
                          (by change callee_fr.locals.get ⟨mkName 2⟩ = some { addr := arg2_ptr.addr, provenance := some (id2, ()) }
                              rw [← harg2_ptr_eq]; exact hloc2') :
                          _ ⊢ localPlace X86_64 fr1' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2) $$ Hinfo2
                      ihave Hval1 := swap_lstmt_validate_local_refMut_live κ γt γf TermPost tid
                        { stack := (callers ++ [caller_fr]) ++ [fr1'], state := .Enabled, unwind_payloads := up }
                        fr1' 2 id2 arg2_ptr.addr py mvy I.resolvedTy.pointee I.resolvedTy.ty sz al
                        rty_ref.ty sz2 al2 hcur1 ⟨callers ++ [caller_fr], fr1', rfl⟩
                        href_wf hwide htyRef_eq hT_lay hplay hmeta_y hst1 $$
                        Hlocal2_1 [Hpts2] Hpts_py Hinb_y
                      · rw [← hstack2]; iexact Hpts2
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Hpts1 Htok2 Hpts_px Hno_vx Hno_vy Hcaller_ret Hcont Hguard] Hval1
                      iintro %th2 ⟨%hth2, Hpts2, Hpts_py⟩
                      iexists (callers ++ [caller_fr]), fr1', up
                      isplitr; · ipureintro; exact ⟨hth2, hfr_eq, hblk0, by simp [fr1']⟩
                      -- Step 2: `.StorageLive 3`
                      unfold LStmtsWP
                      inext
                      let fr2' := { fr1' with next_stmt := (1 : Int) + 1 }
                      have hfty3 : fr2'.func.locals.get ⟨mkName 3⟩ = some I.resolvedTy.ty := by
                        change callee_fr.func.locals.get ⟨mkName 3⟩ = some I.resolvedTy.ty
                        rw [hfr_eq, hmfn_3, htyT_eq]
                      have hloc3_none' : fr2'.locals.get ⟨mkName 3⟩ = none := hloc3_none
                      ihave Hsl3 := swap_lstmt_storageLive_uninit_live κ γt γf TermPost tid
                        { stack := (callers ++ [caller_fr]) ++ [fr2'], state := .Enabled, unwind_payloads := up }
                        (callers ++ [caller_fr]) fr2' 3 I.resolvedTy.ty sz al hfty3 hT_lay hT_wf rfl hloc3_none' $$ []
                      · itrivial
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Hpts1 Htok2 Hpts2 Hpts_px Hno_vx Hpts_py Hno_vy Hcaller_ret Hcont Hguard] Hsl3
                      iintro %th3 ⟨%id3, %ba3, %⟨_hgt3, _hal3, _hinb3, hth3⟩, Htok3, Hpts3_u⟩
                      let ptr3 : ThinPointer (BasicProvenance Unit) := { addr := ba3, provenance := some (id3, ()) }
                      let fr3 : StackFrame (BasicMem X86_64) := { fr2' with locals := fr2'.locals.insertOnly ⟨mkName 3⟩ ptr3 }
                      iexists (callers ++ [caller_fr]), fr3, up
                      isplitr
                      · ipureintro; refine ⟨hth3, hfr_eq, hblk0, by simp [fr3, fr2']⟩
                      -- Step 3: `.Assign (.Local 3) (.Load (.Deref (.Load (.Local 1)) tv0Id))`
                      unfold LStmtsWP
                      inext
                      let fr3' := { fr3 with next_stmt := (2 : Int) + 1 }
                      have hcur3 : ({ stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up } :
                          Thread (BasicMem X86_64)).curFrame = .ret fr3' :=
                        Thread.curFrame_append_singleton ..
                      icases stackSlotTok_extract_info id3 .Stack ba3 sz al $$ Htok3 with ⟨Htok3, #Hinfo3⟩
                      have hget3' : fr3'.locals.get ⟨mkName 3⟩ = some ptr3 :=
                        LLBC.IrisExt.specMap_get_insertOnly_self callee_fr.locals ⟨mkName 3⟩ ptr3
                      have hget1_3 : fr3'.locals.get ⟨mkName 1⟩ = some arg1_ptr := by
                        change (callee_fr.locals.insertOnly ⟨mkName 3⟩ ptr3).get ⟨mkName 1⟩ = some arg1_ptr
                        rw [LLBC.IrisExt.specMap_get_insertOnly_ne _ (by simp [mkName])]
                        exact hloc1'
                      have hget2_3 : fr3'.locals.get ⟨mkName 2⟩ = some arg2_ptr := by
                        change (callee_fr.locals.insertOnly ⟨mkName 3⟩ ptr3).get ⟨mkName 2⟩ = some arg2_ptr
                        rw [LLBC.IrisExt.specMap_get_insertOnly_ne _ (by simp [mkName])]
                        exact hloc2'
                      ihave #Hlocal3 :=
                        (swap_mk_localPlace (x := 3) (id := id3) (ba := ba3) (ty := I.resolvedTy.ty) (sz := sz) (al := al)
                          hfty3 hget3' : _ ⊢ localPlace X86_64 fr3' 3 id3 ba3 I.resolvedTy.ty sz al) $$ Hinfo3
                      ihave #Hlocal1_3 :=
                        (swap_mk_localPlace (x := 1) (id := id1) (ba := arg1_ptr.addr) (ty := rty_ref.ty) (sz := sz1) (al := al1)
                          (by rw [hfr_eq, hmfn_1]) (harg1_ptr_eq ▸ hget1_3) :
                          _ ⊢ localPlace X86_64 fr3' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1) $$ Hinfo1
                      ihave #Hlocal2_3 :=
                        (swap_mk_localPlace (x := 2) (id := id2) (ba := arg2_ptr.addr) (ty := rty_ref.ty) (sz := sz2) (al := al2)
                          (by rw [hfr_eq, hmfn_2]) (harg2_ptr_eq ▸ hget2_3) :
                          _ ⊢ localPlace X86_64 fr3' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2) $$ Hinfo2
                      have hstack3 : { ptr := ptr3.widen none, aligned := true } = stackPlace id3 ba3 := rfl
                      rw [hstack3]
                      have hder1_3 : localPlace X86_64 fr3' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 -∗
                          live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty -∗
                          live_place_inbounds X86_64 px sz -∗
                          LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up }
                            (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)
                            (fun p mty => iprop(⌜p = px ∧ mty = I.resolvedTy.ty⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty)) := by
                        rw [htyRef_eq]
                        exact swap_deref_local_live κ γt γf TermPost tid
                          { stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up }
                          fr3' 1 id1 arg1_ptr.addr I.resolvedTy.pointee sz1 al1 px mvx I.resolvedTy.ty sz al
                          hcur3 (by rw [← htyRef_eq]; exact href_wf) hT_lay hplay hmeta_x
                      have hass3 :
                          localPlace X86_64 fr3' 3 id3 ba3 I.resolvedTy.ty sz al -∗
                          localPlace X86_64 fr3' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 -∗
                          live_place_inbounds X86_64 px sz -∗
                          I.concretizes vx mvx -∗
                          live_place_pts_uninit X86_64 pc.env (stackPlace id3 ba3) (.own 1) I.resolvedTy.ty -∗
                          live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty -∗
                          LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up }
                            (.Assign (.Local ⟨mkName 3⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)))
                            (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up }⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mvx I.resolvedTy.ty ∗
                              live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty)) := by
                        iintro #Hl3 #Hl1 #Hi_x #Hc_vx Hp3u Hp1 Hpx
                        iapply (lstmt_assign_uninit_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                          (F₁ := F) (F₂ := F) (F₃ := F)
                          { stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up }
                          (.Local ⟨mkName 3⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty))
                          (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr3'], state := .Enabled, unwind_payloads := up }⌝ ∗
                            live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mvx I.resolvedTy.ty ∗
                            live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty))
                          iprop(localPlace X86_64 fr3' 3 id3 ba3 I.resolvedTy.ty sz al ∗
                            localPlace X86_64 fr3' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 ∗
                            live_place_inbounds X86_64 px sz ∗
                            I.concretizes vx mvx ∗
                            live_place_pts_uninit X86_64 pc.env (stackPlace id3 ba3) (.own 1) I.resolvedTy.ty ∗
                            live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty))
                        · iintro ⟨#Hl3', #Hl1', #Hi_x', #Hc_vx', Hp3u', Hp1', Hpx'⟩
                          ihave Hd3 := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                            _ fr3' 3 id3 ba3 I.resolvedTy.ty sz al hcur3 $$ Hl3'
                          iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                            [Hp3u' Hp1' Hpx'] Hd3
                          iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩
                          subst hpd3 htyd3
                          iapply (lval_load_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                            _ (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty) _
                            iprop(localPlace X86_64 fr3' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 ∗
                              live_place_inbounds X86_64 px sz ∗
                              I.concretizes vx mvx ∗
                              live_place_pts_uninit X86_64 pc.env (stackPlace id3 ba3) (.own 1) I.resolvedTy.ty ∗
                              live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty))
                          · iintro ⟨#Hl1'', #Hi_x'', #Hc_vx'', Hp3u'', Hp1'', Hpx''⟩
                            ihave Hdr := hder1_3 $$ Hl1'' Hp1'' Hpx'' Hi_x''
                            iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp3u''] Hdr
                            iintro %ps3 %tys3 ⟨%⟨hps3, htys3⟩, Hp1''', Hpx'''⟩
                            subst hps3 htys3
                            iexists (.own 1), mvx
                            isplitr; · ipureintro; exact ⟨hT_wf, hno_safe⟩
                            isplitl [Hpx''']; · iexact Hpx'''
                            iintro Hpx''''
                            ihave #Hvv_vx := I.concretizes_valid vx mvx $$ Hc_vx''
                            isplitr; · ipureintro; exact ⟨rfl, hwide, hT_wf⟩
                            isplitl [Hp3u'']; · iexact Hp3u''
                            isplitr; · iexact Hvv_vx
                            iintro Hp3
                            isplitr; · ipureintro; rfl
                            isplitl [Hp3]; · iexact Hp3
                            isplitl [Hp1''']; · iexact Hp1'''
                            iexact Hpx''''
                          · isplitr; · iexact Hl1'
                            isplitr; · iexact Hi_x'
                            isplitr; · iexact Hc_vx'
                            isplitl [Hp3u']; · iexact Hp3u'
                            isplitl [Hp1']; · iexact Hp1'
                            iexact Hpx'
                        · isplitr; · iexact Hl3
                          isplitr; · iexact Hl1
                          isplitr; · iexact Hi_x
                          isplitr; · iexact Hc_vx
                          isplitl [Hp3u]; · iexact Hp3u
                          isplitl [Hp1]; · iexact Hp1
                          iexact Hpx
                      ihave Hst3_done := hass3 $$ Hlocal3 Hlocal1_3 Hinb_x Hconc_vx Hpts3_u Hpts1 Hpts_px
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Htok2 Hpts2 Hno_vx Hpts_py Hno_vy Hcaller_ret Hcont Hguard Htok3] Hst3_done
                      iintro %th3' ⟨%hth3', Hpts3, Hpts1, Hpts_px⟩
                      iexists (callers ++ [caller_fr]), fr3', up
                      isplitr; · ipureintro; exact ⟨hth3', hfr_eq, hblk0, by simp [fr3']⟩
                      -- Step 4: `.Assign (.Deref (.Load (.Local 1)) tv0Id) (.Load (.Deref (.Load (.Local 2)) tv0Id))`
                      unfold LStmtsWP
                      inext
                      let fr4' := { fr3' with next_stmt := (3 : Int) + 1 }
                      have hcur4 : ({ stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up } :
                          Thread (BasicMem X86_64)).curFrame = .ret fr4' :=
                        Thread.curFrame_append_singleton ..
                      have hder1_4 : localPlace X86_64 fr4' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 -∗
                          live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty -∗
                          live_place_inbounds X86_64 px sz -∗
                          LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }
                            (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)
                            (fun p mty => iprop(⌜p = px ∧ mty = I.resolvedTy.ty⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty)) := by
                        rw [htyRef_eq]
                        exact swap_deref_local_live κ γt γf TermPost tid
                          { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }
                          fr4' 1 id1 arg1_ptr.addr I.resolvedTy.pointee sz1 al1 px mvx I.resolvedTy.ty sz al
                          hcur4 (by rw [← htyRef_eq]; exact href_wf) hT_lay hplay hmeta_x
                      have hder2_4 : localPlace X86_64 fr4' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 -∗
                          live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty -∗
                          live_place_inbounds X86_64 py sz -∗
                          LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }
                            (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty)
                            (fun p mty => iprop(⌜p = py ∧ mty = I.resolvedTy.ty⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty)) := by
                        rw [htyRef_eq]
                        exact swap_deref_local_live κ γt γf TermPost tid
                          { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }
                          fr4' 2 id2 arg2_ptr.addr I.resolvedTy.pointee sz2 al2 py mvy I.resolvedTy.ty sz al
                          hcur4 (by rw [← htyRef_eq]; exact href_wf) hT_lay hplay hmeta_y
                      have hass4 :
                          localPlace X86_64 fr4' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 -∗
                          localPlace X86_64 fr4' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 -∗
                          live_place_inbounds X86_64 px sz -∗
                          live_place_inbounds X86_64 py sz -∗
                          I.concretizes vy mvy -∗
                          live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty -∗
                          live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty -∗
                          LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }
                            (.Assign (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)
                              (.Load (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty)))
                            (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env px (.own 1) mvy I.resolvedTy.ty ∗
                              live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty)) := by
                        iintro #Hl1 #Hl2 #Hi_x #Hi_y #Hc_vy Hp1 Hpx Hp2 Hpy
                        iapply (lstmt_assign_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                          (F₁ := F) (F₂ := F) (F₃ := F)
                          { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }
                          (.Deref (.Load (.Local ⟨mkName 1⟩)) I.resolvedTy.ty)
                          (.Load (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty))
                          (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr4'], state := .Enabled, unwind_payloads := up }⌝ ∗
                            live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env px (.own 1) mvy I.resolvedTy.ty ∗
                            live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty))
                          iprop(localPlace X86_64 fr4' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1 ∗
                            localPlace X86_64 fr4' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 ∗
                            live_place_inbounds X86_64 px sz ∗
                            live_place_inbounds X86_64 py sz ∗
                            I.concretizes vy mvy ∗
                            live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty ∗
                            live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty))
                        · iintro ⟨#Hl1', #Hl2', #Hi_x', #Hi_y', #Hc_vy', Hp1', Hpx', Hp2', Hpy'⟩
                          ihave Hdr1 := hder1_4 $$ Hl1' Hp1' Hpx' Hi_x'
                          iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                            [Hp2' Hpy'] Hdr1
                          iintro %pd4 %tyd4 ⟨%⟨hpd4, htyd4⟩, Hp1'', Hpx''⟩
                          subst pd4 tyd4
                          iapply (lval_load_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                            _ (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty) _
                            iprop(localPlace X86_64 fr4' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 ∗
                              live_place_inbounds X86_64 py sz ∗
                              I.concretizes vy mvy ∗
                              live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr px.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env px (.own 1) mvx I.resolvedTy.ty ∗
                              live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty))
                          · iintro ⟨#Hl2'', #Hi_y'', #Hc_vy'', Hp1'', Hpx'', Hp2'', Hpy''⟩
                            ihave Hdr2 := hder2_4 $$ Hl2'' Hp2'' Hpy'' Hi_y''
                            iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                              [Hp1'' Hpx''] Hdr2
                            iintro %ps4 %tys4 ⟨%⟨hps4, htys4⟩, Hp2''', Hpy'''⟩
                            subst ps4 tys4
                            iexists (.own 1), mvy
                            isplitr; · ipureintro; exact ⟨hT_wf, hno_safe⟩
                            isplitl [Hpy''']; · iexact Hpy'''
                            iintro Hpy''''
                            iexists mvx
                            ihave #Hvv_vy := I.concretizes_valid vy mvy $$ Hc_vy''
                            isplitr; · ipureintro; exact ⟨rfl, hwide, hT_wf⟩
                            isplitl [Hpx'']; · iexact Hpx''
                            isplitr; · iexact Hvv_vy
                            iintro Hpx_new
                            isplitr; · ipureintro; rfl
                            isplitl [Hp1'']; · iexact Hp1''
                            isplitl [Hpx_new]; · iexact Hpx_new
                            isplitl [Hp2''']; · iexact Hp2'''
                            iexact Hpy''''
                          · isplitr; · iexact Hl2'
                            isplitr; · iexact Hi_y'
                            isplitr; · iexact Hc_vy'
                            isplitl [Hp1'']; · iexact Hp1''
                            isplitl [Hpx'']; · iexact Hpx''
                            isplitl [Hp2']; · iexact Hp2'
                            iexact Hpy'
                        · isplitr; · iexact Hl1
                          isplitr; · iexact Hl2
                          isplitr; · iexact Hi_x
                          isplitr; · iexact Hi_y
                          isplitr; · iexact Hc_vy
                          isplitl [Hp1]; · iexact Hp1
                          isplitl [Hpx]; · iexact Hpx
                          isplitl [Hp2]; · iexact Hp2
                          iexact Hpy
                      ihave #Hlocal1_4 :=
                        (swap_mk_localPlace (x := 1) (id := id1) (ba := arg1_ptr.addr) (ty := rty_ref.ty) (sz := sz1) (al := al1)
                          (by rw [hfr_eq, hmfn_1]) (harg1_ptr_eq ▸ hget1_3) :
                          _ ⊢ localPlace X86_64 fr4' 1 id1 arg1_ptr.addr rty_ref.ty sz1 al1) $$ Hinfo1
                      ihave #Hlocal2_4 :=
                        (swap_mk_localPlace (x := 2) (id := id2) (ba := arg2_ptr.addr) (ty := rty_ref.ty) (sz := sz2) (al := al2)
                          (by rw [hfr_eq, hmfn_2]) (harg2_ptr_eq ▸ hget2_3) :
                          _ ⊢ localPlace X86_64 fr4' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2) $$ Hinfo2
                      ihave Hst4_done := hass4 $$ Hlocal1_4 Hlocal2_4 Hinb_x Hinb_y Hconc_vy Hpts1 Hpts_px Hpts2 Hpts_py
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Htok2 Hno_vx Hno_vy Hcaller_ret Hcont Hguard Htok3 Hpts3] Hst4_done
                      iintro %th4' ⟨%hth4', Hpts1, Hpts_px, Hpts2, Hpts_py⟩
                      iexists (callers ++ [caller_fr]), fr4', up
                      isplitr; · ipureintro; exact ⟨hth4', hfr_eq, hblk0, by simp [fr4']⟩
                      -- Step 5: `.Assign (.Deref (.Load (.Local 2)) tv0Id) (.Load (.Local 3))`
                      unfold LStmtsWP
                      inext
                      let fr5' := { fr4' with next_stmt := (4 : Int) + 1 }
                      have hcur5 : ({ stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up } :
                          Thread (BasicMem X86_64)).curFrame = .ret fr5' :=
                        Thread.curFrame_append_singleton ..
                      have hder2_5 : localPlace X86_64 fr5' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 -∗
                          live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty -∗
                          live_place_inbounds X86_64 py sz -∗
                          LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up }
                            (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty)
                            (fun p mty => iprop(⌜p = py ∧ mty = I.resolvedTy.ty⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty)) := by
                        rw [htyRef_eq]
                        exact swap_deref_local_live κ γt γf TermPost tid
                          { stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up }
                          fr5' 2 id2 arg2_ptr.addr I.resolvedTy.pointee sz2 al2 py mvy I.resolvedTy.ty sz al
                          hcur5 (by rw [← htyRef_eq]; exact href_wf) hT_lay hplay hmeta_y
                      have hass5 :
                          localPlace X86_64 fr5' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 -∗
                          localPlace X86_64 fr5' 3 id3 ba3 I.resolvedTy.ty sz al -∗
                          live_place_inbounds X86_64 py sz -∗
                          I.concretizes vx mvx -∗
                          live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty -∗
                          live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty -∗
                          live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mvx I.resolvedTy.ty -∗
                          LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up }
                            (.Assign (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty) (.Load (.Local ⟨mkName 3⟩)))
                            (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up }⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                              live_place_pts X86_64 pc.env py (.own 1) mvx I.resolvedTy.ty ∗
                              live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mvx I.resolvedTy.ty)) := by
                        iintro #Hl2 #Hl3 #Hi_y #Hc_vx Hp2 Hpy Hp3
                        iapply (lstmt_assign_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                          (F₁ := F) (F₂ := F) (F₃ := F)
                          { stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up }
                          (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty) (.Load (.Local ⟨mkName 3⟩))
                          (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr5'], state := .Enabled, unwind_payloads := up }⌝ ∗
                            live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env py (.own 1) mvx I.resolvedTy.ty ∗
                            live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mvx I.resolvedTy.ty))
                          iprop(localPlace X86_64 fr5' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2 ∗
                            localPlace X86_64 fr5' 3 id3 ba3 I.resolvedTy.ty sz al ∗
                            live_place_inbounds X86_64 py sz ∗
                            I.concretizes vx mvx ∗
                            live_place_pts X86_64 pc.env (stackPlace id2 arg2_ptr.addr) (.own 1) (.Ptr py.ptr) rty_ref.ty ∗
                            live_place_pts X86_64 pc.env py (.own 1) mvy I.resolvedTy.ty ∗
                            live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mvx I.resolvedTy.ty))
                        · iintro ⟨#Hl2', #Hl3', #Hi_y', #Hc_vx', Hp2', Hpy', Hp3'⟩
                          ihave Hdr2 := hder2_5 $$ Hl2' Hp2' Hpy' Hi_y'
                          iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                            [Hp3'] Hdr2
                          iintro %pd5 %tyd5 ⟨%⟨hpd5, htyd5⟩, Hp2'', Hpy''⟩
                          subst hpd5 htyd5
                          ihave Hld3 := lval_load_local_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                            _ fr5' 3 id3 ba3 I.resolvedTy.ty sz al (.own 1) mvx hcur5 hT_wf hno_safe $$ Hl3' Hp3'
                          iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                            [Hp2'' Hpy''] Hld3
                          iintro %mv5 %ty5 ⟨%⟨hmv5, hty5⟩, Hp3''⟩
                          subst mv5 ty5
                          iexists mvy
                          ihave #Hvv_vx := I.concretizes_valid vx mvx $$ Hc_vx'
                          isplitr; · ipureintro; exact ⟨rfl, hwide, hT_wf⟩
                          isplitl [Hpy'']; · iexact Hpy''
                          isplitr; · iexact Hvv_vx
                          iintro Hpy_new
                          isplitr; · ipureintro; rfl
                          isplitl [Hp2'']; · iexact Hp2''
                          isplitl [Hpy_new]; · iexact Hpy_new
                          iexact Hp3''
                        · isplitr; · iexact Hl2
                          isplitr; · iexact Hl3
                          isplitr; · iexact Hi_y
                          isplitr; · iexact Hc_vx
                          isplitl [Hp2]; · iexact Hp2
                          isplitl [Hpy]; · iexact Hpy
                          iexact Hp3
                      ihave #Hlocal2_5 :=
                        (swap_mk_localPlace (x := 2) (id := id2) (ba := arg2_ptr.addr) (ty := rty_ref.ty) (sz := sz2) (al := al2)
                          (by rw [hfr_eq, hmfn_2]) (harg2_ptr_eq ▸ hget2_3) :
                          _ ⊢ localPlace X86_64 fr5' 2 id2 arg2_ptr.addr rty_ref.ty sz2 al2) $$ Hinfo2
                      ihave #Hlocal3_5 :=
                        (swap_mk_localPlace (x := 3) (id := id3) (ba := ba3) (ty := I.resolvedTy.ty) (sz := sz) (al := al)
                          hfty3 hget3' : _ ⊢ localPlace X86_64 fr5' 3 id3 ba3 I.resolvedTy.ty sz al) $$ Hinfo3
                      ihave Hst5_done := hass5 $$ Hlocal2_5 Hlocal3_5 Hinb_y Hconc_vx Hpts2 Hpts_py Hpts3
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Hpts1 Htok2 Hpts_px Hno_vx Hno_vy Hcaller_ret Hcont Hguard Htok3] Hst5_done
                      iintro %th5' ⟨%hth5', Hpts2, Hpts_py, Hpts3⟩
                      iexists (callers ++ [caller_fr]), fr5', up
                      isplitr; · ipureintro; exact ⟨hth5', hfr_eq, hblk0, by simp [fr5']⟩
                      -- Step 6: `.StorageDead 3`
                      unfold LStmtsWP
                      inext
                      let fr6' := { fr5' with next_stmt := (5 : Int) + 1 }
                      have hrem3 : fr6'.locals.remove ⟨mkName 3⟩ = (some ptr3, callee_fr.locals) := by
                        change (callee_fr.locals.insertOnly ⟨mkName 3⟩ ptr3).remove ⟨mkName 3⟩ = (some ptr3, callee_fr.locals)
                        exact swap_specMap_remove_insertOnly_of_not_mem callee_fr.locals ⟨mkName 3⟩ ptr3 hnot3
                      ihave Hsd3 := swap_lstmt_storageDead_live κ γt γf TermPost tid
                        { stack := (callers ++ [caller_fr]) ++ [fr6'], state := .Enabled, unwind_payloads := up }
                        (callers ++ [caller_fr]) fr6' 3 I.resolvedTy.ty sz al ptr3 callee_fr.locals id3 mvx
                        rfl hfty3 hT_lay hrem3 rfl $$ [Htok3 Hpts3]
                      · isplitl [Htok3]; { iexact Htok3 }; rw [hstack3]; iexact Hpts3
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Hpts0_u Htok1 Hpts1 Htok2 Hpts2 Hpts_px Hno_vx Hpts_py Hno_vy Hcaller_ret Hcont Hguard] Hsd3
                      iintro %th6 %hth6
                      let fr6_clean : StackFrame (BasicMem X86_64) := { fr6' with locals := callee_fr.locals }
                      have hth6' : th6 = { stack := (callers ++ [caller_fr]) ++ [fr6_clean], state := .Enabled, unwind_payloads := up } := hth6
                      iexists (callers ++ [caller_fr]), fr6_clean, up
                      isplitr; · ipureintro; exact ⟨hth6', hfr_eq, hblk0, by simp [fr6_clean, fr6']⟩
                      -- Step 7: `.Assign (.Local 0) (.Tuple [] unitId)`
                      unfold LStmtsWP
                      inext
                      let fr7' := { fr6_clean with next_stmt := (6 : Int) + 1 }
                      have hcur7 : ({ stack := (callers ++ [caller_fr]) ++ [fr7'], state := .Enabled, unwind_payloads := up } :
                          Thread (BasicMem X86_64)).curFrame = .ret fr7' :=
                        Thread.curFrame_append_singleton ..
                      have hass7 :
                          localPlace X86_64 fr7' 0 id0 ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE -∗
                          live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) MiniRust.unitTy -∗
                          LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                            { stack := (callers ++ [caller_fr]) ++ [fr7'], state := .Enabled, unwind_payloads := up }
                            (.Assign (.Local ⟨mkName 0⟩) (.Tuple [] MiniRust.unitTy))
                            (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr7'], state := .Enabled, unwind_payloads := up }⌝ ∗
                              live_place_pts X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Tuple []) MiniRust.unitTy)) := by
                        iintro #Hl0 Hp0u
                        iapply (lstmt_assign_uninit_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                          (F₁ := F) (F₂ := F) (F₃ := F)
                          { stack := (callers ++ [caller_fr]) ++ [fr7'], state := .Enabled, unwind_payloads := up }
                          (.Local ⟨mkName 0⟩) (.Tuple [] MiniRust.unitTy)
                          (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr7'], state := .Enabled, unwind_payloads := up }⌝ ∗
                            live_place_pts X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Tuple []) MiniRust.unitTy))
                          (iprop(localPlace X86_64 fr7' 0 id0 ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
                            live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) MiniRust.unitTy)))
                        · iintro ⟨#Hl0', Hp0u'⟩
                          ihave Hd0 := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                            _ fr7' 0 id0 ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur7 $$ Hl0'
                          iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp0u'] Hd0
                          iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩
                          subst hpd0 htyd0
                          iapply (lval_tuple κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                            _ [] MiniRust.unitTy _
                            (live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) MiniRust.unitTy))
                          · iintro Hp0u''
                            ihave Hnil := LValListWP_nil κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                              (E := ⊤) (F := F) { stack := (callers ++ [caller_fr]) ++ [fr7'], state := .Enabled, unwind_payloads := up } $$ []
                            · itrivial
                            iapply (LValListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp0u''] Hnil
                            iintro %mvs %hmvs
                            subst hmvs
                            ihave #Hvv_u := swap_val_valid_unit pc.env $$ []
                            · itrivial
                            isplitr; · ipureintro; exact ⟨rfl, hwide, hunit_wf⟩
                            isplitl [Hp0u'']; · iexact Hp0u''
                            isplitr; · iexact Hvv_u
                            iintro Hp0
                            isplitr; · ipureintro; rfl
                            iexact Hp0
                          · iexact Hp0u'
                        · isplitr; · iexact Hl0
                          iexact Hp0u
                      ihave #Hlocal0_7 :=
                        (swap_mk_localPlace (x := 0) (id := id0) (ba := ret_ptr.addr)
                          (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE)
                          (by rw [hfr_eq, hmfn_0, hunit_ty]) (hret_ptr_eq ▸ hloc0') :
                          _ ⊢ localPlace X86_64 fr7' 0 id0 ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE) $$ Hinfo0
                      ihave Hst7_done := hass7 $$ Hlocal0_7 [Hpts0_u]
                      · rw [← hstack0]; iexact Hpts0_u
                      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                        [Htok0 Htok1 Hpts1 Htok2 Hpts2 Hpts_px Hno_vx Hpts_py Hno_vy Hcaller_ret Hcont Hguard] Hst7_done
                      iintro %th7' ⟨%hth7', Hpts0⟩
                      iexists (callers ++ [caller_fr]), fr7', up
                      isplitr; · ipureintro; exact ⟨hth7', hfr_eq, hblk0, by simp [fr7']⟩
                      -- Final `LStmtsWP_nil` + `lcfg_return_live`
                      rw [LStmtsWP_nil]
                      let fr_end : StackFrame (BasicMem X86_64) :=
                        { fr7' with next_stmt := ↑(0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) + 1 }
                      rw [List.append_assoc]
                      simp only [List.cons_append, List.nil_append]
                      have hblk_e : fr_end.func.blocks.get fr_end.next_block = some mbb_ret := by
                        change callee_fr.func.blocks.get callee_fr.next_block = some mbb_ret
                        rw [hfr_eq, hstart]; exact hmbb_get
                      have heq_e : (fr_end.next_stmt == mbb_ret.statements.len) = true := by
                        change ((((↑(0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) + 1 : Int))) == (8 : Int)) = true
                        decide
                      have hpop_e : fr_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := hpop
                      have hret_e : fr_end.func.locals.get fr_end.func.ret = some MiniRust.unitTy := by
                        change callee_fr.func.locals.get callee_fr.func.ret = some MiniRust.unitTy
                        rw [hfr_eq, hstd'.ret_eq]; dsimp only [swapPolyFun]; rw [hmfn_0, hunit_ty]
                      have hloc_e : fr_end.locals.get fr_end.func.ret = some ret_ptr := by
                        change callee_fr.locals.get callee_fr.func.ret = some ret_ptr
                        rw [hfr_eq, hstd'.ret_eq]; exact hloc0'
                      obtain ⟨pref, suff, hent_e, hperm_ps⟩ := swap_perm_cons_extract hperm'
                      have hfr_entries : fr_end.locals.entries = pref ++ (fr_end.func.ret, ret_ptr) :: suff := by
                        change callee_fr.locals.entries = pref ++ (callee_fr.func.ret, ret_ptr) :: suff
                        rw [hfr_eq, hstd'.ret_eq]; exact hent_e
                      -- Pack `ℓx ↦mut[κ, γt, tv0Id] vy` and `ℓy ↦mut[κ, γt, tv0Id] vx` into `D`
                      have hown_pack : ∀ (ℓ' : Loan) (p' : MrPlace) (v' : LLBCVal) (mv' : MrValue),
                          v'.hasOuterLoan = false → v'.hasNoBot = true → v'.hasNoOuterUnsafeCell = true →
                          (I.resolvedTy.pointee.freeze = true ∨ v'.hasNoOuterAdt = true) →
                          (ℓ' ↦addr p') ∗
                            live_place_pts X86_64 pc.env p' (.own 1) mv' I.resolvedTy.ty ∗
                            I.concretizes v' mv' ∗
                            I.ownNoAddr γt v' ⊢@{IProp GF} (ℓ' ↦mut[κ, γt, tv0Id] v') := by
                        intro ℓ' p' v' mv' hno' hbot' huc' hadt'
                        iintro ⟨#Ha, Hpt, #Hc, Hno'⟩
                        have hres_tv0_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ tv0Id) false 64 = .ok rty_T :=
                          (TyApp.resolve?_ofPoly pc κ tv0Id false 64).trans hres_tv0
                        have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
                          rw [getPolyTy?_eq_of_eq hpoly]; rfl
                        have harg_0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (TyApp.base 0) := by
                          simp [hI]
                        have hne' : v' ≠ .bot := by intro h; subst h; cases hbot'
                        have hplace_eq : ownValPlace κ γt p' tv0Id v' = I.ownPlace γt p' v' := by
                          change (evalTyAppPreds κ (TyApp.ofPoly κ tv0Id)).ownPlace γt p' v' = _
                          dsimp only [TyApp.ofPoly] at hres_tv0_app ⊢
                          rw [evalTyAppPreds_poly_ownPlace_typeVar κ hres_tv0_app hrl_base htrs_clause hgp_tv0 harg_0 γt p' hne' hno',
                            evalTyAppPreds_base_ownPlace κ (I := I) (by simp [hI]) γt p' v']
                        have hsized : I.resolvedTy.pointee.layout.isSized = true := by
                          rw [hplay]; rfl
                        unfold loanMutTok
                        iexists p'
                        isplitr; · iexact Ha
                        rw [hplace_eq]
                        iapply (I.ownPlace_iff_ownVal γt p' v' hsized hno' hbot' huc' hadt').mpr
                        iexists mv'
                        isplitl [Hpt]; · iexact Hpt
                        isplitr; · iexact Hc
                        iexact Hno'
                      ihave Hmut_x := hown_pack ℓx px vy mvy hvy_no hvy_bot hvy_uc hvy_adt $$ [Hpts_px Hno_vy]
                      · isplitr; · iexact Haddr_x
                        isplitl [Hpts_px]; · iexact Hpts_px
                        isplitr; · iexact Hconc_vy
                        iexact Hno_vy
                      ihave Hmut_y := hown_pack ℓy py vx mvx hvx_no hvx_bot hvx_uc hvx_adt $$ [Hpts_py Hno_vx]
                      · isplitr; · iexact Haddr_y
                        isplitl [Hpts_py]; · iexact Hpts_py
                        isplitr; · iexact Hconc_vx
                        iexact Hno_vx
                      -- Convert `Hpts1`, `Hpts2` back into `live_local_slot_res`
                      have hslot1_ent : stackSlotTok X86_64 id1 .Stack arg1_ptr.addr sz1 al1 ∗
                          live_place_pts X86_64 pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) (.Ptr px.ptr) rty_ref.ty ⊢@{IProp GF}
                          live_local_slot_res X86_64 pc.env fr_end.func (⟨mkName 1⟩, arg1_ptr) := by
                        iintro ⟨Ht, Hp⟩
                        unfold live_local_slot_res
                        iexists id1, sz1, al1, rty_ref.ty
                        isplitr
                        · ipureintro; exact ⟨by change callee_fr.func.locals.get ⟨mkName 1⟩ = some rty_ref.ty; rw [hfr_eq, hmfn_1],
                            by rw [hfr_eq] at hfty1; rw [hmfn_1] at hfty1; cases hfty1; exact hlay1.1, hprov1⟩
                        isplitl [Ht]; · iexact Ht
                        iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Ptr px.ptr) rty_ref.ty) $$ Hp
                      have hslot2_ent : stackSlotTok X86_64 id2 .Stack arg2_ptr.addr sz2 al2 ∗
                          live_place_pts X86_64 pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) (.Ptr py.ptr) rty_ref.ty ⊢@{IProp GF}
                          live_local_slot_res X86_64 pc.env fr_end.func (⟨mkName 2⟩, arg2_ptr) := by
                        iintro ⟨Ht, Hp⟩
                        unfold live_local_slot_res
                        iexists id2, sz2, al2, rty_ref.ty
                        isplitr
                        · ipureintro; exact ⟨by change callee_fr.func.locals.get ⟨mkName 2⟩ = some rty_ref.ty; rw [hfr_eq, hmfn_2],
                            by rw [hfr_eq] at hfty2; rw [hmfn_2] at hfty2; cases hfty2; exact hlay2.1, hprov2⟩
                        isplitl [Ht]; · iexact Ht
                        iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Ptr py.ptr) rty_ref.ty) $$ Hp
                      ihave Hslot1 := hslot1_ent $$ [Htok1 Hpts1]
                      · isplitl [Htok1]; { iexact Htok1 }; rw [hstack1]; iexact Hpts1
                      ihave Hslot2 := hslot2_ent $$ [Htok2 Hpts2]
                      · isplitl [Htok2]; { iexact Htok2 }; rw [hstack2]; iexact Hpts2
                      ihave Hother :=
                        (listSep_perm (live_local_slot_res X86_64 pc.env fr_end.func) hperm_ps).mpr $$ [Hslot1 Hslot2]
                      · simp only [List.zip_cons_cons, List.zip_nil_right, listSep]
                        isplitl [Hslot1]; · iexact Hslot1
                        isplitl [Hslot2]; · iexact Hslot2
                        itrivial
                      let D : IProp GF := iprop((ℓx ↦mut[κ, γt, tv0Id] vy) ∗ (ℓy ↦mut[κ, γt, tv0Id] vx) ∗ PostGuard κ γt ℓx ℓy vx vy)
                      iapply (lcfg_return_live hwide κ γt γf TermPost tid _ caller_fr fr_end callers up mbb_ret nb ub
                        caller_ret_ptr ret_ptr MiniRust.unitTy (.Tuple []) pref suff D
                        hblk_e heq_e hterm_ret hpop_e hret_e hloc_e hfr_entries hunit_wf
                        (swap_iwp_checkValueDeref_unit TermPost tid pc.env D))
                      isplitl [Hmut_x Hmut_y Hguard]
                      · isplitl [Hmut_x]; · iexact Hmut_x
                        isplitl [Hmut_y]; · iexact Hmut_y
                        iexact Hguard
                      isplitl [Htok0]
                      · iexists id0, Size.ZERO, Align.ONE
                        isplitr; · ipureintro; exact ⟨hprov0, hunit_lay⟩
                        iexact Htok0
                      isplitl [Hpts0]; · rw [hstack0]; iexact Hpts0
                      isplitl [Hother]; · iexact Hother
                      isplitl [Hcaller_ret]; · iexact Hcaller_ret
                      iintro ⟨Hmx, Hmy, Hgrd⟩ Hpool Hcaller_ret_live
                      let caller_th' : Thread (BasicMem X86_64) :=
                        { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
                      iapply Hcont $$ [] [Hmx Hmy Hgrd] Hpool Hcaller_ret_live
                      · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
                      · unfold swapPolySpec PolyFnSpec.spec
                        dsimp only
                        simp only [hI]
                        iexists ℓx, ℓy, vx, vy
                        isplitr
                        · ipureintro; exact ⟨trivial, hvx_no, hvx_bot, hvx_uc, hvx_adt, hvy_no, hvy_bot, hvy_uc, hvy_adt⟩
                        isplitl [Hmx]; · iexact Hmx
                        isplitl [Hmy]; · iexact Hmy
                        iexact Hgrd

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_resolvePoly?_u32Id
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) :
    ∃ r_u32 : ResolvedTy,
      κ.resolvePoly? u32Id false 64 = .ok r_u32 ∧
      r_u32.ty = scU32Ty := by
  have hgp : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres : κ.resolvePoly? u32Id false 64 =
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv u32Id false 64 := rfl
  have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv u32Id false 64 =
      .ok {
        ty := scU32Ty,
        pointee := {
          layout := .Sized scU32Int.size ((Align.fromBytesConst 4).get (by decide)),
          inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
        },
        nominalKey := .int scU32Int
      } := by
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp]
    rfl
  exact ⟨_, hres.trans hr, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_u32_ty_wf
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) :
    scU32Ty.Wf X86_64 pc.env.prog := by
  obtain ⟨r, hr, hty⟩ := swap_resolvePoly?_u32Id hpoly κ
  rw [← hty]
  exact κ.resolvePoly?_ty_wf hr

omit [LLBCBaseGS GF] in
theorem swap_iwp_checkValueDeref_int
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (D : IProp GF) (n : Int) (it : IntType) :
    D ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Int n) (.Int it)).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HD

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem swap_unpack_refMutOpt_loan
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId)
    {I : SemTyInterp X86_64 GF pc} (hI : κ.tyArgs = [I])
    {ℓ : Loan} {v_in : LLBCVal} {mv : MrValue} {p : MrPlace}
    {r_opt rty_ref : ResolvedTy} {sz : Size} {al : Align}
    (hres_opt : κ.resolvePoly? optTv0Id false 64 = .ok r_opt)
    (hres_ref : κ.resolvePoly? refMutOptTv0Id false 64 = .ok rty_ref)
    (hlay_opt : r_opt.pointee.layout = .Sized sz al)
    (hno : v_in.hasOuterLoan = false) (hbot : v_in.hasNoBot = true) (huc : v_in.hasNoOuterUnsafeCell = true)
    (hadt : r_opt.pointee.freeze = true ∨ v_in.hasNoOuterAdt = true) :
    concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_in) mv ∗
      ownValNoAddr κ γt refMutOptTv0Id (.borrowMut ℓ v_in) ∗
      (ℓ ↦addr p) ⊢@{IProp GF}
      ∃ (mv_in : MrValue)
        (vmap : SpecMap Int Variant) (discTy : IntType) (disc : Discriminator),
        ⌜mv = .Ptr p.ptr ∧
          p.aligned = true ∧ p.ptr.metadata = none ∧
          r_opt.ty = .Enum vmap discTy disc sz al ∧
          vmap.entries.length = 2 ∧
          r_opt.ty.Wf X86_64 pc.env.prog ∧
          rty_ref.ty = .Ptr (.Ref .Mutable r_opt.pointee)⌝ ∗
        (ℓ ↦addr p) ∗
        live_place_pts X86_64 pc.env p (.own 1) mv_in r_opt.ty ∗
        concretizesPoly κ optTv0Id v_in mv_in ∗
        ownValNoAddr κ γt optTv0Id v_in := by
  obtain ⟨vmap, discTy, disc, size, align, hopt_ty, hlen, hopt_lay, hopt_wf⟩ :=
    resolvePoly?_opt_enum_inv hpoly hadts κ (Or.inl ⟨rfl, I, by simp [hI]⟩) hres_opt
  have hsz_eq : size = sz ∧ align = al := by
    rw [hlay_opt] at hopt_lay; cases hopt_lay; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hsz_eq
  have hgp_ref : getPolyTy? pc.bundle refMutOptTv0Id = .ok (.Ref .Mutable optTv0Id) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have href_ty : rty_ref.ty = .Ptr (.Ref .Mutable r_opt.pointee) := by
    obtain ⟨r_opt2, h64_ff, hcore⟩ :=
      resolvePoly?_swap_false_false hpoly 64 κ.monoEnv optTv0Id false true true r_opt hres_opt
    have h64' : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv optTv0Id true 64 false false = .ok r_opt2 :=
      resolvePoly?_allowPo_mono_gen 64 κ.monoEnv optTv0Id false false false r_opt2 h64_ff
    have hsr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv refMutOptTv0Id false 64 = .ok rty_ref := hres_ref
    unfold MiniRust.Poly.resolvePoly? at hsr
    rw [hgp_ref] at hsr
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hsr
    cases h63 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv optTv0Id true 63 false false with
    | error _ => rw [h63] at hsr; simp at hsr
    | ok r63 =>
      have h64 := hFuel.step (by omega) h63
      rw [h64'] at h64
      injection h64 with hr_eq
      subst r63
      rw [h63] at hsr
      dsimp only [Except.bind] at hsr
      rcases hcore with ⟨_, hpt_eq, _⟩
      rw [hpt_eq] at hsr
      have hpt_opt : r_opt.pointee =
          { layout := .Sized size align,
            inhabited := r_opt.pointee.inhabited,
            unsafe_cells := r_opt.pointee.unsafe_cells,
            freeze := r_opt.pointee.freeze,
            unpin := r_opt.pointee.unpin } := by
        cases h : r_opt.pointee
        rw [h] at hlay_opt; dsimp at hlay_opt; subst hlay_opt; rfl
      rw [hpt_opt] at hsr
      change Except.ok {
        ty := .Ptr (.Ref .Mutable {
          layout := .Sized size align,
          inhabited := r_opt.pointee.inhabited,
          unsafe_cells := r_opt.pointee.unsafe_cells,
          freeze := r_opt.pointee.freeze,
          unpin := r_opt.pointee.unpin }),
        pointee := {
          layout := .Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64),
          inhabited := r_opt.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
        },
        isCycleStub := r_opt2.isCycleStub,
        nominalKey := .ref .Mutable r_opt2.nominalKey } = Except.ok rty_ref at hsr
      injection hsr with hsr'
      rw [← hsr', hpt_opt]
  have hres_ref_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ refMutOptTv0Id) false 64 = .ok rty_ref :=
    (TyApp.resolve?_ofPoly pc κ refMutOptTv0Id false 64).trans hres_ref
  have hrl_base : TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map .base) true 64 =
      .ok [I.resolvedTy] := by
    simpa [hI] using resolveList?_ofPoly_base κ 64
  have htrs_clause :
      TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map .clause) =
        .ok (κ.traitArgs.map (·.resolvedRef)) :=
    resolveTraitArgs?_ofPoly_clause κ
  iintro ⟨Hconc, Hno, #Haddr⟩
  rw [ownValNoAddr_refMut κ hres_ref hgp_ref γt ℓ v_in]
  icases Hno with ⟨%p', #Haddr', Hplace⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr' with %hp_eq
  subst p'
  ihave Hplace'' := (ownValPlace_iff_ownVal hFuel hSemWf κ hres_opt (by rw [hlay_opt]; rfl)
    γt p v_in hno hbot huc hadt).mp $$ Hplace
  icases Hplace'' with ⟨%mv_in, Hpts, #Hconc_in, Hno_in⟩
  have hconc_rw : concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_in) mv =
      iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
        val_valid X86_64 pc.env (.Ptr p'.ptr) rty_ref.ty) := by
    unfold concretizesPoly TyApp.ofPoly
    rw [concretizesApp_poly]
    unfold concretizesPolyApp
    simp only [TyApp.polyWith, ↓reduceIte]
    dsimp only [TyApp.ofPoly] at hres_ref_app
    rw [hres_ref_app, hrl_base, htrs_clause, hgp_ref]
  have hconc_ent : concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_in) mv ⊢@{IProp GF}
      ∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
        val_valid X86_64 pc.env (.Ptr p'.ptr) rty_ref.ty := by
    rw [hconc_rw]
  ihave Hconc' := hconc_ent $$ Hconc
  icases Hconc' with ⟨%p'', %hmv, #Haddr'', Hvv⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Haddr Haddr'' with %hp_eq2
  subst p''
  have hmeta_ent : val_valid X86_64 pc.env (.Ptr p.ptr) rty_ref.ty ⊢@{IProp GF}
      ⌜p.ptr.metadata = none⌝ := by
    iintro Hvv'
    irevert Hvv'
    rw [href_ty]
    iintro Hvv'
    iunfold val_valid at Hvv'
    iunfold ptr_valid at Hvv'
    icases Hvv' with ⟨_, %hmk, _⟩
    ipureintro
    have hm_none : PtrType.metaKind (.Ref .Mutable r_opt.pointee) = .None := by
      simp [PtrType.metaKind, hlay_opt, LayoutStrategy.metaKind]
    rw [hm_none] at hmk
    cases hm : p.ptr.metadata <;> simp [hm] at hmk ⊢
  ihave %hmeta := hmeta_ent $$ Hvv
  have halign_ent : live_place_pts X86_64 pc.env p (.own 1) mv_in r_opt.ty ⊢@{IProp GF}
      ⌜p.aligned = true⌝ ∗ live_place_pts X86_64 pc.env p (.own 1) mv_in r_opt.ty := by
    iintro H
    iunfold live_place_pts at H
    iunfold live_place_pts_raw at H
    icases H with ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp_raw, #Hi, Hsl⟩, Hv⟩
    isplitr
    · ipureintro; exact hp_raw.1
    iunfold live_place_pts
    iunfold live_place_pts_raw
    iexists bs
    isplitr; · ipureintro; exact hdec
    isplitl [Hsl]
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr; · ipureintro; exact hp_raw
      isplitr; · iexact Hi
      iexact Hsl
    iexact Hv
  ihave ⟨%halign, Hpts'⟩ := halign_ent $$ Hpts
  iexists mv_in, vmap, discTy, disc
  isplitr
  · ipureintro; exact ⟨hmv, halign, hmeta, hopt_ty, hlen, hopt_wf, href_ty⟩
  isplitl []; · iexact Haddr
  isplitl [Hpts']; · iexact Hpts'
  isplitl []; · iexact Hconc_in
  iexact Hno_in

private theorem matchOpt_switch_target (d : Int) :
    let cmap := ([(0, 1), (1, 2)] : List (Int × Nat)).foldl
      (fun m kbid => (m.insert kbid.1 ⟨mkName kbid.2⟩).2) (SpecMap.empty : SpecMap Int BbName)
    (d = 1 → (cmap.get d).getD ⟨mkName 1⟩ = ⟨mkName 2⟩) ∧
    (d ≠ 1 → (cmap.get d).getD ⟨mkName 1⟩ = ⟨mkName 1⟩) := by
  dsimp only
  have hcmap : (([(0, 1), (1, 2)] : List (Int × Nat)).foldl
      (fun m kbid => (m.insert kbid.1 ⟨mkName kbid.2⟩).2) (SpecMap.empty : SpecMap Int BbName)).entries =
      [(0, ⟨mkName 1⟩), (1, ⟨mkName 2⟩)] := by decide
  unfold SpecMap.get
  rw [hcmap]
  dsimp only [List.find?]
  by_cases hd0 : d = 0 <;> by_cases hd1 : d = 1
  · exfalso; omega
  · subst hd0; decide
  · subst hd1; decide
  · have hcmp0 : (compare (0 : Int) d == .eq) = false := by
      simp only [compare, compareOfLessAndEq]
      split
      · rfl
      · split
        · omega
        · rfl
    have hcmp1 : (compare (1 : Int) d == .eq) = false := by
      simp only [compare, compareOfLessAndEq]
      split
      · rfl
      · split
        · omega
        · rfl
    simp only [hcmp0, hcmp1]
    exact ⟨fun h => absurd h hd1, fun _ => rfl⟩

private theorem matchOpt_finish_branch
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (hwide : Target.WidePtrWf X86_64)
    (PostGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (κ : InstCtx X86_64 GF pc sem) (tbl : MonoTables) (mfn : Function)
    (hvalid : swapValidInst κ)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv mfn)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr callee_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr arg1_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (id0 id1 : AllocId) (sz0 sz1 : Size) (al0 al1 : Align) (rty_ref_ty : MiniRust.Ty)
    (hfr_eq : callee_fr.func = mfn)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hperm : List.Perm callee_fr.locals.entries [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, arg1_ptr)])
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : arg1_ptr.provenance = some (id1, ()))
    (hlay0 : scU32Ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlay1 : rty_ref_ty.layout? X86_64 = some (.Sized sz1 al1))
    (hmfn_0 : mfn.locals.get ⟨mkName 0⟩ = some scU32Ty)
    (hmfn_1 : mfn.locals.get ⟨mkName 1⟩ = some rty_ref_ty)
    (hloc0 : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr)
    (hloc1 : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr)
    (ℓ : Loan) (v_opt : LLBCVal) (p_opt : MrPlace) (mv_opt : MrValue)
    (r_opt : ResolvedTy) (hres_opt : κ.resolvePoly? optTv0Id false 64 = .ok r_opt)
    (hsized_opt : r_opt.pointee.layout.isSized = true)
    (hopt_no : v_opt.hasOuterLoan = false) (hopt_bot : v_opt.hasNoBot = true)
    (hopt_uc : v_opt.hasNoOuterUnsafeCell = true)
    (hopt_adt : r_opt.pointee.freeze = true ∨ v_opt.hasNoOuterAdt = true)
    (d : Int) (data : MrValue) (hmv_var : mv_opt = .Variant d data)
    (bid : Nat) (k : Int) (hk_rep : scU32Int.canRepresent k = true)
    (hbid : bid = 1 ∧ k = 0 ∨ bid = 2 ∧ k = 1)
    (hk_link : (d = 1 → k = 1) ∧ (d ≠ 1 → k = 0)) :
    let fr_br := callee_fr.jumpToBlock ⟨mkName bid⟩
    (ℓ ↦addr p_opt) -∗
    concretizesPoly κ optTv0Id v_opt mv_opt -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 -∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) scU32Ty -∗
    stackSlotTok X86_64 id1 .Stack arg1_ptr.addr sz1 al1 -∗
    live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr p_opt.ptr) rty_ref_ty -∗
    live_place_pts X86_64 pc.env p_opt (.own 1) mv_opt r_opt.ty -∗
    ownValNoAddr κ γt optTv0Id v_opt -∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) scU32Ty -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ((matchOptionPolySpec pc sem PostGuard).spec κ hvalid).Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val scU32Ty -∗
      threadWP pc.env TermPost tid caller_th') -∗
    PostGuard κ γt ℓ v_opt -∗
    LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up } := by
  intro fr_br
  iintro #Haddr #Hconc Htok0 Hpts0_u Htok1 Hpts1 Hpts_opt Hno_opt Hcaller_ret Hcont Hguard
  have hu32_wf : scU32Ty.Wf X86_64 pc.env.prog := swap_u32_ty_wf hpoly κ
  obtain ⟨r_u32, hres_u32, hu32_ty⟩ := swap_resolvePoly?_u32Id hpoly κ
  have hres_ty_u32 : resolvePolyTy? X86_64 pc.bundle κ.monoEnv u32Id = .ok scU32Ty := by
    unfold resolvePolyTy?
    have hr : resolvePoly? X86_64 pc.bundle κ.monoEnv u32Id false 64 = .ok r_u32 := hres_u32
    simp only [hr, hu32_ty, Functor.map, Except.map]
  let pbb_br : PolyBasicBlock := {
    statements := [.Assign (.Local 0) (.Constant (.Int k scU32Int) u32Id)]
    terminator := .Return
    kind := .Regular
  }
  have hpbb_mem : (bid, pbb_br) ∈ matchOptPolyFun.blocks := by
    rcases hbid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [matchOptPolyFun, pbb_br]
  obtain ⟨mbb_br, hmbb_get, hbi_br⟩ := hstd.blocks_ok bid pbb_br hpbb_mem
  have hterm_ret : mbb_br.terminator = .Return := blockInst_return hbi_br
  have hstmts_rel := hbi_br.stmts_ok.to_listRel_of_no_local_nonEntry_validate (by simp [pbb_br])
  rcases mbb_br with ⟨mStmts, mTerm, mKind⟩
  dsimp only at hstmts_rel hterm_ret
  have hbb_get' : mfn.blocks.get (bbNameOfNat bid) = some ⟨mStmts, mTerm, mKind⟩ := by
    simpa [bbNameOfNat, mkName] using hmbb_get
  cases hstmts_rel with | cons hst0 hrel1 =>
  cases hrel1 with | nil =>
  cases hst0 with | assign _ _ _ _ hdest0 hsrc0 =>
  cases hdest0 with | «local» =>
  cases hsrc0 with
  | constantEnumInt _ _ _ _ _ _ _ _ _ hrt0 _ =>
    rw [hres_ty_u32] at hrt0; cases hrt0
  | constantUnitInt _ _ _ _ _ hrt0 =>
    rw [hres_ty_u32] at hrt0; cases hrt0
  | constant _ _ mTy0 mv0 hrt0 _hcond0 hci0 =>
    have hmTy0_eq : mTy0 = scU32Ty := by rw [hres_ty_u32] at hrt0; cases hrt0; rfl
    subst hmTy0_eq
    cases hci0 with | intPlain =>
  let mbb_concrete : BasicBlock := ⟨[.Assign (.Local ⟨mkName 0⟩) (.Constant (.Int k) scU32Ty)], mTerm, mKind⟩
  have hat_stmt : ThreadAtStmt mfn bid 0
      { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up } := by
    refine ⟨callers ++ [caller_fr], fr_br, up, rfl, ?_, rfl, rfl⟩
    change callee_fr.func = mfn; exact hfr_eq
  iapply (LStmtsWP_sound κ γt γf TermPost tid _ mfn bid mbb_concrete hbb_get'
    [.Assign (.Local ⟨mkName 0⟩) (.Constant (.Int k) scU32Ty)] 0 _
    (fun th => LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False)) th)
    (Nat.zero_le _) rfl hat_stmt (fun _ _ => @BIBase.Entails.rfl (IProp GF) _ _))
  unfold LStmtsWP
  inext
  icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz0 al0 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
    rcases ret_ptr with ⟨_, _⟩; dsimp only at hprov0; rw [hprov0]
  have hstack0 : { ptr := ret_ptr.widen none, aligned := true } = stackPlace id0 ret_ptr.addr := by
    rw [hret_ptr_eq]; rfl
  ihave #Hlocal0 :=
    (swap_mk_localPlace (x := 0) (id := id0) (ba := ret_ptr.addr) (ty := scU32Ty) (sz := sz0) (al := al0)
      (by change callee_fr.func.locals.get ⟨mkName 0⟩ = some scU32Ty; rw [hfr_eq, hmfn_0])
      (by change callee_fr.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) }
          rw [← hret_ptr_eq]; exact hloc0) :
      _ ⊢ localPlace X86_64 fr_br 0 id0 ret_ptr.addr scU32Ty sz0 al0) $$ Hinfo0
  have hcur_br : ({ stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem X86_64)).curFrame = .ret fr_br :=
    Thread.curFrame_append_singleton ..
  have hass0 :
      localPlace X86_64 fr_br 0 id0 ret_ptr.addr scU32Ty sz0 al0 -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) scU32Ty -∗
      LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up }
        (.Assign (.Local ⟨mkName 0⟩) (.Constant (.Int k) scU32Ty))
        (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Int k) scU32Ty)) := by
    iintro #Hl0 Hp0u
    iapply (lstmt_assign_uninit_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
      (F₁ := F) (F₂ := F) (F₃ := F)
      { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up }
      (.Local ⟨mkName 0⟩) (.Constant (.Int k) scU32Ty)
      (fun th' => iprop(⌜th' = { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up }⌝ ∗
        live_place_pts X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Int k) scU32Ty))
      (iprop(localPlace X86_64 fr_br 0 id0 ret_ptr.addr scU32Ty sz0 al0 ∗
        live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) scU32Ty)))
    · iintro ⟨#Hl0', Hp0u'⟩
      ihave Hd0 := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
        _ fr_br 0 id0 ret_ptr.addr scU32Ty sz0 al0 hcur_br $$ Hl0'
      iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp0u'] Hd0
      iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩
      subst pd0 tyd0
      ihave Hci := lval_const_int κ γt γf (threadWP pc.env TermPost) NoErrPost tid
        (E := ⊤) (F := F) { stack := (callers ++ [caller_fr]) ++ [fr_br], state := .Enabled, unwind_payloads := up }
        k scU32Ty $$ []
      · itrivial
      iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp0u'] Hci
      iintro %v %ty_src %⟨hv, hty⟩
      subst v ty_src
      isplitr; · ipureintro; exact ⟨rfl, hwide, hu32_wf⟩
      isplitl [Hp0u']; · iexact Hp0u'
      isplitr; · iunfold val_valid; dsimp only [scU32Ty]; ipureintro; exact hk_rep
      iintro Hp0
      isplitr; · ipureintro; rfl
      iexact Hp0
    · isplitr; · iexact Hl0
      iexact Hp0u
  ihave Hst0_done := hass0 $$ Hlocal0 [Hpts0_u]
  · rw [← hstack0]; iexact Hpts0_u
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [Htok0 Htok1 Hpts1 Hpts_opt Hno_opt Hcaller_ret Hcont Hguard] Hst0_done
  iintro %th_br ⟨%hth_br, Hpts0⟩
  iexists (callers ++ [caller_fr]), fr_br, up
  isplitr
  · ipureintro; refine ⟨hth_br, ?_, rfl, rfl⟩
    change callee_fr.func = mfn; exact hfr_eq
  rw [LStmtsWP_nil]
  let fr_end : StackFrame (BasicMem X86_64) := { fr_br with next_stmt := (0 : Int) + 1 }
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  have hblk_e : fr_end.func.blocks.get fr_end.next_block = some mbb_concrete := by
    change callee_fr.func.blocks.get (bbNameOfNat bid) = some mbb_concrete
    rw [hfr_eq]; exact hmbb_get
  have heq_e : (fr_end.next_stmt == mbb_concrete.statements.len) = true := by
    change (((0 : Int) + 1) == (1 : Int)) = true
    decide
  have hpop_e : fr_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := hpop
  have hret_e : fr_end.func.locals.get fr_end.func.ret = some scU32Ty := by
    change callee_fr.func.locals.get callee_fr.func.ret = some scU32Ty
    rw [hfr_eq, hstd.ret_eq]; dsimp only [matchOptPolyFun]; exact hmfn_0
  have hloc_e : fr_end.locals.get fr_end.func.ret = some ret_ptr := by
    change callee_fr.locals.get callee_fr.func.ret = some ret_ptr
    rw [hfr_eq, hstd.ret_eq]; dsimp only [matchOptPolyFun]; exact hloc0
  have hnodup : (([(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, arg1_ptr)] :
      List (LocalName × ThinPointer (BasicProvenance Unit))).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil]
    decide
  obtain ⟨pref, suff, hent_e, hperm_ps⟩ := swap_perm_cons_extract hperm
  have hfr_entries : fr_end.locals.entries = pref ++ (fr_end.func.ret, ret_ptr) :: suff := by
    change callee_fr.locals.entries = pref ++ (callee_fr.func.ret, ret_ptr) :: suff
    rw [hfr_eq, hstd.ret_eq]; exact hent_e
  have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (id1, ()) } := by
    rcases arg1_ptr with ⟨_, _⟩; dsimp only at hprov1; rw [hprov1]
  have hstack1 : { ptr := arg1_ptr.widen none, aligned := true } = stackPlace id1 arg1_ptr.addr := by
    rw [harg1_ptr_eq]; rfl
  have hslot1_ent : stackSlotTok X86_64 id1 .Stack arg1_ptr.addr sz1 al1 ∗
      live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr p_opt.ptr) rty_ref_ty ⊢@{IProp GF}
      live_local_slot_res X86_64 pc.env fr_end.func (⟨mkName 1⟩, arg1_ptr) := by
    iintro ⟨Ht, Hp⟩
    unfold live_local_slot_res
    iexists id1, sz1, al1, rty_ref_ty
    isplitr
    · ipureintro; exact ⟨by change callee_fr.func.locals.get ⟨mkName 1⟩ = some rty_ref_ty; rw [hfr_eq, hmfn_1],
        hlay1, hprov1⟩
    isplitl [Ht]; · iexact Ht
    rw [← hstack1]
    iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Ptr p_opt.ptr) rty_ref_ty) $$ Hp
  ihave Hslot1 := hslot1_ent $$ [Htok1 Hpts1]
  · isplitl [Htok1]; { iexact Htok1 }; iexact Hpts1
  ihave Hother :=
    (listSep_perm (live_local_slot_res X86_64 pc.env fr_end.func) hperm_ps).mpr $$ [Hslot1]
  · simp only [listSep]
    isplitl [Hslot1]; · iexact Hslot1
    itrivial
  have hmut_pack : (ℓ ↦addr p_opt) ∗
      live_place_pts X86_64 pc.env p_opt (.own 1) mv_opt r_opt.ty ∗
      concretizesPoly κ optTv0Id v_opt mv_opt ∗
      ownValNoAddr κ γt optTv0Id v_opt ⊢@{IProp GF} (ℓ ↦mut[κ, γt, optTv0Id] v_opt) := by
    iintro ⟨#Ha, Hpt, #Hc, Hno⟩
    unfold loanMutTok
    iexists p_opt
    isplitr; · iexact Ha
    iapply (ownValPlace_iff_ownVal hFuel hSemWf κ hres_opt hsized_opt γt p_opt v_opt hopt_no hopt_bot hopt_uc hopt_adt).mpr
    iexists mv_opt
    isplitl [Hpt]; · iexact Hpt
    isplitr; · iexact Hc
    iexact Hno
  ihave Hmut_opt := hmut_pack $$ [Hpts_opt Hno_opt]
  · isplitr; · iexact Haddr
    isplitl [Hpts_opt]; · iexact Hpts_opt
    isplitr; · iexact Hconc
    iexact Hno_opt
  let D : IProp GF := iprop((ℓ ↦mut[κ, γt, optTv0Id] v_opt) ∗ PostGuard κ γt ℓ v_opt)
  iapply (lcfg_return_live hwide κ γt γf TermPost tid _ caller_fr fr_end callers up mbb_concrete nb ub
    caller_ret_ptr ret_ptr scU32Ty (.Int k) pref suff D
    hblk_e heq_e hterm_ret hpop_e hret_e hloc_e hfr_entries hu32_wf
    (swap_iwp_checkValueDeref_int TermPost tid pc.env D k scU32Int))
  isplitl [Hmut_opt Hguard]
  · isplitl [Hmut_opt]; · iexact Hmut_opt
    iexact Hguard
  isplitl [Htok0]
  · iexists id0, sz0, al0
    isplitr; · ipureintro; exact ⟨hprov0, hlay0⟩
    iexact Htok0
  isplitl [Hpts0]; · rw [hstack0]; iexact Hpts0
  isplitl [Hother]; · iexact Hother
  isplitl [Hcaller_ret]; · iexact Hcaller_ret
  iintro ⟨Hmo, Hgrd⟩ Hpool Hcaller_ret_live
  let caller_th' : Thread (BasicMem X86_64) :=
    { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  iapply Hcont $$ [] [Hmo Hgrd] Hpool Hcaller_ret_live
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · unfold matchOptionPolySpec PolyFnSpec.spec
    dsimp only
    iexists k, d, data, ℓ, v_opt
    isplitr; · ipureintro; exact ⟨rfl, hk_rep, hk_link.1, hk_link.2⟩
    isplitr; · rw [← hmv_var]; iexact Hconc
    isplitl [Hmo]; · iexact Hmo
    iexact Hgrd

/-- **Generic `match_option<T>` Verified ONCE for ALL `T` & ALL `LayoutOracle`s**:
    Verifies `matchOptPolyFun` once and for all against `matchOptionPolySpec`,
    parametric over arbitrary oracle-chosen enum layouts (including niche optimizations
    and arbitrary taggers/discriminants). -/
theorem matchOptionPolySpec_verified (TermPost : TerminationInfo → IProp GF)
    (PostGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx X86_64 GF pc sem) (tbl : MonoTables) (mfn : Function)
    (hvalid : swapValidInst κ)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv mfn) :
    ⌜pc.bundle.polyTypes = swapShowcaseBundle.polyTypes ∧
      pc.bundle.adts = swapShowcaseBundle.adts ∧
      Target.WidePtrWf X86_64⌝ ⊢@{IProp GF}
      lfn_spec pc TermPost mfn ((matchOptionPolySpec pc sem PostGuard).spec κ hvalid) := by
  iapply (lfn_spec_of_StandardFunInst κ TermPost tbl matchOptPolyFun mfn _
    iprop(⌜pc.bundle.polyTypes = swapShowcaseBundle.polyTypes ∧
      pc.bundle.adts = swapShowcaseBundle.adts ∧
      Target.WidePtrWf X86_64⌝) hstd)
  iintro %γt %γf %F %tid %callers %caller_fr %callee_fr %nb %ub %caller_ret_ptr %ret_ptr
    %arg_ptrs %args %callee_ret_ty %st %up
    %⟨hst, hret_ty, hfr_eq, hpop, hstart, hstmt0, _, hperm, hargs_len, hptrs_len, _hsorted⟩
    %⟨hpoly, hadts, hwide⟩ Hpre Hret_pts Hargs_pts Hcaller_ret Hcont
  subst st
  cases args with
  | nil =>
    iunfold matchOptionPolySpec at Hpre; icases Hpre with %hf; cases hf
  | cons a1 args1 =>
    rcases a1 with ⟨mv1, ty1⟩
    cases args1 with
    | cons _ _ =>
      iunfold matchOptionPolySpec at Hpre; icases Hpre with %hf; cases hf
    | nil =>
      cases hI : κ.tyArgs with
      | nil =>
        have hfalse : ((matchOptionPolySpec pc sem PostGuard).spec κ hvalid).Pre γt [(mv1, ty1)] =
            iprop(⌜False⌝) := by unfold matchOptionPolySpec; simp only [hI]
        irevert Hpre; rw [hfalse]; iintro %hf; cases hf
      | cons I rest =>
        cases rest with
        | cons _ _ =>
          have hfalse : ((matchOptionPolySpec pc sem PostGuard).spec κ hvalid).Pre γt [(mv1, ty1)] =
              iprop(⌜False⌝) := by unfold matchOptionPolySpec; simp only [hI]
          irevert Hpre; rw [hfalse]; iintro %hf; cases hf
        | nil =>
          have hpre_rw : ((matchOptionPolySpec pc sem PostGuard).spec κ hvalid).Pre γt [(mv1, ty1)] =
              iprop(∃ (ℓ : Loan) (v_opt : LLBCVal) (p_opt : MrPlace) (sz : Size) (al : Align)
                (r_opt : ResolvedTy),
                ⌜κ.resolvePoly? optTv0Id false 64 = .ok r_opt ∧
                  r_opt.pointee.layout = .Sized sz al ∧
                  SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true ∧
                  SpecInt.inBounds p_opt.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
                  SpecInt.inBounds (p_opt.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
                  v_opt.hasOuterLoan = false ∧ v_opt.hasNoBot = true ∧ v_opt.hasNoOuterUnsafeCell = true ∧
                  (r_opt.pointee.freeze = true ∨ v_opt.hasNoOuterAdt = true)⌝ ∗
                concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_opt) mv1 ∗
                ownValNoAddr κ γt refMutOptTv0Id (.borrowMut ℓ v_opt) ∗
                (ℓ ↦addr p_opt) ∗ live_place_inbounds X86_64 p_opt sz ∗
                PostGuard κ γt ℓ v_opt) := by
            unfold matchOptionPolySpec; simp only [hI]
          irevert Hpre
          rw [hpre_rw]
          iintro ⟨%ℓ, %v_opt, %p_opt, %sz, %al, %r_opt,
            %⟨hres_opt, hplay_opt, hinb_sz, hinb_b, hinb_e, hopt_no, hopt_bot, hopt_uc, hopt_adt⟩,
            #Hconc1, Hno1, #Haddr, #Hinb_opt, Hguard⟩
          cases arg_ptrs with
          | nil => simp at hptrs_len
          | cons arg1_ptr pt1 =>
            cases pt1 with
            | cons _ _ => simp at hptrs_len
            | nil =>
              obtain ⟨r0, hres_0, hmfn_0⟩ := hstd.locals_ok 0 u32Id (by simp [matchOptPolyFun])
              obtain ⟨r1, hres_1, hmfn_1⟩ := hstd.locals_ok 1 refMutOptTv0Id (by simp [matchOptPolyFun])
              obtain ⟨r_u32, hres_u32, hu32_ty⟩ := swap_resolvePoly?_u32Id hpoly κ
              have hr0_eq : r0 = r_u32 := by
                have hres_u32' : resolvePoly? X86_64 pc.bundle κ.monoEnv u32Id false 64 = .ok r_u32 := hres_u32
                rw [hres_u32'] at hres_0; cases hres_0; rfl
              rw [hr0_eq, hu32_ty] at hmfn_0
              have hres_ref : κ.resolvePoly? refMutOptTv0Id false 64 = .ok r1 := hres_1
              ihave Hopt := swap_unpack_refMutOpt_loan hpoly hadts hFuel hSemWf κ γt hI hres_opt hres_ref
                hplay_opt hopt_no hopt_bot hopt_uc hopt_adt $$ [Hno1]
              · isplitr; · iexact Hconc1
                isplitl [Hno1]; · iexact Hno1
                iexact Haddr
              icases Hopt with ⟨%mv_opt, %vmap, %discTy, %disc,
                %⟨hmv1, _halign, hmeta, hopt_ty, _hlen, hopt_wf, href_ty⟩,
                _, Hpts_opt, #Hconc_opt, Hno_opt⟩
              subst hmv1
              have hcal_ret : callee_ret_ty = scU32Ty := by
                dsimp only [matchOptPolyFun] at hret_ty
                rw [hmfn_0] at hret_ty; cases hret_ty; rfl
              subst hcal_ret
              have hu32_wf : scU32Ty.Wf X86_64 pc.env.prog := swap_u32_ty_wf hpoly κ
              have href_wf : r1.ty.Wf X86_64 pc.env.prog := κ.resolvePoly?_ty_wf hres_ref
              have hopt_lay : r_opt.ty.layout? X86_64 = some (.Sized sz al) := by
                rw [hopt_ty]; rfl
              iunfold live_frame_ret_pts at Hret_pts
              icases Hret_pts with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _hpos0, _hal0, hlay0, _hinb0⟩, Htok0, Hpts0_uninit⟩
              irevert Hargs_pts
              simp only [live_frame_args_pts, matchOptPolyFun, List.map_cons, List.map_nil,
                List.zip_cons_cons, List.zip_nil_right, listSep]
              iintro ⟨Harg1, _⟩
              iunfold live_frame_arg_pts at Harg1
              icases Harg1 with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, hcompat1, hprov1, _, _, hlay1, _hinb1⟩, Htok1, Hpts1_raw⟩
              have hcty1_eq : cty1 = r1.ty := by
                rw [hfr_eq] at hfty1; rw [hmfn_1] at hfty1; cases hfty1; rfl
              subst hcty1_eq
              have hgp_ref : getPolyTy? pc.bundle refMutOptTv0Id = .ok (.Ref .Mutable optTv0Id) := by
                rw [getPolyTy?_eq_of_eq hpoly]; rfl
              have hres_ref_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ refMutOptTv0Id) false 64 = .ok r1 :=
                (TyApp.resolve?_ofPoly pc κ refMutOptTv0Id false 64).trans hres_ref
              have hrl_base : TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map .base) true 64 =
                  .ok [I.resolvedTy] := by
                simpa [hI] using resolveList?_ofPoly_base κ 64
              have htrs_clause :
                  TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map .clause) =
                    .ok (κ.traitArgs.map (·.resolvedRef)) :=
                resolveTraitArgs?_ofPoly_clause κ
              have hvv1_ent : concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_opt) (.Ptr p_opt.ptr) ∗ (ℓ ↦addr p_opt) ⊢@{IProp GF}
                  val_valid X86_64 pc.env (.Ptr p_opt.ptr) r1.ty := by
                iintro ⟨Hc, #Ha⟩
                have hconc_rw : concretizesPoly κ refMutOptTv0Id (.borrowMut ℓ v_opt) (.Ptr p_opt.ptr) =
                    iprop(∃ p0 : MrPlace, ⌜(.Ptr p_opt.ptr : MrValue) = .Ptr p0.ptr⌝ ∗ (ℓ ↦addr p0) ∗
                      val_valid X86_64 pc.env (.Ptr p0.ptr) r1.ty) := by
                  unfold concretizesPoly TyApp.ofPoly
                  rw [concretizesApp_poly]
                  unfold concretizesPolyApp
                  simp only [TyApp.polyWith, ↓reduceIte]
                  dsimp only [TyApp.ofPoly] at hres_ref_app
                  rw [hres_ref_app, hrl_base, htrs_clause, hgp_ref]
                rw [hconc_rw]
                icases Hc with ⟨%p0, _, #Ha', Hvv⟩
                icases (loanAddrTok_agree_wand (GF := GF)) $$ Ha Ha' with %hp_eq
                subst p0; iexact Hvv
              ihave Hvv1 := hvv1_ent $$ [Hconc1 Haddr]
              · isplitr; · iexact Hconc1
                iexact Haddr
              have href_meta_none : r_opt.pointee.layout.metaKind = .None := by rw [hplay_opt]; rfl
              have hcast1 : live_place_pts X86_64 pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) (.Ptr p_opt.ptr) ty1 ∗
                  val_valid X86_64 pc.env (.Ptr p_opt.ptr) r1.ty ⊢@{IProp GF}
                  live_place_pts X86_64 pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) (.Ptr p_opt.ptr) r1.ty := by
                rw [href_ty]
                exact swap_live_place_pts_cast_ptr_abi pc.env _ p_opt.ptr ty1 r_opt.pointee
                  href_meta_none (by rw [← href_ty]; exact hcompat1)
              ihave Hpts1 := hcast1 $$ [Hpts1_raw Hvv1]
              · isplitl [Hpts1_raw]; · iexact Hpts1_raw
                iexact Hvv1
              icases stackSlotTok_extract_info id1 .Stack arg1_ptr.addr sz1 al1 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
              have hnodup : ((((⟨mkName 0⟩, ret_ptr) :: [⟨mkName 1⟩].zip [arg1_ptr]) :
                  List (LocalName × ThinPointer (BasicProvenance Unit))).map Prod.fst).Nodup := by
                simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
                decide
              have hperm' : List.Perm callee_fr.locals.entries [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, arg1_ptr)] := by
                simpa [matchOptPolyFun] using hperm
              have hloc0' : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr :=
                swap_specMap_get_of_perm_nodup hperm' hnodup (List.mem_cons_self ..)
              have hloc1' : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr :=
                swap_specMap_get_of_perm_nodup hperm' hnodup (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (id1, ()) } := by
                rcases arg1_ptr with ⟨_, _⟩; dsimp only at hprov1; rw [hprov1]
              have hstack1 : { ptr := arg1_ptr.widen none, aligned := true } = stackPlace id1 arg1_ptr.addr := by
                rw [harg1_ptr_eq]; rfl
              ihave #Hlocal1 := swap_mk_localPlace (x := 1) (id := id1) (ba := arg1_ptr.addr)
                (ty := r1.ty) (sz := sz1) (al := al1) (by rw [hfr_eq, hmfn_1]) (harg1_ptr_eq ▸ hloc1') $$ Hinfo1
              -- Execute Block 0 terminator: `.Switch (.GetDiscriminant (.Deref (.Load (.Local 1)) optTv0Id)) [(0, 1), (1, 2)] 1`
              let pbb0 : PolyBasicBlock := {
                statements := []
                terminator := .Switch (.GetDiscriminant (.Deref (.Load (.Local 1)) optTv0Id)) [(0, 1), (1, 2)] 1
                kind := .Regular
              }
              obtain ⟨mbb0, hmbb0_get, hbi0⟩ := hstd.blocks_ok 0 pbb0 (by simp [matchOptPolyFun, pbb0])
              have hstmts0_rel := hbi0.stmts_ok
              have hterm0 := hbi0.term_ok
              rcases mbb0 with ⟨mStmts0, mTerm0, mKind0⟩
              dsimp only at hstmts0_rel hterm0
              have hstmts0 : mStmts0 = [] := by cases hstmts0_rel; rfl
              subst hstmts0
              cases hterm0 with | switch _ _ _ mVal0 cmap hval0 hcmap =>
              cases hval0 with | getDiscriminant _ _ mPlace0 hpi0 _ =>
              cases hpi0 with | deref _ _ _ mTy0 hop0 hrt0 =>
              cases hop0 with | load _ _ hloc_op0 =>
              cases hloc_op0 with | «local» =>
              have hres_ty_opt : resolvePolyTy? X86_64 pc.bundle κ.monoEnv optTv0Id = .ok r_opt.ty := by
                unfold resolvePolyTy?
                have hr : resolvePoly? X86_64 pc.bundle κ.monoEnv optTv0Id false 64 = .ok r_opt := hres_opt
                simp only [hr, Functor.map, Except.map]
              have hmTy0_eq : mTy0 = r_opt.ty := by rw [hres_ty_opt] at hrt0; cases hrt0; rfl
              subst hmTy0_eq
              have hvalid' : (matchOptionPolySpec pc sem PostGuard).validInst κ := hvalid
              let mbb0_c : BasicBlock := {
                statements := []
                terminator := .Switch (.GetDiscriminant (.Deref (.Load (.Local ⟨mkName 1⟩)) r_opt.ty)) cmap ⟨mkName 1⟩
                kind := mKind0
              }
              have hblk0 : callee_fr.func.blocks.get callee_fr.next_block = some mbb0_c := by
                rw [hfr_eq, hstart]; exact hmbb0_get
              have heq0 : (callee_fr.next_stmt == mbb0_c.statements.len) = true := by
                rw [hstmt0]; rfl
              have hterm0_eq : mbb0_c.terminator =
                  .Switch (.GetDiscriminant (.Deref (.Load (.Local ⟨mkName 1⟩)) r_opt.ty)) cmap ⟨mkName 1⟩ := rfl
              let P0 : IProp GF := iprop((ℓ ↦addr p_opt) ∗ live_place_inbounds X86_64 p_opt sz ∗
                concretizesPoly κ optTv0Id v_opt mv_opt ∗
                localPlace X86_64 callee_fr 1 id1 arg1_ptr.addr r1.ty sz1 al1 ∗
                stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
                live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) scU32Ty ∗
                stackSlotTok X86_64 id1 .Stack arg1_ptr.addr sz1 al1 ∗
                live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr p_opt.ptr) r1.ty ∗
                live_place_pts X86_64 pc.env p_opt (.own 1) mv_opt r_opt.ty ∗
                ownValNoAddr κ γt optTv0Id v_opt ∗
                live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) scU32Ty ∗
                (∀ ret_val caller_th',
                  ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
                    Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
                  ((matchOptionPolySpec pc sem PostGuard).spec κ hvalid').Post γt ret_val -∗
                  NaPool γt F -∗
                  live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val scU32Ty -∗
                  threadWP pc.env TermPost tid caller_th') ∗
                PostGuard κ γt ℓ v_opt)
              irevert Hcont
              unfold matchOptionPolySpec PolyFnSpec.spec
              dsimp only
              iintro Hcont
              have hstk_sw : ({ stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } :
                  Thread (BasicMem X86_64)) =
                { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } := by
                simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [hstk_sw]
              iapply (lcfg_switch_enum_live κ γt γf TermPost tid (fun _ _ => iprop(False))
                (callers ++ [caller_fr]) callee_fr up mbb0_c (.Deref (.Load (.Local ⟨mkName 1⟩)) r_opt.ty) cmap ⟨mkName 1⟩
                hblk0 heq0 hterm0_eq P0)
              · iintro ⟨#Haddr', #Hinb_opt', #Hconc', #Hloc1',
                  Htok0', Hpts0_u', Htok1', Hpts1', Hpts_opt', Hno_opt', Hcaller_ret', Hcont', Hguard'⟩
                have hcur0 : ({ stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } :
                    Thread (BasicMem X86_64)).curFrame = .ret callee_fr :=
                  Thread.curFrame_append_singleton ..
                irevert Hpts_opt'
                rw [hopt_ty]
                iintro Hpts_opt'
                icases live_place_pts_extract_enum_variant pc.env p_opt (.own 1) mv_opt vmap discTy disc sz al $$
                  Hpts_opt' with ⟨%d, %data, %hmv_var, Hpts_var⟩
                irevert Hpts_var
                rw [← hopt_ty]
                iintro Hpts_var'
                have hder0 : localPlace X86_64 callee_fr 1 id1 arg1_ptr.addr r1.ty sz1 al1 -∗
                    live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr p_opt.ptr) r1.ty -∗
                    live_place_pts X86_64 pc.env p_opt (.own 1) (.Variant d data) r_opt.ty -∗
                    live_place_inbounds X86_64 p_opt sz -∗
                    LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
                      { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
                      (.Deref (.Load (.Local ⟨mkName 1⟩)) r_opt.ty)
                      (fun p mty => iprop(⌜p = p_opt ∧ mty = r_opt.ty⌝ ∗
                        live_place_pts X86_64 pc.env (stackPlace id1 arg1_ptr.addr) (.own 1) (.Ptr p_opt.ptr) r1.ty ∗
                        live_place_pts X86_64 pc.env p_opt (.own 1) (.Variant d data) r_opt.ty)) := by
                  rw [href_ty]
                  exact swap_deref_local_live κ γt γf TermPost tid
                    { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
                    callee_fr 1 id1 arg1_ptr.addr r_opt.pointee sz1 al1 p_opt (.Variant d data) r_opt.ty sz al
                    hcur0 (by rw [← href_ty]; exact href_wf) hopt_lay hplay_opt hmeta
                ihave Hdr := hder0 $$ Hloc1' Hpts1' Hpts_var' Hinb_opt'
                iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                  [Htok0' Hpts0_u' Htok1' Hno_opt' Hcaller_ret' Hcont' Hguard'] Hdr
                iintro %p %ty ⟨%⟨hp, hty⟩, Hpts1'', Hpts_var''⟩
                subst p ty
                let target_bb := (cmap.get d).getD ⟨mkName 1⟩
                let th2 : Thread (BasicMem X86_64) :=
                  { stack := (callers ++ [caller_fr]) ++ [callee_fr.jumpToBlock target_bb],
                    state := .Enabled, unwind_payloads := up }
                iexists vmap, discTy, disc, sz, al, (.own 1), d, data, th2
                isplitr
                · ipureintro
                  refine ⟨hopt_ty, hopt_wf, hinb_sz, hinb_b, hinb_e,
                    Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up target_bb, rfl⟩
                isplitl [Hpts_var'']; · iexact Hpts_var''
                isplitr; · iexact Hinb_opt'
                iintro Hpts_var'''
                irevert Hpts_var'''
                rw [← hmv_var]
                iintro Hpts_opt_back
                have hsw := matchOpt_switch_target d
                rw [← hcmap] at hsw
                by_cases hd1 : d = 1
                · have hbb := hsw.1 hd1
                  let th2_2 : Thread (BasicMem X86_64) :=
                    { stack := (callers ++ [caller_fr]) ++ [callee_fr.jumpToBlock ⟨mkName 2⟩],
                      state := .Enabled, unwind_payloads := up }
                  have hth2_eq : th2 = th2_2 := by simp [th2, th2_2, target_bb, hbb]
                  rw [hth2_eq]
                  iapply (matchOpt_finish_branch hpoly hFuel hSemWf hwide PostGuard κ tbl mfn hvalid' hstd
                    γt γf TermPost F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg1_ptr up
                    id0 id1 sz0 sz1 al0 al1 r1.ty hfr_eq hpop hperm' hprov0 hprov1 hlay0 hlay1
                    hmfn_0 hmfn_1 hloc0' hloc1' ℓ v_opt p_opt mv_opt r_opt hres_opt (by rw [hplay_opt]; rfl)
                    hopt_no hopt_bot hopt_uc hopt_adt d data hmv_var 2 1 (by decide) (Or.inr ⟨rfl, rfl⟩)
                    ⟨fun _ => rfl, fun hne => absurd hd1 hne⟩) $$
                    Haddr' Hconc' Htok0' Hpts0_u' Htok1' Hpts1'' Hpts_opt_back Hno_opt' Hcaller_ret' Hcont' Hguard'
                · have hbb := hsw.2 hd1
                  let th2_1 : Thread (BasicMem X86_64) :=
                    { stack := (callers ++ [caller_fr]) ++ [callee_fr.jumpToBlock ⟨mkName 1⟩],
                      state := .Enabled, unwind_payloads := up }
                  have hth2_eq : th2 = th2_1 := by simp [th2, th2_1, target_bb, hbb]
                  rw [hth2_eq]
                  iapply (matchOpt_finish_branch hpoly hFuel hSemWf hwide PostGuard κ tbl mfn hvalid' hstd
                    γt γf TermPost F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg1_ptr up
                    id0 id1 sz0 sz1 al0 al1 r1.ty hfr_eq hpop hperm' hprov0 hprov1 hlay0 hlay1
                    hmfn_0 hmfn_1 hloc0' hloc1' ℓ v_opt p_opt mv_opt r_opt hres_opt (by rw [hplay_opt]; rfl)
                    hopt_no hopt_bot hopt_uc hopt_adt d data hmv_var 1 0 (by decide) (Or.inl ⟨rfl, rfl⟩)
                    ⟨fun heq => absurd heq hd1, fun _ => rfl⟩) $$
                    Haddr' Hconc' Htok0' Hpts0_u' Htok1' Hpts1'' Hpts_opt_back Hno_opt' Hcaller_ret' Hcont' Hguard'
              · inext
                isplitr; · iexact Haddr
                isplitr; · iexact Hinb_opt
                isplitr; · iexact Hconc_opt
                isplitr; · iexact Hlocal1
                isplitl [Htok0]; · iexact Htok0
                isplitl [Hpts0_uninit]; · iexact Hpts0_uninit
                isplitl [Htok1]; · iexact Htok1
                isplitl [Hpts1]; · rw [hstack1]; iexact Hpts1
                isplitl [Hpts_opt]; · iexact Hpts_opt
                isplitl [Hno_opt]; · iexact Hno_opt
                isplitl [Hcaller_ret]; · iexact Hcaller_ret
                isplitl [Hcont]; · unfold matchOptionPolySpec PolyFnSpec.spec; dsimp only; iexact Hcont
                iexact Hguard

/-- **Combined Polymorphic Specification Table Verified by Mutual Löb (`LAllPolyAndUnsafeSpecs_loeb_split`)**:
    Verifies both `swap<T>` (for ANY `SemTyInterp` with `I.resolvedTy.ty.hasNoSafePtrs = true`) and
    `match_option<T>` (for ANY `SemTyInterp`) once and for all for ANY `LayoutOracle`! -/
theorem swapShowcasePolySpecs_verified (TermPost : TerminationInfo → IProp GF)
    (SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables)
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (hinst_swap : ∀ (κ : InstCtx X86_64 GF pc sem) (fnName : FnName) (func : Function),
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc sem) (fnName : FnName) (func : Function),
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func) :
    ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem tbl TermPost
        (swapShowcasePolySpecs pc sem SwapGuard OptGuard) (fun _ => none) := by
  iapply (LAllPolyAndUnsafeSpecs_loeb_split pc sem tbl TermPost
    (swapShowcasePolySpecs pc sem SwapGuard OptGuard) (fun _ => none))
  imodintro
  iintro _
  isplit
  · iintro %funId %pspec %κ %hval %fnName %func %⟨hps, hkey, hfn⟩
    match funId with
    | 0 =>
      simp only [swapShowcasePolySpecs, Option.some.injEq] at hps
      subst hps
      have hstd := hinst_swap κ fnName func hkey hfn
      ihave Hspec := swapPolySpec_verified TermPost SwapGuard κ tbl func hval hstd $$ []
      · ipureintro; exact ⟨hpoly, hwide⟩
      iunfold lfn_spec at Hspec
      iexact Hspec
    | 1 =>
      simp only [swapShowcasePolySpecs, Option.some.injEq] at hps
      subst hps
      have hstd := hinst_opt κ fnName func hkey hfn
      ihave Hspec := matchOptionPolySpec_verified TermPost OptGuard hFuel hSemWf κ tbl func hval hstd $$ []
      · ipureintro; exact ⟨hpoly, hadts, hwide⟩
      iunfold lfn_spec at Hspec
      iexact Hspec
    | n + 2 =>
      simp [swapShowcasePolySpecs] at hps
  · iintro %fnName %func %s %⟨_, hnone⟩
    cases hnone

/-- **Zero-Reverification Instantiation Helper**:
    Instantiates the ALREADY-verified `swapPolySpec` at any concrete `targId ∈ {(), u32, Pair}`
    using `CallWP.buildCalleeInstCtx` + `LAllPolyAndUnsafeSpecs_lookup_poly`, transporting `ownValPlace`
    to the caller's type via `buildCalleeInstCtx_ownValPlace_transport_noTraits`. -/
theorem swap_inst_at_shareable_ty
    (TermPost : TerminationInfo → IProp GF)
    (SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables) (unsafeSpecs : FnName → Option (LFnSpec GF))
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx X86_64 GF pc sem)
    (targId : PolyTyId) (r_targ : ResolvedTy)
    (hres : κ_caller.resolvePoly? targId false 64 = .ok r_targ)
    (hsh : ShareablePoly κ_caller targId)
    (hnoAlias : TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller targId) 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (fnName : FnName) (func : Function)
    (hresList : [targId].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [r_targ])
    (hkey : tbl.fnOfKey { funId := swapFunId, env := { tyArgs := [r_targ], constArgs := [], traitArgs := [] } } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    let hshList : ∀ pty ∈ [targId], ShareablePoly κ_caller pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsh
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [targId] [r_targ] hresList hshList [] []
    let hmono : κ_callee.monoEnv = { tyArgs := [r_targ], constArgs := [], traitArgs := [] } := by
      simpa using buildCalleeInstCtx_monoEnv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        [targId] [r_targ] hresList hshList [] []
    let hvalid : swapValidInst κ_callee := by
      have hlen : κ_callee.tyArgs.length = 1 := by
        have hm := congrArg (fun m => m.tyArgs.length) hmono
        simpa [InstCtx.monoEnv] using hm
      obtain ⟨I0, hI0⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨I0, hI0, rfl, rfl⟩
    (LAllPolyAndUnsafeSpecs pc sem tbl TermPost (swapShowcasePolySpecs pc sem SwapGuard OptGuard) unsafeSpecs ⊢@{IProp GF}
      lfn_spec pc TermPost func ((swapPolySpec pc sem SwapGuard).spec κ_callee hvalid)) ∧
    (∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
      v ≠ .bot → v.hasOuterLoan = false →
      ownValPlace κ_callee γt p tv0Id v ⊣⊢@{IProp GF} ownValPlace κ_caller γt p targId v) := by
  intro hshList κ_callee hmono hvalid
  refine ⟨?_, ?_⟩
  · exact LAllPolyAndUnsafeSpecs_lookup_poly pc sem tbl TermPost
      (swapShowcasePolySpecs pc sem SwapGuard OptGuard) unsafeSpecs hvalid
      (funId := swapFunId) rfl (hmono ▸ hkey) hfn
  · intro γt p v hne hno
    have hnoAliasList : ∀ pty ∈ [targId],
        TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
          (fun id => (sem.adtEnv id).map (·.isContractive)) = true := by
      intro pty hp; simp only [List.mem_singleton] at hp; subst hp; exact hnoAlias
    have htr := buildCalleeInstCtx_ownValPlace_transport_noTraits hFuel hSemPredsWf hSemOwnWf hShareWf
      κ_caller [targId] [r_targ] hresList hshList [] hnoAliasList tv0Id
      (by
        have hgp_tv0' : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
          rw [getPolyTy?_eq_of_eq hpoly]; rfl
        simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.nil_append, List.map_cons, List.map_nil]
        rw [TyApp.evalAliasDepthLe, hgp_tv0']
        dsimp only
        simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
        rw [TyApp.evalAliasDepthLe])
      γt p v
    have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hrl : TyApp.resolveList? X86_64 pc κ_caller [TyApp.ofPoly κ_caller targId] true 64 =
        .ok [r_targ] := by
      have hof_po : TyApp.resolve? X86_64 pc κ_caller (TyApp.ofPoly κ_caller targId) true 64 = .ok r_targ := by
        rw [TyApp.resolve?_ofPoly pc κ_caller targId true 64]
        exact resolvePoly?_allowPo_mono 64 κ_caller.monoEnv targId false r_targ hres
      simp [TyApp.resolveList?, hof_po]; rfl
    have htrs : TyApp.resolveTraitArgs? X86_64 pc κ_caller [] = .ok [] := rfl
    have hres_tv0 : TyApp.resolve? X86_64 pc κ_caller
        (.poly tv0Id [TyApp.ofPoly κ_caller targId] [] []) false 64 = .ok r_targ := by
      unfold TyApp.resolve?
      rw [hrl, htrs]
      simp only [bind, Except.bind]
      unfold MiniRust.Poly.resolvePoly?
      rw [hgp_tv0]
      simp only [bind, Except.bind, Pure.pure, Except.pure, List.getElem?_cons_zero]
      have hr_po : r_targ.isPointeeOnly = false :=
        resolvePoly?_not_pointeeOnly 64 κ_caller.monoEnv targId r_targ hres
      cases hrt : r_targ
      simp only [hrt] at hr_po ⊢
      subst hr_po
      rfl
    have hev := evalTyAppPreds_poly_ownPlace_typeVar κ_caller hres_tv0 hrl htrs hgp_tv0
      (vid := 0) (a := TyApp.ofPoly κ_caller targId) rfl γt p hne hno
    dsimp only [κ_callee] at htr
    simp only [List.map_cons, List.map_nil] at htr
    exact htr.trans (.of_eq hev)

/-- **Instantiation 1 — ZST `swap<()>`**: zero re-verification of `swap`'s body! -/
theorem swap_inst_zst
    (TermPost : TerminationInfo → IProp GF)
    (SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables) (unsafeSpecs : FnName → Option (LFnSpec GF))
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx X86_64 GF pc sem)
    (fnName : FnName) (func : Function)
    (hkey : ∀ r_unit, κ_caller.resolvePoly? unitId false 64 = .ok r_unit →
      tbl.fnOfKey { funId := swapFunId, env := { tyArgs := [r_unit], constArgs := [], traitArgs := [] } } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    let r_unit := (swap_resolvePoly?_unitId hpoly κ_caller).choose
    let hres : κ_caller.resolvePoly? unitId false 64 = .ok r_unit :=
      (swap_resolvePoly?_unitId hpoly κ_caller).choose_spec.1
    let hsh : ShareablePoly κ_caller unitId := unitId_shareable hpoly κ_caller
    let hresList : [unitId].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [r_unit] := by
      rw [List.mapM_cons, List.mapM_nil, hres]; rfl
    let hshList : ∀ pty ∈ [unitId], ShareablePoly κ_caller pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsh
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [unitId] [r_unit] hresList hshList [] []
    ∃ hvalid : swapValidInst κ_callee,
      (LAllPolyAndUnsafeSpecs pc sem tbl TermPost (swapShowcasePolySpecs pc sem SwapGuard OptGuard) unsafeSpecs ⊢@{IProp GF}
        lfn_spec pc TermPost func ((swapPolySpec pc sem SwapGuard).spec κ_callee hvalid)) ∧
      (∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        v ≠ .bot → v.hasOuterLoan = false →
        ownValPlace κ_callee γt p tv0Id v ⊣⊢@{IProp GF} ownValPlace κ_caller γt p unitId v) := by
  intro r_unit hres hsh hresList hshList κ_callee
  have hnoAlias : TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller unitId) 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true := by
    unfold TyApp.aliasDepthLe; dsimp only [TyApp.ofPoly]; rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hmain := swap_inst_at_shareable_ty TermPost SwapGuard OptGuard tbl unsafeSpecs hpoly
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller unitId r_unit hres hsh hnoAlias fnName func
    hresList (hkey r_unit hres) hfn
  exact ⟨_, hmain.1, hmain.2⟩

/-- **Instantiation 2 — Scalar `swap<u32>`**: zero re-verification of `swap`'s body! -/
theorem swap_inst_u32
    (TermPost : TerminationInfo → IProp GF)
    (SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables) (unsafeSpecs : FnName → Option (LFnSpec GF))
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx X86_64 GF pc sem)
    (fnName : FnName) (func : Function)
    (hkey : ∀ r_u32, κ_caller.resolvePoly? u32Id false 64 = .ok r_u32 →
      tbl.fnOfKey { funId := swapFunId, env := { tyArgs := [r_u32], constArgs := [], traitArgs := [] } } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    let r_u32 := (swap_resolvePoly?_u32Id hpoly κ_caller).choose
    let hres : κ_caller.resolvePoly? u32Id false 64 = .ok r_u32 :=
      (swap_resolvePoly?_u32Id hpoly κ_caller).choose_spec.1
    let hsh : ShareablePoly κ_caller u32Id := u32Id_shareable hpoly κ_caller
    let hresList : [u32Id].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [r_u32] := by
      rw [List.mapM_cons, List.mapM_nil, hres]; rfl
    let hshList : ∀ pty ∈ [u32Id], ShareablePoly κ_caller pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsh
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [u32Id] [r_u32] hresList hshList [] []
    ∃ hvalid : swapValidInst κ_callee,
      (LAllPolyAndUnsafeSpecs pc sem tbl TermPost (swapShowcasePolySpecs pc sem SwapGuard OptGuard) unsafeSpecs ⊢@{IProp GF}
        lfn_spec pc TermPost func ((swapPolySpec pc sem SwapGuard).spec κ_callee hvalid)) ∧
      (∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        v ≠ .bot → v.hasOuterLoan = false →
        ownValPlace κ_callee γt p tv0Id v ⊣⊢@{IProp GF} ownValPlace κ_caller γt p u32Id v) := by
  intro r_u32 hres hsh hresList hshList κ_callee
  have hnoAlias : TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller u32Id) 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true := by
    unfold TyApp.aliasDepthLe; dsimp only [TyApp.ofPoly]; rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hmain := swap_inst_at_shareable_ty TermPost SwapGuard OptGuard tbl unsafeSpecs hpoly
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller u32Id r_u32 hres hsh hnoAlias fnName func
    hresList (hkey r_u32 hres) hfn
  exact ⟨_, hmain.1, hmain.2⟩

/-- **Instantiation 3 — Oracle-Chosen `#[repr(Rust)]` Struct `swap<Pair>`**:
    Zero re-verification of `swap`'s body; works uniformly for ANY oracle-chosen field permutation
    and padding layout of `Pair(u32, u32)` via `pairId_shareable`! -/
theorem swap_inst_pair
    (TermPost : TerminationInfo → IProp GF)
    (SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables) (unsafeSpecs : FnName → Option (LFnSpec GF))
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx X86_64 GF pc sem)
    (r_pair : ResolvedTy) (hres : κ_caller.resolvePoly? pairId false 64 = .ok r_pair)
    (fnName : FnName) (func : Function)
    (hkey : tbl.fnOfKey { funId := swapFunId, env := { tyArgs := [r_pair], constArgs := [], traitArgs := [] } } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    let hsh : ShareablePoly κ_caller pairId := pairId_shareable hpoly hadts κ_caller
    let hresList : [pairId].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [r_pair] := by
      rw [List.mapM_cons, List.mapM_nil, hres]; rfl
    let hshList : ∀ pty ∈ [pairId], ShareablePoly κ_caller pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsh
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [pairId] [r_pair] hresList hshList [] []
    ∃ hvalid : swapValidInst κ_callee,
      (LAllPolyAndUnsafeSpecs pc sem tbl TermPost (swapShowcasePolySpecs pc sem SwapGuard OptGuard) unsafeSpecs ⊢@{IProp GF}
        lfn_spec pc TermPost func ((swapPolySpec pc sem SwapGuard).spec κ_callee hvalid)) ∧
      (∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        v ≠ .bot → v.hasOuterLoan = false →
        ownValPlace κ_callee γt p tv0Id v ⊣⊢@{IProp GF} ownValPlace κ_caller γt p pairId v) := by
  intro hsh hresList hshList κ_callee
  have hmono : κ_callee.monoEnv = { tyArgs := [r_pair], constArgs := [], traitArgs := [] } := by
    simpa using buildCalleeInstCtx_monoEnv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [pairId] [r_pair] hresList hshList [] []
  have hvalid : swapValidInst κ_callee := by
    have hlen : κ_callee.tyArgs.length = 1 := by
      have hm := congrArg (fun m => m.tyArgs.length) hmono
      simpa [InstCtx.monoEnv] using hm
    obtain ⟨I0, hI0⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨I0, hI0, rfl, rfl⟩
  refine ⟨hvalid, ?_, ?_⟩
  · exact LAllPolyAndUnsafeSpecs_lookup_poly pc sem tbl TermPost
      (swapShowcasePolySpecs pc sem SwapGuard OptGuard) unsafeSpecs hvalid
      (funId := swapFunId) rfl (hmono ▸ hkey) hfn
  · intro γt p v hne hno
    have htyDepth : ∀ pty ∈ [pairId],
        TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 1
          (fun id => (sem.adtEnv id).map (·.isContractive)) 64 = true := by
      intro pty hp; simp only [List.mem_singleton] at hp; subst hp
      have hgp_pair : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      have hadt_pair : findAdt? pc.bundle pairDeclId = .ok {
          id := pairDeclId, name := "Pair", numTypeVars := 0, numConstVars := 0,
          numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [u32Id, u32Id]
        } := by
        rw [findAdt?_eq_of_eq hadts]; rfl
      rw [TyApp.aliasDepthLe.eq_def]; dsimp only [TyApp.ofPoly]
      rw [hgp_pair]; dsimp only
      rw [hadt_pair]
      dsimp only
      cases hcont : (sem.adtEnv pairDeclId).map (·.isContractive) with
      | some b => cases b <;> rfl
      | none =>
        simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
        have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
          rw [getPolyTy?_eq_of_eq hpoly]; rfl
        rw [TyApp.aliasDepthLe.eq_def]; dsimp only
        simp only [hgp_u32]
    have hdepth : TyApp.evalAliasDepthLe pc.bundle
        (.poly tv0Id ((List.range ([pairId] : List PolyTyId).length).map .base) []
          ((List.range ([] : List (TraitClauseSpec X86_64 GF pc)).length).map .clause))
        0 (fun id => (sem.adtEnv id).map (·.isContractive)) 64 = true := by
      have hgp_tv0' : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, List.map_nil]
      rw [TyApp.evalAliasDepthLe, hgp_tv0']
      dsimp only
      simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
      rw [TyApp.evalAliasDepthLe]
    have htr := buildCalleeInstCtx_ownValPlace_transport hFuel hSemPredsWf hSemOwnWf hShareWf
      κ_caller [pairId] [r_pair] hresList hshList [] [] [] (fun _ _ => none) 0 1 64 (by omega)
      htyDepth rfl (fun c s ta hc => by simp at hc) (fun c aid hc => by simp at hc)
      (fun c aid hc => by simp at hc) (fun c aid a hc => by simp at hc)
      (fun c ta aid hc => by simp at hc) (fun c ta aid hc => by simp at hc)
      tv0Id hdepth γt p v
    have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hrl : TyApp.resolveList? X86_64 pc κ_caller [TyApp.ofPoly κ_caller pairId] true 64 =
        .ok [r_pair] := by
      have hof_po : TyApp.resolve? X86_64 pc κ_caller (TyApp.ofPoly κ_caller pairId) true 64 = .ok r_pair := by
        rw [TyApp.resolve?_ofPoly pc κ_caller pairId true 64]
        exact resolvePoly?_allowPo_mono 64 κ_caller.monoEnv pairId false r_pair hres
      simp [TyApp.resolveList?, hof_po]; rfl
    have htrs : TyApp.resolveTraitArgs? X86_64 pc κ_caller [] = .ok [] := rfl
    have hres_tv0 : TyApp.resolve? X86_64 pc κ_caller
        (.poly tv0Id [TyApp.ofPoly κ_caller pairId] [] []) false 64 = .ok r_pair := by
      unfold TyApp.resolve?
      rw [hrl, htrs]
      simp only [bind, Except.bind]
      unfold MiniRust.Poly.resolvePoly?
      rw [hgp_tv0]
      simp only [bind, Except.bind, Pure.pure, Except.pure, List.getElem?_cons_zero]
      have hr_po : r_pair.isPointeeOnly = false :=
        resolvePoly?_not_pointeeOnly 64 κ_caller.monoEnv pairId r_pair hres
      cases hrt : r_pair
      simp only [hrt] at hr_po ⊢
      subst hr_po
      rfl
    have hev := evalTyAppPreds_poly_ownPlace_typeVar κ_caller hres_tv0 hrl htrs hgp_tv0
      (vid := 0) (a := TyApp.ofPoly κ_caller pairId) rfl γt p hne hno
    dsimp only [κ_callee] at htr
    simp only [List.map_cons, List.map_nil] at htr
    exact htr.trans (.of_eq hev)

end Part1SpecsAndHelpers

/-! ## Section 4: Part 2 — Two-Phase Reserved Borrows & Polymorphic `Option<T>` Enum Match -/

section Part2ReservedAndEnum

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem part2_resolve_refMutPair
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (κ : InstCtx X86_64 GF pc sem)
    {r_pair : ResolvedTy} {sz₁ : Size} {al₁ : Align}
    (hres_pair : κ.resolvePoly? pairId false 62 = .ok r_pair)
    (hpt_lay : r_pair.pointee.layout = .Sized sz₁ al₁) :
    ∃ rty_ref : ResolvedTy,
      κ.resolvePoly? refMutPairId false 64 = .ok rty_ref ∧
      rty_ref.ty = .Ptr (.Ref .Mutable r_pair.pointee) ∧
      rty_ref.pointee.layout.isSized = true ∧
      rty_ref.pointee.freeze = true := by
  have hgp_ref : getPolyTy? pc.bundle refMutPairId = .ok (.Ref .Mutable pairId) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_pair63 : κ.resolvePoly? pairId false 63 = .ok r_pair :=
    hFuel.step (by decide) hres_pair
  obtain ⟨r_pair2, h63_ff, hcore⟩ :=
    resolvePoly?_swap_false_false hpoly 63 κ.monoEnv pairId false true true r_pair hres_pair63
  have h63_po : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv pairId true 63 false false = .ok r_pair2 :=
    resolvePoly?_allowPo_mono_gen 63 κ.monoEnv pairId false false false r_pair2 h63_ff
  obtain ⟨_, hpt_eq, _⟩ := hcore
  have hpt_eq_r : r_pair2.pointee =
      { layout := .Sized sz₁ al₁,
        inhabited := r_pair.pointee.inhabited,
        unsafe_cells := r_pair.pointee.unsafe_cells,
        freeze := r_pair.pointee.freeze,
        unpin := r_pair.pointee.unpin } := by
    rw [hpt_eq]
    cases h : r_pair.pointee
    rw [h] at hpt_lay; dsimp at hpt_lay; subst hpt_lay; rfl
  let rty_ref : ResolvedTy := {
    ty := .Ptr (.Ref .Mutable {
      layout := .Sized sz₁ al₁,
      inhabited := r_pair.pointee.inhabited,
      unsafe_cells := r_pair.pointee.unsafe_cells,
      freeze := r_pair.pointee.freeze,
      unpin := r_pair.pointee.unpin }),
    pointee := {
      layout := .Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64),
      inhabited := r_pair.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
    },
    isCycleStub := r_pair2.isCycleStub,
    nominalKey := .ref .Mutable r_pair2.nominalKey
  }
  refine ⟨rty_ref, ?_, ?_, rfl, rfl⟩
  · unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly?
    rw [hgp_ref]
    simp only [bind, Except.bind, Pure.pure, Except.pure, h63_po]
    rw [hpt_eq_r]
    rfl
  · dsimp only [rty_ref]
    rw [← hpt_eq_r, hpt_eq]

/-- **Part 2a (Step 1 — Reserved Borrow Creation at Fixed `&mut Pair`)**:
    Evaluating `.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable r_pair.pointee)` on a stack local `x`
    of oracle-chosen `#[repr(Rust)]` struct `Pair` (holding only `localPlace ∗ locOwn`, with zero
    `stackSlotTok` / `alloc_alive`) allocates a fresh loan `ℓ ∉ L`, updates `x` to `.loanMut ℓ`,
    emits `loanMutAppTok`, and produces a reserved borrow `.borrowRes ℓ` directly at type
    `&mut Pair` (`refMutPairId`), discharging `ownPlace_ptr_inbounds_alive_acc` reversibly. -/
theorem showcase_reserved_borrow_fresh_stack_local
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (frame : StackFrame (BasicMem X86_64))
    (x : Nat) (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align)
    (v₁ : LLBCVal) (L : List Loan) (r_pair : ResolvedTy)
    (hcur : self.curFrame = .ret frame)
    (hne : self.stack ≠ [])
    (hres_pair : κ.resolvePoly? pairId false 62 = .ok r_pair)
    (hlay : r_pair.ty.layout? X86_64 = some (.Sized sz₁ al₁))
    (hinb : SpecInt.inBounds ba₁ .Unsigned (Target.ptrSize X86_64) = true)
    (hsz_inb : SpecInt.inBounds sz₁.bytes .Signed (Target.ptrSize X86_64) = true)
    (hnz : ba₁ ≠ 0)
    (hal_ok : al₁.isAligned ba₁ = true)
    (hinh : r_pair.pointee.inhabited = true)
    (hno : v₁.hasOuterLoan = false) (hbot : v₁.hasNoBot = true)
    (huc : v₁.hasNoOuterUnsafeCell = true)
    (hadt : r_pair.pointee.freeze = true ∨ v₁.hasNoOuterAdt = true) :
    localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ∗
    locOwn (GF := GF) γf (.alloc id₁) pairId v₁ ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self
        (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable r_pair.pointee))
        (fun mv mty => iprop(∃ (ℓ : Loan),
          ⌜mv = .Ptr (stackPlace id₁ ba₁).ptr ∧
            mty = .Ptr (.Ref .Mutable r_pair.pointee) ∧
            ℓ ∉ L⌝ ∗
          (ℓ ↦addr stackPlace id₁ ba₁) ∗
          locOwn (GF := GF) γf (.alloc id₁) pairId (.loanMut ℓ) ∗
          loanMutAppTok κ γt ℓ (TyApp.ofPoly κ pairId) v₁ ∗
          concretizesPoly κ refMutPairId (.borrowRes ℓ) (.Ptr (stackPlace id₁ ba₁).ptr) ∗
          (evalTyAppPreds κ (TyApp.ofPoly κ refMutPairId)).ownNoAddr γt (.borrowRes ℓ))) := by
  have hres_pair64 : κ.resolvePoly? pairId false 64 = .ok r_pair :=
    hFuel.step (by decide) (hFuel.step (by decide) hres_pair)
  have hpt_lay : r_pair.pointee.layout = .Sized sz₁ al₁ := by
    have hl := κ.resolvePoly?_layout hres_pair64
    have hsome : some r_pair.pointee.layout = some (.Sized sz₁ al₁) := hl.symm.trans hlay
    exact Option.some.inj hsome
  have hmeta : r_pair.pointee.layout.metaKind = .None := by
    rw [hpt_lay]; rfl
  have hpsz : pc.env.computeSize r_pair.pointee.layout (stackPlace id₁ ba₁).ptr.metadata = .ret sz₁ := by
    rw [hpt_lay]; rfl
  have hpal : pc.env.computeAlign r_pair.pointee.layout (stackPlace id₁ ba₁).ptr.metadata = .ret al₁ := by
    rw [hpt_lay]; rfl
  have hgp_ref : getPolyTy? pc.bundle refMutPairId = .ok (.Ref .Mutable pairId) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨rty_ref, hres_ref, href_ty, _, _⟩ := part2_resolve_refMutPair hpoly hFuel κ hres_pair hpt_lay
  have hres_ref_app :
      TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ refMutPairId) false 64 = .ok rty_ref :=
    (TyApp.resolve?_ofPoly pc κ refMutPairId false 64).trans hres_ref
  have htr_pair : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly κ pairId) :=
    TyApp.traitRefsWf_ofPoly κ pairId
  have hnc_pair : TyAppNoCycleStubs (TyApp.ofPoly κ pairId) :=
    tyAppNoCycleStubs_ofPoly κ pairId
  have hres_pair_app :
      TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ pairId) false 64 = .ok r_pair :=
    (TyApp.resolve?_ofPoly pc κ pairId false 64).trans hres_pair64
  let Φ : MrValue → MiniRust.Ty → IProp GF := fun mv mty => iprop(∃ (ℓ : Loan),
    ⌜mv = .Ptr (stackPlace id₁ ba₁).ptr ∧
      mty = .Ptr (.Ref .Mutable r_pair.pointee) ∧
      ℓ ∉ L⌝ ∗
    (ℓ ↦addr stackPlace id₁ ba₁) ∗
    locOwn (GF := GF) γf (.alloc id₁) pairId (.loanMut ℓ) ∗
    loanMutAppTok κ γt ℓ (TyApp.ofPoly κ pairId) v₁ ∗
    concretizesPoly κ refMutPairId (.borrowRes ℓ) (.Ptr (stackPlace id₁ ba₁).ptr) ∗
    (evalTyAppPreds κ (TyApp.ofPoly κ refMutPairId)).ownNoAddr γt (.borrowRes ℓ))
  let P : IProp GF := iprop(
    localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ∗
    locOwn (GF := GF) γf (.alloc id₁) pairId v₁)
  iapply (lval_addrOf_reserved_fresh_cofinite κ γt γf SpawnOblig TermPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) self (.Local ⟨mkName x⟩) r_pair.pointee L Φ P)
  iintro ⟨#Hloc, Hown⟩
  ihave HlocWp := lplace_local κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F := F)
    self frame x id₁ ba₁ r_pair.ty sz₁ al₁ hcur $$ Hloc
  iunfold localPlace at Hloc
  icases Hloc with ⟨_, #Hinfo⟩
  have hinb_ent : alloc_info (T := X86_64) id₁ .Stack ba₁ sz₁ al₁ ⊢@{IProp GF}
      live_place_inbounds X86_64 (stackPlace id₁ ba₁) sz₁ :=
    live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id₁ .Stack ba₁ sz₁ al₁
  ihave #Hinb_place := hinb_ent $$ Hinfo
  ihave Hacc := ownPlace_ptr_inbounds_alive_acc hFuel hSemOwnWf κ htr_pair hnc_pair
    hres_pair_app hlay γt (stackPlace id₁ ba₁) v₁ hno hbot huc hadt $$ Hinb_place
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [Hown Hacc] HlocWp
  iintro %p_sub %_ ⟨%hp, %_⟩
  subst hp
  iexists id₁, pairId, v₁, ba₁, sz₁, al₁, [], (TyApp.ofPoly κ pairId), v₁,
    refMutPairId, ((List.range κ.tyArgs.length).map .base),
    κ.constArgs, ((List.range κ.traitArgs.length).map .clause),
    pairId, rty_ref, sz₁, al₁
  isplitr [Hown Hacc]
  · ipureintro
    refine ⟨hne, hinb, ?_, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh, hgp_ref, hres_ref_app, href_ty⟩
    rw [hmeta]; trivial
  isplitr [Hown Hacc]; · iexact Hinfo
  isplitr [Hown Hacc]
  · iapply HasHolePlace_nil κ (TyApp.ofPoly κ pairId) (stackPlace id₁ ba₁) v₁
  isplitl [Hown]; · iexact Hown
  isplitl [Hacc]; · iexact Hacc
  iintro %ℓ %v_loan ⟨%hnotL, %hset⟩ #Haddr Hown' HtokLoan Hconc Hna
  have hv_loan : v_loan = .loanMut ℓ := by
    simp only [setHole, Option.some.injEq] at hset
    exact hset.symm
  subst hv_loan
  iexists ℓ
  isplitr; · ipureintro; exact ⟨rfl, rfl, hnotL⟩
  dsimp only [concretizesPoly, TyApp.ofPoly]
  iframe Haddr Hown' HtokLoan Hconc Hna

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_u32_shareStepsApp_eq_zero
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) (subApps : List TyApp) (subTrArgs : List (TraitArg TyApp))
    (v : LLBCVal) (af : Nat) :
    shareStepsApp κ (.poly u32Id subApps [] subTrArgs) v af = 0 := by
  have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  rw [shareStepsApp.eq_def]; dsimp only; unfold shareStepsPolyApp
  rw [hgp_u32]; simp only [TyApp.polyWith, ↓reduceIte]
  cases TyApp.resolve? X86_64 pc κ (.poly u32Id subApps [] subTrArgs) false 64 <;>
    cases TyApp.resolveList? X86_64 pc κ subApps true 64 <;>
    cases TyApp.resolveTraitArgs? X86_64 pc κ subTrArgs <;>
    rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem swap_u32_unshareStepsApp_eq_zero
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem) (subApps : List TyApp) (subTrArgs : List (TraitArg TyApp))
    (v : LLBCVal) (af : Nat) :
    unshareStepsApp κ (.poly u32Id subApps [] subTrArgs) v af = 0 := by
  have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  rw [unshareStepsApp.eq_def]; dsimp only; unfold unshareStepsPolyApp
  rw [hgp_u32]; simp only [TyApp.polyWith, ↓reduceIte]
  cases TyApp.resolve? X86_64 pc κ (.poly u32Id subApps [] subTrArgs) false 64 <;>
    cases TyApp.resolveList? X86_64 pc κ subApps true 64 <;>
    cases TyApp.resolveTraitArgs? X86_64 pc κ subTrArgs <;>
    rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem pairId_shareStepsApp_eq_zero
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ : InstCtx X86_64 GF pc sem) (v : LLBCVal) :
    shareStepsApp κ (TyApp.ofPoly κ pairId) v 64 = 0 := by
  have hgp_pair : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_pair : findAdt? pc.bundle pairDeclId = .ok {
      id := pairDeclId, name := "Pair", numTypeVars := 0, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [u32Id, u32Id]
    } := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  dsimp only [TyApp.ofPoly]
  rw [shareStepsApp.eq_def]; dsimp only; unfold shareStepsPolyApp
  rw [hgp_pair]; simp only [TyApp.polyWith, ↓reduceIte]
  cases TyApp.resolve? X86_64 pc κ (.poly pairId ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 with
  | error _ => rfl
  | ok rty =>
    cases TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map .base) true 64 with
    | error _ => rfl
    | ok rTys =>
      cases TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map .clause) with
      | error _ => rfl
      | ok rTrs =>
        dsimp only
        rw [hadt_pair]
        have hrc : resolveConstsAndTraitsLocal X86_64 pc.bundle
            { tyArgs := rTys, constArgs := κ.constArgs, traitArgs := rTrs } [] [] 63 = .ok ([], []) := rfl
        rw [hrc]; dsimp only
        cases sem.adtEnv pairDeclId with
        | some _ => rfl
        | none =>
          simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]
          cases rty.ty with
          | Tuple sf _ opt =>
            cases opt with
            | some _ => rfl
            | none =>
              cases v with
              | tuple vs =>
                dsimp only
                split
                · rename_i hlen
                  cases vs with
                  | nil => simp at hlen
                  | cons v0 vs1 =>
                    cases vs1 with
                    | nil => simp at hlen
                    | cons v1 vs2 =>
                      cases vs2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        unfold shareStepsFieldList
                        simp only [List.map_cons, List.map_nil]
                        unfold shareStepsFieldList
                        rw [swap_u32_shareStepsApp_eq_zero hpoly, swap_u32_shareStepsApp_eq_zero hpoly]
                        unfold shareStepsFieldList
                        rfl
                · rfl
              | _ => rfl
          | _ => rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem pairId_unshareStepsApp_eq_zero
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ : InstCtx X86_64 GF pc sem) (v : LLBCVal) :
    unshareStepsApp κ (TyApp.ofPoly κ pairId) v 64 = 0 := by
  have hgp_pair : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_pair : findAdt? pc.bundle pairDeclId = .ok {
      id := pairDeclId, name := "Pair", numTypeVars := 0, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [u32Id, u32Id]
    } := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  dsimp only [TyApp.ofPoly]
  rw [unshareStepsApp.eq_def]; dsimp only; unfold unshareStepsPolyApp
  rw [hgp_pair]; simp only [TyApp.polyWith, ↓reduceIte]
  cases TyApp.resolve? X86_64 pc κ (.poly pairId ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 with
  | error _ => rfl
  | ok rty =>
    cases TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map .base) true 64 with
    | error _ => rfl
    | ok rTys =>
      cases TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map .clause) with
      | error _ => rfl
      | ok rTrs =>
        dsimp only
        rw [hadt_pair]
        have hrc : resolveConstsAndTraitsLocal X86_64 pc.bundle
            { tyArgs := rTys, constArgs := κ.constArgs, traitArgs := rTrs } [] [] 63 = .ok ([], []) := rfl
        rw [hrc]; dsimp only
        cases sem.adtEnv pairDeclId with
        | some _ => rfl
        | none =>
          simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]
          cases rty.ty with
          | Tuple sf _ opt =>
            cases opt with
            | some _ => rfl
            | none =>
              cases v with
              | tuple vs =>
                dsimp only
                split
                · rename_i hlen
                  cases vs with
                  | nil => simp at hlen
                  | cons v0 vs1 =>
                    cases vs1 with
                    | nil => simp at hlen
                    | cons v1 vs2 =>
                      cases vs2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        unfold unshareStepsFieldList
                        simp only [List.map_cons, List.map_nil]
                        unfold unshareStepsFieldList
                        rw [swap_u32_unshareStepsApp_eq_zero hpoly, swap_u32_unshareStepsApp_eq_zero hpoly]
                        unfold unshareStepsFieldList
                        rfl
                · rfl
              | _ => rfl
          | _ => rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem u32Id_copy_app
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ : InstCtx X86_64 GF pc sem)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    CopyApp κ (.poly u32Id tyApps cArgs trArgs) := by
  intro t' hr
  cases hr with
  | refl _ =>
    intro rty _; rw [getPolyTy?_eq_of_eq hpoly]; trivial
  | head hs _ =>
    generalize hteq : TyApp.poly u32Id tyApps cArgs trArgs = t0 at hs
    cases hs with
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _
    | adtAlias hgp _ _ _ _ _ | adtBox hgp _ _ _ _ _ _ _ | adtStruct hgp _ _ _ _ _ _ _ _ _
    | adtEnum hgp _ _ _ _ _ _ _ _ _ _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      cases hgp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem pairId_copy
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ : InstCtx X86_64 GF pc sem)
    (hadtEnv : sem.adtEnv pairDeclId = none) :
    CopyPoly κ pairId := by
  intro t' hr
  cases hr with
  | refl _ =>
    intro rty _
    rw [getPolyTy?_eq_of_eq hpoly]
    intro adt hadt
    rw [findAdt?_eq_of_eq hadts] at hadt
    injection hadt with haEq
    subst haEq
    exact ⟨hadtEnv, rfl, rfl⟩
  | head hs hr' =>
    generalize hteq : TyApp.ofPoly κ pairId = t0 at hs
    cases hs with
    | adtStruct hgp _ _ hadt _ hsem _ _ hkind hmem =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      injection hgp with hpEq
      cases hpEq
      rw [findAdt?_eq_of_eq hadts] at hadt
      injection hadt with haEq
      subst haEq
      injection hkind with hfEq
      subst hfEq
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
      rcases hmem with h | h <;> rw [h] at hr' <;> exact u32Id_copy_app hpoly κ _ _ _ _ hr'
    | adtAlias hgp _ _ hadt _ hkind | adtBox hgp _ _ hadt _ _ hkind _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      injection hgp with hpEq
      cases hpEq
      rw [findAdt?_eq_of_eq hadts] at hadt
      injection hadt with haEq
      subst haEq
      cases hkind
    | adtEnum hgp _ _ hadt _ _ _ _ hkind _ _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      injection hgp with hpEq
      cases hpEq
      rw [findAdt?_eq_of_eq hadts] at hadt
      injection hadt with haEq
      subst haEq
      cases hkind
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [getPolyTy?_eq_of_eq hpoly] at hgp
      cases hgp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- **Part 2a (Step 2 — In-Place Reserved-to-Active Borrow Transition `Reorg-Activate-Reserved`)**:
    Transitions a two-phase reserved loan `(id₁, .loanMut ℓ)` + `loanMutAppTok` + `(id₂, .borrowRes ℓ)`
    into a shared loan via `lupd_share_loanMutAppTok` + `reorg_loanMut_to_loanShr_root`, then
    activates it in place at fixed `&mut Pair` type (`refMutPairId`) via `reorg_activateReserved_root`,
    producing `locOwn γf (.alloc id₁) pairId (.loanMut ℓ)` and
    `locOwn γf (.alloc id₂) refMutPairId (.borrowMut ℓ v_ret)` with `ShareRel v₁ v_sh` and
    `ShareRel v_ret v_sh` (no manual `locCells` unfolding or `alloc_info` required). -/
theorem showcase_twoPhase_reserved_borrow_and_activate
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName) {F : CoPset}
    {id₁ id₂ : AllocId} {ℓ : Loan} {v₁ : LLBCVal}
    (hno : v₁.hasNoLoans = true) (hbot : v₁.hasNoBot = true) :
    locOwn (GF := GF) γf (.alloc id₁) pairId (.loanMut ℓ) -∗
    locOwn (GF := GF) γf (.alloc id₂) refMutPairId (.borrowRes ℓ) -∗
    loanMutAppTok κ γt ℓ (TyApp.ofPoly κ pairId) v₁ -∗
      LUpd1 κ γt γf ⊤ F
        (iprop(∃ (v_ret v_sh : LLBCVal),
          ⌜ShareRel v₁ v_sh ∧ ShareRel v_ret v_sh⌝ ∗
          locOwn (GF := GF) γf (.alloc id₁) pairId (.loanMut ℓ) ∗
          locOwn (GF := GF) γf (.alloc id₂) refMutPairId (.borrowMut ℓ v_ret))) := by
  iintro Hown1 Hown2 HmutTok
  have hSh : ShareablePoly κ pairId := pairId_shareable hpoly hadts κ
  have hgp_ref : getPolyTy? pc.bundle refMutPairId = .ok (.Ref .Mutable pairId) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  ihave Hshr := lupd_share_loanMutAppTok κ hShareWf γt γf (E := ⊤) (F := F)
    hSh hno hbot (pairId_shareStepsApp_eq_zero hpoly hadts κ v₁) $$ HmutTok
  iapply (LUpd_bind κ γt γf) $$ Hshr
  iintro ⟨%v_sh, %hrel₁, HshrTok⟩
  ihave Hshr1 := reorg_loanMut_to_loanShr_root κ γt γf (E := ⊤) (F := F) v_sh $$ Hown1
  iapply (LUpd_bind κ γt γf) $$ Hshr1
  iintro Hown1_shr
  have hmask : unshareMaskPoly κ hShareWf pairId v_sh ⊆ (⊤ : CoPset) := by
    intro _ _; exact CoPset.mem_full
  irevert HshrTok
  rw [← loanShrTok_eq_app]
  iintro HshrTok
  ihave Hact := reorg_activateReserved_root κ hShareWf γt γf (E := ⊤) (F := F)
    hgp_ref hSh hmask (pairId_unshareStepsApp_eq_zero hpoly hadts κ v_sh) $$
    Hown1_shr Hown2 HshrTok
  iapply (LUpd_mono κ γt γf) $$ [] Hact
  iintro ⟨%v_ret, %hrel₂, Hown1', Hown2'⟩
  iexists v_ret, v_sh
  isplitr; · ipureintro; exact ⟨hrel₁, hrel₂⟩
  iframe Hown1' Hown2'

/-- **Part 2a (End-to-End Two-Phase Borrowing Showcase — Assign, Shared Read During Reservation, & Activate)**:
    Composes all three phases of genuine Rust two-phase borrowing at oracle-chosen `#[repr(Rust)]`
    struct `Pair`:
    1. `y := &mut x` (`lstmt_assign_loc_root` + `lval_addrOf_twoPhase_reserved_fresh_cofinite`),
       transitioning `x` to `.loanShr ℓ v_sh` with `loanShrAppTok κ γt 1 ℓ (TyApp.ofPoly κ pairId) v_sh`
       and `y` to `.borrowRes ℓ`;
    2. Shared read `.Load (.Local ⟨mkName x⟩)` **during the reservation phase** while `y` holds
       `.borrowRes ℓ` (`lval_copy_noSafePtrs_loanShr` via `pairId_copy` and `r_pair.ty.hasNoSafePtrs = true`);
    3. In-place activation (`LValWP_lupd_r` + `reorg_activateReserved_root`), transitioning
       `(id₁, .loanShr ℓ v_sh) ∗ loanShrAppTok ∗ (id₂, .borrowRes ℓ)` into
       `(id₁, .loanMut ℓ) ∗ (id₂, .borrowMut ℓ v_ret)` with `ShareRel v₁ v_sh ∧ ShareRel v_ret v_sh`. -/
theorem showcase_twoPhase_borrow_assign_read_activate
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (hadtEnv : sem.adtEnv pairDeclId = none)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (frame : StackFrame (BasicMem X86_64))
    (x y : Nat) (id₁ id₂ : AllocId) (ba₁ ba₂ : Address) (sz₁ sz₂ : Size) (al₁ al₂ : Align)
    (v₁ : LLBCVal) (r_pair : ResolvedTy)
    (hcur : self.curFrame = .ret frame)
    (hne : self.stack ≠ [])
    (hres_pair : κ.resolvePoly? pairId false 62 = .ok r_pair)
    (hlay : r_pair.ty.layout? X86_64 = some (.Sized sz₁ al₁))
    (hinb : SpecInt.inBounds ba₁ .Unsigned (Target.ptrSize X86_64) = true)
    (hsz_inb : SpecInt.inBounds sz₁.bytes .Signed (Target.ptrSize X86_64) = true)
    (hnz : ba₁ ≠ 0)
    (hal_ok : al₁.isAligned ba₁ = true)
    (hinh : r_pair.pointee.inhabited = true)
    (hno : v₁.hasNoLoans = true) (hbot : v₁.hasNoBot = true)
    (huc : v₁.hasNoOuterUnsafeCell = true)
    (hadt : r_pair.pointee.freeze = true ∨ v₁.hasNoOuterAdt = true) :
    localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ∗
    localPlace X86_64 frame y id₂ ba₂ (.Ptr (.Ref .Mutable r_pair.pointee)) sz₂ al₂ ∗
    locOwn (GF := GF) γf (.alloc id₁) pairId v₁ ∗
    locOwn (GF := GF) γf (.alloc id₂) refMutPairId .bot ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F F self
        (.Assign (.Local ⟨mkName y⟩) (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable r_pair.pointee)))
        (fun th1 =>
          LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F th1 (.Load (.Local ⟨mkName x⟩))
            (fun mv mty => iprop(∃ (ℓ : Loan) (v_sh v_ret : LLBCVal),
              ⌜mty = r_pair.ty ∧ ShareRel v₁ v_sh ∧ ShareRel v_ret v_sh⌝ ∗
              (ℓ ↦addr stackPlace id₁ ba₁) ∗
              concretizesPoly κ pairId v_sh mv ∗
              ownValNoAddr κ γt pairId v_sh ∗
              locOwn (GF := GF) γf (.alloc id₁) pairId (.loanMut ℓ) ∗
              locOwn (GF := GF) γf (.alloc id₂) refMutPairId (.borrowMut ℓ v_ret)))) := by
  have hres_pair64 : κ.resolvePoly? pairId false 64 = .ok r_pair :=
    hFuel.step (by decide) (hFuel.step (by decide) hres_pair)
  have hpt_lay : r_pair.pointee.layout = .Sized sz₁ al₁ := by
    have hl := κ.resolvePoly?_layout hres_pair64
    have hsome : some r_pair.pointee.layout = some (.Sized sz₁ al₁) := hl.symm.trans hlay
    exact Option.some.inj hsome
  have hmeta : r_pair.pointee.layout.metaKind = .None := by
    rw [hpt_lay]; rfl
  have hpsz : pc.env.computeSize r_pair.pointee.layout (stackPlace id₁ ba₁).ptr.metadata = .ret sz₁ := by
    rw [hpt_lay]; rfl
  have hpal : pc.env.computeAlign r_pair.pointee.layout (stackPlace id₁ ba₁).ptr.metadata = .ret al₁ := by
    rw [hpt_lay]; rfl
  have hgp_ref : getPolyTy? pc.bundle refMutPairId = .ok (.Ref .Mutable pairId) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨rty_ref, hres_ref, href_ty, hsized_ref, hfrz_ref⟩ :=
    part2_resolve_refMutPair hpoly hFuel κ hres_pair hpt_lay
  have hres_ref_app :
      TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ refMutPairId) false 64 = .ok rty_ref :=
    (TyApp.resolve?_ofPoly pc κ refMutPairId false 64).trans hres_ref
  have hwf_pair : r_pair.ty.Wf X86_64 pc.env.prog := κ.resolvePoly?_ty_wf hres_pair64
  have hwf_ref : rty_ref.ty.Wf X86_64 pc.env.prog := κ.resolvePoly?_ty_wf hres_ref
  have hSh_pair : ShareablePoly κ pairId := pairId_shareable hpoly hadts κ
  have hCopy_pair : CopyPoly κ pairId := pairId_copy hpoly hadts κ hadtEnv
  have hShrCopy_pair : IsShrCopyApp κ (TyApp.ofPoly κ pairId) r_pair :=
    hCopy_pair.isShrCopyPoly hFuel κ hres_pair64
  obtain ⟨_, _, _, _, _, _, hnosafe_pair⟩ := resolvePoly?_pair_inv hpoly hadts κ hres_pair64
  have hno_outer : v₁.hasOuterLoan = false := by
    simpa using LLBCVal.not_hasOuterLoan_of_hasNoLoans hno
  have htr_pair : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly κ pairId) :=
    TyApp.traitRefsWf_ofPoly κ pairId
  have hnc_pair : TyAppNoCycleStubs (TyApp.ofPoly κ pairId) :=
    tyAppNoCycleStubs_ofPoly κ pairId
  have hres_pair_app :
      TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ pairId) false 64 = .ok r_pair :=
    (TyApp.resolve?_ofPoly pc κ pairId false 64).trans hres_pair64
  let Φ_stmt : Thread (BasicMem X86_64) → IProp GF := fun th1 =>
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F th1 (.Load (.Local ⟨mkName x⟩))
      (fun mv mty => iprop(∃ (ℓ : Loan) (v_sh v_ret : LLBCVal),
        ⌜mty = r_pair.ty ∧ ShareRel v₁ v_sh ∧ ShareRel v_ret v_sh⌝ ∗
        (ℓ ↦addr stackPlace id₁ ba₁) ∗
        concretizesPoly κ pairId v_sh mv ∗
        ownValNoAddr κ γt pairId v_sh ∗
        locOwn (GF := GF) γf (.alloc id₁) pairId (.loanMut ℓ) ∗
        locOwn (GF := GF) γf (.alloc id₂) refMutPairId (.borrowMut ℓ v_ret)))
  let P_stmt : IProp GF := iprop(
    localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ∗
    localPlace X86_64 frame y id₂ ba₂ (.Ptr (.Ref .Mutable r_pair.pointee)) sz₂ al₂ ∗
    locOwn (GF := GF) γf (.alloc id₁) pairId v₁ ∗
    locOwn (GF := GF) γf (.alloc id₂) refMutPairId .bot)
  iapply (lstmt_assign_loc_root hFuel hSemOwnWf κ γt γf SpawnOblig TermPost tid
    (F₁ := F) (F₂ := F) (F₃ := F) self (.Local ⟨mkName y⟩)
    (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable r_pair.pointee)) Φ_stmt P_stmt)
  iintro ⟨#Hloc_x, #Hloc_y, Hown1, Hown2⟩
  ihave Hloc_y_wp := lplace_local κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F := F)
    self frame y id₂ ba₂ (.Ptr (.Ref .Mutable r_pair.pointee)) sz₂ al₂ hcur $$ Hloc_y
  have hinfo_y_ent : localPlace X86_64 frame y id₂ ba₂ (.Ptr (.Ref .Mutable r_pair.pointee)) sz₂ al₂ ⊢@{IProp GF}
      alloc_info (T := X86_64) id₂ .Stack ba₂ sz₂ al₂ := by
    iintro H; iunfold localPlace at H; icases H with ⟨_, #Hi⟩; iexact Hi
  ihave #Hinfo_y := hinfo_y_ent $$ Hloc_y
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [Hown1 Hown2] Hloc_y_wp
  iintro %p_dst %ty_dst ⟨%hp_dst, %hty_dst⟩
  subst hp_dst hty_dst
  let Φ_addr : MrValue → MiniRust.Ty → IProp GF := fun mv_src ty_src => iprop(
    ∃ id pty ba sz₀ al₀ rty_dst v_old v_new,
      ⌜stackPlace id₂ ba₂ = stackPlace id ba ∧
        .Ptr (.Ref .Mutable r_pair.pointee) = rty_dst.ty ∧
        .Ptr (.Ref .Mutable r_pair.pointee) = ty_src ∧
        Target.WidePtrWf X86_64 ∧
        κ.resolvePoly? pty false 64 = .ok rty_dst ∧
        rty_dst.ty.Wf X86_64 pc.env.prog ∧
        (v_old = .bot ∨
          (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
            (rty_dst.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true))) ∧
        v_new.hasOuterLoan = false ∧
        v_new.hasNoBot = true ∧
        v_new.hasNoOuterUnsafeCell = true ∧
        rty_dst.pointee.layout.isSized = true ∧
        (rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)⌝ ∗
      alloc_info (T := X86_64) id .Stack ba sz₀ al₀ ∗
      locOwn (GF := GF) γf (.alloc id) pty v_old ∗
      concretizesPoly κ pty v_new mv_src ∗
      ownValNoAddr κ γt pty v_new ∗
      (locOwn (GF := GF) γf (.alloc id) pty v_new -∗ Φ_stmt self))
  iapply (lval_addrOf_twoPhase_reserved_fresh_cofinite hShareWf κ γt γf SpawnOblig NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) self (.Local ⟨mkName x⟩) r_pair.pointee [] Φ_addr
    iprop(localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ∗
      alloc_info (T := X86_64) id₂ .Stack ba₂ sz₂ al₂ ∗
      locOwn (GF := GF) γf (.alloc id₁) pairId v₁ ∗
      locOwn (GF := GF) γf (.alloc id₂) refMutPairId .bot))
  · iintro ⟨#Hlx, #Hinfo_y', Ho1, Ho2⟩
    ihave Hlx_wp := lplace_local κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F := F)
      self frame x id₁ ba₁ r_pair.ty sz₁ al₁ hcur $$ Hlx
    have hinfo_x_ent : localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ⊢@{IProp GF}
        alloc_info (T := X86_64) id₁ .Stack ba₁ sz₁ al₁ := by
      iintro H; iunfold localPlace at H; icases H with ⟨_, #Hi⟩; iexact Hi
    ihave #Hinfo_x := hinfo_x_ent $$ Hlx
    have hinb_ent_x : alloc_info (T := X86_64) id₁ .Stack ba₁ sz₁ al₁ ⊢@{IProp GF}
        live_place_inbounds X86_64 (stackPlace id₁ ba₁) sz₁ :=
      live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id₁ .Stack ba₁ sz₁ al₁
    ihave #Hinb_x := hinb_ent_x $$ Hinfo_x
    ihave Hacc := ownPlace_ptr_inbounds_alive_acc hFuel hSemOwnWf κ htr_pair hnc_pair
      hres_pair_app hlay γt (stackPlace id₁ ba₁) v₁ hno_outer hbot huc hadt $$ Hinb_x
    iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [Ho1 Ho2 Hacc] Hlx_wp
    iintro %p_sub %_ ⟨%hp_sub, %_⟩
    subst hp_sub
    iexists id₁, pairId, v₁, ba₁, sz₁, al₁, [], (TyApp.ofPoly κ pairId), v₁,
      refMutPairId, ((List.range κ.tyArgs.length).map .base),
      κ.constArgs, ((List.range κ.traitArgs.length).map .clause),
      pairId, rty_ref, sz₁, al₁
    isplitr [Ho1 Ho2 Hacc]
    · ipureintro
      refine ⟨hne, hinb, ?_, hpsz, hpal, hsz_inb, hnz, hal_ok, hinh,
        hSh_pair, hno, hbot, pairId_shareStepsApp_eq_zero hpoly hadts κ v₁,
        hgp_ref, hres_ref_app, href_ty⟩
      rw [hmeta]; trivial
    isplitr [Ho1 Ho2 Hacc]; · iexact Hinfo_x
    isplitr [Ho1 Ho2 Hacc]
    · iapply HasHolePlace_nil κ (TyApp.ofPoly κ pairId) (stackPlace id₁ ba₁) v₁
    isplitl [Ho1]; · iexact Ho1
    isplitl [Hacc]; · iexact Hacc
    iintro %ℓ %v_sh %v' ⟨_, %hrel₁, %hset⟩ #Haddr Hown1_shr Htok_shr #Hconc_res Hna_res
    have hv' : v' = .loanShr ℓ v_sh := by
      simp only [setHole, Option.some.injEq] at hset
      exact hset.symm
    subst hv'
    iexists id₂, refMutPairId, ba₂, sz₂, al₂, rty_ref, .bot, (.borrowRes ℓ)
    isplitr
    · ipureintro
      exact ⟨rfl, href_ty.symm, rfl, swapShowcase_widePtrWf, hres_ref, hwf_ref,
        Or.inl rfl, rfl, rfl, by simp [LLBCVal.hasNoOuterUnsafeCell], hsized_ref, Or.inl hfrz_ref⟩
    isplitr; · iexact Hinfo_y'
    isplitl [Ho2]; · iexact Ho2
    isplitr; · unfold concretizesPoly; dsimp only [TyApp.ofPoly]; iexact Hconc_res
    isplitl [Hna_res]; · unfold ownValNoAddr; dsimp only [TyApp.ofPoly]; iexact Hna_res
    iintro Hown2_res
    -- Step 2 & 3: Shared read of `x` during reservation, then in-place activation via `reorg_activateReserved_root`
    dsimp only [Φ_stmt]
    ihave Hrd := lval_copy_noSafePtrs_loanShr κ γt γf SpawnOblig TermPost tid (F₁ := F) (F₂ := F)
      self (.Local ⟨mkName x⟩)
      (fun mv mty => iprop(⌜mty = r_pair.ty⌝ ∗
        loanShrAppTok κ γt 1 ℓ (TyApp.ofPoly κ pairId) v_sh ∗
        concretizesPoly κ pairId v_sh mv ∗
        ownValNoAddr κ γt pairId v_sh))
      iprop(localPlace X86_64 frame x id₁ ba₁ r_pair.ty sz₁ al₁ ∗
        (ℓ ↦addr stackPlace id₁ ba₁) ∗
        loanShrAppTok κ γt 1 ℓ (TyApp.ofPoly κ pairId) v_sh)
      ?_ $$ [Htok_shr]
    · iintro ⟨#Hlx2, #Haddr2, Htok_s⟩
      ihave Hlx2_wp := lplace_local κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F := F)
        self frame x id₁ ba₁ r_pair.ty sz₁ al₁ hcur $$ Hlx2
      iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [Htok_s] Hlx2_wp
      iintro %p_rd %ty_rd ⟨%hp_rd, %hty_rd⟩
      subst hp_rd hty_rd
      iexists (1 : Qp), ℓ, (TyApp.ofPoly κ pairId), r_pair, v_sh
      isplitr
      · ipureintro; exact ⟨rfl, hwf_pair, hnosafe_pair, hShrCopy_pair⟩
      isplitr; · iexact Haddr2
      isplitl [Htok_s]; · iexact Htok_s
      iintro %mv Htok_s' #Hc_mv Hna_mv
      isplitr; · ipureintro; rfl
      isplitl [Htok_s']; · iexact Htok_s'
      isplitr; · unfold concretizesPoly; iexact Hc_mv
      unfold ownValNoAddr; iexact Hna_mv
    · isplitr; · iexact Hlx
      isplitr; · iexact Haddr
      iexact Htok_shr
    iapply (LValWP_lupd_r κ γt γf SpawnOblig TermPost tid (E := ⊤) (F₁ := F) (F₂ := F) (F₃ := F)) $$
      Hrd [Hown1_shr Hown2_res]
    iintro %mv %mty ⟨%hmty, Htok_s', #Hc_mv, Hna_mv⟩
    have hmask : unshareMaskPoly κ hShareWf pairId v_sh ⊆ (⊤ : CoPset) := by
      intro _ _; exact CoPset.mem_full
    irevert Htok_s'
    rw [← loanShrTok_eq_app]
    iintro Htok_s'
    ihave Hact := reorg_activateReserved_root κ hShareWf γt γf (E := ⊤) (F := F)
      hgp_ref hSh_pair hmask (pairId_unshareStepsApp_eq_zero hpoly hadts κ v_sh) $$
      Hown1_shr Hown2_res Htok_s'
    iapply (LUpd_mono κ γt γf) $$ [Hna_mv] Hact
    iintro ⟨%v_ret, %hrel₂, Hown1', Hown2'⟩
    iexists ℓ, v_sh, v_ret
    isplitr; · ipureintro; exact ⟨hmty, hrel₁, hrel₂⟩
    iframe Haddr Hc_mv Hna_mv Hown1' Hown2'
  · isplitr; · iexact Hloc_x
    isplitr; · iexact Hinfo_y
    iframe Hown1 Hown2

/-- **Part 2b — Polymorphic `Option<T>` Discriminant Read (Oracle-Parametric)**:
    Evaluates `.GetDiscriminant (.Local ⟨mkName x⟩)` on any polymorphic `MyOption<T>` (`optTv0Id`)
    stored in a stack slot, parametric over ANY semantic type `I` (`κ.tyArgs[0]? = some I`) and
    ANY oracle-chosen enum layout (including niche optimizations and arbitrary taggers), returning
    the discriminant integer and `concretizesPoly κ optTv0Id v (.Variant d data)`. -/
theorem showcase_poly_enum_getDiscriminant
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (frame : StackFrame (BasicMem X86_64))
    (x : Nat) (id : AllocId) (ba : Address) (sz₀ : Size) (al₀ : Align)
    (I : SemTyInterp X86_64 GF pc) (r_opt : ResolvedTy) (v : LLBCVal)
    (hI : κ.tyArgs[0]? = some I)
    (hres : κ.resolvePoly? optTv0Id false 64 = .ok r_opt)
    (hcur : self.curFrame = .ret frame)
    (hle : ∀ variants discr_ty disc size align,
      r_opt.ty = .Enum variants discr_ty disc size align →
      size.bytesNat ≤ sz₀.bytesNat ∧
      SpecInt.inBounds size.bytes .Signed (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ba .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds (ba + size.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (huc : v.hasNoOuterUnsafeCell = true)
    (hadt : r_opt.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    localPlace X86_64 frame x id ba r_opt.ty sz₀ al₀ ∗
    locOwn (GF := GF) γf (.alloc id) optTv0Id v ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self
        (.GetDiscriminant (.Local ⟨mkName x⟩))
        (fun mv mty => iprop(∃ (d : Int) (data : MrValue) (discr_ty : IntType),
          ⌜mv = .Int d ∧ mty = .Int discr_ty⌝ ∗
          locOwn (GF := GF) γf (.alloc id) optTv0Id v ∗
          concretizesPoly κ optTv0Id v (.Variant d data))) := by
  obtain ⟨variants, discr_ty, disc, size, align, henum, _, _, hwf⟩ :=
    resolvePoly?_opt_enum_inv hpoly hadts κ (.inl ⟨rfl, ⟨I, hI⟩⟩) hres
  obtain ⟨hle_sz, hsz_inb, hba_inb, hend_inb⟩ := hle variants discr_ty disc size align henum
  let Φ : MrValue → MiniRust.Ty → IProp GF := fun mv mty => iprop(
    ∃ (d : Int) (data : MrValue) (dty : IntType),
      ⌜mv = .Int d ∧ mty = .Int dty⌝ ∗
      locOwn (GF := GF) γf (.alloc id) optTv0Id v ∗
      concretizesPoly κ optTv0Id v (.Variant d data))
  let P : IProp GF := iprop(
    localPlace X86_64 frame x id ba r_opt.ty sz₀ al₀ ∗
    locOwn (GF := GF) γf (.alloc id) optTv0Id v)
  iapply (lval_getDiscriminant_loc_root hFuel hSemOwnWf κ γt γf SpawnOblig TermPost tid
    (F₁ := F) (F₂ := F) self (.Local ⟨mkName x⟩) Φ P)
  iintro ⟨#Hloc, Hown⟩
  ihave HlocWp := lplace_local κ γt γf SpawnOblig NoErrPost tid (E := ⊤) (F := F)
    self frame x id ba r_opt.ty sz₀ al₀ hcur $$ Hloc
  iunfold localPlace at Hloc
  icases Hloc with ⟨_, #Hinfo⟩
  ihave #Hinb₀ := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF)
    id .Stack ba sz₀ al₀ $$ Hinfo
  have hfit : Size.ZERO.raw + size.raw ≤ sz₀.raw := by
    simpa only [Size.bytesNat, Size.ZERO, Nat.zero_add] using hle_sz
  ihave #Hinb := live_place_inbounds_offset (T := X86_64) (GF := GF)
    ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩ sz₀ Size.ZERO size hfit $$ Hinb₀
  have hpo : placeOffset ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩ Size.ZERO = stackPlace id ba :=
    placeOffset_zero ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩ rfl
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [Hown] HlocWp
  iintro %p_sub %ty_sub ⟨%hp, %hty⟩
  iexists id, optTv0Id, v, ba, sz₀, al₀, r_opt, variants, discr_ty, disc, size, align
  isplitr [Hown]
  · ipureintro
    exact ⟨hp, hty, henum, hres, hwf, hle_sz, hsz_inb, hba_inb, hend_inb, hno, hbot, huc, hadt⟩
  isplitr [Hown]; · iexact Hinfo
  isplitr [Hown]; · rw [hp, ← hpo]; iexact Hinb
  iframe Hown
  iintro %d %data Hown' #Hconc
  iexists d, data, discr_ty
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hown' Hconc

/-- **Part 2b — Oracle-Parametric `match_option<T>` Branch Specification**:
    Directly exposes the verified `matchOptionPolySpec` at any `κ` with `κ.tyArgs[0]? = some I`
    under arbitrary oracle-chosen `MyOption<T>` enum layouts (discriminant `1` (`Some`) returns `1`;
    discriminant `≠ 1` (`None`) returns `0`). -/
theorem showcase_poly_enum_match_oracle_parametric
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (TermPost : TerminationInfo → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables)
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc sem) (fnName : FnName) (func : Function),
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func)
    (κ : InstCtx X86_64 GF pc sem) (I : SemTyInterp X86_64 GF pc)
    (hI : κ.tyArgs = [I]) (hc : κ.constArgs = []) (htr : κ.traitArgs = [])
    (fnName : FnName) (func : Function)
    (hkey : tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    ⊢@{IProp GF}
      lfn_spec pc TermPost func
        ((matchOptionPolySpec pc sem OptGuard).spec κ ⟨I, hI, hc, htr⟩) := by
  have hstd := hinst_opt κ fnName func hkey hfn
  iapply (matchOptionPolySpec_verified TermPost OptGuard hFuel hSemWf κ tbl func ⟨I, hI, hc, htr⟩ hstd)
  ipureintro; exact ⟨hpoly, hadts, hwide⟩

end Part2ReservedAndEnum

end LLBC.Showcases.PolySwapAndEnum
