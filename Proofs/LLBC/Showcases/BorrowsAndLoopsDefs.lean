import LLBC.Import.Meta
import Proofs.LLBC.AstWP
import Proofs.LLBC.AstTactics
import Proofs.LLBC.Reorg
import Proofs.LLBC.ReorgMut
import Proofs.LLBC.ImportedAdequacy

/-!
# Showcase: Structured LLBC AST Verification of `borrows.llbc` — Definitions, Oracle Proofs & Leaf Specs

Companion definitions and leaf-function specifications for
`Proofs/LLBC/Showcases/BorrowsAndLoops.lean`, verifying the Charon `0.1.340`
`Proofs/LLBC/Showcases/rust_borrows/borrows.llbc` crate 100% at the structured LLBC AST
level (`LAstWP` via `AstWP` & `AstTactics`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true)
  "Proofs/LLBC/Showcases/rust_borrows/borrows.llbc" as borrows

/-! ## Section 1: Concrete Types, Init/Oracle Proofs, `ProgCtx`, & `MonoTables` -/

section ConcreteTypesAndOracle

def u64IntTy : IntType := { signed := .Unsigned, size := { raw := 8 } }
def u64Ty : MiniRust.Ty := .Int u64IntTy
def i64IntTy : IntType := { signed := .Signed, size := { raw := 8 } }
def u8IntTy : IntType := { signed := .Unsigned, size := { raw := 1 } }
def unitTy : MiniRust.Ty := .Tuple [] { «end» := { raw := 0 }, align := { log2 := 0 }, packed_align := none } none
def sz0 : Specr.Size := { raw := 0 }
def al0 : Specr.Align := { log2 := 0 }
def sz1 : Specr.Size := { raw := 1 }
def sz8 : Specr.Size := { raw := 8 }
def al8 : Specr.Align := { log2 := 3 }
def sz16 : Specr.Size := { raw := 16 }

def u64Pointee : PointeeInfo :=
  { layout := .Sized sz8 al8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def refMutU64Ty : MiniRust.Ty := .Ptr (.Ref .Mutable u64Pointee)
def refShrU64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable u64Pointee)

def pairU64Ty : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, u64Ty), ({ raw := 8 }, u64Ty)]
    { «end» := sz16, align := al8, packed_align := none } none

def pairU64Pointee : PointeeInfo :=
  { layout := .Sized sz16 al8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def refMutPairU64Ty : MiniRust.Ty := .Ptr (.Ref .Mutable pairU64Pointee)
def refShrPairU64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable pairU64Pointee)

def tupleU64BoolTy : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, u64Ty), ({ raw := 8 }, .Bool)]
    { «end» := sz16, align := al8, packed_align := none } none

theorem borrowsMonoProg_initOk : borrowsMonoProg.InitOk X86_64 = true := by
  cbv

theorem borrows_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf
  rfl

private theorem except_unit_ok_of_isOk {e : Except String Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | error err => cases h
  | ok u => cases u; rfl

theorem borrowsBundle_oracleValid_aux
    (hcb : checkBundleOracle X86_64 borrowsMonoProg borrowsBundle = .ok ()) :
    OracleValid X86_64 borrowsMonoProg borrowsBundle :=
  MiniRust.Poly.checkBundleOracle_sound X86_64 borrowsMonoProg borrowsBundle hcb

theorem borrowsBundle_oracleValid :
    OracleValid X86_64 borrowsMonoProg borrowsBundle :=
  borrowsBundle_oracleValid_aux (by cbv)

theorem borrowsBundle_polyTysWf :
    BundlePolyTysWf X86_64 borrowsMonoProg borrowsBundle where
  target_wf := rfl
  int_wf it hit := by
    have hall : borrowsBundle.polyTypes.toList.all (fun p => match p with
        | .Int i => Target.validSize X86_64 i.size
        | _ => true) = true := by decide
    rw [List.all_eq_true] at hall
    exact hall (.Int it) hit
  dyn_trait_wf := by
    intro tid assocs isF isU assocT hd
    have hall : borrowsBundle.polyTypes.toList.all (fun p => match p with
        | .DynTrait .. => false
        | _ => true) = true := by decide
    rw [List.all_eq_true] at hall
    have hf := hall (.DynTrait tid assocs isF isU assocT) hd
    cases hf
  vtable_ptr_wf := by
    intro tid hv
    have hall : borrowsBundle.polyTypes.toList.all (fun p => match p with
        | .VTablePtr _ => false
        | _ => true) = true := by decide
    rw [List.all_eq_true] at hall
    have hf := hall (.VTablePtr tid) hv
    cases hf
  adt_vtable_wf := by
    intro adt tid hadt hpm
    have hall : borrowsBundle.adts.toList.all (fun a => match a.ptrMetadata with
        | some (.VTable _) => false
        | _ => true) = true := by decide
    rw [List.all_eq_true] at hall
    have hf := hall adt hadt
    rw [hpm] at hf
    cases hf
  pattern_wf := by
    intro base pat hp
    have hall : borrowsBundle.polyTypes.toList.all (fun p => match p with
        | .Pattern _ (some _) => false
        | _ => true) = true := by decide
    rw [List.all_eq_true] at hall
    have hf := hall (.Pattern base (some pat)) hp
    cases hf

theorem borrowsBundle_noCycleStubs : OracleNoCycleStubs borrowsBundle := by
  intro e he
  have hall : borrowsBundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem resolvePoly?_borrows_var0_elim {T : Type} [Target T] {b : PolyBundle}
    {env : MonoEnv} {r0 : ResolvedTy} {rest : List ResolvedTy} {r : ResolvedTy}
    (hgp : getPolyTy? b 0 = .ok (.TypeVar 0 0))
    (hty : env.tyArgs = r0 :: rest)
    (h : resolvePoly? T b env 0 false 64 = .ok r) :
    r.ty = r0.ty ∧ r.pointee = r0.pointee := by
  unfold resolvePoly? at h
  rw [hgp] at h
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h
  rw [hty] at h
  have hget : (r0 :: rest)[0]? = some r0 := rfl
  rw [hget] at h
  dsimp only at h
  cases hpo : r0.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem resolvePoly?_borrows_var1_elim {T : Type} [Target T] {b : PolyBundle}
    {env : MonoEnv} {r0 r1 : ResolvedTy} {rest : List ResolvedTy} {r : ResolvedTy}
    (hgp : getPolyTy? b 1 = .ok (.TypeVar 0 1))
    (hty : env.tyArgs = r0 :: r1 :: rest)
    (h : resolvePoly? T b env 1 false 64 = .ok r) :
    r.ty = r1.ty ∧ r.pointee = r1.pointee := by
  unfold resolvePoly? at h
  rw [hgp] at h
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h
  rw [hty] at h
  have hget : (r0 :: r1 :: rest)[1]? = some r1 := rfl
  rw [hget] at h
  dsimp only at h
  cases hpo : r1.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem borrows_fresh_getPolyTy0 :
    getPolyTy? borrowsBundle.withFreshClosures 0 = .ok (.TypeVar 0 0) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem borrows_fresh_getPolyTy1 :
    getPolyTy? borrowsBundle.withFreshClosures 1 = .ok (.TypeVar 0 1) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem borrows_getPolyTy0 :
    getPolyTy? borrowsBundle 0 = .ok (.TypeVar 0 0) := rfl

private theorem borrows_getPolyTy1 :
    getPolyTy? borrowsBundle 1 = .ok (.TypeVar 0 1) := rfl

private theorem resolvePoly?_typeVar_parents_irrel {b : PolyBundle} {id idx : Nat}
    (hg : getPolyTy? b id = .ok (.TypeVar 0 idx)) (eEnv : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 b eEnv id false 64 =
      MiniRust.Poly.resolvePoly? X86_64 b { eEnv with traitArgParents := [] } id false 64 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hg]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]

private theorem rTys_len_of_matchesKeyDestructCompat {entry : OracleEntry} {declId : Nat}
    {rTys : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : entry.matchesKeyDestructCompat declId (rTys.map (·.ty)) mConsts
      (rTys.map (·.pointee)) rTraits (rTys.map (·.isPointeeOnly))
      (normNicheTrees (rTys.map (·.nicheTree)))
      (normDynAssocs (rTys.map (·.dynAssocs)))
      (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
      (rTys.map (·.dynAssocValKeys))
      (rTys.map (·.nominalKey))
      (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = true) :
    rTys.length = entry.typeArgs.length := by
  unfold OracleEntry.matchesKeyDestructCompat at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hteq : entry.typeArgs = rTys.map (·.ty) := h.1.1.1.1.1.1.1.1.1.1.2
  rw [hteq, List.length_map]

private theorem borrows_poly_adts_clauses_ok (declId : Nat) (ncl : Nat)
    (hall : borrowsBundle.polyTypes.toList.all (fun p => match p with
      | .Adt d _ _ trs => if d == declId then trs.length == ncl else true
      | _ => true) = true) :
    ∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ borrowsBundle.polyTypes.toList →
      trArgs.length = ncl := by
  intro tArgs cArgs trArgs hmem
  rw [List.all_eq_true] at hall
  have h := hall (.Adt declId tArgs cArgs trArgs) hmem
  simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact h

private theorem borrows_oracle_entries_eq :
    borrowsBundle.oracle.entries =
      [ borrowsBundle.oracle.entries[0]'(by decide),
        borrowsBundle.oracle.entries[1]'(by decide),
        borrowsBundle.oracle.entries[2]'(by decide),
        borrowsBundle.oracle.entries[3]'(by decide) ] := by
  rfl

private theorem borrows_resolvedTraitRefWf_builtin0 :
    ResolvedTraitRefWf X86_64 borrowsMonoProg (.Builtin 0 [] false) := by
  unfold ResolvedTraitRefWf ResolvedTraitRefAll
  intro p hp; cases hp

private theorem borrows_resolvedTraitRefWf_noop :
    ResolvedTraitRefWf X86_64 borrowsMonoProg .NoopDestruct := by
  unfold ResolvedTraitRefWf ResolvedTraitRefAll
  trivial

theorem borrowsBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 borrowsMonoProg borrowsBundle declId := by
  intro declId adt hadt
  rcases declId with _ | _ | _ | _ | k
  · -- declId = 0 (Tuple0)
    have hadt0 : adt = borrowsBundle.adts[0] := by cases hadt; rfl
    subst hadt0
    refine ⟨borrows_poly_adts_clauses_ok 0 0 (by decide), ?_⟩
    intro entry hmem hdecl
    rw [borrows_oracle_entries_eq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨rfl, rfl, rfl, ⟨rfl, fun _ _ _ hfid => by cases hfid⟩, ?_, ?_, ?_⟩
      · intro tr htr
        have hnil : (borrowsBundle.oracle.entries[0]'(by decide)).resolvedTraitArgs = [] := rfl
        rw [hnil] at htr; cases htr
      · intro da hda
        have hnil : (borrowsBundle.oracle.entries[0]'(by decide)).typeArgDynAssocs = [] := rfl
        rw [hnil] at hda; cases hda
      · intro _ _ _ _ _ _ _ _ _ fid _ _ hfid
        cases hfid
    all_goals cases hdecl
  · -- declId = 1 (Pair)
    have hadt1 : adt = borrowsBundle.adts[1] := by cases hadt; rfl
    subst hadt1
    refine ⟨borrows_poly_adts_clauses_ok 1 2 (by decide), ?_⟩
    intro entry hmem hdecl
    rw [borrows_oracle_entries_eq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · cases hdecl
    · refine ⟨rfl, rfl, rfl, ⟨by decide, fun eEnv _ fid hfid => by
          change fid ∈ [0, 0] at hfid
          rcases List.mem_cons.mp hfid with rfl | h
          · exact resolvePoly?_typeVar_parents_irrel borrows_fresh_getPolyTy0 eEnv
          · rw [List.mem_singleton.mp h]; exact resolvePoly?_typeVar_parents_irrel borrows_fresh_getPolyTy0 eEnv⟩,
        ?_, ?_, ?_⟩
      · intro tr htr
        have htrs : (borrowsBundle.oracle.entries[1]'(by decide)).resolvedTraitArgs =
            [ResolvedTraitRef.Builtin 0 [] false, .NoopDestruct] := rfl
        rw [htrs] at htr
        rcases List.mem_cons.mp htr with rfl | htr
        · exact borrows_resolvedTraitRefWf_builtin0
        · rcases List.mem_cons.mp htr with rfl | htr
          · exact borrows_resolvedTraitRefWf_noop
          · cases htr
      · intro da hda
        have hnil : (borrowsBundle.oracle.entries[1]'(by decide)).typeArgDynAssocs = [] := rfl
        rw [hnil] at hda; cases hda
      · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
        have hlen1 : rTys.length = 1 := (rTys_len_of_matchesKeyDestructCompat hcompat).trans rfl
        rcases rTys with _ | ⟨r0, _ | _⟩ <;> simp at hlen1
        have hfid0 : fid = 0 := by
          change fid ∈ [0, 0] at hfid
          rcases List.mem_cons.mp hfid with rfl | hfid
          · rfl
          · exact List.mem_singleton.mp hfid
        subst hfid0
        have hrtys' : ∃ r0', rTys' = [r0'] ∧ r0'.ty = r0.ty ∧ r0'.pointee = r0.pointee :=
          ⟨_, rfl, rfl, rfl⟩
        rcases hrtys' with ⟨r0', hr0'eq, ht0', hp0'⟩
        have h_ent : entryEnv.tyArgs = [r0'] := hr0'eq
        obtain ⟨ht1, hp1⟩ := resolvePoly?_borrows_var0_elim borrows_fresh_getPolyTy0 h_ent hr₁
        obtain ⟨ht2, hp2⟩ := resolvePoly?_borrows_var0_elim borrows_getPolyTy0 rfl hr₂
        exact ⟨ht1.trans (ht0'.trans ht2.symm), hp1.trans (hp0'.trans hp2.symm)⟩
    all_goals cases hdecl
  · -- declId = 2 (Maybe)
    have hadt2 : adt = borrowsBundle.adts[2] := by cases hadt; rfl
    subst hadt2
    refine ⟨borrows_poly_adts_clauses_ok 2 2 (by decide), ?_⟩
    intro entry hmem hdecl
    rw [borrows_oracle_entries_eq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · cases hdecl
    · cases hdecl
    · refine ⟨rfl, rfl, rfl, ⟨by decide, fun eEnv _ fid hfid => by
          rcases hfid with ⟨vn, vd, fs, hmv, hmf⟩
          change (vn, vd, fs) ∈ [("Nothing", 0, []), ("Just", 1, [0])] at hmv
          rcases List.mem_cons.mp hmv with ⟨rfl, rfl, rfl⟩ | hmv
          · cases hmf
          · obtain ⟨rfl, rfl, rfl⟩ := List.mem_singleton.mp hmv
            rw [List.mem_singleton.mp hmf]
            exact resolvePoly?_typeVar_parents_irrel borrows_fresh_getPolyTy0 eEnv⟩,
        ?_, ?_, ?_⟩
      · intro tr htr
        have htrs : (borrowsBundle.oracle.entries[2]'(by decide)).resolvedTraitArgs =
            [ResolvedTraitRef.Builtin 0 [] false, .NoopDestruct] := rfl
        rw [htrs] at htr
        rcases List.mem_cons.mp htr with rfl | htr
        · exact borrows_resolvedTraitRefWf_builtin0
        · rcases List.mem_cons.mp htr with rfl | htr
          · exact borrows_resolvedTraitRefWf_noop
          · cases htr
      · intro da hda
        have hnil : (borrowsBundle.oracle.entries[2]'(by decide)).typeArgDynAssocs = [] := rfl
        rw [hnil] at hda; cases hda
      · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
        have hlen1 : rTys.length = 1 := (rTys_len_of_matchesKeyDestructCompat hcompat).trans rfl
        rcases rTys with _ | ⟨r0, _ | _⟩ <;> simp at hlen1
        have hfid0 : fid = 0 := by
          rcases hfid with ⟨vn, vd, fs, hmemv, hmemf⟩
          change (vn, vd, fs) ∈ [("Nothing", 0, []), ("Just", 1, [0])] at hmemv
          rcases List.mem_cons.mp hmemv with ⟨rfl, rfl, rfl⟩ | hmemv
          · cases hmemf
          · obtain ⟨rfl, rfl, rfl⟩ := List.mem_singleton.mp hmemv
            exact List.mem_singleton.mp hmemf
        subst hfid0
        have hrtys' : ∃ r0', rTys' = [r0'] ∧ r0'.ty = r0.ty ∧ r0'.pointee = r0.pointee :=
          ⟨_, rfl, rfl, rfl⟩
        rcases hrtys' with ⟨r0', hr0'eq, ht0', hp0'⟩
        have h_ent : entryEnv.tyArgs = [r0'] := hr0'eq
        obtain ⟨ht1, hp1⟩ := resolvePoly?_borrows_var0_elim borrows_fresh_getPolyTy0 h_ent hr₁
        obtain ⟨ht2, hp2⟩ := resolvePoly?_borrows_var0_elim borrows_getPolyTy0 rfl hr₂
        exact ⟨ht1.trans (ht0'.trans ht2.symm), hp1.trans (hp0'.trans hp2.symm)⟩
    · cases hdecl
  · -- declId = 3 (Tuple2)
    have hadt3 : adt = borrowsBundle.adts[3] := by cases hadt; rfl
    subst hadt3
    refine ⟨borrows_poly_adts_clauses_ok 3 3 (by decide), ?_⟩
    intro entry hmem hdecl
    rw [borrows_oracle_entries_eq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · cases hdecl
    · cases hdecl
    · cases hdecl
    · refine ⟨rfl, rfl, rfl, ⟨by decide, fun eEnv _ fid hfid => by
          change fid ∈ [0, 1] at hfid
          rcases List.mem_cons.mp hfid with rfl | h
          · exact resolvePoly?_typeVar_parents_irrel borrows_fresh_getPolyTy0 eEnv
          · rw [List.mem_singleton.mp h]; exact resolvePoly?_typeVar_parents_irrel borrows_fresh_getPolyTy1 eEnv⟩,
        ?_, ?_, ?_⟩
      · intro tr htr
        have htrs : (borrowsBundle.oracle.entries[3]'(by decide)).resolvedTraitArgs =
            [ResolvedTraitRef.Builtin 0 [] false, .NoopDestruct, .NoopDestruct] := rfl
        rw [htrs] at htr
        rcases List.mem_cons.mp htr with rfl | htr
        · exact borrows_resolvedTraitRefWf_builtin0
        · rcases List.mem_cons.mp htr with rfl | htr
          · exact borrows_resolvedTraitRefWf_noop
          · rcases List.mem_cons.mp htr with rfl | htr
            · exact borrows_resolvedTraitRefWf_noop
            · cases htr
      · intro da hda
        have hnil : (borrowsBundle.oracle.entries[3]'(by decide)).typeArgDynAssocs = [] := rfl
        rw [hnil] at hda; cases hda
      · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
        have hlen2 : rTys.length = 2 := (rTys_len_of_matchesKeyDestructCompat hcompat).trans rfl
        rcases rTys with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> simp at hlen2
        have hrtys' : ∃ r0' r1', rTys' = [r0', r1'] ∧ r0'.ty = r0.ty ∧ r0'.pointee = r0.pointee ∧
            r1'.ty = r1.ty ∧ r1'.pointee = r1.pointee :=
          ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
        rcases hrtys' with ⟨r0', r1', hr01eq, ht0', hp0', ht1', hp1'⟩
        have h_ent : entryEnv.tyArgs = [r0', r1'] := hr01eq
        change fid ∈ [0, 1] at hfid
        rcases List.mem_cons.mp hfid with rfl | hfid
        · obtain ⟨ht1, hp1⟩ := resolvePoly?_borrows_var0_elim borrows_fresh_getPolyTy0 h_ent hr₁
          obtain ⟨ht2, hp2⟩ := resolvePoly?_borrows_var0_elim borrows_getPolyTy0 rfl hr₂
          exact ⟨ht1.trans (ht0'.trans ht2.symm), hp1.trans (hp0'.trans hp2.symm)⟩
        · have hfid1 : fid = 1 := List.mem_singleton.mp hfid
          subst hfid1
          obtain ⟨ht1, hp1⟩ := resolvePoly?_borrows_var1_elim borrows_fresh_getPolyTy1 h_ent hr₁
          obtain ⟨ht2, hp2⟩ := resolvePoly?_borrows_var1_elim borrows_getPolyTy1 rfl hr₂
          exact ⟨ht1.trans (ht1'.trans ht2.symm), hp1.trans (hp1'.trans hp2.symm)⟩
  · -- declId ≥ 4
    exfalso
    unfold findAdt? at hadt
    have hadts : borrowsBundle.adts.toList =
        [ borrowsBundle.adts[0]'(by decide), borrowsBundle.adts[1]'(by decide),
          borrowsBundle.adts[2]'(by decide), borrowsBundle.adts[3]'(by decide) ] := rfl
    rw [← Array.find?_toList, hadts] at hadt
    have hids : (borrowsBundle.adts[0]'(by decide)).id = 0 ∧
        (borrowsBundle.adts[1]'(by decide)).id = 1 ∧
        (borrowsBundle.adts[2]'(by decide)).id = 2 ∧
        (borrowsBundle.adts[3]'(by decide)).id = 3 := ⟨rfl, rfl, rfl, rfl⟩
    simp only [List.find?, hids.1, hids.2.1, hids.2.2.1, hids.2.2.2] at hadt
    have h0 : (0 == k + 4) = false := beq_false_of_ne (by omega)
    have h1 : (1 == k + 4) = false := beq_false_of_ne (by omega)
    have h2 : (2 == k + 4) = false := beq_false_of_ne (by omega)
    have h3 : (3 == k + 4) = false := beq_false_of_ne (by omega)
    rw [h0, h1, h2, h3] at hadt
    cases hadt

def borrowsTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 borrowsBundle borrowsMonoProg

/-! ## Section 2: `BundleFuelStable`, Layout/WF Helpers, & Concrete Declarations -/

section ConcreteDeclsAndHelpers

theorem borrows_u64_layout : u64Ty.layout? X86_64 = some (.Sized sz8 al8) := by decide
theorem borrows_bool_layout : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized sz1 al0) := by decide
theorem borrows_unit_layout : unitTy.layout? X86_64 = some (.Sized sz0 al0) := by decide
theorem borrows_pairU64_layout : pairU64Ty.layout? X86_64 = some (.Sized sz16 al8) := by decide
theorem borrows_tupleU64Bool_layout : tupleU64BoolTy.layout? X86_64 = some (.Sized sz16 al8) := by decide
theorem borrows_refMutU64_layout : refMutU64Ty.layout? X86_64 = some (.Sized sz8 al8) := by decide
theorem borrows_refShrU64_layout : refShrU64Ty.layout? X86_64 = some (.Sized sz8 al8) := by decide
theorem borrows_refMutPairU64_layout : refMutPairU64Ty.layout? X86_64 = some (.Sized sz8 al8) := by decide
theorem borrows_refShrPairU64_layout : refShrPairU64Ty.layout? X86_64 = some (.Sized sz8 al8) := by decide

theorem borrows_u64_wf (prog : Program) : u64Ty.Wf X86_64 prog := by
  unfold Ty.Wf u64Ty u64IntTy Ty.checkWf IntType.checkWf; rfl

theorem borrows_bool_wf (prog : Program) : MiniRust.Ty.Bool.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf; rfl

theorem borrows_unit_wf (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy; cbv

theorem borrows_pairU64_wf (prog : Program) : pairU64Ty.Wf X86_64 prog := by
  unfold Ty.Wf pairU64Ty u64Ty u64IntTy; cbv

theorem borrows_tupleU64Bool_wf (prog : Program) : tupleU64BoolTy.Wf X86_64 prog := by
  unfold Ty.Wf tupleU64BoolTy u64Ty u64IntTy; cbv

theorem borrows_refMutU64_wf (prog : Program) : refMutU64Ty.Wf X86_64 prog := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, refMutU64Ty, u64Pointee, PointeeInfo.checkWf,
    LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf, Target.validSize]
  rfl

theorem borrows_refShrU64_wf (prog : Program) : refShrU64Ty.Wf X86_64 prog := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, refShrU64Ty, u64Pointee, PointeeInfo.checkWf,
    LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf, Target.validSize]
  rfl

theorem borrows_refMutPairU64_wf (prog : Program) : refMutPairU64Ty.Wf X86_64 prog := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, refMutPairU64Ty, pairU64Pointee, PointeeInfo.checkWf,
    LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf, Target.validSize]
  rfl

theorem borrows_refShrPairU64_wf (prog : Program) : refShrPairU64Ty.Wf X86_64 prog := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, refShrPairU64Ty, pairU64Pointee, PointeeInfo.checkWf,
    LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf, Target.validSize]
  rfl

def swapU64Fd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[0]'(by decide)).get (by decide)
def swapPairByValFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[1]'(by decide)).get (by decide)
def swapPairFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[2]'(by decide)).get (by decide)
def chooseMutFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[3]'(by decide)).get (by decide)
def incChosenFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[4]'(by decide)).get (by decide)
def mutReborrowLoopFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[5]'(by decide)).get (by decide)
def unwrapOrFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[6]'(by decide)).get (by decide)
def splitSharedSumFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[7]'(by decide)).get (by decide)
def mainFd : MiniRust.LLBC.FunDecl := (borrowsCrate.funDecls[8]'(by decide)).get (by decide)

def swapU64Pf : PolyFunction := borrowsBundle.functions[0]'(by decide)
def swapPairByValPf : PolyFunction := borrowsBundle.functions[1]'(by decide)
def swapPairPf : PolyFunction := borrowsBundle.functions[2]'(by decide)
def chooseMutPf : PolyFunction := borrowsBundle.functions[3]'(by decide)
def incChosenPf : PolyFunction := borrowsBundle.functions[4]'(by decide)
def mutReborrowLoopPf : PolyFunction := borrowsBundle.functions[5]'(by decide)
def unwrapOrPf : PolyFunction := borrowsBundle.functions[6]'(by decide)
def splitSharedSumPf : PolyFunction := borrowsBundle.functions[7]'(by decide)
def mainPf : PolyFunction := borrowsBundle.functions[8]'(by decide)

def mainMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 0⟩).get (by decide)
def swapU64Mfn : Function := (borrowsMonoProg.functions.get ⟨mkName 1⟩).get (by decide)
def incChosenMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 2⟩).get (by decide)
def swapPairU64Mfn : Function := (borrowsMonoProg.functions.get ⟨mkName 3⟩).get (by decide)
def splitSharedSumMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 4⟩).get (by decide)
def mutReborrowLoopMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 5⟩).get (by decide)
def unwrapOrMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 6⟩).get (by decide)
def addOverflowMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 7⟩).get (by decide)
def printMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 8⟩).get (by decide)
def chooseMutMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 9⟩).get (by decide)
def subOverflowMfn : Function := (borrowsMonoProg.functions.get ⟨mkName 10⟩).get (by decide)

theorem borrows_u64_bringInBounds_of_bounds {x : Int} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    u64IntTy.bringInBounds x = x := by
  unfold IntType.bringInBounds Specr.SpecInt.bringInBounds u64IntTy
  simp [Specr.Size.isZero]
  exact Int.emod_eq_of_lt hx0 hx1

theorem borrows_u64_canRepresent_int {x : Int} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    u64IntTy.canRepresent x = true := by
  unfold IntType.canRepresent Specr.SpecInt.inBounds
  have hnz : u64IntTy.size.isZero = false := rfl
  rw [hnz]
  simp only [Bool.not_false, Bool.true_and, beq_iff_eq]
  exact (borrows_u64_bringInBounds_of_bounds hx0 hx1).symm

theorem borrows_u64_canRepresent (x : Nat) (hx : x < 2 ^ 64) :
    u64IntTy.canRepresent (Int.ofNat x) = true :=
  borrows_u64_canRepresent_int (Int.natCast_nonneg x)
    (by simp only [Int.ofNat_eq_natCast]; exact_mod_cast hx)

private theorem getPolyTy?_borrows_ge22 (o : LayoutOracle) (k : Nat) :
    getPolyTy? { borrowsBundle with oracle := o } (k + 22) =
      Except.error s!"invalid PolyTyId {k + 22}" := by
  unfold getPolyTy?
  have hlt : ¬(k + 22 < ({ borrowsBundle with oracle := o } : PolyBundle).polyTypes.size) := by
    change ¬(k + 22 < 22); omega
  simp [hlt]; rfl

private theorem getTraitRefDef?_borrows_ge9 (o : LayoutOracle) (k : Nat) :
    getTraitRefDef? { borrowsBundle with oracle := o } (k + 9) =
      Except.error s!"invalid TraitRefId {k + 9}" := by
  unfold getTraitRefDef?
  have hlt : ¬(k + 9 < ({ borrowsBundle with oracle := o } : PolyBundle).traitRefs.size) := by
    change ¬(k + 9 < 9); omega
  simp [hlt]; rfl

private def borrowsAdt0Decl : PolyAdtDecl :=
  { id := 0, name := "Tuple0", numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
    isUnsafeCell := false, isBox := false, isGlobalAlloc := false, isTuple := true,
    isPhantomPinned := false, isUnsafePinned := false, isPhantomData := false,
    unpinRule := .Always true, unsafeUnpinRule := .Structural, freezeRule := .Always true,
    ptrMetadata := some .None,
    repr := { reprAlgo := .Rust, alignModif := none, transparent := false, explicitDiscrType := none },
    enumDiscrTy := none, paramByVal? := some [], destructClauseMask := some [],
    kind := .Struct [] }

private def borrowsAdt1Decl : PolyAdtDecl :=
  { id := 1, name := "borrows::Pair", numTypeVars := 1, numConstVars := 0, numTraitClauses := 2,
    isUnsafeCell := false, isBox := false, isGlobalAlloc := false, isTuple := false,
    isPhantomPinned := false, isUnsafePinned := false, isPhantomData := false,
    unpinRule := .Structural, unsafeUnpinRule := .Structural, freezeRule := .Structural,
    ptrMetadata := some .None,
    repr := { reprAlgo := .Rust, alignModif := none, transparent := false, explicitDiscrType := none },
    enumDiscrTy := none, paramByVal? := some [true], destructClauseMask := some [false, true],
    kind := .Struct [0, 0],
    traitClauseSpecs := [(0, [0], []), (1, [0], [])] }

private def borrowsAdt2Decl : PolyAdtDecl :=
  { id := 2, name := "borrows::Maybe", numTypeVars := 1, numConstVars := 0, numTraitClauses := 2,
    isUnsafeCell := false, isBox := false, isGlobalAlloc := false, isTuple := false,
    isPhantomPinned := false, isUnsafePinned := false, isPhantomData := false,
    unpinRule := .Structural, unsafeUnpinRule := .Structural, freezeRule := .Structural,
    ptrMetadata := some .None,
    repr := { reprAlgo := .Rust, alignModif := none, transparent := false, explicitDiscrType := none },
    enumDiscrTy := some { signed := .Signed, size := { raw := 8 } },
    enumDiscrIsPtrSized := true,
    paramByVal? := some [true], destructClauseMask := some [false, true],
    kind := .Enum [("Nothing", 0, []), ("Just", 1, [0])],
    traitClauseSpecs := [(0, [0], []), (1, [0], [])] }

private def borrowsAdt3Decl : PolyAdtDecl :=
  { id := 3, name := "Tuple2", numTypeVars := 2, numConstVars := 0, numTraitClauses := 3,
    isUnsafeCell := false, isBox := false, isGlobalAlloc := false, isTuple := true,
    isPhantomPinned := false, isUnsafePinned := false, isPhantomData := false,
    unpinRule := .Structural, unsafeUnpinRule := .Structural, freezeRule := .Structural,
    ptrMetadata := some (.InheritFrom 1),
    repr := { reprAlgo := .Rust, alignModif := none, transparent := false, explicitDiscrType := none },
    enumDiscrTy := none, paramByVal? := some [true, true], destructClauseMask := some [false, true, true],
    kind := .Struct [0, 1],
    traitClauseSpecs := [(0, [0], []), (1, [0], []), (1, [1], [])] }

private theorem findAdt?_borrows_0 (o : LayoutOracle) :
    findAdt? { borrowsBundle with oracle := o } 0 = Except.ok borrowsAdt0Decl := rfl
private theorem findAdt?_borrows_1 (o : LayoutOracle) :
    findAdt? { borrowsBundle with oracle := o } 1 = Except.ok borrowsAdt1Decl := rfl
private theorem findAdt?_borrows_2 (o : LayoutOracle) :
    findAdt? { borrowsBundle with oracle := o } 2 = Except.ok borrowsAdt2Decl := rfl
private theorem findAdt?_borrows_3 (o : LayoutOracle) :
    findAdt? { borrowsBundle with oracle := o } 3 = Except.ok borrowsAdt3Decl := rfl

private theorem except_ok_bind_eq {ε α β : Type} (a : α) (f : α → Except ε β) :
    Except.bind (Except.ok a) f = f a := rfl

private theorem except_match_toOption_congr {ε α β : Type} (m : Except ε α) (f₁ f₂ : α → Except ε β)
    (hf : ∀ a, (f₁ a).toOption = (f₂ a).toOption) :
    (Except.bind m f₁).toOption = (Except.bind m f₂).toOption := by
  cases m with
  | error _ => rfl
  | ok a => exact hf a

private theorem except_match_toOption_none {ε α β : Type} (m : Except ε α) (f : α → Except ε β)
    (hf : ∀ a, (f a).toOption = none) :
    (Except.bind m f).toOption = none := by
  cases m with
  | error _ => rfl
  | ok a => exact hf a

private theorem if_toOption_none {P : Prop} [Decidable P] {ε α : Type} {a b : Except ε α}
    (ha : a.toOption = none) (hb : b.toOption = none) :
    (if P then a else b).toOption = none := by
  split <;> assumption

private theorem except_bind_toOption_eq_of_toOption_eq {ε α β : Type} {x₁ x₂ : Except ε α} (f : α → Except ε β)
    (h : x₁.toOption = x₂.toOption) :
    (x₁ >>= f).toOption = (x₂ >>= f).toOption := by
  cases x₁ <;> cases x₂ <;> simp [Except.toOption, bind, Except.bind] at h ⊢
  rw [h]

private theorem resolvePoly?_borrows_base_succ (o : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id : PolyTyId)
    (hget : id = 0 ∨ id = 1 ∨ id = 5 ∨ id = 6 ∨ id = 11 ∨ id = 14 ∨ id = 21 ∨ 22 ≤ id)
    (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo 1 nst nnt := by
  rcases hget with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 0 = Except.ok (.TypeVar 0 0) := rfl; rw [h]; rfl
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 1 = Except.ok (.TypeVar 0 1) := rfl; rw [h]; rfl
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 5 = Except.ok (.Int u64IntTy) := rfl; rw [h]; rfl
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 6 = Except.ok .Bool := rfl; rw [h]; rfl
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 11 = Except.ok (.Int u8IntTy) := rfl; rw [h]; rfl
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 14 = Except.ok (.Int i64IntTy) := rfl; rw [h]; rfl
  · unfold MiniRust.Poly.resolvePoly?; have h : getPolyTy? { borrowsBundle with oracle := o } 21 = Except.ok .Never := rfl; rw [h]; rfl
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, id = m + 22 := ⟨id - 22, (Nat.sub_add_cancel hge).symm⟩
    unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_borrows_ge22]; rfl

private theorem resolveTraitRefWithParents?_borrows_succ (o : LayoutOracle) (env : MonoEnv)
    (tid : TraitRefId) (k : Nat) :
    resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env tid (k + 2) =
      resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env tid 2 := by
  have h0 (k' : Nat) :
      resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 0 (k' + 1) =
        resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 0 1 := by
    unfold resolveTraitRefWithParents?
    have h : getTraitRefDef? { borrowsBundle with oracle := o } 0 = Except.ok (.BuiltinOrAuto 3 false [] [] none false) := rfl
    rw [h]; rfl
  match tid with
  | 0 => exact (h0 (k + 1)).trans (h0 1).symm
  | 1 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 1 = Except.ok (.TraitImpl 3 4 [] [] []) := rfl; rw [h]; rfl
  | 2 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 2 = Except.ok (.BuiltinOrAuto 1 true [] [] none false) := rfl; rw [h]; rfl
  | 3 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 3 = Except.ok (.TraitImpl 4 4 [] [] []) := rfl; rw [h]; rfl
  | 4 =>
    unfold resolveTraitRefWithParents?
    have h : getTraitRefDef? { borrowsBundle with oracle := o } 4 = Except.ok (.BuiltinOrAuto 0 false [0] [] none false) := rfl
    rw [h]; dsimp only [bind, Except.bind, Pure.pure, Except.pure, List.filterMap, List.mapM, List.mapM.loop]
    rw [h0 k]
  | 5 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 5 = Except.ok (.Clause 0 0 0) := rfl; rw [h]; rfl
  | 6 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 6 = Except.ok (.Clause 0 1 1) := rfl; rw [h]; rfl
  | 7 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 7 = Except.ok (.Clause 0 2 1) := rfl; rw [h]; rfl
  | 8 => unfold resolveTraitRefWithParents?; have h : getTraitRefDef? { borrowsBundle with oracle := o } 8 = Except.ok (.TraitImpl 0 2 [] [] []) := rfl; rw [h]; rfl
  | n + 9 => unfold resolveTraitRefWithParents?; rw [getTraitRefDef?_borrows_ge9 o n]; rfl

private theorem resolvePoly?_borrows_d1_succ (o : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id : PolyTyId)
    (hid : id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨ id = 12 ∨ id = 13 ∨ id = 15 ∨ id = 17 ∨ id = 19 ∨ id = 20)
    (k : Nat) (nst nnt : Bool) :
    (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo (k + 3) nst nnt).toOption =
      (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo 3 nst nnt).toOption := by
  have hb (e : MonoEnv) (a : Bool) (pid : PolyTyId)
      (hp : pid = 0 ∨ pid = 1 ∨ pid = 5 ∨ pid = 6 ∨ pid = 11 ∨ pid = 14 ∨ pid = 21 ∨ 22 ≤ pid)
      (ns nn : Bool) :
      MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } e pid a (k + 2) ns nn =
        MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } e pid a 2 ns nn :=
    (resolvePoly?_borrows_base_succ o e a pid hp (k + 1) ns nn).trans
      (resolvePoly?_borrows_base_succ o e a pid hp 1 ns nn).symm
  have htr (tid : TraitRefId) :
      resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env tid (k + 2) =
        resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env tid 2 :=
    resolveTraitRefWithParents?_borrows_succ o env tid k
  rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 2: Ref Mut 0
    apply congrArg Except.toOption
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 2 = Except.ok (.Ref .Mutable 0) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hb env true 0 (Or.inl rfl) false false]
  · -- 3: Adt 0 [] [] []
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 3 = Except.ok (.Adt 0 [] [] []) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_0 o]
    simp only [except_ok_bind_eq, borrowsAdt0Decl, List.zipIdx_nil, List.forIn_nil, Pure.pure, Except.pure, List.map_nil]
    have hchk0 : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Always true == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Always true == PolyUnpinRule.Unknown))) = false := rfl
    simp only [hchk0, Bool.false_eq_true, ↓reduceIte]
    cases o.lookup? 0 [] [] [] [] [] (normNicheTrees [])
        (normDynAssocs []) (normDynAssocArgKeysList []) [] []
        (normRawMarkers []) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · apply if_toOption_none <;> rfl
      · apply if_toOption_none <;> rfl
    | some entry => rfl
  · -- 4: Ref Shr 0
    apply congrArg Except.toOption
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 4 = Except.ok (.Ref .Immutable 0) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hb env true 0 (Or.inl rfl) false false]
  · -- 7: Ref Mut 5
    apply congrArg Except.toOption
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 7 = Except.ok (.Ref .Mutable 5) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hb env true 5 (Or.inr (Or.inr (Or.inl rfl))) false false]
  · -- 8: Adt 1 [0] [] [5, 6]
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 8 = Except.ok (.Adt 1 [0] [] [5, 6]) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_1 o]
    have hchkS : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))) = false := rfl
    simp only [except_ok_bind_eq, borrowsAdt1Decl, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, bind, Pure.pure, Except.pure,
      hchkS, Bool.false_eq_true, ↓reduceIte, hb env _ 0 (Or.inl rfl) _ true, htr 5, htr 6]
    apply except_match_toOption_congr; intro rTys
    apply except_match_toOption_congr; intro trPair
    cases o.lookup? 1 (rTys.map (·.ty)) [] (rTys.map (·.pointee)) trPair.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs))) (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · apply except_match_toOption_none; intro _
        apply if_toOption_none
        · apply except_match_toOption_none; intro _; split <;> rfl
        · split <;> rfl
      · apply except_match_toOption_none; intro _
        apply if_toOption_none
        · apply except_match_toOption_none; intro _; split <;> rfl
        · split <;> rfl
    | some entry =>
      simp only [hb _ false 0 (Or.inl rfl) true false]
  · -- 9: Adt 1 [0] [] [5, 7]
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 9 = Except.ok (.Adt 1 [0] [] [5, 7]) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_1 o]
    have hchkS : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))) = false := rfl
    simp only [except_ok_bind_eq, borrowsAdt1Decl, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, bind, Pure.pure, Except.pure,
      hchkS, Bool.false_eq_true, ↓reduceIte, hb env _ 0 (Or.inl rfl) _ true, htr 5, htr 7]
    apply except_match_toOption_congr; intro rTys
    apply except_match_toOption_congr; intro trPair
    cases o.lookup? 1 (rTys.map (·.ty)) [] (rTys.map (·.pointee)) trPair.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs))) (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · apply except_match_toOption_none; intro _
        apply if_toOption_none
        · apply except_match_toOption_none; intro _; split <;> rfl
        · split <;> rfl
      · apply except_match_toOption_none; intro _
        apply if_toOption_none
        · apply except_match_toOption_none; intro _; split <;> rfl
        · split <;> rfl
    | some entry =>
      simp only [hb _ false 0 (Or.inl rfl) true false]
  · -- 12: Adt 3 [5, 6] [] [4, 2, 2]
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 12 = Except.ok (.Adt 3 [5, 6] [] [4, 2, 2]) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_3 o]
    have hchkS : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))) = false := rfl
    simp only [except_ok_bind_eq, borrowsAdt3Decl, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, bind, Pure.pure, Except.pure,
      hchkS, Bool.false_eq_true, ↓reduceIte,
      hb env _ 5 (Or.inr (Or.inr (Or.inl rfl))) _ true,
      hb env _ 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ true, htr 4, htr 2]
    apply except_match_toOption_congr; intro rTys
    apply except_match_toOption_congr; intro trPair
    cases o.lookup? 3 (rTys.map (·.ty)) [] (rTys.map (·.pointee)) trPair.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs))) (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · repeat (first | (apply except_match_toOption_none; intro _) | apply if_toOption_none | rfl)
      · repeat (first | (apply except_match_toOption_none; intro _) | apply if_toOption_none | rfl)
    | some entry =>
      simp only [hb _ false 0 (Or.inl rfl) true false,
        hb _ false 1 (Or.inr (Or.inl rfl)) true false]
  · -- 13: Adt 2 [5] [] [4, 2]
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 13 = Except.ok (.Adt 2 [5] [] [4, 2]) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_2 o]
    have hchkS : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))) = false := rfl
    simp only [except_ok_bind_eq, borrowsAdt2Decl, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, bind, Pure.pure, Except.pure,
      hchkS, Bool.false_eq_true, ↓reduceIte,
      hb env _ 5 (Or.inr (Or.inr (Or.inl rfl))) _ true, htr 4, htr 2]
    apply except_match_toOption_congr; intro rTys
    apply except_match_toOption_congr; intro trPair
    cases o.lookup? 2 (rTys.map (·.ty)) [] (rTys.map (·.pointee)) trPair.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs))) (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · repeat (first | (apply except_match_toOption_none; intro _) | apply if_toOption_none | rfl)
      · repeat (first | (apply except_match_toOption_none; intro _) | apply if_toOption_none | rfl)
    | some entry =>
      simp only [hb _ false 0 (Or.inl rfl) true false]
  · -- 15: Adt 1 [5] [] [4, 2]
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 15 = Except.ok (.Adt 1 [5] [] [4, 2]) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_1 o]
    have hchkS : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))) = false := rfl
    simp only [except_ok_bind_eq, borrowsAdt1Decl, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, bind, Pure.pure, Except.pure,
      hchkS, Bool.false_eq_true, ↓reduceIte,
      hb env _ 5 (Or.inr (Or.inr (Or.inl rfl))) _ true, htr 4, htr 2]
    apply except_match_toOption_congr; intro rTys
    apply except_match_toOption_congr; intro trPair
    cases o.lookup? 1 (rTys.map (·.ty)) [] (rTys.map (·.pointee)) trPair.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs))) (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · repeat (first | (apply except_match_toOption_none; intro _) | apply if_toOption_none | rfl)
      · repeat (first | (apply except_match_toOption_none; intro _) | apply if_toOption_none | rfl)
    | some entry =>
      simp only [hb _ false 0 (Or.inl rfl) true false]
  · -- 17: Ref Shr 5
    apply congrArg Except.toOption
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 17 = Except.ok (.Ref .Immutable 5) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hb env true 5 (Or.inr (Or.inr (Or.inl rfl))) false false]
  · -- 19: RawPtr 11
    apply congrArg Except.toOption
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 19 = Except.ok (.RawPtr 11) := rfl
    have hm : resolveMetaKind? X86_64 { borrowsBundle with oracle := o } env 11 (k + 2) =
        resolveMetaKind? X86_64 { borrowsBundle with oracle := o } env 11 2 := by
      unfold resolveMetaKind?; have h11 : getPolyTy? { borrowsBundle with oracle := o } 11 = Except.ok (.Int u8IntTy) := rfl; rw [h11]; rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hm]
  · -- 20: Adt 3 [0, 6] [] [5, 7, 2]
    unfold MiniRust.Poly.resolvePoly?
    have hg : getPolyTy? { borrowsBundle with oracle := o } 20 = Except.ok (.Adt 3 [0, 6] [] [5, 7, 2]) := rfl
    rw [hg]; dsimp only [bind]; simp only [except_ok_bind_eq]; rw [findAdt?_borrows_3 o]
    have hchkS : Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == PolyUnpinRule.Unknown)
          (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == PolyUnpinRule.Unknown))) = false := rfl
    simp only [except_ok_bind_eq, borrowsAdt3Decl, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, bind, Pure.pure, Except.pure,
      hchkS, Bool.false_eq_true, ↓reduceIte,
      hb env _ 0 (Or.inl rfl) _ true,
      hb env _ 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ true, htr 5, htr 7, htr 2]
    apply except_match_toOption_congr; intro rTys
    apply except_match_toOption_congr; intro trPair
    cases o.lookup? 3 (rTys.map (·.ty)) [] (rTys.map (·.pointee)) trPair.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs))) (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · apply except_match_toOption_none; intro _
        apply if_toOption_none
        · apply except_match_toOption_none; intro _; split <;> rfl
        · split <;> rfl
      · apply except_match_toOption_none; intro _
        apply if_toOption_none
        · apply except_match_toOption_none; intro _; split <;> rfl
        · split <;> rfl
    | some entry =>
      simp only [hb _ false 0 (Or.inl rfl) true false,
        hb _ false 1 (Or.inr (Or.inl rfl)) true false]

private theorem resolvePoly?_borrows_step_id (o : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id m : Nat) (nst nnt : Bool) :
    (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo (m + 4) nst nnt).toOption =
      (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo 4 nst nnt).toOption := by
  have hb (pid : PolyTyId)
      (hp : pid = 0 ∨ pid = 1 ∨ pid = 5 ∨ pid = 6 ∨ pid = 11 ∨ pid = 14 ∨ pid = 21 ∨ 22 ≤ pid) :
      (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env pid allowPo (m + 4) nst nnt).toOption =
        (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env pid allowPo 4 nst nnt).toOption :=
    congrArg Except.toOption <|
      (resolvePoly?_borrows_base_succ o env allowPo pid hp (m + 3) nst nnt).trans
        (resolvePoly?_borrows_base_succ o env allowPo pid hp 3 nst nnt).symm
  have hd1 (pid : PolyTyId)
      (hp : pid = 2 ∨ pid = 3 ∨ pid = 4 ∨ pid = 7 ∨ pid = 8 ∨ pid = 9 ∨ pid = 12 ∨ pid = 13 ∨ pid = 15 ∨ pid = 17 ∨ pid = 19 ∨ pid = 20) :
      (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env pid allowPo (m + 4) nst nnt).toOption =
        (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env pid allowPo 4 nst nnt).toOption :=
    (resolvePoly?_borrows_d1_succ o env allowPo pid hp (m + 1) nst nnt).trans
      (resolvePoly?_borrows_d1_succ o env allowPo pid hp 1 nst nnt).symm
  match id with
  | 0 | 1 | 5 | 6 | 11 | 14 | 21 => exact hb _ (by simp)
  | 2 | 3 | 4 | 7 | 8 | 9 | 12 | 13 | 15 | 17 | 19 | 20 => exact hd1 _ (by simp)
  | 10 =>
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 10 = Except.ok (.Ref .Mutable 9) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    exact except_bind_toOption_eq_of_toOption_eq _ <|
      (resolvePoly?_borrows_d1_succ o env true 9 (by simp) m false false).trans
        (resolvePoly?_borrows_d1_succ o env true 9 (by simp) 0 false false).symm
  | 16 =>
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 16 = Except.ok (.Ref .Immutable 15) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    exact except_bind_toOption_eq_of_toOption_eq _ <|
      (resolvePoly?_borrows_d1_succ o env true 15 (by simp) m false false).trans
        (resolvePoly?_borrows_d1_succ o env true 15 (by simp) 0 false false).symm
  | 18 =>
    unfold MiniRust.Poly.resolvePoly?; have hg : getPolyTy? { borrowsBundle with oracle := o } 18 = Except.ok (.Ref .Mutable 15) := rfl
    rw [hg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    exact except_bind_toOption_eq_of_toOption_eq _ <|
      (resolvePoly?_borrows_d1_succ o env true 15 (by simp) m false false).trans
        (resolvePoly?_borrows_d1_succ o env true 15 (by simp) 0 false false).symm
  | k + 22 => exact hb (k + 22) (by right; right; right; right; right; right; right; exact Nat.le_add_left 22 k)

theorem borrowsBundle_fuelStable (o : LayoutOracle) :
    BundleFuelStable X86_64 { borrowsBundle with oracle := o } := by
  intro env id allowPo fuel nst nnt r hge hres
  obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 4 := ⟨fuel - 4, by omega⟩
  have hopt : (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo (m + 4 + 1) nst nnt).toOption =
      (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo (m + 4) nst nnt).toOption := by
    rw [show m + 4 + 1 = (m + 1) + 4 from by omega,
      resolvePoly?_borrows_step_id o env allowPo id (m + 1) nst nnt,
      ← resolvePoly?_borrows_step_id o env allowPo id m nst nnt]
  rw [hres] at hopt
  cases h1 : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env id allowPo (m + 4 + 1) nst nnt with
  | error _ => rw [h1] at hopt; cases hopt
  | ok r' => rw [h1] at hopt; injection hopt with h_eq; rw [h_eq]

theorem borrows_u64_noSafePtrs : u64Ty.hasNoSafePtrs = true := by cbv
theorem borrows_bool_noSafePtrs : MiniRust.Ty.Bool.hasNoSafePtrs = true := by cbv
theorem borrows_unit_noSafePtrs : unitTy.hasNoSafePtrs = true := by cbv
theorem borrows_tupleU64Bool_noSafePtrs : tupleU64BoolTy.hasNoSafePtrs = true := by cbv
theorem borrows_pairU64_noSafePtrs : pairU64Ty.hasNoSafePtrs = true := by cbv

theorem borrows_u64_withOverflow : u64IntTy.withOverflow X86_64 = .ret tupleU64BoolTy := by cbv

end ConcreteDeclsAndHelpers

end ConcreteTypesAndOracle

/-! ## Section 3: Leaf Shim Specifications (`minirust_print`, `add_with_overflow`, `sub_with_overflow`) -/

section ShimSpecs

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

noncomputable def printSpec (env : GlobalEnv (BasicMem X86_64)) (x : UInt64) (s : String) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), u64Ty)]⌝ ∗ output_is env.stdout s)
  Post := fun _ rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ toString x.toNat ++ "\n"))

/-- Verified specification for the synthesized 1-BB foreign harness shim `minirust_print`
    (`printMfn`), appending `toString x.toNat ++ "\n"` to `stdout`. -/
theorem printMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = borrowsMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x : UInt64) (s : String) :
    ⊢@{IProp GF} lfn_spec pc TermPost printMfn (printSpec pc.env x s) := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec
  imodintro
  iapply (lfn_wp_of_LCfgWP κ0 TermPost printMfn (printSpec pc.env x s))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold printSpec at Hpre
  icases Hpre with ⟨%hargs, Hout⟩
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = MiniRust.unitTy := by
    have h0 : printMfn.locals.get printMfn.ret = some MiniRust.unitTy := by cbv
    rw [h0] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    have hszal0' : sz0 = Size.ZERO ∧ al0 = Align.ONE := by
      rw [show MiniRust.unitTy = unitTy from rfl, borrows_unit_layout] at hlay0
      exact LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm)
    rcases hszal0' with ⟨rfl, rfl⟩
    have hret_print : printMfn.ret = ⟨mkName 0⟩ := rfl
    have hargs_print : printMfn.args = [⟨mkName 1⟩] := rfl
    rw [hret_print, hargs_print] at hperm
    irevert Hargs_fr
    rw [hargs_print, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro ⟨Harg1, _⟩
    iunfold live_frame_arg_pts at Harg1
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have haty1 : aty1 = u64Ty := by
      have h1 : printMfn.locals.get ⟨mkName 1⟩ = some u64Ty := by cbv
      rw [hfn] at hfty1; rw [h1] at hfty1; exact (Option.some.inj hfty1).symm
    subst haty1
    have hszal1 : sz1 = sz8 ∧ al1 = al8 := by
      rw [borrows_u64_layout] at hlay1; exact LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm)
    rcases hszal1 with ⟨rfl, rfl⟩
    let bb0 : BasicBlock := {
      statements := [.Validate (.Local ⟨mkName 1⟩) true]
      terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩)
      kind := .Regular
    }
    let bb1 : BasicBlock := { statements := [], terminator := .Return, kind := .Regular }
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by
      rw [hfn, hnb]; rfl
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by
      rw [hns]; rfl
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    icases stackSlotTok_extract_info id1 .Stack ba1 sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    icases stackSlotTok_extract_info id0 .Stack ba0 Size.ZERO Align.ONE $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some u64Ty := by rw [hfn]; cbv
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some unitTy := by rw [hfn]; cbv
    have Hlp1 : alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 callee_fr 1 id1 ba1 u64Ty sz8 al8 := by
      unfold localPlace
      iintro H
      isplitr
      · ipureintro; exact ⟨hfty1', hget1⟩
      · iexact H
    ihave #Hlp1_val := Hlp1 $$ Hinfo1
    have hstk_assoc : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by simp
    rw [hstk_assoc]
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext
    have Hval_step :
        iprop(live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty ∗
          output_is pc.env.stdout s ∗
          live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          stackSlotTok X86_64 id0 .Stack ba0 Size.ZERO Align.ONE ∗
          stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 ∗
          live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
          (∀ ret_val caller_th',
            ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
            (printSpec pc.env x s).Post γt ret_val -∗
            NaPool γt F -∗
            live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗
            threadWP pc.env TermPost tid caller_th')) ⊢@{IProp GF}
        LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
          (.Validate (.Local ⟨mkName 1⟩) true)
          (fun th1 => iprop(∃ init1 fr1,
            ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
              { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        (.Local ⟨mkName 1⟩) true _ _ ?_
      iintro ⟨Hp1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
      ihave #Hlp1_val := Hlp1 $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        callee_fr 1 id1 ba1 u64Ty sz8 al8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1_val
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hp1 Hout Htok0 Hun0 Htok1 HdstU Hcont] Hpl1
      iintro %p_v %ty_v ⟨%hp_v, %hty_v⟩; subst hp_v hty_v
      iexists (.Int (Int.ofNat x.toNat))
      isplitr
      · ipureintro
        exact ⟨hpc ▸ borrows_u64_wf _, borrows_widePtrWf, borrows_u64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩
      isplitl [Hp1]; · dsimp only [stackPlace]; iexact Hp1
      iintro Hp1
      iexists callers ++ [caller_fr], callee_fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
      have hbb0_1 : fr1.func.blocks.get fr1.next_block = some bb0 := hbb0
      have heq0_1 : (fr1.next_stmt == bb0.statements.len) = true := by dsimp only [fr1]; rw [hns]; rfl
      have Hlp1_1 : alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ⊢@{IProp GF}
          localPlace X86_64 fr1 1 id1 ba1 u64Ty sz8 al8 := Hlp1
      have Hlp0_1 : alloc_info (T := X86_64) id0 .Stack ba0 Size.ZERO Align.ONE ⊢@{IProp GF}
          localPlace X86_64 fr1 0 id0 ba0 MiniRust.unitTy Size.ZERO Align.ONE := by
        unfold localPlace
        iintro H
        isplitr
        · ipureintro; exact ⟨hfty0', hget0⟩
        · iexact H
      iapply (lcfg_intrinsic_printStdout borrows_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up bb0 [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩
        hbb0_1 heq0_1 rfl (hpc ▸ borrows_unit_wf _) s
        iprop(output_is pc.env.stdout s ∗
          live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty ∗
          stackSlotTok X86_64 id0 .Stack ba0 Size.ZERO Align.ONE ∗
          stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 ∗
          live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
          (∀ ret_val caller_th',
            ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
            (printSpec pc.env x s).Post γt ret_val -∗
            NaPool γt F -∗
            live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗
            threadWP pc.env TermPost tid caller_th')))
      · iintro ⟨Hout, Hun0, Hp1, Htok0, Htok1, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id1 .Stack ba1 sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
        icases stackSlotTok_extract_info id0 .Stack ba0 Size.ZERO Align.ONE $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
        ihave #Hlp1_fr1 := Hlp1_1 $$ Hinfo1'
        ihave #Hlp0_fr1 := Hlp0_1 $$ Hinfo0'
        let th1 : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
        ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th1 fr1 0 id0 ba0
          MiniRust.unitTy Size.ZERO Align.ONE (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp0_fr1
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hpl0
        iintro %rp %rt ⟨%hrp, %hrt⟩; subst hrp hrt
        ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
          (F := F) th1 fr1 1 id1 ba1 u64Ty sz8 al8 (.own 1) (.Int (Int.ofNat x.toNat))
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) (hpc ▸ borrows_u64_wf _) borrows_u64_noSafePtrs $$ Hlp1_fr1 Hp1
        iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
          (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _
          iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th1
              (.Load (.Local ⟨mkName 1⟩)) (fun mv mty =>
                iprop(⌜mv = .Int (Int.ofNat x.toNat) ∧ mty = u64Ty⌝ ∗
                  live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty)) ∗
            output_is pc.env.stdout s ∗
            live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
            stackSlotTok X86_64 id0 .Stack ba0 Size.ZERO Align.ONE ∗
            stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 ∗
            live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
            (∀ ret_val caller_th',
              ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
                Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
              (printSpec pc.env x s).Post γt ret_val -∗
              NaPool γt F -∗
              live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗
              threadWP pc.env TermPost tid caller_th')) ?_)
        · iintro ⟨Hlv1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hout Hun0 Htok0 Htok1 HdstU Hcont] Hlv1
          iintro %mv %mty ⟨⟨%hmv, %hmty⟩, Hp1⟩; subst hmv hmty
          ihave Hnil := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th1 $$ []
          · itrivial
          iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hnil
          iintro %evalArgs %heval; subst heval
          isplitr
          · ipureintro; refine ⟨rfl, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
            subst hp; exact Or.inl ⟨Int.ofNat x.toNat, rfl⟩
          isplitl [Hout]; · iexact Hout
          isplitl [Hun0]; · iexact Hun0
          iintro %th4 %hjmp Hout' Hret_pts
          have hth4_eq : th4 =
              { stack := (callers ++ [caller_fr]) ++ [fr1.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := up } := by
            have h := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up ⟨mkName 1⟩
            rw [h] at hjmp; exact ITree.ret.inj hjmp.symm
          subst hth4_eq
          let fr2 := fr1.jumpToBlock ⟨mkName 1⟩
          have hbb1 : fr2.func.blocks.get fr2.next_block = some bb1 := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; rfl
          have heq1 : (fr2.next_stmt == bb1.statements.len) = true := rfl
          have hloc0_2 : fr2.locals.get fr2.func.ret = some ⟨ba0, some (id0, ())⟩ := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hget0
          have hperm2 : fr2.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; exact hperm
          obtain ⟨pref, suff, hentries2⟩ := List.append_of_mem (hperm2.mem_iff.mpr (List.mem_cons_self ..))
          have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] (pref ++ suff) :=
            ((hperm2.symm.trans (by rw [hentries2])).trans List.perm_middle).cons_inv
          have hDeref : (emp : IProp GF) ⊢@{IProp GF}
              WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
                langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
            iintro _
            have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env unitValue MiniRust.unitTy) := by
              unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
            iapply IrisITree.wpi_wand
            · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
                pc.env unitValue MiniRust.unitTy borrows_unit_noSafePtrs)
              istop; exact hvu
            · iintro %u _; cases u; itrivial
          have hret_fr2 : fr2.func.ret = ⟨mkName 0⟩ := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hret_print
          rw [← hret_fr2] at hentries2
          rw [List.append_assoc]
          have hfr2_eq : fr1.jumpToBlock ⟨mkName 1⟩ = fr2 := rfl
          have hstk2 : ([caller_fr] ++ [fr2] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr2] := rfl
          rw [hfr2_eq, hstk2]
          iapply (lcfg_return_live borrows_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F)
            caller_fr fr2 callers up bb1 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩
            MiniRust.unitTy unitValue pref suff iprop(emp) hbb1 heq1 rfl hpop
            (by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; cbv) hloc0_2 hentries2
            (hpc ▸ borrows_unit_wf _) hDeref)
          isplitr; · itrivial
          isplitl [Htok0]
          · iexists id0, Size.ZERO, Align.ONE
            isplitr; · (ipureintro; exact ⟨rfl, borrows_unit_layout⟩)
            iexact Htok0
          isplitl [Hret_pts]; · (irevert Hret_pts; dsimp only [stackPlace]; iintro Hret_pts; iexact Hret_pts)
          isplitl [Htok1 Hp1]
          · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr2.func) hperm_rest).mp
            dsimp only [listSep]
            isplitl [Htok1 Hp1]
            · iunfold live_local_slot_res
              iexists id1, sz8, al8, u64Ty
              isplitr; · (ipureintro; exact ⟨by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; cbv, borrows_u64_layout, rfl⟩)
              isplitl [Htok1]; · iexact Htok1
              iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty)
              dsimp only [stackPlace]; iexact Hp1
            · itrivial
          isplitl [HdstU]; · iexact HdstU
          iintro _ Hpool Hcaller_pts
          iapply Hcont $$ [] [Hout'] Hpool Hcaller_pts
          · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
          · iunfold printSpec
            isplitr; · (ipureintro; rfl)
            have hout : (output_is pc.env.stdout (s ++ evalPrintOutput [(.Int (Int.ofNat x.toNat), u64Ty)]) : IProp GF) =
                output_is pc.env.stdout (s ++ toString x.toNat ++ "\n") := by
              simp [evalPrintOutput, String.append_assoc, Int.repr]
            rw [← hout]; iexact Hout'
        · iframe Hlv1 Hout Hun0 Htok0 Htok1 HdstU Hcont
      · inext; iframe Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont
    iapply Hval_step
    have hsp1 : ({ ptr := ThinPointer.widen ⟨ba1, some (id1, ())⟩ none, aligned := true } : MrPlace) =
        stackPlace id1 ba1 := rfl
    irevert Hp1; dsimp only; rw [hsp1]; iintro Hp1
    have hsp0 : ({ ptr := ThinPointer.widen ⟨ba0, some (id0, ())⟩ none, aligned := true } : MrPlace) =
        stackPlace id0 ba0 := rfl
    irevert Hun0; rw [hsp0]; iintro Hun0
    iframe Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont

@[reducible] def ovRawInt (iop : IntBinOpWithOverflow) (l r : Int) : Int :=
  match iop with
  | .Add => l + r
  | .Sub => l - r
  | .Mul => l * r

@[reducible] def ovRaw (iop : IntBinOpWithOverflow) (x y : UInt64) : Int :=
  ovRawInt iop (Int.ofNat x.toNat) (Int.ofNat y.toNat)

private theorem lval_binOp_intWithOverflow_ov {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem X86_64)) (op : IntBinOpWithOverflow) (left right : ValueExpr)
    (Φ : MrValue → MiniRust.Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ l r int_ty ty,
              ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                int_ty.withOverflow X86_64 = .ret (ty : MiniRust.Ty)⌝ ∗
              let raw := ovRawInt op l r
              Φ (.Tuple [.Int (int_ty.bringInBounds raw), .Bool (!int_ty.canRepresent raw)]) ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.IntWithOverflow op) left right) Φ := by
  cases op <;>
  · refine lval_binOp_intWithOverflow κ γt γf SpawnOblig TermPost tid (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) self _ left right Φ P ?_
    dsimp only [ovRawInt] at hstep
    exact hstep

def intWithOverflowSpec (iop : IntBinOpWithOverflow) (x y : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), u64Ty), (.Int (Int.ofNat y.toNat), u64Ty)]⌝)
  Post := fun _ rv =>
    let raw := ovRaw iop x y
    iprop(⌜rv = .Tuple [.Int (u64IntTy.bringInBounds raw), .Bool (!u64IntTy.canRepresent raw)]⌝)

/-- Parametric specification for the 1-BB integer-with-overflow intrinsic shim (`iop : IntBinOpWithOverflow`)
    on `u64`, returning `(bringInBounds (ovRaw iop x y), !canRepresent (ovRaw iop x y))`. -/
theorem intWithOverflowMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = borrowsMonoProg) (TermPost : TerminationInfo → IProp GF)
    (mfn : Function) (iop : IntBinOpWithOverflow)
    (hstart_m : mfn.start = ⟨mkName 0⟩)
    (hret : mfn.ret = ⟨mkName 0⟩)
    (hargs_m : mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩])
    (hl0 : mfn.locals.get ⟨mkName 0⟩ = some tupleU64BoolTy)
    (hl1 : mfn.locals.get ⟨mkName 1⟩ = some u64Ty)
    (hl2 : mfn.locals.get ⟨mkName 2⟩ = some u64Ty)
    (hbb0_m : mfn.blocks.get ⟨mkName 0⟩ = some {
      statements := [
        .Validate (.Local ⟨mkName 1⟩) true,
        .Validate (.Local ⟨mkName 2⟩) true,
        .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))
      ]
      terminator := .Return
      kind := .Regular
    })
    (x y : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn (intWithOverflowSpec (GF := GF) iop x y) := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec
  imodintro
  iapply (lfn_wp_of_LCfgWP κ0 TermPost mfn (intWithOverflowSpec (GF := GF) iop x y))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold intWithOverflowSpec at Hpre
  icases Hpre with %hargs
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = tupleU64BoolTy := by
    rw [hret, hl0] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    have hszal0 : sz0 = sz16 ∧ al0 = al8 := by
      rw [borrows_tupleU64Bool_layout] at hlay0
      exact LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm)
    rcases hszal0 with ⟨rfl, rfl⟩
    rw [hret, hargs_m] at hperm
    irevert Hargs_fr
    rw [hargs_m, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro ⟨Harg1, Harg2, _⟩
    iunfold live_frame_arg_pts at Harg1 Harg2
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    icases Harg2 with ⟨%id2, %sz2, %al2, %aty2, %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have haty1 : aty1 = u64Ty := by rw [hfn, hl1] at hfty1; exact (Option.some.inj hfty1).symm
    have haty2 : aty2 = u64Ty := by rw [hfn, hl2] at hfty2; exact (Option.some.inj hfty2).symm
    subst haty1 haty2
    have hszal1 : sz1 = sz8 ∧ al1 = al8 := by
      rw [borrows_u64_layout] at hlay1; exact LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm)
    have hszal2 : sz2 = sz8 ∧ al2 = al8 := by
      rw [borrows_u64_layout] at hlay2; exact LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm)
    rcases hszal1 with ⟨rfl, rfl⟩
    rcases hszal2 with ⟨rfl, rfl⟩
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2; subst hprov2
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    let bb0 : BasicBlock := {
      statements := [
        .Validate (.Local ⟨mkName 1⟩) true,
        .Validate (.Local ⟨mkName 2⟩) true,
        .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))
      ]
      terminator := .Return
      kind := .Regular
    }
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by
      rw [hfn, hnb, hstart_m]; exact hbb0_m
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget2 : callee_fr.locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some tupleU64BoolTy := by rw [hfn]; exact hl0
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some u64Ty := by rw [hfn]; exact hl1
    have hfty2' : callee_fr.func.locals.get ⟨mkName 2⟩ = some u64Ty := by rw [hfn]; exact hl2
    have hsp0 : ({ ptr := ThinPointer.widen ⟨ba0, some (id0, ())⟩ none, aligned := true } : MrPlace) =
        stackPlace id0 ba0 := rfl
    have hsp1 : ({ ptr := ThinPointer.widen ⟨ba1, some (id1, ())⟩ none, aligned := true } : MrPlace) =
        stackPlace id1 ba1 := rfl
    have hsp2 : ({ ptr := ThinPointer.widen ⟨ba2, some (id2, ())⟩ none, aligned := true } : MrPlace) =
        stackPlace id2 ba2 := rfl
    irevert Hun0 Hp1 Hp2; dsimp only; rw [hsp0, hsp1, hsp2]; iintro Hun0 Hp1 Hp2
    have hstk_assoc : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by simp
    rw [hstk_assoc]
    -- Step 1: Validate (.Local 1) true
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by
      rw [hns]; rfl
    let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
    let fr2 : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := fr1.next_stmt + 1 }
    have Hlp1_mk : alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 callee_fr 1 id1 ba1 u64Ty sz8 al8 := by
      unfold localPlace
      iintro H
      isplitr
      · ipureintro; exact ⟨hfty1', hget1⟩
      · iexact H
    have Hlp2_mk : alloc_info (T := X86_64) id2 .Stack ba2 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr1 2 id2 ba2 u64Ty sz8 al8 := by
      unfold localPlace
      iintro H
      isplitr
      · ipureintro; exact ⟨hfty2', hget2⟩
      · iexact H
    have Hlp0'_mk : alloc_info (T := X86_64) id0 .Stack ba0 sz16 al8 ⊢@{IProp GF}
        localPlace X86_64 fr2 0 id0 ba0 tupleU64BoolTy sz16 al8 := by
      unfold localPlace
      iintro H
      isplitr
      · ipureintro; exact ⟨hfty0', hget0⟩
      · iexact H
    have Hlp1'_mk : alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr2 1 id1 ba1 u64Ty sz8 al8 := Hlp1_mk
    have Hlp2'_mk : alloc_info (T := X86_64) id2 .Stack ba2 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr2 2 id2 ba2 u64Ty sz8 al8 := Hlp2_mk
    let P_step : IProp GF := iprop(
      live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty ∗
      live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) u64Ty ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) tupleU64BoolTy ∗
      stackSlotTok X86_64 id0 .Stack ba0 sz16 al8 ∗
      stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 ∗
      stackSlotTok X86_64 id2 .Stack ba2 sz8 al8 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) tupleU64BoolTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (intWithOverflowSpec iop x y).Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val tupleU64BoolTy -∗
        threadWP pc.env TermPost tid caller_th'))
    have Hstep1 :
        P_step ⊢@{IProp GF}
          LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
            { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
            (.Validate (.Local ⟨mkName 1⟩) true)
            (fun th1 => iprop(∃ init1 fr1,
              ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
              LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
                { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        (.Local ⟨mkName 1⟩) true _ P_step ?_
      iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
      ihave #Hlp1 := Hlp1_mk $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        callee_fr 1 id1 ba1 u64Ty sz8 al8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl1
      iintro %pv1 %tv1 ⟨%hpv1, %htv1⟩; subst hpv1 htv1
      iexists (.Int (Int.ofNat x.toNat))
      isplitr
      · ipureintro; exact ⟨hpc ▸ borrows_u64_wf _, borrows_widePtrWf, borrows_u64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩
      isplitl [Hp1]; · iexact Hp1
      iintro Hp1
      iexists callers ++ [caller_fr], callee_fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      have hne1 : (fr1.next_stmt == bb0.statements.len) = false := by dsimp only [fr1]; rw [hns]; rfl
      have hstmt1 : bb0.statements.indexAtM fr1.next_stmt = .ret (.Validate (.Local ⟨mkName 2⟩) true) := by
        dsimp only [fr1]; rw [hns]; rfl
      -- Step 2: Validate (.Local 2) true
      have Hstep2 :
          P_step ⊢@{IProp GF}
            LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
              { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
              (.Validate (.Local ⟨mkName 2⟩) true)
              (fun th2 => iprop(∃ init2 fr2,
                ⌜th2.stack = init2 ++ [fr2] ∧ th2.state = .Enabled⌝ ∗
                LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
                  { th2 with stack := init2 ++ [{ fr2 with next_stmt := fr2.next_stmt + 1 }] })) := by
        refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
          { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
          (.Local ⟨mkName 2⟩) true _ P_step ?_
        iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id2 .Stack ba2 sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
        ihave #Hlp2 := Hlp2_mk $$ Hinfo2
        ihave Hpl2 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
          { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
          fr1 2 id2 ba2 u64Ty sz8 al8
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp2
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl2
        iintro %pv2 %tv2 ⟨%hpv2, %htv2⟩; subst hpv2 htv2
        iexists (.Int (Int.ofNat y.toNat))
        isplitr
        · ipureintro; exact ⟨hpc ▸ borrows_u64_wf _, borrows_widePtrWf, borrows_u64_noSafePtrs, callers ++ [caller_fr], fr1, rfl⟩
        isplitl [Hp2]; · iexact Hp2
        iintro Hp2
        iexists callers ++ [caller_fr], fr1
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        have hne2 : (fr2.next_stmt == bb0.statements.len) = false := by dsimp only [fr2, fr1]; rw [hns]; rfl
        have hstmt2 : bb0.statements.indexAtM fr2.next_stmt =
            .ret (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))) := by
          dsimp only [fr2, fr1]; rw [hns]; rfl
        -- Step 3: Assign (.Local 0) (.BinOp (.IntWithOverflow iop) ...)
        let th2 : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
        have Hstep3 :
            P_step ⊢@{IProp GF}
              LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2
                (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))))
                (fun th3 => iprop(∃ init3 fr3,
                  ⌜th3.stack = init3 ++ [fr3] ∧ th3.state = .Enabled⌝ ∗
                  LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
                    { th3 with stack := init3 ++ [{ fr3 with next_stmt := fr3.next_stmt + 1 }] })) := by
          refine lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) th2 _ _ _ P_step ?_
          iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
          icases stackSlotTok_extract_info id0 .Stack ba0 sz16 al8 $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
          icases stackSlotTok_extract_info id1 .Stack ba1 sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
          icases stackSlotTok_extract_info id2 .Stack ba2 sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2'⟩
          ihave #Hlp0' := Hlp0'_mk $$ Hinfo0'
          ihave #Hlp1' := Hlp1'_mk $$ Hinfo1'
          ihave #Hlp2' := Hlp2'_mk $$ Hinfo2'
          ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) th2 fr2 0 id0 ba0
            tupleU64BoolTy sz16 al8 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) $$ Hlp0'
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl0
          iintro %rp0 %rt0 ⟨%hrp0, %hrt0⟩; subst hrp0 hrt0
          ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
            (F := F) th2 fr2 1 id1 ba1 u64Ty sz8 al8 (.own 1) (.Int (Int.ofNat x.toNat))
            (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) (hpc ▸ borrows_u64_wf _) borrows_u64_noSafePtrs $$ Hlp1' Hp1
          ihave Hlv2 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
            (F := F) th2 fr2 2 id2 ba2 u64Ty sz8 al8 (.own 1) (.Int (Int.ofNat y.toNat))
            (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) (hpc ▸ borrows_u64_wf _) borrows_u64_noSafePtrs $$ Hlp2' Hp2
          iapply (lval_binOp_intWithOverflow_ov κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) th2 iop
            (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)) _
            iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2 (.Load (.Local ⟨mkName 1⟩))
                (fun v1 t1 => iprop(⌜v1 = .Int (Int.ofNat x.toNat) ∧ t1 = u64Ty⌝ ∗
                  live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty)) ∗
              LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2 (.Load (.Local ⟨mkName 2⟩))
                (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat y.toNat) ∧ t2 = u64Ty⌝ ∗
                  live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) u64Ty)) ∗
              live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) tupleU64BoolTy ∗
              stackSlotTok X86_64 id0 .Stack ba0 sz16 al8 ∗
              stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 ∗
              stackSlotTok X86_64 id2 .Stack ba2 sz8 al8 ∗
              live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) tupleU64BoolTy ∗
              (∀ ret_val caller_th',
                ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
                  Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
                (intWithOverflowSpec iop x y).Post γt ret_val -∗
                NaPool γt F -∗
                live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val tupleU64BoolTy -∗
                threadWP pc.env TermPost tid caller_th')) ?_)
          · iintro ⟨Hlv1, Hlv2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hlv2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hlv1
            iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp1⟩; subst hv1 ht1
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hp1 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hlv2
            iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2⟩; subst hv2 ht2
            iexists Int.ofNat x.toNat, Int.ofNat y.toNat, u64IntTy, tupleU64BoolTy
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, borrows_u64_withOverflow⟩
            isplitr; · ipureintro; exact ⟨rfl, borrows_widePtrWf, hpc ▸ borrows_tupleU64Bool_wf _⟩
            isplitl [Hun0]; · iexact Hun0
            let raw := ovRaw iop x y
            isplitr
            · unfold val_valid tupleU64BoolTy tuple_fields_valid
              isplitr; · (ipureintro; rfl)
              isplitr; · (unfold val_valid u64Ty IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds raw .Unsigned { raw := 8 } (by decide))
              unfold tuple_fields_valid
              isplitr; · (unfold val_valid; itrivial)
              unfold tuple_fields_valid; itrivial
            iintro Hp0
            iexists callers ++ [caller_fr], fr2
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr3 : StackFrame (BasicMem X86_64) := { fr2 with next_stmt := fr2.next_stmt + 1 }
            have heq3 : (fr3.next_stmt == bb0.statements.len) = true := by dsimp only [fr3, fr2, fr1]; rw [hns]; rfl
            have hloc0_3 : fr3.locals.get fr3.func.ret = some ⟨ba0, some (id0, ())⟩ := by
              dsimp only [fr3, fr2, fr1]; rw [hfn, hret]; exact hget0
            have hperm3 : fr3.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩),
                (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := hperm
            obtain ⟨pref, suff, hentries3⟩ := List.append_of_mem (hperm3.mem_iff.mpr (List.mem_cons_self ..))
            have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]
                (pref ++ suff) :=
              ((hperm3.symm.trans (by rw [hentries3])).trans List.perm_middle).cons_inv
            have hDeref : (emp : IProp GF) ⊢@{IProp GF}
                WPi (embedLangStep tid (pc.env.checkValueDerefLang
                  (.Tuple [.Int (u64IntTy.bringInBounds raw), .Bool (!u64IntTy.canRepresent raw)]) tupleU64BoolTy).run) @>
                  langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
              iintro _
              have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env
                  (.Tuple [.Int (u64IntTy.bringInBounds raw), .Bool (!u64IntTy.canRepresent raw)]) tupleU64BoolTy) := by
                unfold val_valid tupleU64BoolTy tuple_fields_valid
                isplitr; · (ipureintro; rfl)
                isplitr; · (unfold val_valid u64Ty IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds raw .Unsigned { raw := 8 } (by decide))
                unfold tuple_fields_valid
                isplitr; · (unfold val_valid; itrivial)
                unfold tuple_fields_valid; itrivial
              iapply IrisITree.wpi_wand
              · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
                  pc.env _ tupleU64BoolTy borrows_tupleU64Bool_noSafePtrs)
                istop; exact hvu
              · iintro %u _; cases u; itrivial
            have hret_fr3 : fr3.func.ret = ⟨mkName 0⟩ := by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]
            rw [← hret_fr3] at hentries3
            rw [List.append_assoc]
            have hstk3 : ([caller_fr] ++ [fr3] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr3] := rfl
            rw [hstk3]
            iapply (lcfg_return_live borrows_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F)
              caller_fr fr3 callers up bb0 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩
              tupleU64BoolTy (.Tuple [.Int (u64IntTy.bringInBounds raw), .Bool (!u64IntTy.canRepresent raw)])
              pref suff iprop(emp) hbb0 heq3 rfl hpop
              (by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]; exact hl0) hloc0_3 hentries3
              (hpc ▸ borrows_tupleU64Bool_wf _) hDeref)
            isplitr; · itrivial
            isplitl [Htok0]
            · iexists id0, sz16, al8
              isplitr; · (ipureintro; exact ⟨rfl, borrows_tupleU64Bool_layout⟩)
              iexact Htok0
            isplitl [Hp0]; · (irevert Hp0; dsimp only [stackPlace, raw, ovRaw]; iintro Hp0; iexact Hp0)
            isplitl [Htok1 Hp1 Htok2 Hp2]
            · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr3.func) hperm_rest).mp
              dsimp only [listSep]
              isplitl [Htok1 Hp1]
              · iunfold live_local_slot_res
                iexists id1, sz8, al8, u64Ty
                isplitr; · (ipureintro; exact ⟨hfty1', borrows_u64_layout, rfl⟩)
                isplitl [Htok1]; · iexact Htok1
                iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty)
                dsimp only [stackPlace]; iexact Hp1
              isplitl [Htok2 Hp2]
              · iunfold live_local_slot_res
                iexists id2, sz8, al8, u64Ty
                isplitr; · (ipureintro; exact ⟨hfty2', borrows_u64_layout, rfl⟩)
                isplitl [Htok2]; · iexact Htok2
                iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat y.toNat)) u64Ty)
                dsimp only [stackPlace]; iexact Hp2
              · itrivial
            isplitl [HdstU]; · iexact HdstU
            iintro _ Hpool Hcaller_pts
            iapply Hcont $$ [] [] Hpool Hcaller_pts
            · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
            · iunfold intWithOverflowSpec; ipureintro; rfl
          · iframe Hlv1 Hlv2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
        iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
          (callers ++ [caller_fr]) fr2 up bb0
          (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))))
          hbb0 hne2 hstmt2)
        inext; iapply Hstep3; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up bb0 (.Validate (.Local ⟨mkName 2⟩) true) hbb0 hne1 hstmt1)
      inext; iapply Hstep2; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext; iapply Hstep1; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont

/-- Verified specification for the synthesized `add_with_overflow<u64>` intrinsic shim (`addOverflowMfn`). -/
theorem addOverflowMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = borrowsMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x y : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost addOverflowMfn (intWithOverflowSpec (GF := GF) .Add x y) :=
  intWithOverflowMfn_lfn_spec pc hpc TermPost addOverflowMfn .Add rfl rfl rfl rfl rfl rfl rfl x y

/-- Verified specification for the synthesized `sub_with_overflow<u64>` intrinsic shim (`subOverflowMfn`). -/
theorem subOverflowMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = borrowsMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x y : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost subOverflowMfn (intWithOverflowSpec (GF := GF) .Sub x y) :=
  intWithOverflowMfn_lfn_spec pc hpc TermPost subOverflowMfn .Sub rfl rfl rfl rfl rfl rfl rfl x y

end ShimSpecs

end LLBC.Showcases.BorrowsAndLoops
