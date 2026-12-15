/-
  LLBC Structured CFG WP Bridge (`LLBC/StructBridge.lean`).

  Bridges the pure Layer-2 structured CFG decomposition
  (`Proofs/LLBC/StructLowering.lean`: `PolyStructured`, `PolyStructuredExits`,
  `checkPolyStructured_sound`) to our polymorphic LLBC CFG program logic
  (`Proofs/LLBC/StmtWP.lean`: `LCfgWP`, `LStmtWP`) and MiniRust's
  `StructuredExits` / `cfg_region_wp`:

  - Section 1: `PolyStructuredExits` ↔ `StructuredExits`, `FunInst` / `BlockInst` Lookup,
      Switch Map Lemmas, & Thread Block/Statement Position Predicates (`ThreadAtStmt`, `ThreadAtBlock`)
  - Section 2: `LStructPost`, `LStructWP`, & Full Structural Combinator Suite
  - Section 3: `LStmtsWP` & Compositional `PolyStructured` / `LStructWP` Rules
      (`lstruct_empty`, `lstruct_skip`, `lstruct_seq`, `lstruct_stmts`, `lstruct_goto`,
       `lstruct_brk`, `lstruct_cont`, `lstruct_ret`, `lstruct_retGoto`, `lstruct_switch`,
       `lstruct_ite`, `lstruct_switch_enum_live`, `lstruct_loop`, `lstruct_loop_step`,
       `lstruct_abort`, `lstruct_abortGoto`, `lstruct_unreachable`, `lstruct_assert`,
       `lstruct_term_block`, `lstruct_call_block`)
  - Section 4: `checkPolyStructured` Translation-Validator Bridge
-/
import Proofs.LLBC.StructLowering
import Proofs.LLBC.StmtWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 1: `PolyStructuredExits` ↔ `StructuredExits` & `FunInst` Block Lookup Bridge -/

section ExitsAndLookupBridge

/-- `bbNameOfNat n` is definitionally equal to `⟨mkName n⟩`. -/
@[simp] theorem bbNameOfNat_eq_mkName (n : Nat) : bbNameOfNat n = ⟨mkName n⟩ := rfl

/-- Convert Layer-2 `PolyStructuredExits` (in `Nat` block-ID space) into MiniRust's
    `StructuredExits` (in `BbName` space). -/
@[reducible] def PolyStructuredExits.toStructuredExits (ex : PolyStructuredExits) :
    StructuredExits where
  normal := ex.normalBb?
  ret := ex.retBb?
  abort := ex.abortBb?
  brk := ex.brkBbs
  cont := ex.contBbs

@[simp] theorem toStructuredExits_normal (ex : PolyStructuredExits) : ex.toStructuredExits.normal = ex.normal.map bbNameOfNat := rfl
@[simp] theorem toStructuredExits_ret (ex : PolyStructuredExits) : ex.toStructuredExits.ret = ex.ret.map bbNameOfNat := rfl
@[simp] theorem toStructuredExits_abort (ex : PolyStructuredExits) : ex.toStructuredExits.abort = ex.abort.map bbNameOfNat := rfl
@[simp] theorem toStructuredExits_brk (ex : PolyStructuredExits) : ex.toStructuredExits.brk = ex.brk.map bbNameOfNat := rfl
@[simp] theorem toStructuredExits_cont (ex : PolyStructuredExits) : ex.toStructuredExits.cont = ex.cont.map bbNameOfNat := rfl
@[simp] theorem toStructuredExits_empty :
    PolyStructuredExits.empty.toStructuredExits = { normal := none, ret := none, abort := none, brk := [], cont := [] } := rfl
@[simp] theorem toStructuredExits_withNormal (ex : PolyStructuredExits) (bb : Option Nat) :
    (ex.withNormal bb).toStructuredExits = { ex.toStructuredExits with normal := bb.map bbNameOfNat } := rfl
@[simp] theorem toStructuredExits_withNormal_some (ex : PolyStructuredExits) (mid : Nat) :
    (ex.withNormal (some mid)).toStructuredExits = { ex.toStructuredExits with normal := some (bbNameOfNat mid) } := rfl
@[simp] theorem toStructuredExits_withNormal_none (ex : PolyStructuredExits) :
    (ex.withNormal none).toStructuredExits = { ex.toStructuredExits with normal := none } := rfl
@[simp] theorem toStructuredExits_enterLoop (ex : PolyStructuredExits) (brkBb contBb : Nat) :
    (ex.enterLoop brkBb contBb).toStructuredExits =
      { ex.toStructuredExits with
        normal := some (bbNameOfNat contBb)
        brk := bbNameOfNat brkBb :: ex.toStructuredExits.brk
        cont := bbNameOfNat contBb :: ex.toStructuredExits.cont } := rfl
@[simp] theorem toStructuredExits_brk_getElem? (ex : PolyStructuredExits) (i : Nat) :
    ex.toStructuredExits.brk[i]? = (ex.brk[i]?).map bbNameOfNat := by simp [PolyStructuredExits.brkBbs]
@[simp] theorem toStructuredExits_cont_getElem? (ex : PolyStructuredExits) (i : Nat) :
    ex.toStructuredExits.cont[i]? = (ex.cont[i]?).map bbNameOfNat := by simp [PolyStructuredExits.contBbs]
theorem toStructuredExits_brk_getElem?_some {ex : PolyStructuredExits} {i n : Nat} (h : ex.brk[i]? = some n) :
    ex.toStructuredExits.brk[i]? = some (bbNameOfNat n) := by simp [h]
theorem toStructuredExits_cont_getElem?_some {ex : PolyStructuredExits} {i n : Nat} (h : ex.cont[i]? = some n) :
    ex.toStructuredExits.cont[i]? = some (bbNameOfNat n) := by simp [h]

/-! ### `FunInst` / `StandardFunInst` & `BlockInst` Lookup Lemmas -/

/-- Connect `lookupBlock? pf.blocks bbId = some pbb` to `mfn.blocks.get (bbNameOfNat bbId)`
    and `BlockInst` under `StandardFunInst`. -/
theorem standardFunInst_lookupBlock? {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T bundle prog tbl pf env mfn)
    {bbId : Nat} {pbb : PolyBasicBlock}
    (hlookup : lookupBlock? pf.blocks bbId = some pbb) :
    ∃ mbb, mfn.blocks.get (bbNameOfNat bbId) = some mbb ∧
      BlockInst T bundle prog tbl env mfn.locals pbb mbb := by
  have hmem : (bbId, pbb) ∈ pf.blocks := lookupBlock?_some_mem hlookup
  exact hstd.blocks_ok bbId pbb hmem

/-- Connect `lookupBlock? pf.blocks bbId = some pbb` to `mfn.blocks.get (bbNameOfNat bbId)`
    and `BlockInst` under `FunInst` (for standard non-promoted, non-specialOp functions). -/
theorem funInst_lookupBlock? {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pf : PolyFunction} {mfn : Function}
    (hfun : FunInst T bundle prog tbl pf env mfn)
    (hsop : pf.specialOp? = none) (hprom : pf.promotedLocals = [])
    (hcik : pf.constInitKind = .None)
    {bbId : Nat} {pbb : PolyBasicBlock}
    (hlookup : lookupBlock? pf.blocks bbId = some pbb) :
    ∃ mbb, mfn.blocks.get (bbNameOfNat bbId) = some mbb ∧
      BlockInst T bundle prog tbl env mfn.locals pbb mbb :=
  standardFunInst_lookupBlock? (hfun.asStandard hsop hprom hcik) hlookup

theorem standardFunInst_start_eq {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T bundle prog tbl pf env mfn) :
    mfn.start = bbNameOfNat pf.start :=
  hstd.start_eq

theorem blockInst_goto {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {kind : BbKind}
    {target : Nat} {mbb : BasicBlock}
    (hbi : BlockInst T bundle prog tbl env fnLocals
      { statements := ss, terminator := .Goto target, kind } mbb) :
    mbb.terminator = .Goto (bbNameOfNat target) := by
  rcases hbi with ⟨_, hterm, _⟩
  rcases mbb with ⟨mss, mterm, mkind⟩
  dsimp at hterm
  cases hterm
  rfl

theorem blockInst_switch {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {kind : BbKind}
    {scrut : PolyValueExpr} {cases : List (Int × Nat)} {fallback : Nat} {mbb : BasicBlock}
    (hbi : BlockInst T bundle prog tbl env fnLocals
      { statements := ss, terminator := .Switch scrut cases fallback, kind } mbb) :
    ∃ mScrut cmap,
      ValueInst T bundle prog tbl env scrut mScrut ∧
      cmap = cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) SpecMap.empty ∧
      mbb.terminator = .Switch mScrut cmap (bbNameOfNat fallback) := by
  rcases hbi with ⟨_, hterm, _⟩
  rcases mbb with ⟨mss, mterm, mkind⟩
  dsimp at hterm
  cases hterm with
  | switch _ _ _ mVal cmap hval hcmap =>
    exact ⟨mVal, cmap, hval, hcmap, rfl⟩

theorem blockInst_return {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {kind : BbKind}
    {mbb : BasicBlock}
    (hbi : BlockInst T bundle prog tbl env fnLocals
      { statements := ss, terminator := .Return, kind } mbb) :
    mbb.terminator = .Return := by
  rcases hbi with ⟨_, hterm, _⟩
  rcases mbb with ⟨mss, mterm, mkind⟩
  dsimp at hterm
  cases hterm
  rfl

theorem blockInst_unreachable {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {kind : BbKind}
    {mbb : BasicBlock}
    (hbi : BlockInst T bundle prog tbl env fnLocals
      { statements := ss, terminator := .Unreachable, kind } mbb) :
    mbb.terminator = .Unreachable := by
  rcases hbi with ⟨_, hterm, _⟩
  rcases mbb with ⟨mss, mterm, mkind⟩
  dsimp at hterm
  cases hterm
  rfl

theorem blockInst_resumeUnwind {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {kind : BbKind}
    {mbb : BasicBlock}
    (hbi : BlockInst T bundle prog tbl env fnLocals
      { statements := ss, terminator := .ResumeUnwind, kind } mbb) :
    mbb.terminator = .ResumeUnwind := by
  rcases hbi with ⟨_, hterm, _⟩
  rcases mbb with ⟨mss, mterm, mkind⟩
  dsimp at hterm
  cases hterm
  rfl

theorem blockInst_intrinsic {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {kind : BbKind}
    {op : PolyIntrinsicOp} {args : List PolyValueExpr} {retPlace : PolyPlaceExpr}
    {nextOpt : Option Nat} {mbb : BasicBlock}
    (hbi : BlockInst T bundle prog tbl env fnLocals
      { statements := ss, terminator := .Intrinsic op args retPlace nextOpt, kind } mbb) :
    ∃ mArgs mRet,
      ListRel (ValueInst T bundle prog tbl env) args mArgs ∧
      PlaceInst T bundle prog tbl env retPlace mRet ∧
      mbb.terminator = .Intrinsic op.toMini mArgs mRet (nextOpt.map bbNameOfNat) := by
  rcases hbi with ⟨_, hterm, _⟩
  rcases mbb with ⟨mss, mterm, mkind⟩
  dsimp at hterm
  cases hterm with
  | intrinsic _ _ _ _ mArgs mRet hargs hret =>
    exact ⟨mArgs, mRet, hargs, hret, rfl⟩

/-! ### Switch `SpecMap` Lookup Lemmas -/

private theorem specMap_insert_int_get_some {cases : List (Int × Nat)}
    {m0 : SpecMap Int BbName} {v : Int} {bb : BbName}
    (h : (cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) m0).get v = some bb) :
    (∃ bid, (v, bid) ∈ cases ∧ bb = bbNameOfNat bid) ∨
      ((∀ bid, (v, bid) ∉ cases) ∧ m0.get v = some bb) := by
  induction cases generalizing m0 with
  | nil =>
    simp only [List.foldl_nil] at h
    exact Or.inr ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, bid⟩
    simp only [List.foldl_cons] at h
    rcases ih h with ⟨bid', hmem, rfl⟩ | ⟨hnot, hm⟩
    · exact Or.inl ⟨bid', List.mem_cons_of_mem _ hmem, rfl⟩
    · by_cases hkv : k = v
      · subst hkv
        rw [specMap_get_insert_self] at hm
        cases hm
        exact Or.inl ⟨bid, List.mem_cons_self .., rfl⟩
      · rw [specMap_get_insert_ne _ hkv] at hm
        refine Or.inr ⟨fun b hmem => ?_, hm⟩
        rcases List.mem_cons.mp hmem with heq | htl
        · cases heq; exact hkv rfl
        · exact hnot b htl

private theorem specMap_insert_int_get_none {cases : List (Int × Nat)}
    {m0 : SpecMap Int BbName} {v : Int}
    (h : (cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) m0).get v = none) :
    (∀ bid, (v, bid) ∉ cases) ∧ m0.get v = none := by
  induction cases generalizing m0 with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, bid⟩
    simp only [List.foldl_cons] at h
    rcases ih h with ⟨hnot, hm⟩
    by_cases hkv : k = v
    · subst hkv
      rw [specMap_get_insert_self] at hm
      cases hm
    · rw [specMap_get_insert_ne _ hkv] at hm
      refine ⟨fun b hmem => ?_, hm⟩
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; exact hkv rfl
      · exact hnot b htl

/-- Any lookup on the monomorphized switch `SpecMap` either hits `(v, bid) ∈ cases`
    with target `bbNameOfNat bid` or falls back (`none`) with `(∀ bid, (v, bid) ∉ cases)`. -/
theorem switchCmap_get_cases_or_none (cases : List (Int × Nat)) (v : Int) :
    let cmap := cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) SpecMap.empty
    (∃ bid, (v, bid) ∈ cases ∧ cmap.get v = some (bbNameOfNat bid)) ∨
      ((∀ bid, (v, bid) ∉ cases) ∧ cmap.get v = none) := by
  intro cmap
  cases hget : cmap.get v with
  | none =>
    exact Or.inr ⟨(specMap_insert_int_get_none hget).1, rfl⟩
  | some bb =>
    rcases specMap_insert_int_get_some hget with ⟨bid, hmem, rfl⟩ | ⟨_, hm⟩
    · exact Or.inl ⟨bid, hmem, rfl⟩
    · simp [specMap_get_empty] at hm

/-- If `(v, bid)` is the unique entry with key `v` in `cases` (or keys are unique),
    then `cmap.get v = some (bbNameOfNat bid)`. -/
theorem switchCmap_get_unique (cases : List (Int × Nat)) (v : Int) (bid : Nat)
    (hmem : (v, bid) ∈ cases)
    (huniq : ∀ b, (v, b) ∈ cases → b = bid) :
    (cases.foldl (fun m (k, b) => (m.insert k (bbNameOfNat b)).2) SpecMap.empty).get v =
      some (bbNameOfNat bid) := by
  rcases switchCmap_get_cases_or_none cases v with ⟨b, hb, hget⟩ | ⟨hnot, _⟩
  · have := huniq b hb
    subst this
    exact hget
  · exact absurd hmem (hnot bid)

/-! ### Thread Block & Statement Position Predicates -/

/-- Thread `th` is enabled at statement index `idx` of basic block `bb` in `mfn`. -/
def ThreadAtStmt {T : Type} [Target T] (mfn : Function) (bb : Nat) (idx : Nat)
    (th : Thread (BasicMem T)) : Prop :=
  ∃ callers fr up,
    th = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } ∧
    fr.func = mfn ∧
    fr.next_block = bbNameOfNat bb ∧
    fr.next_stmt = (idx : Int)

/-- Thread `th` is enabled at the entry (`next_stmt = 0`) of basic block `bb` in `mfn`. -/
abbrev ThreadAtBlock {T : Type} [Target T] (mfn : Function) (bb : Nat)
    (th : Thread (BasicMem T)) : Prop :=
  ThreadAtStmt mfn bb 0 th

theorem ThreadAtStmt.curBlock? {T : Type} [Target T] {mfn : Function} {bb idx : Nat}
    {th : Thread (BasicMem T)} (h : ThreadAtStmt mfn bb idx th) :
    th.curBlock? = some (bbNameOfNat bb) := by
  rcases h with ⟨callers, fr, up, rfl, _, hbb, _⟩
  rw [Thread.curBlock?_append_singleton, hbb]

theorem ThreadAtStmt.state {T : Type} [Target T] {mfn : Function} {bb idx : Nat}
    {th : Thread (BasicMem T)} (h : ThreadAtStmt mfn bb idx th) :
    th.state = .Enabled := by
  rcases h with ⟨_, _, _, rfl, _, _, _⟩
  rfl

theorem ThreadAtStmt.jumpToBlock {T : Type} [Target T] {mfn : Function} {bb idx target : Nat}
    {th th' : Thread (BasicMem T)} (h : ThreadAtStmt mfn bb idx th)
    (hjmp : th.jumpToBlock (bbNameOfNat target) = .ret th') :
    ThreadAtBlock mfn target th' := by
  rcases h with ⟨callers, fr, up, rfl, hfunc, _, _⟩
  rw [Thread.jumpToBlock_append_singleton] at hjmp
  cases hjmp
  exact ⟨callers, fr.jumpToBlock (bbNameOfNat target), up, rfl, hfunc, rfl, rfl⟩

theorem ThreadAtBlock.of_start {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T bundle prog tbl pf env mfn)
    {callers : SpecList (StackFrame (BasicMem T))} {fr : StackFrame (BasicMem T)}
    {up : SpecList (ThinPointer (BasicProvenance Unit))}
    (hfunc : fr.func = mfn) (hstart : fr.next_block = mfn.start) (hstmt : fr.next_stmt = 0) :
    ThreadAtBlock mfn pf.start
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine ⟨callers, fr, up, rfl, hfunc, ?_, hstmt⟩
  rw [hstart, hstd.start_eq]
  rfl

theorem list_drop_indexAtM {α : Type} {l : SpecList α} {idx : Nat} {a : α} {rest : List α}
    (hdrop : l.drop idx = a :: rest) :
    (idx < l.length) ∧
    (((idx : Int) == l.len) = false) ∧
    l.indexAtM (idx : Int) = ITree.ret a := by
  have hne : l.drop idx ≠ [] := by rw [hdrop]; simp
  have hlt : idx < l.length :=
    Nat.lt_of_not_ge fun hge => hne (List.drop_eq_nil_of_le hge)
  have hlen : ((idx : Int) == l.len) = false := by
    change ((idx : Int) == (l.length : Int)) = false
    apply beq_false_of_ne
    omega
  have hget : l[idx]? = some a := by
    have h0 : (l.drop idx)[0]? = some a := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using h0
  have hidx : l.indexAtM (idx : Int) = ITree.ret a := by
    unfold SpecList.indexAtM assertM
    have hge : decide ((idx : Int) ≥ 0) = true := decide_eq_true (Int.natCast_nonneg idx)
    have htoNat : (idx : Int).toNat = idx := Int.toNat_natCast idx
    simp only [hge, ↓reduceIte, htoNat, hget, Option.unwrapM,
      Bind.bind, Pure.pure, Specr.ITree.bind, Specr.ITree.pure]
  exact ⟨hlt, hlen, hidx⟩

theorem list_drop_nil_len {α : Type} {l : SpecList α} {idx : Nat}
    (hle : idx ≤ l.length) (hdrop : l.drop idx = []) :
    ((idx : Int) == l.len) = true := by
  have hnil : l.length ≤ idx := List.drop_eq_nil_iff.mp hdrop
  have heq : idx = l.length := Nat.le_antisymm hle hnil
  change ((idx : Int) == (l.length : Int)) = true
  rw [heq]
  exact beq_self_eq_true (l.length : Int)

end ExitsAndLookupBridge

/-! ## Section 2: `LStructPost`, `LStructWP`, & Structural Combinators -/

section LStructWPCore

/-- Structured exit postcondition bundle matching `PolyStructuredExits`, carrying
    list-indexed `brk` and `cont` continuations. -/
structure LStructPost (T : Type) [Target T] (GF : BundledGFunctors) where
  normal : Thread (BasicMem T) → IProp GF
  ret    : Thread (BasicMem T) → IProp GF
  abort  : Thread (BasicMem T) → IProp GF
  brk    : List (Thread (BasicMem T) → IProp GF)
  cont   : List (Thread (BasicMem T) → IProp GF)

namespace LStructPost

variable {T : Type} [Target T] {GF : BundledGFunctors}

/-- Look up the `i`-th break postcondition, defaulting to `False` if out of bounds. -/
@[reducible] def brkAt (post : LStructPost T GF) (i : Nat) (th : Thread (BasicMem T)) :
    IProp GF :=
  match post.brk[i]? with
  | some Q => Q th
  | none => iprop(False)

/-- Look up the `i`-th continue postcondition, defaulting to `False` if out of bounds. -/
@[reducible] def contAt (post : LStructPost T GF) (i : Nat) (th : Thread (BasicMem T)) :
    IProp GF :=
  match post.cont[i]? with
  | some Q => Q th
  | none => iprop(False)

/-- Convert `LStructPost` to MiniRust's `StructuredPost`. -/
@[reducible] def toStructuredPost (post : LStructPost T GF) : StructuredPost T GF where
  normal := post.normal
  ret := post.ret
  abort := post.abort
  brk := post.brkAt
  cont := post.contAt

/-- Empty postcondition bundle (`False` at every exit). -/
@[reducible] def empty : LStructPost T GF where
  normal := fun _ => iprop(False)
  ret := fun _ => iprop(False)
  abort := fun _ => iprop(False)
  brk := []
  cont := []

/-- Replace the `normal` postcondition. -/
@[reducible] def withNormal (post : LStructPost T GF) (Q : Thread (BasicMem T) → IProp GF) :
    LStructPost T GF :=
  { post with normal := Q }

/-- Push loop invariant `Inv` onto `normal`/`cont` and `post.normal` onto `brk`. -/
@[reducible] def enterLoop (post : LStructPost T GF) (Inv : Thread (BasicMem T) → IProp GF) :
    LStructPost T GF :=
  { post with
    normal := Inv
    brk := post.normal :: post.brk
    cont := Inv :: post.cont }

/-- Loop-entry postcondition transformer handling both normal-returning and diverging
    (`exits.normal = none`) loops. -/
@[reducible] def enterLoopOpt (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF) : LStructPost T GF :=
  { post with
    normal := Inv
    brk := (match exits.normal with
      | some _ => post.normal
      | none => fun _ => iprop(False)) :: post.brk
    cont := Inv :: post.cont }

/-- Transform every exit postcondition pointwise by `f`. -/
@[reducible] def map (f : (Thread (BasicMem T) → IProp GF) → (Thread (BasicMem T) → IProp GF))
    (post : LStructPost T GF) : LStructPost T GF where
  normal := f post.normal
  ret := f post.ret
  abort := f post.abort
  brk := post.brk.map f
  cont := post.cont.map f

/-- Frame `R` on the left of every exit postcondition. -/
@[reducible] def frameL (R : IProp GF) (post : LStructPost T GF) : LStructPost T GF :=
  post.map (fun Q th => iprop(R ∗ Q th))

/-- Frame `R` on the right of every exit postcondition. -/
@[reducible] def frameR (post : LStructPost T GF) (R : IProp GF) : LStructPost T GF :=
  post.map (fun Q th => iprop(Q th ∗ R))

/-- Wrap every exit postcondition in a fancy update `|={⊤}=> ...`. -/
@[reducible] def fupd {hlc : HasLC} [InvGS_gen hlc GF] (post : LStructPost T GF) :
    LStructPost T GF :=
  post.map (fun Q th => iprop(|={⊤}=> Q th))

/-- Wrap every exit postcondition in an LLBC logical update `LUpd1 κ γt γf ⊤ F ...`. -/
noncomputable def lupd {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (F : CoPset)
    (post : LStructPost T GF) : LStructPost T GF :=
  post.map (fun Q th => LUpd1 κ γt γf ⊤ F (Q th))

@[simp] theorem withNormal_normal (post : LStructPost T GF) (Q : Thread (BasicMem T) → IProp GF) : (post.withNormal Q).normal = Q := rfl
@[simp] theorem withNormal_ret (post : LStructPost T GF) (Q : Thread (BasicMem T) → IProp GF) : (post.withNormal Q).ret = post.ret := rfl
@[simp] theorem withNormal_abort (post : LStructPost T GF) (Q : Thread (BasicMem T) → IProp GF) : (post.withNormal Q).abort = post.abort := rfl
@[simp] theorem withNormal_brk (post : LStructPost T GF) (Q : Thread (BasicMem T) → IProp GF) : (post.withNormal Q).brk = post.brk := rfl
@[simp] theorem withNormal_cont (post : LStructPost T GF) (Q : Thread (BasicMem T) → IProp GF) : (post.withNormal Q).cont = post.cont := rfl
@[simp] theorem enterLoop_normal (post : LStructPost T GF) (Inv : Thread (BasicMem T) → IProp GF) : (post.enterLoop Inv).normal = Inv := rfl
@[simp] theorem enterLoop_brk_zero (post : LStructPost T GF) (Inv : Thread (BasicMem T) → IProp GF) : (post.enterLoop Inv).brk[0]? = some post.normal := rfl
@[simp] theorem enterLoop_brk_succ (post : LStructPost T GF) (Inv : Thread (BasicMem T) → IProp GF) (i : Nat) : (post.enterLoop Inv).brk[i + 1]? = post.brk[i]? := rfl
@[simp] theorem enterLoop_cont_zero (post : LStructPost T GF) (Inv : Thread (BasicMem T) → IProp GF) : (post.enterLoop Inv).cont[0]? = some Inv := rfl
@[simp] theorem enterLoop_cont_succ (post : LStructPost T GF) (Inv : Thread (BasicMem T) → IProp GF) (i : Nat) : (post.enterLoop Inv).cont[i + 1]? = post.cont[i]? := rfl
theorem brkAt_some {post : LStructPost T GF} {i : Nat} {Q : Thread (BasicMem T) → IProp GF} (h : post.brk[i]? = some Q) : post.brkAt i = Q := by funext th; simp [brkAt, h]
theorem contAt_some {post : LStructPost T GF} {i : Nat} {Q : Thread (BasicMem T) → IProp GF} (h : post.cont[i]? = some Q) : post.contAt i = Q := by funext th; simp [contAt, h]
theorem map_brkAt (f : (Thread (BasicMem T) → IProp GF) → (Thread (BasicMem T) → IProp GF)) (post : LStructPost T GF) (i : Nat) (th : Thread (BasicMem T)) :
    (post.map f).brkAt i th = match post.brk[i]? with | some Q => f Q th | none => iprop(False) := by simp only [brkAt, List.getElem?_map]; cases post.brk[i]? <;> rfl
theorem map_contAt (f : (Thread (BasicMem T) → IProp GF) → (Thread (BasicMem T) → IProp GF)) (post : LStructPost T GF) (i : Nat) (th : Thread (BasicMem T)) :
    (post.map f).contAt i th = match post.cont[i]? with | some Q => f Q th | none => iprop(False) := by simp only [contAt, List.getElem?_map]; cases post.cont[i]? <;> rfl

end LStructPost

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Structured-exit weakest precondition for polymorphic LLBC regions over `LCfgWP`,
    threading `LLBCFrame κ γt γf` and `NaPool γt F` across structured control-flow
    exits (`normal`, `ret`, `abort`, `brk`, `cont`). -/
noncomputable def LStructWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset)
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  LCfgWP κ γt γf TermPost tid F (exits.toStructuredExits.toExits post.toStructuredPost) th

theorem LStructWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits post th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F (exits.toStructuredExits.toExits post.toStructuredPost) th :=
  .rfl

theorem LStructWP_to_structured_wp (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits post th ∗ LLBCFrame κ γt γf ∗ NaPool γt F ⊢@{IProp GF}
      structured_wp pc.env TermPost tid exits.toStructuredExits
        { normal := fun th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ post.normal th')
          ret := fun th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ post.ret th')
          abort := fun th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ post.abort th')
          brk := fun i th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ post.brkAt i th')
          cont := fun i th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ post.contAt i th') } th := by
  unfold LStructWP LCfgWP structured_wp
  iintro ⟨Hwp, Hframe, Hpool⟩
  ihave Hreg := Hwp $$ Hframe Hpool
  iapply (cfg_region_wp_mono pc.env TermPost tid
    (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗
      exits.toStructuredExits.toExits post.toStructuredPost bb th')) _ th)
  · intro bb th' _
    iintro ⟨Hf', Hp', Hex⟩
    dsimp only [StructuredExits.toExits] at *
    icases Hex with (⟨%h1, Hn⟩ | ⟨%h2, Hr⟩ | ⟨%h3, Ha⟩ | ⟨%i, %h4, Hb⟩ | ⟨%i, %h5, Hc⟩)
    · ileft; isplitr [Hf' Hp' Hn]; · ipureintro; exact h1
      isplitl [Hf']; · iexact Hf'
      isplitl [Hp']; · iexact Hp'
      iexact Hn
    · iright; ileft; isplitr [Hf' Hp' Hr]; · ipureintro; exact h2
      isplitl [Hf']; · iexact Hf'
      isplitl [Hp']; · iexact Hp'
      iexact Hr
    · iright; iright; ileft; isplitr [Hf' Hp' Ha]; · ipureintro; exact h3
      isplitl [Hf']; · iexact Hf'
      isplitl [Hp']; · iexact Hp'
      iexact Ha
    · iright; iright; iright; ileft; iexists i; isplitr [Hf' Hp' Hb]; · ipureintro; exact h4
      isplitl [Hf']; · iexact Hf'
      isplitl [Hp']; · iexact Hp'
      iexact Hb
    · iright; iright; iright; iright; iexists i; isplitr [Hf' Hp' Hc]; · ipureintro; exact h5
      isplitl [Hf']; · iexact Hf'
      isplitl [Hp']; · iexact Hp'
      iexact Hc
  · iexact Hreg

theorem LStructWP_to_LCfgWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits post th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗
        exits.toStructuredExits.toExits post.toStructuredPost bb th' -∗
        outerExits bb th') ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F outerExits th := by
  unfold LStructWP
  iintro ⟨Hwp, Hk⟩
  iapply (LCfgWP_wand κ γt γf TermPost tid _ outerExits th) $$ Hk Hwp

theorem LStructWP_empty_to_LCfgWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (post : LStructPost T GF)
    (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F PolyStructuredExits.empty post th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F outerExits th := by
  iintro Hwp
  iapply (LStructWP_to_LCfgWP κ γt γf TermPost tid PolyStructuredExits.empty post outerExits th)
  isplitl [Hwp]; · iexact Hwp
  dsimp only [StructuredExits.toExits]
  iintro %bb %th' _ Hex
  icases Hex with (⟨%h, _⟩ | ⟨%h, _⟩ | ⟨%h, _⟩ | ⟨%_, %h, _⟩ | ⟨%_, %h, _⟩) <;> cases h

theorem LStructWP_adequacy (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits post th ∗
      LLBCFrame κ γt γf ∗ NaPool γt F ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ LLBCFrame κ γt γf -∗ NaPool γt F -∗
        exits.toStructuredExits.toExits post.toStructuredPost bb th' -∗
        threadWP pc.env TermPost tid th') ⊢@{IProp GF}
      threadWP pc.env TermPost tid th := by
  unfold LStructWP
  exact LCfgWP_adequacy κ γt γf TermPost tid
    (exits.toStructuredExits.toExits post.toStructuredPost) th

theorem LStructWP_empty_adequacy (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (post : LStructPost T GF) (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F PolyStructuredExits.empty post th ∗
      LLBCFrame κ γt γf ∗ NaPool γt F ⊢@{IProp GF}
      threadWP pc.env TermPost tid th := by
  iintro ⟨Hwp, Hframe, Hpool⟩
  iapply (LCfgWP_adequacy κ γt γf TermPost tid (fun _ _ => iprop(False)) th)
  isplitl [Hwp]
  · iapply (LStructWP_empty_to_LCfgWP κ γt γf TermPost tid post _ th) $$ Hwp
  isplitl [Hframe]; · iexact Hframe
  isplitl [Hpool]; · iexact Hpool
  iintro %bb %th' _ _ _ Hfalse
  iexfalso; iexact Hfalse

theorem LStructWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post1 post2 : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    ⊢@{IProp GF}
      (∀ th', post1.normal th' -∗ post2.normal th') -∗
      (∀ th', post1.ret th' -∗ post2.ret th') -∗
      (∀ th', post1.abort th' -∗ post2.abort th') -∗
      (∀ i th', post1.brkAt i th' -∗ post2.brkAt i th') -∗
      (∀ i th', post1.contAt i th' -∗ post2.contAt i th') -∗
      LStructWP κ γt γf TermPost tid F exits post1 th -∗
      LStructWP κ γt γf TermPost tid F exits post2 th := by
  unfold LStructWP
  iintro Hn Hr Ha Hb Hc Hwp
  iapply (LCfgWP_wand κ γt γf TermPost tid _ _ th) $$ [Hn Hr Ha Hb Hc] Hwp
  iintro %bb %th' _ Hex
  unfold StructuredExits.toExits
  icases Hex with (⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%i, %h, Hp⟩ | ⟨%i, %h, Hp⟩)
  · ileft; isplitr [Hn Hp]; · ipureintro; exact h
    iapply Hn $$ Hp
  · iright; ileft; isplitr [Hr Hp]; · ipureintro; exact h
    iapply Hr $$ Hp
  · iright; iright; ileft; isplitr [Ha Hp]; · ipureintro; exact h
    iapply Ha $$ Hp
  · iright; iright; iright; ileft; iexists i; isplitr [Hb Hp]; · ipureintro; exact h
    iapply Hb $$ Hp
  · iright; iright; iright; iright; iexists i; isplitr [Hc Hp]; · ipureintro; exact h
    iapply Hc $$ Hp

theorem LStructWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post1 post2 : LStructPost T GF)
    (th : Thread (BasicMem T))
    (hn : ∀ th', post1.normal th' ⊢@{IProp GF} post2.normal th')
    (hr : ∀ th', post1.ret th' ⊢@{IProp GF} post2.ret th')
    (ha : ∀ th', post1.abort th' ⊢@{IProp GF} post2.abort th')
    (hb : ∀ i th', post1.brkAt i th' ⊢@{IProp GF} post2.brkAt i th')
    (hc : ∀ i th', post1.contAt i th' ⊢@{IProp GF} post2.contAt i th') :
    LStructWP κ γt γf TermPost tid F exits post1 th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post2 th := by
  iintro Hwp
  iapply (LStructWP_wand κ γt γf TermPost tid exits post1 post2 th) $$ [] [] [] [] [] Hwp
  · iintro %th' H; iapply (hn th') $$ H
  · iintro %th' H; iapply (hr th') $$ H
  · iintro %th' H; iapply (ha th') $$ H
  · iintro %i %th' H; iapply (hb i th') $$ H
  · iintro %i %th' H; iapply (hc i th') $$ H

section PostHelpers

private theorem brkAt_map_mono {T : Type} [Target T] {GF : BundledGFunctors}
    (f : (Thread (BasicMem T) → IProp GF) → Thread (BasicMem T) → IProp GF)
    (M : IProp GF → IProp GF) (hM : ∀ Q th', f Q th' ⊢@{IProp GF} M (Q th'))
    (hFalse : iprop(False) ⊢@{IProp GF} M iprop(False))
    (post : LStructPost T GF) (i : Nat) (th' : Thread (BasicMem T)) :
    (post.map f).brkAt i th' ⊢@{IProp GF} M (post.brkAt i th') := by
  rw [LStructPost.map_brkAt]; dsimp only [LStructPost.brkAt]
  cases post.brk[i]? with
  | none => exact hFalse
  | some Q => exact hM Q th'

private theorem contAt_map_mono {T : Type} [Target T] {GF : BundledGFunctors}
    (f : (Thread (BasicMem T) → IProp GF) → Thread (BasicMem T) → IProp GF)
    (M : IProp GF → IProp GF) (hM : ∀ Q th', f Q th' ⊢@{IProp GF} M (Q th'))
    (hFalse : iprop(False) ⊢@{IProp GF} M iprop(False))
    (post : LStructPost T GF) (i : Nat) (th' : Thread (BasicMem T)) :
    (post.map f).contAt i th' ⊢@{IProp GF} M (post.contAt i th') := by
  rw [LStructPost.map_contAt]; dsimp only [LStructPost.contAt]
  cases post.cont[i]? with
  | none => exact hFalse
  | some Q => exact hM Q th'

private theorem brkAt_frameL_intro {T : Type} [Target T] {GF : BundledGFunctors}
    (R : IProp GF) (post : LStructPost T GF) (i : Nat) (th' : Thread (BasicMem T)) :
    iprop(R ∗ post.brkAt i th') ⊢@{IProp GF} (post.frameL R).brkAt i th' := by
  dsimp only [LStructPost.frameL]
  rw [LStructPost.map_brkAt]; dsimp only [LStructPost.brkAt]
  cases post.brk[i]? with
  | none => iintro ⟨_, Hf⟩; iexfalso; iexact Hf
  | some _ => exact .rfl

private theorem contAt_frameL_intro {T : Type} [Target T] {GF : BundledGFunctors}
    (R : IProp GF) (post : LStructPost T GF) (i : Nat) (th' : Thread (BasicMem T)) :
    iprop(R ∗ post.contAt i th') ⊢@{IProp GF} (post.frameL R).contAt i th' := by
  dsimp only [LStructPost.frameL]
  rw [LStructPost.map_contAt]; dsimp only [LStructPost.contAt]
  cases post.cont[i]? with
  | none => iintro ⟨_, Hf⟩; iexfalso; iexact Hf
  | some _ => exact .rfl

private theorem frameL_toExits_mono {T : Type} [Target T] {GF : BundledGFunctors}
    (R : IProp GF) (exits : PolyStructuredExits)
    (post : LStructPost T GF) (bb : BbName) (th' : Thread (BasicMem T)) :
    iprop(R ∗ exits.toStructuredExits.toExits post.toStructuredPost bb th') ⊢@{IProp GF}
      exits.toStructuredExits.toExits (post.frameL R).toStructuredPost bb th' := by
  iintro ⟨HR, Hex⟩
  unfold StructuredExits.toExits
  icases Hex with (⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%i, %h, Hp⟩ | ⟨%i, %h, Hp⟩)
  · ileft; isplitr [HR Hp]; · ipureintro; exact h
    dsimp only [LStructPost.toStructuredPost, LStructPost.frameL, LStructPost.map]; iframe HR Hp
  · iright; ileft; isplitr [HR Hp]; · ipureintro; exact h
    dsimp only [LStructPost.toStructuredPost, LStructPost.frameL, LStructPost.map]; iframe HR Hp
  · iright; iright; ileft; isplitr [HR Hp]; · ipureintro; exact h
    dsimp only [LStructPost.toStructuredPost, LStructPost.frameL, LStructPost.map]; iframe HR Hp
  · iright; iright; iright; ileft; iexists i; isplitr [HR Hp]; · ipureintro; exact h
    iapply (brkAt_frameL_intro R post i th'); iframe HR Hp
  · iright; iright; iright; iright; iexists i; isplitr [HR Hp]; · ipureintro; exact h
    iapply (contAt_frameL_intro R post i th'); iframe HR Hp

end PostHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

theorem LStructWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    R ∗ LStructWP κ γt γf TermPost tid F exits post th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits (post.frameL R) th := by
  unfold LStructWP
  iintro ⟨HR, Hwp⟩
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th
    (fun bb th' _ => frameL_toExits_mono R exits post bb th'))
  iapply (LCfgWP_frame_l κ γt γf TermPost tid _ R th)
  iframe HR Hwp

theorem LStructWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits post th ∗ R ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits (post.frameR R) th := by
  iintro ⟨Hwp, HR⟩
  iapply (LStructWP_mono κ γt γf TermPost tid exits (post.frameL R) (post.frameR R) th
    (fun _ => by dsimp only [LStructPost.frameL, LStructPost.frameR, LStructPost.map]; iintro ⟨a, b⟩; iframe b a)
    (fun _ => by dsimp only [LStructPost.frameL, LStructPost.frameR, LStructPost.map]; iintro ⟨a, b⟩; iframe b a)
    (fun _ => by dsimp only [LStructPost.frameL, LStructPost.frameR, LStructPost.map]; iintro ⟨a, b⟩; iframe b a)
    (fun i _ => by
      dsimp only [LStructPost.frameL, LStructPost.frameR]
      rw [LStructPost.map_brkAt, LStructPost.map_brkAt]
      cases post.brk[i]? with | none => exact .rfl | some _ => dsimp only; iintro ⟨a, b⟩; iframe b a)
    (fun i _ => by
      dsimp only [LStructPost.frameL, LStructPost.frameR]
      rw [LStructPost.map_contAt, LStructPost.map_contAt]
      cases post.cont[i]? with | none => exact .rfl | some _ => dsimp only; iintro ⟨a, b⟩; iframe b a))
  iapply (LStructWP_frame_l κ γt γf TermPost tid exits post R th)
  iframe HR Hwp

theorem LStructWP_fupd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    (|={⊤}=> LStructWP κ γt γf TermPost tid F exits post th) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th :=
  LCfgWP_fupd κ γt γf TermPost tid _ th

theorem LStructWP_fupd_exits (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits post.fupd th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  unfold LStructWP
  iintro Hwp
  iapply (LCfgWP_fupd_exits κ γt γf TermPost tid _ th)
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th) $$ Hwp
  intro bb th' _
  iintro Hex
  unfold StructuredExits.toExits
  icases Hex with (⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%i, %h, Hp⟩ | ⟨%i, %h, Hp⟩)
  · imod Hp; imodintro; ileft; isplitr [Hp]; · ipureintro; exact h
    iexact Hp
  · imod Hp; imodintro; iright; ileft; isplitr [Hp]; · ipureintro; exact h
    iexact Hp
  · imod Hp; imodintro; iright; iright; ileft; isplitr [Hp]; · ipureintro; exact h
    iexact Hp
  · ihave Hq := (brkAt_map_mono (fun Q th => iprop(|={⊤}=> Q th)) (fun P => iprop(|={⊤}=> P))
      (fun _ _ => .rfl) (by iintro Hf; iexfalso; iexact Hf) post i th') $$ Hp
    imod Hq; imodintro; iright; iright; iright; ileft; iexists i
    isplitr [Hq]; · ipureintro; exact h
    iexact Hq
  · ihave Hq := (contAt_map_mono (fun Q th => iprop(|={⊤}=> Q th)) (fun P => iprop(|={⊤}=> P))
      (fun _ _ => .rfl) (by iintro Hf; iexfalso; iexact Hf) post i th') $$ Hp
    imod Hq; imodintro; iright; iright; iright; iright; iexists i
    isplitr [Hq]; · ipureintro; exact h
    iexact Hq

theorem LStructWP_lupd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {P : IProp GF} {exits : PolyStructuredExits} {post : LStructPost T GF}
    {th : Thread (BasicMem T)} :
    ⊢@{IProp GF}
      LUpd1 κ γt γf ⊤ F P -∗
      (P -∗ LStructWP κ γt γf TermPost tid F exits post th) -∗
      LStructWP κ γt γf TermPost tid F exits post th :=
  LCfgWP_lupd κ γt γf TermPost tid

theorem LStructWP_lupd_exits (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F exits (post.lupd κ γt γf F) th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  unfold LStructWP
  iintro Hwp
  iapply (LCfgWP_lupd_exits κ γt γf TermPost tid _ th)
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th) $$ Hwp
  intro bb th' _
  dsimp only [StructuredExits.toExits, LStructPost.toStructuredPost, LStructPost.lupd, LStructPost.map]
  iintro Hex
  icases Hex with (⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%h, Hp⟩ | ⟨%i, %h, Hp⟩ | ⟨%i, %h, Hp⟩)
  · iapply (LUpd_mono κ γt γf) $$ [] Hp
    iintro Hn; ileft; isplitr [Hn]; · ipureintro; exact h
    iexact Hn
  · iapply (LUpd_mono κ γt γf) $$ [] Hp
    iintro Hr; iright; ileft; isplitr [Hr]; · ipureintro; exact h
    iexact Hr
  · iapply (LUpd_mono κ γt γf) $$ [] Hp
    iintro Ha; iright; iright; ileft; isplitr [Ha]; · ipureintro; exact h
    iexact Ha
  · ihave Hq := (brkAt_map_mono (fun Q th => LUpd1 κ γt γf ⊤ F (Q th))
      (fun P => LUpd1 κ γt γf ⊤ F P)
      (fun _ _ => .rfl) (by iintro Hf; iexfalso; iexact Hf) post i th') $$ Hp
    iapply (LUpd_mono κ γt γf) $$ [] Hq
    iintro Hb; iright; iright; iright; ileft; iexists i
    isplitr [Hb]; · ipureintro; exact h
    iexact Hb
  · ihave Hq := (contAt_map_mono (fun Q th => LUpd1 κ γt γf ⊤ F (Q th))
      (fun P => LUpd1 κ γt γf ⊤ F P)
      (fun _ _ => .rfl) (by iintro Hf; iexfalso; iexact Hf) post i th') $$ Hp
    iapply (LUpd_mono κ γt γf) $$ [] Hq
    iintro Hc; iright; iright; iright; iright; iexists i
    isplitr [Hc]; · ipureintro; exact h
    iexact Hc

theorem LStructWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F F_ext : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hdisj : F ## F_ext) :
    LStructWP κ γt γf TermPost tid F exits post th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid (F ∪ F_ext) exits post th :=
  LCfgWP_naPool_frame κ γt γf TermPost tid _ th hdisj

theorem LStructWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F F' : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hsub : F ⊆ F') :
    LStructWP κ γt γf TermPost tid F exits post th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F' exits post th :=
  LCfgWP_naPool_mono κ γt γf TermPost tid _ th hsub

/-- Open a thread-pinned cancelable non-atomic invariant `NaCInv.na_cinv γt.naPool N γ P`
    across an entire `LStructWP` region (`F → F \ ↑N`), closing it automatically at all
    structured exits (`normal`, `ret`, `abort`, `brk`, `cont`). -/
theorem LStructWP_naCInv_open (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P : IProp GF}
    {exits : PolyStructuredExits} {post : LStructPost T GF}
    {th : Thread (BasicMem T)}
    (HNF : ↑N ⊆ F) :
    ⊢@{IProp GF}
      NaCInv.na_cinv γt.naPool N γ P -∗
      NaCInv.own γ q -∗
      (▷ P -∗ LStructWP κ γt γf TermPost tid (F \ ↑N) exits
        (post.frameL (iprop(▷ P))) th) -∗
      LStructWP κ γt γf TermPost tid F exits (post.frameL (NaCInv.own γ q)) th := by
  unfold LStructWP
  iintro #Hinv Hown Hbody
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th
    (fun bb th' _ => frameL_toExits_mono (NaCInv.own γ q) exits post bb th'))
  iapply (LCfgWP_naCInv_open κ γt γf TermPost tid HNF) $$ Hinv Hown
  iintro HP
  ihave Hreg := Hbody $$ HP
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th) $$ Hreg
  intro bb th' _
  iintro Hex
  unfold StructuredExits.toExits
  icases Hex with (⟨%h, HR, Hp⟩ | ⟨%h, HR, Hp⟩ | ⟨%h, HR, Hp⟩ | ⟨%i, %h, Hp⟩ | ⟨%i, %h, Hp⟩)
  · iframe HR; ileft; isplitr [Hp]; · ipureintro; exact h
    iexact Hp
  · iframe HR; iright; ileft; isplitr [Hp]; · ipureintro; exact h
    iexact Hp
  · iframe HR; iright; iright; ileft; isplitr [Hp]; · ipureintro; exact h
    iexact Hp
  · icases (brkAt_map_mono (fun Q th => iprop(▷ P ∗ Q th)) (fun Q => iprop(▷ P ∗ Q))
      (fun _ _ => .rfl) (by iintro Hf; iexfalso; iexact Hf) post i th') $$ Hp with ⟨HR, HQ⟩
    iframe HR; iright; iright; iright; ileft; iexists i
    isplitr [HQ]; · ipureintro; exact h
    iexact HQ
  · icases (contAt_map_mono (fun Q th => iprop(▷ P ∗ Q th)) (fun Q => iprop(▷ P ∗ Q))
      (fun _ _ => .rfl) (by iintro Hf; iexfalso; iexact Hf) post i th') $$ Hp with ⟨HR, HQ⟩
    iframe HR; iright; iright; iright; iright; iexists i
    isplitr [HQ]; · ipureintro; exact h
    iexact HQ

/-- Drop the `normal` exit target (`exits.withNormal none`) inside `LStructWP`
    (useful for unwind cleanup regions). -/
theorem LStructWP_withNormal_none (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F (exits.withNormal none) post th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  unfold LStructWP
  iintro Hwp
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th) $$ Hwp
  intro bb th' _
  dsimp only [StructuredExits.toExits, toStructuredExits_withNormal_none]
  iintro Hex
  icases Hex with (⟨%h, _⟩ | Hex)
  · cases h
  · iright; iexact Hex

end LStructWPCore

/-! ## Section 3: `LStmtsWP` & Compositional `PolyStructured` Rules -/

section PolyStructuredRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### Statement-List Execution (`LStmtsWP`) -/

/-- Execute a list of MiniRust statements `stmts` starting at statement index `idx` of basic
    block `bb` in `mfn`, threading `LLBCFrame κ γt γf` and `NaPool γt F` into continuation `K`. -/
noncomputable def LStmtsWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (mfn : Function) (bb : Nat) :
    List Statement → Nat → Thread (BasicMem T) → (Thread (BasicMem T) → IProp GF) → IProp GF
  | [], _, th, K => K th
  | stmt :: rest, idx, th, K =>
    iprop(▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th stmt
      (fun th1 => iprop(∃ callers1 fr1 up1,
        ⌜th1 = { stack := callers1 ++ [fr1], state := .Enabled, unwind_payloads := up1 } ∧
          fr1.func = mfn ∧ fr1.next_block = bbNameOfNat bb ∧ fr1.next_stmt = (idx : Int)⌝ ∗
        LStmtsWP κ γt γf TermPost tid F mfn bb rest (idx + 1)
          { stack := callers1 ++ [{ fr1 with next_stmt := (idx : Int) + 1 }],
            state := .Enabled, unwind_payloads := up1 } K)))

theorem LStmtsWP_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (mfn : Function) (bb idx : Nat)
    (th : Thread (BasicMem T)) (K : Thread (BasicMem T) → IProp GF) :
    LStmtsWP κ γt γf TermPost tid F mfn bb [] idx th K = K th := rfl

theorem LStmtsWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (mfn : Function) (bb : Nat)
    (stmts : List Statement) (idx : Nat) (th : Thread (BasicMem T))
    (K₁ K₂ : Thread (BasicMem T) → IProp GF) :
    ⊢@{IProp GF}
      (∀ th', K₁ th' -∗ K₂ th') -∗
      LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th K₁ -∗
      LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th K₂ := by
  induction stmts generalizing idx th with
  | nil =>
    dsimp only [LStmtsWP]
    iintro Hw Hk
    iapply Hw $$ Hk
  | cons stmt rest ih =>
    dsimp only [LStmtsWP]
    iintro Hw Hstep
    inext
    iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hw] Hstep
    iintro %th1 ⟨%c1, %fr1, %up1, %hp, Hrest⟩
    iexists c1, fr1, up1
    isplitr [Hw Hrest]; · ipureintro; exact hp
    iapply (ih (idx + 1) _) $$ Hw Hrest

theorem LStmtsWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (mfn : Function) (bb : Nat)
    (stmts : List Statement) (idx : Nat) (th : Thread (BasicMem T))
    (K₁ K₂ : Thread (BasicMem T) → IProp GF)
    (hmono : ∀ th', K₁ th' ⊢@{IProp GF} K₂ th') :
    LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th K₁ ⊢@{IProp GF}
      LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th K₂ := by
  iintro H
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn bb stmts idx th K₁ K₂) $$ [] H
  iintro %th' Hk; iapply (hmono th') $$ Hk

theorem LStmtsWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (mfn : Function) (bb : Nat)
    (stmts : List Statement) (idx : Nat) (th : Thread (BasicMem T))
    (K : Thread (BasicMem T) → IProp GF) (R : IProp GF) :
    LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th K ∗ R ⊢@{IProp GF}
      LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th (fun th' => iprop(K th' ∗ R)) := by
  iintro ⟨H, HR⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn bb stmts idx th K _) $$ [HR] H
  iintro %th' Hk
  iframe Hk HR

/-- Unpack one `PolyStatement` step from `LStmtsWP` using `StmtListInst`, handling both
    a lowered MiniRust statement (`StmtListInst.cons`) and a skipped non-entry local
    `.Validate (.Local lid) false` (`StmtListInst.skipNoSafePtrValidate`, 0 MiniRust steps). -/
theorem LStmtsWP_poly_step (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (tbl : MonoTables) (mfn : Function) (bb : Nat)
    (ps : PolyStatement) (pRest : List PolyStatement) (mStmts : List Statement)
    (idx : Nat) (th : Thread (BasicMem T)) (K : Thread (BasicMem T) → IProp GF)
    (hrel : StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals (ps :: pRest) mStmts) :
    ((∀ ms mRest,
      ⌜mStmts = ms :: mRest ∧
        StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv ps ms ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals pRest mRest⌝ -∗
      ▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th ms
        (fun th1 => iprop(∃ callers1 fr1 up1,
          ⌜th1 = { stack := callers1 ++ [fr1], state := .Enabled, unwind_payloads := up1 } ∧
            fr1.func = mfn ∧ fr1.next_block = bbNameOfNat bb ∧ fr1.next_stmt = (idx : Int)⌝ ∗
          LStmtsWP κ γt γf TermPost tid F mfn bb mRest (idx + 1)
            { stack := callers1 ++ [{ fr1 with next_stmt := (idx : Int) + 1 }],
              state := .Enabled, unwind_payloads := up1 } K))) ∧
     (∀ lid lty,
      ⌜ps = .Validate (.Local lid) false ∧
        mfn.locals.get ⟨mkName lid⟩ = some lty ∧
        (!tyHasSafePtr lty) = true ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals pRest mStmts⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn bb mStmts idx th K)) ⊢@{IProp GF}
      LStmtsWP κ γt γf TermPost tid F mfn bb mStmts idx th K := by
  cases hrel with
  | cons _ _ ms mRest hs htl =>
    iintro H
    ihave Hcons := BI.and_elim_l $$ H
    dsimp only [LStmtsWP]
    iapply Hcons $$ %ms %mRest []
    ipureintro; exact ⟨rfl, hs, htl⟩
  | skipNoSafePtrValidate lid lty _ _ hloc hno htl =>
    iintro H
    ihave Hskip := BI.and_elim_r $$ H
    iapply Hskip $$ %lid %lty []
    ipureintro; exact ⟨rfl, hloc, hno, htl⟩

/-- Streamlined `LStmtsWP_poly_step` corollary when `ps` is not a local non-entry `.Validate`
    (no `skipNoSafePtrValidate` case split). -/
theorem LStmtsWP_poly_step_cons (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (tbl : MonoTables) (mfn : Function) (bb : Nat)
    (ps : PolyStatement) (pRest : List PolyStatement) (mStmts : List Statement)
    (idx : Nat) (th : Thread (BasicMem T)) (K : Thread (BasicMem T) → IProp GF)
    (hrel : StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals (ps :: pRest) mStmts)
    (hnotVal : ∀ lid, ps ≠ .Validate (.Local lid) false) :
    (∀ ms mRest,
      ⌜mStmts = ms :: mRest ∧
        StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv ps ms ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals pRest mRest⌝ -∗
      ▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th ms
        (fun th1 => iprop(∃ callers1 fr1 up1,
          ⌜th1 = { stack := callers1 ++ [fr1], state := .Enabled, unwind_payloads := up1 } ∧
            fr1.func = mfn ∧ fr1.next_block = bbNameOfNat bb ∧ fr1.next_stmt = (idx : Int)⌝ ∗
          LStmtsWP κ γt γf TermPost tid F mfn bb mRest (idx + 1)
            { stack := callers1 ++ [{ fr1 with next_stmt := (idx : Int) + 1 }],
              state := .Enabled, unwind_payloads := up1 } K))) ⊢@{IProp GF}
      LStmtsWP κ γt γf TermPost tid F mfn bb mStmts idx th K := by
  iintro Hcons
  iapply (LStmtsWP_poly_step κ γt γf TermPost tid F tbl mfn bb ps pRest mStmts idx th K hrel)
  isplit
  · iexact Hcons
  · iintro %lid %lty %⟨hps, _⟩
    exact absurd hps (hnotVal lid)

/-- Finish an empty polymorphic statement list (`StmtListInst ... [] mStmts` implies `mStmts = []`),
    yielding continuation `K th`. -/
theorem LStmtsWP_poly_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset) (tbl : MonoTables) (mfn : Function) (bb : Nat)
    (mStmts : List Statement)
    (idx : Nat) (th : Thread (BasicMem T)) (K : Thread (BasicMem T) → IProp GF)
    (hrel : StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals [] mStmts) :
    K th ⊢@{IProp GF}
      LStmtsWP κ γt γf TermPost tid F mfn bb mStmts idx th K := by
  cases hrel
  exact .rfl

/-- Soundness of `LStmtsWP`: executing `mbb.statements.drop idx` from `ThreadAtStmt mfn bb idx th`
    and continuing with `LCfgWP` at `ThreadAtStmt mfn bb mbb.statements.length` proves `LCfgWP`. -/
theorem LStmtsWP_sound (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (mfn : Function) (bb : Nat) (mbb : BasicBlock)
    (hblk : mfn.blocks.get (bbNameOfNat bb) = some mbb)
    (stmts : List Statement) (idx : Nat) (th : Thread (BasicMem T))
    (K : Thread (BasicMem T) → IProp GF)
    (hle : idx ≤ mbb.statements.length)
    (hdrop : mbb.statements.drop idx = stmts)
    (hat : ThreadAtStmt mfn bb idx th)
    (hK : ∀ th', ThreadAtStmt mfn bb mbb.statements.length th' →
      K th' ⊢@{IProp GF} LCfgWP κ γt γf TermPost tid F exits th') :
    LStmtsWP κ γt γf TermPost tid F mfn bb stmts idx th K ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  induction stmts generalizing idx th with
  | nil =>
    have hge : mbb.statements.length ≤ idx := List.drop_eq_nil_iff.mp hdrop
    have heq : idx = mbb.statements.length := Nat.le_antisymm hle hge
    subst heq
    exact hK th hat
  | cons stmt rest ih =>
    rcases hat with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
    obtain ⟨hlt, hlen, hidx⟩ := list_drop_indexAtM hdrop
    have hblk' : fr.func.blocks.get fr.next_block = some mbb := by
      rw [hfunc, hnb, hblk]
    have hne' : (fr.next_stmt == mbb.statements.len) = false := by
      rw [hns]; exact hlen
    have hstmt' : mbb.statements.indexAtM fr.next_stmt = .ret stmt := by
      rw [hns]; exact hidx
    dsimp only [LStmtsWP]
    iintro Hstep
    iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up mbb stmt hblk' hne' hstmt')
    inext
    iapply (LStmtWP_mono κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ Hstep
    intro th1
    iintro ⟨%callers1, %fr1, %up1, %⟨hth1, hfunc1, hnb1, hns1⟩, Hrest⟩
    iexists callers1, fr1
    isplitr [Hrest]
    · ipureintro
      rw [hth1]
      exact ⟨rfl, rfl⟩
    · have hdrop' : mbb.statements.drop (idx + 1) = rest := by
        rw [← List.drop_drop, hdrop]
        rfl
      have hat' : ThreadAtStmt mfn bb (idx + 1)
          { stack := callers1 ++ [{ fr1 with next_stmt := (idx : Int) + 1 }],
            state := .Enabled, unwind_payloads := up1 } :=
        ⟨callers1, { fr1 with next_stmt := (idx : Int) + 1 }, up1, rfl, hfunc1, hnb1,
          by simp [Int.natCast_succ]⟩
      have hth_eq :
          ({ th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] } :
            Thread (BasicMem T)) =
          { stack := callers1 ++ [{ fr1 with next_stmt := (idx : Int) + 1 }],
            state := .Enabled, unwind_payloads := up1 } := by
        rw [hth1, hns1]
      rw [hth_eq]
      iapply (ih (idx + 1) _ hlt hdrop' hat') $$ Hrest

/-- Execute a single MiniRust statement at `ThreadAtStmt mfn bb idx th` and advance to `idx + 1`. -/
theorem lstruct_stmt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (mfn : Function) (bb idx : Nat) (mbb : BasicBlock) (stmt : Statement)
    (hblk : mfn.blocks.get (bbNameOfNat bb) = some mbb)
    (hle : idx < mbb.statements.length)
    (hget : mbb.statements[idx]? = some stmt)
    (th : Thread (BasicMem T)) (hat : ThreadAtStmt mfn bb idx th) :
    ▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th stmt
        (fun th1 => iprop(∃ callers1 fr1 up1,
          ⌜th1 = { stack := callers1 ++ [fr1], state := .Enabled, unwind_payloads := up1 } ∧
            fr1.func = mfn ∧ fr1.next_block = bbNameOfNat bb ∧ fr1.next_stmt = (idx : Int)⌝ ∗
          LStructWP κ γt γf TermPost tid F exits post
            { stack := callers1 ++ [{ fr1 with next_stmt := (idx : Int) + 1 }],
              state := .Enabled, unwind_payloads := up1 })) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  rcases hat with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
  have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
  have hne' : (fr.next_stmt == mbb.statements.len) = false := by
    rw [hns]; change ((idx : Int) == (mbb.statements.length : Int)) = false
    exact beq_false_of_ne (by omega)
  have hidx' : mbb.statements.indexAtM fr.next_stmt = .ret stmt := by
    rw [hns]
    unfold SpecList.indexAtM assertM
    have hge : decide ((idx : Int) ≥ 0) = true := decide_eq_true (Int.natCast_nonneg idx)
    have htoNat : (idx : Int).toNat = idx := Int.toNat_natCast idx
    simp only [hge, ↓reduceIte, htoNat, hget, Option.unwrapM,
      Bind.bind, Pure.pure, Specr.ITree.bind, Specr.ITree.pure]
  unfold LStructWP
  iintro Hstep
  iapply (LCfgWP_stmt κ γt γf TermPost tid _ callers fr up mbb stmt hblk' hne' hidx')
  inext
  iapply (LStmtWP_mono κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ Hstep
  intro th1
  iintro ⟨%c1, %fr1, %up1, %⟨hth1, _, _, hns1⟩, Hcont⟩
  iexists c1, fr1
  isplitr [Hcont]
  · ipureintro; rw [hth1]; exact ⟨rfl, rfl⟩
  · rw [hth1, hns1]; iexact Hcont

/-! ### Compositional Block & Control-Flow Rules over `PolyStructured` -/

/-- Zero-step normal exit when already at `exits.normal = some bb`. -/
theorem lstruct_empty (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (bb : Nat) (th : Thread (BasicMem T))
    (hnorm : exits.normal = some bb) :
    ⌜th.curBlock? = some (bbNameOfNat bb)⌝ ∗ post.normal th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  unfold LStructWP
  iintro ⟨%hcur, Hp⟩
  iapply (LCfgWP_exit κ γt γf TermPost tid _ (bbNameOfNat bb) th)
  isplitr [Hp]; · ipureintro; exact hcur
  dsimp only [StructuredExits.toExits, toStructuredExits_normal, LStructPost.toStructuredPost]
  ileft; isplitr [Hp]; · ipureintro; simp [hnorm]
  iexact Hp

/-- `ThreadAtBlock`-indexed variant of `lstruct_empty`. -/
theorem lstruct_empty_at (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (mfn : Function) (bb : Nat) (th : Thread (BasicMem T))
    (hnorm : exits.normal = some bb) (hat : ThreadAtBlock mfn bb th) :
    post.normal th ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hp
  iapply (lstruct_empty κ γt γf TermPost tid exits post bb th hnorm)
  isplitr [Hp]; · ipureintro; exact hat.curBlock?
  iexact Hp

/-- Sequential composition of two structured regions joined at `mid : Nat`. -/
theorem lstruct_seq (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (mid : Nat) (Mid : Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F (exits.withNormal (some mid)) (post.withNormal Mid) th ∗
      (∀ th', ⌜th'.curBlock? = some (bbNameOfNat mid)⌝ -∗ Mid th' -∗
        LStructWP κ γt γf TermPost tid F exits post th') ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  unfold LStructWP
  iintro ⟨H1, H2⟩
  iapply (LCfgWP_seq κ γt γf TermPost tid _ _ th)
  isplitl [H1]; · iexact H1
  dsimp only [StructuredExits.toExits, toStructuredExits_withNormal_some,
    LStructPost.toStructuredPost, LStructPost.withNormal_normal, LStructPost.withNormal_ret,
    LStructPost.withNormal_abort, LStructPost.brkAt, LStructPost.contAt,
    LStructPost.withNormal_brk, LStructPost.withNormal_cont]
  iintro %bb %th' %hcur Hex1
  icases Hex1 with (⟨%hn, Hmid⟩ | ⟨%hr, Hret⟩ | ⟨%ha, Hab⟩ | ⟨%i, %hb, Hbrk⟩ | ⟨%i, %hc, Hcont⟩)
  · have hbb : bbNameOfNat mid = bb := Option.some.inj hn
    subst hbb
    iapply H2 $$ [] Hmid
    ipureintro; exact hcur
  · iapply (LCfgWP_exit κ γt γf TermPost tid _ bb th')
    isplitr [Hret]; · ipureintro; exact hcur
    dsimp only [StructuredExits.toExits]; iright; ileft; isplitr [Hret]; · ipureintro; exact hr
    iexact Hret
  · iapply (LCfgWP_exit κ γt γf TermPost tid _ bb th')
    isplitr [Hab]; · ipureintro; exact hcur
    dsimp only [StructuredExits.toExits]; iright; iright; ileft; isplitr [Hab]
    · ipureintro; exact ha
    iexact Hab
  · iapply (LCfgWP_exit κ γt γf TermPost tid _ bb th')
    isplitr [Hbrk]; · ipureintro; exact hcur
    dsimp only [StructuredExits.toExits]; iright; iright; iright; ileft; iexists i
    isplitr [Hbrk]; · ipureintro; exact hb
    iexact Hbrk
  · iapply (LCfgWP_exit κ γt γf TermPost tid _ bb th')
    isplitr [Hcont]; · ipureintro; exact hcur
    dsimp only [StructuredExits.toExits]; iright; iright; iright; iright; iexists i
    isplitr [Hcont]; · ipureintro; exact hc
    iexact Hcont

/-- Sequential composition threading `ThreadAtBlock mfn mid th'` across `mid`. -/
theorem lstruct_seq_at (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (mfn : Function) (mid : Nat) (Mid : Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LStructWP κ γt γf TermPost tid F (exits.withNormal (some mid))
        (post.withNormal (fun th' => iprop(⌜ThreadAtBlock mfn mid th'⌝ ∗ Mid th'))) th ∗
      (∀ th', ⌜ThreadAtBlock mfn mid th'⌝ -∗ Mid th' -∗
        LStructWP κ γt γf TermPost tid F exits post th') ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro ⟨H1, H2⟩
  iapply (lstruct_seq κ γt γf TermPost tid exits post mid
    (fun th' => iprop(⌜ThreadAtBlock mfn mid th'⌝ ∗ Mid th')) th)
  isplitl [H1]; · iexact H1
  iintro %th' _ ⟨%hat, Hmid⟩
  iapply H2 $$ [] Hmid
  ipureintro; exact hat

/-- Generic block-entry hook (`lstruct_term_block`): executes `mbb.statements` from
    `ThreadAtBlock mfn entry th` via `LStmtsWP`, then passes `th_end` (with `next_stmt = mbb.statements.length`)
    and `BlockInst` to the terminator continuation. -/
theorem lstruct_term_block (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {pbb : PolyBasicBlock}
    (hlookup : lookupBlock? pf.blocks entry = some pbb)
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        BlockInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals pbb mbb⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(⌜ThreadAtStmt mfn entry mbb.statements.length th_end⌝ -∗
          LStructWP κ γt γf TermPost tid F exits post th_end))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  obtain ⟨mbb, hblk, hbi⟩ := standardFunInst_lookupBlock? hstd hlookup
  iintro Hbody
  ihave Hm := Hbody $$ %mbb []
  · ipureintro; exact ⟨hblk, hbi⟩
  unfold LStructWP
  iapply (LStmtsWP_sound κ γt γf TermPost tid _ mfn entry mbb hblk mbb.statements 0 th _
    (Nat.zero_le _) rfl hat) $$ Hm
  intro th_end hat_end
  iintro Hrest
  iapply Hrest
  ipureintro; exact hat_end

private theorem lcfg_goto_at (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (mfn : Function) (bb target : Nat) (mbb : BasicBlock)
    (hblk : mfn.blocks.get (bbNameOfNat bb) = some mbb)
    (hterm : mbb.terminator = .Goto (bbNameOfNat target))
    (th : Thread (BasicMem T)) (hat : ThreadAtStmt mfn bb mbb.statements.length th) :
    ▷ (∀ th', ⌜th.jumpToBlock (bbNameOfNat target) = .ret th'⌝ -∗
        LCfgWP κ γt γf TermPost tid F exits th') ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  rcases hat with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
  have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
  have heq' : (fr.next_stmt == mbb.statements.len) = true := by
    rw [hns]; change ((mbb.statements.length : Int) == (mbb.statements.length : Int)) = true
    exact beq_self_eq_true _
  have hjmp := Thread.jumpToBlock_append_singleton callers fr .Enabled up (bbNameOfNat target)
  iintro Hcont
  iapply (LCfgWP_goto κ γt γf TermPost tid exits callers fr up mbb (bbNameOfNat target)
    hblk' heq' hterm)
  inext
  iapply Hcont $$ %_ []
  ipureintro; exact hjmp

/-- Execute a `PolyStructured.stmts` block (statements + `Goto next` to `exits.normal = some next`). -/
theorem lstruct_stmts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry next : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto next, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (hnorm : exits.normal = some next)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat next)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat next) = .ret th' ∧ ThreadAtBlock mfn next th'⌝ -∗
          post.normal th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  have hterm := blockInst_goto hbi
  ihave Hstmts := Hbody $$ %mbb []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hpost %hat_end
  unfold LStructWP
  iapply (lcfg_goto_at κ γt γf TermPost tid _ mfn entry next mbb hblk hterm th_end hat_end)
  inext
  iintro %th' %hjmp
  have h := lstruct_empty_at κ γt γf TermPost tid (F := F) exits post mfn next th' hnorm
    (hat_end.jumpToBlock hjmp)
  unfold LStructWP at h
  iapply h
  iapply Hpost $$ %th' []
  ipureintro; exact ⟨hjmp, hat_end.jumpToBlock hjmp⟩

/-- One-step `Goto next` rule for an empty-statement block jumping to `exits.normal = some next`. -/
theorem lstruct_skip (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry next : Nat} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := [], terminator := .Goto next, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (hnorm : exits.normal = some next)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    ▷ (∀ th', ⌜th.jumpToBlock (bbNameOfNat next) = .ret th' ∧ ThreadAtBlock mfn next th'⌝ -∗
        post.normal th') ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hpost
  iapply (lstruct_stmts κ γt γf TermPost tid hstd hlookup exits post hnorm th hat)
  iintro %mbb %⟨_, hrel, _⟩
  rcases mbb with ⟨mstmts, mterm, mkind⟩
  cases hrel
  dsimp only [LStmtsWP]
  iexact Hpost

/-- Execute a block ending in `Goto target` and continue in `LStructWP` at `target`. -/
theorem lstruct_goto (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry target : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto target, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat target)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat target) = .ret th' ∧ ThreadAtBlock mfn target th'⌝ -∗
          LStructWP κ γt γf TermPost tid F exits post th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  have hterm := blockInst_goto hbi
  ihave Hstmts := Hbody $$ %mbb []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hcont %hat_end
  unfold LStructWP
  iapply (lcfg_goto_at κ γt γf TermPost tid _ mfn entry target mbb hblk hterm th_end hat_end)
  inext
  iintro %th' %hjmp
  iapply Hcont $$ %th' []
  ipureintro; exact ⟨hjmp, hat_end.jumpToBlock hjmp⟩

private theorem lstruct_goto_exit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry target : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto target, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Q : Thread (BasicMem T) → IProp GF)
    (hQ : ∀ th', ThreadAtBlock mfn target th' →
      Q th' ⊢@{IProp GF} exits.toStructuredExits.toExits post.toStructuredPost (bbNameOfNat target) th')
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat target)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat target) = .ret th' ∧ ThreadAtBlock mfn target th'⌝ -∗
          Q th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_goto κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %hm
  ihave Hstmts := Hbody $$ %mbb []
  · ipureintro; exact hm
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hq
  inext
  iintro %th' %⟨hjmp, hat'⟩
  unfold LStructWP
  iapply (LCfgWP_exit κ γt γf TermPost tid _ (bbNameOfNat target) th')
  isplitr [Hq]; · ipureintro; exact hat'.curBlock?
  iapply (hQ th' hat')
  iapply Hq $$ %th' []
  ipureintro; exact ⟨hjmp, hat'⟩

/-- Break out of `depth`-th enclosing loop via `exits.brk[depth]? = some target`. -/
theorem lstruct_brk (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry depth target : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto target, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (hbrk : exits.brk[depth]? = some target)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat target)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat target) = .ret th' ∧ ThreadAtBlock mfn target th'⌝ -∗
          post.brkAt depth th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  refine lstruct_goto_exit κ γt γf TermPost tid hstd hlookup exits post (post.brkAt depth) ?_ th hat
  intro th' _
  dsimp only [StructuredExits.toExits, toStructuredExits_brk, LStructPost.toStructuredPost]
  iintro Hb; iright; iright; iright; ileft; iexists depth
  isplitr [Hb]; · ipureintro; exact toStructuredExits_brk_getElem?_some hbrk
  iexact Hb

/-- Convenience `lstruct_brk` variant taking an explicit `Q_brk` from `post.brk[depth]? = some Q_brk`. -/
theorem lstruct_brk_get (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry depth target : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto target, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    {Q_brk : Thread (BasicMem T) → IProp GF}
    (hbrk : exits.brk[depth]? = some target)
    (hq : post.brk[depth]? = some Q_brk)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat target)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat target) = .ret th' ∧ ThreadAtBlock mfn target th'⌝ -∗
          Q_brk th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  rw [← LStructPost.brkAt_some hq]
  exact lstruct_brk κ γt γf TermPost tid hstd hlookup exits post hbrk th hat

/-- Continue to `depth`-th enclosing loop header via `exits.cont[depth]? = some target`. -/
theorem lstruct_cont (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry depth target : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto target, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (hcont : exits.cont[depth]? = some target)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat target)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat target) = .ret th' ∧ ThreadAtBlock mfn target th'⌝ -∗
          post.contAt depth th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  refine lstruct_goto_exit κ γt γf TermPost tid hstd hlookup exits post (post.contAt depth) ?_ th hat
  intro th' _
  dsimp only [StructuredExits.toExits, toStructuredExits_cont, LStructPost.toStructuredPost]
  iintro Hc; iright; iright; iright; iright; iexists depth
  isplitr [Hc]; · ipureintro; exact toStructuredExits_cont_getElem?_some hcont
  iexact Hc

/-- Convenience `lstruct_cont` variant taking an explicit `Q_cont` from `post.cont[depth]? = some Q_cont`. -/
theorem lstruct_cont_get (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry depth target : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto target, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    {Q_cont : Thread (BasicMem T) → IProp GF}
    (hcont : exits.cont[depth]? = some target)
    (hq : post.cont[depth]? = some Q_cont)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat target)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat target) = .ret th' ∧ ThreadAtBlock mfn target th'⌝ -∗
          Q_cont th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  rw [← LStructPost.contAt_some hq]
  exact lstruct_cont κ γt γf TermPost tid hstd hlookup exits post hcont th hat

/-- Jump to the structured return exit `exits.ret = some retBb` (`PolyStructured.retGoto`). -/
theorem lstruct_retGoto (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry retBb : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto retBb, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (hret : exits.ret = some retBb)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat retBb)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat retBb) = .ret th' ∧ ThreadAtBlock mfn retBb th'⌝ -∗
          post.ret th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  refine lstruct_goto_exit κ γt γf TermPost tid hstd hlookup exits post post.ret ?_ th hat
  intro th' _
  dsimp only [StructuredExits.toExits, toStructuredExits_ret, LStructPost.toStructuredPost]
  iintro Hr; iright; ileft; isplitr [Hr]; · ipureintro; simp [hret]
  iexact Hr

/-- Jump to the structured abort exit `exits.abort = some abortBb` (`PolyStructured.abortGoto`). -/
theorem lstruct_abortGoto (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry abortBb : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Goto abortBb, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (habort : exits.abort = some abortBb)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Goto (bbNameOfNat abortBb)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ (∀ th',
          ⌜th_end.jumpToBlock (bbNameOfNat abortBb) = .ret th' ∧ ThreadAtBlock mfn abortBb th'⌝ -∗
          post.abort th')))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  refine lstruct_goto_exit κ γt γf TermPost tid hstd hlookup exits post post.abort ?_ th hat
  intro th' _
  dsimp only [StructuredExits.toExits, toStructuredExits_abort, LStructPost.toStructuredPost]
  iintro Ha; iright; iright; ileft; isplitr [Ha]; · ipureintro; simp [habort]
  iexact Ha

/-- Execute a `PolyStructured.ret` block (`.Return` terminator returning to caller via
    `cfg_region_wp_return_backToCaller`). -/
theorem lstruct_ret (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Return, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Return⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(∃ callers caller_fr fr up nb ub
            caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D,
          ⌜th_end = { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } ∧
            fr.func = mfn ∧ fr.next_block = bbNameOfNat entry ∧
            fr.next_stmt = (mbb.statements.length : Int) ∧
            fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
            fr.func.locals.get fr.func.ret = some callee_ty ∧
            fr.locals.get fr.func.ret = some ret_local_ptr ∧
            fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff ∧
            callee_ty.Wf T pc.env.prog ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          D ∗
          (∃ ret_id ret_sz ret_al,
            ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
              callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
            alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
            alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
          place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
          listSep (local_slot_res T pc.env fr.func) (pref ++ suff) ∗
          place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
          (D -∗
            place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
            LStructWP κ γt γf TermPost tid F exits post
              { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  have hterm := blockInst_return hbi
  ihave Hstmts := Hbody $$ %mbb []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hret %_
  icases Hret with ⟨%callers, %caller_fr, %fr, %up, %nb, %ub, %caller_ret_ptr, %ret_local_ptr,
    %callee_ty, %ret_val, %pref, %suff, %D,
    %⟨hth_eq, hfunc, hnb, hns, hpop, hretTy, hloc, hent, hwf, hDeref⟩,
    HD, Hret_alloc, Hret_pts, Hother, Hdst, Hcont⟩
  subst th_end
  have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
  have heq' : (fr.next_stmt == mbb.statements.len) = true := by
    rw [hns]; change ((mbb.statements.length : Int) == (mbb.statements.length : Int)) = true
    exact beq_self_eq_true _
  unfold LStructWP LCfgWP
  iintro Hfr_in Hp_in
  iapply (cfg_region_wp_return_backToCaller hwide pc.env TermPost tid _ caller_fr fr callers up
    mbb nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D
    hblk' heq' hterm hpop hretTy hloc hent hwf hDeref)
  isplitl [HD]; · iexact HD
  isplitl [Hret_alloc]; · iexact Hret_alloc
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hother]; · iexact Hother
  isplitl [Hdst]; · iexact Hdst
  iintro HD' Hdst'
  ihave Hwp := Hcont $$ HD' Hdst'
  iapply Hwp $$ Hfr_in Hp_in

private theorem lvalTypedListWP_nil_post (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (Φ : List (MrValue × Ty) → IProp GF) :
    Φ [] ⊢@{IProp GF} LValTypedListWP κ γt γf SpawnOblig TermPost tid E F F self [] Φ := by
  unfold LValTypedListWP
  iintro HΦ Hframe Hpool
  dsimp only [SpecList.mapStateM, Pure.pure, ExceptT.pure, Specr.ITree.pure, ExceptT.run, ExceptT.mk]
  rw [embedLangStep_ret_ok]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool HΦ

/-- Execute a `PolyStructured.abort` block (`.Intrinsic .Abort [] retPlace none`). -/
theorem lstruct_abort (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {ss : List PolyStatement} {kind : BbKind} {retPlace : PolyPlaceExpr}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Intrinsic .Abort [] retPlace none, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb mRet,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv retPlace mRet ∧
        mbb.terminator = .Intrinsic .Abort [] mRet none⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          ⊤ F F th_end mRet (fun _ _ => TermPost .Abort)))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  obtain ⟨mArgs, mRet, hargs, hret, hterm⟩ := blockInst_intrinsic hbi
  cases hargs
  dsimp only [PolyIntrinsicOp.toMini, Option.map_none] at hterm
  ihave Hstmts := Hbody $$ %mbb %mRet []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hret, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hpl %hat_end
  rcases hat_end with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
  have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
  have heq' : (fr.next_stmt == mbb.statements.len) = true := by
    rw [hns]; change ((mbb.statements.length : Int) == (mbb.statements.length : Int)) = true
    exact beq_self_eq_true _
  unfold LStructWP
  iapply (LCfgWP_abort κ γt γf TermPost tid _ callers fr up mbb [] mRet none hblk' heq' hterm)
  inext
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %_ %_ Hab
  iapply (lvalTypedListWP_nil_post κ γt γf (threadWP pc.env TermPost) NoErrPost tid)
  iexact Hab

/-- Exfalso rule for `PolyStructured.unreachable` (`False ⊢ LStructWP ...`). -/
theorem lstruct_unreachable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {ss : List PolyStatement} {kind : BbKind}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Unreachable, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        mbb.terminator = .Unreachable⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th (fun _ => iprop(False))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  have hterm := blockInst_unreachable hbi
  ihave Hstmts := Hbody $$ %mbb []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hfalse %hat_end
  rcases hat_end with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
  have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
  have heq' : (fr.next_stmt == mbb.statements.len) = true := by
    rw [hns]; change ((mbb.statements.length : Int) == (mbb.statements.length : Int)) = true
    exact beq_self_eq_true _
  unfold LStructWP
  iapply (LCfgWP_unreachable κ γt γf TermPost tid _ callers fr up mbb hblk' heq' hterm)
  iexact Hfalse

private theorem lcfg_switch_at (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (mfn : Function) (bb : Nat) (mbb : BasicBlock)
    (mScrut : ValueExpr) (cmap : SpecMap Int BbName) (fallback : BbName)
    (hblk : mfn.blocks.get (bbNameOfNat bb) = some mbb)
    (hterm : mbb.terminator = .Switch mScrut cmap fallback)
    (th : Thread (BasicMem T)) (hat : ThreadAtStmt mfn bb mbb.statements.length th) :
    ▷ LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th mScrut
      (fun val _ => iprop(∃ v : Int, ∃ th',
        ⌜val = Value.Int v ∧
          th.jumpToBlock ((cmap.get v).getD fallback) = .ret th' ∧
          th'.state = .Enabled⌝ ∗
        LCfgWP κ γt γf TermPost tid F exits th')) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  rcases hat with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
  have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
  have heq' : (fr.next_stmt == mbb.statements.len) = true := by
    rw [hns]; change ((mbb.statements.length : Int) == (mbb.statements.length : Int)) = true
    exact beq_self_eq_true _
  exact LCfgWP_switch κ γt γf TermPost tid exits callers fr up mbb mScrut cmap fallback
    hblk' heq' hterm

/-- General n-way switch rule for `PolyStructured.switch`, executing `ss` via `LStmtsWP`,
    evaluating `mScrut` via `LValWP` to `.Int v`, and dispatching to matching `cases` or `fallback`. -/
theorem lstruct_switch (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {ss : List PolyStatement} {kind : BbKind}
    {scrut : PolyValueExpr} {cases : List (Int × Nat)} {fallback : Nat}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Switch scrut cases fallback, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb mScrut cmap,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv scrut mScrut ∧
        cmap = cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) SpecMap.empty ∧
        mbb.terminator = .Switch mScrut cmap (bbNameOfNat fallback)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          ⊤ F F th_end mScrut
          (fun val _ => iprop(∃ v : Int, ⌜val = .Int v⌝ ∗
            ((∃ tgt th_next,
                ⌜(v, tgt) ∈ cases ∧ cmap.get v = some (bbNameOfNat tgt) ∧
                  th_end.jumpToBlock (bbNameOfNat tgt) = .ret th_next ∧
                  ThreadAtBlock mfn tgt th_next⌝ ∗
                LStructWP κ γt γf TermPost tid F exits post th_next) ∨
              (∃ th_fb,
                ⌜(∀ tgt, (v, tgt) ∉ cases) ∧ cmap.get v = none ∧
                  th_end.jumpToBlock (bbNameOfNat fallback) = .ret th_fb ∧
                  ThreadAtBlock mfn fallback th_fb⌝ ∗
                LStructWP κ γt γf TermPost tid F exits post th_fb))))))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  obtain ⟨mScrut, cmap, hval, hcmap, hterm⟩ := blockInst_switch hbi
  ihave Hstmts := Hbody $$ %mbb %mScrut %cmap []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hval, hcmap, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hsw %hat_end
  unfold LStructWP
  iapply (lcfg_switch_at κ γt γf TermPost tid _ mfn entry mbb mScrut cmap
    (bbNameOfNat fallback) hblk hterm th_end hat_end)
  inext
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hsw
  iintro %val %_ ⟨%v, %hv, (⟨%tgt, %th_next, %⟨_, hget, hjmp, hat'⟩, Hnext⟩ |
    ⟨%th_fb, %⟨_, hget, hjmp, hat'⟩, Hfb⟩)⟩
  · iexists v, th_next
    isplitr [Hnext]
    · ipureintro; refine ⟨hv, ?_, hat'.state⟩
      rw [hget]; exact hjmp
    · iexact Hnext
  · iexists v, th_fb
    isplitr [Hfb]
    · ipureintro; refine ⟨hv, ?_, hat'.state⟩
      rw [hget]; exact hjmp
    · iexact Hfb

/-- Boolean if/then/else rule over a `PolyStructured.switch` block (`[(1, thenBb)] elseBb`
    or arbitrary `cases` mapping `v` to `thenBb` vs `elseBb`). -/
theorem lstruct_ite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {ss : List PolyStatement} {kind : BbKind}
    {scrut : PolyValueExpr} {cases : List (Int × Nat)} {fallback : Nat}
    (thenBb elseBb : Nat)
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Switch scrut cases fallback, kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb mScrut cmap,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv scrut mScrut ∧
        cmap = cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) SpecMap.empty ∧
        mbb.terminator = .Switch mScrut cmap (bbNameOfNat fallback)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          ⊤ F F th_end mScrut
          (fun val _ => iprop(∃ v b th_next,
            ⌜val = .Int v ∧
              (cmap.get v).getD (bbNameOfNat fallback) =
                bbNameOfNat (if (b : Bool) then thenBb else elseBb) ∧
              th_end.jumpToBlock (bbNameOfNat (if b then thenBb else elseBb)) = .ret th_next ∧
              ThreadAtBlock mfn (if b then thenBb else elseBb) th_next⌝ ∗
            LStructWP κ γt γf TermPost tid F exits post th_next))))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  obtain ⟨mScrut, cmap, hval, hcmap, hterm⟩ := blockInst_switch hbi
  ihave Hstmts := Hbody $$ %mbb %mScrut %cmap []
  · ipureintro; exact ⟨hblk, hbi.stmts_ok, hval, hcmap, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hite %hat_end
  unfold LStructWP
  iapply (lcfg_switch_at κ γt γf TermPost tid _ mfn entry mbb mScrut cmap
    (bbNameOfNat fallback) hblk hterm th_end hat_end)
  inext
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hite
  iintro %val %_ ⟨%v, %b, %th_next, %⟨hv, hcase, hjmp, hat'⟩, Hbr⟩
  iexists v, th_next
  isplitr [Hbr]
  · ipureintro; refine ⟨hv, ?_, hat'.state⟩
    rw [hcase]; exact hjmp
  · iexact Hbr

/-- Enum discriminant switch rule in `LStructWP`, lifting `lcfg_switch_enum_live`. -/
theorem lstruct_switch_enum_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {ss : List PolyStatement} {kind : BbKind}
    {placeExpr : PolyPlaceExpr} {placeTy? : Option PolyTyId}
    {cases : List (Int × Nat)} {fallback : Nat}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss, terminator := .Switch (.GetDiscriminant placeExpr placeTy?) cases fallback, kind })
    (hplaceTy : ∀ ptId, placeTy? = some ptId →
      ∃ vs dt d sz al, resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok (.Enum vs dt d sz al))
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb mPlace cmap,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv placeExpr mPlace ∧
        cmap = cases.foldl (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) SpecMap.empty ∧
        mbb.terminator = .Switch (.GetDiscriminant mPlace) cmap (bbNameOfNat fallback)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          ⊤ F F th_end mPlace
          (fun p ty => iprop(∃ variants discr_ty disc size align dq d data th_next,
            ⌜ty = .Enum variants discr_ty disc size align ∧
              ty.Wf T pc.env.prog ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
              th_end.jumpToBlock ((cmap.get d).getD (bbNameOfNat fallback)) = .ret th_next ∧
              th_next.state = .Enabled⌝ ∗
            live_place_pts T pc.env p dq (.Variant d data) ty ∗
            live_place_inbounds T p size ∗
            (live_place_pts T pc.env p dq (.Variant d data) ty -∗
              LStructWP κ γt γf TermPost tid F exits post th_next)))))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %⟨hblk, hbi⟩
  obtain ⟨mScrut, cmap, hval, hcmap, hterm⟩ := blockInst_switch hbi
  cases hval with
  | getDiscriminantNonEnum _ ptId mPt mPlace _ hres hnot =>
    obtain ⟨vs, dt, d, sz, al, hEnum⟩ := hplaceTy ptId rfl
    rw [hres] at hEnum
    cases hEnum
    exact absurd rfl (hnot vs dt d sz al)
  | getDiscriminant _ _ mPlace hpi _ =>
    ihave Hstmts := Hbody $$ %mbb %mPlace %cmap []
    · ipureintro; exact ⟨hblk, hbi.stmts_ok, hpi, hcmap, hterm⟩
    iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
    iintro %th_end Hpl %hat_end
    rcases hat_end with ⟨callers, fr, up, rfl, hfunc, hnb, hns⟩
    have hblk' : fr.func.blocks.get fr.next_block = some mbb := by rw [hfunc, hnb, hblk]
    have heq' : (fr.next_stmt == mbb.statements.len) = true := by
      rw [hns]; change ((mbb.statements.length : Int) == (mbb.statements.length : Int)) = true
      exact beq_self_eq_true _
    unfold LStructWP
    let self : Thread (BasicMem T) :=
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let Q := fun (p : MrPlace) (ty : Ty) =>
      iprop(∃ variants discr_ty disc size align dq d data th_next,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T pc.env.prog ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
          self.jumpToBlock ((cmap.get d).getD (bbNameOfNat fallback)) = .ret th_next ∧
          th_next.state = .Enabled⌝ ∗
        live_place_pts T pc.env p dq (.Variant d data) ty ∗
        live_place_inbounds T p size ∗
        (live_place_pts T pc.env p dq (.Variant d data) ty -∗
          LCfgWP κ γt γf TermPost tid F (exits.toStructuredExits.toExits post.toStructuredPost) th_next))
    let P := iprop(LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mPlace Q)
    iapply (lcfg_switch_enum_live κ γt γf TermPost tid _ callers fr up mbb mPlace cmap
      (bbNameOfNat fallback) hblk' heq' hterm P .rfl)
    iexact Hpl

/-- Assertion rule for `PolyStructured.assert` (evaluates `cond` and checks `expected`
    before jumping to `okBb`, discharging the unreachable `failBb` abort path). -/
theorem lstruct_assert (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry okBb failBb : Nat} {ss : List PolyStatement} {kind : BbKind}
    {cond : PolyValueExpr} {expected : Bool}
    (hlookup : lookupBlock? pf.blocks entry =
      some { statements := ss
             terminator := .Switch cond [(if expected then 1 else 0, okBb)] failBb
             kind })
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb mCond cmap,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        StmtListInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals ss mbb.statements ∧
        ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv cond mCond ∧
        cmap = ([(if expected then 1 else 0, okBb)] : List (Int × Nat)).foldl
          (fun m (k, bid) => (m.insert k (bbNameOfNat bid)).2) SpecMap.empty ∧
        mbb.terminator = .Switch mCond cmap (bbNameOfNat failBb)⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(▷ LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          ⊤ F F th_end mCond
          (fun val _ => iprop(∃ th_ok,
            ⌜val = .Int (if expected then 1 else 0) ∧
              th_end.jumpToBlock (bbNameOfNat okBb) = .ret th_ok ∧
              ThreadAtBlock mfn okBb th_ok⌝ ∗
            LStructWP κ γt γf TermPost tid F exits post th_ok))))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_switch κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %mCond %cmap %⟨hblk, hrel, hval, hcmap, hterm⟩
  ihave Hstmts := Hbody $$ %mbb %mCond %cmap []
  · ipureintro; exact ⟨hblk, hrel, hval, hcmap, hterm⟩
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hval
  inext
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hval
  iintro %val %_ ⟨%th_ok, %⟨hv, hjmp, hat_ok⟩, Hok⟩
  iexists (if expected then 1 else 0)
  isplitr [Hok]; · ipureintro; exact hv
  ileft
  iexists okBb, th_ok
  have hget : cmap.get (if expected then 1 else 0) = some (bbNameOfNat okBb) := by
    rw [hcmap]
    refine switchCmap_get_unique [(if expected then 1 else 0, okBb)]
      (if expected then 1 else 0) okBb (List.mem_cons_self ..) ?_
    intro b hb
    rcases List.mem_cons.mp hb with heq | hnil
    · exact (Prod.mk.inj heq).2
    · cases hnil
  isplitr [Hok]
  · ipureintro; exact ⟨List.mem_cons_self .., hget, hjmp, hat_ok⟩
  · iexact Hok

/-! ### Loop Rules (`lstruct_loop`, `lstruct_loop_step`, `lstruct_loop_loeb`) -/

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem enterLoopOpt_brkAt_zero_none (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF) (th' : Thread (BasicMem T))
    (hnone : exits.normal = none) :
    (LStructPost.enterLoopOpt exits post Inv).brkAt 0 th' ⊢@{IProp GF} iprop(False) := by
  dsimp only [LStructPost.enterLoopOpt, LStructPost.brkAt, List.getElem?_cons_zero]; rw [hnone]

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem enterLoopOpt_brkAt_zero_some (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF) (th' : Thread (BasicMem T))
    (n : Nat) (hsome : exits.normal = some n) :
    (LStructPost.enterLoopOpt exits post Inv).brkAt 0 th' ⊢@{IProp GF} post.normal th' := by
  dsimp only [LStructPost.enterLoopOpt, LStructPost.brkAt, List.getElem?_cons_zero]; rw [hsome]

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem enterLoopOpt_brkAt_succ (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF) (k : Nat) (th' : Thread (BasicMem T)) :
    (LStructPost.enterLoopOpt exits post Inv).brkAt (k + 1) th' ⊢@{IProp GF} post.brkAt k th' := .rfl

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem enterLoopOpt_contAt_zero (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF) (th' : Thread (BasicMem T)) :
    (LStructPost.enterLoopOpt exits post Inv).contAt 0 th' ⊢@{IProp GF} Inv th' := .rfl

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem enterLoopOpt_contAt_succ (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF) (k : Nat) (th' : Thread (BasicMem T)) :
    (LStructPost.enterLoopOpt exits post Inv).contAt (k + 1) th' ⊢@{IProp GF} post.contAt k th' := .rfl

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem enterLoopOpt_toExits_mono (exits : PolyStructuredExits) (post : LStructPost T GF)
    (Inv : Thread (BasicMem T) → IProp GF)
    (header brkBb : Nat) (hnorm : ∀ n, exits.normal = some n → brkBb = n)
    (bb : BbName) (th' : Thread (BasicMem T)) :
    (exits.enterLoop brkBb header).toStructuredExits.toExits
        (LStructPost.enterLoopOpt exits post Inv).toStructuredPost bb th' ⊢@{IProp GF}
      iprop((⌜bb = bbNameOfNat header⌝ ∗ Inv th') ∨
        exits.toStructuredExits.toExits post.toStructuredPost bb th') := by
  dsimp only [StructuredExits.toExits, toStructuredExits_enterLoop,
    LStructPost.toStructuredPost]
  iintro Hex
  icases Hex with (⟨%hn, Hinv⟩ | ⟨%hr, Hret⟩ | ⟨%ha, Hab⟩ | ⟨%i, %hb, Hbrk⟩ | ⟨%i, %hc, Hcont⟩)
  · have hbb : bbNameOfNat header = bb := Option.some.inj hn
    subst hbb; ileft; isplitr [Hinv]; · ipureintro; rfl
    iexact Hinv
  · iright; iright; ileft; isplitr [Hret]; · ipureintro; exact hr
    iexact Hret
  · iright; iright; iright; ileft; isplitr [Hab]; · ipureintro; exact ha
    iexact Hab
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hb
      have hbb : bbNameOfNat brkBb = bb := Option.some.inj hb
      subst hbb
      cases hn : exits.normal with
      | none =>
        ihave Hn := (enterLoopOpt_brkAt_zero_none exits post Inv th' hn) $$ Hbrk
        iexfalso; iexact Hn
      | some n =>
        ihave Hn := (enterLoopOpt_brkAt_zero_some exits post Inv th' n hn) $$ Hbrk
        have hbrk_eq : brkBb = n := hnorm n hn
        subst hbrk_eq
        iright; ileft; isplitr [Hn]; · ipureintro; simp [hn]
        iexact Hn
    | succ k =>
      simp only [List.getElem?_cons_succ] at hb
      ihave Hbk := (enterLoopOpt_brkAt_succ exits post Inv k th') $$ Hbrk
      iright; iright; iright; iright; ileft; iexists k
      isplitr [Hbk]; · ipureintro; exact hb
      iexact Hbk
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hc
      have hbb : bbNameOfNat header = bb := Option.some.inj hc
      subst hbb
      ihave Hc := (enterLoopOpt_contAt_zero exits post Inv th') $$ Hcont
      ileft; isplitr [Hc]; · ipureintro; rfl
      iexact Hc
    | succ k =>
      simp only [List.getElem?_cons_succ] at hc
      ihave Hck := (enterLoopOpt_contAt_succ exits post Inv k th') $$ Hcont
      iright; iright; iright; iright; iright; iexists k
      isplitr [Hck]; · ipureintro; exact hc
      iexact Hck

/-- Guarded Löb loop rule for `PolyStructured.loop`: binds `exits.enterLoop brkBb header`
    (`brk := normal :: ex.brk`, `cont := header :: ex.cont`) and passes a guarded back-edge
    continuation `cont` with `▷ cont th'` at `header`. -/
theorem lstruct_loop (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (header brkBb : Nat)
    (hnorm : ∀ n, exits.normal = some n → brkBb = n)
    (Inv : Thread (BasicMem T) → IProp GF) :
    let loopExits : PolyStructuredExits := exits.enterLoop brkBb header
    □ (∀ th, ⌜th.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th -∗
        ∀ cont : Thread (BasicMem T) → IProp GF,
          (∀ th', ⌜th'.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th' -∗ ▷ cont th') -∗
          LStructWP κ γt γf TermPost tid F loopExits
            (LStructPost.enterLoopOpt exits post cont) th) ⊢@{IProp GF}
      ∀ th, ⌜th.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th -∗
        LStructWP κ γt γf TermPost tid F exits post th := by
  intro loopExits
  unfold LStructWP
  iintro #Hbody
  iapply (LCfgWP_loop κ γt γf TermPost tid F (bbNameOfNat header) Inv _)
  imodintro
  iintro %th %hcur Hinv Hih
  let cont : Thread (BasicMem T) → IProp GF :=
    fun th' => LCfgWP κ γt γf TermPost tid F
      (exits.toStructuredExits.toExits post.toStructuredPost) th'
  ihave Hloop := Hbody $$ [] Hinv %cont [Hih]
  · ipureintro; exact hcur
  · iintro %th' %hcur' Hinv'
    inext
    iapply Hih $$ [] Hinv'
    ipureintro; exact hcur'
  iapply (LCfgWP_seq κ γt γf TermPost tid _ _ th)
  isplitl [Hloop]; · iexact Hloop
  iintro %bb %th' %hcur' Hex
  icases (enterLoopOpt_toExits_mono exits post cont header brkBb hnorm bb th') $$ Hex with
    (⟨%hbb, Hcont⟩ | Hex')
  · iexact Hcont
  · iapply (LCfgWP_exit κ γt γf TermPost tid _ bb th')
    isplitr [Hex']; · ipureintro; exact hcur'
    iexact Hex'

/-- Step-based loop rule for `PolyStructured.loop` (mirroring `MiniRust.Iris.structured_wp_loop`),
    consuming one `th.stepLang` step at `header` and entering `exits.enterLoop brkBb header`. -/
theorem lstruct_loop_step (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (header brkBb : Nat)
    (hnorm : ∀ n, exits.normal = some n → brkBb = n)
    (Inv : Thread (BasicMem T) → IProp GF) :
    let loopExits : PolyStructuredExits := exits.enterLoop brkBb header
    let loopPost : LStructPost T GF := LStructPost.enterLoopOpt exits post Inv
    □ (∀ th, ⌜th.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th -∗
        LLBCFrame κ γt γf -∗ NaPool γt F -∗
        WPi (embedLangStep tid (th.stepLang pc.env).run) @>
          langH T (threadWP pc.env TermPost) TermPost; ⊤
          {{ th1, ⌜th1.state = .Enabled⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
            LStructWP κ γt γf TermPost tid F loopExits loopPost th1 }}) ⊢@{IProp GF}
      ∀ th, ⌜th.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th -∗
        LStructWP κ γt γf TermPost tid F exits post th := by
  intro loopExits loopPost
  unfold LStructWP
  iintro #Hstep
  iapply (LCfgWP_loop_step κ γt γf TermPost tid F (bbNameOfNat header) Inv _)
  imodintro
  iintro %th %hcur Hinv Hframe Hpool
  ihave H1 := Hstep $$ [] Hinv Hframe Hpool
  · ipureintro; exact hcur
  iapply wpi_wand $$ H1
  iintro %th1 ⟨%hst, Hf1, Hp1, Hreg⟩
  isplitr; · ipureintro; exact hst
  iframe Hf1 Hp1
  iapply (LCfgWP_mono κ γt γf TermPost tid _ _ th1
    (fun bb th2 _ => enterLoopOpt_toExits_mono exits post Inv header brkBb hnorm bb th2))
  iexact Hreg

/-- Raw Löb loop rule for `LStructWP` (mirroring `MiniRust.Iris.structured_wp_loop_loeb`). -/
theorem lstruct_loop_loeb (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (header : Nat) (Inv : Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th' -∗
          LStructWP κ γt γf TermPost tid F exits post th') -∗
        LStructWP κ γt γf TermPost tid F exits post th) ⊢@{IProp GF}
      ∀ th, ⌜th.curBlock? = some (bbNameOfNat header)⌝ -∗ Inv th -∗
        LStructWP κ γt γf TermPost tid F exits post th :=
  LCfgWP_loop κ γt γf TermPost tid F (bbNameOfNat header) Inv _

/-- Clean hook for single-block terminator steps (`Call`, `CallIndirect`, `Intrinsic`)
    inside `LStructWP`: executes `mbb.statements` via `LStmtsWP` and delegates the terminator
    at `th_end` (with `ThreadAtStmt mfn entry mbb.statements.length th_end`) to `LCfgWP`,
    returning either to `nextOpt` (`exits`) or `uwOpt` (`exits.withNormal none`). -/
theorem lstruct_call_block (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    {entry : Nat} {pbb : PolyBasicBlock}
    (hlookup : lookupBlock? pf.blocks entry = some pbb)
    (exits : PolyStructuredExits) (post : LStructPost T GF)
    (nextOpt uwOpt : Option Nat)
    (th : Thread (BasicMem T)) (hat : ThreadAtBlock mfn entry th) :
    (∀ mbb,
      ⌜mfn.blocks.get (bbNameOfNat entry) = some mbb ∧
        BlockInst T pc.bundle pc.env.prog tbl κ.monoEnv mfn.locals pbb mbb⌝ -∗
      LStmtsWP κ γt γf TermPost tid F mfn entry mbb.statements 0 th
        (fun th_end => iprop(⌜ThreadAtStmt mfn entry mbb.statements.length th_end⌝ -∗
          LCfgWP κ γt γf TermPost tid F
            (fun bb th' => iprop(
              (∃ nextBb, ⌜nextOpt = some nextBb ∧ bb = bbNameOfNat nextBb⌝ ∗
                LStructWP κ γt γf TermPost tid F exits post th') ∨
              (∃ uwBb, ⌜uwOpt = some uwBb ∧ bb = bbNameOfNat uwBb⌝ ∗
                LStructWP κ γt γf TermPost tid F (exits.withNormal none) post th')))
            th_end))) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F exits post th := by
  iintro Hbody
  iapply (lstruct_term_block κ γt γf TermPost tid hstd hlookup exits post th hat)
  iintro %mbb %hm
  ihave Hstmts := Hbody $$ %mbb []
  · ipureintro; exact hm
  iapply (LStmtsWP_wand κ γt γf TermPost tid F mfn entry mbb.statements 0 th) $$ [] Hstmts
  iintro %th_end Hcall %hat_end
  ihave Hcfg := Hcall $$ []
  · ipureintro; exact hat_end
  unfold LStructWP
  iapply (LCfgWP_seq κ γt γf TermPost tid _ _ th_end)
  isplitl [Hcfg]; · iexact Hcfg
  iintro %bb %th' _ (⟨%nextBb, %_, Hnext⟩ | ⟨%uwBb, %_, Huw⟩)
  · iexact Hnext
  · have h := LStructWP_withNormal_none κ γt γf TermPost tid (F := F) exits post th'
    unfold LStructWP at h
    iapply h
    iexact Huw

end PolyStructuredRules

/-! ## Section 4: `checkPolyStructured` Translation-Validator Bridge -/

section ValidatorBridge

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Kernel-checked translation-validator corollary using `checkPolyStructured_sound`:
    any validated `PolyStructCert` yields `PolyStructured` and `StandardFunInst` for `LStructWP`. -/
theorem checkPolyStructured_to_LStructWP
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {pf : PolyFunction} {mfn : Function}
    (hfun : FunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    (hsop : pf.specialOp? = none) (hprom : pf.promotedLocals = [])
    (hcik : pf.constInitKind = .None)
    {entry : Nat} {exits : PolyStructuredExits} (cert : PolyStructCert)
    (hcheck : checkPolyStructured pf.blocks entry exits cert = true)
    (post : LStructPost T GF) (th : Thread (BasicMem T))
    (P : IProp GF)
    (hbody : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn →
      PolyStructured pf.blocks entry exits →
      P ⊢@{IProp GF} LStructWP κ γt γf TermPost tid F exits post th) :
    P ⊢@{IProp GF} LStructWP κ γt γf TermPost tid F exits post th :=
  hbody (hfun.asStandard hsop hprom hcik)
    (checkPolyStructured_sound pf.blocks entry exits cert hcheck)


end ValidatorBridge

section SmokeTests

private def smokeRetPolyFun : PolyFunction where
  id := 0
  name := "smoke_ret"
  safety := .Safe
  numTypeVars := 0
  numConstVars := 0
  numTraitClauses := 0
  locals := [(0, 0), (1, 0)]
  args := []
  ret := 0
  callingConvention := .C
  implicitWrites := false
  blocks := [(0, {
    statements := [.Validate (.Local 1) false, .StorageDead 1]
    terminator := .Return
    kind := .Regular
  })]
  start := 0

private def smokeLoopPolyFun : PolyFunction where
  id := 1
  name := "smoke_loop"
  safety := .Safe
  numTypeVars := 0
  numConstVars := 0
  numTraitClauses := 0
  locals := [(0, 0)]
  args := []
  ret := 0
  callingConvention := .C
  implicitWrites := false
  blocks := [
    (0, { statements := [], terminator := .Switch (.Load (.Local 0)) [(1, 1)] 0, kind := .Regular }),
    (1, { statements := [], terminator := .Goto 2, kind := .Regular })
  ]
  start := 0

private def smokeLoopCert : PolyStructCert :=
  .loop 0 2 (.switch [.brk 0 2] .empty)

private def smokeContLoopPolyFun : PolyFunction where
  id := 2
  name := "smoke_cont_loop"
  safety := .Safe
  numTypeVars := 0
  numConstVars := 0
  numTraitClauses := 0
  locals := [(0, 0)]
  args := []
  ret := 0
  callingConvention := .C
  implicitWrites := false
  blocks := [
    (0, { statements := [], terminator := .Goto 1, kind := .Regular }),
    (1, { statements := [], terminator := .Goto 0, kind := .Regular })
  ]
  start := 0

private def smokeContLoopCert : PolyStructCert :=
  .loop 0 99 (.seq 1 (.stmts 1) (.cont 0 0))

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Smoke test (a): straight-line block with `StmtListInst` (including a skipped
    `.Validate (.Local 1) false` and a lowered `.StorageDead 1`) ending in `lstruct_ret`
    composed with `LStructWP_empty_adequacy` (verifying zero duplicate `LLBCFrame`/`NaPool`). -/
example (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {mfn : Function}
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl smokeRetPolyFun κ.monoEnv mfn)
    (hmbb : mfn.blocks.get (bbNameOfNat 0) =
      some { statements := [.StorageDead ⟨mkName 1⟩], terminator := .Return, kind := .Regular })
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty ty1 : Ty) (sz1 : Size) (al1 : Align)
    (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (hfunc : fr.func = mfn) (hnb : fr.next_block = bbNameOfNat 0) (hns : fr.next_stmt = 0)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hretTy : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hent : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : callee_ty.Wf T pc.env.prog)
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay_ret : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hfty1 : fr.func.locals.get ⟨mkName 1⟩ = some ty1)
    (hlay1 : ty1.layout? T = some (.Sized sz1 al1))
    (hloc1 : fr.locals.get ⟨mkName 1⟩ = none)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    let th : Thread (BasicMem T) :=
      { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up }
    LLBCFrame κ γt γf ∗ NaPool γt F ∗ D ∗
      alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      alloc_alive (T := T) ret_id .Stack ret_sz (.own 1) ∗
      place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (local_slot_res T pc.env fr.func) (pref ++ suff) ∗
      place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗
        place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        LStructWP κ γt γf TermPost tid F PolyStructuredExits.empty LStructPost.empty
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      threadWP pc.env TermPost tid th := by
  intro th
  have hat : ThreadAtBlock mfn 0 th :=
    ⟨callers ++ [caller_fr], fr, up, by simp [th, List.append_assoc], hfunc, hnb, hns⟩
  have hlookup : lookupBlock? smokeRetPolyFun.blocks 0 =
      some { statements := [.Validate (.Local 1) false, .StorageDead 1],
             terminator := .Return, kind := .Regular } := rfl
  iintro ⟨Hframe, Hpool, HD, Hinfo, Halive, Hret_pts, Hother, Hdst, Hcont⟩
  iapply (LStructWP_empty_adequacy κ γt γf TermPost tid (F := F) LStructPost.empty th)
  isplitl [HD Hinfo Halive Hret_pts Hother Hdst Hcont]
  · iapply (lstruct_ret hwide κ γt γf TermPost tid hstd hlookup PolyStructuredExits.empty
      LStructPost.empty th hat)
    iintro %mbb %⟨hblk, hrel, _⟩
    rw [hmbb] at hblk
    cases hblk
    iapply (LStmtsWP_poly_step κ γt γf TermPost tid F tbl mfn 0
      (.Validate (.Local 1) false) [.StorageDead 1]
      [.StorageDead ⟨mkName 1⟩] 0 th _ hrel)
    isplit
    · iintro %ms %mRest %⟨heq, hst, _⟩
      cases heq
      cases hst
    · iintro %lid %lty %⟨_, _, _, hrel1⟩
      iapply (LStmtsWP_poly_step_cons κ γt γf TermPost tid F tbl mfn 0
        (.StorageDead 1) [] [.StorageDead ⟨mkName 1⟩] 0 th _ hrel1 (fun _ h => by cases h))
      iintro %ms %mRest %⟨heq, hst, hrel2⟩
      cases heq
      inext
      iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid
        (Φ := fun th1 => iprop(⌜th1 = th⌝))) $$ [HD Hinfo Halive Hret_pts Hother Hdst Hcont] []
      · iintro %th1 %hth1
        subst th1
        iexists (callers ++ [caller_fr]), fr, up
        isplitr
        · ipureintro; exact ⟨by simp [th, List.append_assoc], hfunc, hnb, hns⟩
        · iapply (LStmtsWP_poly_nil κ γt γf TermPost tid F tbl mfn 0 [] 1 _ _ hrel2)
          iexists callers, caller_fr, { fr with next_stmt := (0 : Int) + 1 }, up, nb, ub,
            caller_ret_ptr, ret_local_ptr, callee_ty, ret_val, pref, suff, D
          isplitr
          · ipureintro
            refine ⟨by simp [List.append_assoc], hfunc, hnb, rfl, hpop, hretTy, hloc, hent, hwf, hDeref⟩
          · isplitl [HD]; · iexact HD
            isplitl [Hinfo Halive]
            · iexists ret_id, ret_sz, ret_al
              isplitr; · ipureintro; exact ⟨hprov, hlay_ret⟩
              iframe Hinfo Halive
            isplitl [Hret_pts]; · iexact Hret_pts
            isplitl [Hother]; · iexact Hother
            isplitl [Hdst]; · iexact Hdst
            iexact Hcont
      · iapply (lstmt_poly_storageDead_none κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          th (callers ++ [caller_fr]) fr 1 ty1 sz1 al1 hst (by simp [th, List.append_assoc])
          hfty1 hlay1 hloc1)
        itrivial
  · iframe Hframe Hpool

/-- Smoke test (b): 2-block loop validated with `decide` via `checkPolyStructured_to_LStructWP`
    and verified with `lstruct_loop` + `lstruct_switch` + `lstruct_brk` + `lstruct_empty_at`. -/
example (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {mfn : Function}
    (hfun : FunInst T pc.bundle pc.env.prog tbl smokeLoopPolyFun κ.monoEnv mfn)
    (post : LStructPost T GF)
    (id : AllocId) (ba : Int) (ty : Ty) (sz : Size) (al : Align)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (v0 : Int)
    (hfunc : fr.func = mfn) (hnb : fr.next_block = bbNameOfNat 0) (hns : fr.next_stmt = 0) :
    let th : Thread (BasicMem T) :=
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    localPlace T fr 0 id ba ty sz al ∗
      live_place_pts T pc.env (stackPlace id ba) .discard (.Int v0) ty ∗
      □ (∀ th_end, ⌜ThreadAtBlock mfn 2 th_end⌝ -∗ post.normal th_end) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F (PolyStructuredExits.empty.withNormal (some 2)) post th := by
  intro th
  let Inv : Thread (BasicMem T) → IProp GF := fun th' =>
    iprop(∃ (c' : SpecList (StackFrame (BasicMem T))) (fr' : StackFrame (BasicMem T))
        (up' : SpecList (ThinPointer (BasicProvenance Unit))) (v : Int),
      ⌜th' = { stack := c' ++ [fr'], state := .Enabled, unwind_payloads := up' } ∧
        fr'.func = mfn ∧ fr'.next_block = bbNameOfNat 0 ∧ fr'.next_stmt = 0⌝ ∗
      localPlace T fr' 0 id ba ty sz al ∗
      live_place_pts T pc.env (stackPlace id ba) .discard (.Int v) ty)
  refine checkPolyStructured_to_LStructWP κ γt γf TermPost tid hfun rfl rfl rfl
    (entry := 0) smokeLoopCert (by decide) post th _ ?_
  intro hstd _
  have hlookup0 : lookupBlock? smokeLoopPolyFun.blocks 0 =
      some { statements := [], terminator := .Switch (.Load (.Local 0)) [(1, 1)] 0,
             kind := .Regular } := rfl
  have hlookup1 : lookupBlock? smokeLoopPolyFun.blocks 1 =
      some { statements := [], terminator := .Goto 2, kind := .Regular } := rfl
  have hcur0 : th.curBlock? = some (bbNameOfNat 0) := by
    rw [Thread.curBlock?_append_singleton, hnb]
  iintro ⟨#Hloc0, #Hlive0, #Hpost⟩
  iapply (lstruct_loop κ γt γf TermPost tid (F := F) (PolyStructuredExits.empty.withNormal (some 2))
    post 0 2 (fun _ h => Option.some.inj h) Inv)
  · imodintro
    iintro %th_cur _ ⟨%c', %fr', %up', %v, %⟨hth', hfunc', hnb', hns'⟩, #Hloc', #Hlive'⟩ %cont Hback
    have hat0 : ThreadAtBlock mfn 0 th_cur := ⟨c', fr', up', hth', hfunc', hnb', hns'⟩
    have hjmp0 : th_cur.jumpToBlock (bbNameOfNat 0) = .ret th_cur := by
      subst th_cur
      rw [Thread.jumpToBlock_append_singleton]
      congr 1; congr 1; congr 1
      cases fr'; simp only [StackFrame.jumpToBlock] at *; subst hnb' hns'; rfl
    have hcur_eq : th_cur.curBlock? = some (bbNameOfNat 0) := hat0.curBlock?
    ihave Hcont_loop := Hback $$ %th_cur [] []
    · ipureintro; exact hcur_eq
    · iexists c', fr', up', v
      isplitr; · ipureintro; exact ⟨hth', hfunc', hnb', hns'⟩
      iframe Hloc' Hlive'
    iapply (lstruct_switch κ γt γf TermPost tid hstd hlookup0
      ((PolyStructuredExits.empty.withNormal (some 2)).enterLoop 2 0)
      (LStructPost.enterLoopOpt (PolyStructuredExits.empty.withNormal (some 2)) post cont)
      th_cur hat0)
    iintro %mbb %mScrut %cmap %⟨_, hrel, hval, hcmap, _⟩
    iapply (LStmtsWP_poly_nil κ γt γf TermPost tid F tbl mfn 0 mbb.statements 0 th_cur _ hrel)
    cases hval with
    | load _ _ hpi =>
      cases hpi
      inext
      have hcur_fr : th_cur.curFrame = .ret fr' := by
        rw [hth']; exact Thread.curFrame_append_singleton c' fr' .Enabled up'
      ihave Hval := lval_load_local_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost
        tid th_cur fr' 0 id ba ty sz al .discard (.Int v) hcur_fr hwf hno $$ Hloc' Hlive'
      iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont_loop] Hval
      iintro %val %_ ⟨⟨%hv, _⟩, _⟩
      subst val
      iexists v
      isplitr; · ipureintro; rfl
      by_cases hv1 : v = 1
      · subst hv1
        ileft
        let th1 : Thread (BasicMem T) :=
          { stack := c' ++ [fr'.jumpToBlock (bbNameOfNat 1)],
            state := .Enabled, unwind_payloads := up' }
        have hjmp1 : th_cur.jumpToBlock (bbNameOfNat 1) = .ret th1 := by
          rw [hth', Thread.jumpToBlock_append_singleton]
        have hat1 : ThreadAtBlock mfn 1 th1 :=
          ⟨c', fr'.jumpToBlock (bbNameOfNat 1), up', rfl, hfunc', rfl, rfl⟩
        have hget1 : cmap.get 1 = some (bbNameOfNat 1) := by
          rw [hcmap]
          refine switchCmap_get_unique [(1, 1)] 1 1 (List.mem_cons_self ..) ?_
          intro b hb
          rcases List.mem_cons.mp hb with h | h
          · exact (Prod.mk.inj h).2
          · cases h
        iexists 1, th1
        isplitr
        · ipureintro; exact ⟨List.mem_cons_self .., hget1, hjmp1, hat1⟩
        · iapply (lstruct_brk κ γt γf TermPost tid hstd hlookup1
            ((PolyStructuredExits.empty.withNormal (some 2)).enterLoop 2 0)
            (LStructPost.enterLoopOpt (PolyStructuredExits.empty.withNormal (some 2)) post cont)
            (depth := 0) rfl _ hat1)
          iintro %mbb1 %⟨_, hrel1, _⟩
          iapply (LStmtsWP_poly_nil κ γt γf TermPost tid F tbl mfn 1 mbb1.statements 0 _ _ hrel1)
          inext
          iintro %th_exit %⟨_, hat2⟩
          dsimp only [LStructPost.enterLoopOpt, LStructPost.brkAt, List.getElem?_cons_zero]
          iapply Hpost
          ipureintro; exact hat2
      · iright
        have hnot : ∀ tgt, (v, tgt) ∉ ([(1, 1)] : List (Int × Nat)) := by
          intro tgt hmem
          rcases List.mem_cons.mp hmem with h | h
          · exact hv1 (Prod.mk.inj h).1
          · cases h
        have hnone : cmap.get v = none := by
          rw [hcmap]
          rcases switchCmap_get_cases_or_none [(1, 1)] v with ⟨b, hb, _⟩ | ⟨_, hnone⟩
          · exact absurd hb (hnot b)
          · exact hnone
        iexists th_cur
        isplitr
        · ipureintro; exact ⟨hnot, hnone, hjmp0, hat0⟩
        · iapply (lstruct_empty_at κ γt γf TermPost tid
            ((PolyStructuredExits.empty.withNormal (some 2)).enterLoop 2 0)
            (LStructPost.enterLoopOpt (PolyStructuredExits.empty.withNormal (some 2)) post cont)
            mfn 0 th_cur rfl hat0)
          iexact Hcont_loop
  · ipureintro; exact hcur0
  · iexists callers, fr, up, v0
    isplitr; · ipureintro; exact ⟨rfl, hfunc, hnb, hns⟩
    iframe Hloc0 Hlive0

/-- Smoke test (c): 2-block diverging loop validated with `decide` via
    `checkPolyStructured_to_LStructWP` and verified with `lstruct_loop` + `lstruct_seq_at` +
    `lstruct_stmts` + `lstruct_cont`. -/
example (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {tbl : MonoTables} {mfn : Function}
    (hfun : FunInst T pc.bundle pc.env.prog tbl smokeContLoopPolyFun κ.monoEnv mfn)
    (post : LStructPost T GF)
    (th : Thread (BasicMem T)) (hat0 : ThreadAtBlock mfn 0 th) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStructWP κ γt γf TermPost tid F PolyStructuredExits.empty post th := by
  refine checkPolyStructured_to_LStructWP κ γt γf TermPost tid hfun rfl rfl rfl
    (entry := 0) smokeContLoopCert (by decide) post th _ ?_
  intro hstd _
  have hlookup0 : lookupBlock? smokeContLoopPolyFun.blocks 0 =
      some { statements := [], terminator := .Goto 1, kind := .Regular } := rfl
  have hlookup1 : lookupBlock? smokeContLoopPolyFun.blocks 1 =
      some { statements := [], terminator := .Goto 0, kind := .Regular } := rfl
  let Inv : Thread (BasicMem T) → IProp GF := fun th' => iprop(⌜ThreadAtBlock mfn 0 th'⌝)
  iintro _
  iapply (lstruct_loop κ γt γf TermPost tid (F := F) PolyStructuredExits.empty post 0 99
    (fun _ h => by cases h) Inv)
  · imodintro
    iintro %th0 _ %hat0' %cont Hback
    let loopExits := PolyStructuredExits.empty.enterLoop 99 0
    let loopPost := LStructPost.enterLoopOpt PolyStructuredExits.empty post cont
    iapply (lstruct_seq_at κ γt γf TermPost tid loopExits loopPost mfn 1 (fun _ => iprop(emp)) th0)
    isplitr
    · iapply (lstruct_stmts κ γt γf TermPost tid hstd hlookup0 (loopExits.withNormal (some 1))
        (loopPost.withNormal (fun th' => iprop(⌜ThreadAtBlock mfn 1 th'⌝ ∗ emp))) rfl th0 hat0')
      iintro %mbb0 %⟨_, hrel0, _⟩
      iapply (LStmtsWP_poly_nil κ γt γf TermPost tid F tbl mfn 0 mbb0.statements 0 th0 _ hrel0)
      inext
      iintro %th1 %⟨_, hat1⟩
      isplitr
      · ipureintro; exact hat1
      · itrivial
    · iintro %th1 %hat1 _
      iapply (lstruct_cont κ γt γf TermPost tid hstd hlookup1 loopExits loopPost (depth := 0) rfl th1 hat1)
      iintro %mbb1 %⟨_, hrel1, _⟩
      iapply (LStmtsWP_poly_nil κ γt γf TermPost tid F tbl mfn 1 mbb1.statements 0 th1 _ hrel1)
      rcases hat1 with ⟨c1, fr1, up1, rfl, hfunc1, _, _⟩
      let th0_next : Thread (BasicMem T) :=
        { stack := c1 ++ [fr1.jumpToBlock (bbNameOfNat 0)],
          state := .Enabled, unwind_payloads := up1 }
      have hjmp0 : ({ stack := c1 ++ [fr1], state := .Enabled, unwind_payloads := up1 } :
          Thread (BasicMem T)).jumpToBlock (bbNameOfNat 0) = .ret th0_next := by
        rw [Thread.jumpToBlock_append_singleton]
      have hat0_next : ThreadAtBlock mfn 0 th0_next :=
        ⟨c1, fr1.jumpToBlock (bbNameOfNat 0), up1, rfl, hfunc1, rfl, rfl⟩
      ihave Hcont0 := Hback $$ %th0_next [] []
      · ipureintro; exact hat0_next.curBlock?
      · ipureintro; exact hat0_next
      inext
      iintro %th0' %⟨hjmp', _⟩
      rw [hjmp0] at hjmp'
      cases hjmp'
      dsimp only [loopPost, LStructPost.enterLoopOpt, LStructPost.contAt, List.getElem?_cons_zero]
      iexact Hcont0
  · ipureintro; exact hat0.curBlock?
  · ipureintro; exact hat0

end SmokeTests

end LLBC
