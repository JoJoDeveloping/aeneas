/-
  Structured LLBC AST Program Logic — Core Judgment, Structural Rules, & Entry Bridges (`LLBC/AstWPCore.lean`).

  Companion core module to `Proofs/LLBC/AstWP.lean`. Bridges the pure Layer-2 AST lowering
  judgment (`Proofs/LLBC/AstLower.lean`: `AstFunLowered`, `AstStmtsLower`) and `.Drop`-aware
  monomorphization (`Proofs/LLBC/AstMonoInst.lean`: `AstFunInst`, `AstBlockInst`) directly to
  `LCfgWP` (`Proofs/LLBC/StmtWP.lean`, `CallCoreWP.lean`, `CallWP.lean`) WITHOUT routing through
  `StructBridge.PolyStructured` (so `.Drop` via `AstBlockInst.dropNoop` / `AstBlockInst.dropCall`
  and non-zero entry/mid-block statement indices work natively) and WITHOUT exposing any raw CFG
  block IDs (`bb0`, `bb1`) or `next_stmt` indices in user-facing specifications or proof goals:

  - Section 1: Pure `AstFunLowered` / `AstFunInst` / `AstBlockInst` / `StmtListInst` alignment helpers.
  - Section 2: `AstFunCtx`, `AstCallerInfo`, `AstRetToken`, `AstState`, `LAstPost`, & `LAstWP`.
  - Section 3: Core Iris structural rules (`last_wand`, `last_mono`, `last_frame_l/r`, `last_fupd`,
      `last_fupd_post`, `last_lupd`, `last_lupd_post`, `last_lupd_steps`, `last_mask_weaken`,
      `last_naPool_frame`, `last_naPool_split`, `last_naCInv_open`), sequencing (`last_nil`,
      `last_append`, `last_cons`, `last_nop`).
  - Section 4: Function entry bridges (`lfn_wp_of_AstFun*`, `lfn_wp_of_AstFun_entryReg*`,
      `lfn_spec_of_AstFun*`, `live_fn_spec_of_AstFun*`, `live_fn_spec_to_lfn_spec*`,
      0-arg `main` & `noSafePtrs` N-arg).
-/
import Proofs.LLBC.AstLower
import Proofs.LLBC.AstMonoInst
import Proofs.LLBC.CallWP
import Proofs.LLBC.ExprValWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open LLBC.IrisExt

/-! ## Section 1: Pure `AstFunLowered`, `AstFunInst`, & `StmtListInst` Alignment Helpers -/

section AstPureAlignment

theorem stmtListInst_nil_right {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {mss : List Statement}
    (h : StmtListInst T bundle prog tbl env fnLocals [] mss) : mss = [] := by
  cases h; rfl

theorem stmtListInst_append_left_nil {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {pss : List PolyStatement} {mss : List Statement}
    (h : StmtListInst T bundle prog tbl env fnLocals pss mss) :
    StmtListInst T bundle prog tbl env fnLocals (pss ++ []) mss := by
  simpa using h

theorem stmtListInst_entryValidate {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty} :
    ∀ {argLids : List Nat} {mss : List Statement},
      StmtListInst T bundle prog tbl env fnLocals
        (argLids.map (fun lid => .Validate (.Local lid) true)) mss →
      mss = argLids.map (fun lid => .Validate (.Local ⟨mkName lid⟩) true)
  | [], _, h => by cases h; rfl
  | lid :: rest, _, h => by
    cases h with
    | cons _ _ ms mss' hst hrest =>
      cases hst with
      | validate _ _ _ hpl =>
        cases hpl with
        | «local» _ =>
          rw [stmtListInst_entryValidate hrest]
          rfl

theorem astFunInst_lookupBlock? {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    (hinst : AstFunInst T bundle prog tbl pf env mfn)
    {bid : Nat} {pbb : PolyBasicBlock}
    (hlk : lookupBlock? pf.blocks bid = some pbb) :
    ∃ mbb, mfn.blocks.get ⟨mkName bid⟩ = some mbb ∧
      AstBlockInst T bundle prog tbl pf env mfn pbb mbb :=
  hinst.blocks_ok bid pbb (lookupBlock?_some_mem hlk)

theorem astFunInst_lookupLocal? {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    (hinst : AstFunInst T bundle prog tbl pf env mfn)
    {lid : Nat} {pty : PolyTyId}
    (hlk : lookupLocal? pf.locals lid = some pty) :
    ∃ rty, resolvePoly? T bundle env pty false = .ok rty ∧
      mfn.locals.get ⟨mkName lid⟩ = some rty.ty := by
  have hmem : (lid, pty) ∈ pf.locals := by
    unfold lookupLocal? at hlk
    cases hf : pf.locals.find? (fun p => p.1 == lid) with
    | none => rw [hf] at hlk; simp at hlk
    | some p =>
      rw [hf] at hlk; simp only [Option.map_some, Option.some.injEq] at hlk
      have hp := List.mem_of_find?_eq_some hf
      have hfst : p.1 = lid := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rcases p with ⟨a, b⟩; dsimp at hfst hlk; subst hfst hlk; exact hp
  exact hinst.locals_ok lid pty hmem

/-- Exact prefix/tail witness tied to `AstBlockInst` so `mTail` is pinned in all 3 cases
    (`standard`, `dropNoop`, `dropCall`) regardless of `skipNoSafePtrValidate`. -/
inductive AstBlockSplit (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function)
    (pbb : PolyBasicBlock) (mbb : BasicBlock) (stmtPrefix mTail : List Statement) : Prop where
  | standard :
      isPolyDropTerm pbb.terminator = false →
      BlockInst T bundle prog tbl env mfn.locals pbb mbb →
      mbb.statements = stmtPrefix →
      mTail = [] →
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix →
      AstBlockSplit T bundle prog tbl pf env mfn pbb mbb stmtPrefix mTail
  | dropNoop (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (mPlace : PlaceExpr) :
      pbb.terminator = .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads →
      (∃ resolvedCallee, resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDropTotal? T bundle env callee resolvedCallee = .ok false) →
      PlaceInstCore T bundle prog tbl env true place mPlace →
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix →
      mTail = .PlaceMention mPlace :: placeDeads.map (fun l => .StorageDead ⟨mkName l⟩) →
      mbb.statements = stmtPrefix ++ mTail →
      mbb.terminator = .Goto ⟨mkName nextBlock⟩ →
      mbb.kind = pbb.kind →
      AstBlockSplit T bundle prog tbl pf env mfn pbb mbb stmtPrefix mTail
  | dropCall (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (fnName : FnName) (argPlace : PlaceExpr) (mk : PointerMetaKind)
      (retLoc : LocalName) (afterBb : BbName) (uwBb? : Option BbName) :
      pbb.terminator = .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads →
      (∃ resolvedCallee, resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDropTotal? T bundle env callee resolvedCallee = .ok true) →
      dropNeedsStage? T bundle env ty packAlign? = .ok false →
      CalleeInst T bundle prog tbl env callee (some fnName) →
      PlaceInstCore T bundle prog tbl env true place argPlace →
      resolveMetaKind? T bundle env ty = .ok mk →
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix →
      mTail = [.StorageLive retLoc] →
      mbb.statements = stmtPrefix ++ mTail →
      mfn.locals.get retLoc = some MiniRust.Poly.unitTy →
      (∀ lid pty, (lid, pty) ∈ pf.locals → (⟨mkName lid⟩ : LocalName) ≠ retLoc) →
      mbb.terminator = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
        [.ByValue (.AddrOf argPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb? →
      mbb.kind = pbb.kind →
      mfn.blocks.get afterBb = some (mkDropCleanupBlock retLoc placeDeads nextBlock pbb.kind) →
      dropUnwindOk pf mfn pbb.kind retLoc placeDeads unwindBlock uwBb? →
      AstBlockSplit T bundle prog tbl pf env mfn pbb mbb stmtPrefix mTail

theorem astBlockInst_to_split {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    {pbb : PolyBasicBlock} {mbb : BasicBlock}
    (hbi : AstBlockInst T bundle prog tbl pf env mfn pbb mbb) :
    ∃ stmtPrefix mTail,
      mbb.statements = stmtPrefix ++ mTail ∧
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix ∧
      AstBlockSplit T bundle prog tbl pf env mfn pbb mbb stmtPrefix mTail := by
  cases hbi with
  | standard hnd hstd =>
    exact ⟨mbb.statements, [], by simp, hstd.stmts_ok,
      AstBlockSplit.standard hnd hstd rfl rfl hstd.stmts_ok⟩
  | dropNoop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads stmtPrefix mPlace
      hterm hneed hpl hlist hstmts hmterm hkind =>
    exact ⟨stmtPrefix, .PlaceMention mPlace :: placeDeads.map (fun l => .StorageDead ⟨mkName l⟩),
      hstmts, hlist,
      AstBlockSplit.dropNoop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads mPlace
        hterm hneed hpl hlist rfl hstmts hmterm hkind⟩
  | dropCall place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads fnName argPlace mk
      retLoc afterBb uwBb? stmtPrefix hterm hneed hstage hcal hpl hmk hlist hstmts hunit hfresh
      hmterm hkind hafter huw =>
    exact ⟨stmtPrefix, [.StorageLive retLoc], hstmts, hlist,
      AstBlockSplit.dropCall place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
        fnName argPlace mk retLoc afterBb uwBb? hterm hneed hstage hcal hpl hmk hlist rfl hstmts
        hunit hfresh hmterm hkind hafter huw⟩

theorem astBlockInst_prefix_exists {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    {pbb : PolyBasicBlock} {mbb : BasicBlock}
    (hbi : AstBlockInst T bundle prog tbl pf env mfn pbb mbb) :
    ∃ stmtPrefix mTail,
      mbb.statements = stmtPrefix ++ mTail ∧
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix := by
  cases hbi with
  | standard _ hstd =>
    exact ⟨mbb.statements, [], by simp, hstd.stmts_ok⟩
  | dropNoop _ _ _ _ _ _ _ placeDeads stmtPrefix mPlace _ _ _ hlist hstmts _ _ =>
    exact ⟨stmtPrefix, .PlaceMention mPlace :: placeDeads.map (fun l => .StorageDead ⟨mkName l⟩),
      hstmts, hlist⟩
  | dropCall _ _ _ _ _ _ _ _ _ _ _ retLoc _ _ stmtPrefix _ _ _ _ _ _ hlist hstmts _ _ _ _ _ _ =>
    exact ⟨stmtPrefix, [.StorageLive retLoc], hstmts, hlist⟩

theorem polyBlockStmtAtKind?_some_elim {blocks : PolyBlockMap} {curBb stmtIdx : Nat}
    {kind : BbKind} {s : PolyStatement}
    (h : polyBlockStmtAtKind? blocks curBb stmtIdx kind = some s) :
    ∃ pbb,
      lookupBlock? blocks curBb = some pbb ∧
      pbb.kind = kind ∧
      stmtIdx < pbb.statements.length ∧
      pbb.statements[stmtIdx]? = some s ∧
      pbb.statements.drop stmtIdx = s :: pbb.statements.drop (stmtIdx + 1) ∧
      pbb.statements.take (stmtIdx + 1) = pbb.statements.take stmtIdx ++ [s] := by
  unfold polyBlockStmtAtKind? at h
  cases hlk : lookupBlock? blocks curBb with
  | none => rw [hlk] at h; simp at h
  | some pbb =>
    rw [hlk] at h
    dsimp only [Option.bind] at h
    split at h
    · rename_i hk
      have hkind : pbb.kind = kind := beq_iff_eq.mp hk
      have hget : pbb.statements[stmtIdx]? = some s := h
      have hlt : stmtIdx < pbb.statements.length :=
        Nat.lt_of_not_ge fun hge => by simp [List.getElem?_eq_none hge] at hget
      have hdrop : pbb.statements.drop stmtIdx = s :: pbb.statements.drop (stmtIdx + 1) := by
        have hd := List.drop_eq_getElem_cons hlt
        rw [List.getElem?_eq_getElem hlt] at hget
        cases hget
        exact hd
      have htake : pbb.statements.take (stmtIdx + 1) = pbb.statements.take stmtIdx ++ [s] := by
        have ht := List.take_succ_eq_append_getElem hlt
        rw [List.getElem?_eq_getElem hlt] at hget
        cases hget
        exact ht
      exact ⟨pbb, rfl, hkind, hlt, hget, hdrop, htake⟩
    · cases h

theorem specList_len_eq_true_of_nil {α : Type} {pref suff : SpecList α} (h : suff = []) :
    ((pref.length : Int) == (pref ++ suff).len) = true := by
  subst h; simp [SpecList.len]

theorem specList_len_eq_false_of_cons {α : Type} {pref suff : SpecList α} {a : α} {tl : List α}
    (h : suff = a :: tl) :
    ((pref.length : Int) == (pref ++ suff).len) = false := by
  subst h
  simp only [SpecList.len, beq_eq_false_iff_ne]
  intro heq
  have := congrArg Int.toNat heq
  simp at this
  omega

theorem specList_indexAtM_of_cons {α : Type} (pref : List α) (a : α) (tl : List α) :
    SpecList.indexAtM (pref ++ a :: tl) (pref.length : Int) = .ret a := by
  unfold SpecList.indexAtM
  simp [assertM, Option.unwrapM, bind, Pure.pure, ITree.bind, ITree.pure]

theorem list_take_add_drop_slice {α : Type} {l : List α} {idx k : Nat} {sl : List α}
    (htake : (l.drop idx).take k = sl) :
    l.take (idx + k) = l.take idx ++ sl ∧
    l.drop idx = sl ++ l.drop (idx + k) := by
  have h1 : l.take (idx + k) = l.take idx ++ (l.drop idx).take k := by
    rw [← List.take_add]
  rw [htake] at h1
  have h2 : l.drop idx = (l.drop idx).take k ++ (l.drop idx).drop k :=
    (List.take_append_drop k (l.drop idx)).symm
  rw [htake, List.drop_drop] at h2
  have h2' : l.drop idx = sl ++ l.drop (idx + k) := by
    simpa [Nat.add_comm k idx] using h2
  exact ⟨h1, h2'⟩

theorem astFunLowered_extract {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction}
    (hl : AstFunLowered krate ptrSize bundle fd pf)
    {sb : MiniRust.LLBC.StructuredBody} (hsb : fd.body = some sb) :
    ∃ blk0,
      pf.id = fd.id ∧
      pf.start = 0 ∧
      pf.ret = 0 ∧
      pf.specialOp? = none ∧
      pf.constInitKind = .None ∧
      pf.promotedLocals = [] ∧
      pf.safety = (if fd.signature.isUnsafe then .Unsafe else .Safe) ∧
      pf.args = (List.range sb.argCount).map (· + 1) ∧
      blockIdsValid pf.blocks = true ∧
      (∀ p ∈ pf.blocks, p.1 < UInt32.size / 2) ∧
      localIdsValid pf.locals pf.blocks = true ∧
      (∀ p ∈ pf.locals, p.1 < UInt32.size / 2) ∧
      (∀ lid ∈ polyBlocksLocalIds pf.blocks, lid < UInt32.size / 2 ∧ (lookupLocal? pf.locals lid).isSome) ∧
      fd.signature.inputs.length = sb.argCount ∧
      (sb.locals.map (·.index)).Nodup ∧
      (∀ ld ∈ sb.locals, ∃ pty, lookupLocal? pf.locals ld.index = some pty ∧
        TyLowers krate ptrSize bundle ld.ty pty) ∧
      (∃ ld0 ∈ sb.locals, ld0.index = 0 ∧ ld0.ty.eraseRegions = fd.signature.output.eraseRegions) ∧
      (∀ (i : Nat) (argTy : MiniRust.LLBC.Ty), fd.signature.inputs[i]? = some argTy →
        ∃ ldi ∈ sb.locals, ldi.index = i + 1 ∧ ldi.ty.eraseRegions = argTy.eraseRegions) ∧
      lookupBlock? pf.blocks 0 = some blk0 ∧
      blk0.kind = .Regular ∧
      blk0.statements.take sb.argCount = pf.args.map (fun lid => .Validate (.Local lid) true) ∧
      AstStmtsLower krate ptrSize bundle pf sb.argCount (sb.locals.map (·.index))
        true false true .Regular [] 0 sb.argCount PolyStructuredExits.empty sb.body.statements := by
  rcases hl.lowered with ⟨sb', blk0, hsb', h1, h2, h3, h4, h5, h6, h7, _, _, _, _, _, _,
    hargs, hbv, hblt, hlv, hllt, hplid, hinlen, hnodup, hsbLocs, hld0, hinputs, hblk0, hk0, htake0, hstmts⟩
  rw [hsb] at hsb'; cases hsb'
  exact ⟨blk0, h1, h2, h3, h4, h5, h6, h7, hargs, hbv, hblt, hlv, hllt, hplid, hinlen,
    hnodup, hsbLocs, hld0, hinputs, hblk0, hk0, htake0, hstmts⟩

theorem lookupLocal?_some_mem {locals : List (Nat × PolyTyId)} {lid : Nat} {pty : PolyTyId}
    (h : lookupLocal? locals lid = some pty) : (lid, pty) ∈ locals := by
  unfold lookupLocal? at h
  cases hf : locals.find? (fun p => p.1 == lid) with
  | none => rw [hf] at h; simp at h
  | some p =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hp := List.mem_of_find?_eq_some hf
    have hfst : p.1 = lid := beq_iff_eq.mp (by simpa using List.find?_some hf)
    rcases p with ⟨a, b⟩; dsimp at hfst h; subst hfst h; exact hp

theorem polyLocalMap_perm_in_pf_locals {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {prog : Program} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction}
    {mfn : Function} {tbl : MonoTables} {env : MonoEnv} {T : Type} [Target T]
    (hl : AstFunLowered krate ptrSize bundle fd pf)
    (hi : AstFunInst T bundle prog tbl pf env mfn)
    {sb : MiniRust.LLBC.StructuredBody} (hsb : fd.body = some sb)
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    {arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    (_hlen : arg_ptrs.length = sb.argCount)
    (hperm : List.Perm fr_locals.entries ((mfn.ret, ret_ptr) :: mfn.args.zip arg_ptrs)) :
    ∀ loc ptr, fr_locals.get loc = some ptr →
      ∃ lid pty, (lid, pty) ∈ pf.locals ∧ loc = ⟨mkName lid⟩ := by
  obtain ⟨_, _, _, hret, _, _, _, _, hargs_eq, _, _, _, _, _, hinlen, _, hsbLocs, hld0, hinputs, _⟩ :=
    astFunLowered_extract hl hsb
  intro loc ptr hget
  have hmem_entries : (loc, ptr) ∈ fr_locals.entries := by
    unfold SpecMap.get at hget
    cases hf : fr_locals.entries.find? (fun (k, _) => compare k loc == .eq) with
    | none => rw [hf] at hget; simp at hget
    | some p =>
      rw [hf] at hget; simp only [Option.some.injEq] at hget
      have hmem := List.mem_of_find?_eq_some hf
      have hcmp : compare p.1 loc = .eq := by simpa using List.find?_some hf
      have hkl : p.1 = loc := Std.LawfulEqOrd.eq_of_compare hcmp
      rcases p with ⟨k, v⟩; dsimp at hkl hget; subst hkl hget; exact hmem
  have hmem_zip := hperm.subset hmem_entries
  rcases List.mem_cons.mp hmem_zip with heq | hmem_tail
  · have hloc_eq : loc = ⟨mkName 0⟩ := by
      have := (Prod.mk.inj heq).1
      rw [hi.ret_eq, hret] at this
      exact this
    rcases hld0 with ⟨ld0, hld0_mem, hld0_idx, _⟩
    rcases hsbLocs ld0 hld0_mem with ⟨pty, hlk, _⟩
    rw [hld0_idx] at hlk
    exact ⟨0, pty, lookupLocal?_some_mem hlk, hloc_eq⟩
  · have hmem_left : loc ∈ mfn.args := (List.of_mem_zip hmem_tail).1
    rw [hi.args_eq, hargs_eq, List.mem_map] at hmem_left
    rcases hmem_left with ⟨lid, hlid_mem, hlid_eq⟩
    rw [List.mem_map] at hlid_mem
    rcases hlid_mem with ⟨i, hi_mem, hi_eq⟩
    rw [List.mem_range] at hi_mem
    have hi_lt_in : i < fd.signature.inputs.length := by rw [hinlen]; exact hi_mem
    cases hget_in : fd.signature.inputs[i]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hget_in) (Nat.not_le.mpr hi_lt_in)
    | some argTy =>
      rcases hinputs i argTy hget_in with ⟨ldi, hldi_mem, hldi_idx, _⟩
      rcases hsbLocs ldi hldi_mem with ⟨pty, hlk, _⟩
      rw [hldi_idx, hi_eq] at hlk
      exact ⟨lid, pty, lookupLocal?_some_mem hlk, hlid_eq.symm⟩

theorem fun_pf_locals_get_none_of_not_in {pf : PolyFunction} {loc : LocalName}
    {locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    (hinv : ∀ l p, locals.get l = some p → ∃ lid pty, (lid, pty) ∈ pf.locals ∧ l = ⟨mkName lid⟩)
    (hfresh : ∀ lid pty, (lid, pty) ∈ pf.locals → (⟨mkName lid⟩ : LocalName) ≠ loc) :
    locals.get loc = none := by
  cases hg : locals.get loc with
  | none => rfl
  | some p =>
    rcases hinv loc p hg with ⟨lid, pty, hmem, heq⟩
    exact absurd heq.symm (hfresh lid pty hmem)

theorem fun_pf_locals_insertOnly_preserves {pf : PolyFunction} {lid : Nat} {pty : PolyTyId}
    {ptr : ThinPointer (BasicProvenance Unit)}
    {locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    (hinv : ∀ l p, locals.get l = some p → ∃ lid' pty', (lid', pty') ∈ pf.locals ∧ l = ⟨mkName lid'⟩)
    (hmem : (lid, pty) ∈ pf.locals) :
    ∀ l p, (locals.insertOnly ⟨mkName lid⟩ ptr).get l = some p →
      ∃ lid' pty', (lid', pty') ∈ pf.locals ∧ l = ⟨mkName lid'⟩ := by
  intro l p hg
  by_cases heq : l = ⟨mkName lid⟩
  · exact ⟨lid, pty, hmem, heq⟩
  · rw [LLBC.IrisExt.specMap_get_insertOnly_ne locals (fun h => heq h.symm) ptr] at hg
    exact hinv l p hg

theorem fun_pf_locals_remove_preserves {pf : PolyFunction} {loc : LocalName}
    {removed : Option (ThinPointer (BasicProvenance Unit))}
    {locals locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    (hsort : LLBC.IrisExt.specMapSorted locals)
    (hinv : ∀ l p, locals.get l = some p → ∃ lid' pty', (lid', pty') ∈ pf.locals ∧ l = ⟨mkName lid'⟩)
    (hrem : locals.remove loc = (removed, locals')) :
    ∀ l p, locals'.get l = some p →
      ∃ lid' pty', (lid', pty') ∈ pf.locals ∧ l = ⟨mkName lid'⟩ := by
  intro l p hg
  cases hg0 : locals.get loc with
  | none =>
    rw [specMap_remove_none_of_get_none locals loc hg0] at hrem
    cases hrem
    exact hinv l p hg
  | some v =>
    obtain ⟨m', hrem', _, hnone, hother⟩ := specMap_remove_of_sorted_get_some locals loc v hsort hg0
    rw [hrem'] at hrem; cases hrem
    by_cases heq : l = loc
    · subst heq; rw [hnone] at hg; cases hg
    · rw [hother l heq] at hg; exact hinv l p hg

end AstPureAlignment

/-! ## Section 2: `AstFunCtx`, `AstCallerInfo`, `AstRetToken`, `AstState`, `LAstPost`, & `LAstWP` -/

section AstWPCoreDefs

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Static compilation & instantiation bundle for verifying an LLBC `FunDecl` (`fd`) lowered to
    `pf : PolyFunction` and monomorphized to `mfn : Function`, supporting full `AstFunInst`
    (including `.Drop` blocks via `AstBlockInst.dropNoop` and `AstBlockInst.dropCall`). -/
structure AstFunCtx (T : Type) [Target T] (GF : BundledGFunctors)
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (sem : SemCtx T GF pc) where
  κ       : InstCtx T GF pc sem
  tbl     : MonoTables
  krate   : MiniRust.LLBC.Crate
  ptrSize : Nat
  fd      : MiniRust.LLBC.FunDecl
  sb      : MiniRust.LLBC.StructuredBody
  pf      : PolyFunction
  mfn     : Function
  hwide   : Target.WidePtrWf T
  hsb     : fd.body = some sb
  hlower  : AstFunLowered krate ptrSize pc.bundle fd pf
  hinst   : AstFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn

/-- Construct an `AstFunCtx` directly from a `StandardFunInst` when `pf` has no `.Drop` terminators. -/
def AstFunCtx.ofStandard {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (tbl : MonoTables) (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (fd : MiniRust.LLBC.FunDecl) (sb : MiniRust.LLBC.StructuredBody) (pf : PolyFunction) (mfn : Function)
    (hwide : Target.WidePtrWf T) (hsb : fd.body = some sb)
    (hlower : AstFunLowered krate ptrSize pc.bundle fd pf)
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn)
    (hno : ∀ bid pbb, (bid, pbb) ∈ pf.blocks → isPolyDropTerm pbb.terminator = false) :
    AstFunCtx T GF pc sem :=
  { κ, tbl, krate, ptrSize, fd, sb, pf, mfn, hwide, hsb, hlower
    hinst := hstd.toAstFunInst hno }

/-- Construct an `AstFunCtx` from `AstFunLowered` without explicitly passing `sb`. -/
noncomputable def AstFunCtx.ofLowered {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (tbl : MonoTables) (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (fd : MiniRust.LLBC.FunDecl) (pf : PolyFunction) (mfn : Function)
    (hwide : Target.WidePtrWf T)
    (hlower : AstFunLowered krate ptrSize pc.bundle fd pf)
    (hinst : AstFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv mfn) :
    AstFunCtx T GF pc sem :=
  let hbody : ∃ sb, fd.body = some sb := let ⟨sb, _, h, _⟩ := hlower.lowered; ⟨sb, h⟩
  { κ, tbl, krate, ptrSize, fd
    sb := Classical.choose hbody
    pf, mfn, hwide
    hsb := Classical.choose_spec hbody
    hlower, hinst }

/-- Caller-frame metadata fixed across one execution of `ctx.mfn`. -/
structure AstCallerInfo (T : Type) [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) where
  γt             : LLBCThreadId
  γf             : GName
  tid            : ThreadId
  callers        : SpecList (StackFrame (BasicMem T))
  caller_fr      : StackFrame (BasicMem T)
  nb             : BbName
  ub             : Option BbName
  caller_ret_ptr : ThinPointer (BasicProvenance Unit)
  up             : SpecList (ThinPointer (BasicProvenance Unit))
  callee_ret_ty  : Ty
  entryMask      : CoPset
  hret_ty        : ctx.mfn.locals.get ctx.mfn.ret = some callee_ret_ty

/-- Linear return token minted at function entry and consumed by `last_return`. Encapsulates the
    caller's uninitialized return place and caller continuation wand with zero CFG exposure. -/
noncomputable def AstRetToken {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (Post : MrValue → IProp GF) : IProp GF :=
  iprop(
    live_place_pts_uninit T pc.env { ptr := ci.caller_ret_ptr.widen none, aligned := true } (.own 1)
      ci.callee_ret_ty ∗
    (∀ ret_val caller_th',
      ⌜({ stack := ci.callers ++ [ci.caller_fr], state := .Enabled, unwind_payloads := ci.up } :
        Thread (BasicMem T)).jumpToBlock ci.nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      NaPool ci.γt ci.entryMask -∗
      live_place_pts T pc.env { ptr := ci.caller_ret_ptr.widen none, aligned := true } (.own 1)
        ret_val ci.callee_ret_ty -∗
      threadWP pc.env TermPost ci.tid caller_th'))

theorem AstRetToken_wand {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (Post₁ Post₂ : MrValue → IProp GF) :
    (∀ rv, Post₂ rv -∗ Post₁ rv) -∗
    AstRetToken ctx ci TermPost Post₁ -∗
    AstRetToken ctx ci TermPost Post₂ := by
  unfold AstRetToken
  iintro Hw ⟨Hdst, Hcont⟩
  isplitl [Hdst]; · iexact Hdst
  iintro %rv %cth %hjmp Hp2 Hpool Hpts
  iapply Hcont $$ [] [Hw Hp2] Hpool Hpts
  · ipureintro; exact hjmp
  · iapply Hw $$ Hp2

/-- Internal CFG position witness tying a live MiniRust `Thread` to an `AstStmtsLower` derivation.
    Completely hidden inside `AstState` and `LAstWP`. -/
structure AstPos (T : Type) [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (th : Thread (BasicMem T)) (stmts : List MiniRust.LLBC.Statement) : Type where
  allowEmpty   : Bool
  inCleanup    : Bool
  canReturn    : Bool
  expectedKind : BbKind
  disabledBrks : List Nat
  curBb        : Nat
  stmtIdx      : Nat
  exits        : PolyStructuredExits
  pbb          : PolyBasicBlock
  mbb          : BasicBlock
  stmtPrefix   : List Statement
  mTail        : List Statement
  mPref        : List Statement
  mSuff        : List Statement
  fr           : StackFrame (BasicMem T)
  hpbb         : lookupBlock? ctx.pf.blocks curBb = some pbb
  hmbb         : ctx.mfn.blocks.get ⟨mkName curBb⟩ = some mbb
  hbi          : AstBlockInst T pc.bundle pc.env.prog ctx.tbl ctx.pf ctx.κ.monoEnv ctx.mfn pbb mbb
  hbi_split    : AstBlockSplit T pc.bundle pc.env.prog ctx.tbl ctx.pf ctx.κ.monoEnv ctx.mfn pbb mbb stmtPrefix mTail
  hprefix_eq   : mbb.statements = stmtPrefix ++ mTail
  hlist_inst   : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals pbb.statements stmtPrefix
  hsplit       : stmtPrefix = mPref ++ mSuff
  hstmt_le     : stmtIdx ≤ pbb.statements.length
  hpref_inst   : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
                   (pbb.statements.take stmtIdx) mPref
  hsuff_inst   : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
                   (pbb.statements.drop stmtIdx) mSuff
  hth_eq       : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
  hfr_func     : fr.func = ctx.mfn
  hfr_pop      : fr.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr
  hfr_bb       : fr.next_block = ⟨mkName curBb⟩
  hfr_stmt     : fr.next_stmt = (mPref.length : Int)
  hfr_extra    : fr.extra = ()
  hfr_sorted   : LLBC.IrisExt.specMapSorted fr.locals
  hlocals_pf   : ∀ l p, fr.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩
  hreg         : expectedKind = .Regular
  hret_none    : exits.ret = none
  hnormal_blk  : ∀ nb, exits.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb
  hlower       : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
                   (ctx.sb.locals.map (·.index))
                   allowEmpty inCleanup canReturn expectedKind disabledBrks
                   curBb stmtIdx exits stmts

theorem AstPos.curBlock? {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts) :
    th.curBlock? = some ⟨mkName pos.curBb⟩ := by
  conv => lhs; rw [pos.hth_eq]
  rw [Thread.curBlock?_append_singleton, pos.hfr_bb]

/-- User-facing structured AST execution state exposing `th : Thread (BasicMem T)` while
    encapsulating all CFG block IDs, statement indices, and lowering proofs internally. -/
structure AstState (T : Type) [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (stmts : List MiniRust.LLBC.Statement) where
  th  : Thread (BasicMem T)
  pos : ∃ tail, Nonempty (AstPos T ctx ci th (stmts ++ tail))

/-- Extract the active stack frame from an `AstState` cleanly (without CFG fields). -/
theorem AstState.exists_frame {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {stmts : List MiniRust.LLBC.Statement} (st : AstState T ctx ci stmts) :
    ∃ fr : StackFrame (BasicMem T),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
      fr.func = ctx.mfn ∧
      fr.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
      fr.extra = () ∧
      LLBC.IrisExt.specMapSorted fr.locals ∧
      (∀ l p, fr.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩) := by
  rcases st.pos with ⟨_, ⟨p⟩⟩
  exact ⟨p.fr, p.hth_eq, p.hfr_func, p.hfr_pop, p.hfr_extra, p.hfr_sorted, p.hlocals_pf⟩

/-- Re-associate `AstState` from `stmts₁ ++ stmts₂` to prefix `stmts₁`. -/
def AstState.asAppend {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {stmts₁ stmts₂ : List MiniRust.LLBC.Statement}
    (st : AstState T ctx ci (stmts₁ ++ stmts₂)) :
    AstState T ctx ci stmts₁ :=
  ⟨st.th, let ⟨tail, hp⟩ := st.pos; ⟨stmts₂ ++ tail, Nonempty.elim hp fun p =>
    ⟨{ p with hlower := by simpa [List.append_assoc] using p.hlower }⟩⟩⟩

/-- Runtime-equivalent predicate between two threads in the same function invocation
    (ignoring only CFG program counter `(next_block, next_stmt)`), used for `last_loop` entry. -/
def Thread.SameRuntime {T : Type} [Target T] (th₁ th₂ : Thread (BasicMem T)) : Prop :=
  ∃ callers fr₁ fr₂ up,
    th₁ = { stack := callers ++ [fr₁], state := .Enabled, unwind_payloads := up } ∧
    th₂ = { stack := callers ++ [fr₂], state := .Enabled, unwind_payloads := up } ∧
    fr₂.func = fr₁.func ∧
    fr₂.locals = fr₁.locals ∧
    fr₂.stack_pop_action = fr₁.stack_pop_action ∧
    fr₂.extra = fr₁.extra

theorem Thread.SameRuntime_refl {T : Type} [Target T]
    {callers : SpecList (StackFrame (BasicMem T))} {fr : StackFrame (BasicMem T)}
    {up : SpecList (ThinPointer (BasicProvenance Unit))} :
    Thread.SameRuntime
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  ⟨callers, fr, fr, up, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Thread.SameRuntime_of_jumpToBlock {T : Type} [Target T]
    {callers : SpecList (StackFrame (BasicMem T))} {fr : StackFrame (BasicMem T)}
    {up : SpecList (ThinPointer (BasicProvenance Unit))} {bb : BbName} {th' : Thread (BasicMem T)}
    (hjmp : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock bb = .ret th') :
    Thread.SameRuntime
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } th' := by
  rw [Thread.jumpToBlock_append_singleton] at hjmp
  cases hjmp
  exact ⟨callers, fr, fr.jumpToBlock bb, up, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Thread.SameRuntime.curFrame_locals_eq {T : Type} [Target T]
    {th₁ th₂ : Thread (BasicMem T)} (h : Thread.SameRuntime th₁ th₂) :
    th₂.stack.getLast?.map (·.locals) = th₁.stack.getLast?.map (·.locals) := by
  rcases h with ⟨callers, fr₁, fr₂, up, rfl, rfl, _, hloc, _, _⟩
  simp [hloc]

theorem Thread.SameRuntime.curFrame_func_eq {T : Type} [Target T]
    {th₁ th₂ : Thread (BasicMem T)} (h : Thread.SameRuntime th₁ th₂) :
    th₂.stack.getLast?.map (·.func) = th₁.stack.getLast?.map (·.func) := by
  rcases h with ⟨callers, fr₁, fr₂, up, rfl, rfl, hfn, _, _, _⟩
  simp [hfn]

/-- Structured exit postcondition bundle for `LAstWP`, parameterized ONLY by `Thread` and
    relative loop depth `d : Nat` (zero CFG block IDs). -/
structure LAstPost (T : Type) [Target T] (GF : BundledGFunctors) where
  normal : Thread (BasicMem T) → IProp GF
  ret    : Thread (BasicMem T) → IProp GF
  abort  : Thread (BasicMem T) → IProp GF
  brk    : Nat → Thread (BasicMem T) → IProp GF
  cont   : Nat → Thread (BasicMem T) → IProp GF

namespace LAstPost

variable {T : Type} [Target T] {GF : BundledGFunctors}

@[reducible] def empty : LAstPost T GF where
  normal := fun _ => iprop(False)
  ret    := fun _ => iprop(False)
  abort  := fun _ => iprop(False)
  brk    := fun _ _ => iprop(False)
  cont   := fun _ _ => iprop(False)

@[reducible] def withNormal (post : LAstPost T GF) (Q : Thread (BasicMem T) → IProp GF) :
    LAstPost T GF :=
  { post with normal := Q }

@[reducible] def enterLoop (post : LAstPost T GF)
    (contPost exitPost : Thread (BasicMem T) → IProp GF) : LAstPost T GF where
  normal := contPost
  ret    := post.ret
  abort  := post.abort
  brk    := fun d th => match d with | 0 => exitPost th | d' + 1 => post.brk d' th
  cont   := fun d th => match d with | 0 => contPost th | d' + 1 => post.cont d' th

@[reducible] def enterLoopDiv (post : LAstPost T GF)
    (contPost : Thread (BasicMem T) → IProp GF) : LAstPost T GF where
  normal := contPost
  ret    := post.ret
  abort  := post.abort
  brk    := fun d th => match d with | 0 => iprop(False) | d' + 1 => post.brk d' th
  cont   := fun d th => match d with | 0 => contPost th | d' + 1 => post.cont d' th

@[reducible] def map (f : IProp GF → IProp GF) (post : LAstPost T GF) : LAstPost T GF where
  normal := fun th => f (post.normal th)
  ret    := fun th => f (post.ret th)
  abort  := fun th => f (post.abort th)
  brk    := fun d th => f (post.brk d th)
  cont   := fun d th => f (post.cont d th)

@[reducible] def frameL (R : IProp GF) (post : LAstPost T GF) : LAstPost T GF :=
  post.map (fun P => iprop(R ∗ P))

@[reducible] def frameR (post : LAstPost T GF) (R : IProp GF) : LAstPost T GF :=
  post.map (fun P => iprop(P ∗ R))

@[reducible] def fupd {hlc : HasLC} [InvGS_gen hlc GF] (post : LAstPost T GF) :
    LAstPost T GF :=
  post.map (fun P => iprop(|={⊤}=> P))

noncomputable def lupd {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (post : LAstPost T GF) (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (F : CoPset) : LAstPost T GF :=
  post.map (LUpd1 ctx.κ ci.γt ci.γf ⊤ F)

end LAstPost

/-- Internal bridge relating `PolyStructuredExits` + `LAstPost` to `LCfgWP`'s `outerExits`. -/
def AstExitsMatch {T : Type} [Target T] {GF : BundledGFunctors}
    (exits : PolyStructuredExits) (post : LAstPost T GF)
    (outerExits : BbName → Thread (BasicMem T) → IProp GF) : IProp GF :=
  iprop(
    (∀ retBb th', ⌜exits.ret = some retBb ∧ th'.curBlock? = some ⟨mkName retBb⟩⌝ -∗
      post.ret th' -∗ outerExits ⟨mkName retBb⟩ th') ∗
    (∀ abortBb th', ⌜exits.abort = some abortBb ∧ th'.curBlock? = some ⟨mkName abortBb⟩⌝ -∗
      post.abort th' -∗ outerExits ⟨mkName abortBb⟩ th') ∗
    (∀ d brkBb th', ⌜exits.brk[d]? = some brkBb ∧ th'.curBlock? = some ⟨mkName brkBb⟩⌝ -∗
      post.brk d th' -∗ outerExits ⟨mkName brkBb⟩ th') ∗
    (∀ d contBb th', ⌜exits.cont[d]? = some contBb ∧ th'.curBlock? = some ⟨mkName contBb⟩⌝ -∗
      post.cont d th' -∗ outerExits ⟨mkName contBb⟩ th'))

/-- Structured LLBC AST weakest precondition `LAstWP ctx ci TermPost F stmts post st`.
    Frame- and tail-polymorphic CPS lifting over `LCfgWP`, supporting arbitrary statement
    concatenation (`last_append`), loops (`last_loop`), switches, `Call`, and `.Drop` (`dropNoop`
    & `dropCall`) with zero CFG block IDs exposed in goals. -/
noncomputable def LAstWP {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (F : CoPset)
    (stmts : List MiniRust.LLBC.Statement) (post : LAstPost T GF)
    (st : AstState T ctx ci stmts) : IProp GF :=
  iprop(∀ (Rf : IProp GF) (tail : List MiniRust.LLBC.Statement)
    (pos : AstPos T ctx ci st.th (stmts ++ tail))
    (outerExits : BbName → Thread (BasicMem T) → IProp GF),
    Rf -∗
    □ AstExitsMatch pos.exits (post.frameL Rf) outerExits -∗
    (∀ th' (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧
        pos'.inCleanup = pos.inCleanup ∧
        pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧
        pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗
      post.normal th' -∗
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits st.th)

end AstWPCoreDefs

/-! ## Section 3: Structural Iris Rules & Sequencing (`LAstWP`) -/

section AstWPStructuralAndSeq

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem astExitsMatch_post_mono {exits : PolyStructuredExits}
    {post1 post2 : LAstPost T GF} {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    (hr : ∀ th', post1.ret th' ⊢@{IProp GF} post2.ret th')
    (ha : ∀ th', post1.abort th' ⊢@{IProp GF} post2.abort th')
    (hb : ∀ d th', post1.brk d th' ⊢@{IProp GF} post2.brk d th')
    (hc : ∀ d th', post1.cont d th' ⊢@{IProp GF} post2.cont d th') :
    AstExitsMatch exits post2 outerExits ⊢@{IProp GF} AstExitsMatch exits post1 outerExits := by
  unfold AstExitsMatch
  iintro ⟨Hr, Ha, Hb, Hc⟩
  isplitl [Hr]
  · iintro %rb %th' %hp H1; iapply Hr $$ [] [H1]; · ipureintro; exact hp
    iapply hr $$ H1
  isplitl [Ha]
  · iintro %ab %th' %hp H1; iapply Ha $$ [] [H1]; · ipureintro; exact hp
    iapply ha $$ H1
  isplitl [Hb]
  · iintro %d %bb %th' %hp H1; iapply Hb $$ [] [H1]; · ipureintro; exact hp
    iapply hb $$ H1
  · iintro %d %cb %th' %hp H1; iapply Hc $$ [] [H1]; · ipureintro; exact hp
    iapply hc $$ H1

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem astExitsMatch_post_wand {exits : PolyStructuredExits}
    {post1 post2 : LAstPost T GF} {outerExits : BbName → Thread (BasicMem T) → IProp GF} :
    □ (∀ th', post1.ret th' -∗ post2.ret th') -∗
    □ (∀ th', post1.abort th' -∗ post2.abort th') -∗
    □ (∀ d th', post1.brk d th' -∗ post2.brk d th') -∗
    □ (∀ d th', post1.cont d th' -∗ post2.cont d th') -∗
    AstExitsMatch exits post2 outerExits -∗
    AstExitsMatch exits post1 outerExits := by
  unfold AstExitsMatch
  iintro #Hrw #Haw #Hbw #Hcw ⟨Hr, Ha, Hb, Hc⟩
  isplitl [Hr]
  · iintro %rb %th' %hp H1; iapply Hr $$ [] [H1]; · ipureintro; exact hp
    iapply Hrw $$ H1
  isplitl [Ha]
  · iintro %ab %th' %hp H1; iapply Ha $$ [] [H1]; · ipureintro; exact hp
    iapply Haw $$ H1
  isplitl [Hb]
  · iintro %d %bb %th' %hp H1; iapply Hb $$ [] [H1]; · ipureintro; exact hp
    iapply Hbw $$ H1
  · iintro %d %cb %th' %hp H1; iapply Hc $$ [] [H1]; · ipureintro; exact hp
    iapply Hcw $$ H1

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem astExitsMatch_frameL_assoc {exits : PolyStructuredExits}
    {Rf R : IProp GF} {post : LAstPost T GF}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF} :
    AstExitsMatch exits ((post.frameL R).frameL Rf) outerExits ⊢@{IProp GF}
      AstExitsMatch exits (post.frameL iprop(Rf ∗ R)) outerExits := by
  refine astExitsMatch_post_mono ?_ ?_ ?_ ?_ <;>
    (intros; dsimp only [LAstPost.frameL, LAstPost.map]; iintro ⟨⟨HRf, HR⟩, HP⟩
     isplitl [HRf]; · iexact HRf
     iframe HR HP)

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem astExitsMatch_frameR_assoc {exits : PolyStructuredExits}
    {Rf R : IProp GF} {post : LAstPost T GF}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF} :
    AstExitsMatch exits ((post.frameR R).frameL Rf) outerExits ⊢@{IProp GF}
      AstExitsMatch exits (post.frameL iprop(Rf ∗ R)) outerExits := by
  refine astExitsMatch_post_mono ?_ ?_ ?_ ?_ <;>
    (intros; dsimp only [LAstPost.frameL, LAstPost.frameR, LAstPost.map]
     iintro ⟨⟨HRf, HR⟩, HP⟩
     isplitl [HRf]; · iexact HRf
     iframe HP HR)

theorem last_mono {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post1 post2 : LAstPost T GF}
    {st : AstState T ctx ci stmts}
    (hn : ∀ th', post1.normal th' ⊢@{IProp GF} post2.normal th')
    (hr : ∀ th', post1.ret th' ⊢@{IProp GF} post2.ret th')
    (ha : ∀ th', post1.abort th' ⊢@{IProp GF} post2.abort th')
    (hb : ∀ d th', post1.brk d th' ⊢@{IProp GF} post2.brk d th')
    (hc : ∀ d th', post1.cont d th' ⊢@{IProp GF} post2.cont d th') :
    LAstWP ctx ci TermPost F stmts post1 st ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts post2 st := by
  unfold LAstWP
  iintro Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply Hwp $$ %Rf %tail %pos %outerExits HRf [] [Htail]
  · imodintro
    iapply (astExitsMatch_post_mono
      (fun th' => show (post1.frameL Rf).ret th' ⊢ (post2.frameL Rf).ret th' from BI.sep_mono .rfl (hr th'))
      (fun th' => show (post1.frameL Rf).abort th' ⊢ (post2.frameL Rf).abort th' from BI.sep_mono .rfl (ha th'))
      (fun d th' => show (post1.frameL Rf).brk d th' ⊢ (post2.frameL Rf).brk d th' from BI.sep_mono .rfl (hb d th'))
      (fun d th' => show (post1.frameL Rf).cont d th' ⊢ (post2.frameL Rf).cont d th' from BI.sep_mono .rfl (hc d th')))
    iexact Hexits
  · iintro %th' %pos' %hp HRf' Hn1
    iapply Htail $$ [] HRf' [Hn1]
    · ipureintro; exact hp
    · iapply hn $$ Hn1

theorem last_wand {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post1 post2 : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    (∀ th', post1.normal th' -∗ post2.normal th') -∗
    □ (∀ th', post1.ret th' -∗ post2.ret th') -∗
    □ (∀ th', post1.abort th' -∗ post2.abort th') -∗
    □ (∀ d th', post1.brk d th' -∗ post2.brk d th') -∗
    □ (∀ d th', post1.cont d th' -∗ post2.cont d th') -∗
    LAstWP ctx ci TermPost F stmts post1 st -∗
    LAstWP ctx ci TermPost F stmts post2 st := by
  unfold LAstWP
  iintro Hn #Hr #Ha #Hb #Hc Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply Hwp $$ %Rf %tail %pos %outerExits HRf [] [Hn Htail]
  · imodintro
    iapply (astExitsMatch_post_wand (post1 := post1.frameL Rf) (post2 := post2.frameL Rf))
      $$ [] [] [] [] Hexits
    · imodintro; iintro %th' ⟨HR, H1⟩; dsimp only [LAstPost.frameL, LAstPost.map]; isplitl [HR]; · iexact HR
      iapply Hr $$ H1
    · imodintro; iintro %th' ⟨HR, H1⟩; dsimp only [LAstPost.frameL, LAstPost.map]; isplitl [HR]; · iexact HR
      iapply Ha $$ H1
    · imodintro; iintro %d %th' ⟨HR, H1⟩; dsimp only [LAstPost.frameL, LAstPost.map]; isplitl [HR]; · iexact HR
      iapply Hb $$ H1
    · imodintro; iintro %d %th' ⟨HR, H1⟩; dsimp only [LAstPost.frameL, LAstPost.map]; isplitl [HR]; · iexact HR
      iapply Hc $$ H1
  · iintro %th' %pos' %hp HRf' Hn1
    iapply Htail $$ [] HRf' [Hn Hn1]
    · ipureintro; exact hp
    · iapply Hn $$ Hn1

theorem last_wand_normal {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {Q₁ Q₂ : Thread (BasicMem T) → IProp GF}
    {st : AstState T ctx ci stmts} :
    (∀ th', Q₁ th' -∗ Q₂ th') -∗
    LAstWP ctx ci TermPost F stmts (post.withNormal Q₁) st -∗
    LAstWP ctx ci TermPost F stmts (post.withNormal Q₂) st := by
  iintro Hn Hwp
  iapply (last_wand (post1 := post.withNormal Q₁) (post2 := post.withNormal Q₂))
    $$ Hn [] [] [] [] Hwp
  · imodintro; iintro %th' H; iexact H
  · imodintro; iintro %th' H; iexact H
  · imodintro; iintro %d %th' H; iexact H
  · imodintro; iintro %d %th' H; iexact H

theorem last_frame_l {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {R : IProp GF} {st : AstState T ctx ci stmts} :
    R ∗ LAstWP ctx ci TermPost F stmts post st ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts (post.frameL R) st := by
  unfold LAstWP
  iintro ⟨HR, Hwp⟩ %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply Hwp $$ %iprop(Rf ∗ R) %tail %pos %outerExits [HRf HR] [] [Htail]
  · isplitl [HRf]; · iexact HRf
    iexact HR
  · imodintro; iapply astExitsMatch_frameL_assoc; iexact Hexits
  · iintro %th' %pos' %hp ⟨HRf', HR'⟩ Hn
    iapply Htail $$ [] HRf' [HR' Hn]
    · ipureintro; exact hp
    · dsimp only [LAstPost.frameL, LAstPost.map]; isplitl [HR']; · iexact HR'
      iexact Hn

theorem last_frame_r {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {R : IProp GF} {st : AstState T ctx ci stmts} :
    LAstWP ctx ci TermPost F stmts post st ∗ R ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts (post.frameR R) st := by
  unfold LAstWP
  iintro ⟨Hwp, HR⟩ %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply Hwp $$ %iprop(Rf ∗ R) %tail %pos %outerExits [HRf HR] [] [Htail]
  · isplitl [HRf]; · iexact HRf
    iexact HR
  · imodintro; iapply astExitsMatch_frameR_assoc; iexact Hexits
  · iintro %th' %pos' %hp ⟨HRf', HR'⟩ Hn
    iapply Htail $$ [] HRf' [Hn HR']
    · ipureintro; exact hp
    · dsimp only [LAstPost.frameR, LAstPost.map]; isplitl [Hn]; · iexact Hn
      iexact HR'

theorem last_fupd {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    (|={⊤}=> LAstWP ctx ci TermPost F stmts post st) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LAstWP
  iintro Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply LCfgWP_fupd
  imod Hwp; imodintro
  iapply Hwp $$ %Rf %tail %pos %outerExits HRf Hexits Htail

theorem last_fupd_post {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LAstWP ctx ci TermPost F stmts post.fupd st ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LAstWP
  iintro Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply LCfgWP_fupd_exits
  iapply Hwp $$ %Rf %tail %pos %(fun bb th => iprop(|={⊤}=> outerExits bb th)) HRf [] [Htail]
  · imodintro
    unfold AstExitsMatch
    dsimp only [LAstPost.frameL, LAstPost.fupd, LAstPost.map]
    icases Hexits with ⟨Hr, Ha, Hb, Hc⟩
    isplitl []
    · iintro %rb %th' %hp ⟨HR, >H1⟩
      imodintro
      iapply Hr $$ [] [HR H1]
      · ipureintro; exact hp
      · iframe HR H1
    isplitl []
    · iintro %ab %th' %hp ⟨HR, >H1⟩
      imodintro
      iapply Ha $$ [] [HR H1]
      · ipureintro; exact hp
      · iframe HR H1
    isplitl []
    · iintro %d %bb %th' %hp ⟨HR, >H1⟩
      imodintro
      iapply Hb $$ [] [HR H1]
      · ipureintro; exact hp
      · iframe HR H1
    · iintro %d %cb %th' %hp ⟨HR, >H1⟩
      imodintro
      iapply Hc $$ [] [HR H1]
      · ipureintro; exact hp
      · iframe HR H1
  · dsimp only [LAstPost.fupd, LAstPost.map]
    iintro %th' %pos' %hp HRf' Hn
    iapply LCfgWP_fupd
    imod Hn with Hn'; imodintro
    iapply (LCfgWP_wand ctx.κ ci.γt ci.γf TermPost ci.tid) $$ [] [Htail HRf' Hn']
    · iintro %bb %th'' _ H; imodintro; iexact H
    · iapply Htail $$ [] HRf' Hn'
      ipureintro; exact hp

theorem last_naPool_split {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F₁ F₂ : CoPset} (hdisj : F₁ ## F₂)
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    (NaPool ci.γt F₂ -∗ LAstWP ctx ci TermPost F₁ stmts (post.frameR (NaPool ci.γt F₂)) st) ⊢@{IProp GF}
      LAstWP ctx ci TermPost (F₁ ∪ F₂) stmts post st := by
  unfold LAstWP LCfgWP
  iintro Hsplit %Rf %tail %pos %outerExits HRf #Hexits Htail Hframe HpoolU
  icases (NaPool_union hdisj).mp $$ HpoolU with ⟨Hpool1, Hpool2⟩
  let outerExits' : BbName → Thread (BasicMem T) → IProp GF :=
    fun bb th => iprop(NaPool ci.γt F₂ ∗ outerExits bb th)
  ihave Hwp1 := Hsplit $$ Hpool2
  ihave Hreg := Hwp1
    $$ %Rf %tail %pos %outerExits' HRf [] [Htail] Hframe Hpool1
  · imodintro
    unfold AstExitsMatch
    dsimp only [LAstPost.frameL, LAstPost.frameR, LAstPost.map]
    icases Hexits with ⟨Hr, Ha, Hb, Hc⟩
    isplitl []
    · iintro %rb %th' %hp ⟨HR, H1a, Hp2⟩
      isplitl [Hp2]; · iexact Hp2
      iapply Hr $$ [] [HR H1a]
      · ipureintro; exact hp
      · iframe HR H1a
    isplitl []
    · iintro %ab %th' %hp ⟨HR, H1a, Hp2⟩
      isplitl [Hp2]; · iexact Hp2
      iapply Ha $$ [] [HR H1a]
      · ipureintro; exact hp
      · iframe HR H1a
    isplitl []
    · iintro %d %bb %th' %hp ⟨HR, H1a, Hp2⟩
      isplitl [Hp2]; · iexact Hp2
      iapply Hb $$ [] [HR H1a]
      · ipureintro; exact hp
      · iframe HR H1a
    · iintro %d %cb %th' %hp ⟨HR, H1a, Hp2⟩
      isplitl [Hp2]; · iexact Hp2
      iapply Hc $$ [] [HR H1a]
      · ipureintro; exact hp
      · iframe HR H1a
  · iintro %th' %pos' %hp HRf' Hn2 Hframe' Hpool1'
    icases Hn2 with ⟨Hn, Hp2⟩
    icases NaPool_disjoint $$ Hpool1' Hp2 with %hdisj'
    iapply (cfg_region_wp_wand pc.env TermPost ci.tid _ _ th')
    isplitl [Htail HRf' Hn Hframe' Hpool1' Hp2]
    · iapply Htail $$ [] HRf' Hn Hframe' [Hpool1' Hp2]
      · ipureintro; exact hp
      · iapply (NaPool_union hdisj').mpr
        isplitl [Hpool1']; · iexact Hpool1'
        iexact Hp2
    · iintro %bb %th'' _ ⟨Hframe'', HpoolU'', Hex⟩
      icases (NaPool_union hdisj).mp $$ HpoolU'' with ⟨Hpool1'', Hpool2''⟩
      isplitl [Hframe'']; · iexact Hframe''
      isplitl [Hpool1'']; · iexact Hpool1''
      isplitl [Hpool2'']; · iexact Hpool2''
      iexact Hex
  · iapply (cfg_region_wp_wand pc.env TermPost ci.tid _ _ st.th)
    isplitl [Hreg]; · iexact Hreg
    · iintro %bb %th' _ ⟨Hframe', Hpool1', Hp2, Hex⟩
      icases NaPool_disjoint $$ Hpool1' Hp2 with %hdisj'
      isplitl [Hframe']; · iexact Hframe'
      isplitr [Hex]
      · iapply (NaPool_union hdisj').mpr
        isplitl [Hpool1']; · iexact Hpool1'
        iexact Hp2
      · iexact Hex

theorem last_naPool_frame {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F₁ F₂ : CoPset} (hdisj : F₁ ## F₂)
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LAstWP ctx ci TermPost F₁ stmts post st ⊢@{IProp GF}
      LAstWP ctx ci TermPost (F₁ ∪ F₂) stmts post st := by
  iintro Hwp
  iapply (last_naPool_split hdisj)
  iintro Hpool2
  iapply (last_frame_r (R := NaPool ci.γt F₂))
  iframe Hwp Hpool2

theorem last_naPool_mono {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F₁ F₂ : CoPset} (hsub : F₁ ⊆ F₂)
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LAstWP ctx ci TermPost F₁ stmts post st ⊢@{IProp GF}
      LAstWP ctx ci TermPost F₂ stmts post st := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact last_naPool_frame LawfulSet.disjoint_diff_right

/-- Alias for `last_naPool_mono` (mask weakening for `NaPool`). -/
abbrev last_mask_weaken {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F₁ F₂ : CoPset} (hsub : F₁ ⊆ F₂)
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :=
  last_naPool_mono (ctx := ctx) (ci := ci) (TermPost := TermPost) hsub (stmts := stmts)
    (post := post) (st := st)

/-- Execute any `LLBCFrame` + `NaPool` logical update (`LUpd1`) before `LAstWP`. -/
theorem last_lupd {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {P : IProp GF}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F P -∗
      (P -∗ LAstWP ctx ci TermPost F stmts post st) -∗
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LAstWP
  iintro Hupd Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hupd
  iintro HP
  ihave Hwp' := Hwp $$ HP
  iapply Hwp' $$ %Rf %tail %pos %outerExits HRf Hexits Htail

/-- Monadic form of `last_lupd` absorbing `LUpd1` directly around `LAstWP`. -/
theorem last_lupd' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LUpd1 ctx.κ ci.γt ci.γf ⊤ F (LAstWP ctx ci TermPost F stmts post st) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts post st := by
  iintro Hupd
  iapply last_lupd $$ Hupd
  iintro H; iexact H

/-- Absorb `LUpd1` across all structured exit continuations of `LAstWP`. -/
theorem last_lupd_post {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LAstWP ctx ci TermPost F stmts (post.lupd ctx ci F) st ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LAstWP
  iintro Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail
  iapply (LCfgWP_lupd_exits ctx.κ ci.γt ci.γf TermPost ci.tid)
  iapply Hwp $$ %Rf %tail %pos %(fun bb th => LUpd1 ctx.κ ci.γt ci.γf ⊤ F (outerExits bb th))
    HRf [] [Htail]
  · imodintro
    unfold AstExitsMatch
    dsimp only [LAstPost.frameL, LAstPost.lupd, LAstPost.map]
    icases Hexits with ⟨Hr, Ha, Hb, Hc⟩
    isplitl []
    · iintro %rb %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'
      iapply Hr $$ [] [HR H1']
      · ipureintro; exact hp
      · isplitl [HR]
        · iexact HR
        · iexact H1'
    isplitl []
    · iintro %ab %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'
      iapply Ha $$ [] [HR H1']
      · ipureintro; exact hp
      · isplitl [HR]
        · iexact HR
        · iexact H1'
    isplitl []
    · iintro %d %bb %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'
      iapply Hb $$ [] [HR H1']
      · ipureintro; exact hp
      · isplitl [HR]
        · iexact HR
        · iexact H1'
    · iintro %d %cb %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'
      iapply Hc $$ [] [HR H1']
      · ipureintro; exact hp
      · isplitl [HR]
        · iexact HR
        · iexact H1'
  · dsimp only [LAstPost.lupd, LAstPost.map]
    iintro %th' %pos' %hp HRf' Hn
    iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hn
    iintro Hn'
    iapply (LCfgWP_wand ctx.κ ci.γt ci.γf TermPost ci.tid) $$ [] [Htail HRf' Hn']
    · iintro %bb %th'' _ H; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ F); iexact H
    · iapply Htail $$ [] HRf' Hn'; ipureintro; exact hp

/-- Step-indexed `LUpd` bridge consuming `£ n` later credits (e.g. for `reorg_endSharedLoan_steps`
    on `UnsafeCell`/`PCell` inside `LAstWP`). -/
theorem last_lupd_steps {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    [BIFUpdLaterCredits (IProp GF)]
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {n : Nat} {P : IProp GF}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    ⊢@{IProp GF}
      £ n -∗
      (LLBCFrame ctx.κ ci.γt ci.γf -∗ NaPool ci.γt F -∗
        |={⊤}[∅]▷=>^[n] |={⊤}=> (LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗ P)) -∗
      (P -∗ LAstWP ctx ci TermPost F stmts post st) -∗
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LAstWP LCfgWP
  iintro Hlc Hsteps Hwp %Rf %tail %pos %outerExits HRf #Hexits Htail Hframe Hpool
  iapply cfg_region_wp_fupd
  ihave Hn := Hsteps $$ Hframe Hpool
  ihave Hres := Iris.lc_fupd_add_step_fupdN ⊤ ∅ ⊤ _ n $$ Hlc Hn
  imod Hres with ⟨Hframe', Hpool', HP⟩
  imodintro
  ihave Hwp' := Hwp $$ HP
  iapply Hwp' $$ %Rf %tail %pos %outerExits HRf Hexits Htail Hframe' Hpool'

/-- Open a thread-pinned cancelable non-atomic invariant `NaCInv.na_cinv ci.γt.naPool N γ P`
    across an AST region (`F → F \ ↑N`), automatically closing `N` across **all 5** exit
    channels (`normal`, `ret`, `abort`, `brk`, `cont`). -/
theorem last_naCInv_open {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {N : Namespace} {γ : GName}
    {q : Qp} {P : IProp GF}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts}
    (HNF : ↑N ⊆ F) :
    ⊢@{IProp GF}
      NaCInv.na_cinv ci.γt.naPool N γ P -∗
      NaCInv.own γ q -∗
      (▷ P -∗ LAstWP ctx ci TermPost (F \ ↑N) stmts (post.frameR iprop(▷ P)) st) -∗
      LAstWP ctx ci TermPost F stmts (post.frameR (NaCInv.own γ q)) st := by
  iintro #Hinv Hown Hbody
  have hdisj : (F \ ↑N) ## (↑N : CoPset) := by
    intro p ⟨h1, h2⟩
    exact (CoPset.in_diff.mp h1).2 h2
  have hF_eq : (F \ ↑N) ∪ (↑N : CoPset) = F := by
    apply CoPset.ext
    intro p
    simp only [CoPset.in_union, CoPset.in_diff]
    exact ⟨fun h => h.elim And.left (@HNF p), fun hp => by
      by_cases hn : p ∈ (↑N : CoPset)
      · exact Or.inr hn
      · exact Or.inl ⟨hp, hn⟩⟩
  conv => rhs; rw [← hF_eq]
  iapply (last_naPool_split hdisj)
  iintro HpoolN
  iapply last_fupd
  imod (NaCInv.acc (E := ⊤) (by simp) (CoPset.subseteq_refl (X := ↑N))) $$ Hinv Hown [HpoolN]
    with ⟨HP, Hpool0, Hclose⟩
  · unfold NaPool; iexact HpoolN
  imodintro
  iapply last_fupd_post
  let CloseWand : IProp GF := iprop(▷ P ∗ NonAtomicInvariant.own ci.γt.naPool (↑N \ ↑N) -∗
    |={⊤}=> NaCInv.own γ q ∗ NonAtomicInvariant.own ci.γt.naPool ↑N)
  let R_close : IProp GF := iprop(NonAtomicInvariant.own ci.γt.naPool (↑N \ ↑N) ∗ CloseWand)
  have hclose_step : ∀ A : IProp GF,
      (A ∗ ▷ P) ∗ R_close ⊢@{IProp GF} |={⊤}=> (A ∗ NaCInv.own γ q) ∗ NaPool ci.γt ↑N := by
    intro A
    iintro ⟨⟨HA, HP'⟩, ⟨Hpool0', Hcl⟩⟩
    imod Hcl $$ [HP' Hpool0'] with ⟨Hown', HpoolBack⟩
    · isplitl [HP']; · iexact HP'
      iexact Hpool0'
    imodintro
    isplitl [HA Hown']
    · isplitl [HA]; · iexact HA
      iexact Hown'
    · unfold NaPool; iexact HpoolBack
  iapply (last_wand (post1 := (post.frameR iprop(▷ P)).frameR R_close)
    (post2 := ((post.frameR (NaCInv.own γ q)).frameR (NaPool ci.γt ↑N)).fupd))
  · iintro %th' H; dsimp only [LAstPost.frameR, LAstPost.fupd, LAstPost.map]; iapply hclose_step; iexact H
  · imodintro; iintro %th' H; dsimp only [LAstPost.frameR, LAstPost.fupd, LAstPost.map]; iapply hclose_step; iexact H
  · imodintro; iintro %th' H; dsimp only [LAstPost.frameR, LAstPost.fupd, LAstPost.map]; iapply hclose_step; iexact H
  · imodintro; iintro %d %th' H; dsimp only [LAstPost.frameR, LAstPost.fupd, LAstPost.map]; iapply hclose_step; iexact H
  · imodintro; iintro %d %th' H; dsimp only [LAstPost.frameR, LAstPost.fupd, LAstPost.map]; iapply hclose_step; iexact H
  · iapply (last_frame_r (R := R_close))
    isplitr [Hpool0 Hclose]
    · iapply Hbody $$ HP
    · isplitl [Hpool0]; · iexact Hpool0
      iexact Hclose

theorem last_nil {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {post : LAstPost T GF} {st : AstState T ctx ci []} :
    post.normal st.th ⊢@{IProp GF}
      LAstWP ctx ci TermPost F [] post st := by
  unfold LAstWP
  iintro Hn %Rf %tail %pos %outerExits HRf _ Htail
  iapply Htail $$ %st.th %pos [] HRf Hn
  ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem last_append {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts₁ stmts₂ : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (stmts₁ ++ stmts₂)} :
    (∀ st₁ : AstState T ctx ci stmts₁, ⌜st₁.th = st.th⌝ -∗
      LAstWP ctx ci TermPost F stmts₁
        (post.withNormal (fun th' =>
          iprop(∀ st₂ : AstState T ctx ci stmts₂, ⌜st₂.th = th'⌝ -∗
            LAstWP ctx ci TermPost F stmts₂ post st₂))) st₁) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (stmts₁ ++ stmts₂) post st := by
  unfold LAstWP
  iintro H1 %Rf %tail %pos %outerExits HRf #Hexits Htail
  let pos1 : AstPos T ctx ci st.th (stmts₁ ++ (stmts₂ ++ tail)) :=
    { pos with hlower := by simpa [List.append_assoc] using pos.hlower }
  let st1 : AstState T ctx ci stmts₁ := ⟨st.th, ⟨stmts₂ ++ tail, ⟨pos1⟩⟩⟩
  ihave H1' := H1 $$ %st1 []
  · ipureintro; rfl
  iapply H1' $$ %Rf %(stmts₂ ++ tail) %pos1 %outerExits HRf [] [Htail]
  · imodintro
    unfold AstExitsMatch
    icases Hexits with ⟨Hr, Ha, Hb, Hc⟩
    isplitl []
    · iintro %rb %th' %hp H; iapply Hr $$ [] H; ipureintro; exact hp
    isplitl []
    · iintro %ab %th' %hp H; iapply Ha $$ [] H; ipureintro; exact hp
    isplitl []
    · iintro %d %bb %th' %hp H; iapply Hb $$ [] H; ipureintro; exact hp
    · iintro %d %cb %th' %hp H; iapply Hc $$ [] H; ipureintro; exact hp
  · iintro %th' %pos_mid %⟨he1, he2, he3, he4, he5⟩ HRf' Hcont
    let st2 : AstState T ctx ci stmts₂ := ⟨th', ⟨tail, ⟨pos_mid⟩⟩⟩
    ihave H2' := Hcont $$ %st2 []
    · ipureintro; rfl
    iapply H2' $$ %Rf %tail %pos_mid %outerExits HRf' [] [Htail]
    · imodintro; rw [← he1]; iexact Hexits
    · iintro %th'' %pos'' %⟨hf1, hf2, hf3, hf4, hf5⟩ HRf'' Hn''
      iapply Htail $$ [] HRf'' Hn''
      ipureintro; exact ⟨hf1.trans he1, hf2.trans he2, hf3.trans he3, hf4.trans he4, hf5.trans he5⟩

theorem last_cons {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmt : MiniRust.LLBC.Statement} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (stmt :: rest)} :
    (∀ st₁ : AstState T ctx ci [stmt], ⌜st₁.th = st.th⌝ -∗
      LAstWP ctx ci TermPost F [stmt]
        (post.withNormal (fun th' =>
          iprop(∀ st₂ : AstState T ctx ci rest, ⌜st₂.th = th'⌝ -∗
            LAstWP ctx ci TermPost F rest post st₂))) st₁) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (stmt :: rest) post st :=
  last_append (stmts₁ := [stmt]) (stmts₂ := rest) (st := st)

private theorem astStmtsLower_nop_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Nop :: rest)) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest := by
  cases h with
  | nop _ _ _ _ _ _ _ _ _ hrest => exact hrest

theorem last_nop {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Nop :: rest)} :
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Nop :: rest) post st := by
  unfold LAstWP
  iintro Hrest %Rf %tail %pos %outerExits HRf #Hexits Htail
  let pos' : AstPos T ctx ci st.th (rest ++ tail) :=
    { pos with hlower := astStmtsLower_nop_inv (by simpa using pos.hlower) }
  let st' : AstState T ctx ci rest := ⟨st.th, ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hrest' := Hrest $$ %st' []
  · ipureintro; rfl
  iapply Hrest' $$ %Rf %tail %pos' %outerExits HRf Hexits Htail

end AstWPStructuralAndSeq


/-! ## Section 4: Function Entry Bridges (`lfn_wp`, `lfn_spec`, `live_fn_spec`) -/

section AstWPEntryBridges

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Execute an arbitrary prefix `mStmts` of `blk.statements = pref ++ (mStmts ++ tail)` via
    `MonoStmtsWP`, passing the intermediate enabled thread to `Cont` at `pref ++ mStmts`. -/
theorem lcfg_monoStmtsPrefix_step
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (blk : BasicBlock) (Cont : Thread (BasicMem T) → IProp GF) :
    ∀ (mStmts pref tail : List Statement) (callers : SpecList (StackFrame (BasicMem T)))
      (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      blk.statements = pref ++ (mStmts ++ tail) →
      fr.func.blocks.get fr.next_block = some blk →
      fr.next_stmt = Int.ofNat pref.length →
      (∀ callers' fr' up',
        fr'.func = fr.func →
        fr'.next_block = fr.next_block →
        fr'.next_stmt = Int.ofNat (pref ++ mStmts).length →
        Cont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' }) →
      MonoStmtsWP κ γt γf TermPost tid F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        mStmts Cont ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  | [], pref, _, callers, fr, up, _, _, hidx, hCont => by
    unfold MonoStmtsWP
    refine hCont callers fr up rfl rfl (by simpa using hidx)
  | mStmt :: mRest, pref, tail, callers, fr, up, hsplit, hbb, hidx, hCont => by
    unfold MonoStmtsWP
    have hsplit' : blk.statements = pref ++ (mStmt :: (mRest ++ tail)) := by
      simpa using hsplit
    have hne : (fr.next_stmt == blk.statements.len) = false := by
      rw [hidx, hsplit']
      exact specList_len_eq_false_of_cons (a := mStmt) (tl := mRest ++ tail) rfl
    have hstmt_at : blk.statements.indexAtM fr.next_stmt = .ret mStmt := by
      rw [hidx, hsplit']
      exact specList_indexAtM_of_cons pref mStmt (mRest ++ tail)
    refine (BI.later_mono ?_).trans
      (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk mStmt hbb hne hstmt_at)
    iintro Hstmt
    iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstmt
    iintro %th1 ⟨%callers1, %fr1, %callers0, %fr0,
      %⟨hstk0, hstk1, hst1, hfn1, hnb1, hns1⟩, Hcont⟩
    have hfr0 : fr0 = fr := by
      have := congrArg List.reverse hstk0
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at this
      exact this.1.symm
    subst hfr0
    iexists callers1, fr1
    isplitr; · ipureintro; exact ⟨hstk1, hst1⟩
    have hsplit'' : blk.statements = (pref ++ [mStmt]) ++ (mRest ++ tail) := by
      simpa [List.append_assoc] using hsplit'
    have hbb' : fr1.func.blocks.get fr1.next_block = some blk := by
      rw [hfn1, hnb1]; exact hbb
    have hns1' : fr1.next_stmt + 1 = Int.ofNat (pref ++ [mStmt]).length := by
      rw [hns1, hidx]; simp [List.length_append]
    rcases th1 with ⟨stk1, st1, up1⟩
    simp only at hst1
    subst hst1
    iapply (lcfg_monoStmtsPrefix_step κ γt γf TermPost tid exits blk Cont
      mRest (pref ++ [mStmt]) tail callers1 { fr1 with next_stmt := fr1.next_stmt + 1 } up1
      hsplit'' hbb' hns1' ?_)
    · intro c' f' u' hcf hnb hns'
      refine hCont c' f' u' (hcf.trans hfn1) (hnb.trans hnb1) ?_
      simpa [List.append_assoc] using hns'
    · iexact Hcont

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_frame_args_pts_cons_iff {env : GlobalEnv (BasicMem T)}
    {fr : StackFrame (BasicMem T)} (loc : LocalName) (ls : SpecList LocalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (ps : SpecList (ThinPointer (BasicProvenance Unit)))
    (a : MrValue × Ty) (vs : SpecList (MrValue × Ty)) :
    live_frame_args_pts T env fr (loc :: ls) (ptr :: ps) (a :: vs) ⊣⊢@{IProp GF}
      live_frame_arg_pts T env fr (loc, ptr, a) ∗ live_frame_args_pts T env fr ls ps vs := by
  unfold live_frame_args_pts
  exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_frame_args_pts_with_next_stmt {env : GlobalEnv (BasicMem T)}
    {fr : StackFrame (BasicMem T)} {ns : Int} :
    ∀ (argLocs : SpecList LocalName) (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)),
      live_frame_args_pts T env fr argLocs argPtrs args ⊢@{IProp GF}
        live_frame_args_pts T env { fr with next_stmt := ns } argLocs argPtrs args
  | [], _, _ => by unfold live_frame_args_pts; exact .rfl
  | _ :: _, [], _ => by unfold live_frame_args_pts; exact .rfl
  | _ :: _, _ :: _, [] => by unfold live_frame_args_pts; exact .rfl
  | loc :: ls, ptr :: ps, a :: vs => by
    iintro Hargs
    icases (live_frame_args_pts_cons_iff loc ls ptr ps a vs).mp $$ Hargs with ⟨Hhd, Htl⟩
    iapply (live_frame_args_pts_cons_iff loc ls ptr ps a vs).mpr
    isplitl [Hhd]
    · unfold live_frame_arg_pts
      icases Hhd with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
      iexists id, sz, al, cty
      isplitr; · ipureintro; exact hp
      isplitl [Htok]; · iexact Htok
      iexact Hpts
    · iapply (live_frame_args_pts_with_next_stmt (env := env) (fr := fr) (ns := ns) ls ps vs)
      iexact Htl

private theorem lplace_localName (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid ⊤ F F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      (.Local loc) (fun p mty => iprop(⌜p = { ptr := ptr.widen none, aligned := true } ∧ mty = ty⌝)) := by
  unfold LPlaceWP
  iintro Hframe Hpool
  have hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr := by
    dsimp [Thread.curFrame, SpecList.last]; rw [List.getLast?_concat]; rfl
  ihave Hwp := iwp_evalPlace_local SpawnOblig TermPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env loc fr ty ptr hcur hfty hget
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres; subst hres; isplitr; · ipureintro; rfl
    iframe Hframe Hpool; ipureintro; exact ⟨rfl, rfl⟩

/-- Pure per-argument entry validation witness for `.Validate (.Local loc) true`.
    For `noSafePtrs` arguments (`callee_ty.hasNoSafePtrs = true`), validation is completely
    automatic; for reference/pointer arguments, `D` provides the dereferenceability invariant. -/
def AstEntryDerefAll (pc : ProgCtx T)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (mfn : Function)
    (D : IProp GF) : List LocalName → SpecList (MrValue × Ty) → Prop
  | [], [] => True
  | loc :: locs, (v, arg_ty) :: args =>
    ∃ callee_ty : Ty,
      mfn.locals.get loc = some callee_ty ∧
      callee_ty.Wf T pc.env.prog ∧
      arg_ty = callee_ty ∧
      (callee_ty.hasNoSafePtrs = true ∨
        (D ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang v callee_ty).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})) ∧
      AstEntryDerefAll pc TermPost tid mfn D locs args
  | _, _ => False

omit [LLBCBaseGS GF] in
theorem AstEntryDerefAll_of_noSafePtrs {pc : ProgCtx T}
    {TermPost : TerminationInfo → IProp GF} {tid : ThreadId} {mfn : Function} {D : IProp GF} :
    ∀ {argLocs : List LocalName} {args : SpecList (MrValue × Ty)},
      args.length = argLocs.length →
      (∀ loc cval cty, (loc, (cval, cty)) ∈ argLocs.zip args →
        ∃ callee_ty, mfn.locals.get loc = some callee_ty ∧
          callee_ty.Wf T pc.env.prog ∧ cty = callee_ty ∧ callee_ty.hasNoSafePtrs = true) →
      AstEntryDerefAll pc TermPost tid mfn D argLocs args
  | [], [], _, _ => by simp [AstEntryDerefAll]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | loc :: locs, (v, ty) :: vs, hlen, hall => by
    rcases hall loc v ty (List.mem_cons_self ..) with ⟨cty, hloc, hwf, heq, hno⟩
    exact ⟨cty, hloc, hwf, heq, Or.inl hno, AstEntryDerefAll_of_noSafePtrs
      (by simpa using hlen) (fun l cv ct hm => hall l cv ct (List.mem_cons_of_mem _ hm))⟩

/-- Step through `argLocs.map (fun loc => .Validate (.Local loc) true)` at the start of `blk`,
    preserving `live_frame_args_pts` and `D` and advancing `next_stmt` by `argLocs.length`. -/
theorem lcfg_entryValidate_step (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (blk : BasicBlock) (mfn : Function) (D : IProp GF) :
    ∀ (argLocs : List LocalName)
      (argPtrs : List (ThinPointer (BasicProvenance Unit)))
      (args : List (MrValue × Ty))
      (pref tail : List Statement)
      (callers : SpecList (StackFrame (BasicMem T)))
      (fr : StackFrame (BasicMem T))
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      fr.func = mfn →
      blk.statements = pref ++ (argLocs.map (fun loc => .Validate (.Local loc) true) ++ tail) →
      mfn.blocks.get fr.next_block = some blk →
      fr.next_stmt = (pref.length : Int) →
      argPtrs.length = argLocs.length →
      args.length = argLocs.length →
      AstEntryDerefAll pc TermPost tid mfn D argLocs args →
      live_frame_args_pts T pc.env fr argLocs argPtrs args ∗ D ∗
      (live_frame_args_pts T pc.env { fr with next_stmt := ((pref.length + argLocs.length : Nat) : Int) }
          argLocs argPtrs args -∗
        D -∗
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers ++ [{ fr with next_stmt := ((pref.length + argLocs.length : Nat) : Int) }],
            state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  | [], [], [], pref, _, callers, fr, up, _, _, _, hns, _, _, _ => by
    have hfr_eq : ({ fr with next_stmt := ((pref.length + ([] : List LocalName).length : Nat) : Int) } :
        StackFrame (BasicMem T)) = fr := by
      rcases fr with ⟨a, b, c, d, e, f⟩; simp at hns ⊢; exact hns.symm
    simp only [hfr_eq]
    iintro ⟨Hargs, HD, Hcont⟩
    iapply Hcont $$ Hargs HD
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hlp, _, _ => by simp at hlp
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, hla, _ => by simp at hla
  | loc :: _, [], _, _, _, _, _, _, _, _, _, _, hlp, _, _ => by simp at hlp
  | loc :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, hla, _ => by simp at hla
  | loc :: ls, ptr :: ps, (v, arg_ty) :: vs, pref, tail, callers, fr, up,
      hfn, hsplit, hbb, hns, hlp, hla, hchain => by
    rcases hchain with ⟨callee_ty, hfty_m, hwf_cal, heq_ty, hderef, hchain_rest⟩
    subst heq_ty
    have hsplit' : blk.statements = pref ++ (.Validate (.Local loc) true ::
        (ls.map (fun l => .Validate (.Local l) true) ++ tail)) := by
      simpa using hsplit
    have hbb_fr : fr.func.blocks.get fr.next_block = some blk := by rw [hfn]; exact hbb
    have hne : (fr.next_stmt == blk.statements.len) = false := by
      rw [hns, hsplit']; exact specList_len_eq_false_of_cons rfl
    have hstmt_at : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) true) := by
      rw [hns, hsplit']; exact specList_indexAtM_of_cons pref (.Validate (.Local loc) true) _
    iintro ⟨Hargs, HD, Hcont⟩
    icases (live_frame_args_pts_cons_iff loc ls ptr ps (v, arg_ty) vs).mp $$ Hargs with ⟨Hhd, Htl⟩
    have hfty_fr : fr.func.locals.get loc = some arg_ty := by rw [hfn]; exact hfty_m
    unfold live_frame_arg_pts
    icases Hhd with ⟨%id, %sz, %al, %cty, %⟨hloc_fr, hfty_fr', hcompat, hprov, hpos, hal, hlay, hinb⟩, Htok, Hpts⟩
    have hcty_eq : cty = arg_ty := Option.some.inj (hfty_fr'.symm.trans hfty_fr)
    subst cty
    let fr1 : StackFrame (BasicMem T) := { fr with next_stmt := fr.next_stmt + 1 }
    have hns1 : fr1.next_stmt = ((pref ++ [Statement.Validate (.Local loc) true]).length : Int) := by
      dsimp only [fr1]; rw [hns]; simp [List.length_append]
    have hsplit'' : blk.statements = (pref ++ [Statement.Validate (.Local loc) true]) ++
        (ls.map (fun l => .Validate (.Local l) true) ++ tail) := by
      simpa [List.append_assoc] using hsplit'
    have hlp' : ps.length = ls.length := by simpa using hlp
    have hla' : vs.length = ls.length := by simpa using hla
    have hfin_eq : ((pref ++ [Statement.Validate (.Local loc) true]).length + ls.length : Nat) =
        pref.length + (loc :: ls).length := by
      simp [List.length_append]; omega
    iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.Validate (.Local loc) true) hbb_fr hne hstmt_at)
    inext
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    have hstep : live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty ∗ D ∗
        (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty -∗ D -∗
          ∃ callers1 fr1', ⌜self.stack = callers1 ++ [fr1'] ∧ self.state = .Enabled⌝ ∗
            LCfgWP κ γt γf TermPost tid F exits
              { self with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] }) ⊢@{IProp GF}
        LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.Validate (.Local loc) true)
          (fun th1 => iprop(∃ callers1 fr1', ⌜th1.stack = callers1 ++ [fr1'] ∧ th1.state = .Enabled⌝ ∗
            LCfgWP κ γt γf TermPost tid F exits
              { th1 with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] })) := by
      rcases hderef with hno | hd_wp
      · iapply (lstmt_validate_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          (F₁ := F) (F₂ := F) self (.Local loc) true)
        iintro ⟨Hp, HD', Hk⟩
        ihave Hloc := lplace_localName κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          callers fr up loc arg_ty ptr hfty_fr hloc_fr
        iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp HD' Hk] Hloc
        iintro %p %ty %⟨hp_eq, hty_eq⟩
        subst hp_eq hty_eq
        iexists v; isplitr; · ipureintro; exact ⟨hwf_cal, hwide, hno, ⟨callers, fr, rfl⟩⟩
        isplitl [Hp]; · iexact Hp
        iintro Hp'; iapply Hk $$ Hp' HD'
      · iapply (lstmt_validate_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          (F₁ := F) (F₂ := F) self (.Local loc) true)
        iintro ⟨Hp, HD', Hk⟩
        ihave Hloc := lplace_localName κ γt γf (threadWP pc.env TermPost) NoErrPost tid
          callers fr up loc arg_ty ptr hfty_fr hloc_fr
        iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp HD' Hk] Hloc
        iintro %p %ty %⟨hp_eq, hty_eq⟩
        subst hp_eq hty_eq
        iexists v, D; isplitr; · ipureintro; exact ⟨hwf_cal, hwide, ⟨callers, fr, rfl⟩, hd_wp⟩
        isplitl [Hp]; · iexact Hp
        isplitl [HD']; · iexact HD'
        iintro ⟨Hp', HD''⟩; iapply Hk $$ Hp' HD''
    iapply hstep
    isplitl [Hpts]; · iexact Hpts
    isplitl [HD]; · iexact HD
    iintro Hpts' HD'
    iexists callers, fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [self]
    have hfr1_fn : fr1.func = mfn := hfn
    have hfr1_blk : fr1.next_block = fr.next_block := rfl
    iapply (lcfg_entryValidate_step hwide κ γt γf TermPost tid exits blk mfn D
      ls ps vs (pref ++ [.Validate (.Local loc) true]) tail callers fr1 up
      hfr1_fn hsplit'' (by rw [hfr1_blk]; exact hbb) hns1 hlp' hla' hchain_rest)
    isplitl [Htl]
    · have hih := live_frame_args_pts_with_next_stmt (GF := GF) (env := pc.env) (fr := fr) (ns := fr1.next_stmt) ls ps vs
      iapply hih
      iexact Htl
    isplitl [HD']; · iexact HD'
    iintro Htl' HD''
    have hfr_fin_eq : ({ fr1 with next_stmt := ((pref ++ [Statement.Validate (.Local loc) true]).length + ls.length : Nat) } :
        StackFrame (BasicMem T)) =
        { fr with next_stmt := ((pref.length + (loc :: ls).length : Nat) : Int) } := by
      rcases fr with ⟨a, b, c, d, e, f⟩
      simp only [fr1, List.length_append, List.length_cons, List.length_nil]
      congr 1; omega
    rw [hfr_fin_eq]
    iapply Hcont $$ [Htok Hpts' Htl'] HD''
    iapply (live_frame_args_pts_cons_iff loc ls ptr ps (v, arg_ty) vs).mpr
    isplitl [Htok Hpts']
    · unfold live_frame_arg_pts
      iexists id, sz, al, arg_ty
      isplitr; · ipureintro; exact ⟨hloc_fr, hfty_fr, hcompat, hprov, hpos, hal, hlay, hinb⟩
      isplitl [Htok]; · iexact Htok
      iexact Hpts'
    · iexact Htl'

/-- Build `AstPos` at function entry after consuming `ctx.sb.argCount` entry `.Validate` statements. -/
theorem astPos_entry_after_validate {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (callee_fr : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit))
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (hfunc : callee_fr.func = ctx.mfn)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr)
    (hnb : callee_fr.next_block = ⟨mkName 0⟩)
    (hns : callee_fr.next_stmt = (ctx.mfn.args.length : Int))
    (hex : callee_fr.extra = ())
    (hlen : arg_ptrs.length = ctx.sb.argCount)
    (hperm : List.Perm callee_fr.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs))
    (hsorted : LLBC.IrisExt.specMapSorted callee_fr.locals) :
    Nonempty (AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := ci.up }
      (ctx.sb.body.statements ++ [])) := by
  obtain ⟨blk0, _, _, _, _, _, _, _, hargs_eq, _, _, _, _, _, _, _, _, _, _, hblk0, _, htake0, hstmts⟩ :=
    astFunLowered_extract ctx.hlower ctx.hsb
  obtain ⟨mbb0, hmbb0, hbi0⟩ := astFunInst_lookupBlock? ctx.hinst hblk0
  obtain ⟨stmtPrefix0, mTail0, hpref_eq0, hlist0, hsplit_bi0⟩ := astBlockInst_to_split hbi0
  have hlen_args : ctx.sb.argCount ≤ blk0.statements.length := by
    have htlen := congrArg List.length htake0
    simp only [List.length_take, List.length_map, hargs_eq, List.length_range] at htlen
    omega
  have hsplit_p0 : blk0.statements = blk0.statements.take ctx.sb.argCount ++ blk0.statements.drop ctx.sb.argCount :=
    (List.take_append_drop ctx.sb.argCount blk0.statements).symm
  have hlist_split := hsplit_p0 ▸ hlist0
  obtain ⟨mPref0, mSuff0, hsplit_m0, hpref_inst0, hsuff_inst0⟩ :=
    StmtListInst.split_append hlist_split
  have hpref0_raw := stmtListInst_entryValidate (htake0 ▸ hpref_inst0)
  have hpref0_eq : mPref0 = ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) := by
    rw [hpref0_raw, ctx.hinst.args_eq]; simp
  have hpref0_len : mPref0.length = ctx.mfn.args.length := by
    rw [hpref0_eq, ctx.hinst.args_eq]; simp
  have hns' : callee_fr.next_stmt = (mPref0.length : Int) := by rw [hpref0_len]; exact hns
  have hlocs_pf : ∀ l p, callee_fr.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    polyLocalMap_perm_in_pf_locals ctx.hlower ctx.hinst ctx.hsb hlen hperm
  exact ⟨{
    allowEmpty := true
    inCleanup := false
    canReturn := true
    expectedKind := .Regular
    disabledBrks := []
    curBb := 0
    stmtIdx := ctx.sb.argCount
    exits := PolyStructuredExits.empty
    pbb := blk0
    mbb := mbb0
    stmtPrefix := stmtPrefix0
    mTail := mTail0
    mPref := mPref0
    mSuff := mSuff0
    fr := callee_fr
    hpbb := hblk0
    hmbb := hmbb0
    hbi := hbi0
    hbi_split := hsplit_bi0
    hprefix_eq := hpref_eq0
    hlist_inst := hlist0
    hsplit := hsplit_m0
    hstmt_le := hlen_args
    hpref_inst := hpref_inst0
    hsuff_inst := hsuff_inst0
    hth_eq := rfl
    hfr_func := hfunc
    hfr_pop := hpop
    hfr_bb := hnb
    hfr_stmt := hns'
    hfr_extra := hex
    hfr_sorted := hsorted
    hlocals_pf := hlocs_pf
    hreg := rfl
    hret_none := rfl
    hnormal_blk := fun _ h => by cases h
    hlower := by simpa using hstmts }⟩

/-- Raw contextual function-entry bridge into `LAstWP` exposing the entry `MonoStmtsWP`
    `.Validate (.Local arg) true` prefix directly when custom ABI-cast validation is needed. -/
theorem lfn_wp_of_AstFun_raw_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (fr_entry : StackFrame (BasicMem T))
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)),
      fr_entry.func = ctx.mfn →
      fr_entry.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr →
      fr_entry.next_block = ⟨mkName 0⟩ →
      fr_entry.next_stmt = 0 →
      fr_entry.extra = () →
      arg_ptrs.length = ctx.sb.argCount →
      args.length = ctx.sb.argCount →
      List.Perm fr_entry.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) →
      LLBC.IrisExt.specMapSorted fr_entry.locals →
      ⊢@{IProp GF}
      P -∗
      spec.Pre ci.γt args -∗
      live_frame_ret_pts T pc.env fr_entry ret_ptr ci.callee_ret_ty -∗
      live_frame_args_pts T pc.env fr_entry ctx.mfn.args arg_ptrs args -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_entry], state := .Enabled, unwind_payloads := ci.up }
        (ctx.mfn.args.map (fun loc => .Validate (.Local loc) true))
        (fun th_body => iprop(∃ fr0 : StackFrame (BasicMem T),
          ∃ st0 : AstState T ctx ci ctx.sb.body.statements,
          ⌜th_body = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
            st0.th = th_body ∧ fr0.func = ctx.mfn ∧
            fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
            fr0.next_block = ⟨mkName 0⟩ ∧
            fr0.next_stmt = (ctx.mfn.args.length : Int) ∧
            fr0.extra = () ∧
            List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
            LLBC.IrisExt.specMapSorted fr0.locals⌝ ∗
          LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0))) :
    P ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  refine lfn_wp_of_LCfgWP_ctx ctx.κ TermPost ctx.mfn spec P ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro HP %hp Hpre Hret Hargs Hdst Hcont
  rcases hp with ⟨hst, hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  subst hst
  obtain ⟨blk0, _, hstart0, _, _, _, _, _, hargs_eq, _, _, _, _, _, _, _, _, _, _, hblk0, _, htake0, _⟩ :=
    astFunLowered_extract ctx.hlower ctx.hsb
  obtain ⟨mbb0, hmbb0, hbi0⟩ := astFunInst_lookupBlock? ctx.hinst hblk0
  obtain ⟨stmtPrefix0, mTail0, hpref_eq0, hlist0, hsplit_bi0⟩ := astBlockInst_to_split hbi0
  have hlen_args_mfn : ctx.mfn.args.length = ctx.sb.argCount := by
    rw [ctx.hinst.args_eq, hargs_eq]; simp
  have hargs_len_sb : args.length = ctx.sb.argCount := by rw [← hlen_args_mfn, hlen1]
  have hlen_ap_sb : arg_ptrs.length = ctx.sb.argCount := by rw [← hlen_args_mfn, hlen2, ← hlen1]
  have hsplit_p0 : blk0.statements = blk0.statements.take ctx.sb.argCount ++ blk0.statements.drop ctx.sb.argCount :=
    (List.take_append_drop ctx.sb.argCount blk0.statements).symm
  obtain ⟨mPref0, mSuff0, hsplit_m0, hpref_inst0, _⟩ :=
    StmtListInst.split_append (hsplit_p0 ▸ hlist0)
  have hpref0_raw := stmtListInst_entryValidate (htake0 ▸ hpref_inst0)
  have hpref0_eq : mPref0 = ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) := by
    rw [hpref0_raw, ctx.hinst.args_eq]; simp
  have hmbb0_split : mbb0.statements = [] ++ (ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) ++ (mSuff0 ++ mTail0)) := by
    rw [hpref_eq0, hsplit_m0, hpref0_eq]; simp [List.append_assoc]
  have hnb0 : callee_fr.next_block = ⟨mkName 0⟩ := by
    rw [hnb, ctx.hinst.start_eq, hstart0]
  have hmbb0_at : callee_fr.func.blocks.get callee_fr.next_block = some mbb0 := by
    rw [hfunc, hnb0]; exact hmbb0
  let ci : AstCallerInfo T ctx :=
    { γt, γf, tid, callers, caller_fr, nb, ub, caller_ret_ptr, up
      callee_ret_ty, entryMask := F, hret_ty := hrloc }
  let Cont : Thread (BasicMem T) → IProp GF := fun th_body =>
    iprop(∃ fr0 : StackFrame (BasicMem T),
      ∃ st0 : AstState T ctx ci ctx.sb.body.statements,
      ⌜th_body = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        st0.th = th_body ∧ fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.next_block = ⟨mkName 0⟩ ∧
        fr0.next_stmt = (ctx.mfn.args.length : Int) ∧
        fr0.extra = () ∧
        List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
        LLBC.IrisExt.specMapSorted fr0.locals⌝ ∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0)
  have hstk_assoc : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
    simp [List.append_assoc]
  rw [hstk_assoc]
  iapply (lcfg_monoStmtsPrefix_step ctx.κ γt γf TermPost tid _ mbb0 Cont
    (ctx.mfn.args.map (fun loc => .Validate (.Local loc) true)) [] (mSuff0 ++ mTail0)
    (callers ++ [caller_fr]) callee_fr up hmbb0_split hmbb0_at hns)
  · intro callers' fr' up' hfn' hnb' hns'
    iintro ⟨%fr0, %st0, %⟨hth_eq, hst0_th, _⟩, Hlast⟩
    rw [← hst0_th]
    unfold LAstWP
    rcases st0.pos with ⟨tail0, ⟨pos0⟩⟩
    iapply Hlast $$ %iprop(True) %tail0 %pos0 %(fun _ _ => iprop(False)) [] [] []
    · itrivial
    · imodintro; unfold AstExitsMatch
      isplitl []; · iintro %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
      isplitl []; · iintro %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
      isplitl []; · iintro %_ %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
      · iintro %_ %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
    · iintro %th' %pos' _ _ Hfalse; iexfalso; iexact Hfalse
  · iapply (hbody ci callee_fr ret_ptr arg_ptrs args hfunc hpop hnb0 hns hex hlen_ap_sb hargs_len_sb hperm hsort)
      $$ HP Hpre Hret Hargs [Hdst Hcont]
    unfold AstRetToken
    isplitl [Hdst]; · iexact Hdst
    iintro %rv %cth %hjmp Hp Hpool Hpts
    iapply Hcont $$ [] Hp Hpool Hpts
    ipureintro; exact hjmp

/-- Primary contextual function-entry bridge into `LAstWP` (consuming all entry
    `.Validate (.Local arg) true` statements automatically via `AstEntryDerefAll`). -/
theorem lfn_wp_of_AstFun_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)),
      arg_ptrs.length = ctx.sb.argCount →
      args.length = ctx.sb.argCount →
      ⊢@{IProp GF} P -∗
        spec.Pre ci.γt args -∗
        ∃ D : IProp GF,
          ⌜AstEntryDerefAll pc TermPost ci.tid ctx.mfn D ctx.mfn.args args⌝ ∗
          D ∗
          (∀ (fr0 : StackFrame (BasicMem T))
             (st0 : AstState T ctx ci ctx.sb.body.statements),
            ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
              fr0.func = ctx.mfn ∧
              fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
              fr0.extra = () ∧
              List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
              LLBC.IrisExt.specMapSorted fr0.locals ∧
              (∀ l p, fr0.locals.get l = some p →
                ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
            live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
            live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
            AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
            D -∗
            LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0)) :
    P ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  refine lfn_wp_of_LCfgWP_ctx ctx.κ TermPost ctx.mfn spec P ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro HP %hp Hpre Hret Hargs Hdst Hcont
  rcases hp with ⟨hst, hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  subst hst
  obtain ⟨blk0, _, hstart0, _, _, _, _, _, hargs_eq, _, _, _, _, _, _, _, _, _, _, hblk0, _, htake0, _⟩ :=
    astFunLowered_extract ctx.hlower ctx.hsb
  obtain ⟨mbb0, hmbb0, hbi0⟩ := astFunInst_lookupBlock? ctx.hinst hblk0
  obtain ⟨stmtPrefix0, mTail0, hpref_eq0, hlist0, hsplit_bi0⟩ := astBlockInst_to_split hbi0
  have hlen_args_mfn : ctx.mfn.args.length = ctx.sb.argCount := by
    rw [ctx.hinst.args_eq, hargs_eq]; simp
  have hlen_args1 : args.length = ctx.mfn.args.length := hlen1.symm
  have hlen_ap1 : arg_ptrs.length = ctx.mfn.args.length := by rw [hlen2, ← hlen1]
  have hargs_len_sb : args.length = ctx.sb.argCount := by rw [← hlen_args_mfn, hlen_args1]
  have hlen_ap_sb : arg_ptrs.length = ctx.sb.argCount := by rw [← hlen_args_mfn, hlen_ap1]
  have hsplit_p0 : blk0.statements = blk0.statements.take ctx.sb.argCount ++ blk0.statements.drop ctx.sb.argCount :=
    (List.take_append_drop ctx.sb.argCount blk0.statements).symm
  obtain ⟨mPref0, mSuff0, hsplit_m0, hpref_inst0, _⟩ :=
    StmtListInst.split_append (hsplit_p0 ▸ hlist0)
  have hpref0_raw := stmtListInst_entryValidate (htake0 ▸ hpref_inst0)
  have hpref0_eq : mPref0 = ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) := by
    rw [hpref0_raw, ctx.hinst.args_eq]; simp
  have hmbb0_split : mbb0.statements = [] ++ (ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) ++ (mSuff0 ++ mTail0)) := by
    rw [hpref_eq0, hsplit_m0, hpref0_eq]; simp [List.append_assoc]
  have hnb0 : callee_fr.next_block = ⟨mkName 0⟩ := by
    rw [hnb, ctx.hinst.start_eq, hstart0]
  have hmbb0_at : ctx.mfn.blocks.get callee_fr.next_block = some mbb0 := by
    rw [hnb0]; exact hmbb0
  let ci : AstCallerInfo T ctx :=
    { γt, γf, tid, callers, caller_fr, nb, ub, caller_ret_ptr, up
      callee_ret_ty, entryMask := F, hret_ty := hrloc }
  ihave Hbody := hbody ci ret_ptr arg_ptrs args hlen_ap_sb hargs_len_sb $$ HP Hpre
  icases Hbody with ⟨%D, %hchain, HD, Hrun⟩
  have hstk_assoc : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
    simp [List.append_assoc]
  rw [hstk_assoc]
  iapply (lcfg_entryValidate_step ctx.hwide ctx.κ γt γf TermPost tid _ mbb0 ctx.mfn D
    ctx.mfn.args arg_ptrs args [] (mSuff0 ++ mTail0) (callers ++ [caller_fr]) callee_fr up
    hfunc hmbb0_split hmbb0_at hns hlen_ap1 hlen_args1 hchain)
  isplitl [Hargs]; · iexact Hargs
  isplitl [HD]; · iexact HD
  iintro Hargs' HD'
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_stmt := ((0 + ctx.mfn.args.length : Nat) : Int) }
  have hpos0 := astPos_entry_after_validate ctx ci fr0 ret_ptr arg_ptrs
    hfunc hpop hnb0 (by dsimp [fr0]; omega) hex hlen_ap_sb hperm hsort
  let st0 : AstState T ctx ci ctx.sb.body.statements :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := up }, ⟨[], hpos0⟩⟩
  have hlocs_pf : ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    polyLocalMap_perm_in_pf_locals ctx.hlower ctx.hinst ctx.hsb hlen_ap_sb hperm
  ihave Hlast := Hrun $$ %fr0 %st0 [] [Hret] Hargs' [Hdst Hcont] HD'
  · ipureintro; exact ⟨rfl, hfunc, hpop, hex, hperm, hsort, hlocs_pf⟩
  · unfold live_frame_ret_pts; dsimp only [fr0, ci]; iexact Hret
  · unfold AstRetToken
    isplitl [Hdst]; · iexact Hdst
    iintro %rv %cth %hjmp Hp Hpool Hpts
    iapply Hcont $$ [] Hp Hpool Hpts
    ipureintro; exact hjmp
  · unfold LAstWP
    let empTail : List MiniRust.LLBC.Statement := []
    iapply Hlast $$ %iprop(True) %empTail %(Classical.choice hpos0) %(fun _ _ => iprop(False)) [] [] []
    · itrivial
    · imodintro; unfold AstExitsMatch
      isplitl []; · iintro %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
      isplitl []; · iintro %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
      isplitl []; · iintro %_ %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
      · iintro %_ %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
    · iintro %th' %pos' _ _ Hfalse
      iexfalso; iexact Hfalse

/-- Non-contextual function-entry bridge into `LAstWP`. -/
theorem lfn_wp_of_AstFun {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)),
      arg_ptrs.length = ctx.sb.argCount →
      args.length = ctx.sb.argCount →
      ⊢@{IProp GF} spec.Pre ci.γt args -∗
        ∃ D : IProp GF,
          ⌜AstEntryDerefAll pc TermPost ci.tid ctx.mfn D ctx.mfn.args args⌝ ∗
          D ∗
          (∀ (fr0 : StackFrame (BasicMem T))
             (st0 : AstState T ctx ci ctx.sb.body.statements),
            ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
              fr0.func = ctx.mfn ∧
              fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
              fr0.extra = () ∧
              List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
              LLBC.IrisExt.specMapSorted fr0.locals ∧
              (∀ l p, fr0.locals.get l = some p →
                ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
            live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
            live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
            AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
            D -∗
            LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0)) :
    ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_ctx ctx TermPost spec iprop(True))
  · intro ci rp ap args h1 h2
    iintro _ Hpre
    iapply (hbody ci rp ap args h1 h2) $$ Hpre
  · itrivial

/-- Contextual zero-argument (`ctx.sb.argCount = 0`, e.g. `main()`) function entry bridge into `LAstWP`. -/
theorem lfn_wp_of_AstFun_0arg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (h0 : ctx.sb.argCount = 0)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (fr0 : StackFrame (BasicMem T))
      (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧
        fr0.locals.entries = [(ctx.mfn.ret, ret_ptr)] ∧
        LLBC.IrisExt.specMapSorted fr0.locals⌝ -∗
      P -∗
      spec.Pre ci.γt [] -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  refine lfn_wp_of_AstFun_ctx ctx TermPost spec P ?_
  intro ci ret_ptr arg_ptrs args hap hargs
  rw [h0] at hap hargs
  rcases List.length_eq_zero_iff.mp hap with rfl
  rcases List.length_eq_zero_iff.mp hargs with rfl
  obtain ⟨_, _, _, _, _, _, _, _, hargs_eq, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
  have hmfn_args : ctx.mfn.args = [] := by rw [ctx.hinst.args_eq, hargs_eq, h0]; simp
  iintro HP Hpre
  iexists iprop(True)
  isplitr; · ipureintro; rw [hmfn_args]; simp [AstEntryDerefAll]
  isplitl []; · itrivial
  iintro %fr0 %st0 %hp Hret _ Htok _
  have hent : fr0.locals.entries = [(ctx.mfn.ret, ret_ptr)] := by
    have hperm := hp.2.2.2.2.1
    rw [hmfn_args] at hperm
    exact List.perm_singleton.mp hperm
  iapply (hbody ci ret_ptr fr0 st0) $$ [] HP Hpre Hret Htok
  ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hent, hp.2.2.2.2.2.1⟩

/-- Non-contextual zero-argument (`ctx.sb.argCount = 0`) function entry bridge into `LAstWP`. -/
theorem lfn_wp_of_AstFun_0arg {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (h0 : ctx.sb.argCount = 0)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (fr0 : StackFrame (BasicMem T))
      (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧
        fr0.locals.entries = [(ctx.mfn.ret, ret_ptr)] ∧
        LLBC.IrisExt.specMapSorted fr0.locals⌝ -∗
      spec.Pre ci.γt [] -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_0arg_ctx ctx h0 TermPost spec iprop(True))
  · intro ci rp fr0 st0; iintro %hp _ Hpre Hret Htok
    iapply (hbody ci rp fr0 st0) $$ [] Hpre Hret Htok
    ipureintro; exact hp
  · itrivial

/-- Contextual `noSafePtrs` N-argument entry bridge into `LAstWP`: automatically consumes all
    entry `.Validate (.Local arg) true` statements with zero deref obligations when every
    argument local has `hasNoSafePtrs = true` and `Wf`. -/
theorem lfn_wp_of_AstFun_noSafePtrs_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hargs_noSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      aty.Wf T pc.env.prog ∧ aty.hasNoSafePtrs = true)
    (hpre_tys : ∀ γt args, spec.Pre γt args ⊢@{IProp GF}
      spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, (cval, cty)) ∈ ctx.mfn.args.zip args →
        ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty))
      (fr0 : StackFrame (BasicMem T))
      (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧
        arg_ptrs.length = ctx.sb.argCount ∧
        args.length = ctx.sb.argCount ∧
        List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
        LLBC.IrisExt.specMapSorted fr0.locals ∧
        (∀ l p, fr0.locals.get l = some p →
          ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
      P -∗
      spec.Pre ci.γt args -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  refine lfn_wp_of_AstFun_ctx ctx TermPost spec P ?_
  intro ci ret_ptr arg_ptrs args hap hargs
  iintro HP Hpre
  icases hpre_tys ci.γt args $$ Hpre with ⟨Hpre', %htys⟩
  obtain ⟨_, _, _, _, _, _, _, _, hargs_eq, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
  have hlen_mfn : args.length = ctx.mfn.args.length := by rw [hargs, ctx.hinst.args_eq, hargs_eq]; simp
  have hchain : AstEntryDerefAll pc TermPost ci.tid ctx.mfn iprop(True) ctx.mfn.args args := by
    refine AstEntryDerefAll_of_noSafePtrs hlen_mfn ?_
    intro loc cval cty hmem
    have hloc_m : loc ∈ ctx.mfn.args := (List.of_mem_zip hmem).1
    have hloc_ty := htys loc cval cty hmem
    rcases hargs_noSafe loc cty hloc_m hloc_ty with ⟨hwf, hno⟩
    exact ⟨cty, hloc_ty, hwf, rfl, hno⟩
  iexists iprop(True)
  isplitr; · ipureintro; exact hchain
  isplitl []; · itrivial
  iintro %fr0 %st0 %hp Hret Hargs Htok _
  iapply (hbody ci ret_ptr arg_ptrs args fr0 st0) $$ [] HP Hpre' Hret Hargs Htok
  ipureintro
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hap, hargs, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

/-- Non-contextual `noSafePtrs` N-argument entry bridge into `LAstWP`. -/
theorem lfn_wp_of_AstFun_noSafePtrs {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hargs_noSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      aty.Wf T pc.env.prog ∧ aty.hasNoSafePtrs = true)
    (hpre_tys : ∀ γt args, spec.Pre γt args ⊢@{IProp GF}
      spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, (cval, cty)) ∈ ctx.mfn.args.zip args →
        ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty))
      (fr0 : StackFrame (BasicMem T))
      (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧
        arg_ptrs.length = ctx.sb.argCount ∧
        args.length = ctx.sb.argCount ∧
        List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
        LLBC.IrisExt.specMapSorted fr0.locals ∧
        (∀ l p, fr0.locals.get l = some p →
          ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
      spec.Pre ci.γt args -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_noSafePtrs_ctx ctx TermPost spec iprop(True) hargs_noSafe hpre_tys)
  · intro ci rp ap args fr0 st0; iintro %hp _ Hpre Hret Hargs Htok
    iapply (hbody ci rp ap args fr0 st0) $$ [] Hpre Hret Hargs Htok
    ipureintro; exact hp
  · itrivial

/-! ### Entry `LLBCFrame` (`locOwn`) Registration Bridges (`_0.._argCount`) -/

section AstEntryRegistration

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Prove `id₁ ≠ id₂` from disjoint full ownership of two stack slots
    (`stackSlotTok ∗ live_place_pts_uninit (.own 1)`), preserving both slots intact. -/
theorem stackSlotTok_live_place_pts_uninit_ne (env : GlobalEnv (BasicMem T))
    {id₁ id₂ : AllocId} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {p₁ p₂ : ThinPointer (BasicProvenance Unit)} {ty₁ ty₂ : Ty}
    (hprov₁ : p₁.provenance = some (id₁, ())) (hlay₁ : ty₁.layout? T = some (.Sized sz₁ al₁))
    (hprov₂ : p₂.provenance = some (id₂, ())) (hlay₂ : ty₂.layout? T = some (.Sized sz₂ al₂)) :
    ⊢@{IProp GF}
      stackSlotTok T id₁ .Stack p₁.addr sz₁ al₁ ∗
        live_place_pts_uninit T env { ptr := p₁.widen none, aligned := true } (.own 1) ty₁ -∗
      stackSlotTok T id₂ .Stack p₂.addr sz₂ al₂ ∗
        live_place_pts_uninit T env { ptr := p₂.widen none, aligned := true } (.own 1) ty₂ -∗
      (stackSlotTok T id₁ .Stack p₁.addr sz₁ al₁ ∗
        live_place_pts_uninit T env { ptr := p₁.widen none, aligned := true } (.own 1) ty₁) ∗
      (stackSlotTok T id₂ .Stack p₂.addr sz₂ al₂ ∗
        live_place_pts_uninit T env { ptr := p₂.widen none, aligned := true } (.own 1) ty₂) ∗
      ⌜id₁ ≠ id₂⌝ := by
  iintro ⟨Htok₁, Hun₁⟩ ⟨Htok₂, Hun₂⟩
  by_cases hid : id₁ = id₂
  · subst hid
    have hp₁ : ({ ptr := p₁.widen none, aligned := true } : MrPlace) =
        ⟨⟨⟨p₁.addr, some (id₁, ())⟩, .none⟩, true⟩ := by
      cases p₁; simp only [ThinPointer.widen] at *; rw [hprov₁]
    have hp₂ : ({ ptr := p₂.widen none, aligned := true } : MrPlace) =
        ⟨⟨⟨p₂.addr, some (id₁, ())⟩, .none⟩, true⟩ := by
      cases p₂; simp only [ThinPointer.widen] at *; rw [hprov₂]
    icases live_place_pts_uninit_to_whole_alloc env id₁ .Stack p₁.addr sz₁ al₁ ty₁ hlay₁
      $$ [Htok₁ Hun₁] with ⟨%bs₁, _, #Hinfo₁, Hal₁, _⟩
    · rw [← hp₁]; iframe Htok₁ Hun₁
    icases live_place_pts_uninit_to_whole_alloc env id₁ .Stack p₂.addr sz₂ al₂ ty₂ hlay₂
      $$ [Htok₂ Hun₂] with ⟨%bs₂, _, #Hinfo₂, Hal₂, _⟩
    · rw [← hp₂]; iframe Htok₂ Hun₂
    icases alloc_info_agree (T := T) id₁ .Stack .Stack p₁.addr p₂.addr sz₁ sz₂ al₁ al₂ $$ Hinfo₁ Hinfo₂
      with ⟨_, %hba, %hsz, %hal⟩
    subst hsz
    icombine Hal₁ Hal₂ gives %hv
    iexfalso; ipureintro
    exact (by decide : ¬ ((1 : Rat) < 1)) (DFrac.valid_own_op hv)
  · isplitl [Htok₁ Hun₁]; · iframe Htok₁ Hun₁
    isplitl [Htok₂ Hun₂]; · iframe Htok₂ Hun₂
    ipureintro; exact hid

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Prove `id₁ ≠ id₂` between an uninitialized stack slot and an initialized stack slot,
    preserving both slots intact. -/
theorem stackSlotTok_live_place_pts_uninit_pts_ne (env : GlobalEnv (BasicMem T))
    {id₁ id₂ : AllocId} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {p₁ p₂ : ThinPointer (BasicProvenance Unit)} {ty₁ ty₂ : Ty} {v₂ : MrValue}
    (hprov₁ : p₁.provenance = some (id₁, ())) (hlay₁ : ty₁.layout? T = some (.Sized sz₁ al₁))
    (hprov₂ : p₂.provenance = some (id₂, ())) (hlay₂ : ty₂.layout? T = some (.Sized sz₂ al₂)) :
    ⊢@{IProp GF}
      stackSlotTok T id₁ .Stack p₁.addr sz₁ al₁ ∗
        live_place_pts_uninit T env { ptr := p₁.widen none, aligned := true } (.own 1) ty₁ -∗
      stackSlotTok T id₂ .Stack p₂.addr sz₂ al₂ ∗
        live_place_pts T env { ptr := p₂.widen none, aligned := true } (.own 1) v₂ ty₂ -∗
      (stackSlotTok T id₁ .Stack p₁.addr sz₁ al₁ ∗
        live_place_pts_uninit T env { ptr := p₁.widen none, aligned := true } (.own 1) ty₁) ∗
      (stackSlotTok T id₂ .Stack p₂.addr sz₂ al₂ ∗
        live_place_pts T env { ptr := p₂.widen none, aligned := true } (.own 1) v₂ ty₂) ∗
      ⌜id₁ ≠ id₂⌝ := by
  iintro ⟨Htok₁, Hun₁⟩ ⟨Htok₂, Hpts₂⟩
  by_cases hid : id₁ = id₂
  · subst hid
    ihave Hun₂ := live_place_pts_to_uninit env { ptr := p₂.widen none, aligned := true } (.own 1) v₂ ty₂ $$ Hpts₂
    icases stackSlotTok_live_place_pts_uninit_ne env hprov₁ hlay₁ hprov₂ hlay₂
      $$ [Htok₁ Hun₁] [Htok₂ Hun₂] with ⟨_, _, %hne⟩
    · iframe Htok₁ Hun₁
    · iframe Htok₂ Hun₂
    iexfalso; ipureintro; exact hne rfl
  · isplitl [Htok₁ Hun₁]; · iframe Htok₁ Hun₁
    isplitl [Htok₂ Hpts₂]; · iframe Htok₂ Hpts₂
    ipureintro; exact hid

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Prove `id₁ ≠ id₂` between two initialized stack slots, preserving both slots intact. -/
theorem stackSlotTok_live_place_pts_ne (env : GlobalEnv (BasicMem T))
    {id₁ id₂ : AllocId} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {p₁ p₂ : ThinPointer (BasicProvenance Unit)} {ty₁ ty₂ : Ty} {v₁ v₂ : MrValue}
    (hprov₁ : p₁.provenance = some (id₁, ())) (hlay₁ : ty₁.layout? T = some (.Sized sz₁ al₁))
    (hprov₂ : p₂.provenance = some (id₂, ())) (hlay₂ : ty₂.layout? T = some (.Sized sz₂ al₂)) :
    ⊢@{IProp GF}
      stackSlotTok T id₁ .Stack p₁.addr sz₁ al₁ ∗
        live_place_pts T env { ptr := p₁.widen none, aligned := true } (.own 1) v₁ ty₁ -∗
      stackSlotTok T id₂ .Stack p₂.addr sz₂ al₂ ∗
        live_place_pts T env { ptr := p₂.widen none, aligned := true } (.own 1) v₂ ty₂ -∗
      (stackSlotTok T id₁ .Stack p₁.addr sz₁ al₁ ∗
        live_place_pts T env { ptr := p₁.widen none, aligned := true } (.own 1) v₁ ty₁) ∗
      (stackSlotTok T id₂ .Stack p₂.addr sz₂ al₂ ∗
        live_place_pts T env { ptr := p₂.widen none, aligned := true } (.own 1) v₂ ty₂) ∗
      ⌜id₁ ≠ id₂⌝ := by
  iintro ⟨Htok₁, Hpts₁⟩ ⟨Htok₂, Hpts₂⟩
  by_cases hid : id₁ = id₂
  · subst hid
    ihave Hun₁ := live_place_pts_to_uninit env { ptr := p₁.widen none, aligned := true } (.own 1) v₁ ty₁ $$ Hpts₁
    ihave Hun₂ := live_place_pts_to_uninit env { ptr := p₂.widen none, aligned := true } (.own 1) v₂ ty₂ $$ Hpts₂
    icases stackSlotTok_live_place_pts_uninit_ne env hprov₁ hlay₁ hprov₂ hlay₂
      $$ [Htok₁ Hun₁] [Htok₂ Hun₂] with ⟨_, _, %hne⟩
    · iframe Htok₁ Hun₁
    · iframe Htok₂ Hun₂
    iexfalso; ipureintro; exact hne rfl
  · isplitl [Htok₁ Hpts₁]; · iframe Htok₁ Hpts₁
    isplitl [Htok₂ Hpts₂]; · iframe Htok₂ Hpts₂
    ipureintro; exact hid

/-- Open unpacked `LLBCFrame` state before sealing `∃ Ω`, allowing selective registration of
    `_0` and `_1.._argCount` into `locOwn ci.γf (.alloc id)` at function entry. -/
noncomputable def AstEntryFrame {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (Ω : RtLocMap GhostSlotVal) : IProp GF :=
  iprop(frameMapAuth (GF := GF) ci.γf Ω ∗ ownFrameCells ctx.κ ci.γt Ω)

theorem astEntry_get?_empty (loc : RtLoc) :
    Iris.Std.get? (∅ : RtLocMap GhostSlotVal) loc = none :=
  Iris.Std.LawfulPartialMap.get?_empty (k := loc)

theorem astEntry_get?_insert_ne (Ω : RtLocMap GhostSlotVal) {loc₁ loc₂ : RtLoc}
    {val : GhostSlotVal} (hne : loc₁ ≠ loc₂) :
    Iris.Std.get? (Iris.Std.insert Ω loc₁ val) loc₂ = Iris.Std.get? Ω loc₂ :=
  Iris.Std.LawfulPartialMap.get?_insert_ne hne

/-- Register any fresh stack slot `.alloc id` (`hnone : Iris.Std.get? Ω (.alloc id) = none`) into
    `AstEntryFrame ctx ci Ω`, returning `AstEntryFrame` at the updated map plus `locOwn ci.γf (.alloc id) pty v`. -/
theorem astEntry_insert_stack_slot {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (Ω : RtLocMap GhostSlotVal) {id : AllocId} {ba : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy} {v : LLBCVal}
    (hnone : Iris.Std.get? Ω (.alloc id) = none)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    AstEntryFrame ctx ci Ω -∗
      stackSlotTok T id .Stack ba sz al -∗
      ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
        AstEntryFrame ctx ci (Iris.Std.insert Ω (.alloc id) ⟨pty, v⟩) ∗
        locOwn (GF := GF) ci.γf (.alloc id) pty v := by
  unfold AstEntryFrame locOwn
  iintro ⟨Hauth, Hcells⟩ Htok Hval
  imod frameMap_insert (.alloc id) ⟨pty, v⟩ hnone $$ Hauth with ⟨Hauth', Hfrag⟩
  imodintro
  isplitl [Hauth' Hcells Htok Hval]
  · iframe Hauth'
    iapply (ownFrameCells_insert ctx.κ ci.γt hnone).mpr
    isplitr [Hcells]
    · unfold locCells
      iexists ba, sz, al, rty
      isplitr; · ipureintro; exact ⟨hres, hlay⟩
      iframe Htok Hval
    · iexact Hcells
  · iexact Hfrag

/-- Register the uninitialized return local `_0` from `live_frame_ret_pts` into
    `AstEntryFrame ctx ci Ω` as `.bot`, given `hnone : Iris.Std.get? Ω (.alloc id) = none`. -/
theorem astEntry_insert_ret_bot {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (Ω : RtLocMap GhostSlotVal) (fr0 : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit))
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hrty : rty.ty = ci.callee_ret_ty) :
    AstEntryFrame ctx ci Ω -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      (∃ (id : AllocId) (sz : Size) (al : Align),
        ⌜fr0.locals.get fr0.func.ret = some ret_ptr ∧
          ret_ptr.provenance = some (id, ()) ∧
          0 < ret_ptr.addr ∧ al.isAligned ret_ptr.addr = true ∧
          ci.callee_ret_ty.layout? T = some (.Sized sz al) ∧
          SpecInt.inBounds (ret_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        (⌜Iris.Std.get? Ω (.alloc id) = none⌝ -∗
          |==> (AstEntryFrame ctx ci (Iris.Std.insert Ω (.alloc id) ⟨pty, .bot⟩) ∗
            locOwn (GF := GF) ci.γf (.alloc id) pty .bot))) := by
  obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? ctx.κ hres
  unfold live_frame_ret_pts
  iintro Hef ⟨%id, %sz, %al, %hp, Htok, Huninit⟩
  have hlay : rty.ty.layout? T = some (.Sized sz al) := by rw [hrty]; exact hp.2.2.2.2.1
  iexists id, sz, al
  isplitr; · ipureintro; exact hp
  iintro %hnone
  iapply (astEntry_insert_stack_slot ctx ci Ω hnone hres hlay (v := .bot)) $$ Hef Htok
  rw [ownValPlace_bot ctx.κ hres hgp ci.γt (stackPlace id ret_ptr.addr), hrty]
  have hp_eq : stackPlace id ret_ptr.addr = { ptr := ret_ptr.widen none, aligned := true } := by
    rcases ret_ptr with ⟨raddr, rprov⟩
    simp only [stackPlace, ThinPointer.widen] at hp ⊢
    rw [hp.2.1]
  rw [hp_eq]
  iexact Huninit

private theorem cfg_region_wp_entryValidate_step (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf_tmp : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (blk : BasicBlock) (mfn : Function) (D : IProp GF) :
    ∀ (locs : List LocalName) (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (pref tail : List Statement)
      (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      fr.func = mfn →
      blk.statements = pref ++ (locs.map (fun loc => .Validate (.Local loc) true) ++ tail) →
      mfn.blocks.get fr.next_block = some blk →
      fr.next_stmt = (pref.length : Int) →
      arg_ptrs.length = locs.length →
      args.length = locs.length →
      AstEntryDerefAll pc TermPost tid mfn D locs args →
      LLBCFrame κ γt γf_tmp ∗
      NaPool γt F ∗
      live_frame_args_pts T pc.env fr locs arg_ptrs args ∗
      D ∗
      (live_frame_args_pts T pc.env { fr with next_stmt := ((pref.length + locs.length : Nat) : Int) }
          locs arg_ptrs args -∗
        NaPool γt F -∗
        D -∗
        cfg_region_wp pc.env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := ((pref.length + locs.length : Nat) : Int) }],
            state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      cfg_region_wp pc.env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  | [], [], [], pref, tail, callers, fr, up, _, _, _, hns, _, _, _ => by
    have hfr_eq : ({ fr with next_stmt := ((pref.length + ([] : List LocalName).length : Nat) : Int) } :
        StackFrame (BasicMem T)) = fr := by
      rcases fr with ⟨a, b, c, d, e, f⟩; simp at hns ⊢; exact hns.symm
    simp only [hfr_eq]
    iintro ⟨_Hframe, Hpool, Hargs, HD, Hcont⟩
    iapply Hcont $$ Hargs Hpool HD
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hlp, _, _ => by simp at hlp
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, hla, _ => by simp at hla
  | loc :: _, [], _, _, _, _, _, _, _, _, _, _, hlp, _, _ => by simp at hlp
  | loc :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, hla, _ => by simp at hla
  | loc :: ls, ptr :: ps, (v, arg_ty) :: vs, pref, tail, callers, fr, up,
      hfn, hsplit, hbb, hns, hlp, hla, hchain => by
    rcases hchain with ⟨callee_ty, hfty_m, hwf_cal, heq_ty, hderef, hchain_rest⟩
    subst heq_ty
    have hsplit' : blk.statements = pref ++ (.Validate (.Local loc) true ::
        (ls.map (fun l => .Validate (.Local l) true) ++ tail)) := by
      simpa using hsplit
    have hbb_fr : fr.func.blocks.get fr.next_block = some blk := by rw [hfn]; exact hbb
    have hne : (fr.next_stmt == blk.statements.len) = false := by
      rw [hns, hsplit']; exact specList_len_eq_false_of_cons rfl
    have hstmt_at : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) true) := by
      rw [hns, hsplit']; exact specList_indexAtM_of_cons pref (.Validate (.Local loc) true) _
    iintro ⟨Hframe, Hpool, Hargs, HD, Hcont⟩
    icases (live_frame_args_pts_cons_iff loc ls ptr ps (v, arg_ty) vs).mp $$ Hargs with ⟨Hhd, Htl⟩
    have hfty_fr : fr.func.locals.get loc = some arg_ty := by rw [hfn]; exact hfty_m
    unfold live_frame_arg_pts
    icases Hhd with ⟨%id, %sz, %al, %cty, %⟨hloc_fr, hfty_fr', hcompat, hprov, hpos, hal, hlay, hinb⟩, Htok, Hpts⟩
    have hcty_eq : cty = arg_ty := Option.some.inj (hfty_fr'.symm.trans hfty_fr)
    subst cty
    let fr1 : StackFrame (BasicMem T) := { fr with next_stmt := fr.next_stmt + 1 }
    have hns1 : fr1.next_stmt = ((pref ++ [Statement.Validate (.Local loc) true]).length : Int) := by
      dsimp only [fr1]; rw [hns]; simp [List.length_append]
    have hsplit'' : blk.statements = (pref ++ [Statement.Validate (.Local loc) true]) ++
        (ls.map (fun l => .Validate (.Local l) true) ++ tail) := by
      simpa [List.append_assoc] using hsplit'
    have hlp' : ps.length = ls.length := by simpa using hlp
    have hla' : vs.length = ls.length := by simpa using hla
    have hfin_eq : ((pref ++ [Statement.Validate (.Local loc) true]).length + ls.length : Nat) =
        pref.length + (loc :: ls).length := by
      simp [List.length_append]; omega
    iapply (cfg_region_wp_stmt_wp pc.env TermPost tid exits callers fr up blk
      (.Validate (.Local loc) true) hbb_fr hne hstmt_at)
    inext
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    have hstep : live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty ∗ D ∗
        (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty -∗ D -∗
          ∃ callers1 fr1', ⌜self.stack = callers1 ++ [fr1'] ∧ self.state = .Enabled⌝ ∗
            (LLBCFrame κ γt γf_tmp -∗ NaPool γt F -∗
              cfg_region_wp pc.env TermPost tid exits
                { self with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] })) ⊢@{IProp GF}
        LStmtWP κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.Validate (.Local loc) true)
          (fun th1 => iprop(∃ callers1 fr1', ⌜th1.stack = callers1 ++ [fr1'] ∧ th1.state = .Enabled⌝ ∗
            (LLBCFrame κ γt γf_tmp -∗ NaPool γt F -∗
              cfg_region_wp pc.env TermPost tid exits
                { th1 with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] }))) := by
      rcases hderef with hno | hd_wp
      · iapply (lstmt_validate_noSafePtrs_live κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid
          (F₁ := F) (F₂ := F) self (.Local loc) true)
        iintro ⟨Hp, HD', Hk⟩
        ihave Hloc := lplace_localName κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid
          callers fr up loc arg_ty ptr hfty_fr hloc_fr
        iapply (LPlaceWP_wand κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp HD' Hk] Hloc
        iintro %p %ty %⟨hp_eq, hty_eq⟩
        subst hp_eq hty_eq
        iexists v; isplitr; · ipureintro; exact ⟨hwf_cal, hwide, hno, ⟨callers, fr, rfl⟩⟩
        isplitl [Hp]; · iexact Hp
        iintro Hp'; iapply Hk $$ Hp' HD'
      · iapply (lstmt_validate_live κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid
          (F₁ := F) (F₂ := F) self (.Local loc) true)
        iintro ⟨Hp, HD', Hk⟩
        ihave Hloc := lplace_localName κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid
          callers fr up loc arg_ty ptr hfty_fr hloc_fr
        iapply (LPlaceWP_wand κ γt γf_tmp (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp HD' Hk] Hloc
        iintro %p %ty %⟨hp_eq, hty_eq⟩
        subst hp_eq hty_eq
        iexists v, D; isplitr; · ipureintro; exact ⟨hwf_cal, hwide, ⟨callers, fr, rfl⟩, hd_wp⟩
        isplitl [Hp]; · iexact Hp
        isplitl [HD']; · iexact HD'
        iintro ⟨Hp', HD''⟩; iapply Hk $$ Hp' HD''
    have Hstep' : ⊢@{IProp GF}
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty ∗ D ∗
          (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty -∗ D -∗
            ∃ callers1 fr1', ⌜self.stack = callers1 ++ [fr1'] ∧ self.state = .Enabled⌝ ∗
              (LLBCFrame κ γt γf_tmp -∗ NaPool γt F -∗
                cfg_region_wp pc.env TermPost tid exits
                  { self with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] })) -∗
        LLBCFrame κ γt γf_tmp -∗ NaPool γt F -∗
        WPi (embedLangStep tid (self.evalStatementLang pc.env (.Validate (.Local loc) true)).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ th1, LLBCFrame κ γt γf_tmp ∗ NaPool γt F ∗
            ∃ callers1 fr1', ⌜th1.stack = callers1 ++ [fr1'] ∧ th1.state = .Enabled⌝ ∗
              (LLBCFrame κ γt γf_tmp -∗ NaPool γt F -∗
                cfg_region_wp pc.env TermPost tid exits
                  { th1 with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] }) }} := by
      iintro Hpre Hframe0 Hpool0
      unfold LStmtWP at hstep
      ihave Hstep0 := hstep $$ Hpre
      iapply Hstep0 $$ Hframe0 Hpool0
    iapply (wpi_wand (Φ := fun th1 => iprop(
      LLBCFrame κ γt γf_tmp ∗ NaPool γt F ∗
        ∃ callers1 fr1', ⌜th1.stack = callers1 ++ [fr1'] ∧ th1.state = .Enabled⌝ ∗
          (LLBCFrame κ γt γf_tmp -∗ NaPool γt F -∗
            cfg_region_wp pc.env TermPost tid exits
              { th1 with stack := callers1 ++ [{ fr1' with next_stmt := fr1'.next_stmt + 1 }] }))))
      $$ [Hpts HD Hframe Hpool Hcont Htl Htok]
    · iapply Hstep' $$ [Hpts HD Hcont Htl Htok] Hframe Hpool
      isplitl [Hpts]; · iexact Hpts
      isplitl [HD]; · iexact HD
      iintro Hpts' HD'
      iexists callers, fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only [self]
      iintro Hframe' Hpool'
      have hfr1_fn : fr1.func = mfn := hfn
      have hfr1_blk : fr1.next_block = fr.next_block := rfl
      iapply (cfg_region_wp_entryValidate_step hwide κ γt γf_tmp TermPost tid exits blk mfn D
        ls ps vs (pref ++ [.Validate (.Local loc) true]) tail callers fr1 up
        hfr1_fn hsplit'' (by rw [hfr1_blk]; exact hbb) hns1 hlp' hla' hchain_rest)
      isplitl [Hframe']; · iexact Hframe'
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Htl]
      · have hih := live_frame_args_pts_with_next_stmt (GF := GF) (env := pc.env) (fr := fr) (ns := fr1.next_stmt) ls ps vs
        iapply hih; iexact Htl
      isplitl [HD']; · iexact HD'
      have hfr_fin_eq : ({ fr1 with next_stmt := ((pref ++ [Statement.Validate (.Local loc) true]).length + ls.length : Nat) } :
          StackFrame (BasicMem T)) =
          { fr with next_stmt := ((pref.length + (loc :: ls).length : Nat) : Int) } := by
        rcases fr with ⟨a, b, c, d, e, f⟩
        simp only [fr1, List.length_append, List.length_cons, List.length_nil]
        congr 1; omega
      rw [hfr_fin_eq]
      iintro Htl' Hpool'' HD''
      iapply Hcont $$ [Htok Hpts' Htl'] Hpool'' HD''
      iapply (live_frame_args_pts_cons_iff loc ls ptr ps (v, arg_ty) vs).mpr
      isplitl [Htok Hpts']
      · unfold live_frame_arg_pts
        iexists id, sz, al, arg_ty
        isplitr; · ipureintro; exact ⟨hloc_fr, hfty_fr, hcompat, hprov, hpos, hal, hlay, hinb⟩
        isplitl [Htok]; · iexact Htok
        iexact Hpts'
      · iexact Htl'
    · iintro %th1 ⟨Hframe', Hpool', %init1, %fr1', %hst1, Hc⟩
      iexists init1, fr1'
      isplitr; · ipureintro; exact hst1
      iapply Hc $$ Hframe' Hpool'

/-- Flexible `locOwn` function-entry bridge (`AstEntryFrame ctx ci ∅`): runs the entry
    `.Validate (.Local arg) true` prefix BEFORE allocating/sealing `LLBCFrame`, then hands
    `AstEntryFrame ctx ci ∅` together with `live_frame_ret_pts` and `live_frame_args_pts`
    to `hbody` so `_0` and any subset/all of `_1.._argCount` can be registered into
    `locOwn ci.γf (.alloc id)` (essential for functions borrowing parameters/return slots!). -/
theorem lfn_wp_of_AstFun_entryReg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)),
      arg_ptrs.length = ctx.sb.argCount →
      args.length = ctx.sb.argCount →
      ⊢@{IProp GF} P -∗
        spec.Pre ci.γt args -∗
        ∃ D : IProp GF,
          ⌜AstEntryDerefAll pc TermPost ci.tid ctx.mfn D ctx.mfn.args args⌝ ∗
          D ∗
          (∀ (fr0 : StackFrame (BasicMem T))
             (st0 : AstState T ctx ci ctx.sb.body.statements),
            ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
              fr0.func = ctx.mfn ∧
              fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
              fr0.extra = () ∧
              List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
              LLBC.IrisExt.specMapSorted fr0.locals ∧
              (∀ l p, fr0.locals.get l = some p →
                ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
            AstEntryFrame ctx ci ∅ -∗
            live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
            live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
            AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
            D -∗
            |==> ∃ Ω : RtLocMap GhostSlotVal,
              AstEntryFrame ctx ci Ω ∗
              LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0)) :
    P ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  unfold lfn_wp live_fn_wp
  iintro HP %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  rcases hp with ⟨hst, hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  subst hst
  obtain ⟨blk0, _, hstart0, _, _, _, _, _, hargs_eq, _, _, _, _, _, _, _, _, _, _, hblk0, _, htake0, _⟩ :=
    astFunLowered_extract ctx.hlower ctx.hsb
  obtain ⟨mbb0, hmbb0, hbi0⟩ := astFunInst_lookupBlock? ctx.hinst hblk0
  obtain ⟨stmtPrefix0, mTail0, hpref_eq0, hlist0, hsplit_bi0⟩ := astBlockInst_to_split hbi0
  have hlen_args_mfn : ctx.mfn.args.length = ctx.sb.argCount := by
    rw [ctx.hinst.args_eq, hargs_eq]; simp
  have hlen_args1 : args.length = ctx.mfn.args.length := hlen1.symm
  have hlen_ap1 : arg_ptrs.length = ctx.mfn.args.length := by rw [hlen2, ← hlen1]
  have hargs_len_sb : args.length = ctx.sb.argCount := by rw [← hlen_args_mfn, hlen_args1]
  have hlen_ap_sb : arg_ptrs.length = ctx.sb.argCount := by rw [← hlen_args_mfn, hlen_ap1]
  have hsplit_p0 : blk0.statements = blk0.statements.take ctx.sb.argCount ++ blk0.statements.drop ctx.sb.argCount :=
    (List.take_append_drop ctx.sb.argCount blk0.statements).symm
  obtain ⟨mPref0, mSuff0, hsplit_m0, hpref_inst0, _⟩ :=
    StmtListInst.split_append (hsplit_p0 ▸ hlist0)
  have hpref0_raw := stmtListInst_entryValidate (htake0 ▸ hpref_inst0)
  have hpref0_eq : mPref0 = ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) := by
    rw [hpref0_raw, ctx.hinst.args_eq]; simp
  have hmbb0_split : mbb0.statements = [] ++ (ctx.mfn.args.map (fun loc => .Validate (.Local loc) true) ++ (mSuff0 ++ mTail0)) := by
    rw [hpref_eq0, hsplit_m0, hpref0_eq]; simp [List.append_assoc]
  have hnb0 : callee_fr.next_block = ⟨mkName 0⟩ := by
    rw [hnb, ctx.hinst.start_eq, hstart0]
  have hmbb0_at : ctx.mfn.blocks.get callee_fr.next_block = some mbb0 := by
    rw [hnb0]; exact hmbb0
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty ctx.κ γt) with ⟨%γf_tmp, Hframe_tmp⟩
  imod (frameMap_alloc (GF := GF)) with ⟨%γf, Hauth0⟩
  imodintro
  let ci : AstCallerInfo T ctx :=
    { γt, γf, tid, callers, caller_fr, nb, ub, caller_ret_ptr, up
      callee_ret_ty, entryMask := F, hret_ty := hrloc }
  ihave Hbody := hbody ci ret_ptr arg_ptrs args hlen_ap_sb hargs_len_sb $$ HP Hpre
  icases Hbody with ⟨%D, %hchain, HD, Hrun⟩
  have hstk_assoc : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
    simp [List.append_assoc]
  rw [hstk_assoc]
  iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)))
  isplitl [Hframe_tmp Hpool Hargs HD Hret Hauth0 Hdst Hcont Hrun]
  · iapply (cfg_region_wp_entryValidate_step ctx.hwide ctx.κ γt γf_tmp TermPost tid
      (fun _ _ => iprop(False)) mbb0 ctx.mfn D ctx.mfn.args arg_ptrs args [] (mSuff0 ++ mTail0)
      (callers ++ [caller_fr]) callee_fr up hfunc hmbb0_split hmbb0_at hns hlen_ap1 hlen_args1 hchain)
    isplitl [Hframe_tmp]; · iexact Hframe_tmp
    isplitl [Hpool]; · iexact Hpool
    isplitl [Hargs]; · iexact Hargs
    isplitl [HD]; · iexact HD
    iintro Hargs' Hpool' HD'
    let fr0 : StackFrame (BasicMem T) := { callee_fr with next_stmt := ((0 + ctx.mfn.args.length : Nat) : Int) }
    have hpos0 := astPos_entry_after_validate ctx ci fr0 ret_ptr arg_ptrs
      hfunc hpop hnb0 (by dsimp [fr0]; omega) hex hlen_ap_sb hperm hsort
    let st0 : AstState T ctx ci ctx.sb.body.statements :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := up }, ⟨[], hpos0⟩⟩
    have hlocs_pf : ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
      polyLocalMap_perm_in_pf_locals ctx.hlower ctx.hinst ctx.hsb hlen_ap_sb hperm
    have Hcells0 : (emp : IProp GF) ⊢@{IProp GF} ownFrameCells ctx.κ ci.γt (∅ : RtLocMap GhostSlotVal) :=
      (ownFrameCells_empty ctx.κ ci.γt).mpr
    iapply cfg_region_wp_fupd
    ihave Hc0 := Hcells0 $$ []
    · itrivial
    · ihave Hrun' := Hrun $$ %fr0 %st0 [] [Hauth0 Hc0] [Hret] Hargs' [Hdst Hcont] HD'
      · ipureintro; exact ⟨rfl, hfunc, hpop, hex, hperm, hsort, hlocs_pf⟩
      · unfold AstEntryFrame; iframe Hauth0 Hc0
      · unfold live_frame_ret_pts; dsimp only [fr0, ci]; iexact Hret
      · unfold AstRetToken
        isplitl [Hdst]; · iexact Hdst
        iintro %rv %cth %hjmp Hp Hpool'' Hpts
        iapply Hcont $$ [] [Hp Hpool''] Hpts
        · ipureintro; exact hjmp
        · isplitl [Hp]; · iexact Hp
          iexact Hpool''
      · imod Hrun' with ⟨%Ω, HefΩ, Hlast⟩
        imodintro
        unfold LAstWP LCfgWP
        let empTail : List MiniRust.LLBC.Statement := []
        ihave Hlast' := Hlast $$ %iprop(True) %empTail %(Classical.choice hpos0) %(fun _ _ => iprop(False))
          [] [] []
        · itrivial
        · imodintro; unfold AstExitsMatch
          isplitl []; · iintro %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
          isplitl []; · iintro %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
          isplitl []; · iintro %_ %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
          · iintro %_ %_ %_ %_ ⟨_, Hbot⟩; iexfalso; iexact Hbot
        · iintro %th' %pos' _ _ Hfalse; iexfalso; iexact Hfalse
        · simp only [List.length_nil, Nat.zero_add]
          iapply (cfg_region_wp_wand pc.env TermPost ci.tid
            (fun bb th' => iprop(LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt ci.entryMask ∗
              (fun _ _ => iprop(False)) bb th'))
            (fun _ _ => iprop(False))
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [{ callee_fr with next_stmt := ↑ctx.mfn.args.length }],
              state := .Enabled, unwind_payloads := up })
          isplitl [Hlast' HefΩ Hpool']
          · have hst0_eq :
                ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [{ callee_fr with next_stmt := ↑ctx.mfn.args.length }],
                   state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = st0.th := by
              dsimp only [st0, fr0]; simp
            rw [hst0_eq]
            iapply Hlast' $$ [HefΩ] Hpool'
            unfold LLBCFrame AstEntryFrame; iexists Ω; iexact HefΩ
          · iintro %_ %_ _ ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  · iintro %_ %_ _ Hfalse; iexfalso; iexact Hfalse

/-- `noSafePtrs` specialization of `lfn_wp_of_AstFun_entryReg_ctx`. -/
theorem lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hargs_noSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      aty.Wf T pc.env.prog ∧ aty.hasNoSafePtrs = true)
    (hpre_tys : ∀ γt args, spec.Pre γt args ⊢@{IProp GF}
      spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, (cval, cty)) ∈ ctx.mfn.args.zip args →
        ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty))
      (fr0 : StackFrame (BasicMem T))
      (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧
        arg_ptrs.length = ctx.sb.argCount ∧
        args.length = ctx.sb.argCount ∧
        List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
        LLBC.IrisExt.specMapSorted fr0.locals ∧
        (∀ l p, fr0.locals.get l = some p →
          ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
      P -∗
      spec.Pre ci.γt args -∗
      AstEntryFrame ctx ci ∅ -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      |==> ∃ Ω : RtLocMap GhostSlotVal,
        AstEntryFrame ctx ci Ω ∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  refine lfn_wp_of_AstFun_entryReg_ctx ctx TermPost spec P ?_
  intro ci ret_ptr arg_ptrs args hap hargs
  iintro HP Hpre
  icases hpre_tys ci.γt args $$ Hpre with ⟨Hpre', %htys⟩
  obtain ⟨_, _, _, _, _, _, _, _, hargs_eq, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
  have hlen_mfn : args.length = ctx.mfn.args.length := by rw [hargs, ctx.hinst.args_eq, hargs_eq]; simp
  have hchain : AstEntryDerefAll pc TermPost ci.tid ctx.mfn iprop(True) ctx.mfn.args args := by
    refine AstEntryDerefAll_of_noSafePtrs hlen_mfn ?_
    intro loc cval cty hmem
    have hloc_m : loc ∈ ctx.mfn.args := (List.of_mem_zip hmem).1
    have hloc_ty := htys loc cval cty hmem
    rcases hargs_noSafe loc cty hloc_m hloc_ty with ⟨hwf, hno⟩
    exact ⟨cty, hloc_ty, hwf, rfl, hno⟩
  iexists iprop(True)
  isplitr; · ipureintro; exact hchain
  isplitl []; · itrivial
  iintro %fr0 %st0 %hp Hef0 Hret Hargs Htok _
  iapply (hbody ci ret_ptr arg_ptrs args fr0 st0) $$ [] HP Hpre' Hef0 Hret Hargs Htok
  ipureintro
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hap, hargs, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

end AstEntryRegistration

/-- Persistent `lfn_spec` bridge for non-recursive AST-lowered functions. -/
theorem lfn_spec_of_AstFun {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hwp : ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec) :
    ⊢@{IProp GF} lfn_spec pc TermPost ctx.mfn spec := by
  unfold lfn_spec
  imodintro
  iapply hwp

/-- Persistent `lfn_spec` Löb induction bridge for recursive AST-lowered functions. -/
theorem lfn_spec_of_AstFun_loeb {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hwp : ⊢@{IProp GF} iprop(□ (▷ lfn_spec pc TermPost ctx.mfn spec -∗ lfn_wp pc TermPost ctx.mfn spec))) :
    ⊢@{IProp GF} lfn_spec pc TermPost ctx.mfn spec := by
  iapply (lfn_spec_loeb pc TermPost ctx.mfn spec)
  exact hwp

/-- Mutual Löb induction over a specification map `specs : FnName → Option (LFnSpec GF)`. -/
theorem LAllFnSpecs_of_AstFun {pc : ProgCtx T}
    (TermPost : TerminationInfo → IProp GF) (specs : FnName → Option (LFnSpec GF))
    (hbody : ⊢@{IProp GF}
      iprop(□ (▷ LAllFnSpecs pc TermPost specs -∗
        ∀ (fnName : FnName) (func : Function) (spec : LFnSpec GF),
          ⌜pc.env.prog.functions.get fnName = some func ∧ specs fnName = some spec⌝ -∗
          lfn_wp pc TermPost func spec))) :
    ⊢@{IProp GF} LAllFnSpecs pc TermPost specs :=
  hbody.trans (LAllFnSpecs_loeb pc TermPost specs)

/-- Convert `live_fn_spec` (e.g. from stdlib/intrinsics) directly into `lfn_spec` by threading
    `NaPool γt F` cleanly across the call. -/
theorem live_fn_spec_to_lfn_spec {pc : ProgCtx T}
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) :
    live_fn_spec pc.env TermPost func Pre Post ⊢@{IProp GF}
      lfn_spec pc TermPost func { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv } := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hlive
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost Hpts
    iapply Hcont $$ [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; · iexact Hpost
      iexact Hpool

/-- Convert `live_fn_spec` parameterized by `NaPool γt F₀` (`F₀ ⊆ F`) into `live_fn_wp` at mask `F`
    by splitting `NaPool γt F` into `NaPool γt F₀ ∗ NaPool γt (F \ F₀)`. -/
theorem live_fn_spec_to_live_fn_wp_naPool {pc : ProgCtx T}
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (γt : LLBCThreadId) {F₀ F : CoPset} (hsub : F₀ ⊆ F)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))) :
    live_fn_spec pc.env TermPost func
      (fun args => iprop(Pre args ∗ NaPool γt F₀))
      (fun rv => iprop(Post rv ∗ NaPool γt F₀)) ⊢@{IProp GF}
      live_fn_wp pc.env TermPost func
        (fun args => iprop(Pre args ∗ NaPool γt F))
        (fun rv => iprop(Post rv ∗ NaPool γt F))
        tid callers caller_fr nb ub caller_ret_ptr st up := by
  unfold live_fn_spec live_fn_wp
  iintro #Hlive %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  icases (NaPool_split hsub).mp $$ Hpool with ⟨Hpool0, HpoolRem⟩
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre Hpool0] Hret Hargs Hdst [HpoolRem Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; · iexact Hpre
    iexact Hpool0
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool0'⟩ Hpts
    iapply Hcont $$ [] [Hpost Hpool0' HpoolRem] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; · iexact Hpost
      iapply (NaPool_split hsub).mpr
      isplitl [Hpool0']; · iexact Hpool0'
      iexact HpoolRem

/-- Convert persistent `lfn_spec` with `NaPool`-free `Pre`/`Post` directly into `live_fn_spec`
    by allocating a fresh `NaPool γt ⊤` via `NaPool_alloc`. -/
theorem lfn_spec_to_live_fn_spec_pure {pc : ProgCtx T}
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) :
    lfn_spec pc TermPost func { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv } ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func Pre Post := by
  unfold lfn_spec lfn_wp live_fn_spec live_fn_wp
  iintro #Hspec
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (NaPool_alloc (GF := GF)) with ⟨%γt, Hpool⟩
  imodintro
  iapply Hspec $$ %γt %⊤ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; · iexact Hpre
    iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, _⟩ Hpts
    iapply Hcont $$ [] Hpost Hpts
    ipureintro; exact hjmp

/-- Convert persistent `□ lfn_wp` directly into `live_fn_spec` (`NaPool`-free). -/
theorem lfn_wp_to_live_fn_spec_pure {pc : ProgCtx T}
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) :
    iprop(□ lfn_wp pc TermPost func { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }) ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func Pre Post :=
  lfn_spec_to_live_fn_spec_pure TermPost func Pre Post

/-- Direct `live_fn_spec` entry bridge for AST-lowered functions. -/
theorem live_fn_spec_of_AstFun {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hwp : ⊢@{IProp GF}
      lfn_wp pc TermPost ctx.mfn { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }) :
    ⊢@{IProp GF} live_fn_spec pc.env TermPost ctx.mfn Pre Post := by
  iapply (lfn_spec_to_live_fn_spec_pure TermPost ctx.mfn Pre Post)
  unfold lfn_spec; imodintro; iapply hwp

/-- Direct `live_fn_spec` entry bridge for zero-argument AST-lowered functions (e.g. `main`). -/
theorem live_fn_spec_of_AstFun_0arg {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (h0 : ctx.sb.argCount = 0)
    (TermPost : TerminationInfo → IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (fr0 : StackFrame (BasicMem T))
      (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧
        fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧
        fr0.locals.entries = [(ctx.mfn.ret, ret_ptr)] ∧
        LLBC.IrisExt.specMapSorted fr0.locals⌝ -∗
      Pre [] -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      AstRetToken ctx ci TermPost Post -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢@{IProp GF} live_fn_spec pc.env TermPost ctx.mfn Pre Post :=
  live_fn_spec_of_AstFun ctx TermPost Pre Post
    (lfn_wp_of_AstFun_0arg ctx h0 TermPost { Pre := fun _ => Pre, Post := fun _ => Post } hbody)

end AstWPEntryBridges


