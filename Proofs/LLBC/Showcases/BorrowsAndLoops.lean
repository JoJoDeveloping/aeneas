/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.BorrowsAndLoopsMainHelpers
import Proofs.LLBC.ImportedAdequacy

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/-!
# Full Structured LLBC AST Verification & Machine Adequacy (`borrows.llbc`)

End-to-end verification of `borrows.rs` (`main`, `fd 8`, `mfn 0`) **100% at the structured LLBC
AST level** (`LAstWP` via `Proofs.LLBC.AstWP` and `Proofs.LLBC.AstTactics`), linking all 9 user
functions verified at the AST level (`swap_u64`, oracle-polymorphic `swap_pair_by_val<T>` +
concrete `Pair<bool>`, oracle-polymorphic `swap_pair<T: Copy>` + concrete `Pair<u64>` & `Pair<bool>`,
`choose_mut<'a>`, `inc_chosen`, `mut_reborrow_loop`, `unwrap_or`, `split_shared_sum`, and `main`)
together with the overflow/print shims into the parameter-free closed machine adequacy theorem
`borrows_verified_no_ub_panic_abort`.
-/

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 3: End-to-End Structured AST Verification of `main` (`main_lfn_spec`) -/

section MainSpec

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]

@[reducible] private def mainUbBlk : MiniRust.LLBC.Block := { statements := [.UndefinedBehavior] }

@[reducible] private def mainU64C (v : UInt64) : MiniRust.LLBC.Operand :=
  .Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }

private def mainStmts0_36 : List MiniRust.LLBC.Statement :=
  [ .StorageLive 0, .StorageLive 29, .StorageLive 31, .StorageLive 1,
    .Assign (llbcLocalU64 1) (.Use (mainU64C 10) true),
    .StorageLive 2,
    .Assign (llbcLocalU64 2) (.Use (mainU64C 20) true),
    .StorageLive 3, .StorageLive 4, .StorageLive 5,
    .Assign (llbcRefMutU64 5 (.Body 2)) (.Ref (llbcLocalU64 1) .Mut),
    .Assign (llbcRefMutU64 4 (.Body 1)) (.Ref (llbcDerefLocalU64 5 .Mut (.Body 2)) .TwoPhaseMut),
    .StorageLive 6, .StorageLive 7,
    .Assign (llbcRefMutU64 7 (.Body 4)) (.Ref (llbcLocalU64 2) .Mut),
    .Assign (llbcRefMutU64 6 (.Body 3)) (.Ref (llbcDerefLocalU64 7 .Mut (.Body 4)) .TwoPhaseMut),
    .Call { func := .Regular { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := [.Body 21, .Body 22] } },
            args := [.Move (llbcRefMutU64 4 (.Body 1)), .Move (llbcRefMutU64 6 (.Body 3))] } (llbcLocalUnit 3) mainUbBlk,
    .StorageDead 6, .StorageDead 4, .StorageDead 7, .StorageDead 5, .StorageDead 3,
    .StorageLive 8, .StorageLive 9, .StorageLive 10,
    .Assign (llbcRefMutU64 10 (.Body 6)) (.Ref (llbcLocalU64 1) .Mut),
    .Assign (llbcRefMutU64 9 (.Body 5)) (.Ref (llbcDerefLocalU64 10 .Mut (.Body 6)) .TwoPhaseMut),
    .StorageLive 11, .StorageLive 12,
    .Assign (llbcRefMutU64 12 (.Body 8)) (.Ref (llbcLocalU64 2) .Mut),
    .Assign (llbcRefMutU64 11 (.Body 7)) (.Ref (llbcDerefLocalU64 12 .Mut (.Body 8)) .TwoPhaseMut),
    .Call { func := .Regular { kind := .Fun 4, generics := { types := [], constGenerics := [], traitRefs := [], regions := [.Body 29, .Body 30] } },
            args := [.Const { kind := .Bool true, ty := llbcBool }, .Move (llbcRefMutU64 9 (.Body 5)), .Move (llbcRefMutU64 11 (.Body 7))] }
      (llbcLocalUnit 8) mainUbBlk,
    .StorageDead 11, .StorageDead 9, .StorageDead 12, .StorageDead 10, .StorageDead 8 ]

private def mainStmts37_61 : List MiniRust.LLBC.Statement :=
  [ .StorageLive 13, .StorageLive 14,
    .Assign (llbcLocalU64 14) (.Use (.Copy (llbcLocalU64 1)) true),
    .StorageLive 15,
    .Assign (llbcLocalU64 15) (.Use (.Copy (llbcLocalU64 2)) true),
    .Assign (llbcLocalPairU64 13) (.Aggregate (.Adt llbcPairU64Ref none none) [.Move (llbcLocalU64 14), .Move (llbcLocalU64 15)]),
    .StorageDead 15, .StorageDead 14,
    .StorageLive 16, .StorageLive 17, .StorageLive 18,
    .Assign (llbcRefMutPairU64 18 (.Body 11)) (.Ref (llbcLocalPairU64 13) .Mut),
    .Assign (llbcRefMutPairU64 17 (.Body 10)) (.Ref (llbcDerefLocalPairU64 18 .Mut (.Body 11)) .TwoPhaseMut),
    .Call { func := .Regular { kind := .Fun 2, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs, regions := [.Body 34] } },
            args := [.Move (llbcRefMutPairU64 17 (.Body 10))] } (llbcLocalUnit 16) mainUbBlk,
    .StorageDead 17, .StorageDead 18, .StorageDead 16,
    .StorageLive 19, .StorageLive 20, .StorageLive 21,
    .Assign (llbcRefShrPairU64 21 (.Body 14)) (.Ref (llbcLocalPairU64 13) .Shared),
    .Assign (llbcRefShrPairU64 20 (.Body 13)) (.Ref (llbcDerefLocalPairU64 21 .Shared (.Body 14)) .Shared),
    .Call { func := .Regular { kind := .Fun 7, generics := { types := [], constGenerics := [], traitRefs := [], regions := [.Body 38] } },
            args := [.Move (llbcRefShrPairU64 20 (.Body 13))] } (llbcLocalU64 19) mainUbBlk,
    .StorageDead 20, .StorageDead 21 ]

private def mainStmts62_101 : List MiniRust.LLBC.Statement :=
  [ .StorageLive 22,
    .Call { func := .Regular { kind := .Fun 5, generics := { types := [], constGenerics := [], traitRefs := [] } },
            args := [mainU64C 0, mainU64C 5] } (llbcLocalU64 22) mainUbBlk,
    .StorageLive 23, .StorageLive 24,
    .Assign (llbcLocalMaybeU64 24) (.Aggregate (.Adt llbcMaybeU64Ref (some 1) none) [mainU64C 6]),
    .Call { func := .Regular { kind := .Fun 6, generics := { types := [], constGenerics := [], traitRefs := [] } },
            args := [.Move (llbcLocalMaybeU64 24), mainU64C 0] } (llbcLocalU64 23) mainUbBlk,
    .StorageDead 24,
    .StorageLive 25, .StorageLive 26, .StorageLive 27,
    .Assign (llbcLocalU64 27) (.Use (.Copy (llbcLocalU64 19)) true),
    .StorageLive 28,
    .Assign (llbcLocalU64 28) (.Use (.Copy (llbcLocalU64 22)) true),
    .Call { func := .Regular { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
            args := [.Copy (llbcLocalU64 27), .Copy (llbcLocalU64 28)] } { kind := .Local 29, ty := llbcTupleU64Bool } mainUbBlk,
    .Assert { cond := .Move { kind := .Projection { kind := .Local 29, ty := llbcTupleU64Bool } (.Field none 1), ty := llbcBool }, expected := false } mainUbBlk,
    .Assign (llbcLocalU64 26) (.Use (.Move { kind := .Projection { kind := .Local 29, ty := llbcTupleU64Bool } (.Field none 0), ty := llbcU64 }) true),
    .StorageDead 28, .StorageDead 27,
    .StorageLive 30,
    .Assign (llbcLocalU64 30) (.Use (.Copy (llbcLocalU64 23)) true),
    .Call { func := .Regular { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
            args := [.Copy (llbcLocalU64 26), .Copy (llbcLocalU64 30)] } { kind := .Local 31, ty := llbcTupleU64Bool } mainUbBlk,
    .Assert { cond := .Move { kind := .Projection { kind := .Local 31, ty := llbcTupleU64Bool } (.Field none 1), ty := llbcBool }, expected := false } mainUbBlk,
    .Assign (llbcLocalU64 25) (.Use (.Move { kind := .Projection { kind := .Local 31, ty := llbcTupleU64Bool } (.Field none 0), ty := llbcU64 }) true),
    .StorageDead 30, .StorageDead 26,
    .StorageLive 32, .StorageLive 33,
    .Assign (llbcLocalU64 33) (.Use (.Copy (llbcLocalU64 25)) true),
    .Call { func := .Regular { kind := .Fun 9, generics := { types := [], constGenerics := [], traitRefs := [] } },
            args := [.Move (llbcLocalU64 33)] } (llbcLocalUnit 32) mainUbBlk,
    .StorageDead 33, .StorageDead 32,
    .Assign (llbcUnitPlace 0) (.Aggregate (.Adt llbcUnitRef none none) []),
    .StorageDead 25, .StorageDead 23, .StorageDead 22, .StorageDead 19, .StorageDead 13, .StorageDead 2, .StorageDead 1,
    .Return ]

private theorem borrows_mainFd_body_eq :
    (mainFd.body.get (by decide)).body.statements = mainStmts0_36 ++ mainStmts37_61 ++ mainStmts62_101 := by cbv

@[reducible] private def mainLocalEq (a b : LocalName) : Bool := a.raw.raw == b.raw.raw

private theorem mainLocalEq_iff (a b : LocalName) : mainLocalEq a b = true ↔ a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  simp [mainLocalEq, beq_iff_eq]

private theorem mainLocalEq_mkName (a b : Nat) :
    mainLocalEq ⟨mkName a⟩ ⟨mkName b⟩ = (a % 4294967296 == b % 4294967296) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, mkName]
  rw [← UInt32.toNat_inj]
  simp

@[reducible] private def mainHasLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) : Bool :=
  match l with
  | [] => false
  | (k, _) :: tl => if mainLocalEq k loc then true else mainHasLocal loc tl

@[reducible] private def mainRemoveLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    List (LocalName × α) :=
  match l with
  | [] => []
  | (k, v) :: tl => if mainLocalEq k loc then mainRemoveLocal loc tl else (k, v) :: mainRemoveLocal loc tl

private theorem mainHasLocal_eq_false_iff {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    mainHasLocal loc l = false ↔ loc ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [mainHasLocal]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mainHasLocal, List.map_cons, List.mem_cons, not_or]
    cases heq : mainLocalEq k loc
    · have hne : loc ≠ k := fun h => by
        subst h; exact Bool.noConfusion ((mainLocalEq_iff loc loc).mpr rfl ▸ heq)
      simpa [hne] using ih
    · have hkl : loc = k := ((mainLocalEq_iff k loc).mp heq).symm
      simp [hkl]

private theorem mainRemoveLocal_eq_filter {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    mainRemoveLocal loc l = l.filter (fun p => decide (p.1 ≠ loc)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mainRemoveLocal, List.filter_cons]
    cases heq : mainLocalEq k loc
    · have hne : decide (k ≠ loc) = true := decide_eq_true fun h => by
        subst h; exact Bool.noConfusion ((mainLocalEq_iff k k).mpr rfl ▸ heq)
      simp [hne, ih]
    · have hkl : k = loc := (mainLocalEq_iff k loc).mp heq
      subst hkl; simp [ih]

private theorem mainPerm_cons_filter_ne {α β : Type} [DecidableEq α]
    (l : List (α × β)) (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    List.Perm ((k, v) :: l.filter (fun p => decide (p.1 ≠ k))) l := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hflt : tl.filter (fun p => decide (p.1 ≠ k)) = tl := by
        apply List.filter_eq_self.mpr
        intro q hq; simp only [decide_eq_true_eq, ne_eq]
        intro heq; exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [hflt]
    · have hne : hd.1 ≠ k := by
        intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(hd.1, v), hmem', rfl⟩)
      have hih := ih (List.nodup_cons.mp hnd).2 hmem'
      have hd1 : decide (hd.1 ≠ k) = true := decide_eq_true hne
      simp only [List.filter_cons, hd1, ↓reduceIte]; exact (List.Perm.swap hd (k, v) _).trans (hih.cons hd)

private theorem mainMap_fst_filter_ne {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) :
    (l.filter (fun p => decide (p.1 ≠ k))).map Prod.fst = (l.map Prod.fst).filter (fun x => decide (x ≠ k)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h : hd.1 ≠ k
    · have ht : decide (hd.1 ≠ k) = true := decide_eq_true h
      simp only [List.filter_cons, List.map_cons, ht, ↓reduceIte, ih]
    · have hf : decide (hd.1 ≠ k) = false := decide_eq_false h
      simp only [List.filter_cons, List.map_cons, hf, Bool.false_eq_true, ↓reduceIte, ih]

private structure MainLocals
    (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (live : List (LocalName × ThinPointer (BasicProvenance Unit))) : Prop where
  sorted : specMapSorted m
  perm   : List.Perm m.entries live
  nodup  : (live.map Prod.fst).Nodup
  gets   : ∀ p ∈ live, m.get p.1 = some p.2

private theorem MainLocals.of_perm_sorted
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hsorted : specMapSorted m) (hperm : List.Perm m.entries live) : MainLocals m live :=
  ⟨hsorted, hperm, (hperm.map Prod.fst).nodup_iff.mp (specMap_nodup_keys_of_sorted hsorted),
    fun _ hp => specMap_get_of_perm_sorted hsorted hperm hp⟩

private theorem MainLocals.get {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) : m.get loc = some ptr :=
  h.gets (loc, ptr) hmem

private theorem MainLocals.get_none {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} (hnotin : mainHasLocal loc live = false) :
    m.get loc = none := by
  have hnotin' := (mainHasLocal_eq_false_iff loc live).mp hnotin
  exact specMap_get_none_of_perm_not_mem h.sorted h.perm fun v hv => hnotin' (List.mem_map.mpr ⟨(loc, v), hv, rfl⟩)

private theorem MainLocals.insert_fresh {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} (ptr : ThinPointer (BasicProvenance Unit))
    (hnotin : mainHasLocal loc live = false) :
    MainLocals (m.insertOnly loc ptr) ((loc, ptr) :: live) := by
  have hnotin' := (mainHasLocal_eq_false_iff loc live).mp hnotin
  have hnone := h.get_none hnotin
  refine ⟨specMapSorted_insertOnly m loc ptr h.sorted,
    (specMap_perm_insertOnly_of_get_none m loc ptr hnone).trans (h.perm.cons (loc, ptr)),
    List.nodup_cons.mpr ⟨hnotin', h.nodup⟩, ?_⟩
  intro p hp; simp only [List.mem_cons] at hp
  rcases hp with rfl | hp'
  · exact IrisExt.specMap_get_insertOnly_self m loc ptr
  · have hne : loc ≠ p.1 := fun heq => hnotin' (heq ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
    rw [IrisExt.specMap_get_insertOnly_ne m hne ptr]; exact h.gets p hp'

private theorem MainLocals.remove {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) :
    ∃ locals', m.remove loc = (some ptr, locals') ∧ MainLocals locals' (mainRemoveLocal loc live) := by
  rw [mainRemoveLocal_eq_filter]
  obtain ⟨locals', hrem, hs', _, hgets'⟩ := specMap_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
  have hperm' : List.Perm m.entries ((loc, ptr) :: locals'.entries) := by
    have hp := specMap_perm_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
    rwa [hrem] at hp
  have hperm_flt := mainPerm_cons_filter_ne live h.nodup hmem
  have hperm_out : List.Perm locals'.entries (live.filter (fun p => decide (p.1 ≠ loc))) :=
    ((hperm'.symm.trans h.perm).trans hperm_flt.symm).cons_inv
  have hnodup_out : ((live.filter (fun p => decide (p.1 ≠ loc))).map Prod.fst).Nodup := by
    rw [mainMap_fst_filter_ne]; exact h.nodup.filter _
  refine ⟨locals', hrem, hs', hperm_out, hnodup_out, ?_⟩
  intro p hp; simp only [List.mem_filter, decide_eq_true_eq] at hp; rw [hgets' p.1 hp.2]; exact h.gets p hp.1

private theorem borrows_main_frame {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx}
    {th_prev th_new : Thread (BasicMem X86_64)} {fr_prev : StackFrame (BasicMem X86_64)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hst : Thread.SameRuntime th_prev th_new)
    (hst_prev : th_prev = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_prev], state := .Enabled, unwind_payloads := ci.up })
    (hfn_prev : fr_prev.func = ctx.mfn) (hlocs_prev : MainLocals fr_prev.locals live) :
    ∃ fr', th_new = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
      fr'.func = ctx.mfn ∧ MainLocals fr'.locals live := by
  rcases borrows_sameRuntime_frame hst hst_prev with ⟨fr', hst', hfn', hloc'⟩
  exact ⟨fr', hst', hfn'.trans hfn_prev, hloc' ▸ hlocs_prev⟩

private theorem borrows_main_mkLp {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (fr : StackFrame (BasicMem X86_64)) {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (lid : Nat) (id : AllocId) (ba : Address) (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align)
    (hfn : fr.func = ctx.mfn) (hmfn : ctx.mfn.locals.get ⟨mkName lid⟩ = some ty)
    (hlocs : MainLocals fr.locals live) (hmem : (⟨mkName lid⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF} localPlace X86_64 fr lid id ba ty sz al := by
  unfold localPlace; iintro H; isplitr
  · ipureintro; exact ⟨by rw [hfn]; exact hmfn, hlocs.get hmem⟩
  · iexact H

private theorem borrows_main_sl {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageLive loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (_hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (hnotin : mainHasLocal ⟨mkName loc⟩ live = false) :
    (∀ id ba fr' st',
      ⌜0 < ba ∧ al.isAligned ba = true ∧
        SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        fr'.func = ctx.mfn ∧
        MainLocals fr'.locals ((⟨mkName loc⟩, ⟨ba, some (id, ())⟩) :: live) ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      stackSlotTok X86_64 id .Stack ba sz al -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty -∗
      alloc_info (T := X86_64) id .Stack ba sz al -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageLive loc :: rest) post st := by
  iintro Hk
  iapply (last_storageLive_raw_fresh' hns hmfn hlay hwf)
  iintro %fr_sl %⟨hst_sl, _, _⟩
  have hfr_eq : fr_sl = fr := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl.symm.trans hst)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
  isplitr; · (ipureintro; rw [hfr_eq]; exact hlocs.get_none hnotin)
  iintro %id %ba %fr' %st' %⟨hba, hal, hinb, _, hfn', hloc', _, hst'⟩ Htok Hun
  irevert Hun; rw [borrows_stackPlace_widen_eq]; iintro Hun
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  have hlocs' : MainLocals fr'.locals ((⟨mkName loc⟩, ⟨ba, some (id, ())⟩) :: live) := by
    rw [hloc', hfr_eq]; exact hlocs.insert_fresh _ hnotin
  iapply Hk $$ %id %ba %fr' %st' [] Htok Hun Hinfo
  ipureintro; exact ⟨hba, hal, hinb, hfn', hlocs', hst'⟩

private theorem borrows_main_sd_uninit {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (_hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (hmem : (⟨mkName loc⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (mainRemoveLocal ⟨mkName loc⟩ live) ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  iintro ⟨Htok, Hun, Hk⟩
  iapply (last_storageDead_raw_uninit' hns hmfn hlay hwf)
  iintro %fr_a %⟨hst_a, _, _⟩
  have hfr_eq : fr_a = fr := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_a.symm.trans hst)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
  obtain ⟨locs_exp, hrem_exp, hlocs_exp⟩ := hlocs.remove hmem
  iexists id, ⟨ba, some (id, ())⟩
  isplitr; · (ipureintro; rw [hfr_eq]; exact ⟨hlocs.get hmem, rfl⟩)
  isplitl [Htok]; · iexact Htok
  isplitl [Hun]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun)
  iintro %locs' %fr' %st' %⟨hrem', _, _, _, hfn', hloc', hst'⟩
  have hlocs' : MainLocals fr'.locals (mainRemoveLocal ⟨mkName loc⟩ live) := by
    rw [hfr_eq, hrem_exp] at hrem'; injection hrem' with _ h_eq; rw [hloc', ← h_eq]; exact hlocs_exp
  iapply Hk $$ %fr' %st' []; · (ipureintro; exact ⟨hfn', hlocs', hst'⟩)

private theorem borrows_main_sd_live {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (v : MrValue) (hmem : (⟨mkName loc⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) v ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (mainRemoveLocal ⟨mkName loc⟩ live) ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  iintro ⟨Htok, Hp, Hk⟩
  ihave Hun := live_place_pts_to_uninit pc0.env (stackPlace id ba) (.own 1) v ty $$ Hp
  iapply (borrows_main_sd_uninit loc ty sz al fr hst hfn hlocs hns hmfn hlay hwf id ba hmem)
  iframe Htok Hun Hk

def mainSpec (env : GlobalEnv (BasicMem X86_64)) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = []⌝ ∗ output_is env.stdout "" ∗ output_is env.stderr "")
  Post := fun _ rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout "42\n" ∗ output_is env.stderr "")

private theorem main_step_0_36 {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle)
    (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hmfn_eq : ctx.mfn = mainMfn) (hctx_sb : ctx.sb.argCount = 0)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {tail : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st0 : AstState X86_64 ctx ci (mainStmts0_36 ++ tail)}
    (fr0 : StackFrame (BasicMem X86_64)) (ret_id : AllocId) (ret_ba : Address)
    (hst0 : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up })
    (hfn0 : fr0.func = ctx.mfn)
    (hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ret_ba, some (ret_id, ())⟩)]) :
    ((∀ (id29 id31 id1 id2 : AllocId) (ba29 ba31 ba1 ba2 : Address) fr36
        (st36 : AstState X86_64 ctx ci tail),
      ⌜0 < ba29 ∧ al8.isAligned ba29 = true ∧ SpecInt.inBounds (ba29 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba31 ∧ al8.isAligned ba31 = true ∧ SpecInt.inBounds (ba31 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba1 ∧ al8.isAligned ba1 = true ∧ SpecInt.inBounds (ba1 + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba2 ∧ al8.isAligned ba2 = true ∧ SpecInt.inBounds (ba2 + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
        fr36.func = ctx.mfn ∧
        MainLocals fr36.locals [(⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩),
          (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩), (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩),
          (⟨mkName 0⟩, ⟨ret_ba, some (ret_id, ())⟩)] ∧
        st36.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr36], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      stackSlotTok X86_64 id29 .Stack ba29 sz16 al8 -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id29 ba29) (.own 1) tupleU64BoolTy -∗
      alloc_info (T := X86_64) id29 .Stack ba29 sz16 al8 -∗
      stackSlotTok X86_64 id31 .Stack ba31 sz16 al8 -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id31 ba31) (.own 1) tupleU64BoolTy -∗
      alloc_info (T := X86_64) id31 .Stack ba31 sz16 al8 -∗
      stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat (21 : UInt64).toNat)) u64Ty -∗
      alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 -∗
      stackSlotTok X86_64 id2 .Stack ba2 sz8 al8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat (10 : UInt64).toNat)) u64Ty -∗
      alloc_info (T := X86_64) id2 .Stack ba2 sz8 al8 -∗
      LAstWP ctx ci TermPost ci.entryMask tail post st36) -∗
      LAstWP ctx ci TermPost ci.entryMask (mainStmts0_36 ++ tail) post st0) := by
  iintro Hcont
  have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨hk, hp⟩
  have hmfn : ∀ n, ctx.mfn.locals.get ⟨mkName n⟩ = mainMfn.locals.get ⟨mkName n⟩ := fun _ => by rw [hmfn_eq]
  have hwf_u64 : u64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_u64_wf _
  have hwf_rm : refMutU64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_refMutU64_wf _
  have hwf_unit : unitTy.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_unit_wf _
  have hwf_tup : tupleU64BoolTy.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_tupleU64Bool_wf _
  dsimp only [mainStmts0_36, List.cons_append, List.nil_append] at st0 ⊢
  -- [0] StorageLive 0 (skip)
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_sb]; decide))
  iintro %st1 %hst1
  have hst1_eq : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } :=
    hst1.trans hst0
  -- [1] SL 29, [2] SL 31, [3] SL 1
  iapply (borrows_main_sl 29 tupleU64BoolTy sz16 al8 fr0 hst1_eq hfn0 hlocs0 (by rw [hctx_sb]; decide)
    ((hmfn 29).trans ((borrows_mainMfn_locals 29).2.2.2.2.2.2.2 (Or.inl rfl))) borrows_tupleU64Bool_layout hwf_tup rfl)
  iintro %id29 %ba29 %fr2 %st2 %⟨hba29, hal29, hinb29, hfn2, hlocs2, hst2⟩ Htok29 Hun29 #Hinfo29
  iapply (borrows_main_sl 31 tupleU64BoolTy sz16 al8 fr2 hst2 hfn2 hlocs2 (by rw [hctx_sb]; decide)
    ((hmfn 31).trans ((borrows_mainMfn_locals 31).2.2.2.2.2.2.2 (Or.inr rfl))) borrows_tupleU64Bool_layout hwf_tup rfl)
  iintro %id31 %ba31 %fr3 %st3 %⟨hba31, hal31, hinb31, hfn3, hlocs3, hst3⟩ Htok31 Hun31 #Hinfo31
  iapply (borrows_main_sl 1 u64Ty sz8 al8 fr3 hst3 hfn3 hlocs3 (by rw [hctx_sb]; decide)
    ((hmfn 1).trans ((borrows_mainMfn_locals 1).2.1 (Or.inl rfl))) borrows_u64_layout hwf_u64 rfl)
  iintro %id1 %ba1 %fr4 %st4 %⟨hba1, hal1, hinb1, hfn4, hlocs4, hst4⟩ Htok1 Hun1 #Hinfo1
  -- [4] L1 := 10
  ihave #Hlp1 := borrows_main_mkLp fr4 1 id1 ba1 u64Ty sz8 al8 hfn4
    ((hmfn 1).trans ((borrows_mainMfn_locals 1).2.1 (Or.inl rfl))) hlocs4 (by simp) $$ Hinfo1
  iapply (borrows_step_assign_const_u64 hbundle hprog hcb 1 10 fr4 (by rw [hst4, Thread.curFrame_append_singleton]) id1 ba1 sz8 al8) $$ Hlp1 Hun1
  iintro Hp1 %st5 %hst5
  rcases borrows_main_frame hst5 hst4 hfn4 hlocs4 with ⟨fr5, hst5_eq, hfn5, hlocs5⟩
  -- [5] SL 2, [6] L2 := 20
  iapply (borrows_main_sl 2 u64Ty sz8 al8 fr5 hst5_eq hfn5 hlocs5 (by rw [hctx_sb]; decide)
    ((hmfn 2).trans ((borrows_mainMfn_locals 2).2.1 (Or.inr (Or.inl rfl)))) borrows_u64_layout hwf_u64 rfl)
  iintro %id2 %ba2 %fr6 %st6 %⟨hba2, hal2, hinb2, hfn6, hlocs6, hst6⟩ Htok2 Hun2 #Hinfo2
  ihave #Hlp2 := borrows_main_mkLp fr6 2 id2 ba2 u64Ty sz8 al8 hfn6
    ((hmfn 2).trans ((borrows_mainMfn_locals 2).2.1 (Or.inr (Or.inl rfl)))) hlocs6 (by simp) $$ Hinfo2
  iapply (borrows_step_assign_const_u64 hbundle hprog hcb 2 20 fr6 (by rw [hst6, Thread.curFrame_append_singleton]) id2 ba2 sz8 al8) $$ Hlp2 Hun2
  iintro Hp2 %st7 %hst7
  rcases borrows_main_frame hst7 hst6 hfn6 hlocs6 with ⟨fr7, hst7_eq, hfn7, hlocs7⟩
  -- [7..15] SL 3, 4, 5, L5 := &mut L1, L4 := &2ph *L5, SL 6, 7, L7 := &mut L2, L6 := &2ph *L7
  iapply (borrows_main_sl 3 unitTy sz0 al0 fr7 hst7_eq hfn7 hlocs7 (by rw [hctx_sb]; decide)
    ((hmfn 3).trans ((borrows_mainMfn_locals 3).1 (Or.inr (Or.inl rfl)))) borrows_unit_layout hwf_unit rfl)
  iintro %id3 %ba3 %fr8 %st8 %⟨_, _, _, hfn8, hlocs8, hst8⟩ Htok3 Hun3 #Hinfo3
  iapply (borrows_main_sl 4 refMutU64Ty sz8 al8 fr8 hst8 hfn8 hlocs8 (by rw [hctx_sb]; decide)
    ((hmfn 4).trans ((borrows_mainMfn_locals 4).2.2.1 (Or.inl rfl))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id4 %ba4 %fr9 %st9 %⟨_, _, _, hfn9, hlocs9, hst9⟩ Htok4 Hun4 #Hinfo4
  iapply (borrows_main_sl 5 refMutU64Ty sz8 al8 fr9 hst9 hfn9 hlocs9 (by rw [hctx_sb]; decide)
    ((hmfn 5).trans ((borrows_mainMfn_locals 5).2.2.1 (Or.inr (Or.inl rfl)))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id5 %ba5 %fr10 %st10 %⟨_, _, _, hfn10, hlocs10, hst10⟩ Htok5 Hun5 #Hinfo5
  ihave #Hinb1_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id1 .Stack ba1 sz8 al8 $$ Hinfo1
  ihave #Hinb1 : live_place_inbounds X86_64 (stackPlace id1 ba1) sz8 $$ []
  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb1_raw
  ihave #Hinb2_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id2 .Stack ba2 sz8 al8 $$ Hinfo2
  ihave #Hinb2 : live_place_inbounds X86_64 (stackPlace id2 ba2) sz8 $$ []
  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb2_raw
  ihave #Hlp5_11 := borrows_main_mkLp fr10 5 id5 ba5 refMutU64Ty sz8 al8 hfn10
    ((hmfn 5).trans ((borrows_mainMfn_locals 5).2.2.1 (Or.inr (Or.inl rfl)))) hlocs10 (by simp) $$ Hinfo5
  ihave #Hlp1_11 := borrows_main_mkLp fr10 1 id1 ba1 u64Ty sz8 al8 hfn10
    ((hmfn 1).trans ((borrows_mainMfn_locals 1).2.1 (Or.inl rfl))) hlocs10 (by simp) $$ Hinfo1
  iapply (borrows_step_borrow_mut_local_u64 hbundle hprog hcb 5 1 .Mut (Or.inl rfl)
    fr10 (by rw [hst10, Thread.curFrame_append_singleton]) id5 ba5 sz8 al8 id1 ba1 sz8 al8
    hba1 hal1 hinb1 (.Int (Int.ofNat (10 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp5_11 Hlp1_11 Hun5 Hp1 Hinb1 []
  · iintro %_ _; imodintro; itrivial
  iintro Hp5 Hmut1 %st11 %hst11
  rcases borrows_main_frame hst11 hst10 hfn10 hlocs10 with ⟨fr11, hst11_eq, hfn11, hlocs11⟩
  ihave #Hlp4_12 := borrows_main_mkLp fr11 4 id4 ba4 refMutU64Ty sz8 al8 hfn11
    ((hmfn 4).trans ((borrows_mainMfn_locals 4).2.2.1 (Or.inl rfl))) hlocs11 (by simp) $$ Hinfo4
  ihave #Hlp5_12 := borrows_main_mkLp fr11 5 id5 ba5 refMutU64Ty sz8 al8 hfn11
    ((hmfn 5).trans ((borrows_mainMfn_locals 5).2.2.1 (Or.inr (Or.inl rfl)))) hlocs11 (by simp) $$ Hinfo5
  iapply (borrows_step_reborrow_mut_u64 hbundle hprog hcb 4 5 .TwoPhaseMut (Or.inr rfl)
    fr11 (by rw [hst11_eq, Thread.curFrame_append_singleton]) id4 ba4 sz8 al8 id5 ba5 sz8 al8
    (stackPlace id1 ba1) (.Int (Int.ofNat (10 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp4_12 Hlp5_12 Hun4 Hp5 Hmut1
  iintro Hp4 Hp5 Hmut1 %st12 %hst12
  rcases borrows_main_frame hst12 hst11_eq hfn11 hlocs11 with ⟨fr12, hst12_eq, hfn12, hlocs12⟩
  iapply (borrows_main_sl 6 refMutU64Ty sz8 al8 fr12 hst12_eq hfn12 hlocs12 (by rw [hctx_sb]; decide)
    ((hmfn 6).trans ((borrows_mainMfn_locals 6).2.2.1 (Or.inr (Or.inr (Or.inl rfl))))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id6 %ba6 %fr13 %st13 %⟨_, _, _, hfn13, hlocs13, hst13⟩ Htok6 Hun6 #Hinfo6
  iapply (borrows_main_sl 7 refMutU64Ty sz8 al8 fr13 hst13 hfn13 hlocs13 (by rw [hctx_sb]; decide)
    ((hmfn 7).trans ((borrows_mainMfn_locals 7).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id7 %ba7 %fr14 %st14 %⟨_, _, _, hfn14, hlocs14, hst14⟩ Htok7 Hun7 #Hinfo7
  ihave #Hlp7_15 := borrows_main_mkLp fr14 7 id7 ba7 refMutU64Ty sz8 al8 hfn14
    ((hmfn 7).trans ((borrows_mainMfn_locals 7).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hlocs14 (by simp) $$ Hinfo7
  ihave #Hlp2_15 := borrows_main_mkLp fr14 2 id2 ba2 u64Ty sz8 al8 hfn14
    ((hmfn 2).trans ((borrows_mainMfn_locals 2).2.1 (Or.inr (Or.inl rfl)))) hlocs14 (by simp) $$ Hinfo2
  iapply (borrows_step_borrow_mut_local_u64 hbundle hprog hcb 7 2 .Mut (Or.inl rfl)
    fr14 (by rw [hst14, Thread.curFrame_append_singleton]) id7 ba7 sz8 al8 id2 ba2 sz8 al8
    hba2 hal2 hinb2 (.Int (Int.ofNat (20 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp7_15 Hlp2_15 Hun7 Hp2 Hinb2 []
  · iintro %_ _; imodintro; itrivial
  iintro Hp7 Hmut2 %st15 %hst15
  rcases borrows_main_frame hst15 hst14 hfn14 hlocs14 with ⟨fr15, hst15_eq, hfn15, hlocs15⟩
  ihave #Hlp6_16 := borrows_main_mkLp fr15 6 id6 ba6 refMutU64Ty sz8 al8 hfn15
    ((hmfn 6).trans ((borrows_mainMfn_locals 6).2.2.1 (Or.inr (Or.inr (Or.inl rfl))))) hlocs15 (by simp) $$ Hinfo6
  ihave #Hlp7_16 := borrows_main_mkLp fr15 7 id7 ba7 refMutU64Ty sz8 al8 hfn15
    ((hmfn 7).trans ((borrows_mainMfn_locals 7).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hlocs15 (by simp) $$ Hinfo7
  iapply (borrows_step_reborrow_mut_u64 hbundle hprog hcb 6 7 .TwoPhaseMut (Or.inr rfl)
    fr15 (by rw [hst15_eq, Thread.curFrame_append_singleton]) id6 ba6 sz8 al8 id7 ba7 sz8 al8
    (stackPlace id2 ba2) (.Int (Int.ofNat (20 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp6_16 Hlp7_16 Hun6 Hp7 Hmut2
  iintro Hp6 Hp7 Hmut2 %st16 %hst16
  rcases borrows_main_frame hst16 hst15_eq hfn15 hlocs15 with ⟨fr16, hst16_eq, hfn16, hlocs16⟩
  -- [16] L3 := swap_u64(Move L4, Move L6) -> L1=20, L2=10
  ihave #Hlp4_17 := borrows_main_mkLp fr16 4 id4 ba4 refMutU64Ty sz8 al8 hfn16
    ((hmfn 4).trans ((borrows_mainMfn_locals 4).2.2.1 (Or.inl rfl))) hlocs16 (by simp) $$ Hinfo4
  ihave #Hlp6_17 := borrows_main_mkLp fr16 6 id6 ba6 refMutU64Ty sz8 al8 hfn16
    ((hmfn 6).trans ((borrows_mainMfn_locals 6).2.2.1 (Or.inr (Or.inr (Or.inl rfl))))) hlocs16 (by simp) $$ Hinfo6
  iapply (borrows_step_call_swap_u64 hbundle hprog hk hp htbl hmenv hfn_dom0 3 4 6 id3 id4 id6 id1 id2
    ba3 ba4 ba6 sz0 sz8 sz8 al0 al8 al8 (stackPlace id1 ba1) (stackPlace id2 ba2) 10 20 rfl rfl rfl rfl
    (fun _ => iprop(emp)) (fun _ => iprop(emp)) fr16 (by rw [hst16_eq, Thread.curFrame_append_singleton])
    (by rw [hst16_eq, List.getLast?_concat]) ((hmfn 3).trans ((borrows_mainMfn_locals 3).1 (Or.inr (Or.inl rfl))))
    (hlocs16.get (by simp))) $$ Hlp4_17 Hlp6_17 Hun3 Hp4 Hmut1 Hp6 Hmut2
  iintro Hp3 Hun4 Hun6 Hmut1 Hmut2 %st17 %hst17
  rcases borrows_main_frame hst17 hst16_eq hfn16 hlocs16 with ⟨fr17, hst17_eq, hfn17, hlocs17⟩
  -- [17..21] SD 6, 4, 7, 5, 3; end borrows
  iapply (borrows_main_sd_uninit 6 refMutU64Ty sz8 al8 fr17 hst17_eq hfn17 hlocs17 (by rw [hctx_sb]; decide)
    ((hmfn 6).trans ((borrows_mainMfn_locals 6).2.2.1 (Or.inr (Or.inr (Or.inl rfl))))) borrows_refMutU64_layout hwf_rm id6 ba6 (by simp))
  isplitl [Htok6]; · iexact Htok6
  isplitl [Hun6]; · iexact Hun6
  iintro %fr18 %st18 %⟨hfn18, hlocs18, hst18⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs18
  iapply (borrows_main_sd_uninit 4 refMutU64Ty sz8 al8 fr18 hst18 hfn18 hlocs18 (by rw [hctx_sb]; decide)
    ((hmfn 4).trans ((borrows_mainMfn_locals 4).2.2.1 (Or.inl rfl))) borrows_refMutU64_layout hwf_rm id4 ba4 (by simp))
  isplitl [Htok4]; · iexact Htok4
  isplitl [Hun4]; · iexact Hun4
  iintro %fr19 %st19 %⟨hfn19, hlocs19, hst19⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs19
  iapply (borrows_main_sd_live 7 refMutU64Ty sz8 al8 fr19 hst19 hfn19 hlocs19 (by rw [hctx_sb]; decide)
    ((hmfn 7).trans ((borrows_mainMfn_locals 7).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) borrows_refMutU64_layout hwf_rm
    id7 ba7 (.Ptr (stackPlace id2 ba2).ptr) (by simp))
  isplitl [Htok7]; · iexact Htok7
  isplitl [Hp7]; · iexact Hp7
  iintro %fr20 %st20 %⟨hfn20, hlocs20, hst20⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs20
  iapply (borrows_main_sd_live 5 refMutU64Ty sz8 al8 fr20 hst20 hfn20 hlocs20 (by rw [hctx_sb]; decide)
    ((hmfn 5).trans ((borrows_mainMfn_locals 5).2.2.1 (Or.inr (Or.inl rfl)))) borrows_refMutU64_layout hwf_rm
    id5 ba5 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hp5]; · iexact Hp5
  iintro %fr21 %st21 %⟨hfn21, hlocs21, hst21⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs21
  iapply (borrows_main_sd_live 3 unitTy sz0 al0 fr21 hst21 hfn21 hlocs21 (by rw [hctx_sb]; decide)
    ((hmfn 3).trans ((borrows_mainMfn_locals 3).1 (Or.inr (Or.inl rfl)))) borrows_unit_layout hwf_unit
    id3 ba3 unitValue (by simp))
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hp3]; · iexact Hp3
  iintro %fr22 %st22 %⟨hfn22, hlocs22, hst22⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs22
  iunfold borrowsMutRefD at Hmut1; iunfold mutRefHandle at Hmut1
  iunfold borrowsMutRefD at Hmut2; iunfold mutRefHandle at Hmut2
  icases Hmut1 with ⟨⟨Hp1, _⟩, _⟩; icases Hmut2 with ⟨⟨Hp2, _⟩, _⟩
  -- [22..30] SL 8, 9, 10, L10 := &mut L1, L9 := &2ph *L10, SL 11, 12, L12 := &mut L2, L11 := &2ph *L12
  iapply (borrows_main_sl 8 unitTy sz0 al0 fr22 hst22 hfn22 hlocs22 (by rw [hctx_sb]; decide)
    ((hmfn 8).trans ((borrows_mainMfn_locals 8).1 (Or.inr (Or.inr (Or.inl rfl))))) borrows_unit_layout hwf_unit rfl)
  iintro %id8 %ba8 %fr23 %st23 %⟨_, _, _, hfn23, hlocs23, hst23⟩ Htok8 Hun8 #Hinfo8
  iapply (borrows_main_sl 9 refMutU64Ty sz8 al8 fr23 hst23 hfn23 hlocs23 (by rw [hctx_sb]; decide)
    ((hmfn 9).trans ((borrows_mainMfn_locals 9).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id9 %ba9 %fr24 %st24 %⟨_, _, _, hfn24, hlocs24, hst24⟩ Htok9 Hun9 #Hinfo9
  iapply (borrows_main_sl 10 refMutU64Ty sz8 al8 fr24 hst24 hfn24 hlocs24 (by rw [hctx_sb]; decide)
    ((hmfn 10).trans ((borrows_mainMfn_locals 10).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id10 %ba10 %fr25 %st25 %⟨_, _, _, hfn25, hlocs25, hst25⟩ Htok10 Hun10 #Hinfo10
  ihave #Hlp10_26 := borrows_main_mkLp fr25 10 id10 ba10 refMutU64Ty sz8 al8 hfn25
    ((hmfn 10).trans ((borrows_mainMfn_locals 10).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hlocs25 (by simp) $$ Hinfo10
  ihave #Hlp1_26 := borrows_main_mkLp fr25 1 id1 ba1 u64Ty sz8 al8 hfn25
    ((hmfn 1).trans ((borrows_mainMfn_locals 1).2.1 (Or.inl rfl))) hlocs25 (by simp) $$ Hinfo1
  iapply (borrows_step_borrow_mut_local_u64 hbundle hprog hcb 10 1 .Mut (Or.inl rfl)
    fr25 (by rw [hst25, Thread.curFrame_append_singleton]) id10 ba10 sz8 al8 id1 ba1 sz8 al8
    hba1 hal1 hinb1 (.Int (Int.ofNat (20 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp10_26 Hlp1_26 Hun10 Hp1 Hinb1 []
  · iintro %_ _; imodintro; itrivial
  iintro Hp10 Hmut1' %st26 %hst26
  rcases borrows_main_frame hst26 hst25 hfn25 hlocs25 with ⟨fr26, hst26_eq, hfn26, hlocs26⟩
  ihave #Hlp9_27 := borrows_main_mkLp fr26 9 id9 ba9 refMutU64Ty sz8 al8 hfn26
    ((hmfn 9).trans ((borrows_mainMfn_locals 9).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hlocs26 (by simp) $$ Hinfo9
  ihave #Hlp10_27 := borrows_main_mkLp fr26 10 id10 ba10 refMutU64Ty sz8 al8 hfn26
    ((hmfn 10).trans ((borrows_mainMfn_locals 10).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hlocs26 (by simp) $$ Hinfo10
  iapply (borrows_step_reborrow_mut_u64 hbundle hprog hcb 9 10 .TwoPhaseMut (Or.inr rfl)
    fr26 (by rw [hst26_eq, Thread.curFrame_append_singleton]) id9 ba9 sz8 al8 id10 ba10 sz8 al8
    (stackPlace id1 ba1) (.Int (Int.ofNat (20 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp9_27 Hlp10_27 Hun9 Hp10 Hmut1'
  iintro Hp9 Hp10 Hmut1' %st27 %hst27
  rcases borrows_main_frame hst27 hst26_eq hfn26 hlocs26 with ⟨fr27, hst27_eq, hfn27, hlocs27⟩
  iapply (borrows_main_sl 11 refMutU64Ty sz8 al8 fr27 hst27_eq hfn27 hlocs27 (by rw [hctx_sb]; decide)
    ((hmfn 11).trans ((borrows_mainMfn_locals 11).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id11 %ba11 %fr28 %st28 %⟨_, _, _, hfn28, hlocs28, hst28⟩ Htok11 Hun11 #Hinfo11
  iapply (borrows_main_sl 12 refMutU64Ty sz8 al8 fr28 hst28 hfn28 hlocs28 (by rw [hctx_sb]; decide)
    ((hmfn 12).trans ((borrows_mainMfn_locals 12).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) borrows_refMutU64_layout hwf_rm rfl)
  iintro %id12 %ba12 %fr29 %st29 %⟨_, _, _, hfn29, hlocs29, hst29⟩ Htok12 Hun12 #Hinfo12
  ihave #Hlp12_30 := borrows_main_mkLp fr29 12 id12 ba12 refMutU64Ty sz8 al8 hfn29
    ((hmfn 12).trans ((borrows_mainMfn_locals 12).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) hlocs29 (by simp) $$ Hinfo12
  ihave #Hlp2_30 := borrows_main_mkLp fr29 2 id2 ba2 u64Ty sz8 al8 hfn29
    ((hmfn 2).trans ((borrows_mainMfn_locals 2).2.1 (Or.inr (Or.inl rfl)))) hlocs29 (by simp) $$ Hinfo2
  iapply (borrows_step_borrow_mut_local_u64 hbundle hprog hcb 12 2 .Mut (Or.inl rfl)
    fr29 (by rw [hst29, Thread.curFrame_append_singleton]) id12 ba12 sz8 al8 id2 ba2 sz8 al8
    hba2 hal2 hinb2 (.Int (Int.ofNat (10 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp12_30 Hlp2_30 Hun12 Hp2 Hinb2 []
  · iintro %_ _; imodintro; itrivial
  iintro Hp12 Hmut2' %st30 %hst30
  rcases borrows_main_frame hst30 hst29 hfn29 hlocs29 with ⟨fr30, hst30_eq, hfn30, hlocs30⟩
  ihave #Hlp11_31 := borrows_main_mkLp fr30 11 id11 ba11 refMutU64Ty sz8 al8 hfn30
    ((hmfn 11).trans ((borrows_mainMfn_locals 11).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hlocs30 (by simp) $$ Hinfo11
  ihave #Hlp12_31 := borrows_main_mkLp fr30 12 id12 ba12 refMutU64Ty sz8 al8 hfn30
    ((hmfn 12).trans ((borrows_mainMfn_locals 12).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) hlocs30 (by simp) $$ Hinfo12
  iapply (borrows_step_reborrow_mut_u64 hbundle hprog hcb 11 12 .TwoPhaseMut (Or.inr rfl)
    fr30 (by rw [hst30_eq, Thread.curFrame_append_singleton]) id11 ba11 sz8 al8 id12 ba12 sz8 al8
    (stackPlace id2 ba2) (.Int (Int.ofNat (10 : UInt64).toNat)) (fun _ => iprop(emp))) $$ Hlp11_31 Hlp12_31 Hun11 Hp12 Hmut2'
  iintro Hp11 Hp12 Hmut2' %st31 %hst31
  rcases borrows_main_frame hst31 hst30_eq hfn30 hlocs30 with ⟨fr31, hst31_eq, hfn31, hlocs31⟩
  -- [31] L8 := inc_chosen(true, Move L9, Move L11) -> L1=21, L2=10
  ihave #Hlp9_32 := borrows_main_mkLp fr31 9 id9 ba9 refMutU64Ty sz8 al8 hfn31
    ((hmfn 9).trans ((borrows_mainMfn_locals 9).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hlocs31 (by simp) $$ Hinfo9
  ihave #Hlp11_32 := borrows_main_mkLp fr31 11 id11 ba11 refMutU64Ty sz8 al8 hfn31
    ((hmfn 11).trans ((borrows_mainMfn_locals 11).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hlocs31 (by simp) $$ Hinfo11
  iapply (borrows_step_call_inc_chosen_true hbundle hprog hk hp htbl hmenv hfn_dom0 8 9 11 id8 id9 id11
    ba8 ba9 ba11 sz0 sz8 sz8 al0 al8 al8 (stackPlace id1 ba1) (stackPlace id2 ba2) 20 10 (by decide)
    rfl rfl rfl rfl (fun _ => iprop(emp)) (fun _ => iprop(emp)) fr31
    (by rw [hst31_eq, Thread.curFrame_append_singleton]) (by rw [hst31_eq, List.getLast?_concat])
    ((hmfn 8).trans ((borrows_mainMfn_locals 8).1 (Or.inr (Or.inr (Or.inl rfl))))) (hlocs31.get (by simp))) $$
    Hlp9_32 Hlp11_32 Hun8 Hp9 Hmut1' Hp11 Hmut2'
  iintro Hp8 Hun9 Hun11 Hmut1' Hmut2' %st32 %hst32
  rcases borrows_main_frame hst32 hst31_eq hfn31 hlocs31 with ⟨fr32, hst32_eq, hfn32, hlocs32⟩
  -- [32..36] SD 11, 9, 12, 10, 8; end borrows
  iapply (borrows_main_sd_uninit 11 refMutU64Ty sz8 al8 fr32 hst32_eq hfn32 hlocs32 (by rw [hctx_sb]; decide)
    ((hmfn 11).trans ((borrows_mainMfn_locals 11).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) borrows_refMutU64_layout hwf_rm id11 ba11 (by simp))
  isplitl [Htok11]; · iexact Htok11
  isplitl [Hun11]; · iexact Hun11
  iintro %fr33 %st33 %⟨hfn33, hlocs33, hst33⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs33
  iapply (borrows_main_sd_uninit 9 refMutU64Ty sz8 al8 fr33 hst33 hfn33 hlocs33 (by rw [hctx_sb]; decide)
    ((hmfn 9).trans ((borrows_mainMfn_locals 9).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) borrows_refMutU64_layout hwf_rm id9 ba9 (by simp))
  isplitl [Htok9]; · iexact Htok9
  isplitl [Hun9]; · iexact Hun9
  iintro %fr34 %st34 %⟨hfn34, hlocs34, hst34⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs34
  iapply (borrows_main_sd_live 12 refMutU64Ty sz8 al8 fr34 hst34 hfn34 hlocs34 (by rw [hctx_sb]; decide)
    ((hmfn 12).trans ((borrows_mainMfn_locals 12).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) borrows_refMutU64_layout hwf_rm
    id12 ba12 (.Ptr (stackPlace id2 ba2).ptr) (by simp))
  isplitl [Htok12]; · iexact Htok12
  isplitl [Hp12]; · iexact Hp12
  iintro %fr35 %st35 %⟨hfn35, hlocs35, hst35⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs35
  iapply (borrows_main_sd_live 10 refMutU64Ty sz8 al8 fr35 hst35 hfn35 hlocs35 (by rw [hctx_sb]; decide)
    ((hmfn 10).trans ((borrows_mainMfn_locals 10).2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) borrows_refMutU64_layout hwf_rm
    id10 ba10 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok10]; · iexact Htok10
  isplitl [Hp10]; · iexact Hp10
  iintro %fr36 %st36 %⟨hfn36, hlocs36, hst36⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs36
  iapply (borrows_main_sd_live 8 unitTy sz0 al0 fr36 hst36 hfn36 hlocs36 (by rw [hctx_sb]; decide)
    ((hmfn 8).trans ((borrows_mainMfn_locals 8).1 (Or.inr (Or.inr (Or.inl rfl))))) borrows_unit_layout hwf_unit
    id8 ba8 unitValue (by simp))
  isplitl [Htok8]; · iexact Htok8
  isplitl [Hp8]; · iexact Hp8
  iintro %fr37 %st37 %⟨hfn37, hlocs37, hst37⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs37
  iunfold borrowsMutRefD at Hmut1'; iunfold mutRefHandle at Hmut1'
  iunfold borrowsMutRefD at Hmut2'; iunfold mutRefHandle at Hmut2'
  icases Hmut1' with ⟨⟨Hp1, _⟩, _⟩; icases Hmut2' with ⟨⟨Hp2, _⟩, _⟩
  irevert Hp1; rw [show (20 + 1 : UInt64) = 21 from rfl]; iintro Hp1
  iapply Hcont $$ %id29 %id31 %id1 %id2 %ba29 %ba31 %ba1 %ba2 %fr37 %st37 []
    Htok29 Hun29 Hinfo29 Htok31 Hun31 Hinfo31 Htok1 Hp1 Hinfo1 Htok2 Hp2 Hinfo2
  ipureintro
  exact ⟨hba29, hal29, hinb29, hba31, hal31, hinb31, hba1, hal1, hinb1, hba2, hal2, hinb2, hfn37, hlocs37, hst37⟩

private theorem main_step_37_61 {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle)
    (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hmfn_eq : ctx.mfn = mainMfn) (hctx_sb : ctx.sb.argCount = 0)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {tail : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st0 : AstState X86_64 ctx ci (mainStmts37_61 ++ tail)}
    (fr0 : StackFrame (BasicMem X86_64)) (ret_id id29 id31 id1 id2 : AllocId)
    (ret_ba ba29 ba31 ba1 ba2 : Address)
    (hst0 : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up })
    (hfn0 : fr0.func = ctx.mfn)
    (hlocs0 : MainLocals fr0.locals [(⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩),
      (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩), (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩),
      (⟨mkName 0⟩, ⟨ret_ba, some (ret_id, ())⟩)]) :
    alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 -∗
    alloc_info (T := X86_64) id2 .Stack ba2 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat (21 : UInt64).toNat)) u64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat (10 : UInt64).toNat)) u64Ty -∗
    ((∀ (id13 id19 : AllocId) (ba13 ba19 : Address) fr25 (st25 : AstState X86_64 ctx ci tail),
      ⌜fr25.func = ctx.mfn ∧
        MainLocals fr25.locals [(⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩),
          (⟨mkName 13⟩, ⟨ba13, some (id13, ())⟩),
          (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩),
          (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩), (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩),
          (⟨mkName 0⟩, ⟨ret_ba, some (ret_id, ())⟩)] ∧
        st25.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr25], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat (21 : UInt64).toNat)) u64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat (10 : UInt64).toNat)) u64Ty -∗
      stackSlotTok X86_64 id13 .Stack ba13 sz16 al8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id13 ba13) (.own 1)
        (.Tuple [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (21 : UInt64).toNat)]) pairU64Ty -∗
      alloc_info (T := X86_64) id13 .Stack ba13 sz16 al8 -∗
      stackSlotTok X86_64 id19 .Stack ba19 sz8 al8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id19 ba19) (.own 1) (.Int (Int.ofNat (31 : UInt64).toNat)) u64Ty -∗
      alloc_info (T := X86_64) id19 .Stack ba19 sz8 al8 -∗
      LAstWP ctx ci TermPost ci.entryMask tail post st25) -∗
      LAstWP ctx ci TermPost ci.entryMask (mainStmts37_61 ++ tail) post st0) := by
  iintro #Hinfo1 #Hinfo2 Hp1 Hp2 Hcont
  have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨hk, hp⟩
  have hmfn : ∀ n, ctx.mfn.locals.get ⟨mkName n⟩ = mainMfn.locals.get ⟨mkName n⟩ := fun _ => by rw [hmfn_eq]
  have hwf_u64 : u64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_u64_wf _
  have hwf_pair : pairU64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_pairU64_wf _
  have hwf_unit : unitTy.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_unit_wf _
  have hwf_rmp : refMutPairU64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_refMutPairU64_wf _
  have hwf_rsp : refShrPairU64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_refShrPairU64_wf _
  dsimp only [mainStmts37_61, List.cons_append, List.nil_append] at st0 ⊢
  -- [37..44] SL 13, 14, L14 := Copy L1, SL 15, L15 := Copy L2, L13 := Pair(L14, L15), SD 15, 14
  iapply (borrows_main_sl 13 pairU64Ty sz16 al8 fr0 hst0 hfn0 hlocs0 (by rw [hctx_sb]; decide)
    ((hmfn 13).trans ((borrows_mainMfn_locals 13).2.2.2.1 rfl)) borrows_pairU64_layout hwf_pair rfl)
  iintro %id13 %ba13 %fr1 %st1 %⟨hba13, hal13, hinb13, hfn1, hlocs1, hst1⟩ Htok13 Hun13 #Hinfo13
  iapply (borrows_main_sl 14 u64Ty sz8 al8 fr1 hst1 hfn1 hlocs1 (by rw [hctx_sb]; decide)
    ((hmfn 14).trans ((borrows_mainMfn_locals 14).2.1 (Or.inr (Or.inr (Or.inl rfl))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id14 %ba14 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2⟩ Htok14 Hun14 #Hinfo14
  ihave #Hlp14_2 := borrows_main_mkLp fr2 14 id14 ba14 u64Ty sz8 al8 hfn2
    ((hmfn 14).trans ((borrows_mainMfn_locals 14).2.1 (Or.inr (Or.inr (Or.inl rfl))))) hlocs2 (by simp) $$ Hinfo14
  ihave #Hlp1_2 := borrows_main_mkLp fr2 1 id1 ba1 u64Ty sz8 al8 hfn2
    ((hmfn 1).trans ((borrows_mainMfn_locals 1).2.1 (Or.inl rfl))) hlocs2 (by simp) $$ Hinfo1
  iapply (borrows_step_copyLocal_u64 hbundle hprog hcb 14 1 true fr2 (by rw [hst2, Thread.curFrame_append_singleton])
    id14 ba14 sz8 al8 id1 ba1 sz8 al8 (Int.ofNat (21 : UInt64).toNat) (borrows_u64_canRepresent _ (21 : UInt64).toBitVec.isLt)) $$
    Hlp14_2 Hlp1_2 Hun14 Hp1
  iintro Hp14 Hp1 %st3 %hst3
  rcases borrows_main_frame hst3 hst2 hfn2 hlocs2 with ⟨fr3, hst3_eq, hfn3, hlocs3⟩
  iapply (borrows_main_sl 15 u64Ty sz8 al8 fr3 hst3_eq hfn3 hlocs3 (by rw [hctx_sb]; decide)
    ((hmfn 15).trans ((borrows_mainMfn_locals 15).2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id15 %ba15 %fr4 %st4 %⟨_, _, _, hfn4, hlocs4, hst4⟩ Htok15 Hun15 #Hinfo15
  ihave #Hlp15_4 := borrows_main_mkLp fr4 15 id15 ba15 u64Ty sz8 al8 hfn4
    ((hmfn 15).trans ((borrows_mainMfn_locals 15).2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hlocs4 (by simp) $$ Hinfo15
  ihave #Hlp2_4 := borrows_main_mkLp fr4 2 id2 ba2 u64Ty sz8 al8 hfn4
    ((hmfn 2).trans ((borrows_mainMfn_locals 2).2.1 (Or.inr (Or.inl rfl)))) hlocs4 (by simp) $$ Hinfo2
  iapply (borrows_step_copyLocal_u64 hbundle hprog hcb 15 2 true fr4 (by rw [hst4, Thread.curFrame_append_singleton])
    id15 ba15 sz8 al8 id2 ba2 sz8 al8 (Int.ofNat (10 : UInt64).toNat) (borrows_u64_canRepresent _ (10 : UInt64).toBitVec.isLt)) $$
    Hlp15_4 Hlp2_4 Hun15 Hp2
  iintro Hp15 Hp2 %st5 %hst5
  rcases borrows_main_frame hst5 hst4 hfn4 hlocs4 with ⟨fr5, hst5_eq, hfn5, hlocs5⟩
  ihave #Hlp13_5 := borrows_main_mkLp fr5 13 id13 ba13 pairU64Ty sz16 al8 hfn5
    ((hmfn 13).trans ((borrows_mainMfn_locals 13).2.2.2.1 rfl)) hlocs5 (by simp) $$ Hinfo13
  ihave #Hlp14_5 := borrows_main_mkLp fr5 14 id14 ba14 u64Ty sz8 al8 hfn5
    ((hmfn 14).trans ((borrows_mainMfn_locals 14).2.1 (Or.inr (Or.inr (Or.inl rfl))))) hlocs5 (by simp) $$ Hinfo14
  ihave #Hlp15_5 := borrows_main_mkLp fr5 15 id15 ba15 u64Ty sz8 al8 hfn5
    ((hmfn 15).trans ((borrows_mainMfn_locals 15).2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hlocs5 (by simp) $$ Hinfo15
  iapply (borrows_step_aggr_pairU64 hbundle hprog hcb hmenv 13 14 15 21 10 fr5 (by rw [hst5_eq, Thread.curFrame_append_singleton])
    id13 ba13 sz16 al8 id14 ba14 sz8 al8 id15 ba15 sz8 al8) $$ Hlp13_5 Hlp14_5 Hlp15_5 Hun13 Hp14 Hp15
  iintro Hp13 Hun14 Hun15 %st6 %hst6
  rcases borrows_main_frame hst6 hst5_eq hfn5 hlocs5 with ⟨fr6, hst6_eq, hfn6, hlocs6⟩
  iapply (borrows_main_sd_uninit 15 u64Ty sz8 al8 fr6 hst6_eq hfn6 hlocs6 (by rw [hctx_sb]; decide)
    ((hmfn 15).trans ((borrows_mainMfn_locals 15).2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) borrows_u64_layout hwf_u64 id15 ba15 (by simp))
  isplitl [Htok15]; · iexact Htok15
  isplitl [Hun15]; · iexact Hun15
  iintro %fr7 %st7 %⟨hfn7, hlocs7, hst7⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs7
  iapply (borrows_main_sd_uninit 14 u64Ty sz8 al8 fr7 hst7 hfn7 hlocs7 (by rw [hctx_sb]; decide)
    ((hmfn 14).trans ((borrows_mainMfn_locals 14).2.1 (Or.inr (Or.inr (Or.inl rfl))))) borrows_u64_layout hwf_u64 id14 ba14 (by simp))
  isplitl [Htok14]; · iexact Htok14
  isplitl [Hun14]; · iexact Hun14
  iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs8
  -- [45..53] SL 16, 17, 18, L18 := &mut L13, L17 := &2ph *L18, L16 := swap_pair<u64>(Move L17), SD 17, 18, 16
  iapply (borrows_main_sl 16 unitTy sz0 al0 fr8 hst8 hfn8 hlocs8 (by rw [hctx_sb]; decide)
    ((hmfn 16).trans ((borrows_mainMfn_locals 16).1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) borrows_unit_layout hwf_unit rfl)
  iintro %id16 %ba16 %fr9 %st9 %⟨_, _, _, hfn9, hlocs9, hst9⟩ Htok16 Hun16 #Hinfo16
  iapply (borrows_main_sl 17 refMutPairU64Ty sz8 al8 fr9 hst9 hfn9 hlocs9 (by rw [hctx_sb]; decide)
    ((hmfn 17).trans ((borrows_mainMfn_locals 17).2.2.2.2.1 (Or.inl rfl))) borrows_refMutPairU64_layout hwf_rmp rfl)
  iintro %id17 %ba17 %fr10 %st10 %⟨_, _, _, hfn10, hlocs10, hst10⟩ Htok17 Hun17 #Hinfo17
  iapply (borrows_main_sl 18 refMutPairU64Ty sz8 al8 fr10 hst10 hfn10 hlocs10 (by rw [hctx_sb]; decide)
    ((hmfn 18).trans ((borrows_mainMfn_locals 18).2.2.2.2.1 (Or.inr rfl))) borrows_refMutPairU64_layout hwf_rmp rfl)
  iintro %id18 %ba18 %fr11 %st11 %⟨_, _, _, hfn11, hlocs11, hst11⟩ Htok18 Hun18 #Hinfo18
  ihave #Hinb13_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id13 .Stack ba13 sz16 al8 $$ Hinfo13
  ihave #Hinb13 : live_place_inbounds X86_64 (stackPlace id13 ba13) sz16 $$ []
  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb13_raw
  ihave #Hlp18_11 := borrows_main_mkLp fr11 18 id18 ba18 refMutPairU64Ty sz8 al8 hfn11
    ((hmfn 18).trans ((borrows_mainMfn_locals 18).2.2.2.2.1 (Or.inr rfl))) hlocs11 (by simp) $$ Hinfo18
  ihave #Hlp13_11 := borrows_main_mkLp fr11 13 id13 ba13 pairU64Ty sz16 al8 hfn11
    ((hmfn 13).trans ((borrows_mainMfn_locals 13).2.2.2.1 rfl)) hlocs11 (by simp) $$ Hinfo13
  iapply (borrows_step_borrow_mut_local_pairU64 hbundle hprog hcb hmenv 18 13 .Mut (Or.inl rfl)
    fr11 (by rw [hst11, Thread.curFrame_append_singleton]) id18 ba18 sz8 al8 id13 ba13 sz16 al8
    hba13 hal13 hinb13 (.Tuple [.Int (Int.ofNat (21 : UInt64).toNat), .Int (Int.ofNat (10 : UInt64).toNat)]) (fun _ => iprop(emp))) $$
    Hlp18_11 Hlp13_11 Hun18 Hp13 Hinb13 []
  · iintro %_ _; imodintro; itrivial
  iintro Hp18 Hmut13 %st12 %hst12
  rcases borrows_main_frame hst12 hst11 hfn11 hlocs11 with ⟨fr12, hst12_eq, hfn12, hlocs12⟩
  ihave #Hlp17_12 := borrows_main_mkLp fr12 17 id17 ba17 refMutPairU64Ty sz8 al8 hfn12
    ((hmfn 17).trans ((borrows_mainMfn_locals 17).2.2.2.2.1 (Or.inl rfl))) hlocs12 (by simp) $$ Hinfo17
  ihave #Hlp18_12 := borrows_main_mkLp fr12 18 id18 ba18 refMutPairU64Ty sz8 al8 hfn12
    ((hmfn 18).trans ((borrows_mainMfn_locals 18).2.2.2.2.1 (Or.inr rfl))) hlocs12 (by simp) $$ Hinfo18
  iapply (borrows_step_reborrow_mut_pairU64 hbundle hprog hcb hmenv 17 18 .TwoPhaseMut (Or.inr rfl)
    fr12 (by rw [hst12_eq, Thread.curFrame_append_singleton]) id17 ba17 sz8 al8 id18 ba18 sz8 al8
    (stackPlace id13 ba13) (.Tuple [.Int (Int.ofNat (21 : UInt64).toNat), .Int (Int.ofNat (10 : UInt64).toNat)]) (fun _ => iprop(emp))) $$
    Hlp17_12 Hlp18_12 Hun17 Hp18 Hmut13
  iintro Hp17 Hp18 Hmut13 %st13 %hst13
  rcases borrows_main_frame hst13 hst12_eq hfn12 hlocs12 with ⟨fr13, hst13_eq, hfn13, hlocs13⟩
  ihave #Hlp17_13 := borrows_main_mkLp fr13 17 id17 ba17 refMutPairU64Ty sz8 al8 hfn13
    ((hmfn 17).trans ((borrows_mainMfn_locals 17).2.2.2.2.1 (Or.inl rfl))) hlocs13 (by simp) $$ Hinfo17
  iapply (borrows_step_call_swap_pair_u64 hbundle hprog hk hp htbl hmenv hfn_dom0 16 17 id16 id17 ba16 ba17 sz0 sz8 al0 al8
    (stackPlace id13 ba13) 21 10 rfl rfl hal13 hinb13 hba13 (fun _ => iprop(emp)) fr13
    (by rw [hst13_eq, Thread.curFrame_append_singleton]) (by rw [hst13_eq, List.getLast?_concat])
    ((hmfn 16).trans ((borrows_mainMfn_locals 16).1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (hlocs13.get (by simp))) $$
    Hlp17_13 Hun16 Hp17 Hmut13
  iintro Hp16 Hun17 Hmut13 %st14 %hst14
  rcases borrows_main_frame hst14 hst13_eq hfn13 hlocs13 with ⟨fr14, hst14_eq, hfn14, hlocs14⟩
  iapply (borrows_main_sd_uninit 17 refMutPairU64Ty sz8 al8 fr14 hst14_eq hfn14 hlocs14 (by rw [hctx_sb]; decide)
    ((hmfn 17).trans ((borrows_mainMfn_locals 17).2.2.2.2.1 (Or.inl rfl))) borrows_refMutPairU64_layout hwf_rmp id17 ba17 (by simp))
  isplitl [Htok17]; · iexact Htok17
  isplitl [Hun17]; · iexact Hun17
  iintro %fr15 %st15 %⟨hfn15, hlocs15, hst15⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs15
  iapply (borrows_main_sd_live 18 refMutPairU64Ty sz8 al8 fr15 hst15 hfn15 hlocs15 (by rw [hctx_sb]; decide)
    ((hmfn 18).trans ((borrows_mainMfn_locals 18).2.2.2.2.1 (Or.inr rfl))) borrows_refMutPairU64_layout hwf_rmp
    id18 ba18 (.Ptr (stackPlace id13 ba13).ptr) (by simp))
  isplitl [Htok18]; · iexact Htok18
  isplitl [Hp18]; · iexact Hp18
  iintro %fr16 %st16 %⟨hfn16, hlocs16, hst16⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs16
  iapply (borrows_main_sd_live 16 unitTy sz0 al0 fr16 hst16 hfn16 hlocs16 (by rw [hctx_sb]; decide)
    ((hmfn 16).trans ((borrows_mainMfn_locals 16).1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) borrows_unit_layout hwf_unit
    id16 ba16 unitValue (by simp))
  isplitl [Htok16]; · iexact Htok16
  isplitl [Hp16]; · iexact Hp16
  iintro %fr17 %st17 %⟨hfn17, hlocs17, hst17⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs17
  iunfold borrowsMutRefD at Hmut13; iunfold mutRefHandle at Hmut13
  icases Hmut13 with ⟨⟨Hp13, _⟩, _⟩
  -- [54..61] SL 19, 20, 21, L21 := &L13, L20 := &*L21, L19 := split_shared_sum(Move L20), SD 20, 21
  iapply (borrows_main_sl 19 u64Ty sz8 al8 fr17 hst17 hfn17 hlocs17 (by rw [hctx_sb]; decide)
    ((hmfn 19).trans ((borrows_mainMfn_locals 19).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id19 %ba19 %fr18 %st18 %⟨_, _, _, hfn18, hlocs18, hst18⟩ Htok19 Hun19 #Hinfo19
  iapply (borrows_main_sl 20 refShrPairU64Ty sz8 al8 fr18 hst18 hfn18 hlocs18 (by rw [hctx_sb]; decide)
    ((hmfn 20).trans ((borrows_mainMfn_locals 20).2.2.2.2.2.1 (Or.inl rfl))) borrows_refShrPairU64_layout hwf_rsp rfl)
  iintro %id20 %ba20 %fr19 %st19 %⟨_, _, _, hfn19, hlocs19, hst19⟩ Htok20 Hun20 #Hinfo20
  iapply (borrows_main_sl 21 refShrPairU64Ty sz8 al8 fr19 hst19 hfn19 hlocs19 (by rw [hctx_sb]; decide)
    ((hmfn 21).trans ((borrows_mainMfn_locals 21).2.2.2.2.2.1 (Or.inr rfl))) borrows_refShrPairU64_layout hwf_rsp rfl)
  iintro %id21 %ba21 %fr20 %st20 %⟨_, _, _, hfn20, hlocs20, hst20⟩ Htok21 Hun21 #Hinfo21
  ihave #Hlp21_20 := borrows_main_mkLp fr20 21 id21 ba21 refShrPairU64Ty sz8 al8 hfn20
    ((hmfn 21).trans ((borrows_mainMfn_locals 21).2.2.2.2.2.1 (Or.inr rfl))) hlocs20 (by simp) $$ Hinfo21
  ihave #Hlp13_20 := borrows_main_mkLp fr20 13 id13 ba13 pairU64Ty sz16 al8 hfn20
    ((hmfn 13).trans ((borrows_mainMfn_locals 13).2.2.2.1 rfl)) hlocs20 (by simp) $$ Hinfo13
  iapply (borrows_step_borrow_shr_local_pairU64 hbundle hprog hcb hmenv 21 13 fr20
    (by rw [hst20, Thread.curFrame_append_singleton]) id21 ba21 sz8 al8 id13 ba13 sz16 al8
    hba13 hal13 hinb13 (.own 1) (.Tuple [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (21 : UInt64).toNat)])) $$
    Hlp21_20 Hlp13_20 Hun21 Hp13 Hinb13
  iintro Hp21 Hp13 %st21 %hst21
  rcases borrows_main_frame hst21 hst20 hfn20 hlocs20 with ⟨fr21, hst21_eq, hfn21, hlocs21⟩
  ihave #Hlp20_21 := borrows_main_mkLp fr21 20 id20 ba20 refShrPairU64Ty sz8 al8 hfn21
    ((hmfn 20).trans ((borrows_mainMfn_locals 20).2.2.2.2.2.1 (Or.inl rfl))) hlocs21 (by simp) $$ Hinfo20
  ihave #Hlp21_21 := borrows_main_mkLp fr21 21 id21 ba21 refShrPairU64Ty sz8 al8 hfn21
    ((hmfn 21).trans ((borrows_mainMfn_locals 21).2.2.2.2.2.1 (Or.inr rfl))) hlocs21 (by simp) $$ Hinfo21
  iapply (borrows_step_reborrow_shr_pairU64 hbundle hprog hcb hmenv 20 21 fr21
    (by rw [hst21_eq, Thread.curFrame_append_singleton]) id20 ba20 sz8 al8 id21 ba21 sz8 al8
    (stackPlace id13 ba13) (.own 1) (.Tuple [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (21 : UInt64).toNat)])) $$
    Hlp20_21 Hlp21_21 Hun20 Hp21 Hp13 Hinb13
  iintro Hp20 Hp21 Hp13 %st22 %hst22
  rcases borrows_main_frame hst22 hst21_eq hfn21 hlocs21 with ⟨fr22, hst22_eq, hfn22, hlocs22⟩
  ihave #Hlp20_22 := borrows_main_mkLp fr22 20 id20 ba20 refShrPairU64Ty sz8 al8 hfn22
    ((hmfn 20).trans ((borrows_mainMfn_locals 20).2.2.2.2.2.1 (Or.inl rfl))) hlocs22 (by simp) $$ Hinfo20
  iapply (borrows_step_call_split_shared_sum hbundle hprog hk hp htbl hmenv hfn_dom0 19 20 id19 id20
    ba19 ba20 sz8 sz8 al8 al8 (.own 1) (stackPlace id13 ba13) 10 21 (by decide) rfl rfl hba13 hal13 hinb13 fr22
    (by rw [hst22_eq, Thread.curFrame_append_singleton]) (by rw [hst22_eq, List.getLast?_concat])
    ((hmfn 19).trans ((borrows_mainMfn_locals 19).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (hlocs22.get (by simp))) $$
    Hlp20_22 Hun19 Hp20 Hp13 Hinb13
  iintro Hp19 Hun20 Hp13 %st23 %hst23
  rcases borrows_main_frame hst23 hst22_eq hfn22 hlocs22 with ⟨fr23, hst23_eq, hfn23, hlocs23⟩
  iapply (borrows_main_sd_uninit 20 refShrPairU64Ty sz8 al8 fr23 hst23_eq hfn23 hlocs23 (by rw [hctx_sb]; decide)
    ((hmfn 20).trans ((borrows_mainMfn_locals 20).2.2.2.2.2.1 (Or.inl rfl))) borrows_refShrPairU64_layout hwf_rsp id20 ba20 (by simp))
  isplitl [Htok20]; · iexact Htok20
  isplitl [Hun20]; · iexact Hun20
  iintro %fr24 %st24 %⟨hfn24, hlocs24, hst24⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs24
  iapply (borrows_main_sd_live 21 refShrPairU64Ty sz8 al8 fr24 hst24 hfn24 hlocs24 (by rw [hctx_sb]; decide)
    ((hmfn 21).trans ((borrows_mainMfn_locals 21).2.2.2.2.2.1 (Or.inr rfl))) borrows_refShrPairU64_layout hwf_rsp
    id21 ba21 (.Ptr (stackPlace id13 ba13).ptr) (by simp))
  isplitl [Htok21]; · iexact Htok21
  isplitl [Hp21]; · iexact Hp21
  iintro %fr25 %st25 %⟨hfn25, hlocs25, hst25⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs25
  irevert Hp19; rw [show (10 + 21 : UInt64) = 31 from rfl]; iintro Hp19
  iapply Hcont $$ %id13 %id19 %ba13 %ba19 %fr25 %st25 [] Hp1 Hp2 Htok13 Hp13 Hinfo13 Htok19 Hp19 Hinfo19
  ipureintro; exact ⟨hfn25, hlocs25, hst25⟩

private theorem main_step_62_101 {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle)
    (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hmfn_eq : ctx.mfn = mainMfn) (hctx_sb : ctx.sb.argCount = 0)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hret_ty_eq : ci.callee_ret_ty = unitTy)
    {st0 : AstState X86_64 ctx ci mainStmts62_101}
    (fr0 : StackFrame (BasicMem X86_64))
    (ret_id id29 id31 id1 id2 id13 id19 : AllocId)
    (ret_ba ba29 ba31 ba1 ba2 ba13 ba19 : Address)
    (hba29 : 0 < ba29) (hal29 : al8.isAligned ba29 = true)
    (hinb29 : SpecInt.inBounds (ba29 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hba31 : 0 < ba31) (hal31 : al8.isAligned ba31 = true)
    (hinb31 : SpecInt.inBounds (ba31 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hst0 : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up })
    (hfn0 : fr0.func = ctx.mfn)
    (hlocs0 : MainLocals fr0.locals [(⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩),
      (⟨mkName 13⟩, ⟨ba13, some (id13, ())⟩),
      (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩),
      (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩), (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩),
      (⟨mkName 0⟩, ⟨ret_ba, some (ret_id, ())⟩)]) :
    stackSlotTok X86_64 ret_id .Stack ret_ba sz0 al0 -∗
    live_place_pts_uninit X86_64 pc0.env { ptr := (⟨ret_ba, some (ret_id, ())⟩ : ThinPointer _).widen none, aligned := true }
      (.own 1) unitTy -∗
    alloc_info (T := X86_64) ret_id .Stack ret_ba sz0 al0 -∗
    stackSlotTok X86_64 id29 .Stack ba29 sz16 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id29 ba29) (.own 1) tupleU64BoolTy -∗
    alloc_info (T := X86_64) id29 .Stack ba29 sz16 al8 -∗
    stackSlotTok X86_64 id31 .Stack ba31 sz16 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id31 ba31) (.own 1) tupleU64BoolTy -∗
    alloc_info (T := X86_64) id31 .Stack ba31 sz16 al8 -∗
    stackSlotTok X86_64 id1 .Stack ba1 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat (21 : UInt64).toNat)) u64Ty -∗
    stackSlotTok X86_64 id2 .Stack ba2 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat (10 : UInt64).toNat)) u64Ty -∗
    stackSlotTok X86_64 id13 .Stack ba13 sz16 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id13 ba13) (.own 1)
      (.Tuple [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (21 : UInt64).toNat)]) pairU64Ty -∗
    stackSlotTok X86_64 id19 .Stack ba19 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id19 ba19) (.own 1) (.Int (Int.ofNat (31 : UInt64).toNat)) u64Ty -∗
    alloc_info (T := X86_64) id19 .Stack ba19 sz8 al8 -∗
    AstRetToken ctx ci TermPost ((mainSpec (GF := GF) pc0.env).Post ci.γt) -∗
    output_is pc0.env.stdout "" -∗
    output_is pc0.env.stderr "" -∗
    LAstWP ctx ci TermPost ci.entryMask mainStmts62_101 LAstPost.empty st0 := by
  iintro Htok0 Hun0 #Hinfo0 Htok29 Hun29 #Hinfo29 Htok31 Hun31 #Hinfo31 Htok1 Hp1 Htok2 Hp2 Htok13 Hp13
    Htok19 Hp19 #Hinfo19 Htok Hout Herr
  have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨hk, hp⟩
  have hmfn : ∀ n, ctx.mfn.locals.get ⟨mkName n⟩ = mainMfn.locals.get ⟨mkName n⟩ := fun _ => by rw [hmfn_eq]
  have hwf_u64 : u64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_u64_wf _
  have hwf_pair : pairU64Ty.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_pairU64_wf _
  have hwf_unit : unitTy.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_unit_wf _
  have hwf_maybe : maybeU64MonoTy.Wf X86_64 pc0.env.prog := by rw [hprog]; exact borrows_maybeU64Mono_wf _
  dsimp only [mainStmts62_101] at st0 ⊢
  -- [62..63] SL 22, L22 := mut_reborrow_loop(0, 5) = 5
  iapply (borrows_main_sl 22 u64Ty sz8 al8 fr0 hst0 hfn0 hlocs0 (by rw [hctx_sb]; decide)
    ((hmfn 22).trans ((borrows_mainMfn_locals 22).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id22 %ba22 %fr1 %st1 %⟨_, _, _, hfn1, hlocs1, hst1⟩ Htok22 Hun22 #Hinfo22
  iapply (borrows_step_call_mut_reborrow_loop hbundle hprog hk hp htbl hmenv hfn_dom0 22 id22 ba22 0 5 (by decide)
    fr1 (by rw [hst1, List.getLast?_concat])
    ((hmfn 22).trans ((borrows_mainMfn_locals 22).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    (hlocs1.get (by simp))) $$ Hun22
  iintro Hp22 %st2 %hst2
  irevert Hp22; rw [show (0 + 5 : UInt64) = 5 from rfl]; iintro Hp22
  rcases borrows_main_frame hst2 hst1 hfn1 hlocs1 with ⟨fr2, hst2_eq, hfn2, hlocs2⟩
  -- [64..68] SL 23, 24, L24 := Just(6), L23 := unwrap_or(Move L24, 0) = 6, SD 24
  iapply (borrows_main_sl 23 u64Ty sz8 al8 fr2 hst2_eq hfn2 hlocs2 (by rw [hctx_sb]; decide)
    ((hmfn 23).trans ((borrows_mainMfn_locals 23).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id23 %ba23 %fr3 %st3 %⟨_, _, _, hfn3, hlocs3, hst3⟩ Htok23 Hun23 #Hinfo23
  iapply (borrows_main_sl 24 maybeU64MonoTy sz16 al8 fr3 hst3 hfn3 hlocs3 (by rw [hctx_sb]; decide)
    ((hmfn 24).trans ((borrows_mainMfn_locals 24).2.2.2.2.2.2.1 rfl)) borrows_maybeU64Mono_layout hwf_maybe rfl)
  iintro %id24 %ba24 %fr4 %st4 %⟨_, _, _, hfn4, hlocs4, hst4⟩ Htok24 Hun24 #Hinfo24
  ihave #Hlp24_4 := borrows_main_mkLp fr4 24 id24 ba24 maybeU64MonoTy sz16 al8 hfn4
    ((hmfn 24).trans ((borrows_mainMfn_locals 24).2.2.2.2.2.2.1 rfl)) hlocs4 (by simp) $$ Hinfo24
  iapply (borrows_step_aggr_maybeU64_just hbundle hprog hcb hmenv 24 6 fr4 (by rw [hst4, Thread.curFrame_append_singleton])
    id24 ba24 sz16 al8) $$ Hlp24_4 Hun24
  iintro Hp24 %st5 %hst5
  rcases borrows_main_frame hst5 hst4 hfn4 hlocs4 with ⟨fr5, hst5_eq, hfn5, hlocs5⟩
  ihave #Hlp24_5 := borrows_main_mkLp fr5 24 id24 ba24 maybeU64MonoTy sz16 al8 hfn5
    ((hmfn 24).trans ((borrows_mainMfn_locals 24).2.2.2.2.2.2.1 rfl)) hlocs5 (by simp) $$ Hinfo24
  iapply (borrows_step_call_unwrap_or hbundle hprog hk hp htbl hmenv hfn_dom0 23 24 id23 id24 ba23 ba24 sz16 al8 (some 6) 0
    fr5 (by rw [hst5_eq, Thread.curFrame_append_singleton]) (by rw [hst5_eq, List.getLast?_concat])
    ((hmfn 23).trans ((borrows_mainMfn_locals 23).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    (hlocs5.get (by simp))) $$ Hlp24_5 Hun23 Hp24
  iintro Hp23 Hun24 %st6 %hst6
  rcases borrows_main_frame hst6 hst5_eq hfn5 hlocs5 with ⟨fr6, hst6_eq, hfn6, hlocs6⟩
  iapply (borrows_main_sd_uninit 24 maybeU64MonoTy sz16 al8 fr6 hst6_eq hfn6 hlocs6 (by rw [hctx_sb]; decide)
    ((hmfn 24).trans ((borrows_mainMfn_locals 24).2.2.2.2.2.2.1 rfl)) borrows_maybeU64Mono_layout hwf_maybe id24 ba24 (by simp))
  isplitl [Htok24]; · iexact Htok24
  isplitl [Hun24]; · iexact Hun24
  iintro %fr7 %st7 %⟨hfn7, hlocs7, hst7⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs7
  -- [69..79] SL 25, 26, 27, L27 := L19(31), SL 28, L28 := L22(5), L29 := 31 + 5, Assert, L26 := 36, SD 28, 27
  iapply (borrows_main_sl 25 u64Ty sz8 al8 fr7 hst7 hfn7 hlocs7 (by rw [hctx_sb]; decide)
    ((hmfn 25).trans ((borrows_mainMfn_locals 25).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id25 %ba25 %fr8 %st8 %⟨_, _, _, hfn8, hlocs8, hst8⟩ Htok25 Hun25 #Hinfo25
  iapply (borrows_main_sl 26 u64Ty sz8 al8 fr8 hst8 hfn8 hlocs8 (by rw [hctx_sb]; decide)
    ((hmfn 26).trans ((borrows_mainMfn_locals 26).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id26 %ba26 %fr9 %st9 %⟨_, _, _, hfn9, hlocs9, hst9⟩ Htok26 Hun26 #Hinfo26
  iapply (borrows_main_sl 27 u64Ty sz8 al8 fr9 hst9 hfn9 hlocs9 (by rw [hctx_sb]; decide)
    ((hmfn 27).trans ((borrows_mainMfn_locals 27).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id27 %ba27 %fr10 %st10 %⟨_, _, _, hfn10, hlocs10, hst10⟩ Htok27 Hun27 #Hinfo27
  ihave #Hlp27_10 := borrows_main_mkLp fr10 27 id27 ba27 u64Ty sz8 al8 hfn10
    ((hmfn 27).trans ((borrows_mainMfn_locals 27).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) hlocs10 (by simp) $$ Hinfo27
  ihave #Hlp19_10 := borrows_main_mkLp fr10 19 id19 ba19 u64Ty sz8 al8 hfn10
    ((hmfn 19).trans ((borrows_mainMfn_locals 19).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hlocs10 (by simp) $$ Hinfo19
  iapply (borrows_step_copyLocal_u64 hbundle hprog hcb 27 19 true fr10 (by rw [hst10, Thread.curFrame_append_singleton])
    id27 ba27 sz8 al8 id19 ba19 sz8 al8 (Int.ofNat (31 : UInt64).toNat) (borrows_u64_canRepresent _ (31 : UInt64).toBitVec.isLt)) $$
    Hlp27_10 Hlp19_10 Hun27 Hp19
  iintro Hp27 Hp19 %st11 %hst11
  rcases borrows_main_frame hst11 hst10 hfn10 hlocs10 with ⟨fr11, hst11_eq, hfn11, hlocs11⟩
  iapply (borrows_main_sl 28 u64Ty sz8 al8 fr11 hst11_eq hfn11 hlocs11 (by rw [hctx_sb]; decide)
    ((hmfn 28).trans ((borrows_mainMfn_locals 28).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id28 %ba28 %fr12 %st12 %⟨_, _, _, hfn12, hlocs12, hst12⟩ Htok28 Hun28 #Hinfo28
  ihave #Hlp28_12 := borrows_main_mkLp fr12 28 id28 ba28 u64Ty sz8 al8 hfn12
    ((hmfn 28).trans ((borrows_mainMfn_locals 28).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) hlocs12 (by simp) $$ Hinfo28
  ihave #Hlp22_12 := borrows_main_mkLp fr12 22 id22 ba22 u64Ty sz8 al8 hfn12
    ((hmfn 22).trans ((borrows_mainMfn_locals 22).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hlocs12 (by simp) $$ Hinfo22
  iapply (borrows_step_copyLocal_u64 hbundle hprog hcb 28 22 true fr12 (by rw [hst12, Thread.curFrame_append_singleton])
    id28 ba28 sz8 al8 id22 ba22 sz8 al8 (Int.ofNat (5 : UInt64).toNat) (borrows_u64_canRepresent _ (5 : UInt64).toBitVec.isLt)) $$
    Hlp28_12 Hlp22_12 Hun28 Hp22
  iintro Hp28 Hp22 %st13 %hst13
  rcases borrows_main_frame hst13 hst12 hfn12 hlocs12 with ⟨fr13, hst13_eq, hfn13, hlocs13⟩
  ihave #Hlp27_13 := borrows_main_mkLp fr13 27 id27 ba27 u64Ty sz8 al8 hfn13
    ((hmfn 27).trans ((borrows_mainMfn_locals 27).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) hlocs13 (by simp) $$ Hinfo27
  ihave #Hlp28_13 := borrows_main_mkLp fr13 28 id28 ba28 u64Ty sz8 al8 hfn13
    ((hmfn 28).trans ((borrows_mainMfn_locals 28).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) hlocs13 (by simp) $$ Hinfo28
  iapply (borrows_step_call_u64_add hbundle hprog hk hp htbl hmenv hfn_dom0 29 27 28 fr13 hst13_eq id29 ba29
    ((hmfn 29).trans ((borrows_mainMfn_locals 29).2.2.2.2.2.2.2 (Or.inl rfl))) (hlocs13.get (by simp))
    id27 ba27 sz8 al8 id28 ba28 sz8 al8 31 5) $$ Hlp27_13 Hlp28_13 Hun29 Hp27 Hp28
  iintro Hp29 Hp27 Hp28 %st14 %hst14
  rcases borrows_main_frame hst14 hst13_eq hfn13 hlocs13 with ⟨fr14, hst14_eq, hfn14, hlocs14⟩
  have hv29 : u64IntTy.bringInBounds (ovRaw .Add (31 : UInt64) 5) = Int.ofNat (36 : UInt64).toNat := by cbv
  have hb29 : (!u64IntTy.canRepresent (ovRaw .Add (31 : UInt64) 5)) = false := by cbv
  irevert Hp29; rw [hv29, hb29]; iintro Hp29
  ihave #Hinb29_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id29 .Stack ba29 sz16 al8 $$ Hinfo29
  ihave #Hinb29 : live_place_inbounds X86_64 (stackPlace id29 ba29) sz16 $$ []
  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb29_raw
  ihave #Hlp29_14 := borrows_main_mkLp fr14 29 id29 ba29 tupleU64BoolTy sz16 al8 hfn14
    ((hmfn 29).trans ((borrows_mainMfn_locals 29).2.2.2.2.2.2.2 (Or.inl rfl))) hlocs14 (by simp) $$ Hinfo29
  iapply (borrows_step_assert_tupleU64Bool_false hbundle hprog hcb 29 llbcTupleU64Bool mainUbBlk rfl rfl rfl
    fr14 (by rw [hst14_eq, Thread.curFrame_append_singleton]) id29 ba29 sz16 al8 (Int.ofNat (36 : UInt64).toNat)
    hba29 hal29 hinb29) $$ Hlp29_14 Hp29 Hinb29
  iintro Hp29 %st15 %hst15
  rcases borrows_main_frame hst15 hst14_eq hfn14 hlocs14 with ⟨fr15, hst15_eq, hfn15, hlocs15⟩
  ihave #Hlp26_15 := borrows_main_mkLp fr15 26 id26 ba26 u64Ty sz8 al8 hfn15
    ((hmfn 26).trans ((borrows_mainMfn_locals 26).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) hlocs15 (by simp) $$ Hinfo26
  ihave #Hlp29_15 := borrows_main_mkLp fr15 29 id29 ba29 tupleU64BoolTy sz16 al8 hfn15
    ((hmfn 29).trans ((borrows_mainMfn_locals 29).2.2.2.2.2.2.2 (Or.inl rfl))) hlocs15 (by simp) $$ Hinfo29
  iapply (borrows_step_localStore_field0_u64 hbundle hprog hcb 26 29 llbcTupleU64Bool true rfl rfl rfl
    fr15 (by rw [hst15_eq, Thread.curFrame_append_singleton]) id26 ba26 sz8 al8 id29 ba29 sz16 al8
    (Int.ofNat (36 : UInt64).toNat) false (borrows_u64_canRepresent _ (36 : UInt64).toBitVec.isLt) hba29 hal29 hinb29) $$
    Hlp26_15 Hlp29_15 Hun26 Hp29 Hinb29
  iintro Hp26 Hp29 %st16 %hst16
  rcases borrows_main_frame hst16 hst15_eq hfn15 hlocs15 with ⟨fr16, hst16_eq, hfn16, hlocs16⟩
  iapply (borrows_main_sd_live 28 u64Ty sz8 al8 fr16 hst16_eq hfn16 hlocs16 (by rw [hctx_sb]; decide)
    ((hmfn 28).trans ((borrows_mainMfn_locals 28).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) borrows_u64_layout hwf_u64
    id28 ba28 (.Int (Int.ofNat (5 : UInt64).toNat)) (by simp))
  isplitl [Htok28]; · iexact Htok28
  isplitl [Hp28]; · iexact Hp28
  iintro %fr17 %st17 %⟨hfn17, hlocs17, hst17⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs17
  iapply (borrows_main_sd_live 27 u64Ty sz8 al8 fr17 hst17 hfn17 hlocs17 (by rw [hctx_sb]; decide)
    ((hmfn 27).trans ((borrows_mainMfn_locals 27).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) borrows_u64_layout hwf_u64
    id27 ba27 (.Int (Int.ofNat (31 : UInt64).toNat)) (by simp))
  isplitl [Htok27]; · iexact Htok27
  isplitl [Hp27]; · iexact Hp27
  iintro %fr18 %st18 %⟨hfn18, hlocs18, hst18⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs18
  -- [80..86] SL 30, L30 := L23(6), L31 := 36 + 6, Assert, L25 := 42, SD 30, 26
  iapply (borrows_main_sl 30 u64Ty sz8 al8 fr18 hst18 hfn18 hlocs18 (by rw [hctx_sb]; decide)
    ((hmfn 30).trans ((borrows_mainMfn_locals 30).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id30 %ba30 %fr19 %st19 %⟨_, _, _, hfn19, hlocs19, hst19⟩ Htok30 Hun30 #Hinfo30
  ihave #Hlp30_19 := borrows_main_mkLp fr19 30 id30 ba30 u64Ty sz8 al8 hfn19
    ((hmfn 30).trans ((borrows_mainMfn_locals 30).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) hlocs19 (by simp) $$ Hinfo30
  ihave #Hlp23_19 := borrows_main_mkLp fr19 23 id23 ba23 u64Ty sz8 al8 hfn19
    ((hmfn 23).trans ((borrows_mainMfn_locals 23).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hlocs19 (by simp) $$ Hinfo23
  iapply (borrows_step_copyLocal_u64 hbundle hprog hcb 30 23 true fr19 (by rw [hst19, Thread.curFrame_append_singleton])
    id30 ba30 sz8 al8 id23 ba23 sz8 al8 (Int.ofNat (6 : UInt64).toNat) (borrows_u64_canRepresent _ (6 : UInt64).toBitVec.isLt)) $$
    Hlp30_19 Hlp23_19 Hun30 Hp23
  iintro Hp30 Hp23 %st20 %hst20
  rcases borrows_main_frame hst20 hst19 hfn19 hlocs19 with ⟨fr20, hst20_eq, hfn20, hlocs20⟩
  ihave #Hlp26_20 := borrows_main_mkLp fr20 26 id26 ba26 u64Ty sz8 al8 hfn20
    ((hmfn 26).trans ((borrows_mainMfn_locals 26).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) hlocs20 (by simp) $$ Hinfo26
  ihave #Hlp30_20 := borrows_main_mkLp fr20 30 id30 ba30 u64Ty sz8 al8 hfn20
    ((hmfn 30).trans ((borrows_mainMfn_locals 30).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) hlocs20 (by simp) $$ Hinfo30
  iapply (borrows_step_call_u64_add hbundle hprog hk hp htbl hmenv hfn_dom0 31 26 30 fr20 hst20_eq id31 ba31
    ((hmfn 31).trans ((borrows_mainMfn_locals 31).2.2.2.2.2.2.2 (Or.inr rfl))) (hlocs20.get (by simp))
    id26 ba26 sz8 al8 id30 ba30 sz8 al8 36 6) $$ Hlp26_20 Hlp30_20 Hun31 Hp26 Hp30
  iintro Hp31 Hp26 Hp30 %st21 %hst21
  rcases borrows_main_frame hst21 hst20_eq hfn20 hlocs20 with ⟨fr21, hst21_eq, hfn21, hlocs21⟩
  have hv31 : u64IntTy.bringInBounds (ovRaw .Add (36 : UInt64) 6) = Int.ofNat (42 : UInt64).toNat := by cbv
  have hb31 : (!u64IntTy.canRepresent (ovRaw .Add (36 : UInt64) 6)) = false := by cbv
  irevert Hp31; rw [hv31, hb31]; iintro Hp31
  ihave #Hinb31_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id31 .Stack ba31 sz16 al8 $$ Hinfo31
  ihave #Hinb31 : live_place_inbounds X86_64 (stackPlace id31 ba31) sz16 $$ []
  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb31_raw
  ihave #Hlp31_21 := borrows_main_mkLp fr21 31 id31 ba31 tupleU64BoolTy sz16 al8 hfn21
    ((hmfn 31).trans ((borrows_mainMfn_locals 31).2.2.2.2.2.2.2 (Or.inr rfl))) hlocs21 (by simp) $$ Hinfo31
  iapply (borrows_step_assert_tupleU64Bool_false hbundle hprog hcb 31 llbcTupleU64Bool mainUbBlk rfl rfl rfl
    fr21 (by rw [hst21_eq, Thread.curFrame_append_singleton]) id31 ba31 sz16 al8 (Int.ofNat (42 : UInt64).toNat)
    hba31 hal31 hinb31) $$ Hlp31_21 Hp31 Hinb31
  iintro Hp31 %st22 %hst22
  rcases borrows_main_frame hst22 hst21_eq hfn21 hlocs21 with ⟨fr22, hst22_eq, hfn22, hlocs22⟩
  ihave #Hlp25_22 := borrows_main_mkLp fr22 25 id25 ba25 u64Ty sz8 al8 hfn22
    ((hmfn 25).trans ((borrows_mainMfn_locals 25).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) hlocs22 (by simp) $$ Hinfo25
  ihave #Hlp31_22 := borrows_main_mkLp fr22 31 id31 ba31 tupleU64BoolTy sz16 al8 hfn22
    ((hmfn 31).trans ((borrows_mainMfn_locals 31).2.2.2.2.2.2.2 (Or.inr rfl))) hlocs22 (by simp) $$ Hinfo31
  iapply (borrows_step_localStore_field0_u64 hbundle hprog hcb 25 31 llbcTupleU64Bool true rfl rfl rfl
    fr22 (by rw [hst22_eq, Thread.curFrame_append_singleton]) id25 ba25 sz8 al8 id31 ba31 sz16 al8
    (Int.ofNat (42 : UInt64).toNat) false (borrows_u64_canRepresent _ (42 : UInt64).toBitVec.isLt) hba31 hal31 hinb31) $$
    Hlp25_22 Hlp31_22 Hun25 Hp31 Hinb31
  iintro Hp25 Hp31 %st23 %hst23
  rcases borrows_main_frame hst23 hst22_eq hfn22 hlocs22 with ⟨fr23, hst23_eq, hfn23, hlocs23⟩
  iapply (borrows_main_sd_live 30 u64Ty sz8 al8 fr23 hst23_eq hfn23 hlocs23 (by rw [hctx_sb]; decide)
    ((hmfn 30).trans ((borrows_mainMfn_locals 30).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) borrows_u64_layout hwf_u64
    id30 ba30 (.Int (Int.ofNat (6 : UInt64).toNat)) (by simp))
  isplitl [Htok30]; · iexact Htok30
  isplitl [Hp30]; · iexact Hp30
  iintro %fr24 %st24 %⟨hfn24, hlocs24, hst24⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs24
  iapply (borrows_main_sd_live 26 u64Ty sz8 al8 fr24 hst24 hfn24 hlocs24 (by rw [hctx_sb]; decide)
    ((hmfn 26).trans ((borrows_mainMfn_locals 26).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) borrows_u64_layout hwf_u64
    id26 ba26 (.Int (Int.ofNat (36 : UInt64).toNat)) (by simp))
  isplitl [Htok26]; · iexact Htok26
  isplitl [Hp26]; · iexact Hp26
  iintro %fr25 %st25 %⟨hfn25, hlocs25, hst25⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs25
  -- [87..92] SL 32, 33, L33 := L25(42), L32 := minirust_print(Move L33), SD 33, 32
  iapply (borrows_main_sl 32 unitTy sz0 al0 fr25 hst25 hfn25 hlocs25 (by rw [hctx_sb]; decide)
    ((hmfn 32).trans ((borrows_mainMfn_locals 32).1 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) borrows_unit_layout hwf_unit rfl)
  iintro %id32 %ba32 %fr26 %st26 %⟨_, _, _, hfn26, hlocs26, hst26⟩ Htok32 Hun32 #Hinfo32
  iapply (borrows_main_sl 33 u64Ty sz8 al8 fr26 hst26 hfn26 hlocs26 (by rw [hctx_sb]; decide)
    ((hmfn 33).trans ((borrows_mainMfn_locals 33).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))) borrows_u64_layout hwf_u64 rfl)
  iintro %id33 %ba33 %fr27 %st27 %⟨_, _, _, hfn27, hlocs27, hst27⟩ Htok33 Hun33 #Hinfo33
  ihave #Hlp33_27 := borrows_main_mkLp fr27 33 id33 ba33 u64Ty sz8 al8 hfn27
    ((hmfn 33).trans ((borrows_mainMfn_locals 33).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))) hlocs27 (by simp) $$ Hinfo33
  ihave #Hlp25_27 := borrows_main_mkLp fr27 25 id25 ba25 u64Ty sz8 al8 hfn27
    ((hmfn 25).trans ((borrows_mainMfn_locals 25).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) hlocs27 (by simp) $$ Hinfo25
  iapply (borrows_step_copyLocal_u64 hbundle hprog hcb 33 25 true fr27 (by rw [hst27, Thread.curFrame_append_singleton])
    id33 ba33 sz8 al8 id25 ba25 sz8 al8 (Int.ofNat (42 : UInt64).toNat) (borrows_u64_canRepresent _ (42 : UInt64).toBitVec.isLt)) $$
    Hlp33_27 Hlp25_27 Hun33 Hp25
  iintro Hp33 Hp25 %st28 %hst28
  rcases borrows_main_frame hst28 hst27 hfn27 hlocs27 with ⟨fr28, hst28_eq, hfn28, hlocs28⟩
  ihave #Hlp33_28 := borrows_main_mkLp fr28 33 id33 ba33 u64Ty sz8 al8 hfn28
    ((hmfn 33).trans ((borrows_mainMfn_locals 33).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))) hlocs28 (by simp) $$ Hinfo33
  iapply (borrows_step_call_print hbundle hprog hk hp htbl hmenv hfn_dom0 32 33 id32 id33 ba32 ba33 sz8 al8 42 ""
    fr28 (by rw [hst28_eq, Thread.curFrame_append_singleton]) (by rw [hst28_eq, List.getLast?_concat])
    ((hmfn 32).trans ((borrows_mainMfn_locals 32).1 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (hlocs28.get (by simp))) $$
    Hlp33_28 Hun32 Hp33 Hout
  iintro Hp32 Hun33 Hout' %st29 %hst29
  rcases borrows_main_frame hst29 hst28_eq hfn28 hlocs28 with ⟨fr29, hst29_eq, hfn29, hlocs29⟩
  iapply (borrows_main_sd_uninit 33 u64Ty sz8 al8 fr29 hst29_eq hfn29 hlocs29 (by rw [hctx_sb]; decide)
    ((hmfn 33).trans ((borrows_mainMfn_locals 33).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))) borrows_u64_layout hwf_u64 id33 ba33 (by simp))
  isplitl [Htok33]; · iexact Htok33
  isplitl [Hun33]; · iexact Hun33
  iintro %fr30 %st30 %⟨hfn30, hlocs30, hst30⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs30
  iapply (borrows_main_sd_live 32 unitTy sz0 al0 fr30 hst30 hfn30 hlocs30 (by rw [hctx_sb]; decide)
    ((hmfn 32).trans ((borrows_mainMfn_locals 32).1 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) borrows_unit_layout hwf_unit id32 ba32 unitValue (by simp))
  isplitl [Htok32]; · iexact Htok32
  isplitl [Hp32]; · iexact Hp32
  iintro %fr31 %st31 %⟨hfn31, hlocs31, hst31⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs31
  -- [93] L0 := ()
  ihave #Hlp0_31 := borrows_main_mkLp fr31 0 ret_id ret_ba unitTy sz0 al0 hfn31
    ((hmfn 0).trans ((borrows_mainMfn_locals 0).1 (Or.inl rfl))) hlocs31 (by simp) $$ Hinfo0
  iapply (borrows_step_assign_unit hbundle hprog hcb 0 fr31 (by rw [hst31, Thread.curFrame_append_singleton]) ret_id ret_ba sz0 al0) $$
    Hlp0_31 [Hun0]
  · rw [borrows_stackPlace_widen_eq]; iexact Hun0
  iintro Hp0 %st32 %hst32
  rcases borrows_main_frame hst32 hst31 hfn31 hlocs31 with ⟨fr32, hst32_eq, hfn32, hlocs32⟩
  -- [94..100] SD 25, 23, 22, 19, 13, 2, 1
  iapply (borrows_main_sd_live 25 u64Ty sz8 al8 fr32 hst32_eq hfn32 hlocs32 (by rw [hctx_sb]; decide)
    ((hmfn 25).trans ((borrows_mainMfn_locals 25).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) borrows_u64_layout hwf_u64
    id25 ba25 (.Int (Int.ofNat (42 : UInt64).toNat)) (by simp))
  isplitl [Htok25]; · iexact Htok25
  isplitl [Hp25]; · iexact Hp25
  iintro %fr33 %st33 %⟨hfn33, hlocs33, hst33⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs33
  iapply (borrows_main_sd_live 23 u64Ty sz8 al8 fr33 hst33 hfn33 hlocs33 (by rw [hctx_sb]; decide)
    ((hmfn 23).trans ((borrows_mainMfn_locals 23).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) borrows_u64_layout hwf_u64
    id23 ba23 (.Int (Int.ofNat (6 : UInt64).toNat)) (by simp))
  isplitl [Htok23]; · iexact Htok23
  isplitl [Hp23]; · iexact Hp23
  iintro %fr34 %st34 %⟨hfn34, hlocs34, hst34⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs34
  iapply (borrows_main_sd_live 22 u64Ty sz8 al8 fr34 hst34 hfn34 hlocs34 (by rw [hctx_sb]; decide)
    ((hmfn 22).trans ((borrows_mainMfn_locals 22).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) borrows_u64_layout hwf_u64
    id22 ba22 (.Int (Int.ofNat (5 : UInt64).toNat)) (by simp))
  isplitl [Htok22]; · iexact Htok22
  isplitl [Hp22]; · iexact Hp22
  iintro %fr35 %st35 %⟨hfn35, hlocs35, hst35⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs35
  iapply (borrows_main_sd_live 19 u64Ty sz8 al8 fr35 hst35 hfn35 hlocs35 (by rw [hctx_sb]; decide)
    ((hmfn 19).trans ((borrows_mainMfn_locals 19).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) borrows_u64_layout hwf_u64
    id19 ba19 (.Int (Int.ofNat (31 : UInt64).toNat)) (by simp))
  isplitl [Htok19]; · iexact Htok19
  isplitl [Hp19]; · iexact Hp19
  iintro %fr36 %st36 %⟨hfn36, hlocs36, hst36⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs36
  iapply (borrows_main_sd_live 13 pairU64Ty sz16 al8 fr36 hst36 hfn36 hlocs36 (by rw [hctx_sb]; decide)
    ((hmfn 13).trans ((borrows_mainMfn_locals 13).2.2.2.1 rfl)) borrows_pairU64_layout hwf_pair
    id13 ba13 (.Tuple [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (21 : UInt64).toNat)]) (by simp))
  isplitl [Htok13]; · iexact Htok13
  isplitl [Hp13]; · iexact Hp13
  iintro %fr37 %st37 %⟨hfn37, hlocs37, hst37⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs37
  iapply (borrows_main_sd_live 2 u64Ty sz8 al8 fr37 hst37 hfn37 hlocs37 (by rw [hctx_sb]; decide)
    ((hmfn 2).trans ((borrows_mainMfn_locals 2).2.1 (Or.inr (Or.inl rfl)))) borrows_u64_layout hwf_u64
    id2 ba2 (.Int (Int.ofNat (10 : UInt64).toNat)) (by simp))
  isplitl [Htok2]; · iexact Htok2
  isplitl [Hp2]; · iexact Hp2
  iintro %fr38 %st38 %⟨hfn38, hlocs38, hst38⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs38
  iapply (borrows_main_sd_live 1 u64Ty sz8 al8 fr38 hst38 hfn38 hlocs38 (by rw [hctx_sb]; decide)
    ((hmfn 1).trans ((borrows_mainMfn_locals 1).2.1 (Or.inl rfl))) borrows_u64_layout hwf_u64
    id1 ba1 (.Int (Int.ofNat (21 : UInt64).toNat)) (by simp))
  isplitl [Htok1]; · iexact Htok1
  isplitl [Hp1]; · iexact Hp1
  iintro %fr39 %st39 %⟨hfn39, hlocs39, hst39⟩; simp [mainRemoveLocal, mainLocalEq_mkName] at hlocs39
  -- [101] Return
  have hperm_ret : List.Perm fr39.locals.entries
      ((ctx.mfn.ret, ⟨ret_ba, some (ret_id, ())⟩) ::
        [(⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩), (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩)]) := by
    rw [show ctx.mfn.ret = { raw := mkName 0 } from by rw [hmfn_eq]; rfl]
    refine hlocs39.perm.trans ?_
    exact ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)
  iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := (mainSpec (GF := GF) pc0.env).Post ci.γt)
    fr39 (by rw [hst39, List.getLast?_concat]) ⟨ret_ba, some (ret_id, ())⟩ unitValue ret_id sz0 al0
    [(⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩), (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩)]
    hperm_ret rfl (by rw [hret_ty_eq]; exact borrows_unit_layout) (by rw [hret_ty_eq]; exact borrows_unit_wf _)
    (by rw [hret_ty_eq]; exact borrows_unit_noSafePtrs))
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (irevert Hp0; unfold stackPlace; iintro Hp0; rw [hret_ty_eq]; iexact Hp0)
  isplitl [Htok29 Hp29 Htok31 Hp31]
  · dsimp only [listSep]
    isplitl [Htok29 Hp29]
    · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 29 } ⟨ba29, some (id29, ())⟩ id29 sz16 al8
        (.Tuple [.Int (Int.ofNat (36 : UInt64).toNat), .Bool false]) tupleU64BoolTy
        ((hmfn 29).trans ((borrows_mainMfn_locals 29).2.2.2.2.2.2.2 (Or.inl rfl))) borrows_tupleU64Bool_layout rfl)
      isplitl [Htok29]; · iexact Htok29
      irevert Hp29; unfold stackPlace; iintro Hp29; iexact Hp29
    isplitl [Htok31 Hp31]
    · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 31 } ⟨ba31, some (id31, ())⟩ id31 sz16 al8
        (.Tuple [.Int (Int.ofNat (42 : UInt64).toNat), .Bool false]) tupleU64BoolTy
        ((hmfn 31).trans ((borrows_mainMfn_locals 31).2.2.2.2.2.2.2 (Or.inr rfl))) borrows_tupleU64Bool_layout rfl)
      isplitl [Htok31]; · iexact Htok31
      irevert Hp31; unfold stackPlace; iintro Hp31; iexact Hp31
    · itrivial
  isplitl [Htok]; · iexact Htok
  iunfold mainSpec; isplitr
  · ipureintro; rfl
  isplitl [Hout']
  · have h42 : ("" ++ toString (42 : UInt64).toNat ++ "\n" : String) = "42\n" := by decide
    rw [← h42]; iexact Hout'
  · iexact Herr

end MainSpec

private theorem main_step_cast {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s₁ s₂ : List MiniRust.LLBC.Statement} (heq : s₁ = s₂) {post : LAstPost X86_64 GF}
    (st₁ : AstState X86_64 ctx ci s₁) :
    (∀ st₂ : AstState X86_64 ctx ci s₂, ⌜st₂.th = st₁.th⌝ -∗ LAstWP ctx ci TermPost F s₂ post st₂) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F s₁ post st₁ := by
  subst heq; iintro H; iapply H $$ %st₁ []; ipureintro; rfl

/-- Full end-to-end structured LLBC AST specification of `main()` (`borrows.llbc` `fd 8`),
    executing all verified functions and printing `"42\n"` with empty `stderr`. -/
theorem main_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = borrowsMonoProg) (hbdl : pc.bundle = borrowsBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost mainMfn (mainSpec (GF := GF) pc.env) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := borrowsMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 :=
    { bundle := borrowsBundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  change ⊢@{IProp GF} lfn_spec pc0 TermPost mainMfn (mainSpec (GF := GF) pc0.env)
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 mainFd mainPf mainMfn
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun_0arg_emp ctx (by rfl) TermPost _)
  intro ci ret_ptr fr0 st0
  iintro %hst Hpre Hret Htok
  iunfold mainSpec at Hpre; icases Hpre with ⟨_, Hout, Herr⟩
  have hret_ty_eq : ci.callee_ret_ty = unitTy := by
    have h := ci.hret_ty; change mainMfn.locals.get mainMfn.ret = some ci.callee_ret_ty at h
    erw [(borrows_mainMfn_locals 0).1 (Or.inl rfl)] at h; exact (Option.some.inj h).symm
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%ret_id, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [hret_ty_eq, borrows_unit_layout] at hlay0
  injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0' hal0'; subst hsz0' hal0'
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
  irevert Hun0; rw [hret_eq, hret_ty_eq]; iintro Hun0
  icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr sz0 al0 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (ret_id, ())⟩)] := by
    refine MainLocals.of_perm_sorted hst.2.2.2.2.2 ?_
    rw [hst.2.2.2.2.1]; simp only [show ctx.mfn.ret = { raw := mkName 0 } from rfl, ← hret_eq]; rfl
  have hsb_eq : ctx.sb.body.statements = mainStmts0_36 ++ (mainStmts37_61 ++ mainStmts62_101) :=
    (borrows_mainFd_body_eq.trans (List.append_assoc _ _ _))
  iapply (main_step_cast hsb_eq st0)
  iintro %st0' %hst0'
  iapply (main_step_0_36 rfl rfl rfl rfl rfl rfl rfl rfl hfn_dom fr0 ret_id ret_ptr.addr (hst0'.trans hst.1) hst.2.1 hlocs0)
  iintro %id29 %id31 %id1 %id2 %ba29 %ba31 %ba1 %ba2 %fr36 %st36
    %⟨hba29, hal29, hinb29, hba31, hal31, hinb31, _, _, _, _, _, _, hfn36, hlocs36, hst36⟩
    Htok29 Hun29 #Hinfo29 Htok31 Hun31 #Hinfo31 Htok1 Hp1 #Hinfo1 Htok2 Hp2 #Hinfo2
  iapply (main_step_37_61 rfl rfl rfl rfl rfl rfl rfl rfl hfn_dom fr36 ret_id id29 id31 id1 id2
    ret_ptr.addr ba29 ba31 ba1 ba2 hst36 hfn36 hlocs36) $$ Hinfo1 Hinfo2 Hp1 Hp2
  iintro %id13 %id19 %ba13 %ba19 %fr25 %st25 %⟨hfn25, hlocs25, hst25⟩ Hp1 Hp2 Htok13 Hp13 #Hinfo13 Htok19 Hp19 #Hinfo19
  iapply (main_step_62_101 rfl rfl rfl rfl rfl rfl rfl rfl hfn_dom hret_ty_eq fr25 ret_id id29 id31 id1 id2 id13 id19
    ret_ptr.addr ba29 ba31 ba1 ba2 ba13 ba19 hba29 hal29 hinb29 hba31 hal31 hinb31 hst25 hfn25 hlocs25) $$
    Htok0 Hun0 Hinfo0 Htok29 Hun29 Hinfo29 Htok31 Hun31 Hinfo31 Htok1 Hp1 Htok2 Hp2 Htok13 Hp13 Htok19 Hp19 Hinfo19
    Htok Hout Herr

/-! ## Section 4: Closed Machine Adequacy (`borrows_verified_no_ub_panic_abort`) -/

section Adequacy

private noncomputable def borrowsTermPost [InvGS LLBCGF] [OutputGS LLBCGF]
    [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF] (info : TerminationInfo) : IProp LLBCGF :=
  iprop(⌜info = .MachineStop ∨ info = .MemoryLeak⌝ ∗ output_is .Stdout "42\n" ∗ output_is .Stderr "")

private theorem borrows_start_fn_eq :
    borrowsMonoProg.functions.get borrowsMonoProg.start = some (makeStartFunction ⟨mkName 0⟩) := by cbv

private theorem borrows_main_fn_eq :
    borrowsMonoProg.functions.get ⟨mkName 0⟩ = some mainMfn := rfl

/-- Closed Iris-free machine adequacy theorem for `borrowsMonoProg` on `X86_64`, parameterized
    over `horc : OracleValid X86_64 borrowsMonoProg borrowsBundle`:
    zero panic, zero UB/abort/ill-formed states, and normal termination guarantees `out = "42\n" ∧ err = ""`. -/
theorem borrows_verified_no_ub_panic_abort_of_oracle
    (horc : OracleValid X86_64 borrowsMonoProg borrowsBundle) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) borrowsMonoProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "42\n" ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = "42\n" ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine llbc_verified_program_no_ub_panic_abort_x86_64 borrowsMonoProg borrowsMonoProg_initOk
    (fun [InvGS LLBCGF] [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF] => borrowsTermPost)
    (fun info out err => (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "42\n" ∧ err = "")
    ?_ (fun _ _ _ h => by rcases h with ⟨rfl | rfl, _⟩ <;> simp) ?_
  · intro _ _ _ _ info out err; iintro ⟨Ha, Htp⟩; iunfold borrowsTermPost at Htp; icases Htp with ⟨%hinfo, Hout, Herr⟩
    ihave %h1 := output_agree .Stdout out err "42\n" $$ Ha Hout; ihave %h2 := output_agree .Stderr out err "" $$ Ha Herr
    imodintro; ipureintro; exact ⟨hinfo, h1.symm, h2.symm⟩
  · intro _ _ _ _ _ γt m₀ start_fn ret_ty t₀ retPtr retId; iintro Hpool %hpost Hinit _ _ Hout Herr
    have hstart : start_fn = makeStartFunction ⟨mkName 0⟩ := by
      have h := hpost.start_fn_eq; rw [borrows_start_fn_eq] at h; exact (Option.some.inj h).symm
    let pc : ProgCtx X86_64 :=
      { bundle := borrowsBundle, env := m₀.toGlobalEnv,
        oracleValid := by change OracleValid X86_64 m₀.prog borrowsBundle; rw [hpost.prog_eq]; exact horc,
        polyTysWf := by change BundlePolyTysWf X86_64 m₀.prog borrowsBundle; rw [hpost.prog_eq]; exact borrowsBundle_polyTysWf,
        oracleExact := by intro d; change OracleDeclExactNonLegacy X86_64 m₀.prog borrowsBundle d; rw [hpost.prog_eq]; exact borrowsBundle_oracleExact d,
        noCycleStubs := borrowsBundle_noCycleStubs }
    ihave Hwp := threadWP_makeStartFunction_of_main_spec pc (fun info => borrowsTermPost info) borrowsMonoProg m₀ start_fn ret_ty t₀ retPtr retId
      ⟨mkName 0⟩ mainMfn γt borrowsMonoProg_initOk borrows_widePtrWf hpost.prog_eq rfl hpost hstart borrows_main_fn_eq $$ Hpool Hinit
    iapply Hwp; iintro Hpool _ Hfns _
    icases fn_init_res_extract_all_dom hpost $$ Hfns with ⟨%hdom, _⟩
    imodintro; iexists mainSpec (GF := LLBCGF) m₀.toGlobalEnv
    isplitr; · (ipureintro; exact MainFnAbiOk.of_unit rfl rfl ((borrows_mainMfn_locals 0).1 (Or.inl rfl)))
    isplitl [Hpool]; · iexact Hpool
    isplitr
    · exact main_lfn_spec pc hpost.prog_eq rfl (fun info => borrowsTermPost info)
        (fun fnName func hfn => hdom fnName func (hpost.prog_eq ▸ hfn))
    isplitl [Hout Herr]
    · iunfold mainSpec; isplitr; { ipureintro; rfl }
      dsimp only [Machine.toGlobalEnv]; rw [hpost.stdout_eq, hpost.stderr_eq]
      isplitl [Hout]; { iexact Hout }; iexact Herr
    · iintro %_ Hpost; iunfold mainSpec at Hpost; icases Hpost with ⟨_, Hout', Herr'⟩
      irevert Hout' Herr'; dsimp only [Machine.toGlobalEnv]; rw [hpost.stdout_eq, hpost.stderr_eq]; iintro Hout' Herr'
      imodintro; isplit
      · iunfold borrowsTermPost; isplitr; { ipureintro; exact Or.inl rfl }; isplitl [Hout']; { iexact Hout' }; iexact Herr'
      · iunfold borrowsTermPost; isplitr; { ipureintro; exact Or.inr rfl }; isplitl [Hout']; { iexact Hout' }; iexact Herr'

/-- Parameter-free closed Iris-free machine adequacy theorem for `borrowsMonoProg` on `X86_64`:
    zero panic, zero UB/abort/ill-formed states, and normal termination guarantees `out = "42\n" ∧ err = ""`. -/
theorem borrows_verified_no_ub_panic_abort :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) borrowsMonoProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "42\n" ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = "42\n" ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  borrows_verified_no_ub_panic_abort_of_oracle borrowsBundle_oracleValid

end Adequacy

end LLBC.Showcases.BorrowsAndLoops
