/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.AstWPCore
import Proofs.LLBC.AstWPBasic
import Proofs.LLBC.AstWPControl
import Proofs.LLBC.AstWPCall

/-!
# Structured LLBC AST Program Logic (`LAstWP`)

Umbrella integration module re-exporting the entire structured LLBC AST Program Logic:
1. `Proofs.LLBC.AstWPCore` (`AstFunCtx`, `AstCallerInfo`, `AstState`, `LAstPost`, `LAstWP`,
   `AstEntryFrame` / `astEntry_insert_*`, `lfn_wp_of_AstFun_*`, `live_fn_spec_of_AstFun*`,
   structural rules `last_{mono,wand,frame_l,frame_r,fupd,fupd_post,naPool_split,lupd,lupd_post,
   naCInv_open,nil,append,cons,nop}`).
2. `Proofs.LLBC.AstWPBasic` (statement/place rules: `last_storageLive_*`, `last_storageDead_*`,
   `last_placeMention`, `last_setDiscriminant`, `last_assign_{simple,noSafePtrs_*,uninit,live,
   boxDerefTransmute,boxAdt}`).
3. `Proofs.LLBC.AstWPControl` (`last_return*`, `last_break*`, `last_continue*`,
   `last_{unreachable,panic,unwindResume,unwindTerminate,assert*}`, `last_switch*` including
   `last_switch_enum_val`, `stmtsReachableBreakDepth` / `stmtsCanFallthrough`, and coinductive
   `last_loop_loeb`, `last_loop`, `last_loop_div_loeb`, `last_loop_div`, `last_loop_empty_div`).
4. `Proofs.LLBC.AstWPCall` (`last_call_{lfn,live,dyn_byval,indirect,noop_destruct}*` including
   `last_call_{lfn,live}_packed_{uninit,live}`, `regularDirectCall_of_funId`,
   `localPlace_of_ExtendsLocals`, `last_drop_conditional`, `last_drop_precise_noop`,
   `last_drop_precise_{call,call_live}`, unified `last_drop_precise`).

All user-facing rules operate exclusively on structured `MiniRust.LLBC.Statement` lists and
`LAstPost`, with zero raw CFG block IDs or statement indices in proof goals, and full support
for `AstFunInst` including `.Drop` blocks.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open LLBC.IrisExt

section AstWPSmokeTests

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

-- Structural integration smoke test: `last_nop`, `last_naCInv_open`, `last_lupd`, and `last_nil`
-- compose cleanly across `LAstPost`.
example {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {N : Namespace} {γ : GName} {q : Qp} {P Q R : IProp GF}
    {post : LAstPost T GF} {st : AstState T ctx ci [.Nop]}
    (hNF : ↑N ⊆ F)
    (hupd : R ⊢@{IProp GF} LUpd1 ctx.κ ci.γt ci.γf ⊤ (F \ ↑N) Q) :
    NaCInv.na_cinv ci.γt.naPool N γ P -∗
    NaCInv.own γ q -∗
    R -∗
    (∀ th', ⌜th' = st.th⌝ -∗ Q -∗ post.normal th') -∗
    LAstWP ctx ci TermPost F [.Nop] (post.frameR (NaCInv.own γ q)) st := by
  iintro #Hinv Hown HR Hpost
  iapply (last_nop (ctx := ctx) (ci := ci) (rest := []) (st := st))
  iintro %st' %hst_eq
  iapply (last_naCInv_open (ctx := ctx) (ci := ci) (N := N) (γ := γ) (q := q)
    (P := P) hNF (post := post) (st := st')) $$ Hinv Hown
  iintro HP
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F \ ↑N) (P := Q)
    (post := post.frameR iprop(▷ P)) (st := st')) $$ [HR]
  · iapply hupd; iexact HR
  · iintro HQ
    iapply (last_nil (ctx := ctx) (ci := ci) (F := F \ ↑N)
      (post := post.frameR iprop(▷ P)) (st := st'))
    dsimp only [LAstPost.frameR]
    isplitr [HP]; · iapply Hpost $$ [] HQ; ipureintro; exact hst_eq
    · iexact HP

-- Verify key exported theorem symbols across all 4 submodules resolve and typecheck cleanly.
example := @lfn_wp_of_AstFun_entryReg_ctx
example := @live_fn_spec_of_AstFun
example := @live_fn_spec_of_AstFun_0arg
example := @last_storageLive_fresh
example := @last_storageDead_deinit
example := @last_assign_uninit
example := @last_assign_live
example := @last_assign_boxDerefTransmute
example := @last_assign_boxAdt
example := @last_return
example := @last_switch_enum_val
example := @last_loop_loeb
example := @last_loop
example := @last_loop_div_loeb
example := @last_loop_empty_div
example := @regularDirectCall_of_funId
example := @localPlace_of_ExtendsLocals
example := @last_call_lfn_live
example := @last_call_lfn_packed_uninit
example := @last_call_lfn_packed_live
example := @last_call_live_live
example := @last_call_live_packed_uninit
example := @last_call_live_packed_live
example := @last_call_dyn_byval_uninit
example := @last_call_dyn_byval_live
example := @last_drop_conditional
example := @last_drop_precise_noop
example := @last_drop_precise

end AstWPSmokeTests

end LLBC
