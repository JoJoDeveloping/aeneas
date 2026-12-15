/-
  Phase-2 Concrete `StateRelLeafHandlers` Instantiation Across `M53..M56`
  (`Aeneas.IrisWP.StateRelSoundInst`, Wave-3B Master Instantiation).

  Parallels `ReorgSound.mkReorgLeafHandlers{_ext}` (`ReorgSound_p2_stage.lean`):
  1. **Section 1 (`StateRelExtPinStable` & `StateRelRemainingLeafHandlers`)**:
     - Complete **25-rule** pure 9-field `CharonExtPinHook` stability bundle
       `StateRelExtPinStable sc extHook` (with `StateRelExtPinStable.trivial` for default `extHook`),
       covering all `4` `M53` (`ToAbs` / `ToAbsBor`), `7` `M54` (`Merge` + `DropShr`),
       `8` `M55` (`SplitProj`), and `6` `M56` (`StateRelJoinExtPinStable`) rules, forwarding
       `StateWF` and per-rule witness agreement equalities for `FnSoundExtPinStable`.
     - `StateRelRemainingLeafHandlers sc extHook` packaging the 10 companion leaf theorems from
       `StateRelSoundToAbsBor` (`M53`: `valToSym`, `valToSymB`, `anonToAbs`, `borToAbs`) and
       `StateRelSoundSplitProj` (`M55`: `freshSharedBorrow`, `freshSharedLoan`, `splitProjAdt`,
       `freshMutLoanAbs`, `reborrowMutBorAbs`, `reborrowMutLoanAbs`), each receiving its per-rule
       `hExtPin` stability premise directly (discharged from `hStab` in `mkStateRelLeafHandlers_ext`)
       and synced to the Pass-5 hardened `StateRelStepWithEnv` guards (`[P1-B112-1,2]`, `[P1-B114-1..3]`).
  2. **Section 2 (`M53`/`M55` `LUpd1` Adapters)**:
     - `valToSym_lupd1_of_ext` and `splitProjAdt_lupd1_of_ext` wrapping
       `StateRelSoundToAbs.CharonStateInterp_valToSym_withExtPin` and
       `StateRelSoundSplitProjWrite.CharonStateInterp_splitProjAdt_withExtPin` into uniform `LUpd1`.
  3. **Section 3 (`mkStateRelLeafHandlers_ext` & `mkStateRelLeafHandlers`)**:
     - Concretely wires all **7/7** `M54` rules (`pushEmptyAbs`, `absPerm`, `absEndDupSharedBorrow`,
       `absEndSharedLoanDrop`, `clearAbs`, `mergeAbs`, `mergeParentChild`), **2/8** `M55` pure
       projector rules (`splitProjTuple`, `splitProjRegions`), and all **6/6** `M56` rules
       (`weakenToBot`, `moveToAnon`, `eraseAnon`, `eraseAllAnons`, `substSymB`, `substLoan`),
       discharging all 25 `extHook` stability premises from `StateRelExtPinStable`.
  4. **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.StateRelSound
import Proofs.Aeneas.IrisWP.StateRelSoundToAbs
import Proofs.Aeneas.IrisWP.StateRelSoundMerge
import Proofs.Aeneas.IrisWP.StateRelSoundDropShr
import Proofs.Aeneas.IrisWP.StateRelSoundSplitProjWrite
import Proofs.Aeneas.IrisWP.StateRelSoundJoin

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: 25-Rule `StateRelExtPinStable` & `StateRelRemainingLeafHandlers` -/

section StateRelInstContracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Complete **25-rule** pure 9-field `CharonExtPinHook` preservation bundle across all
    `M53` (`4` rules), `M54` (`7` rules), `M55` (`8` rules), and `M56` (`6` rules via `join`). -/
structure StateRelExtPinStable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop where
  -- ### `M53`: `StateRelSoundToAbs` / `StateRelSoundToAbsBor` (4 rules)
  valToSym_ok :
    ∀ Ω Ω' (h : SymHole) (v : SymVal) (σ : SymId) (ty : SymTy),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some v → v.hasNoLoansOrBorrows = true →
      v.isPlain = true → ty.hasBorrows = false →
      Ω.SymFresh σ → h.write? Ω (.sym σ ty) = some Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx F_abs shrReqs extRet
  valToSymB_ok :
    ∀ Ω Ω_mid (h : SymHole) (v : SymVal) (σ : SymId) (ty : SymTy)
        (aid : AbsId) (regions : List RegionVar) (As : List RegionAbs),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some v → h.insideBorrowMut = false → h.insideLoanShr = false →
      v.hasNoLoans = true → v.hasNoSymB = true → v.mutBorrowPayloadsPlain = true →
      v.canMove = true → ty.hasBorrows = true → ty.projRegions ≠ [] →
      ty.flatMut = true → regions.all (· != .erased) = true →
      Ω.SymFresh σ → Ω.AbsIdFresh aid →
      ToAbs krate sc.opaqueAdts v As → h.write? Ω (.symB σ ty) = some Ω_mid →
      ∀ L S slotRes slotRes' U edges ectx F_abs fs_new shrReqs extRet,
        let A_new : RegionAbs :=
          { id := aid, regions := regions,
            entries := As.flatMap RegionAbs.entries ++
              ty.projRegions.map (fun r => .projLoans σ ty [r]) }
        A_new.entries.length = fs_new.length →
        (∀ k, (∀ r, k ≠ .proj σ r) → slotRes' k = slotRes k) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω_mid.pushAbs A_new) L S slotRes' U edges ectx
          (fun id => if id == aid then fs_new else F_abs id) shrReqs extRet
  anonToAbs_ok :
    ∀ Ω (u : LLBC.Unnamed) (v : SymVal) (regions : List RegionVar) (As : List RegionAbs),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.getAnon? u = some v → regions.all (· != .erased) = true →
      ToAbs krate sc.opaqueAdts v As → (∀ A ∈ As, Ω.AbsIdFresh A.id) →
      absListLoanCompat ((Ω.eraseAnon u).pushAbsList As) As = true →
      ∀ L S slotRes slotRes' U U' edges ectx ectx' F_abs F_abs' shrReqs extRet,
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        (∀ ℓ ∈ sc.ext.mutLoans, U' (L ℓ) = U (L ℓ)) →
        ectx'.edgeRes = ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook ((Ω.eraseAnon u).pushAbsList As) L S slotRes' U' edges ectx' F_abs' shrReqs extRet
  borToAbs_ok :
    ∀ Ω Ω₁ (h : SymHole) (v : SymVal) (regions : List RegionVar) (ty : SymTy) (As : List RegionAbs),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some v → v.hasOuterLoan = false → v.isBot = false →
      h.insideBorrowMut = false → h.insideLoanShr = false →
      regions.all (· != .erased) = true →
      (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      ToAbs krate sc.opaqueAdts v As → (∀ A ∈ As, Ω.AbsIdFresh A.id) →
      h.write? Ω (.bot ty) = some Ω₁ →
      absListLoanCompat (Ω₁.pushAbsList As) As = true →
      ∀ L S slotRes slotRes' U U' edges ectx ectx' F_abs F_abs' shrReqs extRet,
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        (∀ ℓ ∈ sc.ext.mutLoans, U' (L ℓ) = U (L ℓ)) →
        ectx'.edgeRes = ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω₁.pushAbsList As) L S slotRes' U' edges ectx' F_abs' shrReqs extRet

  -- ### `M54`: `StateRelSoundMerge` & `StateRelSoundDropShr` (7 rules)
  pushEmptyAbs_ok :
    ∀ Ω (aid : AbsId) (regions : List RegionVar),
      Ω.AbsIdFresh aid → regions.all (· != .erased) = true →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.pushAbs { id := aid, regions }) L S slotRes U edges ectx
          (fun id => if id == aid then [] else F_abs id) shrReqs extRet
  absPerm_ok :
    ∀ Ω (A : RegionAbs) (es' : List AbsProjEntry),
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id → es'.Perm A.entries →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet fs',
        (es'.zip fs').Perm (A.entries.zip (F_abs A.id)) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.updateAbsEntries A.id es') L S slotRes U edges ectx
          (fun id => if id == A.id then fs' else F_abs id) shrReqs extRet
  absEndDupSharedBorrow_ok :
    ∀ Ω Ω' (aid : AbsId) (idx : Nat),
      StateRelStepRel krate sc.opaqueAdts Ω (.absEndDupSharedBorrow aid idx) Ω' →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet fs',
        (∀ ℓ₀ τ₀ q₀,
          (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
            ((Ω.findAbs? aid).map (·.entries) |>.getD []).zip (F_abs aid) →
          ¬ Ω.containsLoanShr ℓ₀ →
          (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
            ((Ω'.findAbs? aid).map (·.entries) |>.getD []).zip fs') →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx
          (fun id => if id == aid then fs' else F_abs id) shrReqs extRet
  absEndSharedLoanDrop_ok :
    ∀ {γt : LLBCThreadId} {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
      {aid : AbsId} (wit : CharonStateWit sc γt Ω env_exec)
      {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
      (F_abs' : AbsId → List AbsEntryFrac)
      (extShrRetired' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag →
      Ω.findAbs? aid = some A →
      A.entries = pre ++ [.loanShr ℓ snap] ++ suf →
      Ω' = Ω.updateAbsEntries aid (pre ++ suf) →
      F_abs' = (fun id => if id == A.id then
        (wit.F_abs A.id).take pre.length ++ (wit.F_abs A.id).drop (pre.length + 1) else wit.F_abs id) →
      (∀ r ∈ wit.extShrRetired, r ∈ extShrRetired') →
      (∀ r ∈ extShrRetired', r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2) →
      (∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
        wit.S.get? (wit.L ℓ) = some pin ∧
        (pin.isScaledHi = true → q_tot = 1) ∧
        ((ℓ, wit.L ℓ, q_tot, pin) ∈ extShrRetired' ∨ pin.isCallRetHi = true)) →
      extHook Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extHook Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs extShrRetired'
  clearAbs_ok :
    ∀ Ω (A : RegionAbs),
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = [] → A.parents = [] → A.canEnd = true → (∀ C ∈ Ω.abs, A.id ∉ C.parents) →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.removeAbs A.id) L S slotRes U edges (ectx.clearAbs A.id) F_abs shrReqs extRet
  mergeAbs_ok :
    ∀ Ω (A₁ A₂ A_merged : RegionAbs),
      Ω.findAbs? A₁.id = some A₁ → Ω.findAbs? A₂.id = some A₂ →
      StateRelStepRel krate sc.opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) →
      ((!A₁.canEnd) && (!A₂.canEnd)) = false →
      (!A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) →
      (!A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) →
      ∀ L S slotRes U (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
          F_abs shrReqs extRet fs_m,
        let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
        let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
          if id == A_merged.id then shrReqs A₁.id ++ shrReqs A₂.id
          else if (id == A₁.id) || (id == A₂.id) then [] else shrReqs id
        StateWF krate sc.opaqueAdts sc.ext Ω →
        HandoffEdgesWF Ω edges →
        EdgeResCtxWF Ω ectx →
        (∀ id, shrReqs id = []) →
        A_merged.entries.length = fs_m.length →
        let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else F_abs id
        (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = F_abs id) →
        (∀ ℓ₀ τ₀ q₀,
          ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (F_abs A₁.id) ∨
           ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (F_abs A₂.id) ∧
             ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U (dagCompose_edges A₁.id A₂.id A_merged.id edges)
          (dagCompose_ectx ectx A₁ A₂ A_merged.id) F_abs' shrReqs' extRet
  mergeParentChild_ok :
    ∀ Ω (A₁ A₂ A_merged : RegionAbs),
      Ω.findAbs? A₁.id = some A₁ → Ω.findAbs? A₂.id = some A₂ →
      StateRelStepRel krate sc.opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) →
      ((!A₁.canEnd) && (!A₂.canEnd)) = false →
      (!A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) →
      (!A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) →
      ∀ L S slotRes U (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
          F_abs shrReqs extRet fs_m,
        let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
        let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
        let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
          if id == A_merged.id then shrReqs A₁.id ++ shrReqs A₂.id
          else if (id == A₁.id) || (id == A₂.id) then [] else shrReqs id
        StateWF krate sc.opaqueAdts sc.ext Ω →
        HandoffEdgesWF Ω edges →
        EdgeResCtxWF Ω ectx →
        (∀ id, shrReqs id = []) →
        A_merged.entries.length = fs_m.length →
        let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else F_abs id
        (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = F_abs id) →
        (∀ ℓ₀ τ₀ q₀,
          ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (F_abs A₁.id) ∨
           ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (F_abs A₂.id) ∧
             ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U (dagCompose_edges A₁.id A₂.id A_merged.id edges)
          (dagCompose_ectx ectx B₁ A₂ A_merged.id) F_abs' shrReqs' extRet

  -- ### `M55`: `StateRelSoundSplitProj` (8 rules)
  freshSharedBorrow_ok :
    ∀ Ω Ω' (h : SymHole) (ℓ : LLBC.Loan) (u : LLBC.Unnamed) (ty : SymTy),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      StateRelStepRel krate sc.opaqueAdts Ω (.freshSharedBorrow h ℓ u ty) Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx F_abs shrReqs extRet
  splitProjTuple_ok :
    ∀ Ω (A : RegionAbs) (idx : Nat) (e : AbsProjEntry) (pre suf repl : List AbsProjEntry),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjTupleEntry? e = some repl →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
        let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
        let F_abs' := fun id => if id == A.id then fs' else F_abs id
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx F_abs' shrReqs extRet
  splitProjRegions_ok :
    ∀ Ω (A : RegionAbs) (idx : Nat) (e : AbsProjEntry) (pre suf repl : List AbsProjEntry)
        (R₁ R₂ : List RegionVar),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjRegionsEntry? R₁ R₂ e = some repl →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
        let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
        let F_abs' := fun id => if id == A.id then fs' else F_abs id
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx F_abs' shrReqs extRet
  freshSharedLoan_ok :
    ∀ Ω Ω' (h : SymHole) (v : SymVal) (ℓ_new : LLBC.Loan),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some v → h.hasPhysicalPlace = true → h.insideLoanShr = false →
      Ω.LoanFresh ℓ_new → h.write? Ω (.loanShr ℓ_new v) = some Ω' →
      ∀ L L' S S' slotRes U edges ectx F_abs shrReqs extRet,
        (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
        (∀ ℓ_p, (S.get? ℓ_p).isSome = true → S'.get? ℓ_p = S.get? ℓ_p) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L' S' slotRes U edges ectx F_abs shrReqs extRet
  splitProjAdt_ok :
    ∀ Ω (A : RegionAbs) (idx : Nat) (e : AbsProjEntry) (pre suf repl : List AbsProjEntry),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
        let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
        let F_abs' := fun id => if id == A.id then fs' else F_abs id
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx F_abs' shrReqs extRet
  freshMutLoanAbs_ok :
    ∀ Ω Ω₁ (h : SymHole) (v : SymVal) (ℓ_new : LLBC.Loan) (aid : AbsId)
        (regions : List RegionVar) (ty : SymTy),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some v → h.hasPhysicalPlace = true → h.insideLoanShr = false →
      v.isPlain = true → ty.hasBorrows = false →
      regions.all (· != .erased) = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.loanMut ℓ_new ty) = some Ω₁ →
      ∀ L L' S slotRes slotRes' U U' edges ectx ectx' F_abs f_new shrReqs extRet,
        let A_new : RegionAbs := { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty)] }
        f_new.length = A_new.entries.length →
        (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
        (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        (∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ)) →
        ectx'.edgeRes = ectx.edgeRes →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
          (fun id => if id == aid then f_new else F_abs id) shrReqs extRet
  reborrowMutBorAbs_ok :
    ∀ Ω Ω₁ (h : SymHole) (ℓ₀ ℓ_new : LLBC.Loan) (v : SymVal) (aid : AbsId)
        (regions : List RegionVar) (ty : SymTy),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some (.borrowMut ℓ₀ v) → h.insideLoanShr = false →
      v.srHasNoBot = true → ((!ty.hasBorrows) || ty.nestedMutShapeOk) = true →
      regions.all (· != .erased) = true →
      Ω.hasLoanMut ℓ₀ = true → Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.borrowMut ℓ_new v) = some Ω₁ →
      loanMutEraseTyCompat Ω ℓ₀ ty = true →
      ∀ L L' S slotRes slotRes' U U' edges ectx ectx' F_abs f_new shrReqs extRet,
        let A_new : RegionAbs :=
          { id := aid, regions := regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }
        f_new.length = A_new.entries.length →
        (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
        (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        (∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ)) →
        ectx'.edgeRes = ectx.edgeRes →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
          (fun id => if id == aid then f_new else F_abs id) shrReqs extRet
  reborrowMutLoanAbs_ok :
    ∀ Ω Ω₁ (h : SymHole) (ℓ₀ ℓ_new : LLBC.Loan) (ty : SymTy) (aid : AbsId)
        (regions : List RegionVar),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      h.read? Ω = some (.loanMut ℓ₀ ty) → h.hasPhysicalPlace = true →
      h.insideLoanShr = false → ((!ty.hasBorrows) || ty.nestedMutShapeOk) = true →
      regions.all (· != .erased) = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.loanMut ℓ_new ty) = some Ω₁ →
      ∀ L L' S slotRes slotRes' U U' edges ectx ectx' F_abs f_new shrReqs extRet,
        let A_new : RegionAbs :=
          { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }
        f_new.length = A_new.entries.length →
        (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
        (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        (∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ)) →
        ectx'.edgeRes = ectx.edgeRes →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
          (fun id => if id == aid then f_new else F_abs id) shrReqs extRet

  -- ### `M56`: `StateRelSoundJoin` (6 rules)
  join : StateRelJoinExtPinStable sc extHook

/-- Extract `StateRelMergeExtPinStable` directly from `StateRelExtPinStable`. -/
theorem StateRelExtPinStable.toMerge
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {extHook : CharonExtPinHook T GF sc}
    (h : StateRelExtPinStable sc extHook) :
    StateRelMergeExtPinStable sc extHook where
  pushEmptyAbs_ok := h.pushEmptyAbs_ok
  absPerm_ok := h.absPerm_ok
  absEndDupSharedBorrow_ok := h.absEndDupSharedBorrow_ok
  clearAbs_ok := h.clearAbs_ok
  mergeAbs_ok := h.mergeAbs_ok
  mergeParentChild_ok := h.mergeParentChild_ok

theorem StateRelExtPinStable.trivial (sc : CharonStateCtx T GF Eff pc krate fd) :
    StateRelExtPinStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) where
  valToSym_ok := by intros; trivial
  valToSymB_ok := by intros; trivial
  anonToAbs_ok := by intros; trivial
  borToAbs_ok := by intros; trivial
  pushEmptyAbs_ok := by intros; trivial
  absPerm_ok := by intros; trivial
  absEndDupSharedBorrow_ok := by intros; trivial
  absEndSharedLoanDrop_ok := by intros; trivial
  clearAbs_ok := by intros; trivial
  mergeAbs_ok := by intros; trivial
  mergeParentChild_ok := by intros; trivial
  freshSharedBorrow_ok := by intros; trivial
  splitProjTuple_ok := by intros; trivial
  splitProjRegions_ok := by intros; trivial
  freshSharedLoan_ok := by intros; trivial
  splitProjAdt_ok := by intros; trivial
  freshMutLoanAbs_ok := by intros; trivial
  reborrowMutBorAbs_ok := by intros; trivial
  reborrowMutLoanAbs_ok := by intros; trivial
  join := StateRelJoinExtPinStable.trivial sc

/-- Remaining per-rule `StateRelStepWithEnv` leaf handlers from sibling modules
    (`StateRelSoundToAbsBor` for `M53` and `StateRelSoundSplitProj` for `M55`), each receiving
    its per-rule `hExtPin` stability premise directly (discharged from `StateRelExtPinStable`
    in `mkStateRelLeafHandlers_ext`) and synced to Pass-5 `StateRelStepWithEnv` (`[P1-B112-1,2]`, `[P1-B114-1..3]`). -/
structure StateRelRemainingLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) where
  valToSym_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      h.read? Ω = some v → v.hasNoLoansOrBorrows = true →
      (v.isPlain = true ∧ Ω'.boxDerefPtrsAlive ∧
        (h.insideLoanShr = false ∨ ∃ σ_cur, v = .sym σ_cur ty ∧ ty.isSlice = false)) →
      ty.hasBorrows = false →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      Ω.SymFresh σ → h.write? Ω (.sym σ ty) = some Ω' →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a) →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook Ω' L S slotRes U edges ectx F_abs shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure (env_exec.insertVal σ ty a)
         | none => Aeneas.ITree.ub "missing valToSym value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  valToSymB_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      h.read? Ω = some v → h.insideBorrowMut = false →
      (h.insideLoanShr = false ∧ Ω_mid.boxDerefPtrsAlive) →
      v.hasNoLoans = true → v.hasNoSymB = true → v.mutBorrowPayloadsPlain = true →
      v.canMove = true → ty.hasBorrows = true → ty.projRegions ≠ [] →
      ty.flatMut = true → regions.all (· != .erased) = true →
      ty.allRegions.all (· != .erased) = true →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      Ω.SymFresh σ → Ω.AbsIdFresh aid →
      ToAbs krate sc.opaqueAdts v As → h.write? Ω (.symB σ ty) = some Ω_mid →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a) →
      absListLoanCompat Ω_mid As = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L S slotRes slotRes' U edges ectx F_abs fs_new shrReqs extRet,
          let A_new : RegionAbs :=
            { id := aid, regions := regions,
              entries := As.flatMap RegionAbs.entries ++
                ty.projRegions.map (fun r => .projLoans σ ty [r]) }
          A_new.entries.length = fs_new.length →
          (∀ k, (∀ r, k ≠ .proj σ r) → slotRes' k = slotRes k) →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook (Ω_mid.pushAbs A_new) L S slotRes' U edges ectx
            (fun id => if id == aid then fs_new else F_abs id) shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure ((env_exec.insertVal σ ty a).insertBack aid
             (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
         | none => Aeneas.ITree.ub "missing valToSymB value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω_mid.pushAbs
              { id := aid, regions := regions,
                entries := As.flatMap RegionAbs.entries ++
                  ty.projRegions.map (fun r => .projLoans σ ty [r]) }) env' extHook)
  anonToAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal}
      {regions : List RegionVar} {As : List RegionAbs}
      {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
      Ω.getAnon? u = some v → regions.all (· != .erased) = true →
      ToAbs krate sc.opaqueAdts v As → (∀ A ∈ As, Ω.AbsIdFresh A.id) →
      ToAbsBackSync krate sc.opaqueAdts sc.ctx sc.sglobSig Ω v As xf →
      absListLoanCompat ((Ω.eraseAnon u).pushAbsList As) As = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L S slotRes slotRes' U U' edges ectx ectx' F_abs F_abs' shrReqs extRet,
          (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
          (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
          (∀ ℓ ∈ sc.ext.mutLoans, U' (L ℓ) = U (L ℓ)) →
          ectx'.edgeRes = ectx.edgeRes →
          (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
          (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook ((Ω.eraseAnon u).pushAbsList As) L S slotRes' U' edges ectx' F_abs' shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr ((Ω.eraseAnon u).pushAbsList As) env' extHook)
  borToAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal}
      {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
      {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
      h.read? Ω = some v → v.hasOuterLoan = false → v.isBot = false →
      h.insideBorrowMut = false → (h.insideLoanShr = false ∧ Ω₁.boxDerefPtrsAlive) →
      regions.all (· != .erased) = true →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      ToAbs krate sc.opaqueAdts v As → (∀ A ∈ As, Ω.AbsIdFresh A.id) →
      h.write? Ω (.bot ty) = some Ω₁ →
      ToAbsBackSync krate sc.opaqueAdts sc.ctx sc.sglobSig Ω v As xf →
      absListLoanCompat (Ω₁.pushAbsList As) As = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L S slotRes slotRes' U U' edges ectx ectx' F_abs F_abs' shrReqs extRet,
          (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
          (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
          (∀ ℓ ∈ sc.ext.mutLoans, U' (L ℓ) = U (L ℓ)) →
          ectx'.edgeRes = ectx.edgeRes →
          (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
          (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook (Ω₁.pushAbsList As) L S slotRes' U' edges ectx' F_abs' shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω₁.pushAbsList As) env' extHook)
  freshSharedBorrow_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {ℓ : LLBC.Loan} {u : LLBC.Unnamed} {ty : SymTy}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      StateRelStepRel krate sc.opaqueAdts Ω (.freshSharedBorrow h ℓ u ty) Ω' →
      h.insideLoanShr = false →
      (∀ env a, valOf env = some a ↔
        ∃ snap, h.read? Ω = some (.loanShr ℓ snap) ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals snap ty a) →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook Ω' L S slotRes U edges ectx F_abs shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some _ => pure env_exec
         | none => Aeneas.ITree.ub "freshSharedBorrow snapshot eval failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  freshSharedLoan_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan},
      h.read? Ω = some v → h.hasPhysicalPlace = true → (h.isLocal = true → h.ctx.hasNoSlice = true) →
      (h.insideLoanShr = false ∧ Ω'.boxDerefPtrsAlive) → v.isLoanShr = false →
      v.hasLoans = false → v.srHasNoBot = true →
      v.hasResBorrow = false → v.hasIgnored = false →
      v.hasNoSymB = true → (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      Ω.LoanFresh ℓ_new →
      h.write? Ω (.loanShr ℓ_new v) = some Ω' →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L L' S S' slotRes U edges ectx F_abs shrReqs extRet,
          (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
          (∀ ℓ_p, (S.get? ℓ_p).isSome = true → S'.get? ℓ_p = S.get? ℓ_p) →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook Ω' L' S' slotRes U edges ectx F_abs shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.mintFreshLoan Ω.allLoans ℓ_new)) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  splitProjAdt_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
      {pre suf repl : List AbsProjEntry},
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl →
      checkProjSlotTyCoherent (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
          let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
          let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
          let F_abs' := fun id => if id == A.id then fs' else F_abs id
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook Ω' L S slotRes U edges ectx F_abs' shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env' extHook)
  freshMutLoanAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      h.read? Ω = some v → h.hasPhysicalPlace = true →
      (h.insideLoanShr = false ∧ Ω₁.boxDerefPtrsAlive) → v.isPlain = true →
      ty?.orElse (fun _ => v.ty?) = some ty → ty.hasBorrows = false →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      regions.all (· != .erased) = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.loanMut ℓ_new ty) = some Ω₁ →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a) →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L L' S slotRes slotRes' U U' edges ectx ectx' F_abs f_new shrReqs extRet,
          let A_new : RegionAbs := { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty)] }
          f_new.length = A_new.entries.length →
          (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
          (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
          (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
          (∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ)) →
          ectx'.edgeRes = ectx.edgeRes →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
            (fun id => if id == aid then f_new else F_abs id) shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure ((env_exec.mintFreshLoan Ω.allLoans ℓ_new).insertBack aid
             (fun _ => pure ((SlotValMap.empty sc.ctx).insert (.loan ℓ_new) ty a)))
         | none => Aeneas.ITree.ub "missing freshMutLoanAbs value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty)] }) env' extHook)
  reborrowMutBorAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy},
      h.read? Ω = some (.borrowMut ℓ₀ v) → h.insideLoanShr = false →
      v.srHasNoBot = true → ty?.orElse (fun _ => v.ty?) = some ty →
      ((!ty.hasBorrows) || ty.nestedMutShapeOk) = true →
      valMatchesErasedTy krate sc.opaqueAdts v ty = true →
      regions.all (· != .erased) = true →
      Ω.hasLoanMut ℓ₀ = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.borrowMut ℓ_new v) = some Ω₁ →
      loanMutEraseTyCompat Ω ℓ₀ ty = true →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L L' S slotRes slotRes' U U' edges ectx ectx' F_abs f_new shrReqs extRet,
          let A_new : RegionAbs :=
            { id := aid, regions := regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }
          f_new.length = A_new.entries.length →
          (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
          (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
          (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
          (∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ)) →
          ectx'.edgeRes = ectx.edgeRes →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
            (fun id => if id == aid then f_new else F_abs id) shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (let env₀ := env_exec.mintFreshLoan Ω.allLoans ℓ_new
         let env₁ :=
           if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
           else env₀
         pure (env₁.insertBack aid fun m_in =>
           match m_in.getTyped? (.loan ℓ_new) ty with
           | some a => pure ((SlotValMap.empty sc.ctx).insert (.loan ℓ₀) ty a)
           | none => Aeneas.ITree.ub "missing reborrowMutBorAbs input")) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs
              { id := aid, regions := regions,
                entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }) env' extHook)
  reborrowMutLoanAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar},
      h.read? Ω = some (.loanMut ℓ₀ ty) → h.hasPhysicalPlace = true →
      h.insideLoanShr = false →
      ((!ty.hasBorrows) || ty.nestedMutShapeOk) = true →
      regions.all (· != .erased) = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.loanMut ℓ_new ty) = some Ω₁ →
      (StateWF krate sc.opaqueAdts sc.ext Ω →
        ∀ L L' S slotRes slotRes' U U' edges ectx ectx' F_abs f_new shrReqs extRet,
          let A_new : RegionAbs :=
            { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }
          f_new.length = A_new.entries.length →
          (∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) →
          (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
          (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
          (∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ)) →
          ectx'.edgeRes = ectx.edgeRes →
          extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
          extHook (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
            (fun id => if id == aid then f_new else F_abs id) shrReqs extRet) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (let env₀ := env_exec.mintFreshLoan Ω.allLoans ℓ_new
         let env₁ :=
           if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
           else env₀
         pure (env₁.insertBack aid fun m_in =>
           match m_in.getTyped? (.loan ℓ₀) ty with
           | some a => pure ((SlotValMap.empty sc.ctx).insert (.loan ℓ_new) ty a)
           | none => Aeneas.ITree.ub "missing reborrowMutLoanAbs input")) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs
              { id := aid, regions := regions,
                entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }) env' extHook)

end StateRelInstContracts

/-! ## Section 2: `LUpd1` Adapters for `valToSym` & `splitProjAdt` -/

section StateRelInstAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Direct `LUpd1` adapter for `StateRelSoundToAbs.CharonStateInterp_valToSym_withExtPin` (`[P1-5]`). -/
theorem valToSym_lupd1_of_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal}
    {σ : SymId} {ty : SymTy} (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (hplain : v.isPlain = true) (hnoBorTy : ty.hasBorrows = false)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hfresh : Ω.SymFresh σ)
    (hwrite : h.write? Ω (.sym σ ty) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (hpbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      (∀ σ₀ e₀, wit.Γ_symB.get? σ₀ = some e₀ → e₀.valSym.containsSym σ = false) →
      PlainValBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglobSig Ω wit.Γ wit.Γ_symB wit.L wit.S γt env_exec h v σ ty)
    (hsub_ty : ∀ wit : CharonStateWit sc γt Ω env_exec, ValToSymHoleTyped sc Ω wit h ty)
    (hnotInShr_or_sym : h.insideLoanShr = false ∨
      ∃ σ_cur, v = .sym σ_cur ty ∧ ∀ el len, ty = .slice el → env_exec.vals σ_cur (.array el len) = none)
    (hbdp : ∀ (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal),
      BoxDerefTargetPreserved llbcLoc llbcLoc llbcAnon llbcAnon Ω Ω')
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extHook Ω' L S slotRes U edges ectx F_abs shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with
       | some a => pure (env_exec.insertVal σ ty a)
       | none => Aeneas.ITree.ub "missing valToSym value") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRel_fupd_to_lupd1_ext sc extHook extHook γt γf fr Ω Ω' env_exec TermPost Ψ _
    (CharonStateInterp_valToSym_withExtPin sc γt γf fr Ω Ω' env_exec valOf hread hnoLB hplain
      hnoBorTy hty hfresh hwrite hval hpbr hsub_ty hnotInShr_or_sym hbdp extHook hExtPin TermPost Ψ)

/-- Direct `LUpd1` adapter for `StateRelSoundSplitProjWrite.CharonStateInterp_splitProjAdt_withExtPin`. -/
theorem splitProjAdt_lupd1_of_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl)
    (hwrap : splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec = pure env')
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs')
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
        let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
        let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
        let F_abs' := fun id => if id == A.id then fs' else F_abs id
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extHook Ω' L S slotRes U edges ectx F_abs' shrReqs extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env_out : SymExecEnv sc.ctx, Ψ env_out ∗ CharonStateInterp sc γt γf fr Ω' env_out extHook) := by
  intro Ω'
  unfold LUpd1 LUpd
  iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_stateWF sc γt γf fr Ω env_exec extHook) $$ Hst with ⟨%hwf, Hst⟩
  have hfupd := CharonStateInterp_splitProjAdt_withExtPin sc γt γf fr Ω env_exec env'
    hA huniq hes hlen hsplit hwrap hvals' hio_eq hused_sub hbacks_ne hcoh_proj hdag_upd
    extHook (hExtPin hwf)
  imod hfupd $$ Hst Hpool Hwp with ⟨%env_out, Hpool', Hst', Hψ⟩
  imodintro; iframe Hframe Hpool'; iexists env_out; iframe Hψ Hst'

end StateRelInstAdapters

/-! ## Section 3: Concrete `mkStateRelLeafHandlers_ext` & `mkStateRelLeafHandlers` -/

section StateRelLeafBuilders

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Assemble `StateRelLeafHandlers sc extHook` concretely across all **7/7** `M54` rules,
    **2/8** `M55` pure projector rules (`splitProjTuple`, `splitProjRegions`), and all **6/6**
    `M56` rules (`weakenToBot`, `moveToAnon`, `eraseAnon`, `eraseAllAnons`, `substSymB`,
    `substLoan`), discharging all **25/25** `extHook` stability obligations from `hStab`. -/
noncomputable def mkStateRelLeafHandlers_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (hStab : StateRelExtPinStable sc extHook)
    (rem : StateRelRemainingLeafHandlers sc extHook) :
    StateRelLeafHandlers sc extHook where
  -- `M53` (`StateRelSoundToAbs` / `StateRelSoundToAbsBor`)
  valToSym_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω' h v σ ty} valOf
      hread hnoLB hplain hnoBorTy hty hfresh hwrite hval hbox_empty =>
    rem.valToSym_sound γt γf fr env_exec TermPost Ψ valOf
      hread hnoLB hplain hnoBorTy hty hfresh hwrite hval hbox_empty
      (fun hwf => hStab.valToSym_ok Ω Ω' h v σ ty hwf hread hnoLB hplain.1 hnoBorTy hfresh hwrite)
  valToSymB_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω_mid h v σ ty aid regions As} valOf
      hread hnotInBor hnotInShr hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat
      hnoErased htyNoErased hty hbackedMut hfreshSym hfreshAbs htoAbs hwrite hval hcompat hbox_empty =>
    rem.valToSymB_sound γt γf fr env_exec TermPost Ψ valOf
      hread hnotInBor hnotInShr hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat
      hnoErased htyNoErased hty hbackedMut hfreshSym hfreshAbs htoAbs hwrite hval hcompat hbox_empty
      (fun hwf => hStab.valToSymB_ok Ω Ω_mid h v σ ty aid regions As hwf
        hread hnotInBor hnotInShr.1 hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat
        hnoErased hfreshSym hfreshAbs htoAbs hwrite)
  anonToAbs_sound := fun γt γf fr env_exec TermPost Ψ {Ω u v regions As xf}
      hlook hnoErased htoAbs hfresh hsync hcompat hbox_empty =>
    rem.anonToAbs_sound γt γf fr env_exec TermPost Ψ
      hlook hnoErased htoAbs hfresh hsync hcompat hbox_empty
      (fun hwf => hStab.anonToAbs_ok Ω u v regions As hwf hlook hnoErased htoAbs hfresh hcompat)
  borToAbs_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω₁ h v regions ty As xf}
      hread hnoOut hnotBot hnotInBor hnotInShr hnoErased hty hbackedMut htoAbs hfresh hwrite hsync hcompat hbox_empty =>
    rem.borToAbs_sound γt γf fr env_exec TermPost Ψ
      hread hnoOut hnotBot hnotInBor hnotInShr hnoErased hty hbackedMut htoAbs hfresh hwrite hsync hcompat hbox_empty
      (fun hwf => hStab.borToAbs_ok Ω Ω₁ h v regions ty As hwf
        hread hnoOut hnotBot hnotInBor hnotInShr.1 hnoErased hbackedMut htoAbs hfresh hwrite hcompat)
  -- `M54` (`StateRelSoundMerge` + `StateRelSoundDropShr`: all 7/7 concrete!)
  pushEmptyAbs_sound γt γf fr env_exec TermPost Ψ hstep :=
    StateRelSound_pushEmptyAbs_lupd1_p2_ext sc extHook hStab.toMerge γt γf fr env_exec TermPost Ψ hstep
  absPerm_sound γt γf fr env_exec TermPost Ψ hstep :=
    StateRelSound_absPerm_lupd1_p2_ext sc extHook hStab.toMerge γt γf fr env_exec TermPost Ψ hstep
  absEndDupSharedBorrow_sound γt γf fr env_exec TermPost Ψ hstep :=
    StateRelSound_absEndDupSharedBorrow_lupd1_p2_ext sc extHook hStab.toMerge γt γf fr env_exec TermPost Ψ hstep
  absEndSharedLoanDrop_sound γt γf fr env_exec TermPost Ψ hstep :=
    StateRelSound_absEndSharedLoanDrop_lupd1_p2 sc extHook
      (fun wit F_abs' extShrRetired' => hStab.absEndSharedLoanDrop_ok wit F_abs' extShrRetired')
      γt γf fr env_exec TermPost Ψ hstep
  clearAbs_sound := fun γt γf fr env_exec TermPost Ψ {_ _} hA huniq hempty hparents hcanEnd hnoWaiter =>
    StateRelSound_clearAbs_lupd1_p2_ext sc extHook hStab.toMerge γt γf fr env_exec TermPost Ψ
      hA huniq hempty hparents hcanEnd hnoWaiter
  mergeAbs_sound := fun γt γf fr env_exec TermPost Ψ {_ _ _ _}
      hA₁ hA₂ hstep hnoConflict hnoOrphan hnoCrossWire hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor =>
    StateRelSound_mergeAbs_lupd1_p2_ext sc extHook hStab.toMerge γt γf fr env_exec TermPost Ψ
      hA₁ hA₂ hstep hnoConflict hnoOrphan hnoCrossWire hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor
  mergeParentChild_sound := fun γt γf fr env_exec TermPost Ψ {_ _ _ _}
      hA₁ hA₂ hstep hnoConflict hnoNestedParent hnoOrphan hparentCanEnd hnoCrossWire
      hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor =>
    StateRelSound_mergeParentChild_lupd1_p2_ext sc extHook hStab.toMerge γt γf fr env_exec TermPost Ψ
      hA₁ hA₂ hstep hnoConflict hnoNestedParent hnoOrphan hparentCanEnd hnoCrossWire
      hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor
  -- `M55` (`StateRelSoundSplitProjWrite` + `StateRelSoundSplitProj`)
  freshSharedBorrow_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω' h ℓ u ty} valOf hstep hnotInShr hval =>
    rem.freshSharedBorrow_sound γt γf fr env_exec TermPost Ψ valOf hstep hnotInShr hval
      (fun hwf => hStab.freshSharedBorrow_ok Ω Ω' h ℓ u ty hwf hstep)
  splitProjTuple_sound γt γf fr env_exec TermPost Ψ hstep := by
    cases hstep with
    | splitProjTuple hA huniq hes hlen hsplit =>
      unfold LUpd1 LUpd
      iintro Hst Hwp Hframe Hpool
      icases (CharonStateInterp_stateWF sc γt γf fr _ env_exec extHook) $$ Hst with ⟨%hwf, Hst⟩
      have hfupd := CharonStateInterp_splitProjTuple_withExtPin sc γt γf fr _ env_exec
        hA huniq hes hlen hsplit extHook
        (hStab.splitProjTuple_ok _ _ _ _ _ _ _ hwf hA huniq hes hlen hsplit)
      imod hfupd $$ Hst Hpool Hwp with ⟨%env', Hpool', Hst', Hψ⟩
      imodintro; iframe Hframe Hpool'; iexists env'; iframe Hψ Hst'
  splitProjRegions_sound γt γf fr env_exec TermPost Ψ hstep := by
    cases hstep with
    | splitProjRegions hA huniq hes hlen hsplit =>
      unfold LUpd1 LUpd
      iintro Hst Hwp Hframe Hpool
      icases (CharonStateInterp_stateWF sc γt γf fr _ env_exec extHook) $$ Hst with ⟨%hwf, Hst⟩
      have hfupd := CharonStateInterp_splitProjRegions_withExtPin sc γt γf fr _ env_exec
        hA huniq hes hlen hsplit extHook
        (hStab.splitProjRegions_ok _ _ _ _ _ _ _ _ _ hwf hA huniq hes hlen hsplit)
      imod hfupd $$ Hst Hpool Hwp with ⟨%env', Hpool', Hst', Hψ⟩
      imodintro; iframe Hframe Hpool'; iexists env'; iframe Hψ Hst'
  freshSharedLoan_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω' h v ℓ_new}
      hread hphys hnoSlice hnotInShr hnotLoanShr hnoLoans hnoBot hnoRes hnoIgn hnoSymB hbackedMut hfreshLoan hwrite =>
    rem.freshSharedLoan_sound γt γf fr env_exec TermPost Ψ
      hread hphys hnoSlice hnotInShr hnotLoanShr hnoLoans hnoBot hnoRes hnoIgn hnoSymB hbackedMut hfreshLoan hwrite
      (fun hwf => hStab.freshSharedLoan_ok Ω Ω' h v ℓ_new hwf hread hphys hnotInShr.1 hfreshLoan hwrite)
  splitProjAdt_sound := fun γt γf fr env_exec TermPost Ψ {Ω A idx e pre suf repl}
      hA huniq hes hlen hsplit hprojCoh =>
    rem.splitProjAdt_sound γt γf fr env_exec TermPost Ψ
      hA huniq hes hlen hsplit hprojCoh
      (fun hwf => hStab.splitProjAdt_ok Ω A idx e pre suf repl hwf hA huniq hes hlen hsplit)
  freshMutLoanAbs_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω₁ h v ℓ_new aid regions ty? ty} valOf
      hread hphys hnotInShr hplain hty hnoBorTy hmatch hnoErased hfreshLoan hfreshAbs hwrite hval hbox_empty =>
    rem.freshMutLoanAbs_sound γt γf fr env_exec TermPost Ψ (ty? := ty?) valOf
      hread hphys hnotInShr hplain hty hnoBorTy hmatch hnoErased hfreshLoan hfreshAbs hwrite hval hbox_empty
      (fun hwf => hStab.freshMutLoanAbs_ok Ω Ω₁ h v ℓ_new aid regions ty hwf
        hread hphys hnotInShr.1 hplain hnoBorTy hnoErased hfreshLoan hfreshAbs hwrite)
  reborrowMutBorAbs_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω₁ h ℓ₀ ℓ_new v aid regions ty? ty}
      hread hnotInShr hnoBot hty hnested hmatch hnoErased hbackedMut hfreshLoan hfreshAbs hwrite hcompat =>
    rem.reborrowMutBorAbs_sound γt γf fr env_exec TermPost Ψ (ty? := ty?)
      hread hnotInShr hnoBot hty hnested hmatch hnoErased hbackedMut hfreshLoan hfreshAbs hwrite hcompat
      (fun hwf => hStab.reborrowMutBorAbs_ok Ω Ω₁ h ℓ₀ ℓ_new v aid regions ty hwf
        hread hnotInShr hnoBot hnested hnoErased hbackedMut hfreshLoan hfreshAbs hwrite hcompat)
  reborrowMutLoanAbs_sound := fun γt γf fr env_exec TermPost Ψ {Ω Ω₁ h ℓ₀ ℓ_new ty aid regions}
      hread hphys hnotInShr hnested hnoErased hfreshLoan hfreshAbs hwrite =>
    rem.reborrowMutLoanAbs_sound γt γf fr env_exec TermPost Ψ
      hread hphys hnotInShr hnested hnoErased hfreshLoan hfreshAbs hwrite
      (fun hwf => hStab.reborrowMutLoanAbs_ok Ω Ω₁ h ℓ₀ ℓ_new ty aid regions hwf
        hread hphys hnotInShr hnested hnoErased hfreshLoan hfreshAbs hwrite)
  -- `M56` (`StateRelSoundJoin`: all 6/6 concrete!)
  weakenToBot_sound γt γf fr env_exec TermPost Ψ hstep hpureOk hdeinit :=
    StateRelSound_weakenToBot_pureOk_lupd1_p2_ext sc extHook hStab.join γt γf fr env_exec TermPost Ψ
      hstep hpureOk hdeinit
  moveToAnon_sound γt γf fr env_exec TermPost Ψ hstep hpureOk hndg hdeinit hcomp_hole :=
    StateRelSound_moveToAnon_pureOk_lupd1_p2_ext sc extHook hStab.join γt γf fr env_exec TermPost Ψ
      hstep hpureOk hndg hdeinit hcomp_hole
  eraseAnon_sound γt γf fr env_exec TermPost Ψ hstep :=
    StateRelSound_eraseAnon_lupd1_p2_ext sc extHook hStab.join γt γf fr env_exec TermPost Ψ hstep
  eraseAllAnons_sound γt γf fr env_exec TermPost Ψ hstep :=
    StateRelSound_eraseAllAnons_lupd1_p2_ext sc extHook hStab.join γt γf fr env_exec TermPost Ψ hstep
  substSymB_sound γt γf fr env_exec TermPost Ψ hbound hfresh hvalid :=
    StateRelSound_substSymB_lupd1_p2_ext sc extHook hStab.join γt γf fr env_exec TermPost Ψ
      hbound hfresh hvalid
  substLoan_sound γt γf fr env_exec TermPost Ψ hfresh hvalid hnotStat hptr_ne :=
    StateRelSound_substLoan_lupd1_p2_ext sc extHook hStab.join γt γf fr env_exec TermPost Ψ
      hfresh hvalid hnotStat hptr_ne

/-- Default-`extHook` specialization of `mkStateRelLeafHandlers_ext`. -/
noncomputable def mkStateRelLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (rem : StateRelRemainingLeafHandlers sc) :
    StateRelLeafHandlers sc :=
  mkStateRelLeafHandlers_ext sc (StateRelExtPinStable.trivial sc) rem

end StateRelLeafBuilders

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section StateRelSoundInstCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private noncomputable example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hStab : StateRelExtPinStable sc extHook)
    (rem : StateRelRemainingLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : StateRelStepWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω step Ω' xf)
    (hside : StateRelStepSideCond sc γt γf fr env_exec Ω step Ω' xf) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRelStepWithEnv_sound sc (mkStateRelLeafHandlers_ext sc hStab rem)
    γt γf fr env_exec TermPost Ψ hstep hside

private noncomputable example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (rem : StateRelRemainingLeafHandlers sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF)
    (hside : StateRelTraceSideCond sc γt γf fr hrel env_exec) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  stateRelWithEnv_sound sc (mkStateRelLeafHandlers sc rem)
    γt γf fr TermPost hrel env_exec Ψ hside

private noncomputable example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hStab : StateRelExtPinStable sc extHook)
    (rem : StateRelRemainingLeafHandlers sc extHook)
    (hok : StateRelStaticSideOk sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRelWithEnv_sound_of_staticOk sc (mkStateRelLeafHandlers_ext sc hStab rem)
    hok γt γf fr TermPost hrel env_exec Ψ

end StateRelSoundInstCanaries

end Aeneas.IrisWP
