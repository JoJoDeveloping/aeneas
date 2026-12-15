import Proofs.Aeneas.Sym.Checker.DagOutlivesPrepCall

/-!
# Certified Symbolic Body & Function Borrow Checker (`Aeneas.Sym.Checker.DagOutlivesPrep`)

Completes `M39` atop `Proofs.Aeneas.Sym.Checker.DagOutlivesPrepCall` (and `DagOutlivesPrepExpr` / `DagOutlivesPrepCore`):

- **Subsection 2C.3 — Certified Symbolic Body Checker & `BorrowChecksCharonGen` / `BorrowChecksDropGlue`**:
  - `SymStmtCert`, `SymBodyCert`, `SymDropGlueCert`, `checkSymStmts?` / `_sound`,
    `checkBorrowChecksCharon?` / `_sound`, `checkBorrowChecksDropGlue?` / `_sound`,
    and `mkBorrowChecksCharonGen` / `mkBorrowChecksDropGlue`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym.Checker

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

section BodyAndFunctionChecker

open Aeneas.ITree
open Aeneas.Std
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ### 2C.3 Certified Symbolic Body Checker & `BorrowChecksCharonGen` / `BorrowChecksDropGlue` Packagers -/

@[cbv_eval] theorem extractExtraBodyLocals?_go_cons_cbv
    (krate : Crate) (aliasFuel : Nat) (ld : LocalDecl) (rest : List LocalDecl) :
    extractExtraBodyLocals?.go krate aliasFuel (ld :: rest) =
      (SymTy.ofLLBCTy? krate aliasFuel ld.ty).bind fun ty =>
        (extractExtraBodyLocals?.go krate aliasFuel rest).map fun rest' =>
          (ld.index, ty.substRegion RegionVar.normalizeSig) :: rest' := by
  conv => lhs; unfold extractExtraBodyLocals?.go
  cases SymTy.ofLLBCTy? krate aliasFuel ld.ty <;>
    cases extractExtraBodyLocals?.go krate aliasFuel rest <;> rfl

/-- Per-statement certificate guiding `checkSymStmts?` through pre-reorg/state-rel, branches, loops, and returns. -/
inductive SymStmtCert where
  | plain (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (postRel : List StateRelStep := [])
  | retPrep (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (prepFuel : Nat := 64)
  | shallowBoxDrop (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
  | switchConcrete (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (armCerts : List SymStmtCert) (armEnd? : Option SymState := none)
      (joinState? : Option SymState := none) (joinRel : List StateRelStep := [])
  | switchSym (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (trueCerts falseCerts : List SymStmtCert)
      (trueEnd? falseEnd? : Option SymState := none)
      (joinState? : Option SymState := none)
      (trueJoinRel : List StateRelStep := []) (falseJoinRel : List StateRelStep := [])
  | switchInt (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (armCerts : List (List SymStmtCert)) (defaultCerts : List SymStmtCert)
      (armEnds? : List (Option SymState) := []) (defaultEnd? : Option SymState := none)
      (joinState? : Option SymState := none)
      (armJoinRels : List (List StateRelStep) := []) (defaultJoinRel : List StateRelStep := [])
  | switchEnumSym (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (armCerts : List (List SymStmtCert))
      (armEnds? : List (Option SymState) := [])
      (joinState? : Option SymState := none)
      (armJoinRels : List (List StateRelStep) := [])
  | loop (preReorg : List ReorgStep := []) (preRel : List StateRelStep := [])
      (invState : SymState) (initRel : List StateRelStep := [])
      (bodyCerts : List SymStmtCert) (brk0Join? : Option SymState := none)
  deriving Inhabited

/-- Function-level symbolic body certificate verified by `checkBorrowChecksCharon?`. -/
structure SymBodyCert where
  stmts       : List SymStmtCert
  preRetState : SymState
  prepFuel    : Nat := 64
  deriving Inhabited

/-- `drop_glue` body certificate verified by `checkBorrowChecksDropGlue?`. -/
structure SymDropGlueCert where
  stmts    : List SymStmtCert
  endState : SymState
  deriving Inhabited

private def SymStmtCert.preReorgOf : SymStmtCert → List ReorgStep
  | .plain r _ _ | .retPrep r _ _ | .shallowBoxDrop r _
  | .switchConcrete r _ _ _ _ _ | .switchSym r _ _ _ _ _ _ _ _
  | .switchInt r _ _ _ _ _ _ _ _ | .switchEnumSym r _ _ _ _ _
  | .loop r _ _ _ _ _ => r

private def SymStmtCert.preRelOf : SymStmtCert → List StateRelStep
  | .plain _ r _ | .retPrep _ r _ | .shallowBoxDrop _ r
  | .switchConcrete _ r _ _ _ _ | .switchSym _ r _ _ _ _ _ _ _
  | .switchInt _ r _ _ _ _ _ _ _ | .switchEnumSym _ r _ _ _ _
  | .loop _ r _ _ _ _ => r

/-- Postcondition box-deref-liveness invariant preserved across statement evaluation. -/
def SymPostAlive (post : SymPost) : Prop :=
  ∀ o Ω, post.get o = some Ω → Ω.boxDerefPtrsAlive

theorem SymPostAlive.ofRet {Ω : SymState} (h : Ω.boxDerefPtrsAlive) : SymPostAlive (.ofRet Ω) := by
  intro o Ω' ho
  cases o <;> simp [SymPost.get, SymPost.ofRet] at ho
  subst ho; exact h

theorem SymPostAlive.withNormal {post : SymPost} {Ω : SymState}
    (hp : SymPostAlive post) (h : Ω.boxDerefPtrsAlive) : SymPostAlive (post.withNormal Ω) := by
  intro o Ω' ho
  cases o with
  | cont_normal => simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho; exact h
  | brk d => exact hp (.brk d) _ ho
  | cont_loop d => exact hp (.cont_loop d) _ ho
  | ret => exact hp .ret _ ho

theorem SymPostAlive.clearNormal {post : SymPost} (hp : SymPostAlive post) :
    SymPostAlive { post with normal? := none } := by
  intro o Ω' ho
  cases o with
  | cont_normal => simp [SymPost.get] at ho
  | brk d => exact hp (.brk d) _ ho
  | cont_loop d => exact hp (.cont_loop d) _ ho
  | ret => exact hp .ret _ ho

theorem SymPostAlive.enterLoop {post : SymPost} {Ω_inv : SymState}
    (hp : SymPostAlive post) (h : Ω_inv.boxDerefPtrsAlive) : SymPostAlive (post.enterLoop Ω_inv) := by
  intro o Ω' ho
  cases o with
  | cont_normal => simp only [SymPost.get_enterLoop_normal, Option.some.injEq] at ho; subst ho; exact h
  | brk d =>
    cases d with
    | zero => exact hp .cont_normal _ ho
    | succ d' => exact hp (.brk d') _ ho
  | cont_loop d =>
    cases d with
    | zero => simp only [SymPost.get_enterLoop_cont_zero, Option.some.injEq] at ho; subst ho; exact h
    | succ d' => exact hp (.cont_loop d') _ ho
  | ret => exact hp .ret _ ho

private theorem dpPostRefines_clearNormal {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {post : SymPost} (hp : SymPostAlive post) :
    SymPostRefines krate opaqueAdts ctx sglob { post with normal? := none } post (fun _ env => pure env) := by
  intro o Ω₁ ho
  cases o with
  | cont_normal => simp [SymPost.get] at ho
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.brk d) _ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.cont_loop d) _ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (hp .ret _ ho)⟩

private theorem dpPostRefines_normalStep {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {post : SymPost} {Ω_br Ω_join : SymState} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : SymPostAlive post) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_br Ω_join xf) :
    SymPostRefines krate opaqueAdts ctx sglob (post.withNormal Ω_br) (post.withNormal Ω_join)
      (fun | .cont_normal => xf | _ => fun env => pure env) := by
  intro o Ω₁ ho
  cases o with
  | cont_normal =>
    simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho
    exact ⟨Ω_join, SymPost.get_withNormal_normal _ _, hrel⟩
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.brk d) _ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.cont_loop d) _ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (hp .ret _ ho)⟩

private theorem dpStateRelWithEnv_staticLoans_eq {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₀ Ω₁ : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : StateRelWithEnv krate opaqueAdts ctx sglob Ω₀ Ω₁ xf) : Ω₁.staticLoans = Ω₀.staticLoans := by
  induction h with
  | nil _ _ => rfl
  | cons hs _ ih => exact ih.trans (dagPrep_stateRelStepRel_staticLoans_eq hs.to_stepRel)

private theorem dpStorageDead_staticLoans_eq {Ω Ω' : SymState} {loc : LocalId} {ty : SymTy}
    (h : Ω.storageDead loc ty = some Ω') : Ω'.staticLoans = Ω.staticLoans := by
  dsimp only [SymState.storageDead] at h
  cases hl : Ω.getLocal? loc with
  | none => rw [hl] at h; cases h
  | some s =>
    cases s with
    | dead _ => rw [hl] at h; cases h; rfl
    | live v =>
      rw [hl] at h; dsimp only at h
      by_cases hpb : v.isPlainOrBot = true
      · simp only [hpb, ↓reduceIte, SymState.killLocal] at h
        rw [hl] at h; simp only [hpb, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨_, Ω₁⟩, ha, hk⟩
        have h1 : Ω₁.staticLoans = Ω.staticLoans := by
          dsimp only [SymState.allocAnon, SymState.allocAnonAt] at ha
          rw [hl] at ha; dsimp only at ha
          split at ha <;> try contradiction
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨_, rfl⟩; rfl
        have h2 : Ω'.staticLoans = Ω₁.staticLoans := by
          dsimp only [SymState.killLocal] at hk
          cases h2l : Ω₁.getLocal? loc <;> simp only [h2l] at hk <;> try contradiction
          rename_i s2; cases s2 <;> simp only at hk <;> try contradiction
          split at hk <;> try contradiction
          simp only [Option.some.injEq] at hk; subst hk; rfl
        exact h2.trans h1

private def dpRunPre? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) (preReorg : List ReorgStep) (preRel : List StateRelStep) : Option SymState :=
  (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg).bind
    (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd · preRel)

private theorem dp_ite_bool_false {c x : Bool}
    (h : (if c = true then false else x) = true) : c = false ∧ x = true := by
  cases c <;> simp_all

private theorem dpRunPre?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω Ω' : SymState} {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {tgt : SymEvalTarget ctx} {post : SymPost}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω preReorg preRel = some Ω')
    (hsub : StaticGlobalSigValid Ω' sglob →
      ∃ it, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' tgt post it)
    (htgt : tgt.isStmtOrStmts = true := by rfl) :
    ∃ it', SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it' := by
  dsimp only [dpRunPre?] at hpre
  rw [Option.bind_eq_some_iff] at hpre
  rcases hpre with ⟨Ω₁, hr1, hr2⟩
  obtain ⟨hm1, xf1, hre1⟩ := checkReorgTraceWithEnv?_sound hsglob hr1
  obtain ⟨hm2, xf2, hre2⟩ := checkStateRelTraceWithEnv?_sound (StaticGlobalSigValid.mono hsglob hm1) hr2
  obtain ⟨it, hit⟩ := hsub (StaticGlobalSigValid.mono hsglob (hm1.trans hm2))
  exact ⟨_, .reorgPre hre1 (.stateRelPre hre2 hit htgt) htgt⟩

/-- Single straight-line statement symbolic step (before `postRel`), used by `checkSymStmts?`. -/
def dagPrep_checkStraightStep? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat)
    (Ω : SymState) (s : Statement) : Option SymState :=
  match s with
  | .Assign dest rv =>
    let destTy? := placeSymTy? krate aliasFuel dest
    match dagPrep_evalRvalRange? krate opaqueAdts aliasFuel Ω.freshSym Ω rv destTy? with
    | none => none
    | some (v_new, τ_new, Ω₁, s₁) =>
      match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel s₁ Ω₁ dest with
      | none => none
      | some (sp, Ω₂, _) =>
        if !dagPrep_checkPlaceBounds Ω₂ sp then none
        else match resolvePlace? Ω₂ sp 16 with
        | none => none
        | some h_dest =>
          if !noAliasedBoxDerefPtr Ω₂ sp || !noAliasedBoxDerefPtrInVal v_new sp || h_dest.insideLoanShr then none
          else match h_dest.read? Ω₂, destTy? with
          | some v_old, some τ_dest =>
            if v_old.hasNoLoansOrBorrows && τ_new.eqUpToRegions τ_dest then
              h_dest.write? Ω₂ v_new
            else none
          | _, _ => none
  | .SetDiscriminant dest vid =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω dest with
    | none => none
    | some (sp, Ω₁) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h_dest =>
        if !noAliasedBoxDerefPtr Ω₁ sp || h_dest.insideLoanShr then none
        else match h_dest.read? Ω₁, placeSymTy? krate aliasFuel dest with
        | some v_old, some (.adt tid _ _ _ _) =>
          if !v_old.hasNoLoansOrBorrows || opaqueAdts.contains tid then none
          else match (krate.typeDecls[tid]?).join with
          | some td =>
            match td.kind with
            | .Enum variants =>
              match variants[vid]? with
              | some vd =>
                if vd.fields.isEmpty then h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value [])
                else none
              | none => none
            | _ => none
          | none => none
        | _, _ => none
  | .StorageLive loc =>
    if loc > argCount then
      match Ω.getLocal? loc with
      | some (.dead ty) | some (.live (.bot ty)) => some (Ω.storageLive loc ty)
      | _ => none
    else match Ω.getLocal? loc with
    | some (.live _) => some Ω
    | _ => none
  | .StorageDead loc =>
    if loc > argCount then
      if !noAliasedBoxDerefPtr Ω (.ofLocal loc) then none
      else match Ω.localSymTy? loc with
      | some ty => Ω.storageDead loc ty
      | none => none
    else some Ω
  | .PlaceMention pl =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω pl with
    | some (sp, Ω₁) => if dagPrep_checkPlaceBounds Ω₁ sp then some Ω₁ else none
    | none => none
  | .Drop pl fnPtr kind _ =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω pl with
    | none => none
    | some (sp, Ω₁) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h_pl =>
        if !noAliasedBoxDerefPtr Ω₁ sp then none
        else match kind, h_pl.read? Ω₁ with
        | .Conditional, some (.bot _) => some Ω₁
        | _, some v =>
          if h_pl.insideLoanShr then none
          else match placeSymTy? krate aliasFuel pl with
          | some ty =>
            if v.hasNoLoansOrBorrows && !v.isBot &&
               (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty)) &&
               dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 v ty then
              h_pl.write? Ω₁ (.bot ty)
            else none
          | none => none
        | _, none => none
  | .Assert data _ =>
    match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω data.cond with
    | some (_, .scalar .Bool, Ω₁) => some Ω₁
    | _ => none
  | .Call c dest _ =>
    match spec.callSig? c.func with
    | none => none
    | some info =>
      match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω dest with
      | none => none
      | some (sp_dest, Ω_destPre) =>
        if !dagPrep_checkPlaceBounds Ω_destPre sp_dest then none
        else match resolvePlace? Ω_destPre sp_dest 16 with
        | none => none
        | some h_destPre =>
          if !noAliasedBoxDerefPtr Ω_destPre sp_dest || h_destPre.insideLoanShr then none
          else match h_destPre.read? Ω_destPre, placeSymTy? krate aliasFuel dest with
          | some v_old, some τ_dest =>
            if v_old.hasNoLoansOrBorrows && info.sig.output.eqUpToRegions τ_dest then
              match h_destPre.write? Ω_destPre (.bot τ_dest) with
              | none => none
              | some Ω_preArgs =>
                match dagPrep_evalOperands? krate opaqueAdts aliasFuel Ω_preArgs c.args info.sig.inputs with
                | none => none
                | some (argVals, Ω_args) =>
                  match dagPrep_checkCallSite? krate opaqueAdts fd Ω_args info argVals with
                  | none => none
                  | some (v_ret, Ω_mid) =>
                    match resolvePlace? Ω_mid sp_dest 16 with
                    | none => none
                    | some h_destPost =>
                      if h_destPost.insideLoanShr then none
                      else h_destPost.write? Ω_mid v_ret
            else none
          | _, _ => none
  | .Nop => some Ω
  | _ => none

private theorem dagPrep_checkStraightStep?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {spec : SymOracleSpec} (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
    (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
    {argCount : Nat} {Ω Ω_mid Ω_fin : SymState} {s : Statement} {post₀ : SymPost}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob) (halive : SymPostAlive post₀)
    (hstep : dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω s = some Ω_mid)
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_mid Ω_fin xf_rel) :
    StaticLoansMono Ω Ω_fin ∧
      ∃ it, SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle
        argCount Ω s (post₀.withNormal Ω_fin) it := by
  have hmRel : StaticLoansMono Ω_mid Ω_fin :=
    staticLoans_eq_imp_mono (dpStateRelWithEnv_staticLoans_eq hrel)
  have hpostF : (post₀.withNormal Ω_fin).get .cont_normal = some Ω_fin := SymPost.get_withNormal_normal _ _
  have hpostM : (post₀.withNormal Ω_mid).get .cont_normal = some Ω_mid := SymPost.get_withNormal_normal _ _
  cases s with
  | Assign dest rv =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    cases hrv : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel Ω.freshSym Ω rv (placeSymTy? krate ctx.aliasFuel dest) with
    | none => rw [hrv] at hstep; cases hstep
    | some p =>
      rcases p with ⟨v_new, τ_new, Ω₁, s₁⟩; rw [hrv] at hstep; dsimp only at hstep
      cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₁ Ω₁ dest with
      | none => rw [hp] at hstep; cases hstep
      | some q =>
        rcases q with ⟨sp, Ω₂, s₂⟩; rw [hp] at hstep; dsimp only at hstep
        obtain ⟨_, hstep⟩ := dp_ite_none_some hstep
        have hbnd : dagPrep_checkPlaceBounds Ω₂ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₂ sp <;> simp_all
        cases hres : resolvePlace? Ω₂ sp 16 with
        | none => rw [hres] at hstep; cases hstep
        | some h_dest =>
          rw [hres] at hstep; dsimp only at hstep
          obtain ⟨hal, hstep⟩ := dp_ite_none_some hstep
          have hal' : (noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true) ∧ h_dest.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω₂ sp <;> cases h1v : noAliasedBoxDerefPtrInVal v_new sp <;> cases h2 : h_dest.insideLoanShr <;> simp_all
          cases hread : h_dest.read? Ω₂ with
          | none => rw [hread] at hstep; cases hstep
          | some v_old =>
            cases hty : placeSymTy? krate ctx.aliasFuel dest with
            | none => rw [hread, hty] at hstep; cases hstep
            | some τ_dest =>
              rw [hread, hty] at hstep; dsimp only at hstep
              obtain ⟨hc, hw⟩ := dp_ite_some hstep
              simp only [Bool.and_eq_true] at hc
              have hfr0 : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
                not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
              obtain ⟨hm1, _, hfr1, _, hevRv⟩ := dagPrep_evalRvalRange?_sound ctx hsglob hfr0 hrv
              obtain ⟨hm2, _, _, _, hevPl⟩ := dagPrep_evalPlaceExprRange?_sound ctx (StaticGlobalSigValid.mono hsglob hm1) hfr1 hp
              have hm3 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)
              exact ⟨((hm1.trans hm2).trans hm3).trans hmRel, _,
                .assign (Nat.le_refl _) hevRv hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                  hal'.1 hal'.2 hread hc.1 hty hc.2 hw hpostF hrel⟩
  | SetDiscriminant dest vid =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω dest with
    | none => rw [hp] at hstep; cases hstep
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hstep; dsimp only at hstep
      obtain ⟨_, hstep⟩ := dp_ite_none_some hstep
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hstep; cases hstep
      | some h_dest =>
        rw [hres] at hstep; dsimp only at hstep
        obtain ⟨hal, hstep⟩ := dp_ite_none_some hstep
        have hal' : noAliasedBoxDerefPtr Ω₁ sp = true ∧ h_dest.insideLoanShr = false := by
          cases h1 : noAliasedBoxDerefPtr Ω₁ sp <;> cases h2 : h_dest.insideLoanShr <;> simp_all
        cases hread : h_dest.read? Ω₁ with
        | none => rw [hread] at hstep; cases hstep
        | some v_old =>
          cases hty : placeSymTy? krate ctx.aliasFuel dest with
          | none => rw [hread, hty] at hstep; cases hstep
          | some tyD =>
            cases tyD with
            | adt tid rs ts cs trs =>
              rw [hread, hty] at hstep; dsimp only at hstep
              obtain ⟨hcond, hstep⟩ := dp_ite_none_some hstep
              have hcond' : v_old.hasNoLoansOrBorrows = true ∧ opaqueAdts.contains tid = false := by
                cases h1 : v_old.hasNoLoansOrBorrows <;> cases h2 : opaqueAdts.contains tid <;> simp_all
              cases htd : (krate.typeDecls[tid]?).join with
              | none => rw [htd] at hstep; cases hstep
              | some td =>
                rw [htd] at hstep; dsimp only at hstep
                cases hkind : td.kind with
                | Enum variants =>
                  rw [hkind] at hstep; dsimp only at hstep
                  cases hvd : variants[vid]? with
                  | none => rw [hvd] at hstep; cases hstep
                  | some vd =>
                    rw [hvd] at hstep; dsimp only at hstep
                    obtain ⟨hfl, hw⟩ := dp_ite_some hstep
                    have hfl' : vd.fields = [] := List.isEmpty_iff.mp hfl
                    obtain ⟨hm1, _, hevPl⟩ := dagPrep_evalPlaceExpr?_sound ctx hsglob hp
                    have hm2 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)
                    exact ⟨(hm1.trans hm2).trans hmRel, _,
                      .setDiscriminant hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                        hal'.1 hal'.2 hread hcond'.1 hty hcond'.2 htd hkind hvd hfl' hw hpostF hrel⟩
                | _ => rw [hkind] at hstep; cases hstep
            | _ => rw [hread, hty] at hstep; cases hstep
  | StorageLive loc =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    by_cases hgt : loc > argCount
    · simp only [hgt, ↓reduceIte] at hstep
      cases hl : Ω.getLocal? loc with
      | none => rw [hl] at hstep; cases hstep
      | some sl =>
        cases sl with
        | dead ty =>
          rw [hl] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
          exact ⟨hmRel, _, .storageLiveExtra hgt (.inl hl) hpostF hrel⟩
        | live v =>
          cases v with
          | bot ty =>
            rw [hl] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
            exact ⟨hmRel, _, .storageLiveExtra hgt (.inr hl) hpostF hrel⟩
          | _ => rw [hl] at hstep; cases hstep
    · simp only [hgt, ↓reduceIte] at hstep
      cases hl : Ω.getLocal? loc with
      | none => rw [hl] at hstep; cases hstep
      | some sl =>
        cases sl with
        | dead _ => rw [hl] at hstep; cases hstep
        | live v =>
          rw [hl] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
          exact ⟨hmRel, _, .postWeaken (.storageLiveParam (Nat.le_of_not_lt hgt) hl hpostM)
            (dpPostRefines_normalStep halive hrel)⟩
  | StorageDead loc =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    by_cases hgt : loc > argCount
    · simp only [hgt, ↓reduceIte] at hstep
      obtain ⟨_, hstep⟩ := dp_ite_none_some hstep
      have hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true := by
        cases hb : noAliasedBoxDerefPtr Ω (.ofLocal loc) <;> simp_all
      cases hty : Ω.localSymTy? loc with
      | none => rw [hty] at hstep; cases hstep
      | some ty =>
        rw [hty] at hstep
        exact ⟨staticLoans_eq_imp_mono (dpStorageDead_staticLoans_eq hstep) |>.trans hmRel, _,
          .storageDead hgt hbox hty hstep hpostF hrel⟩
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      exact ⟨hmRel, _, .postWeaken (.storageDeadParam (Nat.le_of_not_lt hgt) hpostM)
        (dpPostRefines_normalStep halive hrel)⟩
  | PlaceMention pl =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl with
    | none => rw [hp] at hstep; cases hstep
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hstep; dsimp only at hstep
      obtain ⟨hbnd, hstep⟩ := dp_ite_some hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      obtain ⟨hm1, _, hevPl⟩ := dagPrep_evalPlaceExpr?_sound ctx hsglob hp
      exact ⟨hm1.trans hmRel, _, .postWeaken (.placeMention hevPl (dagPrep_checkPlaceBounds_sound hbnd) hpostM)
        (dpPostRefines_normalStep halive hrel)⟩
  | Drop pl fnPtr kind uw =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl with
    | none => rw [hp] at hstep; cases hstep
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hstep; dsimp only at hstep
      obtain ⟨_, hstep⟩ := dp_ite_none_some hstep
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hb : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hstep; cases hstep
      | some h_pl =>
        rw [hres] at hstep; dsimp only at hstep
        obtain ⟨_, hstep⟩ := dp_ite_none_some hstep
        have hbox : noAliasedBoxDerefPtr Ω₁ sp = true := by cases hb : noAliasedBoxDerefPtr Ω₁ sp <;> simp_all
        obtain ⟨hm1, _, hevPl⟩ := dagPrep_evalPlaceExpr?_sound ctx hsglob hp
        have hs1 := StaticGlobalSigValid.mono hsglob hm1
        have doActive : ∀ v, h_pl.read? Ω₁ = some v →
            (if h_pl.insideLoanShr then none
             else match placeSymTy? krate ctx.aliasFuel pl with
             | some ty =>
               if v.hasNoLoansOrBorrows && !v.isBot &&
                  (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty)) &&
                  dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
                 h_pl.write? Ω₁ (.bot ty)
               else none
             | none => none) = some Ω_mid →
            StaticLoansMono Ω Ω_fin ∧
              ∃ it, SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle
                argCount Ω (.Drop pl fnPtr kind uw) (post₀.withNormal Ω_fin) it := fun v hread ha => by
          obtain ⟨hns, ha⟩ := dp_ite_none_some ha
          cases hty : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hty] at ha; cases ha
          | some ty =>
            rw [hty] at ha; dsimp only at ha
            obtain ⟨hcond, hw⟩ := dp_ite_some ha
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hcond
            rcases hcond with ⟨⟨⟨hnlb, hnb⟩, hno⟩, hcan⟩
            have hdropEq := hdrop fnPtr ty
            have hnonNoop : dropOracle.isNoopDrop fnPtr ty = false →
                v.srHasNoBot = true ∧ valMatchesErasedTy krate opaqueAdts v ty = true ∧
                (boxDerefPtrPlacesInVal v).isEmpty = true := fun hfalse => by
              rw [hdropEq] at hfalse
              rcases hno with hn | ⟨⟨h1, h2⟩, h3⟩
              · rw [hn] at hfalse; cases hfalse
              · exact ⟨h1, h2, h3⟩
            have hval := evalSymValFn?_spec hs1 hcan
            have hm2 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)
            exact ⟨(hm1.trans hm2).trans hmRel, _,
              .dropActive (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty)
                hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                hbox hns hread hnlb hnb hty hnonNoop hw hpostF hrel (fun env a => hval env.vals a)⟩
        cases hread : h_pl.read? Ω₁ with
        | none => cases kind <;> rw [hread] at hstep <;> cases hstep
        | some v =>
          cases kind with
          | Precise => exact doActive v hread (by simpa [hread] using hstep)
          | Conditional =>
            cases v with
            | bot ty =>
              rw [hread] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              exact ⟨hm1.trans hmRel, _, .postWeaken (.dropConditionalBot hevPl (dagPrep_checkPlaceBounds_sound hbnd)
                (resolvePlace?_sound hres) hbox hread hpostM) (dpPostRefines_normalStep halive hrel)⟩
            | _ => exact doActive _ hread (by rw [hread] at hstep; exact hstep)
  | Assert data _ =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω data.cond with
    | none => rw [ho] at hstep; cases hstep
    | some p =>
      rcases p with ⟨vc, τc, Ω₁⟩; cases τc with
      | scalar sc =>
        cases sc with
        | Bool =>
          simp only [ho, Option.some.injEq] at hstep; subst hstep
          obtain ⟨hm1, _, hevC⟩ := dagPrep_evalOperand?_sound ctx hsglob ho
          exact ⟨hm1.trans hmRel, _, .postWeaken (.assert hevC hpostM) (dpPostRefines_normalStep halive hrel)⟩
        | _ => rw [ho] at hstep; cases hstep
      | _ => rw [ho] at hstep; cases hstep
  | Call c dest _ =>
    dsimp only [dagPrep_checkStraightStep?] at hstep
    cases hsig : spec.callSig? c.func with
    | none => rw [hsig] at hstep; cases hstep
    | some info =>
      rw [hsig] at hstep; dsimp only at hstep
      have hcallEq := hcall c.func
      rw [hsig, Option.map_eq_some_iff] at hcallEq
      rcases hcallEq with ⟨entry, hentry, hinfo⟩
      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω dest with
      | none => rw [hp] at hstep; cases hstep
      | some p =>
        rcases p with ⟨sp_dest, Ω_destPre⟩; rw [hp] at hstep; dsimp only at hstep
        obtain ⟨_, hstep⟩ := dp_ite_none_some hstep
        have hbnd : dagPrep_checkPlaceBounds Ω_destPre sp_dest = true := by
          cases hb : dagPrep_checkPlaceBounds Ω_destPre sp_dest <;> simp_all
        cases hresPre : resolvePlace? Ω_destPre sp_dest 16 with
        | none => rw [hresPre] at hstep; cases hstep
        | some h_destPre =>
          rw [hresPre] at hstep; dsimp only at hstep
          obtain ⟨hal, hstep⟩ := dp_ite_none_some hstep
          have hal' : noAliasedBoxDerefPtr Ω_destPre sp_dest = true ∧ h_destPre.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω_destPre sp_dest <;> cases h2 : h_destPre.insideLoanShr <;> simp_all
          cases hread : h_destPre.read? Ω_destPre with
          | none => rw [hread] at hstep; cases hstep
          | some v_old =>
            cases hty : placeSymTy? krate ctx.aliasFuel dest with
            | none => rw [hread, hty] at hstep; cases hstep
            | some τ_dest =>
              rw [hread, hty] at hstep; dsimp only at hstep
              obtain ⟨hc, hstep⟩ := dp_ite_some hstep
              simp only [Bool.and_eq_true] at hc
              cases hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) with
              | none => rw [hdeinit] at hstep; cases hstep
              | some Ω_preArgs =>
                rw [hdeinit] at hstep; dsimp only at hstep
                cases hargs : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω_preArgs c.args info.sig.inputs with
                | none => rw [hargs] at hstep; cases hstep
                | some q =>
                  rcases q with ⟨argVals, Ω_args⟩; rw [hargs] at hstep; dsimp only at hstep
                  cases hcs : dagPrep_checkCallSite? krate opaqueAdts fd Ω_args info argVals with
                  | none => rw [hcs] at hstep; cases hstep
                  | some r =>
                    rcases r with ⟨v_ret, Ω_mid'⟩; rw [hcs] at hstep; dsimp only at hstep
                    cases hresPost : resolvePlace? Ω_mid' sp_dest 16 with
                    | none => rw [hresPost] at hstep; cases hstep
                    | some h_destPost =>
                      rw [hresPost] at hstep; dsimp only at hstep
                      obtain ⟨hnsPost', hw⟩ := dp_ite_none_some hstep
                      have hnsPost : h_destPost.insideLoanShr = false := by
                        cases hns : h_destPost.insideLoanShr <;> simp_all
                      obtain ⟨hm1, _, hevPl⟩ := dagPrep_evalPlaceExpr?_sound ctx hsglob hp
                      have hm2 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hdeinit)
                      have hargs' : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω_preArgs c.args entry.inputTys =
                          some (argVals, Ω_args) := by rw [← entry.hsigIn, hinfo]; exact hargs
                      obtain ⟨hm3, _, hevArgs⟩ := dagPrep_evalOperands?_sound ctx c.args entry.inputTys Ω_preArgs Ω_args argVals
                        (StaticGlobalSigValid.mono hsglob (hm1.trans hm2)) hargs'
                      obtain ⟨hm4, ⟨matchAbs⟩⟩ := dagPrep_checkCallSite?_sound hcs
                      have matchAbs' : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid' entry.info argVals v_ret := by
                        rw [hinfo]; exact matchAbs
                      have htyEq : entry.outputTy.eqUpToRegions τ_dest = true := by
                        rw [← entry.hsigOut, hinfo]; exact hc.2
                      have hm5 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)
                      exact ⟨((((hm1.trans hm2).trans hm3).trans hm4).trans hm5).trans hmRel, _,
                        .call hentry hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hresPre)
                          hal'.1 hal'.2 hread hc.1 hty hdeinit hevArgs (resolvePlace?_sound hresPost)
                          hnsPost htyEq hw hpostF hrel (matchAbs := matchAbs')⟩
  | Nop =>
    simp only [dagPrep_checkStraightStep?, Option.some.injEq] at hstep; subst hstep
    exact ⟨hmRel, _, .postWeaken (.nop hpostM) (dpPostRefines_normalStep halive hrel)⟩
  | _ => simp [dagPrep_checkStraightStep?] at hstep

private theorem dp_sizeOf_mem_lt {α : Type _} [SizeOf α] {a : α} {xs : List α} (h : a ∈ xs) :
    sizeOf a < sizeOf xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · simp +arith
    · have := ih htl; simp +arith; omega

private theorem dp_sizeOf_getElem?_lt {α : Type _} [SizeOf α] {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : sizeOf a < sizeOf xs :=
  dp_sizeOf_mem_lt (List.mem_of_getElem? h)

private theorem dp_sizeOf_blk_lt_stmt {data : SwitchData} {branches : List Block} {i : Nat} {blk : Block}
    (h : branches[i]? = some blk) : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := by
  have h1 := dp_sizeOf_getElem?_lt h
  have h2 : sizeOf blk.statements < sizeOf blk := by cases blk; simp +arith
  omega

private theorem dp_sizeOf_loop_lt_stmt (body : Block) :
    sizeOf body.statements < 1 + sizeOf body := by
  have h1 : sizeOf body.statements < sizeOf body := by cases body; simp +arith
  omega

def dpLlbcRegionBeq : MiniRust.LLBC.Reg.Region → MiniRust.LLBC.Reg.Region → Bool
  | .Static, .Static => true
  | .Var v1, .Var v2 => decide (v1 = v2)
  | .Body i1, .Body i2 => i1 == i2
  | .Erased, .Erased => true
  | _, _ => false

theorem dpLlbcRegionBeq_sound {r1 r2 : MiniRust.LLBC.Reg.Region}
    (h : dpLlbcRegionBeq r1 r2 = true) : r1 = r2 := by
  cases r1 <;> cases r2 <;> simp only [dpLlbcRegionBeq] at h <;> try cases h
  · rfl
  · rw [decide_eq_true_eq.mp h]
  · rw [beq_iff_eq.mp h]
  · rfl

def dpLlbcTyBeq (fuel : Nat) (t1 t2 : MiniRust.LLBC.Reg.Ty) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match t1, t2 with
    | .Scalar s1, .Scalar s2 => decide (s1 = s2)
    | .Slice e1, .Slice e2 => dpLlbcTyBeq fuel e1 e2
    | .Ref p1 k1 r1, .Ref p2 k2 r2 =>
      decide (k1 = k2) && dpLlbcRegionBeq r1 r2 && dpLlbcTyBeq fuel p1 p2
    | .RawPtr p1 k1, .RawPtr p2 k2 => decide (k1 = k2) && dpLlbcTyBeq fuel p1 p2
    | .Adt r1, .Adt r2 =>
      (r1.id == r2.id) &&
      decide (r1.builtin = r2.builtin) &&
      r1.generics.constGenerics.isEmpty && r2.generics.constGenerics.isEmpty &&
      r1.generics.traitRefs.isEmpty && r2.generics.traitRefs.isEmpty &&
      (r1.generics.regions.length == r2.generics.regions.length) &&
      (List.zip r1.generics.regions r2.generics.regions).all (fun p => dpLlbcRegionBeq p.1 p.2) &&
      (r1.generics.types.length == r2.generics.types.length) &&
      (List.zip r1.generics.types r2.generics.types).all (fun p => dpLlbcTyBeq fuel p.1 p.2)
    | .Never, .Never => true
    | .TypeVar v1, .TypeVar v2 => decide (v1 = v2)
    | .PtrMetadata p1, .PtrMetadata p2 => dpLlbcTyBeq fuel p1 p2
    | .Error s1, .Error s2 => s1 == s2
    | _, _ => false

theorem dpListZipAll_eq {α : Type _} (p : α → α → Bool)
    (hp : ∀ a b, p a b = true → a = b) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (List.zip xs ys).all (fun xy => p xy.1 xy.2) = true → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    have hxy := hp x y hall.1
    have htl := dpListZipAll_eq p hp xs ys (by simpa using hlen) hall.2
    rw [hxy, htl]

theorem dpLlbcTyBeq_sound : ∀ (fuel : Nat) {t1 t2 : MiniRust.LLBC.Reg.Ty},
    dpLlbcTyBeq fuel t1 t2 = true → t1 = t2
  | 0, _, _, h => by simp [dpLlbcTyBeq] at h
  | fuel + 1, t1, t2, h => by
    cases t1 <;> cases t2 <;> simp only [dpLlbcTyBeq] at h <;> try exact absurd h (by decide)
    · exact congrArg _ (decide_eq_true_eq.mp h)
    · exact congrArg _ (dpLlbcTyBeq_sound fuel h)
    · rename_i ref1 ref2
      rcases ref1 with ⟨id1, g1, b1⟩; rcases ref2 with ⟨id2, g2, b2⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hid, hb⟩, hcg1⟩, hcg2⟩, htr1⟩, htr2⟩, hrl⟩, hrs⟩, htl⟩, hts⟩
      have heq_r := dpListZipAll_eq dpLlbcRegionBeq (fun _ _ => dpLlbcRegionBeq_sound)
        g1.regions g2.regions hrl (List.all_eq_true.mpr hrs)
      have heq_t := dpListZipAll_eq (dpLlbcTyBeq fuel) (fun _ _ => dpLlbcTyBeq_sound fuel)
        g1.types g2.types htl (List.all_eq_true.mpr hts)
      cases g1; cases g2; simp only at hid hb hcg1 hcg2 htr1 htr2 heq_r heq_t
      rw [hid, hb, hcg1, hcg2, htr1, htr2, heq_r, heq_t]
    · simp only [Bool.and_eq_true] at h
      rw [decide_eq_true_eq.mp h.1.1, dpLlbcRegionBeq_sound h.1.2, dpLlbcTyBeq_sound fuel h.2]
    · simp only [Bool.and_eq_true] at h
      rw [decide_eq_true_eq.mp h.1, dpLlbcTyBeq_sound fuel h.2]
    · rfl
    · exact congrArg _ (decide_eq_true_eq.mp h)
    · exact congrArg _ (dpLlbcTyBeq_sound fuel h)
    · exact congrArg _ (beq_iff_eq.mp h)

def dpPlaceLocalBeq (p1 p2 : MiniRust.LLBC.Reg.Place) : Bool :=
  match p1.kind, p2.kind with
  | .Local id1, .Local id2 => (id1 == id2) && dpLlbcTyBeq 16 p1.ty p2.ty
  | _, _ => false

theorem dpPlaceLocalBeq_sound {p1 p2 : MiniRust.LLBC.Reg.Place}
    (h : dpPlaceLocalBeq p1 p2 = true) : p1 = p2 := by
  cases p1; cases p2; rename_i k1 t1 k2 t2
  cases k1 <;> cases k2 <;> simp only [dpPlaceLocalBeq, Bool.and_eq_true, beq_iff_eq] at h <;>
    try exact absurd h (by decide)
  rw [h.1, dpLlbcTyBeq_sound 16 h.2]

private def dpCheckShallowBoxDrop? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : Call) : Option SymState :=
  if !isShallowBoxDropCall krate c.func then none
  else match c.args with
  | [.Move tmpPl'] =>
    if dpPlaceLocalBeq tmpPl' tmpPl then
      match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω bPl with
      | some (sp_b, Ω_b) =>
        if !dagPrep_checkPlaceBounds Ω_b sp_b then none
        else match resolvePlace? Ω_b sp_b 16 with
        | some h_b =>
          if !noAliasedBoxDerefPtr Ω_b sp_b || h_b.insideLoanShr then none
          else match placeSymTy? krate aliasFuel bPl, h_b.read? Ω_b with
          | some (.box innerTy), some (.box (.bot innerTy')) =>
            if innerTy' != innerTy then none
            else match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω_b tmpPl with
            | some (.ofLocal tmpLoc, Ω_tmp) =>
              if !dagPrep_checkPlaceBounds Ω_tmp (.ofLocal tmpLoc) then none
              else match resolvePlace? Ω_tmp (.ofLocal tmpLoc) 16 with
              | some h_tmp =>
                if !noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) || h_tmp.insideLoanShr then none
                else match placeSymTy? krate aliasFuel tmpPl, h_tmp.read? Ω_tmp with
                | some (.ref _ (.box innerTy'') .Mut), some v_tmp_old =>
                  if innerTy'' != innerTy || !v_tmp_old.hasNoLoansOrBorrows then none
                  else match h_b.write? Ω_tmp (.bot (.box innerTy)) with
                  | some Ω₁ =>
                    match h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) with
                    | some Ω₂ =>
                      match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₂ destPl with
                      | some (sp_dest, Ω_destPre) =>
                        if !dagPrep_checkPlaceBounds Ω_destPre sp_dest then none
                        else match resolvePlace? Ω_destPre sp_dest 16 with
                        | some h_dest =>
                          if !noAliasedBoxDerefPtr Ω_destPre sp_dest || h_dest.insideLoanShr then none
                          else match placeSymTy? krate aliasFuel destPl, h_dest.read? Ω_destPre with
                          | some .unit, some v_dest_old =>
                            if v_dest_old.hasNoLoansOrBorrows then h_dest.write? Ω_destPre (.tuple []) else none
                          | _, _ => none
                        | none => none
                      | none => none
                    | none => none
                  | none => none
                | _, _ => none
              | none => none
            | _ => none
          | _, _ => none
        | none => none
      | none => none
    else none
  | _ => none

private theorem dpCheckShallowBoxDrop?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {argCount : Nat} {Ω Ω₃ : SymState} {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : Call}
    {uw : Block} {rest : List Statement} {post : SymPost}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hsh : dpCheckShallowBoxDrop? krate opaqueAdts ctx.aliasFuel Ω tmpPl bPl destPl c = some Ω₃)
    (hrest : StaticLoansMono Ω Ω₃ →
      ∃ it_rest, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₃ (.stmts rest) post it_rest) :
    ∃ it, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω (.stmts (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest)) post it := by
  dsimp only [dpCheckShallowBoxDrop?] at hsh
  obtain ⟨hdrop', hsh1⟩ := dp_ite_none_some hsh; clear hsh
  have hdrop : isShallowBoxDropCall krate c.func = true := by simpa using hdrop'
  cases hargs : c.args with
  | nil => rw [hargs] at hsh1; simp only at hsh1; cases hsh1
  | cons a₀ as' =>
    cases as' with
    | cons _ _ => rw [hargs] at hsh1; simp only at hsh1; cases hsh1
    | nil =>
      cases a₀ with
      | Move tmpPl' =>
        rw [hargs] at hsh1; dsimp only at hsh1
        obtain ⟨htmpEq, hsh2⟩ := dp_ite_some hsh1; clear hsh1
        have htmpEq' := dpPlaceLocalBeq_sound htmpEq
        subst tmpPl'
        cases hb : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω bPl with
        | none => rw [hb] at hsh2; cases hsh2
        | some pb =>
          rcases pb with ⟨sp_b, Ω_b⟩; rw [hb] at hsh2; dsimp only at hsh2
          obtain ⟨hbB', hsh3⟩ := dp_ite_none_some hsh2; clear hsh2
          have hbB : dagPrep_checkPlaceBounds Ω_b sp_b = true := by simpa using hbB'
          cases hrb : resolvePlace? Ω_b sp_b 16 with
          | none => rw [hrb] at hsh3; cases hsh3
          | some h_b =>
            rw [hrb] at hsh3; dsimp only at hsh3
            obtain ⟨hbBx', hsh4⟩ := dp_ite_none_some hsh3; clear hsh3
            have hbBx : noAliasedBoxDerefPtr Ω_b sp_b = true ∧ h_b.insideLoanShr = false := by
              simpa [Bool.or_eq_false_iff] using hbBx'
            cases htyb : placeSymTy? krate ctx.aliasFuel bPl with
            | none => rw [htyb] at hsh4; cases hsh4
            | some tyb =>
              cases tyb with
              | box innerTy =>
                cases hrdb : h_b.read? Ω_b with
                | none => rw [htyb, hrdb] at hsh4; cases hsh4
                | some vb =>
                  cases vb with
                  | box vbi =>
                    cases vbi with
                    | bot innerTy' =>
                      rw [htyb, hrdb] at hsh4; dsimp only at hsh4
                      obtain ⟨hi1, hsh5⟩ := dp_ite_none_some hsh4; clear hsh4
                      simp only [bne_eq_false_iff_eq] at hi1; subst innerTy'
                      cases htmp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω_b tmpPl with
                      | none => rw [htmp] at hsh5; cases hsh5
                      | some ptmp =>
                        rcases ptmp with ⟨⟨r_tmp, proj_tmp⟩, Ω_tmp⟩
                        cases r_tmp with
                        | global _ => rw [htmp] at hsh5; cases hsh5
                        | loc tmpLoc =>
                          cases proj_tmp with
                          | cons _ _ => rw [htmp] at hsh5; cases hsh5
                          | nil =>
                            rw [htmp] at hsh5; dsimp only at hsh5
                            obtain ⟨htmpB', hsh6⟩ := dp_ite_none_some hsh5; clear hsh5
                            have htmpB : dagPrep_checkPlaceBounds Ω_tmp (.ofLocal tmpLoc) = true := by
                              simpa using htmpB'
                            cases hrtmp : resolvePlace? Ω_tmp (.ofLocal tmpLoc) 16 with
                            | none => rw [hrtmp] at hsh6; cases hsh6
                            | some h_tmp =>
                              rw [hrtmp] at hsh6; dsimp only at hsh6
                              obtain ⟨htmpBx', hsh7⟩ := dp_ite_none_some hsh6; clear hsh6
                              have htmpBx : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true ∧ h_tmp.insideLoanShr = false := by
                                simpa [Bool.or_eq_false_iff] using htmpBx'
                              cases htyt : placeSymTy? krate ctx.aliasFuel tmpPl with
                              | none => rw [htyt] at hsh7; cases hsh7
                              | some tyt =>
                                cases tyt with
                                | ref ρ_t inner_t rk_t =>
                                  cases inner_t with
                                  | box innerTy'' =>
                                    cases rk_t with
                                    | Shared => rw [htyt] at hsh7; cases hsh7
                                    | Mut =>
                                      cases hrdt : h_tmp.read? Ω_tmp with
                                      | none => rw [htyt, hrdt] at hsh7; cases hsh7
                                      | some v_tmp_old =>
                                        rw [htyt, hrdt] at hsh7; dsimp only at hsh7
                                        obtain ⟨hcT, hsh8⟩ := dp_ite_none_some hsh7; clear hsh7
                                        have hcT' : innerTy'' = innerTy ∧ v_tmp_old.hasNoLoansOrBorrows = true := by
                                          simpa [Bool.or_eq_false_iff, bne_eq_false_iff_eq] using hcT
                                        obtain ⟨heqT, htmpNoLB⟩ := hcT'
                                        subst innerTy''
                                        cases hw1 : h_b.write? Ω_tmp (.bot (.box innerTy)) with
                                        | none => rw [hw1] at hsh8; cases hsh8
                                        | some Ω₁ =>
                                          rw [hw1] at hsh8; dsimp only at hsh8
                                          cases hw2 : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) with
                                          | none => rw [hw2] at hsh8; cases hsh8
                                          | some Ω₂ =>
                                            rw [hw2] at hsh8; dsimp only at hsh8
                                            cases hd : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₂ destPl with
                                            | none => rw [hd] at hsh8; cases hsh8
                                            | some pd =>
                                              rcases pd with ⟨sp_dest, Ω_destPre⟩; rw [hd] at hsh8; dsimp only at hsh8
                                              obtain ⟨hdB', hsh9⟩ := dp_ite_none_some hsh8; clear hsh8
                                              have hdB : dagPrep_checkPlaceBounds Ω_destPre sp_dest = true := by
                                                simpa using hdB'
                                              cases hrd : resolvePlace? Ω_destPre sp_dest 16 with
                                              | none => rw [hrd] at hsh9; cases hsh9
                                              | some h_dest =>
                                                rw [hrd] at hsh9; dsimp only at hsh9
                                                obtain ⟨hdBx', hsh10⟩ := dp_ite_none_some hsh9; clear hsh9
                                                have hdBx : noAliasedBoxDerefPtr Ω_destPre sp_dest = true ∧ h_dest.insideLoanShr = false := by
                                                  simpa [Bool.or_eq_false_iff] using hdBx'
                                                cases htyd : placeSymTy? krate ctx.aliasFuel destPl with
                                                | none => rw [htyd] at hsh10; cases hsh10
                                                | some tyd =>
                                                  cases tyd with
                                                  | tuple ts_u =>
                                                    cases ts_u with
                                                    | cons _ _ => rw [htyd] at hsh10; cases hsh10
                                                    | nil =>
                                                      cases hrdd : h_dest.read? Ω_destPre with
                                                      | none => rw [htyd, hrdd] at hsh10; cases hsh10
                                                      | some v_dest_old =>
                                                        rw [htyd, hrdd] at hsh10; dsimp only at hsh10
                                                        obtain ⟨hdNoLB, hw3⟩ := dp_ite_some hsh10
                                                        obtain ⟨hm1, _, heb⟩ := dagPrep_evalPlaceExpr?_sound ctx hsglob hb
                                                        obtain ⟨hm2, _, het⟩ := dagPrep_evalPlaceExpr?_sound ctx (StaticGlobalSigValid.mono hsglob hm1) htmp
                                                        have hm3 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw1)
                                                        have hm4 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw2)
                                                        obtain ⟨hm5, _, hed⟩ := dagPrep_evalPlaceExpr?_sound ctx
                                                          (StaticGlobalSigValid.mono hsglob (((hm1.trans hm2).trans hm3).trans hm4)) hd
                                                        have hm6 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw3)
                                                        obtain ⟨it_r, hit_r⟩ := hrest (((((hm1.trans hm2).trans hm3).trans hm4).trans hm5).trans hm6)
                                                        exact ⟨_, .shallowBoxDrop hdrop hargs heb (dagPrep_checkPlaceBounds_sound hbB)
                                                          (resolvePlace?_sound hrb) hbBx.1 hbBx.2 htyb hrdb
                                                          het (dagPrep_checkPlaceBounds_sound htmpB) (resolvePlace?_sound hrtmp)
                                                          htmpBx.1 htmpBx.2 ⟨ρ_t, htyt⟩ hrdt htmpNoLB hw1 hw2
                                                          hed (dagPrep_checkPlaceBounds_sound hdB) (resolvePlace?_sound hrd)
                                                          hdBx.1 hdBx.2 htyd hrdd hdNoLB hw3 hit_r⟩
                                                  | _ => rw [htyd] at hsh10; cases hsh10
                                  | _ => rw [htyt] at hsh7; cases hsh7
                                | _ => rw [htyt] at hsh7; cases hsh7
                    | _ => rw [htyb, hrdb] at hsh4; cases hsh4
                  | _ => rw [htyb, hrdb] at hsh4; cases hsh4
              | _ => rw [htyb] at hsh4; cases hsh4
      | _ => rw [hargs] at hsh1; simp only at hsh1; cases hsh1

private def dpStaticLoansMonoB (Ω₀ Ω₁ : SymState) : Bool :=
  Ω₀.staticLoans.toList.all fun (ℓ, ty) => Ω₁.getStaticLoan? ℓ == some ty

private theorem dpStaticLoansMonoB_sound {Ω₀ Ω₁ : SymState}
    (h : dpStaticLoansMonoB Ω₀ Ω₁ = true) : StaticLoansMono Ω₀ Ω₁ := fun ℓ ty hl =>
  beq_iff_eq.mp (List.all_eq_true.mp h (ℓ, ty) ((Ω₀.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hl))

private theorem dpPostRefines_normalStepNoNorm {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {post : SymPost} {Ω_br Ω_join : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : SymPostAlive { post with normal? := none })
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_br Ω_join xf) :
    SymPostRefines krate opaqueAdts ctx sglob (post.withNormal Ω_br) (post.withNormal Ω_join)
      (fun | .cont_normal => xf | _ => fun env => pure env) := by
  intro o Ω₁ ho
  cases o with
  | cont_normal =>
    simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho
    exact ⟨Ω_join, SymPost.get_withNormal_normal _ _, hrel⟩
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.brk d) _ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.cont_loop d) _ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (hp .ret _ ho)⟩

private def dpCheckArmWithJoin? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω_in : SymState) (joinState? armEnd? : Option SymState) (joinRel : List StateRelStep)
    (post : SymPost) (checkArm : SymPost → Bool) : Bool :=
  match joinState?, armEnd? with
  | some Ω_join, some Ω_e =>
    Ω_e.checkBoxDerefPtrsAlive 16 && dpStaticLoansMonoB Ω_in Ω_e &&
    checkArm (post.withNormal Ω_e) &&
    match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_e joinRel with
    | some Ω_end => Ω_end.beq Ω_join
    | none => false
  | _, _ => checkArm { post with normal? := none }

private theorem dpCheckArmWithJoin?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω_in : SymState} {ss : List Statement}
    {joinState? armEnd? : Option SymState} {joinRel : List StateRelStep} {post : SymPost}
    {checkArm : SymPost → Bool}
    (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
    (hsglob : StaticGlobalSigValid Ω_in sglob)
    (hchk : dpCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω_in joinState? armEnd? joinRel post checkArm = true)
    (harm : ∀ post', SymPostAlive post' → checkArm post' = true →
      ∃ it, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_in (.stmts ss) post' it) :
    ∃ it, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_in (.stmts ss)
      (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }) it := by
  have haliveClear : SymPostAlive { post with normal? := none } := fun o Ω₁ ho => by
    cases joinState? with
    | none =>
      cases o with
      | cont_normal => simp [SymPost.get] at ho
      | brk d => exact halive (.brk d) _ ho
      | cont_loop d => exact halive (.cont_loop d) _ ho
      | ret => exact halive .ret _ ho
    | some Ω_j =>
      cases o with
      | cont_normal => simp [SymPost.get] at ho
      | brk d => exact halive (.brk d) _ ho
      | cont_loop d => exact halive (.cont_loop d) _ ho
      | ret => exact halive .ret _ ho
  dsimp only [dpCheckArmWithJoin?] at hchk
  cases joinState? with
  | none => cases armEnd? <;> exact harm { post with normal? := none } haliveClear hchk
  | some Ω_join =>
    cases armEnd? with
    | none =>
      obtain ⟨it, hit⟩ := harm { post with normal? := none } haliveClear hchk
      exact ⟨_, .postWeaken (xf := fun _ env => pure env) hit (fun o Ω₁ ho => by
        cases o with
        | cont_normal => simp [SymPost.get] at ho
        | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) _ ho)⟩
        | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) _ ho)⟩
        | ret => exact ⟨Ω₁, ho, .nil Ω₁ (halive .ret _ ho)⟩)⟩
    | some Ω_e =>
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨halE, hmonoE⟩, hcArm⟩, htr⟩
      cases hrel : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_e joinRel with
      | none => rw [hrel] at htr; cases htr
      | some Ω_end =>
        rw [hrel] at htr
        have heq : Ω_end = Ω_join := SymState.beq_sound htr
        subst heq
        have halE' : SymPostAlive (post.withNormal Ω_e) := fun o Ω₁ ho => by
          cases o with
          | cont_normal =>
            simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho
            exact SymState.checkBoxDerefPtrsAlive_sound halE
          | brk d => exact haliveClear (.brk d) _ ho
          | cont_loop d => exact haliveClear (.cont_loop d) _ ho
          | ret => exact haliveClear .ret _ ho
        obtain ⟨it, hit⟩ := harm (post.withNormal Ω_e) halE' hcArm
        obtain ⟨_, xf, hxf⟩ := checkStateRelTraceWithEnv?_sound
          (StaticGlobalSigValid.mono hsglob (dpStaticLoansMonoB_sound hmonoE)) hrel
        exact ⟨_, .postWeaken hit (dpPostRefines_normalStepNoNorm haliveClear hxf)⟩

private def dpRunStraightWithPostRel? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat)
    (Ω₀ : SymState) (s : Statement) (postRel : List StateRelStep) : Option SymState :=
  match dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s with
  | none => none
  | some Ω_mid =>
    if dpStaticLoansMonoB Ω₀ Ω_mid then
      checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_mid postRel
    else none

private theorem dpRunStraightWithPostRel?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
    (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
    {argCount : Nat} {Ω₀ Ω_fin : SymState} {s : Statement} {postRel : List StateRelStep}
    {post₀ : SymPost}
    (hsglob : StaticGlobalSigValid Ω₀ sglob) (halive : SymPostAlive post₀)
    (h : dpRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s postRel = some Ω_fin) :
    StaticLoansMono Ω₀ Ω_fin ∧
      ∃ it, SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle
        argCount Ω₀ s (post₀.withNormal Ω_fin) it := by
  dsimp only [dpRunStraightWithPostRel?] at h
  cases hst : dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s with
  | none => rw [hst] at h; cases h
  | some Ω_mid =>
    rw [hst] at h; dsimp only at h
    obtain ⟨hmono, hrl⟩ := dp_ite_some h
    obtain ⟨_, xf, hxf⟩ := checkStateRelTraceWithEnv?_sound
      (StaticGlobalSigValid.mono hsglob (dpStaticLoansMonoB_sound hmono)) hrl
    exact dagPrep_checkStraightStep?_sound dropOracle callOracle hdrop hcall hsglob halive hst hxf

mutual
  /-- Certified symbolic statement-list verifier matching `SymEvalStmtsCharon`. -/
  def checkSymStmts? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω : SymState) : List Statement → List SymStmtCert → SymPost → Bool
    | [], [], post =>
      match post.normal? with
      | some Ω_tgt => Ω.beq Ω_tgt
      | none => false
    | s :: ss, c :: cs, post =>
      match dpRunPre? krate opaqueAdts aliasFuel fd Ω c.preReorgOf c.preRelOf with
      | none => false
      | some Ω₀ =>
        match s with
        | .Assign tmpPl rv =>
          match c with
          | .shallowBoxDrop _ _ =>
            match rv, ss with
            | .Ref bPl .Mut, .Call cCall destPl _uw :: rest =>
              match dpCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall with
              | none => false
              | some Ω₃ => checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₃ rest cs post
            | _, _ => false
          | .plain _ _ postRel =>
            match dpRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s postRel with
            | none => false
            | some Ω_fin => checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_fin ss cs post
          | _ => false
        | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
        | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
          match c with
          | .plain _ _ postRel =>
            match dpRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s postRel with
            | none => false
            | some Ω_fin => checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_fin ss cs post
          | _ => false
        | .Return =>
          if !cs.isEmpty then false
          else match c with
          | .plain _ _ postRel =>
            match Ω₀.getLocal? 0, post.ret? with
            | some (.live v_ret), some Ω_end =>
              v_ret.isOwnedReturned &&
              match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω₀ postRel with
              | some Ω' => Ω'.beq Ω_end
              | none => false
            | _, _ => false
          | .retPrep _ _ prepFuel =>
            match initRes?, post.ret? with
            | some initRes, some Ω_end =>
              match prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel (fdLocalSymTyHint? krate aliasFuel fd) with
              | some prepRes =>
                prepRes.endState.beq Ω_end &&
                (match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω₀ prepRes.reorgTrace with
                 | some m => m.beq prepRes.midState | none => false) &&
                (match prepRes.midState.getLocal? 0 with
                 | some (.live v_ret) => v_ret.isOwnedReturned | _ => false) &&
                (match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd prepRes.midState prepRes.stateRelTrace with
                 | some e => e.beq prepRes.endState | none => false)
              | none => false
            | _, _ => false
          | _ => false
        | .Break d =>
          match c, post.brk d with
          | .plain _ _ [], some Ω_b => Ω₀.beq Ω_b
          | _, _ => false
        | .Continue d =>
          match c, post.cont d with
          | .plain _ _ [], some Ω_c => Ω₀.beq Ω_c
          | _, _ => false
        | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ =>
          match c with | .plain _ _ [] => true | _ => false
        | .Switch data branches =>
          match c with
          | .switchConcrete _ _ armCerts armEnd? joinState? joinRel =>
            let okCont := match joinState? with
              | some Ω_j =>
                Ω_j.checkBoxDerefPtrsAlive 16 && dpStaticLoansMonoB Ω₀ Ω_j &&
                checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss cs post
              | none => cs.isEmpty
            let tryBool : Option Bool :=
              match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
              | some (.bool b, .scalar .Bool, Ω₁) =>
                let idx := switchTargetIdx data.branches data.fallback fun c =>
                  match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
                match hget : branches[idx]? with
                | some blk =>
                  have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches :=
                    dp_sizeOf_blk_lt_stmt hget
                  some (dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd Ω₁ joinState? armEnd? joinRel post
                    (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts))
                | none => none
              | _ => none
            let tryEnum : Bool :=
              match data.scrutinee with
              | .Copy pl =>
                match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
                | some (sp, Ω₁) =>
                  if !dagPrep_checkPlaceBounds Ω₁ sp then false
                  else match resolvePlaceRead? Ω₁ sp 16 with
                  | some t =>
                    if !t.isHoleTarget then false
                    else match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
                    | some v_raw, some adtTy =>
                      match v_raw.stripLoans with
                      | .variant tyId vid disc fs =>
                        if !valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then false
                        else
                          let idx := switchTargetIdx data.branches data.fallback fun c =>
                            match constExprMatchInt? krate c with | some n => n == disc | none => false
                          match hget : branches[idx]? with
                          | some blk =>
                            have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches :=
                              dp_sizeOf_blk_lt_stmt hget
                            dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd Ω₁ joinState? armEnd? joinRel post
                              (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts)
                          | none => false
                      | _ => false
                    | _, _ => false
                  | none => false
                | none => false
              | _ => false
            okCont && (match tryBool with | some b => b | none => tryEnum)
          | .switchSym _ _ tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
            let okCont := match joinState? with
              | some Ω_j =>
                Ω_j.checkBoxDerefPtrsAlive 16 && dpStaticLoansMonoB Ω₀ Ω_j &&
                checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss cs post
              | none => cs.isEmpty
            match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
            | some (.sym _ (.scalar .Bool), .scalar .Bool, Ω₁) =>
              let idxT := switchTargetIdx data.branches data.fallback fun c =>
                match constExprMatchInt? krate c with | some n => n == 1 | none => false
              let idxF := switchTargetIdx data.branches data.fallback fun c =>
                match constExprMatchInt? krate c with | some n => n == 0 | none => false
              match hT : branches[idxT]?, hF : branches[idxF]? with
              | some blkT, some blkF =>
                have : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hT
                have : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hF
                okCont &&
                dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd Ω₁ joinState? tEnd? tRel post
                  (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blkT.statements tCerts) &&
                dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd Ω₁ joinState? fEnd? fRel post
                  (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blkF.statements fCerts)
              | _, _ => false
            | _ => false
          | .switchInt _ _ armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
            let okCont := match joinState? with
              | some Ω_j =>
                Ω_j.checkBoxDerefPtrsAlive 16 && dpStaticLoansMonoB Ω₀ Ω_j &&
                checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss cs post
              | none => cs.isEmpty
            match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
            | some (_, .scalar (.Integer _), Ω₁) =>
              match hD : branches[data.fallback]? with
              | some blkD =>
                have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hD
                okCont &&
                checkSymIntArms? krate opaqueAdts aliasFuel fd spec argCount initRes?
                  Ω₁ data.branches branches armCerts armEnds? joinState? armRels post &&
                dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd Ω₁ joinState? defEnd? defRel post
                  (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blkD.statements defCerts)
              | none => false
            | _ => false
          | .switchEnumSym _ _ armCerts armEnds? joinState? armRels =>
            let okCont := match joinState? with
              | some Ω_j =>
                Ω_j.checkBoxDerefPtrsAlive 16 && dpStaticLoansMonoB Ω₀ Ω_j &&
                checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss cs post
              | none => cs.isEmpty
            match data.scrutinee with
            | .Copy pl =>
              match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
              | some (sp, Ω₁) =>
                if !dagPrep_checkPlaceBounds Ω₁ sp then false
                else match resolvePlace? Ω₁ sp 16 with
                | some h_scrut =>
                  let tid? := match h_scrut.read? Ω₁ with
                    | some (.sym _ (.adt tid _ _ _ _)) | some (.symB _ (.adt tid _ _ _ _)) => some tid
                    | _ => none
                  match tid? with
                  | some tyId =>
                    match expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                    | some enumBranches =>
                      okCont &&
                      checkSymEnumArms? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁
                        enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post
                    | none => false
                  | none => false
                | none => false
              | none => false
            | _ => false
          | _ => false
        | .Loop body =>
          match c with
          | .loop _ _ invState initRel bodyCerts brk0Join? =>
            let okInit := match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω₀ initRel with
              | some Ω_i => Ω_i.beq invState | none => false
            let postLoop := match brk0Join? with
              | some Ω_a => post.withNormal Ω_a | none => { post with normal? := none }
            let okCont := match brk0Join? with
              | some Ω_a =>
                Ω_a.checkBoxDerefPtrsAlive 16 && dpStaticLoansMonoB Ω₀ Ω_a &&
                checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_a ss cs post
              | none => cs.isEmpty
            have : sizeOf body.statements < 1 + sizeOf body := dp_sizeOf_loop_lt_stmt body
            okInit && okCont &&
            checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes?
              invState body.statements bodyCerts (postLoop.enterLoop invState)
          | _ => false
    | _, _, _ => false
  termination_by ss _ _ => (sizeOf ss, 0)
  decreasing_by
    all_goals (
      simp_wf
      exact Prod.Lex.left _ _ (by omega))

  def checkSymIntArms? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω₁ : SymState) (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost) : Bool :=
    match rem, armCerts, armEnds?, armRels with
    | [], [], [], [] => true
    | (c, brIdx) :: rest, ac :: acs, ae :: aes, ar :: ars =>
      match constExprMatchInt? krate c, hblk : allBranches[brIdx]? with
      | some _, some blk =>
        have : sizeOf blk.statements < sizeOf allBranches := by
          have := dp_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
        dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd Ω₁ joinState? ae ar post
          (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blk.statements ac) &&
        checkSymIntArms? krate opaqueAdts aliasFuel fd spec argCount initRes?
          Ω₁ rest allBranches acs aes joinState? ars post
      | _, _ => false
    | _, _, _, _ => false
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (
      simp_wf
      try exact Prod.Lex.left _ _ (by omega)
      try exact Prod.Lex.right _ (by omega))

  def checkSymEnumArms? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω₁ : SymState) (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost) : Bool :=
    match rem, armCerts, armEnds?, armRels with
    | [], [], [], [] => true
    | br :: rest, ac :: acs, ae :: aes, ar :: ars =>
      let idx := switchTargetIdx dataBranches fallback fun c =>
        match constExprMatchInt? krate c with | some n => n == br.disc | none => false
      match hblk : allBranches[idx]? with
      | some blk =>
        have : sizeOf blk.statements < sizeOf allBranches := by
          have := dp_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
        dpStaticLoansMonoB Ω₁ br.state &&
        dpCheckArmWithJoin? krate opaqueAdts aliasFuel fd br.state joinState? ae ar post
          (checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? br.state blk.statements ac) &&
        checkSymEnumArms? krate opaqueAdts aliasFuel fd spec argCount initRes?
          Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post
      | none => false
    | _, _, _, _ => false
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (
      simp_wf
      try exact Prod.Lex.left _ _ (by omega)
      try exact Prod.Lex.right _ (by omega))
end

private theorem dpStraightCons?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
    (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
    {argCount : Nat} {Ω Ω₀ Ω_fin : SymState} {s : Statement} {ss' : List Statement}
    {preReorg : List ReorgStep} {preRel postRel : List StateRelStep} {post : SymPost}
    (hsglob : StaticGlobalSigValid Ω sglob) (halive : SymPostAlive post)
    (hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω preReorg preRel = some Ω₀)
    (hfin : dpRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s postRel = some Ω_fin)
    (htail : StaticGlobalSigValid Ω_fin sglob →
      ∃ it_ss, SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_fin ss' post it_ss) :
    ∃ it, SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (s :: ss') post it :=
  dpRunPre?_sound hsglob hpre fun hs0 => by
    obtain ⟨hmF, it_s, hs_eval⟩ := dpRunStraightWithPostRel?_sound dropOracle callOracle hdrop hcall (post₀ := post) hs0 halive hfin
    obtain ⟨it_ss, hss_eval⟩ := htail (StaticGlobalSigValid.mono hs0 hmF)
    exact ⟨_, .cons hs_eval hss_eval⟩

mutual
  theorem checkSymStmts?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (hinit : ∀ r, initRes? = some r →
        InitSymDag krate fd ctx.aliasFuel r.info r.mainAbsIds r.pipeAbsIds r.extEntries r.extEntriesPipe r.paramVals r.state)
      (Ω : SymState) (ss : List Statement) (certs : List SymStmtCert) (post : SymPost)
      (hsglob : StaticGlobalSigValid Ω sglob) (halive : SymPostAlive post)
      (h : checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω ss certs post = true) :
      ∃ it, SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω ss post it := by
    cases hss : ss with
    | nil =>
      rw [hss] at h
      cases certs with
      | cons _ _ => simp [checkSymStmts?] at h
      | nil =>
        simp only [checkSymStmts?] at h
        cases hnorm : post.normal? with
        | none => simp [hnorm] at h
        | some Ω_tgt =>
          simp only [hnorm] at h
          have heq := SymState.beq_sound h; subst heq
          exact ⟨_, .nil hnorm⟩
    | cons s ss' =>
      have hss_lt : sizeOf ss' < sizeOf ss := by rw [hss]; simp +arith
      rw [hss] at h
      cases certs with
      | nil => simp [checkSymStmts?] at h
      | cons c cs =>
        cases s with
        | Assign tmpPl rv =>
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            cases c with
            | shallowBoxDrop preReorg preRel =>
              cases rv <;> try (dsimp only at h; cases h; done)
              rename_i bPl bk
              cases bk <;> try (dsimp only at h; cases h; done)
              cases ss' with
              | nil => dsimp only at h; cases h
              | cons s₂ rest =>
                have hrest_lt : sizeOf rest < sizeOf ss := by rw [hss]; simp +arith
                cases s₂ <;> try (dsimp only at h; cases h; done)
                rename_i cCall destPl _uw
                dsimp only at h
                cases hsh : dpCheckShallowBoxDrop? krate opaqueAdts ctx.aliasFuel Ω₀ tmpPl bPl destPl cCall with
                | none => rw [hsh] at h; cases h
                | some Ω₃ =>
                  rw [hsh] at h
                  exact dpRunPre?_sound hsglob hpre fun hs0 =>
                    dpCheckShallowBoxDrop?_sound dropOracle callOracle hs0 hsh fun hm3 =>
                      checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₃ rest cs post
                        (StaticGlobalSigValid.mono hs0 hm3) halive h
            | plain preReorg preRel postRel =>
              dsimp only at h
              cases hfin : dpRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ (.Assign tmpPl rv) postRel with
              | none => rw [hfin] at h; cases h
              | some Ω_fin =>
                rw [hfin] at h
                exact dpStraightCons?_sound dropOracle callOracle hdrop hcall hsglob halive hpre hfin fun hsF =>
                  checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω_fin ss' cs post hsF halive h
            | _ => cases h
        | SetDiscriminant _ _ | StorageLive _ | StorageDead _ | PlaceMention _
        | Drop _ _ _ _ | Assert _ _ | Call _ _ _ | Nop =>
          cases c with
          | plain preReorg preRel postRel =>
            rw [checkSymStmts?.eq_def] at h
            dsimp only [SymStmtCert.preReorgOf, SymStmtCert.preRelOf] at h
            cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω preReorg preRel with
            | none => rw [hpre] at h; cases h
            | some Ω₀ =>
              rw [hpre] at h; dsimp only at h
              cases hfin : dpRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ _ postRel with
              | none => rw [hfin] at h; cases h
              | some Ω_fin =>
                rw [hfin] at h
                exact dpStraightCons?_sound dropOracle callOracle hdrop hcall hsglob halive hpre hfin fun hsF =>
                  checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω_fin ss' cs post hsF halive h
          | shallowBoxDrop p1 p2 | retPrep p1 p2 _ | switchConcrete p1 p2 _ _ _ _
          | switchSym p1 p2 _ _ _ _ _ _ _ | switchInt p1 p2 _ _ _ _ _ _ _
          | switchEnumSym p1 p2 _ _ _ _ | loop p1 p2 _ _ _ _ =>
            rw [checkSymStmts?.eq_def] at h
            dsimp only [SymStmtCert.preReorgOf, SymStmtCert.preRelOf] at h
            cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω p1 p2 <;> (rw [hpre] at h; cases h)
        | Return =>
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            obtain ⟨_, h⟩ := dp_ite_bool_false h
            cases c with
            | plain _ _ postRel =>
              cases h0 : Ω₀.getLocal? 0 with
              | none => simp [h0] at h
              | some sl =>
                cases sl with
                | dead _ => simp [h0] at h
                | live v_ret =>
                  cases hrp : post.ret? with
                  | none => simp [h0, hrp] at h
                  | some Ω_end =>
                    simp only [h0, hrp, Bool.and_eq_true] at h
                    cases hrel : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω₀ postRel with
                    | none => simp [hrel] at h
                    | some Ω' =>
                      simp only [hrel] at h
                      have heq := SymState.beq_sound h.2; subst heq
                      exact dpRunPre?_sound hsglob hpre fun hs0 => by
                        obtain ⟨_, xf, hxf⟩ := checkStateRelTraceWithEnv?_sound hs0 hrel
                        exact ⟨_, .consDiverge (.postWeaken
                          (xf := fun | .ret => xf | _ => fun env => pure env)
                          (.«return» h0 h.1 (rfl : ({ post with normal? := none, ret? := some Ω₀ }.get .ret) = some Ω₀))
                          (fun o Ω₁ ho => by
                            cases o with
                            | cont_normal => simp [SymPost.get] at ho
                            | ret =>
                              simp only [SymPost.get] at ho; cases ho; exact ⟨Ω', hrp, hxf⟩
                            | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) _ ho)⟩
                            | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) _ ho)⟩))⟩
            | retPrep _ _ prepFuel =>
              cases initRes? with
              | none => simp at h
              | some initRes =>
                cases hrp : post.ret? with
                | none => simp [hrp] at h
                | some Ω_end =>
                  simp only [hrp] at h
                  cases hpr : prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
                  | none => simp [hpr] at h
                  | some prepRes =>
                    simp only [hpr, Bool.and_eq_true] at h
                    rcases h with ⟨⟨⟨hbe, hre⟩, hloc⟩, hsr⟩
                    have heEnd := SymState.beq_sound hbe; subst heEnd
                    cases hrr : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ prepRes.reorgTrace with
                    | none => simp [hrr] at hre
                    | some m' =>
                      simp only [hrr] at hre
                      have heM := SymState.beq_sound hre; subst heM
                      cases hl0 : prepRes.midState.getLocal? 0 with
                      | none => simp [hl0] at hloc
                      | some sl =>
                        cases sl with
                        | dead _ => simp [hl0] at hloc
                        | live v_ret =>
                          simp only [hl0] at hloc
                          cases hsrt : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd prepRes.midState prepRes.stateRelTrace with
                          | none => simp [hsrt] at hsr
                          | some e' =>
                            simp only [hsrt] at hsr
                            have heE := SymState.beq_sound hsr; subst heE
                            exact dpRunPre?_sound hsglob hpre fun hs0 => by
                              obtain ⟨hmR, xfR, hxfR⟩ := checkReorgTraceWithEnv?_sound hs0 hrr
                              obtain ⟨_, xfS, hxfS⟩ := checkStateRelTraceWithEnv?_sound
                                (StaticGlobalSigValid.mono hs0 hmR) hsrt
                              exact ⟨_, .reorgPre hxfR (.consDiverge (.postWeaken
                                (xf := fun | .ret => xfS | _ => fun env => pure env)
                                (.«return» hl0 hloc (rfl : ({ post with normal? := none, ret? := some prepRes.midState }.get .ret) = some prepRes.midState))
                                (fun o Ω₁ ho => by
                                  cases o with
                                  | cont_normal => simp [SymPost.get] at ho
                                  | ret => simp only [SymPost.get] at ho; cases ho; exact ⟨prepRes.endState, hrp, hxfS⟩
                                  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) _ ho)⟩
                                  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) _ ho)⟩)))⟩
            | _ => simp at h
        | Break d =>
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            cases c with
            | plain _ _ postRel =>
              cases postRel with
              | cons _ _ => cases h
              | nil =>
                cases hb : post.brk d with
                | none => simp [hb] at h
                | some Ω_b =>
                  simp only [hb] at h; have heq := SymState.beq_sound h; subst heq
                  exact dpRunPre?_sound hsglob hpre fun _ => ⟨_, .consDiverge (.«break» d hb)⟩
            | _ => cases h
        | Continue d =>
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            cases c with
            | plain _ _ postRel =>
              cases postRel with
              | cons _ _ => cases h
              | nil =>
                cases hc : post.cont d with
                | none => simp [hc] at h
                | some Ω_c =>
                  simp only [hc] at h; have heq := SymState.beq_sound h; subst heq
                  exact dpRunPre?_sound hsglob hpre fun _ => ⟨_, .consDiverge (.«continue» d hc)⟩
            | _ => cases h
        | Panic _ _ | UnwindTerminate _ | UnwindResume | UndefinedBehavior | Unsupported _ =>
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            cases c with
            | plain _ _ postRel =>
              cases postRel with
              | cons _ _ => cases h
              | nil =>
                exact dpRunPre?_sound hsglob hpre fun _ =>
                  ⟨_, .consDiverge (by first
                    | exact .panicStmt | exact .unwindTerminate _ | exact .unwindResume
                    | exact .undefinedBehavior | exact .unsupported _ rfl)⟩
            | _ => cases h
        | Switch data branches =>
          have hsw_sz : 1 + sizeOf data + sizeOf branches < sizeOf ss := by rw [hss]; simp +arith
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            let postOfJ : Option SymState → SymPost := fun
              | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }
            cases c with
            | switchConcrete _ _ armCerts armEnd? joinState? joinRel =>
              dsimp only at h
              simp only [Bool.and_eq_true] at h
              rcases h with ⟨hcCont, hArm⟩
              exact dpRunPre?_sound hsglob hpre fun hs0 => by
                have halJ : SymPostAlive (postOfJ joinState?) := by
                  cases joinState? with
                  | none => exact halive.clearNormal
                  | some Ω_j =>
                    simp only [Bool.and_eq_true] at hcCont
                    exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
                have finishSw : ∀ {it_sw},
                    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀
                      (.stmt (.Switch data branches)) (postOfJ joinState?) it_sw →
                    ∃ it, SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
                      Ω₀ (.Switch data branches :: ss') post it := fun hsw => by
                  cases joinState? with
                  | none => exact ⟨_, .consDiverge hsw⟩
                  | some Ω_j =>
                    simp only [Bool.and_eq_true] at hcCont
                    obtain ⟨it_ss, hss⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                      Ω_j ss' cs post (StaticGlobalSigValid.mono hs0 (dpStaticLoansMonoB_sound hcCont.1.2)) halive hcCont.2
                    exact ⟨_, .cons hsw hss⟩
                let tb? : Option Bool := match dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
                  | some (.bool b, .scalar .Bool, Ω₁) =>
                    let idx := switchTargetIdx data.branches data.fallback fun c =>
                      match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
                    match branches[idx]? with
                    | some blk =>
                      some (dpCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω₁ joinState? armEnd? joinRel post
                        (checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts))
                    | none => none
                  | _ => none
                have htb_cases : (∃ b Ω₁ blk, dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee =
                      some (.bool b, .scalar .Bool, Ω₁) ∧
                      branches[switchTargetIdx data.branches data.fallback fun c =>
                        match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false]? = some blk ∧
                      dpCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω₁ joinState? armEnd? joinRel post
                        (checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts) = true) ∨
                    (∃ pl sp Ω₁ t v_raw adtTy tyId vid disc fs blk,
                      data.scrutinee = .Copy pl ∧
                      dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl = some (sp, Ω₁) ∧
                      dagPrep_checkPlaceBounds Ω₁ sp = true ∧
                      resolvePlaceRead? Ω₁ sp 16 = some t ∧ t.isHoleTarget = true ∧
                      t.read? Ω₁ = some v_raw ∧ placeSymTy? krate ctx.aliasFuel pl = some adtTy ∧
                      v_raw.stripLoans = .variant tyId vid disc fs ∧
                      valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy = true ∧
                      branches[switchTargetIdx data.branches data.fallback fun c =>
                        match constExprMatchInt? krate c with | some n => n == disc | none => false]? = some blk ∧
                      dpCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω₁ joinState? armEnd? joinRel post
                        (checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts) = true) := by
                  split at hArm
                  · rename_i bB heqTB; subst hArm
                    cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
                    | none => rw [ho] at heqTB; cases heqTB
                    | some p =>
                      rcases p with ⟨vs, τs, Ω₁⟩
                      rw [ho] at heqTB
                      cases vs <;> cases τs <;> try cases heqTB
                      rename_i b sc; cases sc <;> try cases heqTB
                      dsimp only at heqTB
                      cases hg : branches[switchTargetIdx data.branches data.fallback fun c =>
                          match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false]? <;>
                        rw [hg] at heqTB
                      · cases heqTB
                      · simp only [Option.some.injEq] at heqTB
                        exact .inl ⟨b, Ω₁, _, rfl, hg, heqTB⟩
                  · right
                    cases hscr : data.scrutinee with
                    | Const _ | Move _ => simp [hscr] at hArm
                    | Copy pl =>
                      simp only [hscr] at hArm
                      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
                      | none => simp [hp] at hArm
                      | some p =>
                        rcases p with ⟨sp, Ω₁⟩; simp only [hp] at hArm
                        obtain ⟨hb', hArm⟩ := dp_ite_bool_false hArm
                        have hb : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases h1 : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
                        cases hrr : resolvePlaceRead? Ω₁ sp 16 with
                        | none => simp [hrr] at hArm
                        | some t =>
                          simp only [hrr] at hArm
                          obtain ⟨ht', hArm⟩ := dp_ite_bool_false hArm
                          have ht : t.isHoleTarget = true := by cases h1 : t.isHoleTarget <;> simp_all
                          cases hrd : t.read? Ω₁ with
                          | none => simp [hrd] at hArm
                          | some v_raw =>
                            cases hpt : placeSymTy? krate ctx.aliasFuel pl with
                            | none => simp [hrd, hpt] at hArm
                            | some adtTy =>
                              simp only [hrd, hpt] at hArm
                              cases hs : v_raw.stripLoans with
                              | variant tyId vid disc fs =>
                                simp only [hs] at hArm
                                obtain ⟨hm', hArm⟩ := dp_ite_bool_false hArm
                                have htym : valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy = true := by
                                  cases h1 : valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy <;> simp_all
                                cases hg : branches[switchTargetIdx data.branches data.fallback fun c =>
                                    match constExprMatchInt? krate c with | some n => n == disc | none => false]? with
                                | none => rw [hg] at hArm; cases hArm
                                | some blk =>
                                  rw [hg] at hArm; dsimp only at hArm
                                  exact ⟨pl, sp, Ω₁, t, v_raw, adtTy, tyId, vid, disc, fs, blk,
                                    rfl, hp, hb, hrr, ht, hrd, hpt, hs, htym, hg, hArm⟩
                              | _ => simp [hs] at hArm
                rcases htb_cases with ⟨b, Ω₁, blk, ho, hg, hc⟩ |
                    ⟨pl, sp, Ω₁, t, v_raw, adtTy, tyId, vid, disc, fs, blk, hscr, hp, hb, hrr, ht, hrd, hpt, hs, htym, hg, hc⟩
                · have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hg
                  obtain ⟨hm1, _, hevS⟩ := dagPrep_evalOperand?_sound ctx hs0 ho
                  have hs1 := StaticGlobalSigValid.mono hs0 hm1
                  obtain ⟨it_br, hbr⟩ := dpCheckArmWithJoin?_sound (ss := blk.statements) halJ hs1 hc
                    fun post' hal' h' =>
                      checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₁ blk.statements armCerts post' hs1 hal' h'
                  exact finishSw (SymEval.switchConcreteBool hevS rfl hg hbr)
                · have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hg
                  obtain ⟨hm1, _, hevPl⟩ := dagPrep_evalPlaceExpr?_sound ctx hs0 hp
                  have hs1 := StaticGlobalSigValid.mono hs0 hm1
                  obtain ⟨it_br, hbr⟩ := dpCheckArmWithJoin?_sound (ss := blk.statements) halJ hs1 hc
                    fun post' hal' h' =>
                      checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₁ blk.statements armCerts post' hs1 hal' h'
                  exact finishSw (SymEval.switchEnumConcrete hscr hevPl (dagPrep_checkPlaceBounds_sound hb)
                    (resolvePlaceRead?_sound hrr) (.hole ht hrd hs (semValMatchesErasedTy_of_valMatches htym)) hg hbr)
            | switchSym _ _ tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
              dsimp only at h
              cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
              | none => rw [ho] at h; cases h
              | some p =>
                rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at h
                cases vs with
                | sym _ tyv =>
                  cases τs with
                  | scalar sc =>
                    cases tyv with
                    | scalar scv =>
                      cases scv <;> cases sc <;> try (dsimp only at h; cases h; done)
                      dsimp only at h
                      cases hT : branches[switchTargetIdx data.branches data.fallback fun c =>
                          match constExprMatchInt? krate c with | some n => n == 1 | none => false]? with
                      | none => rw [hT] at h; try (dsimp only at h); cases h
                      | some blkT =>
                        cases hF : branches[switchTargetIdx data.branches data.fallback fun c =>
                            match constExprMatchInt? krate c with | some n => n == 0 | none => false]? with
                        | none => rw [hT, hF] at h; try (dsimp only at h); cases h
                        | some blkF =>
                          rw [hT, hF] at h; dsimp only at h
                          simp only [Bool.and_eq_true] at h
                          rcases h with ⟨⟨hcCont, hcT⟩, hcF⟩
                          have : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hT
                          have : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hF
                          exact dpRunPre?_sound hsglob hpre fun hs0 => by
                            have halJ : SymPostAlive (postOfJ joinState?) := by
                              cases joinState? with
                              | none => exact halive.clearNormal
                              | some Ω_j =>
                                simp only [Bool.and_eq_true] at hcCont
                                exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
                            obtain ⟨hm1, _, hevS⟩ := dagPrep_evalOperand?_sound ctx hs0 ho
                            have hs1 := StaticGlobalSigValid.mono hs0 hm1
                            obtain ⟨itT, hitT⟩ := dpCheckArmWithJoin?_sound (ss := blkT.statements) halJ hs1 hcT
                              fun post' hal' h' =>
                                checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₁ blkT.statements tCerts post' hs1 hal' h'
                            obtain ⟨itF, hitF⟩ := dpCheckArmWithJoin?_sound (ss := blkF.statements) halJ hs1 hcF
                              fun post' hal' h' =>
                                checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₁ blkF.statements fCerts post' hs1 hal' h'
                            have hsw := SymEval.switchSymBool hevS hT hF hitT hitF
                            cases joinState? with
                            | none => exact ⟨_, .consDiverge hsw⟩
                            | some Ω_j =>
                              simp only [Bool.and_eq_true] at hcCont
                              obtain ⟨it_ss, hss⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                                Ω_j ss' cs post (StaticGlobalSigValid.mono hs0 (dpStaticLoansMonoB_sound hcCont.1.2)) halive hcCont.2
                              exact ⟨_, .cons hsw hss⟩
                    | _ => try (simp only at h); cases h
                  | _ => try (simp only at h); cases h
                | _ => try (simp only at h); cases h
            | switchInt _ _ armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
              dsimp only at h
              cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
              | none => rw [ho] at h; cases h
              | some p =>
                rcases p with ⟨vs, τs, Ω₁⟩; cases τs <;> try (rw [ho] at h; cases h)
                rename_i sc; cases sc <;> try (rw [ho] at h; cases h)
                rename_i ity
                rw [ho] at h; dsimp only at h
                cases hD : branches[data.fallback]? with
                | none => rw [hD] at h; cases h
                | some blkD =>
                  rw [hD] at h; dsimp only at h
                  simp only [Bool.and_eq_true] at h
                  rcases h with ⟨⟨hcCont, hcArms⟩, hcD⟩
                  have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := dp_sizeOf_blk_lt_stmt hD
                  have : sizeOf branches < 1 + sizeOf data + sizeOf branches := by omega
                  exact dpRunPre?_sound hsglob hpre fun hs0 => by
                    have halJ : SymPostAlive (postOfJ joinState?) := by
                      cases joinState? with
                      | none => exact halive.clearNormal
                      | some Ω_j =>
                        simp only [Bool.and_eq_true] at hcCont
                        exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
                    obtain ⟨hm1, _, hevS⟩ := dagPrep_evalOperand?_sound ctx hs0 ho
                    have hs1 := StaticGlobalSigValid.mono hs0 hm1
                    obtain ⟨it_arms, it_ign, harms⟩ := checkSymIntArms?_sound dropOracle callOracle hdrop hcall hinit
                      Ω₁ data.branches branches armCerts armEnds? joinState? armRels post hs1 halJ hcArms
                    obtain ⟨itD, hitD⟩ := dpCheckArmWithJoin?_sound (ss := blkD.statements) halJ hs1 hcD
                      fun post' hal' h' =>
                        checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₁ blkD.statements defCerts post' hs1 hal' h'
                    have hsw := SymEval.switchInt hevS harms hD hitD
                    cases joinState? with
                    | none => exact ⟨_, .consDiverge hsw⟩
                    | some Ω_j =>
                      simp only [Bool.and_eq_true] at hcCont
                      obtain ⟨it_ss, hss⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                        Ω_j ss' cs post (StaticGlobalSigValid.mono hs0 (dpStaticLoansMonoB_sound hcCont.1.2)) halive hcCont.2
                      exact ⟨_, .cons hsw hss⟩
            | switchEnumSym _ _ armCerts armEnds? joinState? armRels =>
              dsimp only at h
              cases hscr : data.scrutinee with
              | Const _ | Move _ => rw [hscr] at h; cases h
              | Copy pl =>
                rw [hscr] at h; dsimp only at h
                cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
                | none => rw [hp] at h; cases h
                | some p =>
                  rcases p with ⟨sp, Ω₁⟩; rw [hp] at h; dsimp only at h
                  obtain ⟨hb', h⟩ := dp_ite_bool_false h
                  have hb : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases h1 : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
                  cases hres : resolvePlace? Ω₁ sp 16 with
                  | none => rw [hres] at h; cases h
                  | some h_scrut =>
                    rw [hres] at h; dsimp only at h
                    cases hrd : h_scrut.read? Ω₁ with
                    | none => rw [hrd] at h; cases h
                    | some vs =>
                      cases vs with
                      | sym σ tyA | symB σ tyA =>
                        cases tyA with
                        | adt tyId rs ts cs_adt trs =>
                          rw [hrd] at h; dsimp only at h
                          cases hexp : expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                          | none => rw [hexp] at h; cases h
                          | some enumBranches =>
                            rw [hexp] at h; simp only [Bool.and_eq_true] at h
                            rcases h with ⟨hcCont, hcArms⟩
                            have : sizeOf branches < 1 + sizeOf data + sizeOf branches := by omega
                            exact dpRunPre?_sound hsglob hpre fun hs0 => by
                              have halJ : SymPostAlive (postOfJ joinState?) := by
                                cases joinState? with
                                | none => exact halive.clearNormal
                                | some Ω_j =>
                                  simp only [Bool.and_eq_true] at hcCont
                                  exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
                              obtain ⟨hm1, _, hevPl⟩ := dagPrep_evalPlaceExpr?_sound ctx hs0 hp
                              have hs1 := StaticGlobalSigValid.mono hs0 hm1
                              obtain ⟨it_arms, it_ign, harms⟩ := checkSymEnumArms?_sound dropOracle callOracle hdrop hcall hinit
                                Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post hs1 halJ hcArms
                              have hreadOr : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs_adt trs)) ∨
                                  h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs_adt trs)) := by
                                first | exact .inl hrd | exact .inr hrd
                              have hsw := SymEval.switchEnumSym hscr hevPl (dagPrep_checkPlaceBounds_sound hb)
                                (resolvePlace?_sound hres) hreadOr (expandSymEnum?_sound hexp) harms
                              cases joinState? with
                              | none => exact ⟨_, .consDiverge hsw⟩
                              | some Ω_j =>
                                simp only [Bool.and_eq_true] at hcCont
                                obtain ⟨it_ss, hss⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                                  Ω_j ss' cs post (StaticGlobalSigValid.mono hs0 (dpStaticLoansMonoB_sound hcCont.1.2)) halive hcCont.2
                                exact ⟨_, .cons hsw hss⟩
                        | _ => rw [hrd] at h; cases h
                      | _ => rw [hrd] at h; cases h
            | _ => cases h
        | Loop body =>
          have hlp_sz : 1 + sizeOf body < sizeOf ss := by rw [hss]; simp +arith
          rw [checkSymStmts?.eq_def] at h; dsimp only at h
          cases hpre : dpRunPre? krate opaqueAdts ctx.aliasFuel fd Ω c.preReorgOf c.preRelOf with
          | none => rw [hpre] at h; cases h
          | some Ω₀ =>
            rw [hpre] at h; dsimp only at h
            cases c with
            | loop _ _ invState initRel bodyCerts brk0Join? =>
              dsimp only at h
              simp only [Bool.and_eq_true] at h
              rcases h with ⟨⟨hcInit, hcCont⟩, hcBody⟩
              cases hrl : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω₀ initRel with
              | none => rw [hrl] at hcInit; cases hcInit
              | some Ω_i =>
                rw [hrl] at hcInit
                have heqI := SymState.beq_sound hcInit; subst heqI
                have : sizeOf body.statements < 1 + sizeOf body := dp_sizeOf_loop_lt_stmt body
                exact dpRunPre?_sound hsglob hpre fun hs0 => by
                  obtain ⟨hmI, xfI, hxfI⟩ := checkStateRelTraceWithEnv?_sound hs0 hrl
                  have hsI := StaticGlobalSigValid.mono hs0 hmI
                  have halI := hxfI.to_stateRel.2
                  cases brk0Join? with
                  | none =>
                    have halLoop := halive.clearNormal.enterLoop halI
                    obtain ⟨it_b, hbody⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                      Ω_i body.statements bodyCerts ({ post with normal? := none }.enterLoop Ω_i) hsI halLoop hcBody
                    exact ⟨_, .consDiverge (.loop hxfI hbody)⟩
                  | some Ω_a =>
                    simp only [Bool.and_eq_true] at hcCont
                    have halA := halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
                    have halLoop := halA.enterLoop halI
                    obtain ⟨it_b, hbody⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                      Ω_i body.statements bodyCerts ((post.withNormal Ω_a).enterLoop Ω_i) hsI halLoop hcBody
                    obtain ⟨it_ss, hss⟩ := checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit
                      Ω_a ss' cs post (StaticGlobalSigValid.mono hs0 (dpStaticLoansMonoB_sound hcCont.1.2)) halive hcCont.2
                    exact ⟨_, .cons (.loop hxfI hbody) hss⟩
            | _ => cases h
  termination_by (sizeOf ss, 0)
  decreasing_by
    all_goals (
      simp_wf
      exact Prod.Lex.left _ _ (by omega))

  theorem checkSymIntArms?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (hinit : ∀ r, initRes? = some r →
        InitSymDag krate fd ctx.aliasFuel r.info r.mainAbsIds r.pipeAbsIds r.extEntries r.extEntriesPipe r.paramVals r.state)
      (Ω₁ : SymState) (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      (hsglob : StaticGlobalSigValid Ω₁ sglob)
      (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
      (h : checkSymIntArms? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
        Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = true) :
      ∃ it_arms it_ign, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms rem allBranches it_arms)
        (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none })
        it_ign := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at h
      cases armCerts <;> cases armEnds? <;> cases armRels <;> simp [checkSymIntArms?] at h
      exact ⟨[], _, .intArmsNil⟩
    | cons hd rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at h
      rcases hd with ⟨c, brIdx⟩
      cases armCerts with
      | nil => simp [checkSymIntArms?] at h
      | cons ac acs =>
        cases armEnds? with
        | nil => simp [checkSymIntArms?] at h
        | cons ae aes =>
          cases armRels with
          | nil => simp [checkSymIntArms?] at h
          | cons ar ars =>
            rw [checkSymIntArms?.eq_def] at h; dsimp only at h
            cases hk : constExprMatchInt? krate c with
            | none => rw [hk] at h; cases h
            | some k =>
              cases hblk : allBranches[brIdx]? with
              | none => rw [hk, hblk] at h; cases h
              | some blk =>
                rw [hk, hblk] at h
                simp only [Bool.and_eq_true] at h
                have : sizeOf blk.statements < sizeOf allBranches := by
                  have := dp_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
                obtain ⟨it_k, hit_k⟩ := dpCheckArmWithJoin?_sound (ss := blk.statements) halive hsglob h.1
                  fun post' hal' hc' =>
                    checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit Ω₁ blk.statements ac post' hsglob hal' hc'
                obtain ⟨it_arms, it_ign, hrest⟩ := checkSymIntArms?_sound dropOracle callOracle hdrop hcall hinit
                  Ω₁ rest allBranches acs aes joinState? ars post hsglob halive h.2
                exact ⟨(k, it_k) :: it_arms, _, .intArmsCons hk hblk hit_k hrest⟩
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (
      simp_wf
      try exact Prod.Lex.left _ _ (by omega)
      try exact Prod.Lex.right _ (by omega))

  theorem checkSymEnumArms?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (hinit : ∀ r, initRes? = some r →
        InitSymDag krate fd ctx.aliasFuel r.info r.mainAbsIds r.pipeAbsIds r.extEntries r.extEntriesPipe r.paramVals r.state)
      (Ω₁ : SymState) (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      (hsglob : StaticGlobalSigValid Ω₁ sglob)
      (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
      (h : checkSymEnumArms? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
        Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = true) :
      ∃ it_arms it_ign, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.enumArms rem dataBranches fallback allBranches it_arms)
        (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none })
        it_ign := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at h
      cases armCerts <;> cases armEnds? <;> cases armRels <;> simp [checkSymEnumArms?] at h
      exact ⟨[], _, .enumArmsNil dataBranches fallback allBranches⟩
    | cons br rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at h
      cases armCerts with
      | nil => simp [checkSymEnumArms?] at h
      | cons ac acs =>
        cases armEnds? with
        | nil => simp [checkSymEnumArms?] at h
        | cons ae aes =>
          cases armRels with
          | nil => simp [checkSymEnumArms?] at h
          | cons ar ars =>
            rw [checkSymEnumArms?.eq_def] at h; dsimp only at h
            cases hblk : allBranches[switchTargetIdx dataBranches fallback fun c =>
                match constExprMatchInt? krate c with | some n => n == br.disc | none => false]? with
            | none => rw [hblk] at h; cases h
            | some blk =>
              rw [hblk] at h
              simp only [Bool.and_eq_true] at h
              have : sizeOf blk.statements < sizeOf allBranches := by
                have := dp_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
              have hsbr := StaticGlobalSigValid.mono hsglob (dpStaticLoansMonoB_sound h.1.1)
              obtain ⟨it_br, hit_br⟩ := dpCheckArmWithJoin?_sound (ss := blk.statements) halive hsbr h.1.2
                fun post' hal' hc' =>
                  checkSymStmts?_sound dropOracle callOracle hdrop hcall hinit br.state blk.statements ac post' hsbr hal' hc'
              obtain ⟨it_arms, it_ign, hrest⟩ := checkSymEnumArms?_sound dropOracle callOracle hdrop hcall hinit
                Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post hsglob halive h.2
              exact ⟨_, _, .enumArmsCons hblk hit_br hrest⟩
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (
      simp_wf
      try exact Prod.Lex.left _ _ (by omega)
      try exact Prod.Lex.right _ (by omega))
end

/-- Certified function-level borrow checker combining `mkInitSymResult?`, `prepFinalSymDag?`,
    return value extraction check (`dagPrep_canEvalFn`), and `checkSymStmts?`. -/
def checkBorrowChecksCharon? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (cert : SymBodyCert) : Bool :=
  match fd.body with
  | none => false
  | some sb =>
    match mkInitSymResult? krate fd aliasFuel with
    | none => false
    | some initRes =>
      match prepFinalSymDag? krate opaqueAdts initRes cert.preRetState cert.prepFuel (fdLocalSymTyHint? krate aliasFuel fd) with
      | none => false
      | some prepRes =>
        prepRes.endState.checkBoxDerefPtrsAlive 16 &&
        dpStaticLoansMonoB initRes.state prepRes.endState &&
        dagPrep_canEvalFn krate opaqueAdts prepRes.endState aliasFuel (cert.prepFuel + 16)
          prepRes.contract.retVal prepRes.contract.info.sig.output &&
        checkSymStmts? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
          initRes.state sb.body.statements cert.stmts (SymPost.ofRet prepRes.endState)

private theorem finalSymDag_contract_info_eq {krate : Crate} {initRes : InitSymResult}
    {Ω' : SymState} {opaqueAdts : List TypeDeclId} {Ω_fin : SymState} {contract : FinalSymContract}
    (h : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) : contract.info = initRes.info := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => subst hc; rfl

theorem checkBorrowChecksCharon?_sound {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId} {aliasFuel : Nat} {spec : SymOracleSpec} {cert : SymBodyCert}
    (h : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true) :
    ∃ sb initRes prepRes,
      fd.body = some sb ∧
      mkInitSymResult? krate fd aliasFuel = some initRes ∧
      InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
        initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state ∧
      prepFinalSymDag? krate opaqueAdts initRes cert.preRetState cert.prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes ∧
      FinalSymDag krate initRes prepRes.endState opaqueAdts prepRes.finalState prepRes.contract ∧
      StaticLoansMono initRes.state prepRes.endState ∧
      dagPrep_canEvalFn krate opaqueAdts prepRes.endState aliasFuel (cert.prepFuel + 16)
        prepRes.contract.retVal prepRes.contract.info.sig.output = true ∧
      (∀ {Eff : Effect.{0}} (ctx : PolyTyCtx Eff krate fd)
          (sglob : StaticGlobalSig Eff krate fd ctx)
          (dropOracle : DropSpecOracle Eff krate ctx)
          (callOracle : CallSpecOracle Eff krate ctx),
          ctx.aliasFuel = aliasFuel →
          (∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty) →
          (∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp) →
          StaticGlobalSigValid initRes.state sglob →
          ∃ it, SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle
            sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it) := by
  dsimp only [checkBorrowChecksCharon?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; dsimp only at h
    cases hinit? : mkInitSymResult? krate fd aliasFuel with
    | none => rw [hinit?] at h; cases h
    | some initRes =>
      rw [hinit?] at h; dsimp only at h
      cases hprep? : prepFinalSymDag? krate opaqueAdts initRes cert.preRetState cert.prepFuel (fdLocalSymTyHint? krate aliasFuel fd) with
      | none => rw [hprep?] at h; cases h
      | some prepRes =>
        rw [hprep?] at h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨hal, hmono⟩, hcan⟩, hstmts⟩
        have hinitDag := mkInitSymResult?_sound hinit?
        have hfinDag := (prepFinalSymDag?_sound hprep?).2.2.2.2
        refine ⟨sb, initRes, prepRes, rfl, rfl, hinitDag, hprep?, hfinDag, dpStaticLoansMonoB_sound hmono, hcan, ?_⟩
        intro Eff ctx sglob dropOracle callOracle halias hdrop hcall hsglob
        subst halias
        exact checkSymStmts?_sound dropOracle callOracle hdrop hcall
          (fun r hr => by cases hr; exact hinitDag) initRes.state sb.body.statements cert.stmts
          (SymPost.ofRet prepRes.endState) hsglob (SymPostAlive.ofRet (SymState.checkBoxDerefPtrsAlive_sound hal)) hstmts

/-- Certified `drop_glue` borrow checker combining `InitSymDropGlue`, `checkFinalSymDropGlue?`,
    and `checkSymStmts?`. -/
def checkBorrowChecksDropGlue? (krate : Crate) (fd : FunDecl) (ty : SymTy) (ptrLoan : LLBC.Loan)
    (v_init : SymVal) (Ω₀ : SymState) (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (cert : SymDropGlueCert) : Bool :=
  match fd.body with
  | none => false
  | some sb =>
    v_init.hasNoBot && (Ω₀.getLocal? 0 == some (.live (.bot .unit))) &&
    (Ω₀.getLocal? 1 == some (.live (.borrowMut ptrLoan v_init))) &&
    cert.endState.checkBoxDerefPtrsAlive 16 && checkFinalSymDropGlue? ty ptrLoan v_init cert.endState &&
    checkSymStmts? krate opaqueAdts aliasFuel fd spec sb.argCount none Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState)

theorem checkBorrowChecksDropGlue?_sound {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan}
    {v_init : SymVal} {Ω₀ : SymState} {opaqueAdts : List TypeDeclId} {aliasFuel : Nat}
    {spec : SymOracleSpec} {cert : SymDropGlueCert}
    (h : checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert = true) :
    ∃ sb, fd.body = some sb ∧ InitSymDropGlue ty ptrLoan v_init Ω₀ ∧ FinalSymDropGlue ty ptrLoan v_init cert.endState ∧
      (∀ {Eff : Effect.{0}} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
          (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx),
          ctx.aliasFuel = aliasFuel → (∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty) →
          (∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp) → StaticGlobalSigValid Ω₀ sglob →
          ∃ it, SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle
            sb.argCount Ω₀ sb.body.statements (SymPost.ofRet cert.endState) it) := by
  dsimp only [checkBorrowChecksDropGlue?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hnb, h0⟩, h1⟩, hal⟩, hfin⟩, hstmts⟩
    refine ⟨sb, rfl, ⟨hnb, h0, h1⟩, checkFinalSymDropGlue?_sound hfin, ?_⟩
    intro Eff ctx sglob dropOracle callOracle halias hdrop hcall hsglob; subst halias
    exact checkSymStmts?_sound dropOracle callOracle hdrop hcall (fun _ hr => by cases hr)
      Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState)
      hsglob (SymPostAlive.ofRet (SymState.checkBoxDerefPtrsAlive_sound hal)) hstmts

/-- Package a certified `SymBodyCert` into a `BorrowChecksCharonGen` witness using `evalSymValFn?_spec`. -/
noncomputable def mkBorrowChecksCharonGen {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {spec : SymOracleSpec} {cert : SymBodyCert}
    (hspec : CalleeSpecTableMatches spec calleeSpecs)
    (hchk : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
        ∀ initRes, mkInitSymResult? krate fd aliasFuel = some initRes →
        StaticGlobalSigValid initRes.state (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _)
    (hmodel : ∀ tyCarriers constVals layouts dicts,
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        ∀ (sb : StructuredBody) (initRes : InitSymResult)
          (prepRes : FinalSymPrepResult) (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))),
          fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
          prepFinalSymDag? krate opaqueAdts initRes cert.preRetState cert.prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
          StaticGlobalSigValid initRes.state sglob →
          SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it →
          let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
            (cert.prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output
          ∀ args env₀, env₀.innerOrigin = id → env₀.usedOrigins = initRes.state.allLoans →
            env₀.backs = initParamBacks ctx initRes →
            (∃ hinf : inferSigSlots? krate aliasFuel fd = some initRes.info,
              InitParamEnv krate opaqueAdts ctx sglob initRes.state initRes.info initRes.paramVals
                (cast (by simp only [ParamTuple, hinf]; rfl) args) env₀.vals) →
            ∀ hinfC : inferSigSlots? krate aliasFuel fd = some prepRes.contract.info,
              f_poly_itree tyCarriers constVals layouts dicts args = (it env₀ >>= fun
                | .ret env_end => evalFinalRetAndBacks krate fd ctx initRes prepRes.contract hinfC valOf env_end
                | _ => Aeneas.ITree.ub "non-return exit in fn body")) :
    BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env :=
  match hsb : fd.body, hinit? : mkInitSymResult? krate fd aliasFuel with
  | none, _ => False.elim (by simp [checkBorrowChecksCharon?, hsb] at hchk)
  | some _, none => False.elim (by simp [checkBorrowChecksCharon?, hsb, hinit?] at hchk)
  | some sb, some initRes =>
    { sb, hsb, initRes, hinit := mkInitSymResult?_sound hinit?
      hcert := fun tyCarriers constVals layouts dicts => by
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        have hsglob' := hsglob tyCarriers constVals layouts dicts initRes hinit?
        refine ⟨hsglob', ?_⟩
        obtain ⟨sb', initRes', prepRes, hsb', hinit'?, hinitDag, hprep?, hfinDag, hmono, hcan, heval⟩ :=
          checkBorrowChecksCharon?_sound hchk
        rw [hsb] at hsb'; cases hsb'; rw [hinit?] at hinit'?; cases hinit'?
        obtain ⟨hdrop, hcall⟩ := hspec tyCarriers constVals layouts dicts adtCodec copyOracle
        obtain ⟨it, hit⟩ := heval ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle rfl hdrop hcall hsglob'
        let valOf : SymExecEnv ctx → Option (ctx.carrier prepRes.contract.info.sig.output) :=
          fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
            (cert.prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output
        have hinfC : inferSigSlots? krate ctx.aliasFuel fd = some prepRes.contract.info := by
          have hsig : inferSigSlots? krate aliasFuel fd = some initRes.info := by
            generalize initRes.state = st at hinitDag; cases hinitDag; assumption
          rw [finalSymDag_contract_info_eq hfinDag]; exact hsig
        exact ⟨prepRes.endState, prepRes.finalState, prepRes.contract, it, valOf, hit, hfinDag,
          ⟨hinfC, fun env a => evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob' hmono) hcan env.vals a⟩,
          hmodel tyCarriers constVals layouts dicts sb initRes prepRes it
            hsb hinit? hprep? hsglob' hit⟩ }

/-- Package a certified `SymDropGlueCert` into a `BorrowChecksDropGlue` witness. -/
noncomputable def mkBorrowChecksDropGlue {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {spec : SymOracleSpec} {cert : SymDropGlueCert}
    (hspec : CalleeSpecTableMatches spec calleeSpecs)
    (hchk : checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
        StaticGlobalSigValid Ω₀ (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _)
    (hmodel : ∀ tyCarriers constVals layouts dicts,
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        ∀ (sb : StructuredBody)
          (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))),
          fd.body = some sb → StaticGlobalSigValid Ω₀ sglob →
          SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            sb.argCount Ω₀ sb.body.statements (SymPost.ofRet cert.endState) it →
          ∀ (a_self : ctx.carrier ty) (env₀ : SymExecEnv ctx),
            env₀.innerOrigin = id → env₀.usedOrigins = Ω₀.allLoans →
            env₀.backs = (fun _ _ => pure (SlotValMap.empty ctx)) →
            EvalSymVal krate opaqueAdts ctx sglob Ω₀ env₀.vals v_init ty a_self →
            dropModel tyCarriers constVals layouts dicts a_self =
              (it env₀ >>= fun | .ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue")) :
    BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env :=
  match hsb : fd.body with
  | none => False.elim (by simp [checkBorrowChecksDropGlue?, hsb] at hchk)
  | some sb =>
    { sb, hsb, Ω₀
      hinit := by obtain ⟨_, _, hinit, _⟩ := checkBorrowChecksDropGlue?_sound hchk; exact hinit
      hcert := fun tyCarriers constVals layouts dicts => by
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        have hsglob' := hsglob tyCarriers constVals layouts dicts
        refine ⟨hsglob', ?_⟩
        obtain ⟨sb', hsb', _, hfin, heval⟩ := checkBorrowChecksDropGlue?_sound hchk
        rw [hsb] at hsb'; cases hsb'
        obtain ⟨hdrop, hcall⟩ := hspec tyCarriers constVals layouts dicts adtCodec copyOracle
        obtain ⟨it, hit⟩ := heval ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle rfl hdrop hcall hsglob'
        exact ⟨cert.endState, it, hit, hfin,
          hmodel tyCarriers constVals layouts dicts sb it hsb hsglob' hit⟩ }


end BodyAndFunctionChecker

end Aeneas.Sym.Checker
