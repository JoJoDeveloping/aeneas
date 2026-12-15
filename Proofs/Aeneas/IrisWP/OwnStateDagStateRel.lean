/-
  Phase-2 Pre-Stage Single-Wand DAG `ToAbsBackSync` & `Call` Push Adapters
  (`Aeneas.IrisWP.OwnStateDagStateRel`, Hybrid Approach C).

  Phase-2 Fixes over Phase 1 (`[P1-A1]`, `[P1-A2]`):
  1. `[P1-A1]` `ToAbsBackSyncHeld` & `ToAbsListBackSyncHeld` take `As : List RegionAbs`:
     the nested `.borrowMut ℓ (.borrowMut ℓ_in inner)` case guards `ty_outer` by
     `⌜AbsProjEntry.borrowMut ℓ (.ignored ty_outer) ∈ As.flatMap RegionAbs.entries⌝`
     instead of quantifying over arbitrary unconstrained `∀ (ty : SymTy)`.
  2. `[P1-A2]` `ToAbsBackSyncWF.mutBorrowNested` replaces `τ_in.eqUpToRegions ty_outer = true`
     with `∃ ρ_o τ_o mk_o, ovsStripPatternsCore ty_outer = .ref ρ_o τ_o mk_o`, discharging
     `SlotCarrierBridgeRel env ctx bridge ty_outer a₂` unconditionally via `env.resolve? ty_outer = none`.
-/
import Proofs.Aeneas.IrisWP.OwnStateDagStateRelCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ToAbsBackSyncIris

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem dsr_resolve?_none_of_stripPatterns_ref
    (env : HiTypeEnv T GF Eff pc) :
    ∀ {τ : SymTy} {ρ : RegionVar} {τ_o : SymTy} {rk : RefKind},
      ovsStripPatternsCore τ = .ref ρ τ_o rk → env.resolve? τ = none
  | .ref _ _ _, _, _, _, _ => by simp [HiTypeEnv.resolve?]
  | .pattern base pat, ρ, τ_o, rk, h => by
    simp only [ovsStripPatternsCore] at h
    have ih := dsr_resolve?_none_of_stripPatterns_ref env h
    change resolveSymHiTyRel? env (.pattern base pat) = none
    rw [resolveSymHiTyRel?]
    change (match env.resolve? base with | none => none | some H_base => env.patternResolver base pat H_base) = none
    rw [ih]
  | .scalar _, _, _, _, h | .rawPtr _ _, _, _, _, h | .fnDef _ _, _, _, _, h | .fnPtr _ _, _, _, _, h
  | .tuple _, _, _, _, h | .array _ _, _, _, _, h | .slice _, _, _, _, h | .box _, _, _, _, h
  | .typeVar _, _, _, _, h | .traitType _ _, _, _, _, h | .adt _ _ _ _ _, _, _, _, h | .never, _, _, _, h => by
    simp [ovsStripPatternsCore] at h

/-- Build `OwnAbsDagNoEdge` for `ToAbsBackSync.symB` using `dsr_toAbsSymBMap` and
    `extractGiveBackSlotFromCarrier?_sound`. -/
theorem OwnAbsDagNoEdge_of_toAbsSymB_extract {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy) (a : ctx.carrier ty)
    (hdepth : symTyFuelDepth ty ≤ 32)
    (hwo : ectx.outWiresOf aid = []) (hcons : ectx.consumers aid = []) (hexOut : edgesExtraOut edges aid = [])
    (hback : env_exec.backs aid = fun _ => pure (dsr_toAbsSymBMap σ ty a)) :
    let A : RegionAbs := { id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }
    let fs : List AbsEntryFrac := List.replicate ty.projRegions.length .none
    ([∗list] r ∈ ty.projRegions, match ty.giveBackSlotTy? [r] with
      | some ty_r =>
        match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
        | some a_r => ⌜SlotCarrierBridgeRel env ctx bridge ty_r a_r⌝ ∗ slotRes (.proj σ r) ty_r a_r
        | none => iprop(False)
      | none => iprop(emp)) -∗
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  intro A fs; let m_out := dsr_toAbsSymBMap σ ty a
  have hlen : A.entries.length = fs.length := by dsimp only [A, fs]; simp
  have hdom : OutputKeyDom A [] [] m_out := by
    refine ⟨fun p c i hs => ?_, fun k _ hs => ?_⟩
    · obtain ⟨r, _, _, heq, _⟩ := dsr_toAbsSymBMap_dom σ ty a (.edge p c i) hs; cases heq
    · obtain ⟨r, hr, ty_r, rfl, hgb⟩ := dsr_toAbsSymBMap_dom σ ty a k hs
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(.proj σ r, ty_r), List.mem_append_left _ ?_, rfl⟩)
      dsimp only [A, absOutKeys]; rw [List.mem_flatMap]
      exact ⟨.projBorrows σ ty [r], List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [absOutKeysOfEntry, hgb]⟩
  have hnoEdge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False := fun p c k hs => by
    obtain ⟨r, _, _, heq, _⟩ := dsr_toAbsSymBMap_dom σ ty a (.edge p c k) hs; cases heq
  have hexact : ∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := by
    intro p hp τ' a' hm
    dsimp only [A, absOutKeys] at hp; rw [List.mem_flatMap] at hp
    rcases hp with ⟨e, he, hp'⟩; rw [List.mem_map] at he; rcases he with ⟨r, hr, rfl⟩
    simp only [absOutKeysOfEntry, List.mem_filterMap, List.mem_singleton, Option.map_eq_some_iff] at hp'
    rcases hp' with ⟨r', rfl, ty_r, hgb, rfl⟩
    obtain ⟨a_r, hex⟩ := extractGiveBackSlotFromCarrier?_sound r' 32 ty a ty_r hdepth hgb
    have hm' := dsr_toAbsSymBMap_at_region σ ty a ty.projRegions (SlotValMap.empty ctx) r' ty_r a_r
      ty.projRegions_nodup hr hgb hex
    dsimp only [m_out, dsr_toAbsSymBMap] at hm; rw [hm'] at hm; cases hm; rfl
  have h_bag : ∀ (xs : List RegionVar), (∀ r ∈ xs, r ∈ ty.projRegions) →
      ([∗list] r ∈ xs, match ty.giveBackSlotTy? [r] with
        | some ty_r =>
          match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
          | some a_r => ⌜SlotCarrierBridgeRel env ctx bridge ty_r a_r⌝ ∗ slotRes (.proj σ r) ty_r a_r
          | none => iprop(False)
        | none => iprop(emp)) ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out
        (xs.map fun r => AbsProjEntry.projBorrows σ ty [r]) (List.replicate xs.length .none) := by
    intro xs hxs; induction xs with
    | nil =>
      refine (BigSepL.bigSepL_nil (PROP := IProp GF)).1.trans ?_
      exact (InterpAbsOutEntries_nil (env := env) (ctx := ctx) (bridge := bridge) (L := L)
        (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes := slotRes) (U := U) m_out).2
    | cons r xs' ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (InterpAbsOutEntries_cons env ctx bridge L Γ Γ_symB S γt slotRes m_out (.projBorrows σ ty [r]) _ .none _).2)
      refine BI.sep_mono ?_ (ih fun r' hr' => hxs r' (.tail _ hr'))
      dsimp only [InterpAbsOutEntry]
      refine .trans ?_ (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      cases hgb : ty.giveBackSlotTy? [r] with
      | none => dsimp only; exact .rfl
      | some ty_r =>
        obtain ⟨a_r, hex⟩ := extractGiveBackSlotFromCarrier?_sound r 32 ty a ty_r hdepth hgb
        dsimp only; rw [hex]; iintro ⟨%hrel, Hsr⟩
        unfold SlotResEntry; iexists a_r
        have hm' := dsr_toAbsSymBMap_at_region σ ty a ty.projRegions (SlotValMap.empty ctx) r ty_r a_r
          ty.projRegions_nodup (hxs r (.head _)) hgb hex
        isplitr; · ipureintro; exact ⟨by unfold SlotValMap.getTyped?; rw [show m_out (.proj σ r) = some ⟨ty_r, a_r⟩ from hm']; simp, hrel⟩
        dsimp only [LoanMutSlotPayload]; iexact Hsr
  iintro Hheld
  ihave Hdag := OwnAbsDagNoEdge_of_toAbsSymB env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env_exec edges A fs m_out _ hlen hwo hcons hexOut hback hdom hnoEdge hexact
    (h_bag ty.projRegions fun _ h => h) $$ Hheld
  iexact Hdag

/- Non-syntactic well-formedness side conditions for `ToAbsBackSync` (`anonToAbs`/`borToAbs`). -/
mutual
  inductive ToAbsBackSyncWF {krate : Crate} {fd : FunDecl} (opaqueAdts : List TypeDeclId)
      (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync : SymState) (vals : SymValEnv ctx) (isFresh : AbsId → Prop) :
      List AbsId → (v : SymVal) → (As : List RegionAbs) →
      (xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
    | empty (forbiddenIds : List AbsId) {v : SymVal} (hplain : v.hasNoLoansOrBorrows = true) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds v [] (fun env => pure env)
    | borrowFake (forbiddenIds : List AbsId) (ty : SymTy) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.borrowFake ty) [] (fun env => pure env)
    | box {forbiddenIds : List AbsId} {v : SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (h : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds v As xf) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.box v) As xf
    | container {forbiddenIds : List AbsId} {v : SymVal} {fs : List SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
          (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
        (hlist : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds fs As xf) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds v As xf
    | sharedBorrow (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.borrowShr ℓ ty)
          [{ id := aid, regions, entries := [.borrowShr ℓ ty] }] (fun env => pure env)
    | sharedLoan (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.loanShr ℓ snap)
          [{ id := aid, regions, entries := [.loanShr ℓ snap] }] (fun env => pure env)
    | mutLoan (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.loanMut ℓ ty)
          [{ id := aid, regions, entries := [.loanMut ℓ ty] }] (fun env => pure env)
    | mutBorrowPlain (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan)
        (v : SymVal) (ty : SymTy) (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
        (hplain : v.hasNoLoansOrBorrows = true)
        (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_sync env.vals v ty a)
        (heval : ∃ a, EvalSymVal krate opaqueAdts ctx sglob Ω_sync vals v ty a) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.borrowMut ℓ v)
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }]
          (fun env => match valOf env with
            | some a => pure (env.insertBack aid (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)))
            | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrow value")
    | mutBorrowLoan (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ ℓ_in : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.borrowMut ℓ (.loanMut ℓ_in ty))
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty), .loanMut ℓ_in ty] }]
          (fun env =>
            let env₁ :=
              if ty.hasBorrows then
                if Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) then env.aliasInnerLoan ℓ_in ℓ
                else env.mintFreshLoan (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in
              else env
            pure (env₁.insertBack aid fun m_in =>
              match m_in.getTyped? (.loan ℓ_in) ty with
              | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
              | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"))
    | mutBorrowNested (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (ℓ ℓ_in : LLBC.Loan)
        (ty_outer : SymTy) (ρ_o : RegionVar) (τ_o : SymTy)
        (hty_outer : ty_outer.stripPatterns = .ref ρ_o τ_o .Mut) (inner : SymVal) (As_in : List RegionAbs)
        (hrelay : As_in.any (fun A => A.entries.any (fun e => match e with | .borrowMut ℓ' _ => ℓ' == ℓ_in | _ => false)) = true)
        (xf_in : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx))
        (hnd_in : (As_in.map RegionAbs.id).Nodup)
        (hfr_in : ∀ B ∈ As_in, B.id ∉ forbiddenIds ∧ B.id ≠ aid ∧ isFresh B.id)
        (hpw_in : As_in.Pairwise (fun A B =>
          (∀ p ∈ absInKeys B, p.1 ∉ (absOutKeys A).map Prod.fst) ∧
          (∀ q ∈ absOutKeys B, q.1 ∉ (absOutKeys A).map Prod.fst)))
        (hmem_in : ∃ τ_in, (.loan ℓ_in, τ_in) ∈ As_in.flatMap absOutKeys ∧ τ_in.eraseSlotTy = τ_o.eraseSlotTy)
        (hnot_ell : ∀ q ∈ As_in.flatMap absOutKeys, q.1 ≠ .loan ℓ)
        (hinner : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh (aid :: forbiddenIds) (.borrowMut ℓ_in inner) As_in xf_in) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.borrowMut ℓ (.borrowMut ℓ_in inner))
          [{ id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }]
          (fun env => do
            let env₁ ← xf_in env
            let f_in : LocalBackClosure ctx := fun m_in =>
              As_in.foldl (fun accM A => do
                let m_acc ← accM
                let m_a ← env₁.backs A.id (m_acc.union m_in)
                pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
            let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
            pure (env₂.insertBack aid fun m_in => do
              let m_out_in ← f_in m_in
              match m_out_in.getTyped? (.loan ℓ_in) τ_o with
              | some a =>
                let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
                let a_outer : ctx.carrier ty_outer :=
                  ctx.castOfStripPatterns ty_outer (cast (congrArg ctx.carrier hty_outer.symm) a_ref)
                pure (m_out_in.insert (.loan ℓ) ty_outer a_outer)
              | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"))
    | symB (forbiddenIds : List AbsId) (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy)
        (hdepth : symTyFuelDepth ty ≤ 32) (hval : ∃ a, vals σ ty = some a) :
        ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (.symB σ ty)
          [{ id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }]
          (fun env => match env.vals σ ty with
            | none => _root_.Aeneas.ITree.ub "missing ToAbs symB value"
            | some a =>
              pure (env.insertBack aid fun _ =>
                pure (ty.projRegions.foldl (fun acc r =>
                  match ty.giveBackSlotTy? [r] with
                  | some ty_r =>
                    match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
                    | some a_r => acc.insert (.proj σ r) ty_r a_r
                    | none => acc
                  | none => acc) (SlotValMap.empty ctx))))

  inductive ToAbsListBackSyncWF {krate : Crate} {fd : FunDecl} (opaqueAdts : List TypeDeclId)
      (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync : SymState) (vals : SymValEnv ctx) (isFresh : AbsId → Prop) :
      List AbsId → (fs : List SymVal) → (As : List RegionAbs) →
      (xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
    | nil (forbiddenIds : List AbsId) :
        ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds [] [] (fun env => pure env)
    | cons {forbiddenIds : List AbsId} {f : SymVal} {fs : List SymVal} {As₁ As₂ : List RegionAbs}
        {xf₁ xf₂ : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (hd : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds f As₁ xf₁)
        (tl : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh (As₁.map RegionAbs.id ++ forbiddenIds) fs As₂ xf₂) :
        ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds (f :: fs) (As₁ ++ As₂) (fun env => xf₁ env >>= xf₂)
end

/- Iris linear/persistent resources required by `ToAbsBackSync` (`anonToAbs`/`borToAbs`),
    parameterized by `As : List RegionAbs` and defined by structural recursion on `SymVal` / `List SymVal`. -/
mutual
  noncomputable def ToAbsBackSyncHeld {krate : Crate} {fd : FunDecl} (opaqueAdts : List TypeDeclId)
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
      (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
      (As : List RegionAbs) :
      SymVal → IProp GF
    | .box inner => ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As fs
    | .borrowMut ℓ (.loanMut ℓ_in ty) =>
      iprop(⌜L ℓ_in = L ℓ⌝ ∗
        (∀ a : ctx.carrier ty, ⌜env.resolve? ty = none⌝ -∗ slotRes (.loan ℓ_in) ty a -∗ slotRes (.loan ℓ) ty a))
    | .borrowMut ℓ (.borrowMut ℓ_in inner) =>
      iprop((∀ (ty_outer : SymTy),
          ⌜AbsProjEntry.borrowMut ℓ (.ignored ty_outer) ∈ As.flatMap RegionAbs.entries⌝ -∗
          ∀ (a : ctx.carrier ty_outer), ⌜SlotCarrierBridgeRel env ctx bridge ty_outer a⌝ -∗
            LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_outer a) ∗
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As (.borrowMut ℓ_in inner))
    | .borrowMut ℓ v =>
      iprop(∀ (ty : SymTy) (a : ctx.carrier ty),
        ⌜AbsProjEntry.borrowMut ℓ (.ignored ty) ∈ As.flatMap RegionAbs.entries ∧
          EvalSymVal krate opaqueAdts ctx sglob Ω_sync vals v ty a⌝ -∗
        ⌜SlotCarrierBridgeRel env ctx bridge ty a⌝ ∗ LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a)
    | .symB σ ty =>
      iprop(∃ a : ctx.carrier ty, ⌜vals σ ty = some a⌝ ∗
        [∗list] r ∈ ty.projRegions, match ty.giveBackSlotTy? [r] with
          | some ty_r =>
            match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
            | some a_r => ⌜SlotCarrierBridgeRel env ctx bridge ty_r a_r⌝ ∗ slotRes (.proj σ r) ty_r a_r
            | none => iprop(False)
          | none => iprop(emp))
    | _ => iprop(emp)

  noncomputable def ToAbsListBackSyncHeld {krate : Crate} {fd : FunDecl} (opaqueAdts : List TypeDeclId)
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
      (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
      (As : List RegionAbs) :
      List SymVal → IProp GF
    | [] => iprop(emp)
    | f :: fs =>
      iprop(ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As f ∗
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As fs)
end

private theorem dsr_toAbsBackSyncHeld_mono_entries {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    {As₁ As₂ : List RegionAbs}
    (hsub : ∀ e ∈ As₁.flatMap RegionAbs.entries, e ∈ As₂.flatMap RegionAbs.entries) :
    ∀ v : SymVal,
      ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ v ⊢@{IProp GF}
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ v := by
  have hlist : ∀ gs : List SymVal,
      (∀ g ∈ gs,
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ g ⊢@{IProp GF}
          ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ g) →
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ gs ⊢@{IProp GF}
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ gs := by
    intro gs hgs; induction gs with
    | nil => exact .rfl
    | cons g gs ih =>
      rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
      exact BI.sep_mono (hgs g (.head _)) (ih fun z hz => hgs z (.tail _ hz))
  intro v; induction v using SymVal.ind with
  | box inner ih => rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact hlist fs ih
  | borrowMut ℓ inner ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]
    cases inner with
    | borrowMut ℓ_in inner' =>
      refine BI.sep_mono ?_ ih
      iintro Houter %ty_outer %hmem %a Hrel
      have hm_p : ⊢@{IProp GF} ⌜AbsProjEntry.borrowMut ℓ (.ignored ty_outer) ∈ As₂.flatMap RegionAbs.entries⌝ := by
        ipureintro; exact hsub _ hmem
      ihave Hm := hm_p
      iapply Houter $$ %ty_outer Hm %a Hrel
    | loanMut _ _ => exact .rfl
    | _ =>
      iintro H %ty %a %⟨hmem, hev⟩
      iapply H $$ %ty %a
      ipureintro; exact ⟨hsub _ hmem, hev⟩
  | _ => exact .rfl

private theorem dsr_toAbsListBackSyncHeld_mono_entries {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    {As₁ As₂ : List RegionAbs}
    (hsub : ∀ e ∈ As₁.flatMap RegionAbs.entries, e ∈ As₂.flatMap RegionAbs.entries) :
    ∀ fs : List SymVal,
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₂ fs ⊢@{IProp GF}
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As₁ fs
  | [] => by rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
  | f :: fs => by
    rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
    exact BI.sep_mono
      (dsr_toAbsBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals hsub f)
      (dsr_toAbsListBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals hsub fs)

private theorem dsr_toAbsListBackSyncHeld_equiv {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    (As : List RegionAbs) :
    ∀ fs : List SymVal,
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As fs ⊣⊢@{IProp GF}
        [∗list] f ∈ fs, ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As f
  | [] => (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | _ :: fs => (BI.sep_congr .rfl (dsr_toAbsListBackSyncHeld_equiv opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As fs)).trans
      (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ x => ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As x)).symm

private theorem dsr_toAbsBackSyncHeld_list_unfold {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) (vals : SymValEnv ctx)
    (As : List RegionAbs) {v : SymVal} {fs : List SymVal}
    (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨ (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs)) :
    ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As v ⊢@{IProp GF}
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync vals As fs := by
  rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rw [ToAbsBackSyncHeld.eq_def]

mutual
  private theorem dsr_toAbsBackSyncWF_parents_1 {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω_sync : SymState} {vals : SymValEnv ctx} {isFresh : AbsId → Prop} :
      ∀ {forbiddenIds v As xf}, ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds v As xf → ∀ A ∈ As, A.parents = []
    | _, _, _, _, .empty _ _ | _, _, _, _, .borrowFake _ _ => fun _ hm => by cases hm
    | _, _, _, _, .box h' => dsr_toAbsBackSyncWF_parents_1 h'
    | _, _, _, _, .container _ hl => dsr_toAbsBackSyncWF_parents_2 hl
    | _, _, _, _, .sharedBorrow .. | _, _, _, _, .sharedLoan .. | _, _, _, _, .mutLoan ..
    | _, _, _, _, .mutBorrowPlain .. | _, _, _, _, .mutBorrowLoan ..
    | _, _, _, _, .mutBorrowNested .. | _, _, _, _, .symB .. => fun A hm => by simp only [List.mem_singleton] at hm; subst hm; rfl

  private theorem dsr_toAbsBackSyncWF_parents_2 {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω_sync : SymState} {vals : SymValEnv ctx} {isFresh : AbsId → Prop} :
      ∀ {forbiddenIds fs As xf}, ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync vals isFresh forbiddenIds fs As xf → ∀ A ∈ As, A.parents = []
    | _, _, _, _, .nil _ => fun _ hm => by cases hm
    | _, _, _, _, .cons hd tl => fun A hm => (List.mem_append.mp hm).elim (dsr_toAbsBackSyncWF_parents_1 hd A) (dsr_toAbsBackSyncWF_parents_2 tl A)
end

private theorem dsr_find?_id_of_nodup :
    ∀ {xs : List RegionAbs} {B : RegionAbs}, (xs.map RegionAbs.id).Nodup → B ∈ xs → xs.find? (fun X => X.id == B.id) = some B
  | [], _, _, hb => by cases hb
  | X :: xs, B, hnd, hb => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.find?_cons]
    rcases List.mem_cons.mp hb with rfl | htl
    · simp only [beq_self_eq_true]
    · have hne : X.id ≠ B.id := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp only [beq_false_of_ne hne]; exact dsr_find?_id_of_nodup hnd.2 htl

private theorem dsr_foldl_removeBack_eq {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ (xs : List RegionAbs) (e : SymExecEnv ctx),
      (xs.foldl (fun acc B => acc.removeBack B.id) e).vals = e.vals ∧
      (xs.foldl (fun acc B => acc.removeBack B.id) e).innerOrigin = e.innerOrigin ∧
      (xs.foldl (fun acc B => acc.removeBack B.id) e).usedOrigins = e.usedOrigins ∧
      (∀ id, (∀ B ∈ xs, id ≠ B.id) → (xs.foldl (fun acc B => acc.removeBack B.id) e).backs id = e.backs id) ∧
      (∀ B ∈ xs, (xs.foldl (fun acc B => acc.removeBack B.id) e).backs B.id = fun _ => pure (SlotValMap.empty ctx))
  | [], e => ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | B :: Bs, e => by
    simp only [List.foldl_cons]
    obtain ⟨hv, hio, hus, hne, hmem⟩ := dsr_foldl_removeBack_eq Bs (e.removeBack B.id)
    refine ⟨hv, hio, hus, fun id hid => ?_, fun C hC => ?_⟩
    · rw [hne id (fun C hC => hid C (.tail _ hC))]
      simp [SymExecEnv.removeBack, SymExecEnv.insertBack, hid B (.head _)]
    · rcases List.mem_cons.mp hC with rfl | htl
      · by_cases hid : ∃ B' ∈ Bs, B'.id = C.id
        · obtain ⟨B', hB', heq⟩ := hid
          rw [show (Bs.foldl (fun (acc : SymExecEnv ctx) B => acc.removeBack B.id) (e.removeBack C.id)).backs C.id =
              (Bs.foldl (fun (acc : SymExecEnv ctx) B => acc.removeBack B.id) (e.removeBack C.id)).backs B'.id from
            congrArg _ heq.symm]
          exact hmem B' hB'
        · rw [hne C.id (fun B' hB' heq => hid ⟨B', hB', heq.symm⟩)]
          simp [SymExecEnv.removeBack, SymExecEnv.insertBack]
      · exact hmem C htl

private theorem dsr_replicate_add {α : Type} :
    ∀ (n m : Nat) (x : α), List.replicate n x ++ List.replicate m x = List.replicate (n + m) x
  | 0, _, _ => by simp
  | n + 1, m, x => by simp [List.replicate_succ, Nat.succ_add, dsr_replicate_add n m x]

private theorem dsr_replicate_flatMap_none (xs : List RegionAbs) :
    xs.flatMap (fun A => List.replicate A.entries.length AbsEntryFrac.none) =
      List.replicate (xs.flatMap RegionAbs.entries).length AbsEntryFrac.none := by
  induction xs with | nil => rfl | cons A As ih =>
    simp only [List.flatMap_cons, List.length_append, dsr_replicate_add, ih]

omit [LLBCBaseGS GF] in
private theorem dsr_edgesExtraOut_nil_of_fresh {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {aid : AbsId} (hwf : HandoffEdgesWF Ω edges) (hf : Ω.AbsIdFresh aid) :
    edgesExtraOut edges aid = [] := by
  rw [edgesExtraOut, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hc
  obtain ⟨_, ⟨P, hP, hp⟩, _⟩ := hwf e he; exact hf ⟨P, hP, hp.trans (beq_iff_eq.mp hc)⟩

omit [LLBCBaseGS GF] in
private theorem dsr_edgesExtraIn_nil_of_fresh {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {aid : AbsId} (hwf : HandoffEdgesWF Ω edges) (hf : Ω.AbsIdFresh aid) :
    edgesExtraIn edges aid = [] := by
  rw [edgesExtraIn, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hc
  obtain ⟨_, _, C, hC, hcid, _⟩ := hwf e he; exact hf ⟨C, hC, hcid.trans (beq_iff_eq.mp hc)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dsr_bigSepL_mono_mem {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    exact (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Φ)).1.trans
      ((BI.sep_mono (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Ψ)).2)

private theorem dsr_toAbs_emptyEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx : EdgeResCtx ctx GF) (edges : List (HandoffEdge ctx GF))
    (Ω_mid : SymState) (hwf_c : EdgeResCtxWF Ω_mid ectx) (hwf_e : HandoffEdgesWF Ω_mid edges)
    (TermPost : TerminationInfo → IProp GF) {forbiddenIds : List AbsId} (env_exec : SymExecEnv ctx)
    (aid : AbsId) (regions : List RegionVar) (e : AbsProjEntry) (Ψ : SymExecEnv ctx → IProp GF)
    (hfresh : aid ∉ forbiddenIds ∧ Ω_mid.AbsIdFresh aid) (hnoOut : absOutKeysOfEntry e = [])
    (hfr : ∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx))
    (hio : ∀ ℓ ∈ Ω_mid.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) :
    NaPool γt (↑unsyncN) -∗ _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv ctx),
      ⌜env'.vals = env_exec.vals ∧ env'.innerOrigin = env_exec.innerOrigin ∧
        (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
        (∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧ (∀ B ∈ Ω_mid.abs, env'.backs B.id = env_exec.backs B.id) ∧
        (∀ id, id ∉ [{ id := aid, regions, entries := [e] }].map RegionAbs.id → id ∈ forbiddenIds → env'.backs id = env_exec.backs id) ∧
        (∀ aid', Ω_mid.AbsIdFresh aid' → aid' ∉ forbiddenIds → aid' ∉ [{ id := aid, regions, entries := [e] }].map RegionAbs.id →
          env'.backs aid' = fun _ => pure (SlotValMap.empty ctx))⌝ ∗
      NaPool γt (↑unsyncN) ∗ ([∗list] A ∈ [{ id := aid, regions, entries := [e] }],
        OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges A (List.replicate A.entries.length .none)) ∗ Ψ env' := by
  have hclr := hwf_c.fresh_isClearedAt aid hfresh.2; have hexOut := dsr_edgesExtraOut_nil_of_fresh hwf_e hfresh.2
  iintro Hpool Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  imodintro; iexists env_exec
  isplitr; · ipureintro; exact ⟨rfl, rfl, (fun _ h => h), hio, (fun _ _ => rfl), (fun _ _ _ => rfl), fun id ha hf _ => hfr id ha hf⟩
  isplitl [Hpool]; · iexact Hpool
  isplitl []
  · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; dsimp only [List.length_cons, List.length_nil, List.replicate]
    iapply (OwnAbsDagNoEdge_empty (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env_exec edges
      { id := aid, regions, entries := [e] } [.none] rfl (by simp [absOutKeys, hnoOut])
      (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) (fun cid hc => by rw [hclr.1] at hc; cases hc) hexOut (hfr aid hfresh.2 hfresh.1))
  · iexact Hψ

private theorem dsr_loanMutSlotPayload_congr_slotRes {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy} {a : ctx.carrier τ} (h : slotRes₁ k = slotRes₂ k) :
    LoanMutSlotPayload env ctx bridge L γt slotRes₁ U k τ a =
      LoanMutSlotPayload env ctx bridge L γt slotRes₂ U k τ a := by
  cases k <;> dsimp only [LoanMutSlotPayload]
  · split
    · rfl
    · rw [h]
  all_goals rw [h]

private theorem dsr_wireSlotBag_congr_slotRes_map {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m₁ m₂ : SlotValMap ctx}
    (hsr : ∀ p ∈ ks, slotRes₁ p.1 = slotRes₂ p.1) (hm : ∀ p ∈ ks, m₁ p.1 = m₂ p.1) :
    WireSlotBag env ctx bridge L γt slotRes₁ U ks m₁ ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes₂ U ks m₂ := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes₁ p ks m₁).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes₂ p ks m₂).symm
    have hse : SlotResEntry env ctx bridge L γt slotRes₁ U p.1 p.2 m₁ =
        SlotResEntry env ctx bridge L γt slotRes₂ U p.1 p.2 m₂ := by
      unfold SlotResEntry; rw [SlotValMap.getTyped?_congr (hm p (.head _))]
      simp only [dsr_loanMutSlotPayload_congr_slotRes (hsr p (.head _))]
    exact BI.sep_congr (hse ▸ .rfl) (ih (fun q hq => hsr q (.tail _ hq)) (fun q hq => hm q (.tail _ hq)))

private theorem dsr_absInKeys_loan_or_proj :
    ∀ {es : List AbsProjEntry} {p : BackSlotKey × SymTy},
      p ∈ es.flatMap absInKeysOfEntry → (∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r) := by
  intro es p hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
  cases e with
  | loanMut ℓ _ => simp only [absInKeysOfEntry, List.mem_singleton] at hpe; subst hpe; exact Or.inl ⟨ℓ, rfl⟩
  | projLoans σ _ _ =>
    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
  | symProj σ _ _ il =>
    cases il <;> simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    · cases hpe
    · rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
  | _ => simp [absInKeysOfEntry] at hpe

private theorem dsr_absOutKeys_loan_or_proj :
    ∀ {es : List AbsProjEntry} {p : BackSlotKey × SymTy},
      p ∈ es.flatMap absOutKeysOfEntry → (∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r) := by
  intro es p hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
  cases e with
  | borrowMut ℓ v =>
    simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
    rcases hpe with ⟨_, _, hpeq⟩; rw [← hpeq]; exact Or.inl ⟨ℓ, rfl⟩
  | projBorrows σ _ _ =>
    simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
  | symProj σ _ _ il =>
    cases il <;> simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    · rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    · cases hpe
  | _ => simp [absOutKeysOfEntry] at hpe

private theorem dsr_toAbsBackSyncHeld_congr_slotRes_vals {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} (U : LLBC.Loan → Option Nat)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync : SymState) {vals₁ vals₂ : SymValEnv ctx}
    (As : List RegionAbs)
    (hsr_loan : ∀ ℓ, slotRes₁ (.loan ℓ) = slotRes₂ (.loan ℓ))
    (hsr_proj : ∀ σ r, slotRes₁ (.proj σ r) = slotRes₂ (.proj σ r))
    (hvals : vals₁ = vals₂) :
    ∀ v : SymVal,
      ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync vals₁ As v =
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₂ U sglob Ω_sync vals₂ As v := by
  subst hvals
  have hlist : ∀ gs : List SymVal,
      (∀ g ∈ gs, ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync vals₁ As g =
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₂ U sglob Ω_sync vals₁ As g) →
      ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync vals₁ As gs =
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₂ U sglob Ω_sync vals₁ As gs := by
    intro gs hgs; induction gs with
    | nil => rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
    | cons g gs ih =>
      rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]; dsimp only
      rw [hgs g (.head _), ih fun z hz => hgs z (.tail _ hz)]
  intro v; induction v using SymVal.ind with
  | box inner ih => rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; exact hlist fs ih
  | borrowMut ℓ inner ih =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]
    cases inner with
    | loanMut ℓ_in ty =>
      simp only [hsr_loan ℓ_in, hsr_loan ℓ]
    | borrowMut ℓ_in inner' =>
      have hpay : ∀ τ a, LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) τ a =
          LoanMutSlotPayload env ctx bridge L γt slotRes₂ U (.loan ℓ) τ a := fun τ a =>
        dsr_loanMutSlotPayload_congr_slotRes (hsr_loan ℓ)
      dsimp only; simp only [hpay]; rw [ih]
    | _ =>
      have hpay : ∀ τ a, LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) τ a =
          LoanMutSlotPayload env ctx bridge L γt slotRes₂ U (.loan ℓ) τ a := fun τ a =>
        dsr_loanMutSlotPayload_congr_slotRes (hsr_loan ℓ)
      dsimp only; simp only [hpay]
  | symB σ ty =>
    rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]; dsimp only
    congr 1; funext a; congr 1; congr 1; funext _ r
    cases hgb : ty.giveBackSlotTy? [r] with
    | none => rfl
    | some ty_r =>
      dsimp only
      cases hex : extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
      | none => rfl
      | some a_r => simp only [hsr_proj σ r]
  | _ => rw [ToAbsBackSyncHeld.eq_def, ToAbsBackSyncHeld.eq_def]

private theorem dsr_ownAbsDagNoEdge_mintFreshLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx ectx' : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {Ω_mid : SymState} (hwf_c : EdgeResCtxWF Ω_mid ectx) (hwf_c' : EdgeResCtxWF Ω_mid ectx')
    (hwf_e : HandoffEdgesWF Ω_mid edges)
    (hsr_loan : ∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ))
    (hsr_proj : ∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r))
    {B : RegionAbs} (hfresh : Ω_mid.AbsIdFresh B.id) (hpar : B.parents = [])
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B
        (List.replicate B.entries.length .none) ⊢@{IProp GF}
      OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx'
        (env_exec.mintFreshLoan liveLoans ℓ_fresh) edges B (List.replicate B.entries.length .none) := by
  have hclr := hwf_c.fresh_isClearedAt B.id hfresh
  have hclr' := hwf_c'.fresh_isClearedAt B.id hfresh
  have hexIn := dsr_edgesExtraIn_nil_of_fresh hwf_e hfresh
  have hexOut := dsr_edgesExtraOut_nil_of_fresh hwf_e hfresh
  unfold OwnAbsDagNoEdge
  iintro ⟨%held, Hheld, %hlen, Hwand⟩
  iexists held; isplitl [Hheld]; · iexact Hheld
  isplitr; · ipureintro; exact hlen
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp
  have hin_eq : ∀ (m₁ m₂ : SlotValMap ctx), (∀ p ∈ B.entries.flatMap absInKeysOfEntry, m₁ p.1 = m₂ p.1) →
      InterpAbsInEntries env ctx bridge L γt slotRes' U m₁ B.entries ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m₂ B.entries := fun m₁ m₂ hm =>
    (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes' m₁ B.entries).trans
      ((dsr_wireSlotBag_congr_slotRes_map (fun p hp =>
        (dsr_absInKeys_loan_or_proj hp).elim (fun ⟨ℓ, he⟩ => he ▸ hsr_loan ℓ)
          (fun ⟨σ, r, he⟩ => he ▸ hsr_proj σ r)) hm).trans
      (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m₂ B.entries).symm)
  have hout_eq : ∀ (m₁ m₂ : SlotValMap ctx), (∀ p ∈ B.entries.flatMap absOutKeysOfEntry, m₁ p.1 = m₂ p.1) →
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m₁ B.entries (List.replicate B.entries.length .none) ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes' U m₂ B.entries (List.replicate B.entries.length .none) := fun m₁ m₂ hm =>
    (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m₁ B.entries _ hlen).trans
      ((dsr_wireSlotBag_congr_slotRes_map (fun p hp =>
        (dsr_absOutKeys_loan_or_proj hp).elim (fun ⟨ℓ, he⟩ => he ▸ (hsr_loan ℓ).symm)
          (fun ⟨σ, r, he⟩ => he ▸ (hsr_proj σ r).symm)) hm).trans
      (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes' m₂ B.entries _ hlen).symm)
  by_cases hcol :
      ((env_exec.innerOrigin ℓ_fresh != ℓ_fresh) = false ∧
       env_exec.usedOrigins.contains ℓ_fresh = false ∧
       (liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_fresh)) = false)
  · have hm : env_exec.mintFreshLoan liveLoans ℓ_fresh = { env_exec with usedOrigins := ℓ_fresh :: env_exec.usedOrigins } := by
      dsimp only [SymExecEnv.mintFreshLoan]
      rw [hcol.1, hcol.2.1, hcol.2.2]; rfl
    irevert Hwp; rw [hm]; dsimp only; iintro Hwp
    ihave Hin₀ := (hin_eq m_in m_in fun _ _ => rfl).1 $$ Hin
    imod Hwand $$ %m_in %TermPost %Ψ Hh Hpool Hin₀ [Hwin] [Hpar] [HexIn] Hwp with
      ⟨%m_out, %⟨hdom, hnoEdge, hexact⟩, Hpool', Hout, _, _, _, Hψ⟩
    · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hclr, WireSlotBag_nil]; itrivial
    · rw [hpar]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · rw [hexIn]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    imodintro; iexists m_out
    have hdom' : OutputKeyDom B (ectx'.outWiresOf B.id) (ectx'.retiredWires B.id) m_out :=
      OutputKeyDom_mono rfl (fun k hk => by
        rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr, hclr.2.2.2.2.2] at hk
        rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', hclr'.2.2.2.2.2]; exact hk) hdom
    isplitr; · ipureintro; exact ⟨hdom', hnoEdge, hexact⟩
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hout]; · iapply (hout_eq m_out m_out fun _ _ => rfl).1; iexact Hout
    isplitl []; · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', WireSlotBag_nil]; itrivial
    isplitl []; · rw [hclr'.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hψ
  · let o_new := 1 + (ℓ_fresh :: (liveLoans ++ liveLoans.map env_exec.innerOrigin ++ env_exec.usedOrigins)).foldl max 0
    let swM := SlotValMap.swapLoanInnerAndOuterPipeOnly (ctx := ctx) ℓ_fresh o_new
    have hswM_pres : ∀ {m : SlotValMap ctx} {p : BackSlotKey × SymTy},
        ((∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r)) → swM m p.1 = m p.1 := by
      intro m p hp; rcases hp with ⟨ℓ, h⟩ | ⟨σ, r, h⟩ <;> rw [h] <;> rfl
    have hm : (env_exec.mintFreshLoan liveLoans ℓ_fresh).backs B.id m_in =
        (do let m' ← env_exec.backs B.id (swM m_in); Pure.pure (swM m')) := by
      dsimp only [SymExecEnv.mintFreshLoan]
      cases h1 : (env_exec.innerOrigin ℓ_fresh != ℓ_fresh) <;>
        cases h2 : env_exec.usedOrigins.contains ℓ_fresh <;>
        cases h3 : liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_fresh)
      · exact absurd ⟨h1, h2, h3⟩ hcol
      all_goals rfl
    irevert Hwp; rw [hm, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
    ihave Hin₀ := (hin_eq m_in (swM m_in) fun p hp => (hswM_pres (dsr_absInKeys_loan_or_proj hp)).symm).1 $$ Hin
    imod Hwand $$ %(swM m_in) %TermPost %(fun m' => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (Pure.pure (swM m')) Ψ)
        Hh Hpool Hin₀ [] [] [] [Hwp] with
      ⟨%m_out', %⟨hdom, hnoEdge, hexact⟩, Hpool', Hout, _, _, _, Hwp_pure⟩
    · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hclr, WireSlotBag_nil]; itrivial
    · rw [hpar]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · rw [hexIn]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hwp
    irevert Hwp_pure; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_pure; imod Hwp_pure with Hψ
    imodintro; iexists swM m_out'
    have hdom' : OutputKeyDom B (ectx'.outWiresOf B.id) (ectx'.retiredWires B.id) (swM m_out') := by
      rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', hclr'.2.2.2.2.2]
      rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr, hclr.2.2.2.2.2] at hdom
      refine ⟨fun p c k hs => hdom.1 p c k (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs),
        fun k hk hs => ?_⟩
      rcases k with ℓ | ⟨σ, r⟩ | ⟨o, r⟩ | ⟨o, r⟩ | ⟨p, c, i⟩
      · exact hdom.2 (.loan ℓ) hk (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs)
      · exact hdom.2 (.proj σ r) hk (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs)
      · have hk' := hdom.2 (.loanInner (if o == ℓ_fresh then o_new else if o == o_new then ℓ_fresh else o) r)
          (fun _ _ _ h => by cases h) (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly, BackSlotKey.swapLoanInnerAndOuterPipeOnly] using hs)
        simp only [List.append_nil, List.mem_map] at hk'; rcases hk' with ⟨q, hq, hqe⟩
        exfalso; rcases dsr_absOutKeys_loan_or_proj hq with ⟨_, he⟩ | ⟨_, _, he⟩ <;> rw [hqe] at he <;> cases he
      · have hk' := hdom.2 (.outerToPipe (if o == ℓ_fresh then o_new else if o == o_new then ℓ_fresh else o) r)
          (fun _ _ _ h => by cases h) (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly, BackSlotKey.swapLoanInnerAndOuterPipeOnly] using hs)
        simp only [List.append_nil, List.mem_map] at hk'; rcases hk' with ⟨q, hq, hqe⟩
        exfalso; rcases dsr_absOutKeys_loan_or_proj hq with ⟨_, he⟩ | ⟨_, _, he⟩ <;> rw [hqe] at he <;> cases he
      · exact absurd rfl (hk p c i)
    have hnoEdge' : ∀ p c k, (swM m_out' (.edge p c k)).isSome = true → False := fun p c k hs =>
      hnoEdge p c k (by simpa [swM, SlotValMap.swapLoanInnerAndOuterPipeOnly] using hs)
    have hexact' : ∀ p ∈ absOutKeys B, ∀ τ' a', swM m_out' p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy :=
      fun p hp τ' a' hm' => by
        rw [hswM_pres (dsr_absOutKeys_loan_or_proj hp)] at hm'
        exact hexact p hp τ' a' hm'
    isplitr; · ipureintro; exact ⟨hdom', hnoEdge', hexact'⟩
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hout]; · iapply (hout_eq m_out' (swM m_out') fun p hp => (hswM_pres (dsr_absOutKeys_loan_or_proj hp)).symm).1; iexact Hout
    isplitl []; · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr', WireSlotBag_nil]; itrivial
    isplitl []; · rw [hclr'.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hψ

private theorem dsr_interpAbsDag_mintFreshLoan_entries {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hcoh : ProjSlotTyCoherent Ω) (hmut : MutLoanSlotTyCoherent env L U Ω)
    (hsr : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans))
    (hio : ∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hwire_u : ∀ A ∈ Ω.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins)
    (hret_u : ∀ A ∈ Ω.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    ([∗list] B ∈ Ω.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
        ⌜let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
         EdgeResCtxWF Ω ectx' ∧ SlotResEraseCoherent ctx slotRes' L U (· ∈ Ω.allLoans) ∧
         (∀ ℓ ∈ Ω.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
         (∀ A ∈ Ω.abs, ∀ o r τ,
           (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins) ∧
         (∀ A ∈ Ω.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r,
           (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins) ∧
         (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
         (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
         Function.Injective sw ∧
         (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
         (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
           ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
           ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
           ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
         ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
        ([∗list] B ∈ Ω.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx'
          (env_exec.mintFreshLoan liveLoans ℓ_fresh) edges B (F_abs B.id)) := by
  let env_bg : SymExecEnv ctx :=
    { env_exec with backs := fun id => if Ω.abs.any (fun B => B.id == id) then env_exec.backs id else fun _ => pure (SlotValMap.empty ctx) }
  have hbg_abs : ∀ B ∈ Ω.abs, env_bg.backs B.id = env_exec.backs B.id := fun B hB => by
    have ht : (Ω.abs.any fun X => X.id == B.id) = true := List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true _⟩
    dsimp only [env_bg]; simp only [ht, ↓reduceIte]
  have hbg_fr : ∀ aid, Ω.AbsIdFresh aid → env_bg.backs aid = fun _ => pure (SlotValMap.empty ctx) := fun aid ha => by
    have hf : (Ω.abs.any fun B => B.id == aid) = false :=
      List.any_eq_false.mpr fun B hB hc => ha ⟨B, hB, beq_iff_eq.mp hc⟩
    dsimp only [env_bg]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hm_eq : ∀ B ∈ Ω.abs, (env_bg.mintFreshLoan liveLoans ℓ_fresh).backs B.id = (env_exec.mintFreshLoan liveLoans ℓ_fresh).backs B.id := by
    intro B hB
    have hio_bg : env_bg.innerOrigin = env_exec.innerOrigin := rfl
    have huo_bg : env_bg.usedOrigins = env_exec.usedOrigins := rfl
    dsimp only [SymExecEnv.mintFreshLoan]; simp only [hio_bg, huo_bg]
    split
    · exact hbg_abs B hB
    · funext m; simp only [hbg_abs B hB]
  have hm_io : (env_bg.mintFreshLoan liveLoans ℓ_fresh).innerOrigin = (env_exec.mintFreshLoan liveLoans ℓ_fresh).innerOrigin := by
    dsimp only [SymExecEnv.mintFreshLoan, env_bg]; split <;> rfl
  have hm_used : (env_bg.mintFreshLoan liveLoans ℓ_fresh).usedOrigins = (env_exec.mintFreshLoan liveLoans ℓ_fresh).usedOrigins := by
    dsimp only [SymExecEnv.mintFreshLoan, env_bg]; split <;> rfl
  have Hdag_sub :
      ([∗list] B ∈ Ω.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_bg := by
    iintro Hlist
    unfold InterpAbsDag; isplitr; · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hbg_fr, hio, hwire_u, hret_u⟩
    iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (hbg_abs B hB).symm); iexact Hlist
  iintro Hlist
  ihave Hdag_bg := Hdag_sub $$ Hlist
  icases InterpAbsDag_mintFreshLoan liveLoans ℓ_fresh $$ Hdag_bg with
    ⟨%slotRes', %ectx', %⟨hsr_l, hsr_p, hsr_e, henv_m, _, ⟨sw, hinj_sw, hio_sw, _, hect_eq⟩, hedg_eq, _, hsp_inv⟩, Hdag'⟩
  irevert Hdag'; unfold InterpAbsDag; iintro ⟨%⟨hwf_c', _, _, _, _, hsr', _, hio', hwire_u', hret_u'⟩, Hlist'⟩
  iexists slotRes', ectx', sw
  isplitr
  · ipureintro; dsimp only; rw [← hm_io, ← hm_used]
    exact ⟨hwf_c', hsr', hio', hwire_u', hret_u', hsr_l, hsr_p, hsr_e, henv_m.2.2.1, hinj_sw, hio_sw, hect_eq, hedg_eq, hsp_inv⟩
  · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (hm_eq B hB)); iexact Hlist'

private theorem dsr_mintFreshLoan_innerOrigin_used {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx) (liveLoans : List LLBC.Loan)
    (ℓ_fresh : LLBC.Loan) {x : LLBC.Loan} (hx : env.innerOrigin x ∈ env.usedOrigins) :
    (env.mintFreshLoan liveLoans ℓ_fresh).innerOrigin x ∈ (env.mintFreshLoan liveLoans ℓ_fresh).usedOrigins := by
  dsimp only [SymExecEnv.mintFreshLoan]
  split
  · exact .tail _ hx
  · dsimp only
    by_cases hx1 : x = ℓ_fresh
    · subst hx1; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
    · simp only [beq_false_of_ne hx1, Bool.false_eq_true, ↓reduceIte]
      by_cases hx2 : env.innerOrigin x = ℓ_fresh
      · simp only [beq_iff_eq.mpr hx2, ↓reduceIte]; exact .tail _ (.head _)
      · simp only [beq_false_of_ne hx2, Bool.false_eq_true, ↓reduceIte]; exact .tail _ (.tail _ hx)

mutual
  private theorem dsr_toAbsBackSync_step_core {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat)
      (edges : List (HandoffEdge ctx GF)) (F_abs : AbsId → List AbsEntryFrac)
      (opaqueAdts : List TypeDeclId) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync Ω_mid : SymState) (hEnv : HiEnvEraseCoherent env ctx bridge)
      (hwf_e : HandoffEdgesWF Ω_mid edges) (hcoh_mid : ProjSlotTyCoherent Ω_mid)
      (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid) (TermPost : TerminationInfo → IProp GF) :
      ∀ {forbiddenIds : List AbsId} {v : SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (slotRes : SlotResMap ctx GF) (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx)
        (_hsync : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh forbiddenIds v As xf)
        (As_pre : List RegionAbs) (Ψ : SymExecEnv ctx → IProp GF),
        EdgeResCtxWF Ω_mid ectx →
        SlotResEraseCoherent ctx slotRes L U (· ∈ Ω_mid.allLoans) →
        (∀ ℓ ∈ Ω_mid.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins) →
        (As.map RegionAbs.id).Nodup →
        (∀ A ∈ As, A.id ∉ forbiddenIds ∧ Ω_mid.AbsIdFresh A.id) →
        (∀ B ∈ As_pre, B.id ∈ forbiddenIds ∧ Ω_mid.AbsIdFresh B.id ∧ B.parents = []) →
        (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) →
        (∀ B ∈ As_pre, ∀ ℓ ∈ loansInAbs B, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        NaPool γt (↑unsyncN) -∗
        ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) -∗
        ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (List.replicate B.entries.length .none)) -∗
        ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As v -∗
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
        |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
          ⌜env'.vals = env_exec.vals ∧
            (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
            EdgeResCtxWF Ω_mid ectx' ∧
            SlotResEraseCoherent ctx slotRes' L U (· ∈ Ω_mid.allLoans) ∧
            (∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins) ∧
            Function.Injective sw ∧
            (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
            (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
            (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
            (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
            ((∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
              ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)) ∧
            (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → aid ∉ As.map RegionAbs.id →
              env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) ∧
            (∀ x, env_exec.innerOrigin x ∈ env_exec.usedOrigins → env'.innerOrigin x ∈ env'.usedOrigins) ∧
            (∀ B ∈ As_pre ++ As, ∀ ℓ ∈ loansInAbs B, env'.innerOrigin ℓ ∈ env'.usedOrigins)⌝ ∗
          NaPool γt (↑unsyncN) ∗
          ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) ∗
          ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (List.replicate B.entries.length .none)) ∗
          ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A (List.replicate A.entries.length .none)) ∗
          Ψ env'
    | _, _, _, _, slotRes, ectx, env_exec, .empty _ _, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, _, _, hfr, hloans_pre, _ => by
      iintro Hpool Hdag Hpre _ Hwp
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      imodintro; iexists env_exec, slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun _ => by simp, rfl, .rfl⟩,
        (fun aid ha hf _ => hfr aid ha hf), (fun _ hx => hx), fun B hB ℓ hℓ => by
          rcases List.mem_append.mp hB with h1 | h2; exact hloans_pre B h1 ℓ hℓ; cases h2⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]; · iexact Hdag
      isplitl [Hpre]; · iexact Hpre
      isplitl []; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .borrowFake _ _, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, _, _, hfr, hloans_pre, _ => by
      iintro Hpool Hdag Hpre _ Hwp
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      imodintro; iexists env_exec, slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun _ => by simp, rfl, .rfl⟩,
        (fun aid ha hf _ => hfr aid ha hf), (fun _ hx => hx), fun B hB ℓ hℓ => by
          rcases List.mem_append.mp hB with h1 | h2; exact hloans_pre B h1 ℓ hℓ; cases h2⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]; · iexact Hdag
      isplitl [Hpre]; · iexact Hpre
      isplitl []; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .box hinner, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, hnd, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro Hheld
      ihave Hres := dsr_toAbsBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid TermPost slotRes ectx env_exec hinner As_pre Ψ
        hwf_c hsr_mid hio hwire_u hret_u hnd hfresh hpre_wf hfr hloans_pre hloans_As $$ Hpool Hdag Hpre Hheld Hwp
      iexact Hres
    | _, _, _, _, slotRes, ectx, env_exec, .container hfs hlist, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, hnd, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre Hheld Hwp
      ihave Hlist_held := dsr_toAbsBackSyncHeld_list_unfold opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals _ hfs $$ Hheld
      ihave Hres := dsr_toAbsListBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid TermPost slotRes ectx env_exec hlist As_pre Ψ
        hwf_c hsr_mid hio hwire_u hret_u hnd hfresh hpre_wf hfr hloans_pre hloans_As $$ Hpool Hdag Hpre Hlist_held Hwp
      iexact Hres
    | _, _, _, _, slotRes, ectx, env_exec, .sharedBorrow _ aid regions ℓ ty, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre _ Hwp
      imod dsr_toAbs_emptyEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges Ω_mid hwf_c hwf_e TermPost env_exec aid regions (.borrowShr ℓ ty) Ψ (hfresh _ (.head _)) rfl hfr hio $$ Hpool Hwp with
        ⟨%env', %⟨hv, hio_eq, hus, hio', hbacks, hforb, hfr'⟩, Hpool', HAs, Hψ⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨hv, hus, hwf_c, hsr_mid, hio',
        (fun A hA o r τ hm => hus _ (hwire_u A hA o r τ hm)),
        (fun A hA k hk o r hko => hus _ (hret_u A hA k hk o r hko)),
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        (fun x _ _ => hio_eq ▸ rfl), ⟨fun _ => by simp, rfl, .rfl⟩, hfr',
        (fun x hx => by rw [hio_eq]; exact hus _ hx),
        fun B hB ℓ₀ hℓ₀ => by
          rw [hio_eq]; rcases List.mem_append.mp hB with h1 | h2
          · exact hus _ (hloans_pre B h1 ℓ₀ hℓ₀)
          · exact hus _ (hloans_As B h2 ℓ₀ hℓ₀)⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdag]; · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (hbacks B hB).symm); iexact Hdag
      isplitl [Hpre]; · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env')
        (hforb B.id (by simp; exact fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)) (hpre_wf B hB).1).symm); iexact Hpre
      iframe HAs Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .sharedLoan _ aid regions ℓ snap, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre _ Hwp
      imod dsr_toAbs_emptyEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges Ω_mid hwf_c hwf_e TermPost env_exec aid regions (.loanShr ℓ snap) Ψ (hfresh _ (.head _)) (by simp [absOutKeysOfEntry]) hfr hio $$ Hpool Hwp with
        ⟨%env', %⟨hv, hio_eq, hus, hio', hbacks, hforb, hfr'⟩, Hpool', HAs, Hψ⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨hv, hus, hwf_c, hsr_mid, hio',
        (fun A hA o r τ hm => hus _ (hwire_u A hA o r τ hm)),
        (fun A hA k hk o r hko => hus _ (hret_u A hA k hk o r hko)),
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        (fun x _ _ => hio_eq ▸ rfl), ⟨fun _ => by simp, rfl, .rfl⟩, hfr',
        (fun x hx => by rw [hio_eq]; exact hus _ hx),
        fun B hB ℓ₀ hℓ₀ => by
          rw [hio_eq]; rcases List.mem_append.mp hB with h1 | h2
          · exact hus _ (hloans_pre B h1 ℓ₀ hℓ₀)
          · exact hus _ (hloans_As B h2 ℓ₀ hℓ₀)⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdag]; · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (hbacks B hB).symm); iexact Hdag
      isplitl [Hpre]; · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env')
        (hforb B.id (by simp; exact fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)) (hpre_wf B hB).1).symm); iexact Hpre
      iframe HAs Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .mutLoan _ aid regions ℓ ty, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      iintro Hpool Hdag Hpre _ Hwp
      imod dsr_toAbs_emptyEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges Ω_mid hwf_c hwf_e TermPost env_exec aid regions (.loanMut ℓ ty) Ψ (hfresh _ (.head _)) rfl hfr hio $$ Hpool Hwp with
        ⟨%env', %⟨hv, hio_eq, hus, hio', hbacks, hforb, hfr'⟩, Hpool', HAs, Hψ⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨hv, hus, hwf_c, hsr_mid, hio',
        (fun A hA o r τ hm => hus _ (hwire_u A hA o r τ hm)),
        (fun A hA k hk o r hko => hus _ (hret_u A hA k hk o r hko)),
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        (fun x _ _ => hio_eq ▸ rfl), ⟨fun _ => by simp, rfl, .rfl⟩, hfr',
        (fun x hx => by rw [hio_eq]; exact hus _ hx),
        fun B hB ℓ₀ hℓ₀ => by
          rw [hio_eq]; rcases List.mem_append.mp hB with h1 | h2
          · exact hus _ (hloans_pre B h1 ℓ₀ hℓ₀)
          · exact hus _ (hloans_As B h2 ℓ₀ hℓ₀)⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdag]; · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (hbacks B hB).symm); iexact Hdag
      isplitl [Hpre]; · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env')
        (hforb B.id (by simp; exact fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)) (hpre_wf B hB).1).symm); iexact Hpre
      iframe HAs Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .mutBorrowPlain _ aid regions ℓ v ty valOf hplain hval hev, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      obtain ⟨a, heval⟩ := hev
      have hval_eq : valOf env_exec = some a := (hval env_exec a).mpr heval
      have hclr := hwf_c.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := dsr_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      let env' := env_exec.insertBack aid fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
      have hnot_lm_bm : (∀ ℓ' w, v ≠ .loanMut ℓ' w) ∧ (∀ ℓ' w, v ≠ .borrowMut ℓ' w) :=
        ⟨fun ℓ' w he => by subst he; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hplain,
         fun ℓ' w he => by subst he; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hplain⟩
      have h_held_eq : ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] (.borrowMut ℓ v) =
          iprop(∀ (ty' : SymTy) (a' : ctx.carrier ty'),
            ⌜AbsProjEntry.borrowMut ℓ (.ignored ty') ∈ ([{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] : List RegionAbs).flatMap RegionAbs.entries ∧
              EvalSymVal krate opaqueAdts ctx sglob Ω_sync env_exec.vals v ty' a'⌝ -∗
            ⌜SlotCarrierBridgeRel env ctx bridge ty' a'⌝ ∗ LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty' a') := by
        cases v with
        | loanMut _ _ => exact absurd rfl (hnot_lm_bm.1 _ _)
        | borrowMut _ _ => exact absurd rfl (hnot_lm_bm.2 _ _)
        | _ => rfl
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hwp; dsimp only; rw [hval_eq]; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      irevert Hheld; rw [h_held_eq]; iintro Hheld
      ihave Hspec := Hheld $$ %ty %a
      have hev_p : ⊢@{IProp GF}
          ⌜AbsProjEntry.borrowMut ℓ (.ignored ty) ∈ ([{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] : List RegionAbs).flatMap RegionAbs.entries ∧
            EvalSymVal krate opaqueAdts ctx sglob Ω_sync env_exec.vals v ty a⌝ := by
        ipureintro; exact ⟨by simp, heval⟩
      ihave Hev := hev_p
      icases Hspec $$ Hev with ⟨%hrel, Hpay⟩
      imodintro; iexists env', slotRes, ectx, id
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
          fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun _ => by simp, rfl, .rfl⟩, ?_, (fun _ hx => hx), ?_⟩
        · intro id ha hf hm; have hne : id ≠ aid := fun he => hm (he ▸ .head _)
          simp [env', SymExecEnv.insertBack, hne, hfr id ha hf]
        · intro B hB ℓ₀ hℓ₀
          rcases List.mem_append.mp hB with h1 | h2
          · exact hloans_pre B h1 ℓ₀ hℓ₀
          · exact hloans_As B h2 ℓ₀ hℓ₀
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          simp [env', SymExecEnv.insertBack, hne])); iexact Hdag
      isplitl [Hpre]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          simp [env', SymExecEnv.insertBack, hne])); iexact Hpre
      isplitl [Hpay]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        dsimp only [List.length_cons, List.length_nil, List.replicate]
        iapply (OwnAbsDagNoEdge_of_const_loan (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env' edges
          { id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] } [.none] ℓ ty a rfl
          (by simp [absOutKeys, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?])
          (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) hclr.1 hexOut (by simp [env', SymExecEnv.insertBack]))
        · ipureintro; exact hrel
        · iexact Hpay
      · iexact Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .mutBorrowLoan _ aid regions ℓ ℓ_in ty, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      let env₁ :=
        if ty.hasBorrows then
          if Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) then env_exec.aliasInnerLoan ℓ_in ℓ
          else env_exec.mintFreshLoan (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in
        else env_exec
      let env' := env₁.insertBack aid fun m_in =>
        match m_in.getTyped? (.loan ℓ_in) ty with
        | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
        | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"
      let A_mbl : RegionAbs := { id := aid, regions, entries := [.borrowMut ℓ (.ignored ty), .loanMut ℓ_in ty] }
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro ⟨%hL_eq, Hsr_trans⟩
      irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      have hstep : ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) -∗
          ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (List.replicate B.entries.length .none)) -∗
          ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
            ⌜env₁.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env₁.usedOrigins) ∧
              EdgeResCtxWF Ω_mid ectx' ∧ SlotResEraseCoherent ctx slotRes' L U (· ∈ Ω_mid.allLoans) ∧
              (∀ ℓ₀ ∈ Ω_mid.allLoans, env₁.innerOrigin ℓ₀ ∈ env₁.usedOrigins) ∧
              (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env₁.usedOrigins) ∧
              (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₁.usedOrigins) ∧
              Function.Injective sw ∧ (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) ∧
              (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
              (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ [A_mbl], x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env₁.innerOrigin x) ∧
              ((∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
                ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
                ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
                ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
                ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)) ∧
              (∀ id, Ω_mid.AbsIdFresh id → id ∉ forbiddenIds → env₁.backs id = fun _ => pure (SlotValMap.empty ctx)) ∧
              (∀ x, env_exec.innerOrigin x ∈ env_exec.usedOrigins → env₁.innerOrigin x ∈ env₁.usedOrigins) ∧
              (∀ B ∈ As_pre ++ [A_mbl], ∀ ℓ₀ ∈ loansInAbs B, env₁.innerOrigin ℓ₀ ∈ env₁.usedOrigins)⌝ ∗
            ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₁ edges B (F_abs B.id)) ∗
            ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₁ edges B (List.replicate B.entries.length .none)) := by
        iintro Hdag_s Hpre_s
        cases htb : ty.hasBorrows
        · have heq1 : env₁ = env_exec := by simp [env₁, htb]
          rw [heq1]; iexists slotRes, ectx, id
          isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
            fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun _ => by simp, rfl, .rfl⟩, hfr,
            (fun _ hx => hx), fun B hB ℓ₀ hℓ₀ => by
              rcases List.mem_append.mp hB with h1 | h2
              · exact hloans_pre B h1 ℓ₀ hℓ₀
              · exact hloans_As B h2 ℓ₀ hℓ₀⟩
          iframe Hdag_s Hpre_s
        · by_cases hany : Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) = true
          · have heq1 : env₁ = env_exec.aliasInnerLoan ℓ_in ℓ := by simp [env₁, htb, hany]
            rw [heq1]; iexists slotRes, ectx, id
            isplitr
            · ipureintro; refine ⟨rfl, (fun _ h => List.mem_cons_of_mem _ h), hwf_c, hsr_mid,
                (fun ℓ₀ hℓ₀ => by
                  dsimp only [SymExecEnv.aliasInnerLoan]
                  by_cases he : ℓ₀ = ℓ_in
                  · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
                  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact .tail _ (hio ℓ₀ hℓ₀)),
                (fun A hA o r τ hm => .tail _ (hwire_u A hA o r τ hm)),
                (fun A hA k hk o r hko => .tail _ (hret_u A hA k hk o r hko)),
                fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ⟨fun _ => by simp, rfl, .rfl⟩, hfr, ?_, ?_⟩
              · intro x hx hnl
                have hne : x ≠ ℓ_in := fun he => by subst he; exact hnl A_mbl (.head _) (by simp [A_mbl, loansInAbs, loansInAbsEntry])
                simp [SymExecEnv.aliasInnerLoan, hne]
              · intro x hx
                dsimp only [SymExecEnv.aliasInnerLoan]
                by_cases he : x = ℓ_in
                · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
                · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact .tail _ hx
              · intro B hB ℓ₀ hℓ₀
                dsimp only [SymExecEnv.aliasInnerLoan]
                by_cases he : ℓ₀ = ℓ_in
                · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
                · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
                  refine .tail _ ?_
                  rcases List.mem_append.mp hB with h1 | h2
                  · exact hloans_pre B h1 ℓ₀ hℓ₀
                  · exact hloans_As B h2 ℓ₀ hℓ₀
            isplitl [Hdag_s]
            · iapply (dsr_bigSepL_mono_mem fun _ _ => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env_exec.aliasInnerLoan ℓ_in ℓ) (ectx := ectx) rfl); iexact Hdag_s
            · iapply (dsr_bigSepL_mono_mem fun _ _ => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env_exec.aliasInnerLoan ℓ_in ℓ) rfl); iexact Hpre_s
          · have hany_f : Ω_sync.abs.any (fun A => A.containsLoanMut ℓ) = false := Bool.eq_false_iff.mpr hany
            have heq1 : env₁ = env_exec.mintFreshLoan (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in := by
              simp [env₁, htb, hany_f]
            rw [heq1]
            icases dsr_interpAbsDag_mintFreshLoan_entries hwf_c hwf_e hEnv hcoh_mid hmut_mid hsr_mid hio hwire_u hret_u
                (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in $$ Hdag_s with
              ⟨%slotRes', %ectx', %sw, %⟨hwf_c', hsr', hio', hwu', hru', hsl, hsp, hse, hus', hinj', hsw_io, hect', hedg', hsp'⟩, Hdag₁⟩
            iexists slotRes', ectx', sw
            isplitr
            · ipureintro; refine ⟨(by dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl), hus', hwf_c', hsr', hio', hwu', hru',
                hinj', hsl, hsp, hse, (fun x hx hnl => hsw_io x hx fun he => by subst he; exact hnl A_mbl (.head _) (by simp [A_mbl, loansInAbs, loansInAbsEntry])),
                ⟨hect', hedg', hsp'⟩, (fun id ha hf => ?_), (fun _ hx => dsr_mintFreshLoan_innerOrigin_used env_exec (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in hx), fun B hB ℓ₀ hℓ₀ => ?_⟩
              · dsimp only [SymExecEnv.mintFreshLoan]
                split
                · exact hfr id ha hf
                · funext m; simp only [hfr id ha hf, pure_bind]; congr 1; funext k; cases k <;> rfl
              · exact dsr_mintFreshLoan_innerOrigin_used env_exec (Ω_sync.allLoans.filter (· != ℓ_in)) ℓ_in (by
                  rcases List.mem_append.mp hB with h1 | h2
                  · exact hloans_pre B h1 ℓ₀ hℓ₀
                  · exact hloans_As B h2 ℓ₀ hℓ₀)
            isplitl [Hdag₁]; · iexact Hdag₁
            · iapply (dsr_bigSepL_mono_mem fun B hB =>
                dsr_ownAbsDagNoEdge_mintFreshLoan hwf_c hwf_c' hwf_e hsl hsp (hpre_wf B hB).2.1 (hpre_wf B hB).2.2 _ ℓ_in)
              iexact Hpre_s
      icases hstep $$ Hdag Hpre with ⟨%slotRes', %ectx', %sw,
        %⟨hv₁, hus₁, hwf_c', hsr_mid', hio₁, hwu₁, hru₁, hinj_sw, hsl, hsp, hse, hsw_io, hect', hfr₁, hio_m₁, hloans₁⟩, Hdag₁, Hpre₁⟩
      have hclr := hwf_c'.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := dsr_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      imodintro; iexists env', slotRes', ectx', sw
      isplitr
      · ipureintro; refine ⟨by simpa [env', SymExecEnv.insertBack] using hv₁, hus₁, hwf_c', hsr_mid', hio₁, hwu₁, hru₁,
          hinj_sw, hsl, hsp, hse, hsw_io, hect', ?_, hio_m₁, hloans₁⟩
        intro id ha hf hm; have hne : id ≠ aid := fun he => hm (he ▸ .head _)
        simp [env', SymExecEnv.insertBack, hne, hfr₁ id ha hf]
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag₁]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          simp [env', SymExecEnv.insertBack, hne])); iexact Hdag₁
      isplitl [Hpre₁]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          simp [env', SymExecEnv.insertBack, hne])); iexact Hpre₁
      isplitl [Hsr_trans]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        dsimp only [List.length_cons, List.length_nil, List.replicate]
        let held_mbl : IProp GF := iprop(∀ a : ctx.carrier ty, ⌜env.resolve? ty = none⌝ -∗
          slotRes' (.loan ℓ_in) ty a -∗ slotRes' (.loan ℓ) ty a)
        unfold OwnAbsDagNoEdge; iexists held_mbl
        isplitl [Hsr_trans]; · simp only [held_mbl, hsl ℓ_in, hsl ℓ]; iexact Hsr_trans
        isplitr; · ipureintro; rfl
        iintro %m_in %TermPost_mbl %Ψ_mbl Hsr_t Hpool_mbl Hin _ _ _ Hwp_mbl
        ihave HinB := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes' m_in A_mbl.entries).1 $$ Hin
        have hinA : A_mbl.entries.flatMap absInKeysOfEntry = [(.loan ℓ_in, ty)] := by
          simp [A_mbl, absInKeysOfEntry]
        irevert HinB; rw [hinA]; iintro HinB
        icases (WireSlotBag_cons env ctx bridge L γt slotRes' (.loan ℓ_in, ty) [] m_in).1 $$ HinB with ⟨Hent, _⟩
        irevert Hent; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay_in⟩
        let m_out : SlotValMap ctx := (SlotValMap.empty ctx).insert (.loan ℓ) ty a
        irevert Hwp_mbl; simp only [env', SymExecEnv.insertBack, beq_self_eq_true, ↓reduceIte, hg]
        rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_mbl; imod Hwp_mbl with Hψ_mbl
        imodintro; iexists m_out
        have houtA : absOutKeys A_mbl = [(.loan ℓ, ty)] := by
          simp [A_mbl, absOutKeys, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
        have hmem : (.loan ℓ : BackSlotKey) ∈ (absOutKeys A_mbl ++ ectx'.outWiresOf A_mbl.id).map Prod.fst ++ ectx'.retiredWires A_mbl.id :=
          List.mem_append_left _ (by rw [houtA]; simp)
        have hdom : OutputKeyDom A_mbl (ectx'.outWiresOf A_mbl.id) (ectx'.retiredWires A_mbl.id) m_out :=
          OutputKeyDom_insert_nonEdge ty a (fun _ _ _ h => by cases h) hmem (OutputKeyDom_empty A_mbl _ _)
        have hedge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False := fun p c k hs => by
          simp [m_out, SlotValMap.insert, SlotValMap.empty] at hs
        have h_er : ∀ p ∈ absOutKeys A_mbl, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := fun p hp _ _ hm => by
          rw [houtA, List.mem_singleton] at hp; subst hp
          dsimp only [m_out, SlotValMap.insert] at hm
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm; cases hm; rfl
        isplitr; · ipureintro; exact ⟨hdom, hedge, h_er⟩
        isplitl [Hpool_mbl]; · iexact Hpool_mbl
        isplitl [Hsr_t Hpay_in]
        · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes' m_out A_mbl.entries [.none, .none] rfl).mpr
          dsimp only [absOutKeys] at houtA; rw [houtA]
          iapply (WireSlotBag_cons env ctx bridge L γt slotRes' (.loan ℓ, ty) [] m_out).mpr
          isplitl [Hsr_t Hpay_in]
          · unfold SlotResEntry; iexists a; isplitr
            · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ (.loan ℓ) ty a, hrel⟩
            · unfold LoanMutSlotPayload; dsimp only; split <;> rename_i hres
              · irevert Hpay_in; rw [hL_eq]; iintro Hpay_in; iexact Hpay_in
              · rw [hL_eq]; icases Hpay_in with ⟨%hg_len, Hsr_in⟩
                isplitr; · ipureintro; exact hg_len
                · iapply Hsr_t; ipureintro; exact hres; iexact Hsr_in
          · rw [WireSlotBag_nil]; itrivial
        isplitl []; · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr, WireSlotBag_nil]; itrivial
        isplitl []; · rw [hclr.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        iexact Hψ_mbl
      · iexact Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .mutBorrowNested _ aid regions ℓ ℓ_in ty_outer ρ_o τ_o hty_outer inner As_in hrelay xf_in
        hnd_in hfr_in hpw_in hmem_in hnot_ell hinner, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      obtain ⟨τ_in, hmem_in', her_in⟩ := hmem_in
      let A_outer : RegionAbs := { id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro ⟨Hpay_outer, Hheld_in⟩
      ihave Hheld_in' := dsr_toAbsBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob
        Ω_sync env_exec.vals (As₁ := As_in) (As₂ := [A_outer])
        (fun e he => by simp only [A_outer, List.flatMap_singleton]; exact List.mem_cons_of_mem _ he)
        (.borrowMut ℓ_in inner) $$ Hheld_in
      irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
      have hfr_rec : ∀ id, Ω_mid.AbsIdFresh id → id ∉ aid :: forbiddenIds →
          env_exec.backs id = fun _ => pure (SlotValMap.empty ctx) :=
        fun id ha hf => hfr id ha fun hm => hf (.tail _ hm)
      have hloans_in : ∀ A ∈ As_in, ∀ ℓ₀ ∈ loansInAbs A, env_exec.innerOrigin ℓ₀ ∈ env_exec.usedOrigins := by
        intro A hA ℓ₀ hℓ₀
        refine hloans_As _ (.head _) ℓ₀ ?_
        rw [mem_loansInAbs_iff] at hℓ₀ ⊢
        simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
        rw [RegionAbs.containsLoan, List.any_eq_true] at hℓ₀
        rcases hℓ₀ with ⟨e, he, hce⟩
        exact Or.inr ⟨e, List.mem_flatMap.mpr ⟨A, hA, he⟩, hce⟩
      imod dsr_toAbsBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid _ slotRes ectx env_exec hinner As_pre _
        hwf_c hsr_mid hio hwire_u hret_u hnd_in
        (fun B hB => ⟨fun hm => by rcases List.mem_cons.mp hm with rfl | hfm; exact (hfr_in B hB).2.1 rfl; exact (hfr_in B hB).1 hfm, (hfr_in B hB).2.2⟩)
        (fun B hB => ⟨.tail _ (hpre_wf B hB).1, (hpre_wf B hB).2⟩)
        hfr_rec hloans_pre hloans_in $$ Hpool Hdag Hpre Hheld_in' Hwp with
        ⟨%env₁, %slotRes₁, %ectx₁, %sw₁,
         %⟨hv1, hus1, hwf_c1, hsr_mid1, hio1, hwu1, hru1, hinj1, hsl1, hsp1, hse1, hsw_io1, hect1, hfr1, hio_m1, hloans1⟩,
         Hpool1, Hdag1, Hpre1, HAs_in, Hwp_cont⟩
      have hclr := hwf_c1.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := dsr_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      let back_outer : LocalBackClosure ctx := fun m_in => do
        let m_out_in ← As_in.foldl (fun accM A => do let m_acc ← accM; let m_a ← env₁.backs A.id (m_acc.union m_in); pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
        match m_out_in.getTyped? (.loan ℓ_in) τ_o with
        | some a =>
          let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
          let a_outer : ctx.carrier ty_outer :=
            ctx.castOfStripPatterns ty_outer (cast (congrArg ctx.carrier hty_outer.symm) a_ref)
          pure (m_out_in.insert (.loan ℓ) ty_outer a_outer)
        | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"
      let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
      let env' := env₂.insertBack aid back_outer
      obtain ⟨hv2, hio2, hus2, hne2, hmem2⟩ := dsr_foldl_removeBack_eq As_in env₁
      irevert Hwp_cont; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_cont; imod Hwp_cont with Hψ
      have hflat_in : ∀ B ∈ As_in, ectx₁.inWiresOf B.id = [] ∧ ectx₁.outWiresOf B.id = [] ∧
          ectx₁.retiredWires B.id = [] ∧ B.parents = [] ∧ ectx₁.consumers B.id = [] ∧
          edgesExtraIn edges B.id = [] ∧ edgesExtraOut edges B.id = [] := fun B hB => by
        have hcb := hwf_c1.fresh_isClearedAt B.id (hfr_in B hB).2.2
        have hparB := dsr_toAbsBackSyncWF_parents_1 hinner B hB
        exact ⟨EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt hcb, EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hcb,
          hcb.2.2.2.2.2, hparB, hcb.1, dsr_edgesExtraIn_nil_of_fresh hwf_e (hfr_in B hB).2.2,
          dsr_edgesExtraOut_nil_of_fresh hwf_e (hfr_in B hB).2.2⟩
      have hpay_fn : ∀ (a : ctx.carrier ty_outer), SlotCarrierBridgeRel env ctx bridge ty_outer a →
          (∀ (ty' : SymTy), ⌜AbsProjEntry.borrowMut ℓ (.ignored ty') ∈ [A_outer].flatMap RegionAbs.entries⌝ -∗
            ∀ (a' : ctx.carrier ty'), ⌜SlotCarrierBridgeRel env ctx bridge ty' a'⌝ -∗
              LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty' a') ⊢@{IProp GF}
            LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) ty_outer a := fun a hrel => by
        iintro Hpay_w
        have hm_p : ⊢@{IProp GF} ⌜AbsProjEntry.borrowMut ℓ (.ignored ty_outer) ∈ [A_outer].flatMap RegionAbs.entries⌝ := by
          ipureintro; simp [A_outer]
        ihave Hm := hm_p
        ihave Hpay_out := Hpay_w $$ %ty_outer Hm %a
        rw [dsr_loanMutSlotPayload_congr_slotRes (hsl1 ℓ)]
        iapply Hpay_out; ipureintro; exact hrel
      let fs_outer : List AbsEntryFrac := .none :: As_in.flatMap (fun B => List.replicate B.entries.length AbsEntryFrac.none)
      have hfs_eq : fs_outer = List.replicate A_outer.entries.length .none := by
        dsimp only [fs_outer, A_outer]; rw [dsr_replicate_flatMap_none]; simp [List.replicate_succ]
      let F_in : AbsId → List AbsEntryFrac := fun id => match As_in.find? (fun B => B.id == id) with
        | some B => List.replicate B.entries.length .none | none => []
      imodintro; iexists env', slotRes₁, ectx₁, sw₁
      isplitr
      · ipureintro; refine ⟨by simpa only [env', env₂, SymExecEnv.insertBack, hv2] using hv1,
          fun o ho => by simpa only [env', env₂, SymExecEnv.insertBack, hus2] using hus1 o ho,
          hwf_c1, hsr_mid1,
          fun ℓ₀ hℓ₀ => by simpa only [env', env₂, SymExecEnv.insertBack, hio2, hus2] using hio1 ℓ₀ hℓ₀,
          fun A hA o r τ hm => by simpa only [env', env₂, SymExecEnv.insertBack, hus2] using hwu1 A hA o r τ hm,
          fun A hA k hk o r hko => by simpa only [env', env₂, SymExecEnv.insertBack, hus2] using hru1 A hA k hk o r hko,
          hinj1, hsl1, hsp1, hse1,
          (fun x hx hnl => by
            have hnl_in : ∀ A ∈ As_in, x ∉ loansInAbs A := fun A hA hmx => hnl A_outer (.head _) (by
              rw [mem_loansInAbs_iff] at hmx ⊢
              simp only [A_outer, RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
              rw [RegionAbs.containsLoan, List.any_eq_true] at hmx
              rcases hmx with ⟨e, he, hce⟩
              exact Or.inr ⟨e, List.mem_flatMap.mpr ⟨A, hA, he⟩, hce⟩)
            simpa only [env', env₂, SymExecEnv.insertBack, hio2] using hsw_io1 x hx hnl_in),
          hect1, ?_, (fun x hx => by simpa only [env', env₂, SymExecEnv.insertBack, hio2, hus2] using hio_m1 x hx),
          fun B hB ℓ₀ hℓ₀ => by
            simpa only [env', env₂, SymExecEnv.insertBack, hio2, hus2] using by
              rcases List.mem_append.mp hB with h1 | h2
              · exact hloans1 B (List.mem_append_left _ h1) ℓ₀ hℓ₀
              · rw [List.mem_singleton.mp h2] at hℓ₀
                exact hio_m1 ℓ₀ (hloans_As _ (.head _) ℓ₀ hℓ₀)⟩
        · have hne_aid_fn : ∀ id, id ∉ [A_outer].map RegionAbs.id → id ≠ aid := fun id hm he => hm (by simp [A_outer, he])
          intro id ha hf hm; have hne_aid := hne_aid_fn id hm
          simp only [env', SymExecEnv.insertBack, beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte]
          by_cases h_in : ∃ B ∈ As_in, id = B.id
          · obtain ⟨B, hB, rfl⟩ := h_in; exact hmem2 B hB
          · rw [hne2 id (fun B hB he => h_in ⟨B, hB, he⟩)]
            exact hfr1 id ha (fun hm0 => by rcases List.mem_cons.mp hm0 with rfl | hf0; exact hne_aid rfl; exact hf hf0)
              (fun hm1 => by rw [List.mem_map] at hm1; rcases hm1 with ⟨B, hB, he⟩; exact h_in ⟨B, hB, he.symm⟩)
      isplitl [Hpool1]; · iexact Hpool1
      isplitl [Hdag1]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne_aid : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          have hne_in : ∀ C ∈ As_in, B.id ≠ C.id := fun C hC he => (hfr_in C hC).2.2 ⟨B, hB, he⟩
          simp only [env', SymExecEnv.insertBack, beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte]
          rw [hne2 B.id hne_in])); iexact Hdag1
      isplitl [Hpre1]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env₁) (env₂ := env') (by
          have hne_aid : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          have hne_in : ∀ C ∈ As_in, B.id ≠ C.id := fun C hC he => (hfr_in C hC).1 (he ▸ (hpre_wf B hB).1)
          simp only [env', SymExecEnv.insertBack, beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte]
          rw [hne2 B.id hne_in])); iexact Hpre1
      isplitl [HAs_in Hpay_outer]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        rw [← hfs_eq]
        have hF_in_eq : ∀ B ∈ As_in, List.replicate B.entries.length AbsEntryFrac.none = F_in B.id := fun B hB => by
          dsimp only [F_in]; rw [dsr_find?_id_of_nodup hnd_in hB]
        have hflat_F : As_in.flatMap (fun A => F_in A.id) =
            As_in.flatMap (fun B => List.replicate B.entries.length AbsEntryFrac.none) := by
          have hgen : ∀ xs : List RegionAbs, (∀ B ∈ xs, B ∈ As_in) →
              xs.flatMap (fun A => F_in A.id) = xs.flatMap (fun B => List.replicate B.entries.length AbsEntryFrac.none) := by
            intro xs hxs; induction xs with
            | nil => rfl
            | cons X xs ih =>
              simp only [List.flatMap_cons, ← hF_in_eq X (hxs X (.head _)), ih fun Y hY => hxs Y (.tail _ hY)]
          exact hgen As_in fun _ h => h
        have hAs_in_sub : ([∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx₁ env₁ edges B
              (List.replicate B.entries.length .none)) ⊢@{IProp GF}
            [∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx₁ env₁ edges B (F_in B.id) :=
          dsr_bigSepL_mono_mem fun B hB => by rw [← hF_in_eq B hB]
        ihave HAs_in' := hAs_in_sub $$ HAs_in
        ihave Hno := OwnAbsDagNoEdge_of_toAbsMutBorrowNested (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ ectx₁
          env₁ env' edges F_in aid regions ℓ ℓ_in ty_outer τ_in ρ_o τ_o hty_outer As_in back_outer _
          (fun B hB => by dsimp only [F_in]; rw [dsr_find?_id_of_nodup hnd_in hB]; simp)
          hflat_in hpw_in hmem_in' her_in hnot_ell hpay_fn rfl (by simp [env', SymExecEnv.insertBack])
          (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) hclr.1 hexOut $$ HAs_in' Hpay_outer
        irevert Hno; rw [hflat_F]; iintro Hno; iexact Hno
      · iexact Hψ
    | _, _, _, _, slotRes, ectx, env_exec, .symB _ aid regions σ ty hdepth hval, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, hfresh, hpre_wf, hfr, hloans_pre, _ => by
      obtain ⟨a, hval_eq⟩ := hval
      have hclr := hwf_c.fresh_isClearedAt aid (hfresh _ (.head _)).2
      have hexOut := dsr_edgesExtraOut_nil_of_fresh hwf_e (hfresh _ (.head _)).2
      let env' := env_exec.insertBack aid fun _ => pure (dsr_toAbsSymBMap σ ty a)
      iintro Hpool Hdag Hpre Hheld Hwp
      irevert Hwp; dsimp only; rw [hval_eq]; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      irevert Hheld; rw [ToAbsBackSyncHeld.eq_def]; dsimp only; iintro ⟨%a', %hval', Hregs⟩
      have ha_eq : a' = a := by rw [hval_eq] at hval'; cases hval'; rfl
      rcases ha_eq.symm with rfl
      imodintro; iexists env', slotRes, ectx, id
      isplitr
      · ipureintro; refine ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
          fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun _ => by simp, rfl, .rfl⟩, ?_, (fun _ hx => hx), ?_⟩
        · intro id ha hf hm; have hne : id ≠ aid := fun he => hm (he ▸ .head _)
          simp [env', SymExecEnv.insertBack, hne, hfr id ha hf]
        · intro B hB ℓ₀ hℓ₀
          rcases List.mem_append.mp hB with h1 | h2
          · exact hloans_pre B h1 ℓ₀ hℓ₀
          · rw [List.mem_singleton.mp h2] at hℓ₀
            rw [mem_loansInAbs_iff, RegionAbs.containsLoan, List.any_eq_true] at hℓ₀
            rcases hℓ₀ with ⟨e, he, hce⟩
            rw [List.mem_map] at he; rcases he with ⟨r, _, rfl⟩
            simp [AbsProjEntry.containsLoan] at hce
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).2 ⟨B, hB, he⟩
          simp [env', SymExecEnv.insertBack, hne])); iexact Hdag
      isplitl [Hpre]
      · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagNoEdge_congr_back (env₁ := env_exec) (env₂ := env') (by
          have hne : B.id ≠ aid := fun he => (hfresh _ (.head _)).1 (he ▸ (hpre_wf B hB).1)
          simp [env', SymExecEnv.insertBack, hne])); iexact Hpre
      isplitl [Hregs]
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        ihave Hno := OwnAbsDagNoEdge_of_toAbsSymB_extract (U := U) env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
          env' edges aid regions σ ty a hdepth (EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt hclr) hclr.1 hexOut
          (by simp [env', SymExecEnv.insertBack]) $$ Hregs
        dsimp only; rw [show List.replicate (ty.projRegions.map fun r => AbsProjEntry.projBorrows σ ty [r]).length AbsEntryFrac.none =
          List.replicate ty.projRegions.length AbsEntryFrac.none by simp]
        iexact Hno
      · irevert Hψ; change Ψ env' -∗ Ψ env'; iintro Hψ; iexact Hψ
  termination_by _ v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sizeOf v
  decreasing_by
    all_goals (try subst_vars)
    all_goals (try (rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩))
    all_goals (try simp_wf)
    all_goals (try omega)

  private theorem dsr_toAbsListBackSync_step_core {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat)
      (edges : List (HandoffEdge ctx GF)) (F_abs : AbsId → List AbsEntryFrac)
      (opaqueAdts : List TypeDeclId) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω_sync Ω_mid : SymState) (hEnv : HiEnvEraseCoherent env ctx bridge)
      (hwf_e : HandoffEdgesWF Ω_mid edges) (hcoh_mid : ProjSlotTyCoherent Ω_mid)
      (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid) (TermPost : TerminationInfo → IProp GF) :
      ∀ {forbiddenIds : List AbsId} {fs : List SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (slotRes : SlotResMap ctx GF) (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx)
        (_hlist : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh forbiddenIds fs As xf)
        (As_pre : List RegionAbs) (Ψ : SymExecEnv ctx → IProp GF),
        EdgeResCtxWF Ω_mid ectx →
        SlotResEraseCoherent ctx slotRes L U (· ∈ Ω_mid.allLoans) →
        (∀ ℓ ∈ Ω_mid.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins) →
        (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins) →
        (As.map RegionAbs.id).Nodup →
        (∀ A ∈ As, A.id ∉ forbiddenIds ∧ Ω_mid.AbsIdFresh A.id) →
        (∀ B ∈ As_pre, B.id ∈ forbiddenIds ∧ Ω_mid.AbsIdFresh B.id ∧ B.parents = []) →
        (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) →
        (∀ B ∈ As_pre, ∀ ℓ ∈ loansInAbs B, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        (∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) →
        NaPool γt (↑unsyncN) -∗
        ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) -∗
        ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (List.replicate B.entries.length .none)) -∗
        ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As fs -∗
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
        |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
          ⌜env'.vals = env_exec.vals ∧
            (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
            EdgeResCtxWF Ω_mid ectx' ∧
            SlotResEraseCoherent ctx slotRes' L U (· ∈ Ω_mid.allLoans) ∧
            (∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins) ∧
            (∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins) ∧
            Function.Injective sw ∧
            (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
            (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
            (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
            (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
            ((∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
              ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
              ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)) ∧
            (∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ forbiddenIds → aid ∉ As.map RegionAbs.id →
              env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) ∧
            (∀ x, env_exec.innerOrigin x ∈ env_exec.usedOrigins → env'.innerOrigin x ∈ env'.usedOrigins) ∧
            (∀ B ∈ As_pre ++ As, ∀ ℓ ∈ loansInAbs B, env'.innerOrigin ℓ ∈ env'.usedOrigins)⌝ ∗
          NaPool γt (↑unsyncN) ∗
          ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) ∗
          ([∗list] B ∈ As_pre, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (List.replicate B.entries.length .none)) ∗
          ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A (List.replicate A.entries.length .none)) ∗
          Ψ env'
    | _, _, _, _, slotRes, ectx, env_exec, .nil _, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, _, _, _, hfr, hloans_pre, _ => by
      iintro Hpool Hdag Hpre _ Hwp
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
      imodintro; iexists env_exec, slotRes, ectx, id
      isplitr; · ipureintro; exact ⟨rfl, (fun _ h => h), hwf_c, hsr_mid, hio, hwire_u, hret_u,
        fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun _ => by simp, rfl, .rfl⟩,
        (fun aid ha hf _ => hfr aid ha hf), (fun _ hx => hx), fun B hB ℓ hℓ => by
          rcases List.mem_append.mp hB with h1 | h2; exact hloans_pre B h1 ℓ hℓ; cases h2⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdag]; · iexact Hdag
      isplitl [Hpre]; · iexact Hpre
      isplitl []; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hψ
    | forbiddenIds, _, _, _, slotRes, ectx, env_exec, .cons (f := f_hd) (fs := fs_tl) (As₁ := As₁) (As₂ := As₂) (xf₂ := xf₂) hd tl, As_pre, Ψ, hwf_c, hsr_mid, hio, hwire_u, hret_u, hnd, hfresh, hpre_wf, hfr, hloans_pre, hloans_As => by
      rw [List.map_append, List.nodup_append] at hnd; rcases hnd with ⟨hnd1, hnd2, hdisj⟩
      iintro Hpool Hdag Hpre Hfs Hwp
      irevert Hfs; rw [ToAbsListBackSyncHeld.eq_def]; iintro ⟨Hhd, Htl⟩
      ihave Hhd' := dsr_toAbsBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob
        Ω_sync env_exec.vals (As₁ := As₁) (As₂ := As₁ ++ As₂)
        (fun e he => by rw [List.flatMap_append]; exact List.mem_append_left _ he) f_hd $$ Hhd
      ihave Htl' := dsr_toAbsListBackSyncHeld_mono_entries opaqueAdts env ctx bridge L γt slotRes U sglob
        Ω_sync env_exec.vals (As₁ := As₂) (As₂ := As₁ ++ As₂)
        (fun e he => by rw [List.flatMap_append]; exact List.mem_append_right _ he) fs_tl $$ Htl
      irevert Hwp; dsimp only; rw [_root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
      imod dsr_toAbsBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid _ slotRes ectx env_exec hd As_pre _
        hwf_c hsr_mid hio hwire_u hret_u hnd1 (fun A hA => hfresh A (List.mem_append_left _ hA)) hpre_wf hfr
        hloans_pre (fun A hA => hloans_As A (List.mem_append_left _ hA))
        $$ Hpool Hdag Hpre Hhd' Hwp with
        ⟨%env₁, %slotRes₁, %ectx₁, %sw₁,
         %⟨hv1, hus1, hwf_c1, hsr_mid1, hio1, hwu1, hru1, hinj1, hsl1, hsp1, hse1, hsw_io1, hect1, hfr1, hio_m1, hloans1⟩,
         Hpool1, Hdag1, Hpre1, HAs1, Hwp2⟩
      have htl' : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync env₁.vals Ω_mid.AbsIdFresh (As₁.map RegionAbs.id ++ forbiddenIds) fs_tl As₂ xf₂ := by
        rw [hv1]; exact tl
      have hfresh2 : ∀ A ∈ As₂, A.id ∉ As₁.map RegionAbs.id ++ forbiddenIds ∧ Ω_mid.AbsIdFresh A.id := fun A hA => by
        have hfrA := hfresh A (List.mem_append_right _ hA)
        refine ⟨fun hm => ?_, hfrA.2⟩
        rcases List.mem_append.mp hm with hm1 | hmf
        · exact hdisj A.id hm1 A.id (List.mem_map_of_mem hA) rfl
        · exact hfrA.1 hmf
      have hpre2_wf : ∀ B ∈ As₁ ++ As_pre, B.id ∈ As₁.map RegionAbs.id ++ forbiddenIds ∧ Ω_mid.AbsIdFresh B.id ∧ B.parents = [] := fun B hB => by
        rcases List.mem_append.mp hB with h1 | h2
        · exact ⟨List.mem_append_left _ (List.mem_map_of_mem h1), (hfresh B (List.mem_append_left _ h1)).2,
            dsr_toAbsBackSyncWF_parents_1 hd B h1⟩
        · exact ⟨List.mem_append_right _ (hpre_wf B h2).1, (hpre_wf B h2).2⟩
      have hfr_rec2 : ∀ aid, Ω_mid.AbsIdFresh aid → aid ∉ As₁.map RegionAbs.id ++ forbiddenIds →
          env₁.backs aid = fun _ => pure (SlotValMap.empty ctx) := fun aid ha hm =>
        hfr1 aid ha (fun hf => hm (List.mem_append_right _ hf)) (fun hm1 => hm (List.mem_append_left _ hm1))
      have htl_eq : ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As₂ fs_tl =
          ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes₁ U sglob Ω_sync env₁.vals As₂ fs_tl := by
        generalize fs_tl = gs
        induction gs with
        | nil => rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]
        | cons g gs ih =>
          rw [ToAbsListBackSyncHeld.eq_def, ToAbsListBackSyncHeld.eq_def]; dsimp only
          rw [dsr_toAbsBackSyncHeld_congr_slotRes_vals opaqueAdts env ctx bridge L γt U sglob Ω_sync As₂
            (fun ℓ => (hsl1 ℓ).symm) (fun σ r => (hsp1 σ r).symm) hv1.symm g, ih]
      irevert Htl'; rw [htl_eq]; iintro Htl''
      ihave Hpre_cat := (BigSepL.bigSepL_append (PROP := IProp GF)).mpr $$ [HAs1 Hpre1]; · iframe HAs1 Hpre1
      imod dsr_toAbsListBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
        opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_mid hmut_mid TermPost slotRes₁ ectx₁ env₁ htl' (As₁ ++ As_pre) Ψ
        hwf_c1 hsr_mid1 hio1 hwu1 hru1 hnd2 hfresh2 hpre2_wf hfr_rec2
        (fun B hB ℓ₀ hℓ₀ => hloans1 B (by rcases List.mem_append.mp hB with h1 | h2; exact List.mem_append_right _ h1; exact List.mem_append_left _ h2) ℓ₀ hℓ₀)
        (fun A hA ℓ₀ hℓ₀ => hio_m1 ℓ₀ (hloans_As A (List.mem_append_right _ hA) ℓ₀ hℓ₀))
        $$ Hpool1 Hdag1 Hpre_cat Htl'' Hwp2 with
        ⟨%env₂, %slotRes₂, %ectx₂, %sw₂,
         %⟨hv2, hus2, hwf_c2, hsr_mid2, hio2, hwu2, hru2, hinj2, hsl2, hsp2, hse2, hsw_io2, hect2, hfr2, hio_m2, hloans2⟩,
         Hpool2, Hdag2, Hpre_cat2, HAs2, Hψ⟩
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpre_cat2 with ⟨HAs1', Hpre2⟩
      imodintro; iexists env₂, slotRes₂, ectx₂, sw₂ ∘ sw₁
      isplitr
      · ipureintro; refine ⟨hv2.trans hv1, fun o ho => hus2 o (hus1 o ho), hwf_c2, hsr_mid2, hio2, hwu2, hru2,
          hinj2.comp hinj1, (fun ℓ => (hsl2 ℓ).trans (hsl1 ℓ)), (fun σ r => (hsp2 σ r).trans (hsp1 σ r)),
          (fun p c i => (hse2 p c i).trans (hse1 p c i)), ?_, ?_, ?_, (fun x hx => hio_m2 x (hio_m1 x hx)), ?_⟩
        · intro x hx hnl; dsimp only [Function.comp_def]
          rw [hsw_io1 x hx (fun A hA => hnl A (List.mem_append_left _ hA))]
          exact hsw_io2 x hx (fun A hA => hnl A (List.mem_append_right _ hA))
        · refine ⟨fun id => ⟨?_, ?_, ?_, ?_⟩, hect2.2.1.trans hect1.2.1, hect1.2.2.trans hect2.2.2⟩
          · rw [(hect2.1 id).1, (hect1.1 id).1, List.map_map]; rfl
          · rw [(hect2.1 id).2.1, (hect1.1 id).2.1, List.map_map]; rfl
          · rw [(hect2.1 id).2.2.1, (hect1.1 id).2.2.1, List.map_map]; rfl
          · rw [(hect2.1 id).2.2.2, (hect1.1 id).2.2.2, List.map_map]; rfl
        · intro aid ha hf hm; simp only [List.map_append, List.mem_append, not_or] at hm
          exact hfr2 aid ha (fun hm0 => by rcases List.mem_append.mp hm0 with h1 | h2; exact hm.1 h1; exact hf h2) hm.2
        · intro B hB ℓ₀ hℓ₀
          rcases List.mem_append.mp hB with h1 | h2
          · exact hloans2 B (List.mem_append_left _ (List.mem_append_right _ h1)) ℓ₀ hℓ₀
          · rcases List.mem_append.mp h2 with h2a | h2b
            · exact hloans2 B (List.mem_append_left _ (List.mem_append_left _ h2a)) ℓ₀ hℓ₀
            · exact hloans2 B (List.mem_append_right _ h2b) ℓ₀ hℓ₀
      isplitl [Hpool2]; · iexact Hpool2
      isplitl [Hdag2]; · iexact Hdag2
      isplitl [Hpre2]; · iexact Hpre2
      isplitl [HAs1' HAs2]
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
        isplitl [HAs1']; · iexact HAs1'
        · iexact HAs2
      · iexact Hψ
  termination_by _ fs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sizeOf fs
  decreasing_by all_goals (simp_wf; all_goals try subst_vars; omega)
end

private theorem dsr_interpAbsDag_pushFreshZeroParentList {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes' : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx' : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω_mid : SymState} {env' : SymExecEnv ctx}
    (As : List RegionAbs)
    (hwf_c' : EdgeResCtxWF Ω_mid ectx') (hwf_e : HandoffEdgesWF Ω_mid edges) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hcoh_mid : ProjSlotTyCoherent Ω_mid) (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid)
    (hnd : (As.map RegionAbs.id).Nodup)
    (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hpar : ∀ A ∈ As, A.parents = [])
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hloans' : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (hio' : ∀ ℓ ∈ Ω_mid.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hwire_u' : ∀ A ∈ Ω_mid.abs, ∀ o r τ, (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id → o ∈ env'.usedOrigins)
    (hret_u' : ∀ A ∈ Ω_mid.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins)
    (hfr' : ∀ aid, (Ω_mid.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) :
    ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) -∗
    ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A
      (List.replicate A.entries.length .none)) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' := by
  let env_bg' : SymExecEnv ctx :=
    { env' with backs := fun id => if Ω_mid.abs.any (fun B => B.id == id) then env'.backs id else fun _ => pure (SlotValMap.empty ctx) }
  have Hdag_sub :
      ([∗list] B ∈ Ω_mid.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges B (F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs Ω_mid env_bg' := by
    iintro Hlist
    unfold InterpAbsDag; isplitr
    · ipureintro; refine ⟨hwf_c', hwf_e, hEnv, hcoh_mid, hmut_mid,
        ⟨fun k τ₁ τ₂ hact => hsr'.1 k τ₁ τ₂ (fun ℓ hk => (mem_allLoans_iff_containsLoan (Ω_mid.pushAbsList As) ℓ).mpr
            (((mem_allLoans_iff_containsLoan Ω_mid ℓ).mp (hact ℓ hk)).elim Or.inl (·.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun ⟨B, hB, hb⟩ =>
              Or.inr (Or.inr (Or.inr ⟨B, List.mem_append_left _ hB, hb⟩)))))),
         fun ℓ e₁ e₂ len hl => hsr'.2 ℓ e₁ e₂ len (by
            dsimp only at hl ⊢; rw [mem_allLoans_iff_containsLoan] at hl ⊢
            exact hl.elim Or.inl (·.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun ⟨B, hB, hb⟩ =>
              Or.inr (Or.inr (Or.inr ⟨B, by simp [SymState.pushAbsList, hB], hb⟩)))))⟩,
        (fun aid ha => by
          have hf : (Ω_mid.abs.any fun B => B.id == aid) = false :=
            List.any_eq_false.mpr fun B hB hc => ha ⟨B, hB, beq_iff_eq.mp hc⟩
          dsimp only [env_bg']; simp only [hf, Bool.false_eq_true, ↓reduceIte]),
        hio', hwire_u', hret_u'⟩
    · iapply (dsr_bigSepL_mono_mem fun B hB => OwnAbsDagEntry_congr_back (env₁ := env') (env₂ := env_bg') (by
        have ht : (Ω_mid.abs.any fun X => X.id == B.id) = true := List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true _⟩
        dsimp only [env_bg']; simp only [ht, ↓reduceIte])); iexact Hlist
  iintro Hlist HAs
  ihave Hdag := Hdag_sub $$ Hlist
  have hwf_c'' : EdgeResCtxWF (Ω_mid.pushAbsList As) ectx' := by
    refine ⟨?_, hwf_c'.2.1, fun P hP => ?_, fun P hP k hk => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.pushAbsList, List.map_append]
      exact List.nodup_append.mpr ⟨hwf_c'.1, hnd, fun _ h1 _ h2 heq => by
        rw [List.mem_map] at h1 h2; rcases h1 with ⟨B, hB, rfl⟩; rcases h2 with ⟨A, hA, rfl⟩; exact hfresh A hA ⟨B, hB, heq⟩⟩
    · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with hP | hA
      · obtain ⟨hndP, hiffP⟩ := hwf_c'.2.2.1 P hP
        refine ⟨hndP, fun cid => (hiffP cid).trans ⟨fun ⟨C, hC, hm⟩ => ⟨C, by simp [SymState.pushAbsList, hC], hm⟩, fun ⟨C, hC, hid, hm⟩ => ?_⟩⟩
        rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC | hC'
        · exact ⟨C, hC, hid, hm⟩
        · rw [hpar C hC'] at hm; cases hm
      · have hclr := hwf_c'.fresh_isClearedAt P.id (hfresh P hA)
        refine ⟨hclr.1 ▸ List.nodup_nil, fun cid => ⟨(fun hc => by rw [hclr.1] at hc; cases hc), fun ⟨C, hC, _, hm⟩ => ?_⟩⟩
        rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC | hC'
        · exact absurd hm (hno_child P hA C hC)
        · rw [hpar C hC'] at hm; cases hm
    · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with hP | hA
      · obtain ⟨hk_t, hk_in, hk_out⟩ := hwf_c'.2.2.2.1 P hP k hk
        refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
        · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hBA
          · exact hk_in B hB p hp
          · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt B.id (hfresh B hBA))] at hp; cases hp
        · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hBA
          · exact hk_out B hB p hp
          · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt B.id (hfresh B hBA))] at hp; cases hp
      · rw [(hwf_c'.fresh_isClearedAt P.id (hfresh P hA)).2.2.2.2.2] at hk; cases hk
    · have hnil : As.flatMap (fun A => ectx'.inWiresOf A.id) = [] :=
        List.flatMap_eq_nil_iff.mpr fun A hA => EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt A.id (hfresh A hA))
      simpa only [SymState.pushAbsList, List.flatMap_append, hnil, List.append_nil] using hwf_c'.2.2.2.2.1
    · have hnil : As.flatMap (fun A => ectx'.outWiresOf A.id) = [] :=
        List.flatMap_eq_nil_iff.mpr fun A hA => EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt A.id (hfresh A hA))
      simpa only [SymState.pushAbsList, List.flatMap_append, hnil, List.append_nil] using hwf_c'.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hA₁) with hA₁ | hA₁
      · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB₁) with hB₁ | hB₁
        · exact hwf_c'.2.2.2.2.2.2.1 A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
        · rw [EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt B₁.id (hfresh B₁ hB₁))] at hp₂; cases hp₂
      · rw [EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt (hwf_c'.fresh_isClearedAt A₁.id (hfresh A₁ hA₁))] at hp₁; cases hp₁
    · intro aid ha; exact hwf_c'.fresh_isClearedAt aid fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩
  have hwf_e' : HandoffEdgesWF (Ω_mid.pushAbsList As) edges := fun e he =>
    let ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hm⟩⟩ := hwf_e e he
    ⟨hs, ⟨P, by simp [SymState.pushAbsList, hP], hp⟩, ⟨C, by simp [SymState.pushAbsList, hC], hc, hm⟩⟩
  have hio_all' : ∀ ℓ ∈ (Ω_mid.pushAbsList As).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ
    rcases hℓ with h_loc | h_an | h_st | ⟨B, hB, hb⟩
    · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inl h_loc))
    · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inl h_an)))
    · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inr (Or.inl h_st))))
    · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
      · exact hio' ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, hb⟩))))
      · exact hloans' B hA ℓ ((mem_loansInAbs_iff ℓ B).mpr hb)
  have hwire_all' : ∀ B ∈ (Ω_mid.pushAbsList As).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env'.usedOrigins := fun B hB o r τ hm => by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
    · exact hwire_u' B hB o r τ hm
    · have hclr := hwf_c'.fresh_isClearedAt B.id (hfresh B hA); simp [hclr.2.1, hclr.2.2.1, hclr.2.2.2.1, hclr.2.2.2.2.1] at hm
  have hret_all' : ∀ B ∈ (Ω_mid.pushAbsList As).abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun B hB k hk o r hko => by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
    · exact hret_u' B hB k hk o r hko
    · rw [(hwf_c'.fresh_isClearedAt B.id (hfresh B hA)).2.2.2.2.2] at hk; cases hk
  have hAs_sub : ([∗list] A ∈ As, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A
        (List.replicate A.entries.length .none)) ⊢@{IProp GF}
      [∗list] A ∈ As, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env' edges A (F_abs A.id) :=
    dsr_bigSepL_mono_mem fun A hA => by rw [hF_none A hA]; exact OwnAbsDagNoEdge.to_entry
  ihave HAs' := hAs_sub $$ HAs
  ihave Hdag' := InterpAbsDag_pushAbsList hwf_c'' hwf_e' hcoh' hmut' hsr' hfr' hio_all' hwire_all' hret_all'
    (fun B hB => OwnAbsDagEntry_congr_back (env₁ := env_bg') (env₂ := env') (by
      have ht : (Ω_mid.abs.any fun X => X.id == B.id) = true := List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true _⟩
      dsimp only [env_bg']; simp only [ht, ↓reduceIte])) $$ Hdag HAs'
  iexact Hdag'

/-- Execute `ToAbsListBackSync` (`xf env_exec`) and advance `InterpAbsDag` to `(Ω_mid.pushAbsList As)`. -/
theorem InterpAbsDag_of_toAbsListBackSync {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {opaqueAdts : List TypeDeclId} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_sync Ω_mid : SymState} {env_exec : SymExecEnv ctx} {fs : List SymVal} {As : List RegionAbs}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf_list : ToAbsListBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh [] fs As xf)
    (hnd : (As.map RegionAbs.id).Nodup) (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As)) (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hloans_init : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv ctx → IProp GF) :
    ⊢@{IProp GF}
      (InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_mid env_exec -∗
       NaPool γt (↑unsyncN) -∗ ToAbsListBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As fs -∗
       _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
       |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
         ⌜env'.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
           Function.Injective sw ∧ (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
           (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
           (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
         NaPool γt (↑unsyncN) ∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' ∗ Ψ env') := by
  iintro Hdag Hpool Hheld Hwp
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_m, hmut_m, hsr_m, hfr, hio, hwu, hru⟩, Hdag⟩
  unfold InterpAbsDag; icases Hdag with ⟨_, Hlist⟩
  imod dsr_toAbsListBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
    opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_m hmut_m TermPost slotRes ectx env_exec hwf_list [] Ψ
    hwf_c hsr_m hio hwu hru hnd (fun A hA => ⟨(fun hm => by cases hm), hfresh A hA⟩)
    (fun _ h => by cases h) (fun aid ha _ => hfr aid ha) (fun _ h => by cases h) hloans_init
    $$ Hpool Hlist [] Hheld Hwp with
    ⟨%env', %slotRes', %ectx', %sw,
     %⟨hv', hus', hwf_c', hsr_m', hio', hwu', hru', hinj', hsl', hsp', hse', hsw_io', hect', hfr', _, hloans'⟩,
     Hpool', Hlist', _, HAs, Hψ⟩
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hfr_push : ∀ aid, (Ω_mid.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid ha => hfr' aid (fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
      (fun hm => by cases hm) (fun hm => by rw [List.mem_map] at hm; rcases hm with ⟨A, hA, hid⟩; exact ha ⟨A, by simp [SymState.pushAbsList, hA], hid⟩)
  have hsr_fin : SlotResEraseCoherent ctx slotRes' L U (· ∈ (Ω_mid.pushAbsList As).allLoans) := by
    refine ⟨fun k τ₁ τ₂ hact heq her a₁ => ?_, fun ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast => ?_⟩
    · cases k with
      | loan ℓ => rw [hsl' ℓ]; exact hsr'.1 (.loan ℓ) τ₁ τ₂ hact heq her a₁
      | proj _ _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ =>
        exact hsr_m'.1 _ τ₁ τ₂ (fun _ h => by cases h) (fun _ h => by cases h) her a₁
    · rw [hsl' ℓ]; exact hsr'.2 ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast
  ihave Hdag' := dsr_interpAbsDag_pushFreshZeroParentList As hwf_c' hwf_e hEnv hcoh_m hmut_m hnd hfresh
    (dsr_toAbsBackSyncWF_parents_2 hwf_list) hno_child hcoh' hmut' hsr_fin
    (fun A hA ℓ hℓ => hloans' A (List.mem_append_right _ hA) ℓ hℓ) hF_none hio' hwu' hru' hfr_push $$ Hlist' HAs
  imodintro; iexists env', slotRes', ectx', sw
  isplitr; · ipureintro; exact ⟨hv', hus', hinj', hsl', hsp', hse', hsw_io', hect'.1, hect'.2.1, hect'.2.2⟩
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hdag']; · irevert Hdag'; unfold InterpAbsDag; iintro Hdag'; iexact Hdag'
  · iexact Hψ

/-- Execute `ToAbsBackSync` (`xf env_exec`) and advance `InterpAbsDag` to `(Ω_mid.pushAbsList As)`. -/
theorem InterpAbsDag_of_toAbsBackSync {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {opaqueAdts : List TypeDeclId} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_sync Ω_mid : SymState} {env_exec : SymExecEnv ctx} {v : SymVal} {As : List RegionAbs}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf_sync : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh [] v As xf)
    (hnd : (As.map RegionAbs.id).Nodup) (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As)) (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hloans_init : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv ctx → IProp GF) :
    ⊢@{IProp GF}
      (InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_mid env_exec -∗
       NaPool γt (↑unsyncN) -∗ ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As v -∗
       _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
       |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
         ⌜env'.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
           Function.Injective sw ∧ (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
           (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
           (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
         NaPool γt (↑unsyncN) ∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' ∗ Ψ env') := by
  iintro Hdag Hpool Hheld Hwp
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_m, hmut_m, hsr_m, hfr, hio, hwu, hru⟩, Hdag⟩
  unfold InterpAbsDag; icases Hdag with ⟨_, Hlist⟩
  imod dsr_toAbsBackSync_step_core env ctx bridge MSpecs L Γ Γ_symB S γt U edges F_abs
    opaqueAdts sglob Ω_sync Ω_mid hEnv hwf_e hcoh_m hmut_m TermPost slotRes ectx env_exec hwf_sync [] Ψ
    hwf_c hsr_m hio hwu hru hnd (fun A hA => ⟨(fun hm => by cases hm), hfresh A hA⟩)
    (fun _ h => by cases h) (fun aid ha _ => hfr aid ha) (fun _ h => by cases h) hloans_init
    $$ Hpool Hlist [] Hheld Hwp with
    ⟨%env', %slotRes', %ectx', %sw,
     %⟨hv', hus', hwf_c', hsr_m', hio', hwu', hru', hinj', hsl', hsp', hse', hsw_io', hect', hfr', _, hloans'⟩,
     Hpool', Hlist', _, HAs, Hψ⟩
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hfr_push : ∀ aid, (Ω_mid.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid ha => hfr' aid (fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
      (fun hm => by cases hm) (fun hm => by rw [List.mem_map] at hm; rcases hm with ⟨A, hA, hid⟩; exact ha ⟨A, by simp [SymState.pushAbsList, hA], hid⟩)
  have hsr_fin : SlotResEraseCoherent ctx slotRes' L U (· ∈ (Ω_mid.pushAbsList As).allLoans) := by
    refine ⟨fun k τ₁ τ₂ hact heq her a₁ => ?_, fun ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast => ?_⟩
    · cases k with
      | loan ℓ => rw [hsl' ℓ]; exact hsr'.1 (.loan ℓ) τ₁ τ₂ hact heq her a₁
      | proj _ _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ =>
        exact hsr_m'.1 _ τ₁ τ₂ (fun _ h => by cases h) (fun _ h => by cases h) her a₁
    · rw [hsl' ℓ]; exact hsr'.2 ℓ e₁ e₂ len hl heq her a₁ a₂ hlen hcast
  ihave Hdag' := dsr_interpAbsDag_pushFreshZeroParentList As hwf_c' hwf_e hEnv hcoh_m hmut_m hnd hfresh
    (dsr_toAbsBackSyncWF_parents_1 hwf_sync) hno_child hcoh' hmut' hsr_fin
    (fun A hA ℓ hℓ => hloans' A (List.mem_append_right _ hA) ℓ hℓ) hF_none hio' hwu' hru' hfr_push $$ Hlist' HAs
  imodintro; iexists env', slotRes', ectx', sw
  isplitr; · ipureintro; exact ⟨hv', hus', hinj', hsl', hsp', hse', hsw_io', hect'.1, hect'.2.1, hect'.2.2⟩
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hdag']; · irevert Hdag'; unfold InterpAbsDag; iintro Hdag'; iexact Hdag'
  · iexact Hψ

end ToAbsBackSyncIris

/-! ## Section 4: `Call` DAG Batch Push (`EdgeResCtx.mergeDisjoint` & `InterpAbsDag_pushCallDag`) -/

section MergeDisjointPure

variable {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

/-- Disjoint union of two `EdgeResCtx` graphs keyed by predicate `isRight : AbsId → Bool`. -/
def EdgeResCtx.mergeDisjoint {ctx : PolyTyCtx Eff krate fd}
    (ectx₁ ectx₂ : EdgeResCtx ctx GF) (isRight : AbsId → Bool) : EdgeResCtx ctx GF where
  consumers    := fun id => if isRight id then ectx₂.consumers id else ectx₁.consumers id
  edgeRes      := fun p c m => if isRight p || isRight c then ectx₂.edgeRes p c m else ectx₁.edgeRes p c m
  innerIn      := fun id => if isRight id then ectx₂.innerIn id else ectx₁.innerIn id
  innerOut     := fun id => if isRight id then ectx₂.innerOut id else ectx₁.innerOut id
  outerPipeIn  := fun id => if isRight id then ectx₂.outerPipeIn id else ectx₁.outerPipeIn id
  outerPipeOut := fun id => if isRight id then ectx₂.outerPipeOut id else ectx₁.outerPipeOut id
  retiredWires := fun id => if isRight id then ectx₂.retiredWires id else ectx₁.retiredWires id

theorem EdgeResCtx.inWiresOf_mergeDisjoint_left {ctx : PolyTyCtx Eff krate fd}
    (ectx₁ ectx₂ : EdgeResCtx ctx GF) (isRight : AbsId → Bool) {aid : AbsId} (h : isRight aid = false) :
    (ectx₁.mergeDisjoint ectx₂ isRight).inWiresOf aid = ectx₁.inWiresOf aid := by simp [EdgeResCtx.inWiresOf, EdgeResCtx.mergeDisjoint, h]

theorem EdgeResCtx.inWiresOf_mergeDisjoint_right {ctx : PolyTyCtx Eff krate fd}
    (ectx₁ ectx₂ : EdgeResCtx ctx GF) (isRight : AbsId → Bool) {aid : AbsId} (h : isRight aid = true) :
    (ectx₁.mergeDisjoint ectx₂ isRight).inWiresOf aid = ectx₂.inWiresOf aid := by simp [EdgeResCtx.inWiresOf, EdgeResCtx.mergeDisjoint, h]

theorem EdgeResCtx.outWiresOf_mergeDisjoint_left {ctx : PolyTyCtx Eff krate fd}
    (ectx₁ ectx₂ : EdgeResCtx ctx GF) (isRight : AbsId → Bool) {aid : AbsId} (h : isRight aid = false) :
    (ectx₁.mergeDisjoint ectx₂ isRight).outWiresOf aid = ectx₁.outWiresOf aid := by simp [EdgeResCtx.outWiresOf, EdgeResCtx.mergeDisjoint, h]

theorem EdgeResCtx.outWiresOf_mergeDisjoint_right {ctx : PolyTyCtx Eff krate fd}
    (ectx₁ ectx₂ : EdgeResCtx ctx GF) (isRight : AbsId → Bool) {aid : AbsId} (h : isRight aid = true) :
    (ectx₁.mergeDisjoint ectx₂ isRight).outWiresOf aid = ectx₂.outWiresOf aid := by simp [EdgeResCtx.outWiresOf, EdgeResCtx.mergeDisjoint, h]

theorem EdgeResScoped.mergeDisjoint {ctx : PolyTyCtx Eff krate fd}
    {ectx₁ ectx₂ : EdgeResCtx ctx GF} (isRight : AbsId → Bool)
    (hs₁ : EdgeResScoped ectx₁) (hs₂ : EdgeResScoped ectx₂) :
    EdgeResScoped (ectx₁.mergeDisjoint ectx₂ isRight) := fun p c m₁ m₂ hm => by
  dsimp only [EdgeResCtx.mergeDisjoint]; split
  · exact hs₂ p c m₁ m₂ hm
  · exact hs₁ p c m₁ m₂ hm

end MergeDisjointPure

section CallDagPush

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Disjointness-preserving `EdgeResCtxWF` transport for `EdgeResCtx.mergeDisjoint`. -/
theorem EdgeResCtxWF_mergeDisjoint {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {As_call : List RegionAbs}
    {ectx₁ ectx₂ : EdgeResCtx ctx GF} (isRight : AbsId → Bool)
    (hwf₁ : EdgeResCtxWF Ω ectx₁)
    (hwf₂ : EdgeResCtxWF { abs := As_call } ectx₂)
    (hright_old : ∀ B ∈ Ω.abs, isRight B.id = false)
    (hright_new : ∀ A ∈ As_call, isRight A.id = true)
    (hdisj_ids : ∀ A ∈ As_call, Ω.AbsIdFresh A.id)
    (hno_old_child : ∀ A ∈ As_call, ∀ C ∈ Ω.abs, A.id ∉ C.parents)
    (hno_cross_par : ∀ A ∈ As_call, ∀ pid ∈ A.parents, ∃ B ∈ As_call, B.id = pid)
    (hdisj_in : ∀ A ∈ Ω.abs, ∀ B ∈ As_call, ∀ p₁ ∈ ectx₁.inWiresOf A.id, ∀ p₂ ∈ ectx₂.inWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_out : ∀ A ∈ Ω.abs, ∀ B ∈ As_call, ∀ p₁ ∈ ectx₁.outWiresOf A.id, ∀ p₂ ∈ ectx₂.outWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_inout₁₂ : ∀ A ∈ Ω.abs, ∀ B ∈ As_call, ∀ p₁ ∈ ectx₁.inWiresOf A.id, ∀ p₂ ∈ ectx₂.outWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_inout₂₁ : ∀ A ∈ As_call, ∀ B ∈ Ω.abs, ∀ p₁ ∈ ectx₂.inWiresOf A.id, ∀ p₂ ∈ ectx₁.outWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_ret₁₂ : ∀ P ∈ Ω.abs, ∀ k ∈ ectx₁.retiredWires P.id, ∀ B ∈ As_call,
      (∀ p ∈ ectx₂.inWiresOf B.id, p.1 ≠ k) ∧ (∀ p ∈ ectx₂.outWiresOf B.id, p.1 ≠ k))
    (hdisj_ret₂₁ : ∀ P ∈ As_call, ∀ k ∈ ectx₂.retiredWires P.id, ∀ B ∈ Ω.abs,
      (∀ p ∈ ectx₁.inWiresOf B.id, p.1 ≠ k) ∧ (∀ p ∈ ectx₁.outWiresOf B.id, p.1 ≠ k)) :
    EdgeResCtxWF (Ω.pushAbsList As_call) (ectx₁.mergeDisjoint ectx₂ isRight) := by
  have hflat_congr : ∀ (xs : List RegionAbs) (g₁ g₂ : AbsId → List (BackSlotKey × SymTy)),
      (∀ A ∈ xs, g₁ A.id = g₂ A.id) → xs.flatMap (fun A => g₁ A.id) = xs.flatMap (fun A => g₂ A.id) := fun xs g₁ g₂ hg => by
    induction xs with | nil => rfl | cons A As ih => simp only [List.flatMap_cons, hg A (.head _), ih fun B hB => hg B (.tail _ hB)]
  refine ⟨?_, hwf₁.2.1.mergeDisjoint isRight hwf₂.2.1, fun P hP => ?_, fun P hP k hk => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hwf₁.1, hwf₂.1, fun _ h1 _ h2 heq => by
      rw [List.mem_map] at h1 h2; rcases h1 with ⟨B, hB, rfl⟩; rcases h2 with ⟨A, hA, rfl⟩; exact hdisj_ids A hA ⟨B, hB, heq⟩⟩
  · simp only [SymState.pushAbsList, List.mem_append] at hP
    rcases hP with hP | hA
    · obtain ⟨hnd, hiff⟩ := hwf₁.2.2.1 P hP
      simp only [EdgeResCtx.mergeDisjoint, hright_old P hP, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hm⟩ => ⟨C, by simp [SymState.pushAbsList, hC], hm⟩, fun ⟨C, hC, hid, hm⟩ => ?_⟩⟩
      simp only [SymState.pushAbsList, List.mem_append] at hC
      rcases hC with hC | hC'; exact ⟨C, hC, hid, hm⟩
      obtain ⟨Q, hQ, hqid⟩ := hno_cross_par C hC' P.id hm; exact False.elim (hdisj_ids Q hQ ⟨P, hP, hqid.symm⟩)
    · obtain ⟨hnd, hiff⟩ := hwf₂.2.2.1 P hA
      simp only [EdgeResCtx.mergeDisjoint, hright_new P hA, ↓reduceIte]
      refine ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hm⟩ => ⟨C, by simp [SymState.pushAbsList, hC], hm⟩, fun ⟨C, hC, hid, hm⟩ => ?_⟩⟩
      simp only [SymState.pushAbsList, List.mem_append] at hC
      rcases hC with hC | hC'; exact absurd hm (hno_old_child P hA C hC); exact ⟨C, hC', hid, hm⟩
  · simp only [SymState.pushAbsList, List.mem_append] at hP
    rcases hP with hP | hA
    · simp only [EdgeResCtx.mergeDisjoint, hright_old P hP, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨hk_t, hk_in, hk_out⟩ := hwf₁.2.2.2.1 P hP k hk
      refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · simp only [SymState.pushAbsList, List.mem_append] at hB; rcases hB with hB | hBA
        · rw [ectx₁.inWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old B hB)] at hp; exact hk_in B hB p hp
        · rw [ectx₁.inWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new B hBA)] at hp; exact (hdisj_ret₁₂ P hP k hk B hBA).1 p hp
      · simp only [SymState.pushAbsList, List.mem_append] at hB; rcases hB with hB | hBA
        · rw [ectx₁.outWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old B hB)] at hp; exact hk_out B hB p hp
        · rw [ectx₁.outWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new B hBA)] at hp; exact (hdisj_ret₁₂ P hP k hk B hBA).2 p hp
    · simp only [EdgeResCtx.mergeDisjoint, hright_new P hA, ↓reduceIte] at hk
      obtain ⟨hk_t, hk_in, hk_out⟩ := hwf₂.2.2.2.1 P hA k hk
      refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · simp only [SymState.pushAbsList, List.mem_append] at hB; rcases hB with hB | hBA
        · rw [ectx₁.inWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old B hB)] at hp; exact (hdisj_ret₂₁ P hA k hk B hB).1 p hp
        · rw [ectx₁.inWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new B hBA)] at hp; exact hk_in B hBA p hp
      · simp only [SymState.pushAbsList, List.mem_append] at hB; rcases hB with hB | hBA
        · rw [ectx₁.outWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old B hB)] at hp; exact (hdisj_ret₂₁ P hA k hk B hB).2 p hp
        · rw [ectx₁.outWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new B hBA)] at hp; exact hk_out B hBA p hp
  · have h1 := hflat_congr Ω.abs _ ectx₁.inWiresOf fun A hA => ectx₁.inWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old A hA)
    have h2 := hflat_congr As_call _ ectx₂.inWiresOf fun A hA => ectx₁.inWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new A hA)
    simp only [SymState.pushAbsList, List.flatMap_append, List.map_append, h1, h2]
    refine List.nodup_append.mpr ⟨hwf₁.2.2.2.2.1, hwf₂.2.2.2.2.1, fun _ hk1 _ hk2 heq => ?_⟩
    rw [List.mem_map] at hk1 hk2; rcases hk1 with ⟨p1, hp1, rfl⟩; rcases hk2 with ⟨p2, hp2, rfl⟩
    rw [List.mem_flatMap] at hp1 hp2; rcases hp1 with ⟨A, hA, ha⟩; rcases hp2 with ⟨B, hB, hb⟩
    exact hdisj_in A hA B hB p1 ha p2 hb heq
  · have h1 := hflat_congr Ω.abs _ ectx₁.outWiresOf fun A hA => ectx₁.outWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old A hA)
    have h2 := hflat_congr As_call _ ectx₂.outWiresOf fun A hA => ectx₁.outWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new A hA)
    simp only [SymState.pushAbsList, List.flatMap_append, List.map_append, h1, h2]
    refine List.nodup_append.mpr ⟨hwf₁.2.2.2.2.2.1, hwf₂.2.2.2.2.2.1, fun _ hk1 _ hk2 heq => ?_⟩
    rw [List.mem_map] at hk1 hk2; rcases hk1 with ⟨p1, hp1, rfl⟩; rcases hk2 with ⟨p2, hp2, rfl⟩
    rw [List.mem_flatMap] at hp1 hp2; rcases hp1 with ⟨A, hA, ha⟩; rcases hp2 with ⟨B, hB, hb⟩
    exact hdisj_out A hA B hB p1 ha p2 hb heq
  · intro A hA B hB p1 hp1 p2 hp2 heq
    simp only [SymState.pushAbsList, List.mem_append] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · rw [ectx₁.inWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old A hA)] at hp1
      rw [ectx₁.outWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old B hB)] at hp2
      exact hwf₁.2.2.2.2.2.2.1 A hA B hB p1 hp1 p2 hp2 heq
    · rw [ectx₁.inWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old A hA)] at hp1
      rw [ectx₁.outWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new B hB)] at hp2
      exact absurd heq (hdisj_inout₁₂ A hA B hB p1 hp1 p2 hp2)
    · rw [ectx₁.inWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new A hA)] at hp1
      rw [ectx₁.outWiresOf_mergeDisjoint_left ectx₂ isRight (hright_old B hB)] at hp2
      exact absurd heq (hdisj_inout₂₁ A hA B hB p1 hp1 p2 hp2)
    · rw [ectx₁.inWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new A hA)] at hp1
      rw [ectx₁.outWiresOf_mergeDisjoint_right ectx₂ isRight (hright_new B hB)] at hp2
      exact hwf₂.2.2.2.2.2.2.1 A hA B hB p1 hp1 p2 hp2 heq
  · intro aid ha
    cases hir : isRight aid <;> simp only [EdgeResCtx.isClearedAt, EdgeResCtx.mergeDisjoint, hir]
    · exact hwf₁.fresh_isClearedAt aid fun ⟨B, hB, hid⟩ => ha ⟨B, by simp [SymState.pushAbsList, hB], hid⟩
    · exact hwf₂.fresh_isClearedAt aid fun ⟨A, hA, hid⟩ => ha ⟨A, by simp [SymState.pushAbsList, hA], hid⟩

/-- Batch-push a call subgraph `(As_call, ectx_call, edges_call)` into `InterpAbsDag` in one step (`M63`). -/
theorem InterpAbsDag_pushCallDag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx ectx_call : EdgeResCtx ctx GF}
    {edges edges_call : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec env_call : SymExecEnv ctx}
    (As_call : List RegionAbs) (isRight : AbsId → Bool)
    (hwf_call_c : EdgeResCtxWF { abs := As_call } ectx_call)
    (hwf_call_e : ∀ ed ∈ edges_call, HandoffEdgeScoped ed ∧
      (∃ P ∈ As_call, P.id = ed.prodId) ∧ (∃ C ∈ As_call, C.id = ed.consId ∧ ed.prodId ∈ C.parents))
    (hright_old : ∀ B ∈ Ω.abs, isRight B.id = false)
    (hright_new : ∀ A ∈ As_call, isRight A.id = true)
    (hdisj_ids : ∀ A ∈ As_call, Ω.AbsIdFresh A.id)
    (hno_old_child : ∀ A ∈ As_call, ∀ C ∈ Ω.abs, A.id ∉ C.parents)
    (hno_cross_par : ∀ A ∈ As_call, ∀ pid ∈ A.parents, ∃ B ∈ As_call, B.id = pid)
    (hpar_old : ∀ B ∈ Ω.abs, ∀ pid ∈ B.parents, isRight pid = false)
    (hdisj_in : ∀ A ∈ Ω.abs, ∀ B ∈ As_call, ∀ p₁ ∈ ectx.inWiresOf A.id, ∀ p₂ ∈ ectx_call.inWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_out : ∀ A ∈ Ω.abs, ∀ B ∈ As_call, ∀ p₁ ∈ ectx.outWiresOf A.id, ∀ p₂ ∈ ectx_call.outWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_inout₁₂ : ∀ A ∈ Ω.abs, ∀ B ∈ As_call, ∀ p₁ ∈ ectx.inWiresOf A.id, ∀ p₂ ∈ ectx_call.outWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_inout₂₁ : ∀ A ∈ As_call, ∀ B ∈ Ω.abs, ∀ p₁ ∈ ectx_call.inWiresOf A.id, ∀ p₂ ∈ ectx.outWiresOf B.id, p₁.1 ≠ p₂.1)
    (hdisj_ret₁₂ : ∀ P ∈ Ω.abs, ∀ k ∈ ectx.retiredWires P.id, ∀ B ∈ As_call,
      (∀ p ∈ ectx_call.inWiresOf B.id, p.1 ≠ k) ∧ (∀ p ∈ ectx_call.outWiresOf B.id, p.1 ≠ k))
    (hdisj_ret₂₁ : ∀ P ∈ As_call, ∀ k ∈ ectx_call.retiredWires P.id, ∀ B ∈ Ω.abs,
      (∀ p ∈ ectx.inWiresOf B.id, p.1 ≠ k) ∧ (∀ p ∈ ectx.outWiresOf B.id, p.1 ≠ k))
    (hcoh' : ProjSlotTyCoherent (Ω.pushAbsList As_call))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω.pushAbsList As_call))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω.pushAbsList As_call).allLoans))
    (hfr' : ∀ aid, (Ω.pushAbsList As_call).AbsIdFresh aid → env_call.backs aid = fun _ => pure (SlotValMap.empty ctx))
    (hio' : ∀ ℓ ∈ (Ω.pushAbsList As_call).allLoans, env_call.innerOrigin ℓ ∈ env_call.usedOrigins)
    (hus : ∀ o ∈ env_exec.usedOrigins, o ∈ env_call.usedOrigins)
    (hwire_call : ∀ A ∈ As_call, ∀ o r τ,
      (o, r, τ) ∈ ectx_call.innerIn A.id ++ ectx_call.innerOut A.id ++ ectx_call.outerPipeIn A.id ++ ectx_call.outerPipeOut A.id →
      o ∈ env_call.usedOrigins)
    (hret_call : ∀ A ∈ As_call, ∀ k ∈ ectx_call.retiredWires A.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_call.usedOrigins)
    (hbacks_old : ∀ B ∈ Ω.abs, env_call.backs B.id = env_exec.backs B.id) :
    let ectx' := ectx.mergeDisjoint ectx_call isRight
    let edges' := edges ++ edges_call
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    ([∗list] A ∈ As_call, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A (F_abs A.id)) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs (Ω.pushAbsList As_call) env_call := by
  intro ectx' edges'
  iintro Hdag HAs
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨hwf_c, hwf_e, _, _, _, _, _, _, hwire_u, hret_u⟩, Hdag⟩
  have hwf_c' := EdgeResCtxWF_mergeDisjoint isRight hwf_c hwf_call_c hright_old hright_new
    hdisj_ids hno_old_child hno_cross_par hdisj_in hdisj_out hdisj_inout₁₂ hdisj_inout₂₁ hdisj_ret₁₂ hdisj_ret₂₁
  have hwf_e' : HandoffEdgesWF (Ω.pushAbsList As_call) edges' := fun ed hed => by
    rcases List.mem_append.mp hed with he₁ | he₂
    · obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hm⟩⟩ := hwf_e ed he₁
      exact ⟨hs, ⟨P, by simp [SymState.pushAbsList, hP], hp⟩, ⟨C, by simp [SymState.pushAbsList, hC], hc, hm⟩⟩
    · obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hm⟩⟩ := hwf_call_e ed he₂
      exact ⟨hs, ⟨P, by simp [SymState.pushAbsList, hP], hp⟩, ⟨C, by simp [SymState.pushAbsList, hC], hc, hm⟩⟩
  have hwire_u' : ∀ B ∈ (Ω.pushAbsList As_call).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env_call.usedOrigins := fun B hB o r τ hm => by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
    · simp only [ectx', EdgeResCtx.mergeDisjoint, hright_old B hB, Bool.false_eq_true, ↓reduceIte] at hm; exact hus _ (hwire_u B hB o r τ hm)
    · simp only [ectx', EdgeResCtx.mergeDisjoint, hright_new B hA, ↓reduceIte] at hm; exact hwire_call B hA o r τ hm
  have hret_u' : ∀ B ∈ (Ω.pushAbsList As_call).abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_call.usedOrigins := fun B hB k hk o r hko => by
    rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hB) with hB | hA
    · simp only [ectx', EdgeResCtx.mergeDisjoint, hright_old B hB, Bool.false_eq_true, ↓reduceIte] at hk; exact hus _ (hret_u B hB k hk o r hko)
    · simp only [ectx', EdgeResCtx.mergeDisjoint, hright_new B hA, ↓reduceIte] at hk; exact hret_call B hA k hk o r hko
  have hpres : ∀ B ∈ Ω.abs,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id) ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' B (F_abs B.id) := fun B hB => by
    have hcons_eq : ectx.consumers B.id = ectx'.consumers B.id := by simp [ectx', EdgeResCtx.mergeDisjoint, hright_old B hB]
    have hex_in_eq : edgesExtraIn edges B.id = edgesExtraIn edges' B.id := by
      simp only [edgesExtraIn, edges', List.filter_append, List.map_append]
      rw [show edges_call.filter (fun e => e.consId == B.id) = [] from List.filter_eq_nil_iff.mpr fun e he hc =>
        let ⟨_, _, C, hC, hcid, _⟩ := hwf_call_e e he; hdisj_ids C hC ⟨B, hB, (hcid.trans (beq_iff_eq.mp hc)).symm⟩]; simp
    have hex_out_eq : edgesExtraOut edges B.id = edgesExtraOut edges' B.id := by
      simp only [edgesExtraOut, edges', List.filter_append, List.map_append]
      rw [show edges_call.filter (fun e => e.prodId == B.id) = [] from List.filter_eq_nil_iff.mpr fun e he hc =>
        let ⟨_, ⟨P, hP, hpid⟩, _⟩ := hwf_call_e e he; hdisj_ids P hP ⟨B, hB, (hpid.trans (beq_iff_eq.mp hc)).symm⟩]; simp
    refine (OwnAbsDagEntry_congr_ectx (ectx₁ := ectx) (ectx₂ := ectx')
      (ectx.inWiresOf_mergeDisjoint_left ectx_call isRight (hright_old B hB)).symm
      (ectx.outWiresOf_mergeDisjoint_left ectx_call isRight (hright_old B hB)).symm
      (by simp [ectx', EdgeResCtx.mergeDisjoint, hright_old B hB]) hcons_eq
      (fun pid hpid _ => by simp [ectx', EdgeResCtx.mergeDisjoint, hpar_old B hB pid hpid, hright_old B hB])
      (fun cid hcid _ => by
        obtain ⟨C, hC, rfl, _⟩ := (hwf_c.2.2.1 B hB).2 cid |>.mp hcid
        simp [ectx', EdgeResCtx.mergeDisjoint, hright_old B hB, hright_old C hC])).trans ?_
    rw [OwnAbsDagEntry_congr_edges_eq hex_in_eq hex_out_eq]; exact OwnAbsDagEntry_congr_back (hbacks_old B hB).symm
  ihave Hres := InterpAbsDag_pushAbsList hwf_c' hwf_e' hcoh' hmut' hsr' hfr' hio' hwire_u' hret_u' hpres $$ Hdag HAs
  iexact Hres

end CallDagPush

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
  (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (U : LLBC.Loan → Option Nat) (ectx : EdgeResCtx ctx GF) (edges : List (HandoffEdge ctx GF))

private example (r : RegionVar) (fuel : Nat) (ty slotTy : SymTy) (a : ctx.carrier ty)
    (hf : symTyFuelDepth ty ≤ fuel) (hgb : ty.giveBackSlotTy? [r] = some slotTy) :
    ∃ a_s : ctx.carrier slotTy, extractGiveBackSlotFromCarrier? ctx r fuel ty a slotTy = some a_s :=
  extractGiveBackSlotFromCarrier?_sound r fuel ty a slotTy hf hgb

private example (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (A : RegionAbs) (R₁ R₂ : List RegionVar) (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hrs_nd : e.regions.Nodup)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    let fs' := (F_abs A.id).take pre.length ++ List.replicate repl.length .none ++ (F_abs A.id).drop (pre.length + 1)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == A.id then fs' else F_abs id) (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env_exec :=
  InterpAbsDag_splitProjRegions R₁ R₂ pre e repl suf hA huniq hes hrs_nd hsplit

private example (F_abs : AbsId → List AbsEntryFrac) (opaqueAdts : List TypeDeclId)
    (sglob : StaticGlobalSig Eff krate fd ctx) (Ω_sync Ω_mid : SymState)
    (env_exec : SymExecEnv ctx) (v : SymVal) (As : List RegionAbs)
    (xf : SymExecEnv ctx → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ Eff) (SymExecEnv ctx))
    (hwf_sync : ToAbsBackSyncWF opaqueAdts ctx sglob Ω_sync env_exec.vals Ω_mid.AbsIdFresh [] v As xf)
    (hnd : (As.map RegionAbs.id).Nodup) (hfresh : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    (hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω_mid.pushAbsList As)) (hmut' : MutLoanSlotTyCoherent env L U (Ω_mid.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω_mid.pushAbsList As).allLoans))
    (hloans_init : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (hF_none : ∀ A ∈ As, F_abs A.id = List.replicate A.entries.length .none)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv ctx → IProp GF) :
    ⊢@{IProp GF}
      (InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_mid env_exec -∗
       NaPool γt (↑unsyncN) -∗
       ToAbsBackSyncHeld opaqueAdts env ctx bridge L γt slotRes U sglob Ω_sync env_exec.vals As v -∗
       _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
       |={⊤}=> ∃ (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw : LLBC.Loan → LLBC.Loan),
         ⌜env'.vals = env_exec.vals ∧ (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
           Function.Injective sw ∧ (∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
           (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧ (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
           (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           ectx'.edgeRes = ectx.edgeRes ∧ (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
         NaPool γt (↑unsyncN) ∗
         InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs (Ω_mid.pushAbsList As) env' ∗
         Ψ env') :=
  InterpAbsDag_of_toAbsBackSync hwf_sync hnd hfresh hno_child hcoh' hmut' hsr' hloans_init hF_none TermPost Ψ

end SilentCanaries

end Aeneas.IrisWP
