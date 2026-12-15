import Proofs.Aeneas.Elab.TranslateBodyExtract
import Proofs.Aeneas.Sym.Checker.JoinCollapse
import Proofs.Aeneas.Sym.Checker.SolveStateRel
import Proofs.Aeneas.Sym.Checker.LoopAndPostReorg
import Proofs.Aeneas.Sym.Checker.DagOutlivesPrep

/-!
# Computable Loop Invariant, `JoinBranches`, & DAG Function Wrapper (`Aeneas.Elab.TranslateLoopsCore`)

Companion module to `M76` (`Proofs/Aeneas/Elab/TranslateDagAndLoops.lean`), providing **100%
computable** (`0` `noncomputable`, `0` `Classical.propDecidable`) combinators and certificates
across `JoinCollapse`, `SolveStateRel`, `LoopAndPostReorg`, and `DagOutlivesPrep`:

1. **Section 1 — Certified `JoinBranches` `ITree` Alignment**:
   - `extractStateRelStepPureITree?` / `extractStateRelTracePureITree?` / `_sound` (100% computable
     `StateRelWithEnv` extractor covering 26/27 `StateRelStep` constructors without `Classical.propDecidable`).
   - Higher-order `extractJoinBranchesWithITree?` / `_sound`, computable `extractJoinBranchesITree?` / `_sound`,
     and `solveAndExtractJoinBranchesITree?` / `_sound` (pairing `joinBranchList?` with executable
     `StateRelWithEnv` transformers and `JoinBranches` soundness), plus the `Prop`-level bridge
     `checkJoinBranchesWithEnv?_sound_itree` for `.splitProjAdt` traces via `extractStateRelTraceITree?`.
2. **Section 2 — Certified `.tau`-Guarded `ITree.loop` & Post-Reorg Combinators**:
   - `extractPostReorgITree?` / `_sound`, `extractBreakPostReorgITree?` / `_sound`,
     `extractPreReorgForLoanITree?` / `_sound`, `extractClearLoansAtPlaceITree?` / `_sound`,
     `extractEndDeadBorrowsInPlaceITree?` / `_sound`, and `extractReturnTeardownITree?` / `_sound`
     (`ReturnTeardownITree` for `Return` `.symB` enum teardown).
   - `mkLoopStepITree` / `_sound`, `mkLoopAndContITree` / `_sound`, and higher-order
     `extractLoopFromCertifiedInvWithITree?` / `extractLoopFromCertifiedInvITree?` wiring
     4-pass `synthesizeLoopInvariant?` (`CertifiedLoopInvariant`) + `LoopContRefines` directly
     to `SymEval.loop` and `Aeneas.ITree.loop`.
3. **Section 3 — Signature-Only `InferRemSlots`, `InitSymDag` / `FinalSymDag`, & Function Packagers**:
   - `initDagFnEntry?` / `_sound`, computable `extractFinalSymDagWithITree?` / `extractFinalSymDagITree?`,
     higher-order computable `certifyDagFnFromBodyExtractor?` & `certifyDagFnFromSymBodyCert?`
     (`BorrowChecksCharonGen`), and `certifyDagDropGlueFromExtractor?` / `certifyDagDropGlueFromCert?`
     (`BorrowChecksDropGlue`).
4. **Section 4 — Kernel-Checked `by cbv` & Structural Sanity Canaries (`0` banned tokens)**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Computable `StateRel` & `JoinBranches` `ITree` Alignment -/

section JoinBranchesITree

private def tlcExtractToAbsBackSyncAux? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    Nat → SymVal → List RegionAbs → (forbiddenIds : List AbsId := []) →
    Option (List RegionAbs × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
  | 0, _, _, _ => none
  | fuel' + 1, v, As, forbiddenIds =>
    match v with
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
    | .bot _ | .sym _ _ | .ignored _ | .borrowFake _ => some (As, fun env => pure env)
    | .borrowRes _ _ => none
    | .loanShr _ snap =>
      if snap.hasMutOrResBorrows || !snap.hasNoSymB then none
      else match As with
      | _ :: rest => some (rest, fun env => pure env)
      | [] => none
    | .borrowShr _ _ | .loanMut _ _ =>
      match As with
      | _ :: rest => some (rest, fun env => pure env)
      | [] => none
    | .symB σ ty =>
      match As with
      | A :: rest =>
        some (rest, fun env => match env.vals σ ty with
          | none => Aeneas.ITree.ub "missing ToAbs symB value"
          | some a =>
            pure (env.insertBack A.id fun _ =>
              pure (ty.projRegions.foldl (fun acc r =>
                match ty.giveBackSlotTy? [r] with
                | some ty_r =>
                  match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
                  | some a_r => acc.insert (.proj σ r) ty_r a_r
                  | none => acc
                | none => acc) (SlotValMap.empty ctx))))
      | [] => none
    | .box inner => tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' inner As forbiddenIds
    | .borrowMut ℓ inner =>
      match As with
      | A :: rest =>
        match A.entries with
        | .borrowMut _ (.ignored ty) :: subEntries =>
          if inner.hasNoLoansOrBorrows then
            if (boxDerefPtrPlacesInVal inner).isEmpty &&
               dagPrep_canEvalFn krate opaqueAdts Ω ctx.aliasFuel 32 inner ty then
              let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 inner ty
              some (rest, fun env => match valOf env with
                | some a => pure (env.insertBack A.id (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)))
                | none => Aeneas.ITree.ub "missing ToAbs mutBorrow value")
            else none
          else match inner with
          | .loanMut ℓ_in ty' =>
            if ty' == ty then
              some (rest, fun env =>
                let env₁ :=
                  if ty.hasBorrows then
                    if Ω.abs.any (fun A => A.containsLoanMut ℓ) then env.aliasInnerLoan ℓ_in ℓ
                    else env.mintFreshLoan (Ω.allLoans.filter (· != ℓ_in)) ℓ_in
                  else env
                pure (env₁.insertBack A.id fun m_in =>
                  match m_in.getTyped? (.loan ℓ_in) ty with
                  | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
                  | none => Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"))
            else none
          | .borrowMut ℓ_in inner' =>
            match hstrip : ty.stripPatterns, subEntries with
            | .ref ρ_o τ_o .Mut, .borrowMut ℓ_in' (.ignored ty_in) :: _ =>
              if ℓ_in' == ℓ_in && (ty_in.eraseSlotTy == τ_o.eraseSlotTy) then
                let tmpId := ((Ω.abs.map RegionAbs.id ++ forbiddenIds).foldl max A.id) + 1
                let As_in : List RegionAbs := [{ id := tmpId, regions := A.regions, entries := subEntries }]
                match tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner') As_in (A.id :: forbiddenIds) with
                | some ([], xf_in) =>
                  some (rest, fun env => do
                    let env₁ ← xf_in env
                    let f_in : LocalBackClosure ctx := fun m_in =>
                      As_in.foldl (fun accM A_i => do
                        let m_acc ← accM
                        let m_a ← env₁.backs A_i.id (m_acc.union m_in)
                        pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
                    let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
                    pure (env₂.insertBack A.id fun m_in => do
                      let m_out_in ← f_in m_in
                      match m_out_in.getTyped? (.loan ℓ_in) τ_o with
                      | some a =>
                        let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
                        let a_outer : ctx.carrier ty :=
                          ctx.castOfStripPatterns ty (cast (congrArg ctx.carrier hstrip.symm) a_ref)
                        pure (m_out_in.insert (.loan ℓ) ty a_outer)
                      | none => Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"))
                | _ => none
              else none
            | _, _ => none
          | _ => none
        | _ => none
      | [] => none
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      tlcExtractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs As forbiddenIds
where
  tlcExtractToAbsBackSyncListAux? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (fuel' : Nat) :
      List SymVal → List RegionAbs → List AbsId →
      Option (List RegionAbs × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
    | [], As, _ => some (As, fun env => pure env)
    | f :: fs, As, forbiddenIds =>
      match tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f As forbiddenIds with
      | none => none
      | some (As₁, xf₁) =>
        let consumedIds := (As.take (As.length - As₁.length)).map RegionAbs.id
        (tlcExtractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs As₁ (consumedIds ++ forbiddenIds)).map fun (As₂, xf₂) =>
          (As₂, fun env => xf₁ env >>= xf₂)

mutual
  private inductive TlcAbsTreeShape (krate : Crate) (opaqueAdts : List TypeDeclId) :
      SymVal → List RegionAbs → Prop where
    | empty {v : SymVal} (hplain : v.hasNoLoansOrBorrows = true) :
        TlcAbsTreeShape krate opaqueAdts v []
    | borrowFake (ty : SymTy) :
        TlcAbsTreeShape krate opaqueAdts (.borrowFake ty) []
    | box {v : SymVal} {As : List RegionAbs} (h : TlcAbsTreeShape krate opaqueAdts v As) :
        TlcAbsTreeShape krate opaqueAdts (.box v) As
    | container {v : SymVal} {fs : List SymVal} {As : List RegionAbs}
        (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
          (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
        (hlist : TlcAbsListShape krate opaqueAdts fs As) :
        TlcAbsTreeShape krate opaqueAdts v As
    | sharedBorrow (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        TlcAbsTreeShape krate opaqueAdts (.borrowShr ℓ ty) [{ id := aid, regions, entries := [.borrowShr ℓ ty] }]
    | sharedLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal) :
        TlcAbsTreeShape krate opaqueAdts (.loanShr ℓ snap) [{ id := aid, regions, entries := [.loanShr ℓ snap] }]
    | mutLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        TlcAbsTreeShape krate opaqueAdts (.loanMut ℓ ty) [{ id := aid, regions, entries := [.loanMut ℓ ty] }]
    | mutBorrow {ℓ : LLBC.Loan} {v : SymVal} {As : List RegionAbs} (aid : AbsId)
        (regions : List RegionVar) (ty : SymTy)
        (hinner : TlcAbsTreeShape krate opaqueAdts v As) :
        TlcAbsTreeShape krate opaqueAdts (.borrowMut ℓ v)
          [{ id := aid, regions, entries := .borrowMut ℓ (.ignored ty) :: As.flatMap RegionAbs.entries }]
    | symB (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy) :
        TlcAbsTreeShape krate opaqueAdts (.symB σ ty)
          [{ id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }]

  private inductive TlcAbsListShape (krate : Crate) (opaqueAdts : List TypeDeclId) :
      List SymVal → List RegionAbs → Prop where
    | nil : TlcAbsListShape krate opaqueAdts [] []
    | cons {f : SymVal} {fs : List SymVal} {As₁ As₂ : List RegionAbs}
        (hd : TlcAbsTreeShape krate opaqueAdts f As₁)
        (tl : TlcAbsListShape krate opaqueAdts fs As₂) :
        TlcAbsListShape krate opaqueAdts (f :: fs) (As₁ ++ As₂)
end

mutual
  private theorem tlcToAbs_to_shape {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As → TlcAbsTreeShape krate opaqueAdts v As
    | _, _, .empty hp => .empty hp
    | _, _, .borrowFake ty => .borrowFake ty
    | _, _, .box h => .box (tlcToAbs_to_shape h)
    | _, _, .container hfs hl => .container hfs (tlcToAbsList_to_shape hl)
    | _, _, .sharedBorrow aid regs ℓ ty _ => .sharedBorrow aid regs ℓ ty
    | _, _, .sharedLoan aid regs ℓ snap _ _ => .sharedLoan aid regs ℓ snap
    | _, _, .mutLoan aid regs ℓ ty _ => .mutLoan aid regs ℓ ty
    | _, _, .mutBorrow aid regs ty hi _ _ _ => .mutBorrow aid regs ty (tlcToAbs_to_shape hi)
    | _, _, .symB aid regs σ ty _ _ _ => .symB aid regs σ ty

  private theorem tlcToAbsList_to_shape {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts fs As → TlcAbsListShape krate opaqueAdts fs As
    | _, _, .nil => .nil
    | _, _, .cons hd tl _ => .cons (tlcToAbs_to_shape hd) (tlcToAbsList_to_shape tl)
end

private theorem tlcHasNoLB_forall {fs : List SymVal}
    (hp : (SymVal.tuple fs).hasNoLoansOrBorrows = true) :
    ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
  simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
    Bool.and_eq_true, Bool.not_eq_true'] at hp
  have h1 : f.hasLoans = false := by
    cases hfl : f.hasLoans with
    | false => rfl
    | true =>
      have hany : (fs.attach.any fun x => SymVal.hasLoans x.val) = true :=
        (List.any_eq_true (p := fun x : {x // x ∈ fs} => SymVal.hasLoans x.val)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
      rw [hany] at hp; cases hp.1
  have h2 : f.hasBorrows = false := by
    cases hfb : f.hasBorrows with
    | false => rfl
    | true =>
      have hany : (fs.attach.any fun x => SymVal.hasBorrows x.val) = true :=
        (List.any_eq_true (p := fun x : {x // x ∈ fs} => SymVal.hasBorrows x.val)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
      rw [hany] at hp; cases hp.2
  simp [SymVal.hasNoLoansOrBorrows, h1, h2]

private theorem tlcShape_nil_of_hasNoLB {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ {v : SymVal} {As : List RegionAbs},
      v.hasNoLoansOrBorrows = true → TlcAbsTreeShape krate opaqueAdts v As → As = [] := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    intro As _ hsh; cases hsh with | empty _ => rfl | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | borrowFake _ =>
    intro As _ hsh; cases hsh with | empty _ => rfl | borrowFake _ => rfl | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | borrowShr _ _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowMut _ _ | symB _ _ =>
    intro As hp _; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
  | box inner ih =>
    intro As hp hsh
    have hp' : inner.hasNoLoansOrBorrows = true := by
      simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
    cases hsh with
    | empty _ => rfl
    | box h => exact ih hp' h
    | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro As hp hsh
    cases hsh with
    | empty _ => rfl
    | container hfs hl =>
      have hps : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := by
        rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          first
          | (cases h; exact tlcHasNoLB_forall (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp))
          | cases h
      have hmem : ∀ (xs : List SymVal) {AsL : List RegionAbs},
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true → ∀ As', TlcAbsTreeShape krate opaqueAdts f As' → As' = []) →
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true) →
          TlcAbsListShape krate opaqueAdts xs AsL → AsL = [] := by
        intro xs; induction xs with
        | nil => intro _ _ _ hls; cases hls; rfl
        | cons x xs' ihL =>
          intro AsL ihX hpx hls
          cases hls with
          | cons hd tl =>
            rw [ihX x (.head _) (hpx x (.head _)) _ hd,
                ihL (fun g hg => ihX g (.tail _ hg)) (fun g hg => hpx g (.tail _ hg)) tl, List.nil_append]
      rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | (cases h; exact hmem fs (fun f hf hp' As' hsh' => ih f hf hp' hsh') hps hl) | cases h

private theorem tlcShape_mutBorrow_inner_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ℓ : LLBC.Loan} {v : SymVal} {As : List RegionAbs}
    (h : TlcAbsTreeShape krate opaqueAdts (.borrowMut ℓ v) As) :
    ∃ aid regs ty As_sub, As = [{ id := aid, regions := regs, entries := .borrowMut ℓ (.ignored ty) :: As_sub.flatMap RegionAbs.entries }] ∧
      TlcAbsTreeShape krate opaqueAdts v As_sub := by
  cases h with
  | empty hp => simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hp
  | container hfs _ => rcases hfs with h1 | ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1
  | mutBorrow aid regs ty hi => exact ⟨aid, regs, ty, _, rfl, hi⟩

private theorem tlcExtractToAbsBackSyncAux?_of_plain_rem {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As₂ : List RegionAbs) (es₂ rest : List (List AbsProjEntry))
      (forbiddenIds : List AbsId),
      v.hasNoLoansOrBorrows = true →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v es₂ = some rest →
      rest = es₂ ∧ tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As₂ forbiddenIds = some (As₂, fun env => pure env)
  | 0, _, _, _, _, _, _, h => by simp [dagPrep_toAbsBackSyncRem?] at h
  | fuel' + 1, v, As₂, es₂, rest, forbiddenIds, hp, h => by
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
      simp only [dagPrep_toAbsBackSyncRem?, Option.some.injEq] at h
      exact ⟨h.symm, rfl⟩
    | borrowMut _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | borrowFake _ | symB _ _ =>
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
    | box inner =>
      have hp' : inner.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
      exact tlcExtractToAbsBackSyncAux?_of_plain_rem ctx fuel' inner As₂ es₂ rest forbiddenIds hp' h
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      have hp' : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true :=
        tlcHasNoLB_forall (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp)
      clear hp
      dsimp only [dagPrep_toAbsBackSyncRem?] at h
      dsimp only [tlcExtractToAbsBackSyncAux?]
      induction fs generalizing es₂ rest As₂ forbiddenIds with
      | nil =>
        simp only [List.foldlM_nil, pure, Option.some.injEq] at h
        exact ⟨h.symm, rfl⟩
      | cons f fs' ihL =>
        rw [List.foldlM_cons] at h; dsimp only [bind, Option.bind] at h
        cases hm : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f es₂ with
        | none => rw [hm] at h; cases h
        | some mid =>
          rw [hm] at h
          obtain ⟨hmid, hex1⟩ := tlcExtractToAbsBackSyncAux?_of_plain_rem ctx fuel' f As₂ es₂ mid forbiddenIds (hp' f (.head _)) hm
          rw [hmid] at h
          obtain ⟨rfl, hex2⟩ := ihL As₂ es₂ rest forbiddenIds h (fun g hg => hp' g (.tail _ hg))
          refine ⟨rfl, ?_⟩
          simp [tlcExtractToAbsBackSyncAux?.tlcExtractToAbsBackSyncListAux?, hex1, hex2]

private theorem tlcExtractToAbsBackSyncAux?_sound_shape {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob) :
    ∀ (fuel : Nat) (v : SymVal) (As₁ As₂ : List RegionAbs) (es₂ rest : List (List AbsProjEntry))
      (forbiddenIds : List AbsId),
      TlcAbsTreeShape krate opaqueAdts v As₁ →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
        (As₁.map RegionAbs.entries ++ es₂) = some rest →
      rest = es₂ ∧ ∃ xf,
        tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v (As₁ ++ As₂) forbiddenIds = some (As₂, xf) ∧
        ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf
  | 0, _, _, _, _, _, _, _, hok => by simp [dagPrep_toAbsBackSyncRem?] at hok
  | fuel' + 1, v, As₁, As₂, es₂, rest, forbiddenIds, hsh, hok => by
    cases hsh with
    | empty hp =>
      simp only [List.map_nil, List.nil_append] at hok ⊢
      obtain ⟨rfl, hex⟩ := tlcExtractToAbsBackSyncAux?_of_plain_rem ctx (fuel' + 1) v As₂ es₂ rest forbiddenIds hp hok
      exact ⟨rfl, _, hex, .empty hp⟩
    | borrowFake ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_nil, List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .borrowFake ty⟩
    | box hinner =>
      dsimp only [dagPrep_toAbsBackSyncRem?, tlcExtractToAbsBackSyncAux?] at hok ⊢
      obtain ⟨rfl, xf, hex, hsync⟩ := tlcExtractToAbsBackSyncAux?_sound_shape ctx hsglob fuel' _ As₁ As₂ es₂ rest forbiddenIds hinner hok
      exact ⟨rfl, xf, hex, .box hsync⟩
    | container hfs hl =>
      have aux : ∀ (fs : List SymVal) (AsL AsR : List RegionAbs)
          (es₂' rest' : List (List AbsProjEntry)) (fids : List AbsId),
          TlcAbsListShape krate opaqueAdts fs AsL →
          fs.foldlM (fun acc f => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f acc)
            (AsL.map RegionAbs.entries ++ es₂') = some rest' →
          rest' = es₂' ∧ ∃ xf,
            tlcExtractToAbsBackSyncAux?.tlcExtractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs (AsL ++ AsR) fids =
              some (AsR, xf) ∧
            ToAbsListBackSync krate opaqueAdts ctx sglob Ω fs AsL xf := by
        intro fs
        induction fs with
        | nil =>
          intro AsL AsR es₂' rest' _ hls hfl
          cases hls
          simp only [List.foldlM_nil, pure, List.map_nil, List.nil_append, Option.some.injEq] at hfl
          exact ⟨hfl.symm, _, rfl, .nil⟩
        | cons f fs' ih_fs =>
          intro AsL AsR es₂' rest' fids hls hfl
          cases hls with
          | @cons _ _ Ahd Atl hd tl =>
            rw [List.foldlM_cons] at hfl; dsimp only [bind, Option.bind] at hfl
            simp only [List.map_append, List.append_assoc] at hfl
            cases hm : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f
                (Ahd.map RegionAbs.entries ++ (Atl.map RegionAbs.entries ++ es₂')) with
            | none => rw [hm] at hfl; cases hfl
            | some mid =>
              rw [hm] at hfl
              obtain ⟨hmid, xf₁, hex₁, hs₁⟩ := tlcExtractToAbsBackSyncAux?_sound_shape ctx hsglob fuel' f Ahd (Atl ++ AsR)
                (Atl.map RegionAbs.entries ++ es₂') mid fids hd hm
              rw [hmid] at hfl
              let cIds := ((Ahd ++ (Atl ++ AsR)).take ((Ahd ++ (Atl ++ AsR)).length - (Atl ++ AsR).length)).map RegionAbs.id
              obtain ⟨rfl, xf₂, hex₂, hs₂⟩ := ih_fs Atl AsR es₂' rest' (cIds ++ fids) tl hfl
              refine ⟨rfl, _, ?_, .cons hs₁ hs₂⟩
              have hex₁' : tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f (Ahd ++ Atl ++ AsR) fids = some (Atl ++ AsR, xf₁) := by
                simpa [List.append_assoc] using hex₁
              have hcEq : ((Ahd ++ Atl ++ AsR).take ((Ahd ++ Atl ++ AsR).length - (Atl ++ AsR).length)).map RegionAbs.id = cIds := by
                simp only [cIds, List.append_assoc]
              dsimp only [tlcExtractToAbsBackSyncAux?.tlcExtractToAbsBackSyncListAux?]
              rw [hex₁']; dsimp only; rw [hcEq, hex₂]; rfl
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inl rfl) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inl ⟨_, _, _, rfl⟩)) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inr (.inl ⟨_, rfl⟩))) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inr (.inr ⟨_, rfl⟩))) hlist⟩
    | sharedBorrow aid regs ℓ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .sharedBorrow aid regs ℓ ty⟩
    | sharedLoan aid regs ℓ snap =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hok
      split at hok <;> try contradiction
      rename_i hno
      simp only [Option.some.injEq] at hok
      have hno1 : snap.hasMutOrResBorrows = false := by cases hm : snap.hasMutOrResBorrows <;> simp_all
      have hno2 : snap.hasNoSymB = true := by cases hsb : snap.hasNoSymB <;> simp_all
      exact ⟨hok.symm, _, by simp [tlcExtractToAbsBackSyncAux?, hno1, hno2], .sharedLoan aid regs ℓ snap hno1 hno2⟩
    | mutLoan aid regs ℓ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .mutLoan aid regs ℓ ty⟩
    | symB aid regs σ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .symB aid regs σ ty⟩
    | @mutBorrow ℓ inner As_sub aid regs ty hinner =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hok
      by_cases hpl : inner.hasNoLoansOrBorrows = true
      · simp only [hpl, ↓reduceIte] at hok
        split at hok <;> try contradiction
        rename_i hbc; simp only [Bool.and_eq_true] at hbc
        simp only [Option.some.injEq] at hok; subst hok
        have hnil := tlcShape_nil_of_hasNoLB hpl hinner
        subst hnil
        have hval := evalSymValFn?_spec hsglob hbc.2
        refine ⟨rfl, _, ?_, .mutBorrowPlain aid regs ℓ inner ty
          (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 inner ty)
          hpl hbc.1 (fun env a => hval env.vals a)⟩
        simp [tlcExtractToAbsBackSyncAux?, hpl, hbc.1, hbc.2]; rfl
      · have hplF : inner.hasNoLoansOrBorrows = false := Bool.eq_false_iff.mpr hpl
        simp only [hplF, Bool.false_eq_true, ↓reduceIte] at hok
        cases inner with
        | loanMut ℓ_in ty' =>
          dsimp only at hok
          split at hok <;> try contradiction
          rename_i htyEq; simp only [beq_iff_eq] at htyEq; subst htyEq
          simp only [Option.some.injEq] at hok; subst hok
          cases hinner with
          | empty hp => simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hp
          | container hfs _ => rcases hfs with h1 | ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1
          | mutLoan aid₀ regs₀ =>
            refine ⟨rfl, _, ?_, .mutBorrowLoan aid regs ℓ ℓ_in ty'⟩
            simp [tlcExtractToAbsBackSyncAux?, hplF]; rfl
        | borrowMut ℓ_in inner' =>
          obtain ⟨_, _, ty_in, As_sub₂, hAsSub, hinner₂⟩ := tlcShape_mutBorrow_inner_eq hinner
          have hsub_eq : As_sub.flatMap RegionAbs.entries =
              .borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries := by
            rw [hAsSub]; simp
          cases hstrip : ty.stripPatterns with
          | ref ρ_o τ_o rk_o =>
            cases rk_o with
            | Shared => simp [hstrip, hsub_eq] at hok
            | Mut =>
              have htyEr : ty_in.eraseSlotTy = τ_o.eraseSlotTy := by
                by_cases he : ty_in.eraseSlotTy = τ_o.eraseSlotTy
                · exact he
                · simp [hstrip, hsub_eq, he] at hok
              simp [hstrip, hsub_eq, htyEr] at hok
              cases hrec' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                  (.borrowMut ℓ_in inner') [.borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries] with
              | none => rw [hrec'] at hok; cases hok
              | some recOut =>
                rw [hrec'] at hok
                cases recOut with
                | cons _ _ => cases hok
                | nil =>
                  simp only [Option.some.injEq] at hok; subst hok
                  let tmpId := ((Ω.abs.map RegionAbs.id ++ forbiddenIds).foldl max aid) + 1
                  let As_in : List RegionAbs :=
                    [{ id := tmpId, regions := regs,
                       entries := .borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries }]
                  have hrem_in : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                      (.borrowMut ℓ_in inner') (As_in.map RegionAbs.entries ++ []) = some [] := by
                    simpa [As_in] using hrec'
                  obtain ⟨_, xf_in, hex_in, hsync_in⟩ := tlcExtractToAbsBackSyncAux?_sound_shape ctx hsglob fuel'
                    (.borrowMut ℓ_in inner') As_in [] [] [] (aid :: forbiddenIds) (.mutBorrow tmpId regs ty_in hinner₂) hrem_in
                  simp only [List.append_nil] at hex_in
                  have hflat : As_sub.flatMap RegionAbs.entries = As_in.flatMap RegionAbs.entries := by
                    simp [hAsSub, As_in]
                  have hsync : ToAbsBackSync krate opaqueAdts ctx sglob Ω
                      (.borrowMut ℓ (.borrowMut ℓ_in inner'))
                      [{ id := aid, regions := regs,
                         entries := .borrowMut ℓ (.ignored ty) :: As_in.flatMap RegionAbs.entries }]
                      _ :=
                    ToAbsBackSync.mutBorrowNested aid regs ℓ ℓ_in ty ρ_o τ_o hstrip inner' As_in
                      (List.any_eq_true.mpr ⟨_, List.mem_singleton.mpr rfl,
                        List.any_eq_true.mpr ⟨_, List.mem_cons_self, by simp⟩⟩)
                      ⟨_, List.mem_singleton.mpr rfl, .ignored ty_in, ty_in, List.mem_cons_self, rfl, htyEr⟩
                      xf_in hsync_in
                  rw [← hflat] at hsync
                  refine ⟨rfl, _, ?_, hsync⟩
                  simp only [tlcExtractToAbsBackSyncAux?, hplF, Bool.false_eq_true, ↓reduceIte, List.cons_append,
                    List.nil_append, hsub_eq]
                  split
                  · next ρ₁ τ₁ ℓ₁ ty₁ tail₁ heq₁ heq₂ =>
                    rw [hstrip] at heq₁; cases heq₁; cases heq₂
                    simp only [beq_self_eq_true, htyEr, Bool.and_self, ↓reduceIte]
                    have hex_in' := hex_in
                    dsimp only [As_in] at hex_in'
                    rw [hex_in']
                    dsimp only [As_in]
                    rfl
                  · next hno =>
                    exact False.elim (hno ρ_o τ_o ℓ_in ty_in _ hstrip rfl)
          | _ => simp [hstrip, hsub_eq] at hok
        | _ => simp at hok

private theorem tlcExtractToAbsBackSyncAux?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    {fuel : Nat} {v : SymVal} {As₁ As₂ : List RegionAbs} {es₂ rest : List (List AbsProjEntry)}
    (hto : ToAbs krate opaqueAdts v As₁)
    (hok : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
      (As₁.map RegionAbs.entries ++ es₂) = some rest)
    (forbiddenIds : List AbsId := []) :
    ∃ xf,
      tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v (As₁ ++ As₂) forbiddenIds = some (As₂, xf) ∧
      ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf :=
  (tlcExtractToAbsBackSyncAux?_sound_shape ctx hsglob fuel v As₁ As₂ es₂ rest forbiddenIds (tlcToAbs_to_shape hto) hok).2

/-- 100% computable guard matching `dagPrep_stateRelStepWithEnvOk` on all steps except `.splitProjAdt`
    (which upstream `splitProjAdtBackWrap` makes noncomputable via `Classical.propDecidable`). -/
def tlcStateRelStepPureOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) (step : StateRelStep) : Bool :=
  match step with
  | .splitProjAdt _ _ => false
  | _ => dagPrep_stateRelStepWithEnvOk krate opaqueAdts aliasFuel fd Ω step

/-- 100% computable single-step `StateRel` `SymExecEnv` transformer extractor (covers 26/27 constructors). -/
def extractStateRelStepPureITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (step : StateRelStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  if !tlcStateRelStepPureOk krate opaqueAdts ctx.aliasFuel fd Ω step then none
  else match applyStateRelStep? krate opaqueAdts Ω step with
  | none => none
  | some Ω' =>
    match step with
    | .weakenToBot _ _ | .moveToAnon _ _ _ | .eraseAnon _ | .eraseAllAnons
    | .splitProjTuple _ _ | .splitProjRegions _ _ _ _
    | .absEndSharedLoanDrop _ _ | .absEndDupSharedBorrow _ _
    | .absPerm _ _ | .pushEmptyAbs _ _ =>
      some (Ω', fun env => pure env)
    | .freshSharedBorrow h _ _ ty =>
      match h.read? Ω with
      | some (.loanShr _ snap) =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 snap ty
        some (Ω', fun env => match valOf env with
          | some _ => pure env
          | none => Aeneas.ITree.ub "freshSharedBorrow snapshot eval failed")
      | _ => none
    | .freshSharedLoan _ ℓ_new =>
      some (Ω', fun env => pure (env.mintFreshLoan Ω.allLoans ℓ_new))
    | .clearAbs aid =>
      some (Ω', execEndAbsBack ctx aid [] [] [])
    | .splitProjAdt _ _ => none
    | .valToSym h σ ty =>
      match h.read? Ω with
      | some v =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v ty
        some (Ω', fun env => match valOf env with
          | some a => pure (env.insertVal σ ty a)
          | none => Aeneas.ITree.ub "missing valToSym value")
      | none => none
    | .valToSymB h σ ty aid _ =>
      match h.read? Ω with
      | some v =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v ty
        some (Ω', fun env => match valOf env with
          | some a => pure ((env.insertVal σ ty a).insertBack aid (fun m => pure (valToSymBRelay opaqueAdts ctx σ ty v m)))
          | none => Aeneas.ITree.ub "missing valToSymB value")
      | none => none
    | .substSymB σ_new σ_old =>
      some (Ω', fun env => pure ((env.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old))
    | .substLoan ℓ_new ℓ_old =>
      some (Ω', fun env => pure (env.renameLoanKey Ω.allLoans ℓ_new ℓ_old))
    | .anonToAbs u aidBase regions =>
      match Ω.getAnon? u with
      | some v =>
        match toAbs? krate opaqueAdts aidBase regions v none with
        | some (As, _) =>
          match tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω 32 v As with
          | some ([], xf) => some (Ω', xf)
          | _ => none
        | none => none
      | none => none
    | .borToAbs h aidBase regions ty =>
      match h.read? Ω with
      | some v =>
        match toAbs? krate opaqueAdts aidBase regions v (some ty) with
        | some (As, _) =>
          match tlcExtractToAbsBackSyncAux? krate opaqueAdts ctx Ω 32 v As with
          | some ([], xf) => some (Ω', xf)
          | _ => none
        | none => none
      | none => none
    | .freshMutLoanAbs h ℓ_new aid _ ty? =>
      match h.read? Ω with
      | some v =>
        match ty?.orElse (fun _ => v.ty?) with
        | some ty =>
          let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v ty
          some (Ω', fun env => match valOf env with
            | some a => pure ((env.mintFreshLoan Ω.allLoans ℓ_new).insertBack aid
                (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ_new) ty a)))
            | none => Aeneas.ITree.ub "missing freshMutLoanAbs value")
        | none => none
      | none => none
    | .reborrowMutBorAbs h ℓ_new aid _ ty? =>
      match h.read? Ω with
      | some (.borrowMut ℓ₀ v) =>
        match ty?.orElse (fun _ => v.ty?) with
        | some ty =>
          some (Ω', fun env =>
            let env₀ := env.mintFreshLoan Ω.allLoans ℓ_new
            let env₁ :=
              if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
              else env₀
            pure (env₁.insertBack aid fun m_in =>
              match m_in.getTyped? (.loan ℓ_new) ty with
              | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ₀) ty a)
              | none => Aeneas.ITree.ub "missing reborrowMutBorAbs input"))
        | none => none
      | _ => none
    | .reborrowMutLoanAbs h ℓ_new aid _ =>
      match h.read? Ω with
      | some (.loanMut ℓ₀ ty) =>
        some (Ω', fun env =>
          let env₀ := env.mintFreshLoan Ω.allLoans ℓ_new
          let env₁ :=
            if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
            else env₀
          pure (env₁.insertBack aid fun m_in =>
            match m_in.getTyped? (.loan ℓ₀) ty with
            | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ_new) ty a)
            | none => Aeneas.ITree.ub "missing reborrowMutLoanAbs input"))
      | _ => none
    | .mergeAbs aid₁ aid₂ newAid | .mergeParentChild aid₁ aid₂ newAid =>
      match Ω'.findAbs? newAid with
      | some A_merged =>
        let childIds := ((Ω.abs.filter (fun B =>
          B.id != aid₁ && B.id != aid₂ &&
          (B.parents.contains aid₁ || B.parents.contains aid₂))).map RegionAbs.id).eraseDups
        let parentIds := match Ω.findAbs? aid₁, Ω.findAbs? aid₂ with
          | some A₁, some A₂ => ((A₁.parents ++ A₂.parents).filter (fun pid => pid != aid₁ && pid != aid₂)).eraseDups
          | _, _ => []
        some (Ω', fun env => pure (env.composeBacks aid₁ aid₂ newAid childIds parentIds (keepMergedNonEdge A_merged)))
      | none => none

/-- 100% computable `List StateRelStep` `SymExecEnv` transformer extractor (`extractStateRelTracePureITree?`). -/
def extractStateRelTracePureITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    List StateRelStep → Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
  | [] => if Ω.checkBoxDerefPtrsAlive 16 then some (Ω, fun env => pure env) else none
  | step :: rest =>
    match extractStateRelStepPureITree? krate opaqueAdts ctx Ω step with
    | none => none
    | some (Ω₁, xf₁) =>
      (extractStateRelTracePureITree? krate opaqueAdts ctx Ω₁ rest).map fun (Ω₂, xf₂) =>
        (Ω₂, fun env => xf₁ env >>= xf₂)

theorem extractStateRelStepPureITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractStateRelStepPureITree? krate opaqueAdts ctx Ω step = some (Ω', xf)) :
    StaticLoansMono Ω Ω' ∧ StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' xf := by
  dsimp only [extractStateRelStepPureITree?] at h
  split at h <;> try contradiction
  rename_i hok
  simp only [Bool.not_eq_true'] at hok
  cases hstep : applyStateRelStep? krate opaqueAdts Ω step with
  | none => rw [hstep] at h; cases h
  | some Ω₁ =>
    rw [hstep] at h; dsimp only at h
    have hrel := applyStateRelStep?_sound hstep
    have hmono : StaticLoansMono Ω Ω₁ := staticLoans_eq_imp_mono (dagPrep_stateRelStepRel_staticLoans_eq hrel)
    have hok' : dagPrep_stateRelStepWithEnvOk krate opaqueAdts ctx.aliasFuel fd Ω step = true := by
      cases hokb : tlcStateRelStepPureOk krate opaqueAdts ctx.aliasFuel fd Ω step with
      | false => exact False.elim (hok hokb)
      | true =>
        cases step with
        | splitProjAdt => simp [tlcStateRelStepPureOk] at hokb
        | _ => exact hokb
    cases hrel with
    | splitProjAdt => simp [tlcStateRelStepPureOk] at hok
    | valToSym h1 h2 h3 h4 h5 h6 h7 =>
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [dagPrep_stateRelStepWithEnvOk, h1, h7, Bool.and_eq_true] at hok'
      rcases hok' with ⟨⟨⟨⟨hbox, hcan⟩, hfd⟩, hinShr⟩, halive⟩
      have hval := evalSymValFn?_spec hsglob hcan
      exact ⟨hmono, .valToSym (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
        h1 h2 hbox ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive, dagPrep_valToSym_inShr_sound hinShr⟩
        h4 ⟨h5, hfd⟩ h6 h7 (fun env a => hval env.vals a)⟩
    | valToSymB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      rename_i Ω_mid h_hole v σ ty aid regions As
      have happ := hstep
      simp only [applyStateRelStep?, h1] at hstep
      split at hstep <;> try contradiction
      cases hto? : toAbs? krate opaqueAdts (aid + 1) [] v (some ty) <;>
        simp only [hto?, h16] at hstep <;> try contradiction
      rename_i pair; rcases pair with ⟨As', nextId⟩
      have hlast := congrArg (fun Ω'' : SymState => (Ω''.abs.getLast?).map RegionAbs.entries) (Option.some.inj hstep)
      simp only [SymState.pushAbs, List.getLast?_concat, Option.map_some, Option.some.injEq] at hlast
      have hflat : As'.flatMap RegionAbs.entries = As.flatMap RegionAbs.entries :=
        List.append_cancel_right hlast
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, h16, Bool.and_eq_true] at hok'
      rcases hok' with ⟨htyNoEr, ⟨⟨⟨⟨hbox, hcan⟩, hfd⟩, hbacked⟩, halive, hcomp'⟩⟩
      have hval := evalSymValFn?_spec hsglob hcan
      have hcomp : absListLoanCompat Ω_mid As = true := by
        simp only [absListLoanCompat, List.all_eq_true] at hcomp' ⊢
        intro A hA e he
        have he' : e ∈ As'.flatMap RegionAbs.entries := hflat ▸ List.mem_flatMap.mpr ⟨A, hA, he⟩
        obtain ⟨A', hA', heA'⟩ := List.mem_flatMap.mp he'
        exact hcomp' A' hA' e heA'
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .valToSymB (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
        h1 h2 ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h4 hbox h5 h6 h7 h8 h9 h10 h11 htyNoEr
        ⟨h12, hfd⟩ hbacked h13 h14 h15 h16 (fun env a => hval env.vals a) hcomp⟩
    | substSymB h1 h2 h3 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .substSymB h1 h2 h3⟩
    | anonToAbs h1 h2 h3 h4 =>
      rename_i u v aidBase regions As
      simp only [applyStateRelStep?, h1, h2] at hstep
      cases hto? : toAbs? krate opaqueAdts aidBase regions v none with
      | none => simp [hto?] at hstep
      | some pair =>
        rcases pair with ⟨As', nextId⟩; simp only [hto?] at hstep
        cases hfr? : As'.all (fun A => !Ω.hasAbsId A.id) with
        | false => simp [hfr?] at hstep
        | true =>
          simp only [hfr?, ↓reduceIte, Option.some.injEq] at hstep
          have hAs : As' = As := @List.append_cancel_left _ Ω.abs As' As
            (by simpa [SymState.pushAbsList] using congrArg SymState.abs hstep)
          subst hAs
          simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, Bool.and_eq_true] at hok'
          rcases hok' with ⟨hbox, hsyncSome, hcompat⟩
          obtain ⟨rest, hok''⟩ := Option.isSome_iff_exists.mp hsyncSome
          have hok''' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
              (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok''
          obtain ⟨xf', hex_to, hxf⟩ := tlcExtractToAbsBackSyncAux?_sound ctx hsglob (As₂ := []) h3 hok'''
          simp only [List.append_nil] at hex_to
          simp only [h1, hto?, hex_to, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hmono, .anonToAbs h1 hbox h2 h3 h4 hxf hcompat⟩
    | borToAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      rename_i Ω₂ h_bor v aidBase regions ty As
      simp only [applyStateRelStep?, h1, h2, h3, h4, h5, h6, h7] at hstep
      cases hto? : toAbs? krate opaqueAdts aidBase regions v (some ty) with
      | none => simp [hto?] at hstep
      | some pair =>
        rcases pair with ⟨As', nextId⟩; rw [h10] at hstep; simp only [hto?] at hstep
        cases hfr? : As'.all (fun A => !Ω.hasAbsId A.id) with
        | false => simp [hfr?] at hstep
        | true =>
          simp only [hfr?, ↓reduceIte, Bool.not_false, Bool.and_self, Option.some.injEq] at hstep
          have hAs : As' = As := @List.append_cancel_left _ Ω₂.abs As' As
            (by simpa [SymState.pushAbsList] using congrArg SymState.abs hstep)
          subst hAs
          simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, h10, Bool.and_eq_true] at hok'
          rcases hok' with ⟨⟨⟨hbox, hfd⟩, hbacked⟩, ⟨halive, hsyncSome⟩, hcompat⟩
          obtain ⟨rest, hok''⟩ := Option.isSome_iff_exists.mp hsyncSome
          have hok''' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
              (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok''
          obtain ⟨xf', hex_to, hxf⟩ := tlcExtractToAbsBackSyncAux?_sound ctx hsglob (As₂ := []) h8 hok'''
          simp only [List.append_nil] at hex_to
          simp only [h1, hto?, hex_to, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hmono, .borToAbs h1 hbox h2 h3 h4 ⟨h5, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h6
            ⟨h7, hfd⟩ hbacked h8 h9 h10 hxf hcompat⟩
    | freshMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      simp only [dagPrep_stateRelStepWithEnvOk, h1, h5, h11, Bool.and_eq_true] at hok'
      rcases hok' with ⟨⟨⟨hbox, hcan⟩, hfd⟩, halive⟩
      have hval := evalSymValFn?_spec hsglob hcan
      dsimp only at h; rw [h1] at h; dsimp only at h; rw [h5] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .freshMutLoanAbs (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
        h1 h2 ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h4 hbox h5 h6 ⟨h7, hfd⟩
        h8 h9 h10 h11 (fun env a => hval env.vals a)⟩
    | reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      rename_i _ _ _ _ v₀ _ _ ty? ty
      simp only [dagPrep_stateRelStepWithEnvOk, h1, h4, Bool.and_eq_true] at hok'
      have h4' : ty?.orElse (fun _ => v₀.ty?) = some ty := h4
      simp only [h1, h4', Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 hok'.1 h8 h9 h10 hok'.2⟩
    | reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 =>
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8⟩
    | mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      rename_i A₁ A₂ A_merged
      have hfNew : ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.AbsIdFresh A_merged.id := by
        rintro ⟨B, hB, hBid⟩
        simp only [SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
        rcases hB with ⟨B₁, ⟨B₂, ⟨B₃, hB₃, rfl⟩, rfl⟩, rfl⟩
        exact h7 ⟨B₃, hB₃, hBid⟩
      have hfind := SymState.findAbs?_pushAbs_self hfNew
      simp only [dagPrep_stateRelStepWithEnvOk, h1, h2, hstep, hfind, Bool.and_eq_true] at hok'
      rcases hok' with ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
      have hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents := fun hne => by
        have hcF : A₁.canEnd = false := by cases hc : A₁.canEnd <;> simp [hc] at hne; rfl
        rw [hcF] at hc5
        simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
          List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc5
        exact ⟨hc5.1.1, hc5.1.2, hc5.2⟩
      have hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents := fun hne => by
        have hcF : A₂.canEnd = false := by cases hc : A₂.canEnd <;> simp [hc] at hne; rfl
        rw [hcF] at hc6
        simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
          List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc6
        exact ⟨hc6.1.1, hc6.1.2, hc6.2⟩
      simp only [hfind, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .mergeAbs h1 h2 (.mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
        hc1 hc2 hc3 (by cases hA : A₁.canEnd <;> cases hB : A₂.canEnd <;> simp_all) hnonEnd₁ hnonEnd₂ hc7⟩
    | mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      rename_i A₁ A₂ A_merged
      have hfNew : ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.AbsIdFresh A_merged.id := by
        rintro ⟨B, hB, hBid⟩
        simp only [SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
        rcases hB with ⟨B₁, ⟨B₂, ⟨B₃, hB₃, rfl⟩, rfl⟩, rfl⟩
        exact h10 ⟨B₃, hB₃, hBid⟩
      have hfind := SymState.findAbs?_pushAbs_self hfNew
      simp only [dagPrep_stateRelStepWithEnvOk, h1, h2, hstep, hfind, Bool.and_eq_true] at hok'
      rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩
      have hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents := fun hne => by
        have hcF : A₁.canEnd = false := by cases hc : A₁.canEnd <;> simp [hc] at hne; rfl
        rw [hcF] at hc7
        simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
          List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc7
        exact ⟨hc7.1.1, hc7.1.2, hc7.2⟩
      have hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents := fun hne => by
        have hcF : A₂.canEnd = false := by cases hc : A₂.canEnd <;> simp [hc] at hne; rfl
        rw [hcF] at hc8
        simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
          List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc8
        exact ⟨hc8.1.1, hc8.1.2, hc8.2⟩
      simp only [hfind, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .mergeParentChild h1 h2 (.mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
        hc1 hc2 hc3 hc4 hc5 (by cases hA : A₁.canEnd <;> cases hB : A₂.canEnd <;> simp_all) hnonEnd₁ hnonEnd₂ hc9⟩
    | substLoan h1 h2 h3 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .substLoan h1 h2 h3⟩
    | weakenToBot h1 h2 h3 h4 h5 h6 =>
      rename_i h_hole _ _
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      simp only [dagPrep_stateRelStepWithEnvOk, hstep] at hok'
      cases h_hole with
      | localHole x C =>
        simp only [Bool.and_eq_true] at hok'
        exact ⟨hmono, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial
          ⟨SymState.checkBoxDerefPtrsAlive_sound hok'.1, hok'.2⟩⟩
      | anonHole u C =>
        cases C <;> simp only [Bool.and_eq_true, Bool.and_false] at hok' <;> try contradiction
        exact ⟨hmono, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial
          ⟨SymState.checkBoxDerefPtrsAlive_sound hok'.1, rfl⟩⟩
    | moveToAnon h1 h2 h3 h4 h5 h6 h7 h8 =>
      rename_i h_hole v _ _
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      simp only [dagPrep_stateRelStepWithEnvOk, hstep, h1] at hok'
      cases h_hole with
      | localHole x C =>
        cases C with
        | hole =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hok'
          refine ⟨hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
          dsimp only [PureStateRelStepOk]; rw [h1]
          exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok'.1, rfl, hok'.2.1.1, hok'.2.1.2, Or.inl rfl, hok'.2.2.2⟩
        | _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hok'
          refine ⟨hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
          dsimp only [PureStateRelStepOk]; rw [h1]
          exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok'.1, hok'.2.2.1.1, hok'.2.1.1, hok'.2.1.2,
            Or.inr hok'.2.2.1.2, by simpa [List.isEmpty_iff] using hok'.2.2.2⟩
      | anonHole u C =>
        cases C <;> simp only [Bool.and_false] at hok' <;> try contradiction
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hok'
        refine ⟨hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
        dsimp only [PureStateRelStepOk]; rw [h1]
        exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok'.1, rfl, hok'.2.1, hok'.2.2⟩
    | eraseAnon h1 h2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.eraseAnon h1 h2) trivial trivial⟩
    | eraseAllAnons h1 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.eraseAllAnons h1) trivial trivial⟩
    | freshSharedLoan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      simp only [dagPrep_stateRelStepWithEnvOk, h1, h11, Bool.and_eq_true] at hok'
      rcases hok' with ⟨⟨hloc, hnoSl⟩, hbacked, halive⟩
      exact ⟨hmono, .freshSharedLoan h1 hloc hnoSl ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩
        h4 h5 h6 h7 h8 h9 hbacked h10 h11⟩
    | freshSharedBorrow h1 h2 h3 =>
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      simp only [dagPrep_stateRelStepWithEnvOk, h1, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, Bool.not_eq_true'] at hok'
      have hval := evalSymValFn?_spec hsglob hok'.2
      exact ⟨hmono, .freshSharedBorrow
        (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
        (.freshSharedBorrow h1 h2 h3) h1 hok'.1 (fun env a => hval env.vals a)⟩
    | splitProjTuple h1 h2 h3 h4 h5 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.splitProjTuple h1 h2 h3 h4 h5) trivial
        (by simpa [PureStateRelStepOk, dagPrep_stateRelStepWithEnvOk, hstep] using hok')⟩
    | splitProjRegions h1 h2 h3 h4 h5 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.splitProjRegions h1 h2 h3 h4 h5) trivial trivial⟩
    | absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 h9) trivial trivial⟩
    | absEndDupSharedBorrow h1 h2 h3 h4 h5 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.absEndDupSharedBorrow h1 h2 h3 h4 h5) trivial trivial⟩
    | absPerm h1 h2 h3 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.absPerm h1 h2 h3) trivial trivial⟩
    | clearAbs h1 h2 h3 h4 h5 h6 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .clearAbs h1 h2 h3 h4 h5 h6⟩
    | pushEmptyAbs h1 h2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hmono, .pureStep (.pushEmptyAbs h1 h2) trivial trivial⟩

theorem extractStateRelTracePureITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {tr : List StateRelStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractStateRelTracePureITree? krate opaqueAdts ctx Ω tr = some (Ω', xf)) :
    StaticLoansMono Ω Ω' ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf ∧ StateRel krate opaqueAdts Ω Ω' := by
  induction tr generalizing Ω Ω' xf with
  | nil =>
    simp only [extractStateRelTracePureITree?] at h
    split at h <;> try contradiction
    rename_i hal
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨StaticLoansMono.refl Ω, .nil Ω (SymState.checkBoxDerefPtrsAlive_sound hal), .nil Ω⟩
  | cons step rest ih =>
    simp only [extractStateRelTracePureITree?] at h
    cases hs : extractStateRelStepPureITree? krate opaqueAdts ctx Ω step with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨Ω₁, xf₁⟩
      rw [hs] at h
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨Ω₂, xf₂⟩, hrest, rfl, rfl⟩
      obtain ⟨hm1, hstep⟩ := extractStateRelStepPureITree?_sound ctx hsglob hs
      obtain ⟨hm2, htail, hrelTail⟩ := ih (StaticGlobalSigValid.mono hsglob hm1) hrest
      exact ⟨hm1.trans hm2, .cons hstep htail, .cons step hstep.to_stepRel hrelTail⟩

/-- Higher-order `JoinBranches` `ITree` extractor parameterized by any `extractTrace`
    (100% computable; supports both `extractStateRelTracePureITree?` and `extractStateRelTraceITree?`). -/
def extractJoinBranchesWithITree? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (extractTrace : SymState → List StateRelStep →
      Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))))
    (branches : List (SymState × List StateRelStep)) (Ω_join : SymState) :
    Option (List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  branches.mapM fun (Ω_i, tr_i) =>
    match extractTrace Ω_i tr_i with
    | some (Ω_end, xf_i) => if Ω_end.beq Ω_join then some xf_i else none
    | none => none

private theorem tlc_mapM_some_forall₂ {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      List.Forall₂ (fun a b => f a = some b) xs ys
  | [], [], _ => .nil
  | a :: xs, [], h => by
    simp only [List.mapM_cons, pure, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some _ => cases hm : xs.mapM f <;> simp [hfa, hm] at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.mapM_cons, pure, bind, Option.bind] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some b =>
      rw [hx] at h; dsimp only at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some bs =>
        rw [hxs, Option.some.injEq, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .cons hx (tlc_mapM_some_forall₂ hxs)

/-- Generic soundness theorem for `extractJoinBranchesWithITree?`: proves `JoinBranches`,
    per-branch `StaticLoansMono`, and pointwise `StateRelWithEnv` for any sound `extractTrace`. -/
theorem extractJoinBranchesWithITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {extractTrace : SymState → List StateRelStep →
      Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))}
    (hsound : ∀ Ω_i tr_i Ω_end xf,
      StaticGlobalSigValid Ω_i sglob →
      extractTrace Ω_i tr_i = some (Ω_end, xf) →
      StaticLoansMono Ω_i Ω_end ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω_i Ω_end xf)
    {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    {xfs : List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))}
    (h : extractJoinBranchesWithITree? ctx extractTrace branches Ω_join = some xfs)
    (hvalidAll : ∀ p ∈ branches, StaticGlobalSigValid p.1 sglob) :
    JoinBranches krate opaqueAdts (branches.map Prod.fst) Ω_join ∧
    List.Forall₂ (fun p xf =>
      StaticLoansMono p.1 Ω_join ∧ StateRelWithEnv krate opaqueAdts ctx sglob p.1 Ω_join xf)
      branches xfs := by
  have hfa := tlc_mapM_some_forall₂ h
  have hfaRel : List.Forall₂ (fun p xf =>
      StaticLoansMono p.1 Ω_join ∧ StateRelWithEnv krate opaqueAdts ctx sglob p.1 Ω_join xf)
      branches xfs := by
    clear h
    induction hfa with
    | nil => exact .nil
    | @cons p xf ps xfs hp hrest ih =>
      have hpValid : StaticGlobalSigValid p.1 sglob := hvalidAll p (.head _)
      dsimp only at hp
      cases hex : extractTrace p.1 p.2 with
      | none => rw [hex] at hp; cases hp
      | some q =>
        rcases q with ⟨Ω_end, xf'⟩
        rw [hex] at hp; dsimp only at hp
        split at hp <;> try contradiction
        rename_i hbeq
        simp only [Option.some.injEq] at hp; subst hp
        rw [SymState.beq_sound hbeq] at hex
        exact .cons (hsound p.1 p.2 Ω_join xf' hpValid hex) (ih fun q hq => hvalidAll q (.tail _ hq))
  refine ⟨fun Ω_i hmem => ?_, hfaRel⟩
  obtain ⟨⟨Ω₀, tr₀⟩, hm₀, rfl⟩ := List.mem_map.mp hmem
  have aux : ∀ {ps : List (SymState × List StateRelStep)}
      {xfs' : List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))},
      List.Forall₂ (fun p xf =>
        StaticLoansMono p.1 Ω_join ∧ StateRelWithEnv krate opaqueAdts ctx sglob p.1 Ω_join xf) ps xfs' →
      ∀ p ∈ ps, StateRel krate opaqueAdts p.1 Ω_join := by
    intro ps xfs' hfa' p hp
    induction hfa' with
    | nil => cases hp
    | @cons hd _ _ _ hhd _ ih =>
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hhd.2.to_stateRel.1
      · exact ih htl
  exact aux hfaRel (Ω₀, tr₀) hm₀

/-- 100% computable `JoinBranches` `ITree` extractor backed by `extractStateRelTracePureITree?`. -/
def extractJoinBranchesITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (branches : List (SymState × List StateRelStep)) (Ω_join : SymState) :
    Option (List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  extractJoinBranchesWithITree? ctx (extractStateRelTracePureITree? krate opaqueAdts ctx) branches Ω_join

theorem extractJoinBranchesITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    {xfs : List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))}
    (h : extractJoinBranchesITree? krate opaqueAdts ctx branches Ω_join = some xfs)
    (hvalidAll : ∀ p ∈ branches, StaticGlobalSigValid p.1 sglob) :
    JoinBranches krate opaqueAdts (branches.map Prod.fst) Ω_join ∧
    List.Forall₂ (fun p xf =>
      StaticLoansMono p.1 Ω_join ∧ StateRelWithEnv krate opaqueAdts ctx sglob p.1 Ω_join xf)
      branches xfs :=
  extractJoinBranchesWithITree?_sound ctx
    (fun _ _ _ _ hvs hex =>
      let ⟨hm, hrel, _⟩ := extractStateRelTracePureITree?_sound ctx hvs hex; ⟨hm, hrel⟩)
    h hvalidAll

/-- 100% computable end-to-end $N$-way branch join + `ITree` transformer synthesizer (`joinBranchList?`
    followed by `extractJoinBranchesITree?`). -/
def solveAndExtractJoinBranchesITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (branches : List SymState) (collapseFuel : Nat := 64) :
    Option (SymState × List (List StateRelStep) ×
      List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match joinBranchList? krate opaqueAdts branches collapseFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
  | none => none
  | some jres =>
    (extractJoinBranchesITree? krate opaqueAdts ctx (branches.zip jres.traces) jres.joined).map fun xfs =>
      (jres.joined, jres.traces, xfs)

private theorem tlc_map_fst_zip_eq {α β : Type _} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [tlc_map_fst_zip_eq h]

theorem solveAndExtractJoinBranchesITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {branches : List SymState} {collapseFuel : Nat} {Ω_join : SymState}
    {traces : List (List StateRelStep)}
    {xfs : List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))}
    (h : solveAndExtractJoinBranchesITree? krate opaqueAdts ctx branches collapseFuel = some (Ω_join, traces, xfs))
    (hvalidAll : ∀ Ω_i ∈ branches, StaticGlobalSigValid Ω_i sglob) :
    JoinBranches krate opaqueAdts branches Ω_join ∧
    List.Forall₂ (fun Ω_i xf =>
      StaticLoansMono Ω_i Ω_join ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω_i Ω_join xf)
      branches xfs := by
  dsimp only [solveAndExtractJoinBranchesITree?] at h
  cases hj : joinBranchList? krate opaqueAdts branches collapseFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
  | none => rw [hj] at h; cases h
  | some jres =>
    rw [hj] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨xfs', hex, rfl, rfl, rfl⟩
    have hlen : branches.length = jres.traces.length := (joinBranchList?_traces_length hj).symm
    have hzip : (branches.zip jres.traces).map Prod.fst = branches := tlc_map_fst_zip_eq hlen
    obtain ⟨hjb, hfa⟩ := extractJoinBranchesITree?_sound ctx hex fun p hp =>
      hvalidAll p.1 (hzip ▸ List.mem_map_of_mem hp)
    rw [hzip] at hjb
    refine ⟨hjb, ?_⟩
    have aux : ∀ (bs : List SymState) (trs : List (List StateRelStep))
        (xfs'' : List (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))),
        bs.length = trs.length →
        List.Forall₂ (fun p xf =>
          StaticLoansMono p.1 jres.joined ∧ StateRelWithEnv krate opaqueAdts ctx sglob p.1 jres.joined xf)
          (bs.zip trs) xfs'' →
        (∀ Ω_i ∈ bs, StaticGlobalSigValid Ω_i sglob) →
        List.Forall₂ (fun Ω_i xf =>
          StaticLoansMono Ω_i jres.joined ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω_i jres.joined xf)
          bs xfs'' := by
      intro bs
      induction bs with
      | nil => intro trs xfs'' _ hfa' _; cases hfa'; exact .nil
      | cons b bs ih =>
        intro trs xfs'' hlen' hfa' hval'
        cases trs with
        | nil => simp at hlen'
        | cons t ts =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen'
          cases hfa' with
          | cons hhd htl =>
            exact .cons hhd (ih ts _ hlen' htl (fun Ω hΩ => hval' Ω (.tail _ hΩ)))
    exact aux branches jres.traces xfs' hlen hfa hvalidAll

/-- `Prop`-level bridge connecting `checkJoinBranchesWithEnv?` (including `.splitProjAdt` traces)
    to `extractJoinBranchesWithITree? ... (extractStateRelTraceITree? ...)` for `M76`. -/
theorem checkJoinBranchesWithEnv?_sound_itree {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    (h : checkJoinBranchesWithEnv? krate opaqueAdts ctx.aliasFuel fd branches Ω_join = true)
    (hvalidAll : ∀ p ∈ branches, StaticGlobalSigValid p.1 sglob) :
    ∃ xfs,
      extractJoinBranchesWithITree? ctx (extractStateRelTraceITree? krate opaqueAdts ctx) branches Ω_join = some xfs ∧
      JoinBranches krate opaqueAdts (branches.map Prod.fst) Ω_join ∧
      List.Forall₂ (fun p xf =>
        StaticLoansMono p.1 Ω_join ∧ StateRelWithEnv krate opaqueAdts ctx sglob p.1 Ω_join xf)
        branches xfs := by
  have hex : ∃ xfs,
      extractJoinBranchesWithITree? ctx (extractStateRelTraceITree? krate opaqueAdts ctx) branches Ω_join = some xfs := by
    clear hvalidAll
    induction branches with
    | nil => exact ⟨[], rfl⟩
    | cons hd tl ih =>
      simp only [checkJoinBranchesWithEnv?, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨xfs_tl, htl⟩ := ih h.2
      cases htr : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd hd.1 hd.2 with
      | none => simp [htr] at h
      | some Ω_end =>
        rw [htr] at h
        have hbeq : Ω_end.beq Ω_join = true := h.1
        obtain ⟨xf_hd, hex_hd, _, _⟩ := extractStateRelTraceITree?_sound ctx (StaticGlobalSig.empty_valid ctx hd.1) htr
        refine ⟨xf_hd :: xfs_tl, ?_⟩
        dsimp only [extractJoinBranchesWithITree?] at htl ⊢
        simp only [List.mapM_cons, pure, bind, Option.bind, hex_hd, hbeq, ↓reduceIte, htl]
  obtain ⟨xfs, hmap⟩ := hex
  refine ⟨xfs, hmap, extractJoinBranchesWithITree?_sound ctx (fun Ω_i tr_i Ω_end xf hvs he => ?_) hmap hvalidAll⟩
  have htr : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_i tr_i = some Ω_end := by
    clear h hvalidAll hmap xfs hvs
    induction tr_i generalizing Ω_i Ω_end xf with
    | nil =>
      simp only [extractStateRelTraceITree?] at he
      split at he <;> try contradiction
      rename_i hal
      simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
      simp [checkStateRelTraceWithEnv?, hal]
    | cons step rest ih =>
      simp only [extractStateRelTraceITree?] at he
      cases hs : extractStateRelStepITree? krate opaqueAdts ctx Ω_i step with
      | none => rw [hs] at he; cases he
      | some p =>
        rcases p with ⟨Ω₁, xf₁⟩; rw [hs] at he
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        rcases he with ⟨⟨Ω₂, xf₂⟩, hrest, rfl, rfl⟩
        have hstepOk : checkStateRelStepWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_i step = some Ω₁ := by
          dsimp only [extractStateRelStepITree?] at hs
          split at hs <;> try contradiction
          rename_i hok
          cases ha : applyStateRelStep? krate opaqueAdts Ω_i step with
          | none => rw [ha] at hs; cases hs
          | some Ωa =>
            rw [ha] at hs
            have heqΩ : Ωa = Ω₁ := by
              cases step <;> simp only at hs <;> try contradiction
              all_goals first
                | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)
                | (split at hs <;> (try contradiction);
                   first
                   | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)
                   | (split at hs <;> (try contradiction);
                      first
                      | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)
                      | (split at hs <;> (try contradiction); simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)))
            rw [← heqΩ]; simp [checkStateRelStepWithEnv?, show dagPrep_stateRelStepWithEnvOk krate opaqueAdts ctx.aliasFuel fd Ω_i step = true by simpa using hok, ha]
        simp only [checkStateRelTraceWithEnv?, Option.bind_eq_some_iff]
        exact ⟨Ω₁, hstepOk, ih Ω₁ Ω₂ xf₂ hrest⟩
  obtain ⟨xf', hex', hm, hrel⟩ := extractStateRelTraceITree?_sound ctx hvs htr
  rw [hex', Option.some.injEq, Prod.mk.injEq] at he
  rcases he with ⟨_, rfl⟩
  exact ⟨hm, hrel⟩

end JoinBranchesITree

/-! ## Section 2: Certified `.tau`-Guarded `ITree.loop`, Post-Reorg, & Teardown Combinators -/

section LoopsAndPostReorg

/-- 100% computable `Reorg` `ITree` extractor checking `checkReorgTraceWithEnv?` and extracting
    the `SymExecEnv` transformer via `extractReorgTraceITree?`. -/
def extractPostReorgITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (tr : List ReorgStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr with
  | some Ω' =>
    match extractReorgTraceITree? krate opaqueAdts ctx Ω tr with
    | some (Ω_e, xf) => if Ω_e.beq Ω' then some (Ω', xf) else none
    | none => none
  | none => none

theorem extractPostReorgITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {tr : List ReorgStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractPostReorgITree? krate opaqueAdts ctx Ω tr = some (Ω', xf)) :
    StaticLoansMono Ω Ω' ∧ ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf ∧ Reorg krate opaqueAdts Ω Ω' := by
  dsimp only [extractPostReorgITree?] at h
  cases hc : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr with
  | none => rw [hc] at h; cases h
  | some Ω₁ =>
    rw [hc] at h
    obtain ⟨xf₁, hex₁, hm₁, hre₁⟩ := extractReorgTraceITree?_sound ctx hsglob hc
    rw [hex₁] at h
    dsimp only at h
    split at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hm₁, hre₁, hre₁.to_reorg.1⟩

/-- Computable `endDeadBorrowsInPlace?` + `ITree` transformer extractor (`[AU-2]`). -/
def extractEndDeadBorrowsInPlaceITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (h_target : SymHole)
    (fuel : Nat := 32) :
    Option (SymState × List ReorgStep × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match endDeadBorrowsInPlace? krate opaqueAdts Ω h_target fuel with
  | some (_, tr) =>
    (extractPostReorgITree? krate opaqueAdts ctx Ω tr).map fun (Ω', xf) => (Ω', tr, xf)
  | none => none

theorem extractEndDeadBorrowsInPlaceITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {h_target : SymHole}
    {fuel : Nat} {tr : List ReorgStep} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractEndDeadBorrowsInPlaceITree? krate opaqueAdts ctx Ω h_target fuel = some (Ω', tr, xf)) :
    StaticLoansMono Ω Ω' ∧ ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf ∧ Reorg krate opaqueAdts Ω Ω' := by
  dsimp only [extractEndDeadBorrowsInPlaceITree?] at h
  cases he : endDeadBorrowsInPlace? krate opaqueAdts Ω h_target fuel with
  | none => rw [he] at h; cases h
  | some p =>
    rcases p with ⟨Ω₁, tr₁⟩
    rw [he] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨Ω₂, xf₂⟩, hex, rfl, rfl, rfl⟩
    exact extractPostReorgITree?_sound ctx hsglob hex

/-- Computable `synthPreReorgForLoan?` + `ITree` transformer extractor. -/
def extractPreReorgForLoanITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (ℓ : LLBC.Loan)
    (fuel : Nat := 64) :
    Option (SymState × List ReorgStep × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match synthPreReorgForLoan? krate opaqueAdts Ω ℓ fuel with
  | some (_, tr) =>
    (extractPostReorgITree? krate opaqueAdts ctx Ω tr).map fun (Ω', xf) => (Ω', tr, xf)
  | none => none

private theorem tlcCheckReorgTrace?_to_run {krate : Crate} {opaqueAdts : List TypeDeclId}
    {aliasFuel : Nat} :
    ∀ {Ω Ω' : SymState} {tr : List ReorgStep},
      checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr = some Ω' →
      runReorgTrace? krate opaqueAdts Ω tr = some Ω'
  | Ω, Ω', [], h => by
    simp only [checkReorgTraceWithEnv?] at h
    split at h <;> try contradiction
    simp only [Option.some.injEq] at h; subst h; rfl
  | Ω, Ω', step :: rest, h => by
    simp only [checkReorgTraceWithEnv?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, hstep, hrest⟩
    have hstep' : applyReorgStep? krate opaqueAdts Ω step = some Ω₁ := by
      dsimp only [checkReorgStepWithEnv?] at hstep
      split at hstep <;> try contradiction
      exact hstep
    dsimp only [runReorgTrace?]
    rw [hstep']
    exact tlcCheckReorgTrace?_to_run hrest

theorem extractPreReorgForLoanITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {ℓ : LLBC.Loan}
    {fuel : Nat} {tr : List ReorgStep} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractPreReorgForLoanITree? krate opaqueAdts ctx Ω ℓ fuel = some (Ω', tr, xf)) :
    StaticLoansMono Ω Ω' ∧ ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf ∧
    ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsLoanShr ℓ := by
  dsimp only [extractPreReorgForLoanITree?] at h
  cases he : synthPreReorgForLoan? krate opaqueAdts Ω ℓ fuel with
  | none => rw [he] at h; cases h
  | some p =>
    rcases p with ⟨Ω₁, tr₁⟩
    rw [he] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨Ω₂, xf₂⟩, hex, rfl, rfl, rfl⟩
    obtain ⟨hm, hre, _⟩ := extractPostReorgITree?_sound ctx hsglob hex
    obtain ⟨hrun₁, _, hnm, hns⟩ := synthPreReorgForLoan?_sound he
    have hrun₂ : runReorgTrace? krate opaqueAdts Ω tr₁ = some Ω₂ := by
      dsimp only [extractPostReorgITree?] at hex
      cases hc : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr₁ with
      | none => rw [hc] at hex; cases hex
      | some Ωc =>
        rw [hc] at hex
        obtain ⟨xfc, hexc, _, hrec⟩ := extractReorgTraceITree?_sound ctx hsglob hc
        rw [hexc] at hex; dsimp only at hex
        split at hex <;> try contradiction
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, _⟩
        exact tlcCheckReorgTrace?_to_run hc
    rw [hrun₁, Option.some.injEq] at hrun₂
    subst hrun₂
    exact ⟨hm, hre, hnm, hns⟩

/-- Computable `synthClearLoansAtPlace?` + `ITree` transformer extractor. -/
def extractClearLoansAtPlaceITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (h_target : SymHole)
    (fuel : Nat := 64) :
    Option (SymState × List ReorgStep × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match synthClearLoansAtPlace? krate opaqueAdts Ω h_target fuel with
  | some (_, tr) =>
    (extractPostReorgITree? krate opaqueAdts ctx Ω tr).map fun (Ω', xf) => (Ω', tr, xf)
  | none => none

theorem extractClearLoansAtPlaceITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {h_target : SymHole}
    {fuel : Nat} {tr : List ReorgStep} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractClearLoansAtPlaceITree? krate opaqueAdts ctx Ω h_target fuel = some (Ω', tr, xf)) :
    StaticLoansMono Ω Ω' ∧ ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf ∧
    ∃ v', h_target.read? Ω' = some v' ∧ v'.hasLoans = false := by
  dsimp only [extractClearLoansAtPlaceITree?] at h
  cases he : synthClearLoansAtPlace? krate opaqueAdts Ω h_target fuel with
  | none => rw [he] at h; cases h
  | some p =>
    rcases p with ⟨Ω₁, tr₁⟩
    rw [he] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨Ω₂, xf₂⟩, hex, rfl, rfl, rfl⟩
    obtain ⟨hm, hre, _⟩ := extractPostReorgITree?_sound ctx hsglob hex
    obtain ⟨hrun₁, _, hv⟩ := synthClearLoansAtPlace?_sound he
    have hrun₂ : runReorgTrace? krate opaqueAdts Ω tr₁ = some Ω₂ := by
      dsimp only [extractPostReorgITree?] at hex
      cases hc : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr₁ with
      | none => rw [hc] at hex; cases hex
      | some Ωc =>
        rw [hc] at hex
        obtain ⟨xfc, hexc, _, _⟩ := extractReorgTraceITree?_sound ctx hsglob hc
        rw [hexc] at hex; dsimp only at hex
        split at hex <;> try contradiction
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, _⟩
        exact tlcCheckReorgTrace?_to_run hc
    rw [hrun₁, Option.some.injEq] at hrun₂
    subst hrun₂
    exact ⟨hm, hre, hv⟩

/-- Computable `Break 0` post-reorg synthesizer (`synthBreakPostReorg?`) + `ITree` transformer extractor. -/
def extractBreakPostReorgITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (deadLocals : List LocalId := []) (fuel : Nat := 64) :
    Option (SymState × List ReorgStep × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match synthBreakPostReorg? krate opaqueAdts Ω deadLocals fuel with
  | some (_, tr) =>
    (extractPostReorgITree? krate opaqueAdts ctx Ω tr).map fun (Ω', xf) => (Ω', tr, xf)
  | none => none

theorem extractBreakPostReorgITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState}
    {deadLocals : List LocalId} {fuel : Nat} {tr : List ReorgStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractBreakPostReorgITree? krate opaqueAdts ctx Ω deadLocals fuel = some (Ω', tr, xf)) :
    StaticLoansMono Ω Ω' ∧ ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf ∧ Reorg krate opaqueAdts Ω Ω' := by
  dsimp only [extractBreakPostReorgITree?] at h
  cases he : synthBreakPostReorg? krate opaqueAdts Ω deadLocals fuel with
  | none => rw [he] at h; cases h
  | some p =>
    rcases p with ⟨Ω₁, tr₁⟩
    rw [he] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨Ω₂, xf₂⟩, hex, rfl, rfl, rfl⟩
    exact extractPostReorgITree?_sound ctx hsglob hex

/-- Executable `ITree`-annotated `ReturnTeardownTree` produced from `synthReturnTeardown?`. -/
inductive ReturnTeardownITree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  | leaf (trace : List ReorgStep) (finalState : SymState)
      (xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
  | enumBranch (preTrace : List ReorgStep) (midState : SymState)
      (xfPre : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (target : SymLoanTarget) (tyId : TypeDeclId)
      (branches : List (ExpandEnumBranch × ReturnTeardownITree ctx))

/-- All leaf states reached by a `ReturnTeardownITree`. -/
def ReturnTeardownITree.leaves {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} : ReturnTeardownITree ctx → List SymState
  | .leaf _ Ω_fin _ => [Ω_fin]
  | .enumBranch _ _ _ _ _ branches =>
    branches.attach.flatMap fun ⟨p, hp⟩ =>
      have : sizeOf p.2 < sizeOf branches := by
        have h1 := list_mem_sizeOf_lt hp
        have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
        exact Nat.lt_trans h2 h1
      p.2.leaves
termination_by t => sizeOf t

/-- Erase the `ITree` transformers from `ReturnTeardownITree` to obtain the raw `ReturnTeardownTree`. -/
def ReturnTeardownITree.toRaw {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} : ReturnTeardownITree ctx → ReturnTeardownTree
  | .leaf trace Ω_fin _ => .leaf trace Ω_fin
  | .enumBranch preTrace midState _ target tyId branches =>
    .enumBranch preTrace midState target tyId
      (branches.attach.map fun ⟨p, hp⟩ =>
        have : sizeOf p.2 < sizeOf branches := by
          have h1 := list_mem_sizeOf_lt hp
          have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
          exact Nat.lt_trans h2 h1
        (p.1, p.2.toRaw))
termination_by t => sizeOf t

/-- Declarative `ReorgWithEnv` + `ExpandSymEnum` soundness judgment for `ReturnTeardownITree`. -/
def ReturnTeardownITree.Valid {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (opaqueAdts : List TypeDeclId) (Ω : SymState) : ReturnTeardownITree ctx → Prop
  | .leaf _ Ω_fin xf =>
    StaticLoansMono Ω Ω_fin ∧
    ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω_fin xf ∧
    hasNonRetOuterEnvLoan Ω_fin = false ∧
    noLeakedNonRetBorrows Ω_fin = true ∧
    Ω_fin.abs.all (fun A => !A.canEnd) = true
  | .enumBranch _ Ω_mid xfPre target tyId branches =>
    StaticLoansMono Ω Ω_mid ∧
    ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω_mid xfPre ∧
    ExpandSymEnum krate opaqueAdts Ω_mid target tyId (branches.map Prod.fst) ∧
    ∀ p (hp : p ∈ branches),
      have : sizeOf p.2 < sizeOf branches := by
        have h1 := list_mem_sizeOf_lt hp
        have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
        exact Nat.lt_trans h2 h1
      StaticLoansMono Ω_mid p.1.state ∧ ReturnTeardownITree.Valid ctx sglob opaqueAdts p.1.state p.2
termination_by t => sizeOf t

private def tlcBuildReturnTeardownITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    ReturnTeardownTree → Option (ReturnTeardownITree ctx)
  | .leaf trace Ω_fin =>
    match extractPostReorgITree? krate opaqueAdts ctx Ω trace with
    | some (Ω', xf) =>
      if Ω'.beq Ω_fin && Ω_fin.abs.all (fun A => !A.canEnd) &&
         !hasNonRetOuterEnvLoan Ω_fin && noLeakedNonRetBorrows Ω_fin then
        some (.leaf trace Ω_fin xf)
      else none
    | none => none
  | .enumBranch preTrace Ω_mid target tyId branches =>
    match extractPostReorgITree? krate opaqueAdts ctx Ω preTrace with
    | none => none
    | some (Ω_m, xfPre) =>
      if !Ω_m.beq Ω_mid then none
      else
        let rec mapBrs : List (ExpandEnumBranch × ReturnTeardownTree) →
            Option (List (ExpandEnumBranch × ReturnTeardownITree ctx))
          | [] => some []
          | (br, sub) :: rest =>
            if tebStaticLoansMonoB Ω_mid br.state then
              match tlcBuildReturnTeardownITree? krate opaqueAdts ctx br.state sub, mapBrs rest with
              | some subIT, some tlIT => some ((br, subIT) :: tlIT)
              | _, _ => none
            else none
        (mapBrs branches).map fun paired =>
          .enumBranch preTrace Ω_mid xfPre target tyId paired

/-- 100% computable `Return` post-reorg + `.symB` enum teardown `ITree` extractor via
    `synthReturnTeardown?`. -/
def extractReturnTeardownITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (branchFuel : Nat := 8) (stepFuel : Nat := 64) :
    Option (ReturnTeardownITree ctx) :=
  match synthReturnTeardown? krate opaqueAdts Ω branchFuel stepFuel with
  | some tree => tlcBuildReturnTeardownITree? krate opaqueAdts ctx Ω tree
  | none => none

private theorem tlcMapBrs_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω_mid : SymState}
    (hsM : StaticGlobalSigValid Ω_mid sglob)
    {branches : List (ExpandEnumBranch × ReturnTeardownTree)}
    {paired : List (ExpandEnumBranch × ReturnTeardownITree ctx)}
    (hvalid : ∀ p ∈ branches, p.2.Valid krate opaqueAdts p.1.state)
    (hmap : tlcBuildReturnTeardownITree?.mapBrs krate opaqueAdts ctx Ω_mid branches = some paired)
    (ihSub : ∀ p ∈ branches, ∀ (tIT : ReturnTeardownITree ctx),
      StaticGlobalSigValid p.1.state sglob →
      p.2.Valid krate opaqueAdts p.1.state →
      tlcBuildReturnTeardownITree? krate opaqueAdts ctx p.1.state p.2 = some tIT →
      tIT.Valid ctx sglob opaqueAdts p.1.state) :
    paired.map Prod.fst = branches.map Prod.fst ∧
    ∀ q ∈ paired, StaticLoansMono Ω_mid q.1.state ∧ q.2.Valid ctx sglob opaqueAdts q.1.state := by
  induction branches generalizing paired with
  | nil =>
    simp only [tlcBuildReturnTeardownITree?.mapBrs, Option.some.injEq] at hmap
    subst hmap; simp
  | cons hd tl ih =>
    rcases hd with ⟨br, sub⟩
    dsimp only [tlcBuildReturnTeardownITree?.mapBrs] at hmap
    split at hmap <;> try contradiction
    rename_i hmono
    cases hsub : tlcBuildReturnTeardownITree? krate opaqueAdts ctx br.state sub with
    | none => simp [hsub] at hmap
    | some subIT =>
      cases htl : tlcBuildReturnTeardownITree?.mapBrs krate opaqueAdts ctx Ω_mid tl with
      | none => simp [hsub, htl] at hmap
      | some tlIT =>
        simp only [hsub, htl, Option.some.injEq] at hmap; subst hmap
        have hmonoBr := tebStaticLoansMonoB_sound hmono
        have hsubV := ihSub (br, sub) (.head _) subIT (StaticGlobalSigValid.mono hsM hmonoBr)
          (hvalid (br, sub) (.head _)) hsub
        obtain ⟨hfst, htlV⟩ := ih (fun p hp => hvalid p (.tail _ hp)) htl
          (fun p hp tIT hs hpv hq => ihSub p (.tail _ hp) tIT hs hpv hq)
        refine ⟨by simp [hfst], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hmonoBr, hsubV⟩
        · exact htlV q hq'

private theorem tlcBuildReturnTeardownITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ {Ω : SymState} {raw : ReturnTeardownTree} {itTree : ReturnTeardownITree ctx},
      StaticGlobalSigValid Ω sglob →
      raw.Valid krate opaqueAdts Ω →
      tlcBuildReturnTeardownITree? krate opaqueAdts ctx Ω raw = some itTree →
      itTree.Valid ctx sglob opaqueAdts Ω
  | Ω, .leaf trace Ω_fin, itTree, hsglob, hv, h => by
    dsimp only [tlcBuildReturnTeardownITree?] at h
    cases hex : extractPostReorgITree? krate opaqueAdts ctx Ω trace with
    | none => rw [hex] at h; cases h
    | some p =>
      rcases p with ⟨Ω', xf⟩; rw [hex] at h; dsimp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hbeq, hcan⟩, hno⟩, hnob⟩
      have heq := SymState.beq_sound hbeq; subst heq
      obtain ⟨hm, hre, _⟩ := extractPostReorgITree?_sound ctx hsglob hex
      rw [ReturnTeardownITree.Valid.eq_def]
      exact ⟨hm, hre, hno, hnob, hcan⟩
  | Ω, .enumBranch preTrace Ω_mid target tyId branches, itTree, hsglob, hv, h => by
    simp only [ReturnTeardownTree.Valid] at hv
    rcases hv with ⟨_, hexp, hvBranches⟩
    rw [tlcBuildReturnTeardownITree?.eq_def] at h; dsimp only at h
    cases hex : extractPostReorgITree? krate opaqueAdts ctx Ω preTrace with
    | none => rw [hex] at h; cases h
    | some p =>
      rcases p with ⟨Ω_m, xfPre⟩; rw [hex] at h; dsimp only at h
      cases hbeq : Ω_m.beq Ω_mid with
      | false => simp [hbeq] at h
      | true =>
        simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨paired, hmap, rfl⟩
        have heq := SymState.beq_sound hbeq; subst heq
        obtain ⟨hm, hre, _⟩ := extractPostReorgITree?_sound ctx hsglob hex
        have hsM := StaticGlobalSigValid.mono hsglob hm
        obtain ⟨hfst, hbrs⟩ := tlcMapBrs_sound ctx hsM (fun p hp => hvBranches p hp) hmap
          fun p hp tIT hs hvSub hbuild =>
            have : sizeOf p.2 < sizeOf branches := by
              have h1 := list_mem_sizeOf_lt hp
              have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
              exact Nat.lt_trans h2 h1
            tlcBuildReturnTeardownITree?_sound ctx hs hvSub hbuild
        rw [ReturnTeardownITree.Valid.eq_def]
        refine ⟨hm, hre, by rw [hfst]; exact hexp, fun q hq => hbrs q hq⟩
termination_by _ raw _ => sizeOf raw

theorem extractReturnTeardownITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    {branchFuel stepFuel : Nat} {itTree : ReturnTeardownITree ctx}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : extractReturnTeardownITree? krate opaqueAdts ctx Ω branchFuel stepFuel = some itTree) :
    itTree.Valid ctx sglob opaqueAdts Ω := by
  dsimp only [extractReturnTeardownITree?] at h
  cases hs : synthReturnTeardown? krate opaqueAdts Ω branchFuel stepFuel with
  | none => rw [hs] at h; cases h
  | some raw =>
    rw [hs] at h
    exact tlcBuildReturnTeardownITree?_sound ctx hsglob (synthReturnTeardown?_sound hs) h

/-- Certified `.tau`-guarded `Aeneas.ITree.loop` combinator matching `SymEval.loop` 1-to-1. -/
def mkLoopStepITree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (xf_init : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
    (it_body : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :
    SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)) :=
  fun env => do
    let env_inv ← xf_init env
    Aeneas.ITree.loop (fun env_cur => do
      match ← it_body env_cur with
      | .normal env' => pure (.inl env')
      | .contLoop 0 env' => pure (.inl env')
      | .brk 0 env' => pure (.inr (.normal env'))
      | .brk (d + 1) env' => pure (.inr (.brk d env'))
      | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
      | .ret env' => pure (.inr (.ret env'))) env_inv

theorem mkLoopStepITree_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω Ω_inv : SymState} {body : Block} {post : SymPost}
    {xf_init : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it_body : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hinit : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω_inv xf_init)
    (hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body) :
    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
      (.stmt (.Loop body)) post (mkLoopStepITree ctx xf_init it_body) :=
  .loop hinit hbody

/-- Computable continuation wrapper sequencing a `Loop` step (`brk0Join? = some Ω_a` vs `none`)
    with the remainder statements `ss'`. -/
def mkLoopAndContITree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (it_loop : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
    (it_ss? : Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) :
    SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)) :=
  match it_ss? with
  | none => it_loop
  | some it_ss =>
    fun env => do
      match ← it_loop env with
      | .normal env' => it_ss env'
      | .brk d env' => pure (.brk d env')
      | .contLoop d env' => pure (.contLoop d env')
      | .ret env' => pure (.ret env')

theorem mkLoopAndContITree_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω : SymState} {body : Block} {ss' : List Statement} {post : SymPost}
    {it_loop : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hcons :
      match post.normal? with
      | some Ω_a =>
        SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt (.Loop body)) post it_loop ∧
        ∃ it_ss, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_a (.stmts ss') post it_ss
      | none =>
        SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt (.Loop body)) { post with normal? := none } it_loop) :
    ∃ it_ss?,
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmts (.Loop body :: ss')) post
        (mkLoopAndContITree ctx it_loop it_ss?) := by
  cases hnorm : post.normal? with
  | none =>
    rw [hnorm] at hcons
    refine ⟨none, .consDiverge hcons⟩
  | some Ω_a =>
    rw [hnorm] at hcons
    rcases hcons with ⟨hloop, it_ss, hss⟩
    have hw : post.withNormal Ω_a = post := by
      rcases post with ⟨n, r, b, c⟩
      dsimp only at hnorm
      subst hnorm; rfl
    rw [← hw] at hloop
    exact ⟨some it_ss, .cons hloop hss⟩

/-- Loop back-edge & exit refinement predicate tying `post_body` to `SymPost.enterLoop Ω_inv`
    for `extractLoopFromCertifiedInvWithITree?`. -/
def LoopContRefines {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω_inv : SymState) (postLoop : SymPost) (post_body : SymPost) : Prop :=
  (∀ Ω_n, post_body.normal? = some Ω_n → StateRel krate opaqueAdts Ω_n Ω_inv) ∧
  (∀ Ω_c, post_body.cont 0 = some Ω_c → StateRel krate opaqueAdts Ω_c Ω_inv) ∧
  ∃ xf_post, SymPostRefines krate opaqueAdts ctx sglob post_body (postLoop.enterLoop Ω_inv) xf_post

/-- Canonical `SymPost` helper for `Loop` break-exit normalization (`brk0Join?`). -/
def loopPostOf (post : SymPost) : Option SymState → SymPost
  | some Ω_a => post.withNormal Ω_a
  | none => { post with normal? := none }

/-- Extract a certified `SymEval.loop` `ITree` from a `CertifiedLoopInvariant` (`synthesizeLoopInvariant?`)
    paired with a higher-order body evaluator `evalBody`. -/
def extractLoopFromCertifiedInvWithITree? {Eff : Effect.{0}} {krate : Crate}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (extractTrace : SymState → List StateRelStep →
      Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))))
    (evalBody : SymState → SymPost →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (Ω₀ : SymState) (cert : CertifiedLoopInvariant) (post : SymPost) :
    Option (Option SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) :=
  match extractTrace Ω₀ cert.initTrace with
  | none => none
  | some (Ω_i, xf_init) =>
    if !Ω_i.beq cert.Ω_inv then none
    else
      let brk0Join? := cert.postBreak?.map Prod.fst
      let postLoop := loopPostOf post brk0Join?
      (evalBody cert.Ω_inv (postLoop.enterLoop cert.Ω_inv)).map fun it_body =>
        (brk0Join?, mkLoopStepITree ctx xf_init it_body)

theorem extractLoopFromCertifiedInvWithITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat}
    {extractTrace : SymState → List StateRelStep →
      Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))}
    {evalBody : SymState → SymPost →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    (hRelSound : ∀ Ω_src tr Ω_dst xf,
      StaticGlobalSigValid Ω_src sglob →
      extractTrace Ω_src tr = some (Ω_dst, xf) →
      StaticLoansMono Ω_src Ω_dst ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω_src Ω_dst xf)
    {Ω₀ : SymState} {body : Block} {cert : CertifiedLoopInvariant} {post : SymPost}
    {brk0Join? : Option SymState}
    {it_out : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hs0 : StaticGlobalSigValid Ω₀ sglob)
    (hBodySound : ∀ Ω_i post_b it_b,
      StaticGlobalSigValid Ω_i sglob →
      evalBody Ω_i post_b = some it_b →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_i (.stmts body.statements) post_b it_b)
    (h : extractLoopFromCertifiedInvWithITree? ctx extractTrace evalBody Ω₀ cert post =
      some (brk0Join?, it_out)) :
    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ (.stmt (.Loop body))
      (loopPostOf post brk0Join?) it_out := by
  dsimp only [extractLoopFromCertifiedInvWithITree?] at h
  cases hx : extractTrace Ω₀ cert.initTrace with
  | none => rw [hx] at h; cases h
  | some p =>
    rcases p with ⟨Ω_i, xf_init⟩
    rw [hx] at h; dsimp only at h
    cases hbeq : Ω_i.beq cert.Ω_inv with
    | false => simp [hbeq] at h
    | true =>
      simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨it_b, hevB, rfl, rfl⟩
      have heq := SymState.beq_sound hbeq; subst heq
      obtain ⟨hm, hinit⟩ := hRelSound Ω₀ cert.initTrace cert.Ω_inv xf_init hs0 hx
      exact .loop hinit (hBodySound cert.Ω_inv _ it_b (StaticGlobalSigValid.mono hs0 hm) hevB)

/-- 100% computable `CertifiedLoopInvariant` loop extractor backed by `extractStateRelTracePureITree?`. -/
def extractLoopFromCertifiedInvITree? {Eff : Effect.{0}} (krate : Crate)
    (opaqueAdts : List TypeDeclId) {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (evalBody : SymState → SymPost →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (Ω₀ : SymState) (cert : CertifiedLoopInvariant) (post : SymPost) :
    Option (Option SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) :=
  extractLoopFromCertifiedInvWithITree? ctx
    (extractStateRelTracePureITree? krate opaqueAdts ctx) evalBody Ω₀ cert post

theorem extractLoopFromCertifiedInvITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat}
    {evalBody : SymState → SymPost →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    {Ω₀ : SymState} {body : Block} {cert : CertifiedLoopInvariant} {post : SymPost}
    {brk0Join? : Option SymState}
    {it_out : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hs0 : StaticGlobalSigValid Ω₀ sglob)
    (hBodySound : ∀ Ω_i post_b it_b,
      StaticGlobalSigValid Ω_i sglob →
      evalBody Ω_i post_b = some it_b →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_i (.stmts body.statements) post_b it_b)
    (h : extractLoopFromCertifiedInvITree? krate opaqueAdts ctx evalBody Ω₀ cert post =
      some (brk0Join?, it_out)) :
    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ (.stmt (.Loop body))
      (loopPostOf post brk0Join?) it_out :=
  extractLoopFromCertifiedInvWithITree?_sound ctx
    (fun _ _ _ _ hvs hex =>
      let ⟨hm, hrel, _⟩ := extractStateRelTracePureITree?_sound ctx hvs hex; ⟨hm, hrel⟩)
    hs0 hBodySound h

/-- Build a `SymStmtCert.loop` certificate directly from a `CertifiedLoopInvariant` and body
    statement certificates (`synthesizeLoopInvariant?` → `SymStmtCert`). -/
def mkLoopStmtCertOfCertifiedInv (cert : CertifiedLoopInvariant)
    (bodyCerts : List SymStmtCert) (preReorg : List ReorgStep := []) (preRel : List StateRelStep := []) :
    SymStmtCert :=
  .loop preReorg preRel cert.Ω_inv cert.initTrace bodyCerts (cert.postBreak?.map Prod.fst)

/-- Prepend `extractBreakPostReorgITree?` onto a post-break continuation `SymEval` block
    via `SymEval.reorgPre`, tearing down regionless `A_loop` abstractions on `Break 0` (`[AU-2]`). -/
def extractBreakPostContITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω_brk : SymState)
    (extractCont : SymState → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (deadLocals : List LocalId := []) (fuel : Nat := 64) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) :=
  match extractBreakPostReorgITree? krate opaqueAdts ctx Ω_brk deadLocals fuel with
  | none => none
  | some (Ω_post, _, xf) =>
    (extractCont Ω_post).map fun it_cont => (Ω_post, fun env => xf env >>= it_cont)

theorem extractBreakPostContITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω_brk Ω_post : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {extractCont : SymState → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    {it_out : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {deadLocals : List LocalId} {fuel : Nat}
    (hsBrk : StaticGlobalSigValid Ω_brk sglob)
    (hCont : ∀ Ω_p it_c,
      StaticGlobalSigValid Ω_p sglob →
      extractCont Ω_p = some it_c →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_p tgt post it_c)
    (h : extractBreakPostContITree? krate opaqueAdts ctx Ω_brk extractCont deadLocals fuel = some (Ω_post, it_out))
    (htgt : tgt.isStmtOrStmts = true := by rfl) :
    StaticLoansMono Ω_brk Ω_post ∧
    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_brk tgt post it_out := by
  dsimp only [extractBreakPostContITree?] at h
  cases hex : extractBreakPostReorgITree? krate opaqueAdts ctx Ω_brk deadLocals fuel with
  | none => rw [hex] at h; cases h
  | some p =>
    rcases p with ⟨Ω', tr, xf⟩
    rw [hex] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨it_c, hc, rfl, rfl⟩
    obtain ⟨hm, hre, _⟩ := extractBreakPostReorgITree?_sound ctx hsBrk hex
    exact ⟨hm, .reorgPre hre (hCont Ω' it_c (StaticGlobalSigValid.mono hsBrk hm) hc) htgt⟩

end LoopsAndPostReorg

/-! ## Section 3: Signature-Only `InferRemSlots`, `InitSymDag` / `FinalSymDag`, & Computable Packagers -/

section DagFnWrapper

/-- Output of signature-only `inferSigSlots?` + `mkInitSymResult?` entry synthesis. -/
structure DagFnSigInitResult where
  info    : InferredSigSlots
  initRes : InitSymResult

/-- Synthesize `InferredSigSlots` (`InferRemSlots.lean`) and `InitSymDag` entry state (`DagAndSig.lean`)
    purely from `krate` and `fd`. -/
def initDagFnEntry? (krate : Crate) (fd : FunDecl) (aliasFuel : Nat := 64) :
    Option DagFnSigInitResult :=
  match inferSigSlots? krate aliasFuel fd, mkInitSymResult? krate fd aliasFuel with
  | some info, some initRes =>
    if info == initRes.info then some { info, initRes } else none
  | _, _ => none

theorem initDagFnEntry?_sound {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {res : DagFnSigInitResult}
    (h : initDagFnEntry? krate fd aliasFuel = some res) :
    inferSigSlots? krate aliasFuel fd = some res.info ∧
    res.info.isDag = true ∧
    res.info = res.initRes.info ∧
    InitSymDag krate fd aliasFuel res.initRes.info res.initRes.mainAbsIds res.initRes.pipeAbsIds
      res.initRes.extEntries res.initRes.extEntriesPipe res.initRes.paramVals res.initRes.state := by
  dsimp only [initDagFnEntry?] at h
  cases hi : inferSigSlots? krate aliasFuel fd with
  | none => rw [hi] at h; cases h
  | some info =>
    cases hm : mkInitSymResult? krate fd aliasFuel with
    | none => rw [hi, hm] at h; cases h
    | some initRes =>
      rw [hi, hm] at h; dsimp only at h
      split at h <;> try contradiction
      rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq] at h; subst h
      have hdag := mkInitSymResult?_sound hm
      have hdagB : info.isDag = true := by
        rw [heq]; generalize initRes.state = st at hdag; cases hdag; assumption
      exact ⟨rfl, hdagB, heq, hdag⟩

/-- Executable `FinalSymDag` preparation result (`prepFinalSymDag?`) with Layer-1 `ITree` transformers
    and `valOf` return-value extractor (`FinalRetExtract`). -/
structure FinalSymPrepITreeResult {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  prepRes  : FinalSymPrepResult
  xfReorg  : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)
  xfRel    : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)
  valOf    : SymExecEnv ctx → Option (ctx.carrier prepRes.contract.info.sig.output)

/-- 100% computable `FinalSymDag` preparation & `Return` suffix extractor parameterized by `extractTrace`. -/
def extractFinalSymDagWithITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (extractTrace : SymState → List StateRelStep →
      Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))))
    (initRes : InitSymResult) (Ω_preRet : SymState) (prepFuel : Nat := 64) :
    Option (FinalSymPrepITreeResult ctx) :=
  match prepFinalSymDag? krate opaqueAdts initRes Ω_preRet prepFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
  | none => none
  | some prepRes =>
    if !prepRes.endState.checkBoxDerefPtrsAlive 16 then none
    else if !tebStaticLoansMonoB initRes.state prepRes.endState then none
    else if !dagPrep_canEvalFn krate opaqueAdts prepRes.endState ctx.aliasFuel (prepFuel + 16)
        prepRes.contract.retVal prepRes.contract.info.sig.output then none
    else match extractPostReorgITree? krate opaqueAdts ctx Ω_preRet prepRes.reorgTrace with
    | none => none
    | some (Ω_mid, xfReorg) =>
      if !Ω_mid.beq prepRes.midState then none
      else match Ω_mid.getLocal? 0 with
      | some (.live v_ret) =>
        if !v_ret.isOwnedReturned then none
        else match extractTrace Ω_mid prepRes.stateRelTrace with
        | none => none
        | some (Ω_end, xfRel) =>
          if !Ω_end.beq prepRes.endState then none
          else
            let valOf : SymExecEnv ctx → Option (ctx.carrier prepRes.contract.info.sig.output) :=
              fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
                (prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output
            some { prepRes, xfReorg, xfRel, valOf }
      | _ => none

/-- 100% computable `FinalSymDag` extractor backed by `extractStateRelTracePureITree?`. -/
def extractFinalSymDagITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (initRes : InitSymResult) (Ω_preRet : SymState) (prepFuel : Nat := 64) :
    Option (FinalSymPrepITreeResult ctx) :=
  extractFinalSymDagWithITree? krate opaqueAdts ctx
    (extractStateRelTracePureITree? krate opaqueAdts ctx) initRes Ω_preRet prepFuel

private theorem tlc_finalSymDag_contract_info_eq {krate : Crate} {initRes : InitSymResult}
    {Ω' : SymState} {opaqueAdts : List TypeDeclId} {Ω_fin : SymState} {contract : FinalSymContract}
    (h : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) : contract.info = initRes.info := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => subst hc; rfl

theorem extractFinalSymDagWithITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat}
    {extractTrace : SymState → List StateRelStep →
      Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))}
    (hRelSound : ∀ Ω_src tr Ω_dst xf,
      StaticGlobalSigValid Ω_src sglob →
      extractTrace Ω_src tr = some (Ω_dst, xf) →
      StaticLoansMono Ω_src Ω_dst ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω_src Ω_dst xf)
    {initRes : InitSymResult} {Ω_preRet : SymState} {prepFuel : Nat}
    {res : FinalSymPrepITreeResult ctx}
    (hInit : InitSymDag krate fd ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (hsInit : StaticGlobalSigValid initRes.state sglob)
    (hsPre : StaticGlobalSigValid Ω_preRet sglob)
    (h : extractFinalSymDagWithITree? krate opaqueAdts ctx extractTrace initRes Ω_preRet prepFuel = some res) :
    FinalSymDag krate initRes res.prepRes.endState opaqueAdts res.prepRes.finalState res.prepRes.contract ∧
    StaticLoansMono initRes.state res.prepRes.endState ∧
    FinalRetExtract krate opaqueAdts fd ctx sglob res.prepRes.endState res.prepRes.contract res.valOf ∧
    SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_preRet [.Return]
      (SymPost.ofRet res.prepRes.endState)
      (fun env => res.xfReorg env >>=
        (tebWrapPostWeaken ctx (fun | .ret => res.xfRel | _ => fun env => pure env)
          (fun env => pure (.ret env)))) := by
  dsimp only [extractFinalSymDagWithITree?] at h
  cases hp : prepFinalSymDag? krate opaqueAdts initRes Ω_preRet prepFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
  | none => rw [hp] at h; cases h
  | some prepRes =>
    rw [hp] at h; dsimp only at h
    split at h <;> try contradiction
    rename_i hal
    split at h <;> try contradiction
    rename_i hmonoB
    split at h <;> try contradiction
    rename_i hcan
    cases hre : extractPostReorgITree? krate opaqueAdts ctx Ω_preRet prepRes.reorgTrace with
    | none => rw [hre] at h; cases h
    | some q =>
      rcases q with ⟨Ω_mid, xfReorg⟩
      rw [hre] at h; dsimp only at h
      split at h <;> try contradiction
      rename_i hbeqM
      cases h0 : Ω_mid.getLocal? 0 with
      | none => rw [h0] at h; cases h
      | some sl =>
        cases sl with
        | dead _ => rw [h0] at h; cases h
        | live v_ret =>
          rw [h0] at h; dsimp only at h
          split at h <;> try contradiction
          rename_i hret
          cases hsr : extractTrace Ω_mid prepRes.stateRelTrace with
          | none => rw [hsr] at h; cases h
          | some r =>
            rcases r with ⟨Ω_end, xfRel⟩
            rw [hsr] at h; dsimp only at h
            split at h <;> try contradiction
            rename_i hbeqE
            simp only [Option.some.injEq] at h; subst h
            have hfinDag := (prepFinalSymDag?_sound hp).2.2.2.2
            have hmonoInit : StaticLoansMono initRes.state prepRes.endState :=
              tebStaticLoansMonoB_sound (by simpa using hmonoB)
            have hcan' : dagPrep_canEvalFn krate opaqueAdts prepRes.endState ctx.aliasFuel (prepFuel + 16)
                prepRes.contract.retVal prepRes.contract.info.sig.output = true := by
              simpa using hcan
            have hret' : v_ret.isOwnedReturned = true := by simpa using hret
            have heqM := SymState.beq_sound (by simpa using hbeqM : Ω_mid.beq prepRes.midState = true)
            have heqE := SymState.beq_sound (by simpa using hbeqE : Ω_end.beq prepRes.endState = true)
            obtain ⟨hmR, hxfR, _⟩ := extractPostReorgITree?_sound ctx hsPre hre
            obtain ⟨_, hxfS⟩ := hRelSound Ω_mid prepRes.stateRelTrace Ω_end xfRel
              (StaticGlobalSigValid.mono hsPre hmR) hsr
            have hinfC : inferSigSlots? krate ctx.aliasFuel fd = some prepRes.contract.info := by
              have hsig : inferSigSlots? krate ctx.aliasFuel fd = some initRes.info := by
                generalize initRes.state = st at hInit; cases hInit; assumption
              rw [tlc_finalSymDag_contract_info_eq hfinDag]; exact hsig
            have hxfS' : StateRelWithEnv krate opaqueAdts ctx sglob Ω_mid prepRes.endState xfRel := heqE ▸ hxfS
            have hevRet : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_preRet [.Return]
                (SymPost.ofRet prepRes.endState)
                (fun env => xfReorg env >>=
                  (tebWrapPostWeaken ctx (fun | .ret => xfRel | _ => fun env => pure env)
                    (fun env => pure (.ret env)))) :=
              .reorgPre hxfR (.consDiverge (.postWeaken
                (xf := fun | .ret => xfRel | _ => fun env => pure env)
                (.«return» h0 hret' (rfl : ({ SymPost.ofRet prepRes.endState with normal? := none, ret? := some Ω_mid }.get .ret) = some Ω_mid))
                (fun o Ω₁ ho => by
                  cases o with
                  | cont_normal | brk _ | cont_loop _ => simp [SymPost.get, SymPost.ofRet] at ho
                  | ret => simp only [SymPost.get] at ho; cases ho; exact ⟨prepRes.endState, rfl, hxfS'⟩)))
            refine ⟨hfinDag, hmonoInit,
              ⟨hinfC, fun env a => evalSymValFn?_spec (StaticGlobalSigValid.mono hsInit hmonoInit) hcan' env.vals a⟩,
              hevRet⟩

theorem extractFinalSymDagITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {initRes : InitSymResult} {Ω_preRet : SymState} {prepFuel : Nat}
    {res : FinalSymPrepITreeResult ctx}
    (hInit : InitSymDag krate fd ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (hsInit : StaticGlobalSigValid initRes.state sglob)
    (hsPre : StaticGlobalSigValid Ω_preRet sglob)
    (h : extractFinalSymDagITree? krate opaqueAdts ctx initRes Ω_preRet prepFuel = some res) :
    FinalSymDag krate initRes res.prepRes.endState opaqueAdts res.prepRes.finalState res.prepRes.contract ∧
    StaticLoansMono initRes.state res.prepRes.endState ∧
    FinalRetExtract krate opaqueAdts fd ctx sglob res.prepRes.endState res.prepRes.contract res.valOf ∧
    SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_preRet [.Return]
      (SymPost.ofRet res.prepRes.endState)
      (fun env => res.xfReorg env >>=
        (tebWrapPostWeaken ctx (fun | .ret => res.xfRel | _ => fun env => pure env)
          (fun env => pure (.ret env)))) :=
  extractFinalSymDagWithITree?_sound ctx
    (fun _ _ _ _ hvs hex =>
      let ⟨hm, hrel, _⟩ := extractStateRelTracePureITree?_sound ctx hvs hex; ⟨hm, hrel⟩)
    hInit hsInit hsPre h

/-- 100% computable higher-order `BorrowChecksCharonGen` constructor parameterized by any
    statement-block soundness witness (`extractBody`), wiring `inferSigSlots?`, `mkInitSymResult?`,
    `prepFinalSymDag?`, `FinalSymDag`, and `evalSymValFn?_spec` (`0` `noncomputable`). -/
def certifyDagFnFromBodyExtractor? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (preRetState : SymState) (prepFuel : Nat := 64)
    (extractBody : ∀ (ctx : PolyTyCtx Eff krate fd),
      StructuredBody → InitSymResult → FinalSymPrepResult →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (hpreCond : ∀ sb initRes prepRes,
      fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
      prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
      StaticLoansMono initRes.state prepRes.endState ∧
      dagPrep_canEvalFn krate opaqueAdts prepRes.endState aliasFuel (prepFuel + 16)
        prepRes.contract.retVal prepRes.contract.info.sig.output = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts initRes,
      mkInitSymResult? krate fd aliasFuel = some initRes →
      StaticGlobalSigValid initRes.state (l1Env.sglobOf tyCarriers constVals layouts dicts))
    (hbody : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb initRes prepRes,
        fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
        prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
        StaticGlobalSigValid initRes.state sglob →
        ∃ it, extractBody ctx sb initRes prepRes = some it ∧
          SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it)
    (hmodel : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb initRes prepRes it,
        fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
        prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
        extractBody ctx sb initRes prepRes = some it →
        SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
          sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it →
        ∀ args env₀, env₀.innerOrigin = id → env₀.usedOrigins = initRes.state.allLoans →
          env₀.backs = initParamBacks ctx initRes →
          (∃ hinf : inferSigSlots? krate aliasFuel fd = some initRes.info,
            InitParamEnv krate opaqueAdts ctx sglob initRes.state initRes.info initRes.paramVals
              (cast (by simp only [ParamTuple, hinf]; rfl) args) env₀.vals) →
          ∀ hinfC : inferSigSlots? krate aliasFuel fd = some prepRes.contract.info,
            f_poly_itree tyCarriers constVals layouts dicts args = (it env₀ >>= fun
              | .ret env_end => evalFinalRetAndBacks krate fd ctx initRes prepRes.contract hinfC
                  (fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
                    (prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output) env_end
              | _ => Aeneas.ITree.ub "non-return exit in fn body")) :
    Option (BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env) :=
  match hsb : fd.body, hinit? : mkInitSymResult? krate fd aliasFuel with
  | some sb, some initRes =>
    match hprep? : prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) with
    | some prepRes =>
      some
        { sb, hsb, initRes, hinit := mkInitSymResult?_sound hinit?
          hcert := fun tyCarriers constVals layouts dicts => by
            let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
            let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
            let ctx : PolyTyCtx Eff krate fd :=
              { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
            let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
            have hsglob' := hsglob tyCarriers constVals layouts dicts initRes hinit?
            have hinitDag := mkInitSymResult?_sound hinit?
            have hfinDag := (prepFinalSymDag?_sound hprep?).2.2.2.2
            obtain ⟨hmono, hcan⟩ := hpreCond sb initRes prepRes hsb hinit? hprep?
            have hbody' := hbody tyCarriers constVals layouts dicts
            dsimp only [adtCodec, copyOracle, ctx, sglob] at hbody'
            obtain ⟨it, hex, hit⟩ := hbody' sb initRes prepRes hsb hinit? hprep? hsglob'
            have hinfC : inferSigSlots? krate aliasFuel fd = some prepRes.contract.info := by
              have hsig : inferSigSlots? krate aliasFuel fd = some initRes.info := by
                generalize initRes.state = st at hinitDag; cases hinitDag; assumption
              rw [tlc_finalSymDag_contract_info_eq hfinDag]; exact hsig
            exact ⟨hsglob', prepRes.endState, prepRes.finalState, prepRes.contract, it,
              (fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
                (prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output),
              hit, hfinDag,
              ⟨hinfC, fun env a => evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob' hmono) hcan env.vals a⟩,
              by have hm' := hmodel tyCarriers constVals layouts dicts
                 dsimp only [adtCodec, copyOracle, ctx, sglob] at hm' ⊢
                 exact hm' sb initRes prepRes it hsb hinit? hprep? hex hit⟩ }
    | none => none
  | _, _ => none

theorem certifyDagFnFromBodyExtractor?_isSome {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel}
    {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {preRetState : SymState} {prepFuel : Nat}
    {extractBody : ∀ (ctx : PolyTyCtx Eff krate fd),
      StructuredBody → InitSymResult → FinalSymPrepResult →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    {hpreCond : ∀ sb initRes prepRes,
      fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
      prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
      StaticLoansMono initRes.state prepRes.endState ∧
      dagPrep_canEvalFn krate opaqueAdts prepRes.endState aliasFuel (prepFuel + 16)
        prepRes.contract.retVal prepRes.contract.info.sig.output = true}
    {hsglob : ∀ tyCarriers constVals layouts dicts initRes,
      mkInitSymResult? krate fd aliasFuel = some initRes →
      StaticGlobalSigValid initRes.state (l1Env.sglobOf tyCarriers constVals layouts dicts)}
    {hbody : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb initRes prepRes,
        fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
        prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
        StaticGlobalSigValid initRes.state sglob →
        ∃ it, extractBody ctx sb initRes prepRes = some it ∧
          SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it}
    {hmodel : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb initRes prepRes it,
        fd.body = some sb → mkInitSymResult? krate fd aliasFuel = some initRes →
        prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes →
        extractBody ctx sb initRes prepRes = some it →
        SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
          sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it →
        ∀ args env₀, env₀.innerOrigin = id → env₀.usedOrigins = initRes.state.allLoans →
          env₀.backs = initParamBacks ctx initRes →
          (∃ hinf : inferSigSlots? krate aliasFuel fd = some initRes.info,
            InitParamEnv krate opaqueAdts ctx sglob initRes.state initRes.info initRes.paramVals
              (cast (by simp only [ParamTuple, hinf]; rfl) args) env₀.vals) →
          ∀ hinfC : inferSigSlots? krate aliasFuel fd = some prepRes.contract.info,
            f_poly_itree tyCarriers constVals layouts dicts args = (it env₀ >>= fun
              | .ret env_end => evalFinalRetAndBacks krate fd ctx initRes prepRes.contract hinfC
                  (fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
                    (prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output) env_end
              | _ => Aeneas.ITree.ub "non-return exit in fn body")}
    {sb : StructuredBody} {initRes : InitSymResult} {prepRes : FinalSymPrepResult}
    (hsb : fd.body = some sb) (hinit : mkInitSymResult? krate fd aliasFuel = some initRes)
    (hprep : prepFinalSymDag? krate opaqueAdts initRes preRetState prepFuel (fdLocalSymTyHint? krate aliasFuel fd) = some prepRes) :
    (certifyDagFnFromBodyExtractor? f_poly_itree opaqueAdts calleeSpecs l1Env
      preRetState prepFuel extractBody hpreCond hsglob hbody hmodel).isSome = true := by
  dsimp only [certifyDagFnFromBodyExtractor?]
  split
  · rename_i sb' initRes' hsb' hinit'
    rw [hsb, Option.some.injEq] at hsb'; subst hsb'
    rw [hinit, Option.some.injEq] at hinit'; subst hinit'
    split
    · rfl
    · rename_i hprep'; rw [hprep] at hprep'; cases hprep'
  · rename_i hnone
    exact False.elim (hnone sb initRes hsb hinit)

/-- 100% computable `SymBodyCert` → `BorrowChecksCharonGen` packager (`0` `noncomputable`),
    discharging `checkBorrowChecksCharon?` directly inside `certifyDagFnFromBodyExtractor?`. -/
def certifyDagFnFromSymBodyCert? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (spec : SymOracleSpec) (cert : SymBodyCert)
    (hspec : CalleeSpecTableMatches spec calleeSpecs)
    (hchk : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts initRes,
      mkInitSymResult? krate fd aliasFuel = some initRes →
      StaticGlobalSigValid initRes.state (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
        intros; exact StaticGlobalSig.empty_valid _ _)
    (hmodel : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb initRes prepRes it,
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
        obtain ⟨sb', initRes', prepRes, hsb', hinit'?, hinitDag, hprep?, hfinDag, hmono, hcan, heval⟩ :=
          checkBorrowChecksCharon?_sound hchk
        rw [hsb] at hsb'; cases hsb'; rw [hinit?] at hinit'?; cases hinit'?
        obtain ⟨hdrop, hcall⟩ := hspec tyCarriers constVals layouts dicts adtCodec copyOracle
        obtain ⟨it, hit⟩ := heval ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle rfl hdrop hcall hsglob'
        have hinfC : inferSigSlots? krate ctx.aliasFuel fd = some prepRes.contract.info := by
          have hsig : inferSigSlots? krate aliasFuel fd = some initRes.info := by
            generalize initRes.state = st at hinitDag; cases hinitDag; assumption
          rw [tlc_finalSymDag_contract_info_eq hfinDag]; exact hsig
        exact ⟨hsglob', prepRes.endState, prepRes.finalState, prepRes.contract, it,
          (fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
            (cert.prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output),
          hit, hfinDag,
          ⟨hinfC, fun env a => evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob' hmono) hcan env.vals a⟩,
          by have hm' := hmodel tyCarriers constVals layouts dicts sb initRes prepRes it hsb hinit? hprep? hsglob' hit
             dsimp only [adtCodec, copyOracle, ctx, sglob] at hm' ⊢; exact hm'⟩ }

/-- 100% computable `BorrowChecksDropGlue` constructor parameterized by a body extractor. -/
def certifyDagDropGlueFromExtractor? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal)
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (Ω₀ Ω_end : SymState)
    (hinit : InitSymDropGlue ty ptrLoan v_init Ω₀)
    (hfin : FinalSymDropGlue ty ptrLoan v_init Ω_end)
    (extractBody : ∀ (ctx : PolyTyCtx Eff krate fd),
      StructuredBody → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (hsglob : ∀ tyCarriers constVals layouts dicts,
      StaticGlobalSigValid Ω₀ (l1Env.sglobOf tyCarriers constVals layouts dicts))
    (hbody : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb, fd.body = some sb → StaticGlobalSigValid Ω₀ sglob →
        ∃ it, extractBody ctx sb = some it ∧
          SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            sb.argCount Ω₀ sb.body.statements (SymPost.ofRet Ω_end) it)
    (hmodel : ∀ tyCarriers constVals layouts dicts,
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb it, fd.body = some sb → extractBody ctx sb = some it →
        SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
          sb.argCount Ω₀ sb.body.statements (SymPost.ofRet Ω_end) it →
        ∀ a_self env₀, env₀.innerOrigin = id → env₀.usedOrigins = Ω₀.allLoans →
          env₀.backs = (fun _ _ => pure (SlotValMap.empty ctx)) →
          EvalSymVal krate opaqueAdts ctx sglob Ω₀ env₀.vals v_init ty a_self →
          dropModel tyCarriers constVals layouts dicts a_self =
            (it env₀ >>= fun | .ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue")) :
    Option (BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env) :=
  match hsb : fd.body with
  | none => none
  | some sb =>
    some
      { sb, hsb, Ω₀, hinit
        hcert := fun tyCarriers constVals layouts dicts => by
          let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
          let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
          let ctx : PolyTyCtx Eff krate fd :=
            { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
          let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
          have hsglob' := hsglob tyCarriers constVals layouts dicts
          have hbody' := hbody tyCarriers constVals layouts dicts
          dsimp only [adtCodec, copyOracle, ctx, sglob] at hbody'
          obtain ⟨it, hex, hit⟩ := hbody' sb hsb hsglob'
          exact ⟨hsglob', Ω_end, it, hit, hfin,
            by have hm' := hmodel tyCarriers constVals layouts dicts
               dsimp only [adtCodec, copyOracle, ctx, sglob] at hm' ⊢
               exact hm' sb it hsb hex hit⟩ }

/-- 100% computable `SymDropGlueCert` → `BorrowChecksDropGlue` packager (`0` `noncomputable`). -/
def certifyDagDropGlueFromCert? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (spec : SymOracleSpec) (cert : SymDropGlueCert)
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
      ∀ sb it, fd.body = some sb → StaticGlobalSigValid Ω₀ sglob →
        SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
          sb.argCount Ω₀ sb.body.statements (SymPost.ofRet cert.endState) it →
        ∀ a_self env₀, env₀.innerOrigin = id → env₀.usedOrigins = Ω₀.allLoans →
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
        obtain ⟨sb', hsb', _, hfin, heval⟩ := checkBorrowChecksDropGlue?_sound hchk
        rw [hsb] at hsb'; cases hsb'
        obtain ⟨hdrop, hcall⟩ := hspec tyCarriers constVals layouts dicts adtCodec copyOracle
        obtain ⟨it, hit⟩ := heval ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle rfl hdrop hcall hsglob'
        exact ⟨hsglob', cert.endState, it, hit, hfin,
          by have hm' := hmodel tyCarriers constVals layouts dicts sb it hsb hsglob' hit
             dsimp only [adtCodec, copyOracle, ctx, sglob] at hm' ⊢; exact hm'⟩ }

end DagFnWrapper

/-! ## Section 4: Kernel-Checked `by cbv` & Structural Sanity Canaries -/

section KernelCanaries

private abbrev tlcU64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev tlcU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev tlcUnitLLBC : MiniRust.LLBC.Reg.Ty := .Adt ⟨9, ⟨[], [], [], []⟩, some (.Tuple 0)⟩
private abbrev tlcR0 : RegionVar := .free 0

private def tlcCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "Option", shortName := "Option" }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m76a_canary", targets := [], typeDecls := #[some optDecl]
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def tlcCanaryOptUnitFd : FunDecl :=
  { id := 0, itemMeta := { name := "id_unit", shortName := "id_unit" }, generics := {}
    signature := { inputs := [], output := tlcUnitLLBC }
    body := some
      { argCount := 0
        locals := [{ index := 0, ty := tlcUnitLLBC }]
        body := { statements :=
          [ .Assign { kind := .Local 0, ty := tlcUnitLLBC }
              (.Use (.Const { kind := .Adt none [], ty := tlcUnitLLBC }) false)
          , .Return ] } } }

private def tlcCanaryJoinFd : FunDecl :=
  let optRefLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt { id := 0, generics := { regions := [], types := [.Ref tlcU64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })], constGenerics := [], traitRefs := [] }, builtin := none }
  { id := 1, itemMeta := { name := "opt_join", shortName := "opt_join" }, generics := { numRegions := 1 }
    signature := { inputs := [], output := optRefLLBC }
    body := some { argCount := 0, locals := [{ index := 0, ty := optRefLLBC }], body := { statements := [.Return] } } }

private def tlcCanary1Ok : Bool :=
  let ctx : PolyTyCtx EmptyE tlcCanaryCrate tlcCanaryJoinFd :=
    { tyCarriers := default, constVals := default, layouts := default, dicts := PUnit.unit }
  let Ω₁ : SymState :=
    { (SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.borrowMut 10 (.int (.Unsigned .U64) 7)]))) with
      abs := [{ id := 1, regions := [tlcR0], entries := [.loanMut 10 tlcU64Sym] }] }
  let Ω₂ : SymState :=
    { (SymState.empty.setLocal 0 (.live (.variant 0 0 0 []))) with
      abs := [{ id := 1, regions := [tlcR0], entries := [] }] }
  let expectedTy : SymTy := .adt 0 [] [.ref tlcR0 tlcU64Sym .Mut] [] []
  match solveAndExtractJoinBranchesITree? tlcCanaryCrate [] ctx [Ω₁, Ω₂] with
  | some (Ω_join, _, xfs) =>
    xfs.length == 2 &&
    (match Ω_join.getLocal? 0 with
     | some (.live (.symB _ ty)) => ty == expectedTy
     | _ => false)
  | none => false

/-- **Canary 1 (Computable `solveAndExtractJoinBranchesITree?` by `cbv`)**:
    Synthesizes the 2-way `Option<&'0 mut u64>` join (`Some(&mut x)` vs `None`) AND extracts two
    computable `StateRelWithEnv` `ITree` transformers (`0` `noncomputable`!). -/
private example : tlcCanary1Ok = true := by cbv

private def tlcCanary2Ok : Bool :=
  let ctx : PolyTyCtx EmptyE tlcCanaryCrate tlcCanaryOptUnitFd :=
    { tyCarriers := default, constVals := default, layouts := default, dicts := PUnit.unit }
  let optTy : SymTy := .adt 0 [] [.ref tlcR0 tlcU64Sym .Mut] [] []
  let A_sig : RegionAbs := { id := 1, regions := [tlcR0], parents := [], entries := [], canEnd := false }
  let A_loop : RegionAbs :=
    { id := 2, regions := [], parents := []
      entries := [.projLoans 10 optTy [tlcR0], .borrowMut 5 (.ignored tlcU64Sym)], canEnd := true }
  let Ω_ret : SymState :=
    { (((SymState.empty.setLocal 0 (.live .unit))
        |>.setLocal 1 (.live (.symB 10 optTy)))
        |>.setLocal 2 (.live (.loanMut 5 tlcU64Sym))) with
      abs := [A_sig, A_loop] }
  let Ω_brk : SymState :=
    { (SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 42))).setAnon 0 (.borrowMut 7 (.int (.Unsigned .U64) 1)) with
      abs := [{ id := 3, regions := [], parents := [], entries := [.loanMut 7 tlcU64Sym], canEnd := true }] }
  let brkOk := match extractBreakPostReorgITree? tlcCanaryCrate [] ctx Ω_brk with
    | some (Ω_b', _, _) => Ω_b'.abs.isEmpty && !Ω_b'.hasLoan 7
    | none => false
  let retOk := match extractReturnTeardownITree? tlcCanaryCrate [] ctx Ω_ret with
    | some tIT =>
      tIT.leaves.length == 2 &&
      tIT.leaves.all (fun Ω_l =>
        !hasNonRetOuterEnvLoan Ω_l && noLeakedNonRetBorrows Ω_l &&
        Ω_l.abs.all (fun A => !A.canEnd))
    | none => false
  brkOk && retOk

/-- **Canary 2 (Computable `extractBreakPostReorgITree?` & `extractReturnTeardownITree?` by `cbv`)**:
    Tears down a regionless loop abstraction on `Break 0` and extracts the 2-leaf `.symB` enum
    `ReturnTeardownITree` on `Option<&'0 mut u64>`. -/
private example : tlcCanary2Ok = true := by cbv

/-- **Canary 3 (Certified `.tau`-guarded `mkLoopStepITree` + `extractLoopFromCertifiedInvITree?`)**:
    Given any `CertifiedLoopInvariant` from `synthesizeLoopInvariant?` and a sound `evalBody`,
    `extractLoopFromCertifiedInvITree?` produces a certified `SymEval.loop` `ITree.loop` step. -/
private example {Eff : Effect.{0}} {fd : FunDecl} (ctx : PolyTyCtx Eff tlcCanaryCrate fd)
    {sglob : StaticGlobalSig Eff tlcCanaryCrate fd ctx}
    {dropOracle : DropSpecOracle Eff tlcCanaryCrate ctx} {callOracle : CallSpecOracle Eff tlcCanaryCrate ctx}
    {argCount : Nat} {Ω₀ : SymState} {body : Block} {post : SymPost}
    {evalBody? : SymState → Option LoopBodySummary}
    {evalBodyIT : SymState → SymPost → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    {cert : CertifiedLoopInvariant}
    {brk0Join? : Option SymState}
    {it_loop : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hs0 : StaticGlobalSigValid Ω₀ sglob)
    (_hinv : synthesizeLoopInvariant? tlcCanaryCrate [] evalBody? Ω₀ = some cert)
    (hBodySound : ∀ Ω_i post_b it_b,
      StaticGlobalSigValid Ω_i sglob →
      evalBodyIT Ω_i post_b = some it_b →
      SymEval tlcCanaryCrate [] ctx sglob dropOracle callOracle argCount Ω_i (.stmts body.statements) post_b it_b)
    (hloop : extractLoopFromCertifiedInvITree? tlcCanaryCrate [] ctx evalBodyIT Ω₀ cert post =
      some (brk0Join?, it_loop)) :
    SymEval tlcCanaryCrate [] ctx sglob dropOracle callOracle argCount Ω₀ (.stmt (.Loop body))
      (loopPostOf post brk0Join?) it_loop :=
  extractLoopFromCertifiedInvITree?_sound ctx hs0 hBodySound hloop

/-- **Canary 4 (Computable `certifyDagFnFromSymBodyCert?` & `initDagFnEntry?_sound`)**:
    Verifies `initDagFnEntry?` + computable `BorrowChecksCharonGen` synthesis on `tlcCanaryOptUnitFd`
    (`0` `noncomputable`, `0` `Classical.propDecidable`). -/
private theorem tlcCanaryUnitRetTyEq {tyCarriers : Fin tlcCanaryOptUnitFd.generics.numTypes → Type}
    {constVals : Fin tlcCanaryOptUnitFd.generics.numConsts → Int}
    {layouts : Fin tlcCanaryOptUnitFd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple EmptyE tlcCanaryCrate tlcCanaryOptUnitFd tyCarriers constVals layouts) :
    ReturnAndBackTuple EmptyE tlcCanaryCrate tlcCanaryOptUnitFd tyCarriers constVals dicts (fun _ _ _ => none) 64 = Unit := by
  have h1 : (inferSigSlots? tlcCanaryCrate 64 tlcCanaryOptUnitFd).map
      (fun i => (i.sig.output, i.sig.hasNonStaticMutSignature)) = some (.unit, false) := by cbv
  cases hInf : inferSigSlots? tlcCanaryCrate 64 tlcCanaryOptUnitFd with
  | none => simp [hInf] at h1
  | some info =>
    rw [hInf] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    simp only [ReturnAndBackTuple, hInf, h1.2, Bool.false_eq_true, ↓reduceIte, h1.1]
    exact ({ tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 } :
      PolyTyCtx EmptyE tlcCanaryCrate tlcCanaryOptUnitFd).carrier_unit

private def tlcCanaryUnitModel : PolyFnITreeModel EmptyE tlcCanaryCrate tlcCanaryOptUnitFd :=
  fun _ _ _ dicts _ => pure (cast (tlcCanaryUnitRetTyEq dicts).symm ())

private def tlcCanaryPreRetState : SymState :=
  match initDagFnEntry? tlcCanaryCrate tlcCanaryOptUnitFd 64 with
  | some d => d.initRes.state.setLocal 0 (.live (.tuple []))
  | none => SymState.empty

private theorem tlcCanaryUnitCert_ok :
    checkBorrowChecksCharon? tlcCanaryCrate tlcCanaryOptUnitFd [] 64 {}
      { stmts := [.plain [] [] [], .plain [] [] []]
        preRetState := tlcCanaryPreRetState, prepFuel := 64 } = true := by
  cbv

private theorem tlc_evalSymValFn?_unit {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (Ω : SymState) (Γ : SymValEnv ctx) (fuel : Nat) :
    evalSymValFn? krate opaqueAdts ctx Ω Γ (fuel + 1) (.tuple []) .unit =
      some (cast ctx.carrier_unit.symm ()) := by
  rw [evalSymValFn?.eq_def]; rfl

private theorem tlcCanaryInitPrep_facts :
    (match mkInitSymResult? tlcCanaryCrate tlcCanaryOptUnitFd 64 with
     | some initRes =>
       (initRes.state.getLocal? 0 == some (.live (.bot .unit))) &&
       initRes.state.allBoxDerefPtrPlaces.isEmpty &&
       (initRes.info.sig.output == .unit) &&
       !initRes.info.sig.hasNonStaticMutSignature &&
       tlcCanaryPreRetState.allBoxDerefPtrPlaces.isEmpty &&
       (tlcCanaryPreRetState.getLocal? 0 == some (.live (.tuple []))) &&
       match prepFinalSymDag? tlcCanaryCrate [] initRes tlcCanaryPreRetState 64 (fdLocalSymTyHint? tlcCanaryCrate 64 tlcCanaryOptUnitFd) with
       | some p => p.endState.beq tlcCanaryPreRetState && (p.contract.retVal == .tuple [])
       | none => false
     | none => false) = true := by
  cbv

private abbrev tlcCanaryL1Env : CrateL1Env EmptyE tlcCanaryCrate tlcCanaryOptUnitFd := {}

private def tlcCanaryUnit_extractBody :
    ∀ (ctx : PolyTyCtx EmptyE tlcCanaryCrate tlcCanaryOptUnitFd),
      StructuredBody → InitSymResult → FinalSymPrepResult →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ EmptyE) (SymExitVal (SymExecEnv ctx))) :=
  fun _ _ _ _ => some (fun env => pure (.ret env))

private theorem tlcCanaryUnit_hpreCond :
    ∀ sb initRes prepRes,
      tlcCanaryOptUnitFd.body = some sb → mkInitSymResult? tlcCanaryCrate tlcCanaryOptUnitFd 64 = some initRes →
      prepFinalSymDag? tlcCanaryCrate [] initRes tlcCanaryPreRetState 64 (fdLocalSymTyHint? tlcCanaryCrate 64 tlcCanaryOptUnitFd) = some prepRes →
      StaticLoansMono initRes.state prepRes.endState ∧
      dagPrep_canEvalFn tlcCanaryCrate [] prepRes.endState 64 (64 + 16)
        prepRes.contract.retVal prepRes.contract.info.sig.output = true := by
  intro sb initRes prepRes hsb hinit hprep
  obtain ⟨sb', initRes', prepRes', hsb', hinit'?, _, hprep'?, _, hmono, hcan, _⟩ :=
    checkBorrowChecksCharon?_sound tlcCanaryUnitCert_ok
  rw [hsb] at hsb'; cases hsb'; rw [hinit] at hinit'?; cases hinit'?
  rw [hprep] at hprep'?; cases hprep'?; exact ⟨hmono, hcan⟩

private theorem tlcCanaryUnit_hbody :
    ∀ tyCarriers constVals layouts dicts,
      let adtCodec := tlcCanaryL1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := tlcCanaryL1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx EmptyE tlcCanaryCrate tlcCanaryOptUnitFd :=
        { tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64, adtCodec, copyOracle }
      let sglob := tlcCanaryL1Env.sglobOf tyCarriers constVals layouts dicts
      ∀ sb initRes prepRes,
        tlcCanaryOptUnitFd.body = some sb → mkInitSymResult? tlcCanaryCrate tlcCanaryOptUnitFd 64 = some initRes →
        prepFinalSymDag? tlcCanaryCrate [] initRes tlcCanaryPreRetState 64 (fdLocalSymTyHint? tlcCanaryCrate 64 tlcCanaryOptUnitFd) = some prepRes →
        StaticGlobalSigValid initRes.state sglob →
        ∃ it, tlcCanaryUnit_extractBody ctx sb initRes prepRes = some it ∧
          SymEvalStmtsCharon tlcCanaryCrate [] ctx sglob
            ({} : CalleeSpecTable EmptyE tlcCanaryCrate tlcCanaryOptUnitFd).dropOracle
            ({} : CalleeSpecTable EmptyE tlcCanaryCrate tlcCanaryOptUnitFd).callOracle
            sb.argCount initRes.state sb.body.statements (SymPost.ofRet prepRes.endState) it := by
  intro tyCarriers constVals layouts dicts _adtCodec _copyOracle ctx sglob sb initRes prepRes hsb hinit hprep _
  have hfacts := tlcCanaryInitPrep_facts
  rw [hinit] at hfacts; dsimp only at hfacts
  rw [hprep] at hfacts
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hfacts
  rcases hfacts with ⟨⟨⟨⟨⟨⟨hloc0, hbdp⟩, _⟩, _⟩, hbdpEnd⟩, _⟩, hbeqEnd, _⟩
  have hprepEnd : prepRes.endState = tlcCanaryPreRetState := SymState.beq_sound hbeqEnd
  have hevUnit : EvalOperandRange tlcCanaryCrate [] ctx sglob initRes.state.freshSym initRes.state.freshSym
      initRes.state (.Const { kind := .Adt none [], ty := tlcUnitLLBC }) (.tuple []) .unit initRes.state
      (fun env => pure (env, cast ctx.carrier_unit.symm ())) :=
    EvalOperandRange.constUnit initRes.state.freshSym initRes.state tlcUnitLLBC
  have hres0 := ResolvePlace.loc hloc0
  have hwrite : (SymHole.localHole 0 .hole).write? initRes.state (.tuple []) = some tlcCanaryPreRetState := by
    dsimp only [tlcCanaryPreRetState]
    cases hInf : inferSigSlots? tlcCanaryCrate 64 tlcCanaryOptUnitFd with
    | none =>
      have h1 : (inferSigSlots? tlcCanaryCrate 64 tlcCanaryOptUnitFd).isSome = true := by cbv
      rw [hInf] at h1; cases h1
    | some info =>
      have hd : initDagFnEntry? tlcCanaryCrate tlcCanaryOptUnitFd 64 =
          some { info := initRes.info, initRes := initRes } := by
        have hdag := mkInitSymResult?_sound hinit
        have hsig : inferSigSlots? tlcCanaryCrate 64 tlcCanaryOptUnitFd = some initRes.info := by
          generalize initRes.state = st at hdag; cases hdag; assumption
        rw [hInf, Option.some.injEq] at hsig; subst hsig
        simp [initDagFnEntry?, hInf, hinit]
      rw [hd]; simp only [SymHole.write?, hloc0, SymValCtx.plug]; rfl
  have hassign : SymEvalStmt tlcCanaryCrate [] ctx sglob
      { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () }
      (fun _ => none) sb.argCount initRes.state
      (.Assign { kind := .Local 0, ty := tlcUnitLLBC }
        (.Use (.Const { kind := .Adt none [], ty := tlcUnitLLBC }) false))
      ((SymPost.ofRet prepRes.endState).withNormal prepRes.endState) _ :=
    SymEval.assign (Nat.le_refl _) (.use hevUnit)
      (EvalPlaceExprRange.local initRes.state.freshSym initRes.state 0 tlcUnitLLBC)
      ⟨PlaceDerefPrefixInit.of_resolvePlace hres0, .nil _⟩
      hres0 ⟨noAliasedBoxDerefPtr_of_root_ne (fun _ hm => by rw [hbdp] at hm; cases hm), by cbv⟩
      rfl (by rw [SymHole.read?, hloc0]; rfl) (by cbv) (by cbv) (by cbv)
      (hprepEnd ▸ hwrite) rfl (.nil _ (SymState.boxDerefPtrsAlive_of_nil (hprepEnd ▸ hbdpEnd)))
  have hret : SymEvalStmt tlcCanaryCrate [] ctx sglob
      { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () }
      (fun _ => none) sb.argCount prepRes.endState .Return
      { SymPost.ofRet prepRes.endState with normal? := none } _ :=
    SymEval.return (by
      rw [hprepEnd]
      have : tlcCanaryPreRetState.getLocal? 0 = some (.live (.tuple [])) := by cbv
      exact this) (by cbv) rfl
  have hsbStmts : sb.body.statements =
      [.Assign { kind := .Local 0, ty := tlcUnitLLBC }
        (.Use (.Const { kind := .Adt none [], ty := tlcUnitLLBC }) false), .Return] := by
    cases hsb; rfl
  refine ⟨_, rfl, ?_⟩
  rw [hsbStmts]
  simpa [pure_bind] using SymEval.cons hassign (SymEval.consDiverge (ss := []) hret)

private example :
    (certifyDagFnFromBodyExtractor? tlcCanaryUnitModel [] ({} : CalleeSpecTable EmptyE tlcCanaryCrate tlcCanaryOptUnitFd)
      tlcCanaryL1Env tlcCanaryPreRetState 64
      tlcCanaryUnit_extractBody tlcCanaryUnit_hpreCond
      (fun _ _ _ _ _ _ => StaticGlobalSig.empty_valid _ _)
      tlcCanaryUnit_hbody (fun tyCarriers constVals layouts dicts => by
        intro _adtCodec _copyOracle ctx sglob sb initRes prepRes it _ hinit hprep hex _ args env₀ _ _ _ _ _
        simp only [tlcCanaryUnit_extractBody, Option.some.injEq] at hex; subst hex
        have hfacts := tlcCanaryInitPrep_facts
        rw [hinit] at hfacts; dsimp only at hfacts
        rw [hprep] at hfacts
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfacts
        rcases hfacts with ⟨⟨⟨⟨⟨⟨_, _⟩, hout0⟩, hnonmut0⟩, _⟩, _⟩, _, hretVal⟩
        have hfin := (prepFinalSymDag?_sound hprep).2.2.2.2
        have hnonmut : prepRes.contract.info.sig.hasNonStaticMutSignature = false := by
          rw [tlc_finalSymDag_contract_info_eq hfin]; exact hnonmut0
        have hout : prepRes.contract.info.sig.output = .unit := by
          rw [tlc_finalSymDag_contract_info_eq hfin]; exact hout0
        have hval0 : evalSymValFn? tlcCanaryCrate [] ctx prepRes.endState env₀.vals (64 + 16)
            prepRes.contract.retVal prepRes.contract.info.sig.output =
            some (cast (by rw [hout, PolyTyCtx.carrier_unit]) ()) := by
          rw [hretVal]
          generalize prepRes.contract.info.sig.output = τ at hout ⊢
          subst hout
          exact tlc_evalSymValFn?_unit ctx prepRes.endState env₀.vals 79
        dsimp only [tlcCanaryUnitModel, evalFinalRetAndBacks]
        simp only [pure_bind, hnonmut, Bool.false_eq_true, ↓reduceDIte]
        rw [hval0]
        simp only
        have hss : Subsingleton (ReturnAndBackTuple EmptyE tlcCanaryCrate tlcCanaryOptUnitFd tyCarriers constVals dicts (fun _ _ _ => none) 64) :=
          (tlcCanaryUnitRetTyEq dicts).symm ▸ inferInstance
        congr 1; exact Subsingleton.elim _ _)).isSome = true := by
  have ⟨r, hinit?, p, hprep?⟩ :
      ∃ r₀, mkInitSymResult? tlcCanaryCrate tlcCanaryOptUnitFd 64 = some r₀ ∧
        ∃ p₀, prepFinalSymDag? tlcCanaryCrate [] r₀ tlcCanaryPreRetState 64 (fdLocalSymTyHint? tlcCanaryCrate 64 tlcCanaryOptUnitFd) = some p₀ := by
    have hfacts := tlcCanaryInitPrep_facts
    match h1 : mkInitSymResult? tlcCanaryCrate tlcCanaryOptUnitFd 64 with
    | none => rw [h1] at hfacts; cases hfacts
    | some r =>
      rw [h1] at hfacts; dsimp only at hfacts
      match h2 : prepFinalSymDag? tlcCanaryCrate [] r tlcCanaryPreRetState 64 (fdLocalSymTyHint? tlcCanaryCrate 64 tlcCanaryOptUnitFd) with
      | none => simp [h2] at hfacts
      | some p => exact ⟨r, rfl, p, h2⟩
  exact certifyDagFnFromBodyExtractor?_isSome (fd := tlcCanaryOptUnitFd) rfl hinit? hprep?

end KernelCanaries

end Aeneas.Elab
