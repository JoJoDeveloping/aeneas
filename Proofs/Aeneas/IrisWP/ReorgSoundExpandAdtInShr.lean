/-
  Phase-2 Wave-3B Nested `.loanShr` (`t.insideLoanShr = true` AND `false`), Slice-Agnostic
  Branch-3, & `AnonMutPayloads` Transport for ADT / Tuple / Box Expansions
  (`Aeneas.IrisWP.ReorgSoundExpandAdtInShr`, Milestone `M49a`).

  Eliminates EVERY mathematically-false runtime assumption caught during pre-compilation audit:
  1. **Arbitrary `.loanShr` Nesting (`t.insideLoanShr = false` AND `true`)**:
     Handles BOTH `S.ownsSnapFn (L ℓ) = false` (`compound`) and `ownsSnap = true` (`pinned`,
     updating `LocalShrLoanLedgerEntry.{snap, ownSnapRel, unshareWand, ownSnapToFrac}` and
     `LocalShrSidecarEntry.{snap, ownSnapRel, unshareApp}` in 0 steps `|={E}=>`!), for BOTH
     `.symHole` and `.absHole`.
  2. **Zero `hnoBor_adt` & Zero `symTyNoSlice` Runtime Assumptions**:
     Replaces `anonBranch3_wand_replace_of_sym` on `expandSym{Box,Tuple,Struct}` with direct
     `AdtCodecBridgeCoh.{tuple_pack_rel, struct_pack_rel, variant_pack_rel}` + `FieldHiListResolved`
     Branch-3 transport (`anonBranch3_wand_replace_of_sym{Box,Tuple,Struct}_any`).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtTargetSymB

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

section ReorgSoundExpandAdtInShrSec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ## Section 1: `ExpandSymHoleTyped`, Nested `.loanShr` Pure Helpers, & `AnonMutPayloads` Transport -/

/-- Pure syntactic hole-type alignment for `.sym σ τ_old` expansion at `t : SymLoanTarget`
    (`localHole`, `anonHole`, ledger snapshots, `dropRoot?`), asserting stripped region equality
    and resolver agreement without requiring raw un-stripped equality (`Option (A)`). -/
def ExpandSymHoleTyped {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (Ω : SymState) {γt : LLBCThreadId} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    (t : SymLoanTarget) (τ_old : SymTy) : Prop :=
  ∀ (v_old : SymVal) (τ_h : SymTy),
    t.read? Ω = some v_old →
    (∃ σ, v_old = .sym σ τ_old) →
    ((∃ (x : LocalId) (C : SymValCtx) (τ_top : SymTy), t = .symHole (.localHole x C) ∧
        sc.localTy? x = some τ_top ∧ symValCtxHoleTy? sc.env.krate C τ_top = some τ_h) ∨
     (∃ (u : LLBC.Unnamed) (C : SymValCtx) (τ_top : SymTy),
        t = .symHole (.anonHole u C) ∧ wit.anonTy? u = some τ_top ∧
        symValCtxHoleTy? sc.env.krate C τ_top = some τ_h) ∨
     (∃ (e_led : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms) (C : SymValCtx),
        e_led ∈ wit.ledger.entries ∧ e_led.snap = C.plug v_old ∧
        symValCtxHoleTy? sc.env.krate C e_led.τ_snap = some τ_h) ∨
     (∃ (cfg : DropGlueRootSlotCfg sc.env) (ℓ_r : LLBC.Loan) (C_in : SymValCtx),
        sc.dropRoot? = some cfg ∧ t = .symHole (.localHole 1 (.borrowMut ℓ_r C_in)) ∧
        symValCtxHoleTy? sc.env.krate C_in cfg.innerSymTy = some τ_h)) →
    (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true ∧
    sc.env.resolve? τ_h = sc.env.resolve? τ_old

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_symStateHasSymBTy_of_read? {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {τ : SymTy}
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ τ)) : SymStateHasSymBTy Ω σ τ := by
  have hp : ∀ (C : SymValCtx), symValContainsSymBTy σ τ (C.plug (.symB σ τ)) := fun C => by
    induction C with
    | hole => exact .symB
    | box _ ih => exact .box ih
    | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih
    | tuple _ _ _ ih => exact .tuple (by simp) ih
    | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
    | array _ _ _ _ ih => exact .array (by simp) ih
    | slice _ _ _ _ ih => exact .slice (by simp) ih
  cases t with
  | symHole h_u => cases h_u with
    | localHole x C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inl ⟨x, v₀, hx, hlook ▸ hp C⟩
    | anonHole u C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inr (Or.inl ⟨u, v₀, hu, hlook ▸ hp C⟩)
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hlook
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hlook; rename_i A
    cases he : A.entries[idx]? <;> simp [he] at hlook; rename_i e
    obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp hlook
    rw [SymValCtx.extract?_eq_some_iff] at hex
    cases e with
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
      cases (hex ▸ hp C) with
      | borrowMut h' => exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he, Or.inl ⟨ℓ, v, rfl, h'⟩⟩)
    | loanShr ℓ s =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
      cases (hex ▸ hp C) with
      | loanShr h' => exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he, Or.inr ⟨ℓ, s, rfl, h'⟩⟩)
    | loanMut _ _ | borrowShr _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
      cases C <;> simp [SymValCtx.plug] at hex
    | _ => simp [AbsProjEntry.loanVal?] at hvr

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem inshr_giveBackSlotTy?_eq_of_eqUpToRegions {Ω : SymState} {t : SymLoanTarget}
    {σ : SymId} {ty_old pat : SymTy} {A : RegionAbs} {R : List RegionVar} {r : RegionVar}
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ ty_old))
    (hproj : ProjSlotTyCoherent Ω) (hA : A ∈ Ω.abs) (hm : .projLoans σ pat R ∈ A.entries)
    (halign : ∀ ρ ∈ R, ty_old.containsRegion ρ = true)
    (heq : pat.eqUpToRegions ty_old = true) (hr : r ∈ R) :
    pat.giveBackSlotTy? [r] = ty_old.giveBackSlotTy? [r] :=
  hproj σ r pat ty_old (Or.inl ⟨A, hA, _, hm, rfl, hr, rfl⟩)
    (Or.inr ⟨inshr_symStateHasSymBTy_of_read? hnonHole hlook, halign r hr⟩) heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Decompose `C` at the outermost enclosing `.loanShr ℓ_own C_in` satisfying predicate `p`,
    or prove `∀ ℓ, ctxEnclosesLoanShr ℓ C = true → p ℓ = false`. -/
theorem inshr_ctx_decomposeAtPred (p : LLBC.Loan → Bool) :
    ∀ C : SymValCtx,
      (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → p ℓ = false) ∨
      ∃ (C_out C_in : SymValCtx) (ℓ_own : LLBC.Loan),
        C = C_out.comp (.loanShr ℓ_own C_in) ∧
        (∀ ℓ, ctxEnclosesLoanShr ℓ C_out = true → p ℓ = false) ∧
        p ℓ_own = true
  | .hole => Or.inl fun _ h => by simp [ctxEnclosesLoanShr] at h
  | .loanShr ℓ C_i => by
    cases hp : p ℓ with
    | true => exact Or.inr ⟨.hole, C_i, ℓ, rfl, (fun _ h => by simp [ctxEnclosesLoanShr] at h), hp⟩
    | false =>
      rcases inshr_ctx_decomposeAtPred p C_i with hall | ⟨C_out, C_in, ℓ_own, rfl, hno, hp_own⟩
      · exact Or.inl fun ℓ' h => by
          simp only [ctxEnclosesLoanShr, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h'; exact hp; exact hall ℓ' h'
      · exact Or.inr ⟨.loanShr ℓ C_out, C_in, ℓ_own, rfl, (fun ℓ' h => by
          simp only [ctxEnclosesLoanShr, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h'; exact hp; exact hno ℓ' h'), hp_own⟩
  | .box C_i =>
    (inshr_ctx_decomposeAtPred p C_i).imp (fun h ℓ hl => h ℓ (by simpa [ctxEnclosesLoanShr] using hl))
      fun ⟨C_out, C_in, ℓ_own, heq, hno, hp⟩ => ⟨.box C_out, C_in, ℓ_own, by simp [heq]; rfl,
        (fun ℓ hl => hno ℓ (by simpa [ctxEnclosesLoanShr] using hl)), hp⟩
  | .borrowMut ℓ' C_i =>
    (inshr_ctx_decomposeAtPred p C_i).imp (fun h ℓ hl => h ℓ (by simpa [ctxEnclosesLoanShr] using hl))
      fun ⟨C_out, C_in, ℓ_own, heq, hno, hp⟩ => ⟨.borrowMut ℓ' C_out, C_in, ℓ_own, by simp [heq]; rfl,
        (fun ℓ hl => hno ℓ (by simpa [ctxEnclosesLoanShr] using hl)), hp⟩
  | .tuple pre C_i post =>
    (inshr_ctx_decomposeAtPred p C_i).imp (fun h ℓ hl => h ℓ (by simpa [ctxEnclosesLoanShr] using hl))
      fun ⟨C_out, C_in, ℓ_own, heq, hno, hp⟩ => ⟨.tuple pre C_out post, C_in, ℓ_own, by simp [heq]; rfl,
        (fun ℓ hl => hno ℓ (by simpa [ctxEnclosesLoanShr] using hl)), hp⟩
  | .variant tid vid d pre C_i post =>
    (inshr_ctx_decomposeAtPred p C_i).imp (fun h ℓ hl => h ℓ (by simpa [ctxEnclosesLoanShr] using hl))
      fun ⟨C_out, C_in, ℓ_own, heq, hno, hp⟩ => ⟨.variant tid vid d pre C_out post, C_in, ℓ_own, by simp [heq]; rfl,
        (fun ℓ hl => hno ℓ (by simpa [ctxEnclosesLoanShr] using hl)), hp⟩
  | .array et pre C_i post =>
    (inshr_ctx_decomposeAtPred p C_i).imp (fun h ℓ hl => h ℓ (by simpa [ctxEnclosesLoanShr] using hl))
      fun ⟨C_out, C_in, ℓ_own, heq, hno, hp⟩ => ⟨.array et pre C_out post, C_in, ℓ_own, by simp [heq]; rfl,
        (fun ℓ hl => hno ℓ (by simpa [ctxEnclosesLoanShr] using hl)), hp⟩
  | .slice et pre C_i post =>
    (inshr_ctx_decomposeAtPred p C_i).imp (fun h ℓ hl => h ℓ (by simpa [ctxEnclosesLoanShr] using hl))
      fun ⟨C_out, C_in, ℓ_own, heq, hno, hp⟩ => ⟨.slice et pre C_out post, C_in, ℓ_own, by simp [heq]; rfl,
        (fun ℓ hl => hno ℓ (by simpa [ctxEnclosesLoanShr] using hl)), hp⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_ctx_comp_encloses_iff (ℓ : LLBC.Loan) :
    ∀ C₁ C₂ : SymValCtx, ctxEnclosesLoanShr ℓ (C₁.comp C₂) = (ctxEnclosesLoanShr ℓ C₁ || ctxEnclosesLoanShr ℓ C₂)
  | .hole, C₂ => by simp [SymValCtx.comp, ctxEnclosesLoanShr]
  | .loanShr ℓ' C₁, C₂ => by
    simp only [SymValCtx.comp, ctxEnclosesLoanShr, inshr_ctx_comp_encloses_iff ℓ C₁ C₂, Bool.or_assoc]
  | .box C₁, C₂ | .borrowMut _ C₁, C₂ | .tuple _ C₁ _, C₂ | .variant _ _ _ _ C₁ _, C₂
  | .array _ _ C₁ _, C₂ | .slice _ _ C₁ _, C₂ => by
    simp only [SymValCtx.comp, ctxEnclosesLoanShr]; exact inshr_ctx_comp_encloses_iff ℓ C₁ C₂

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Any `.absHole` leaf rewrite (`C ≠ .hole`) lands inside either `.borrowMut ℓ C_in` or `.loanShr ℓ C_in`. -/
theorem inshr_absHole_replace_cases_any {Ω Ω₁ : SymState} {aid idx : AbsId} {C : SymValCtx} {v_old w : SymVal}
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some v_old) (hnonHole : C ≠ .hole)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω₁) :
    (∃ (A : RegionAbs) (ℓ : LLBC.Loan) (C_in : SymValCtx), Ω.findAbs? aid = some A ∧ C = .borrowMut ℓ C_in ∧
      A.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧
      Ω₁ = Ω.updateAbsEntries aid (A.entries.set idx (.borrowMut ℓ (C_in.plug w)))) ∨
    (∃ (A : RegionAbs) (ℓ : LLBC.Loan) (C_in : SymValCtx), Ω.findAbs? aid = some A ∧ C = .loanShr ℓ C_in ∧
      A.entries[idx]? = some (.loanShr ℓ (C_in.plug v_old)) ∧
      Ω₁ = Ω.updateAbsEntries aid (A.entries.set idx (.loanShr ℓ (C_in.plug w)))) := by
  cases hfa : Ω.findAbs? aid with
  | none => simp [SymLoanTarget.read?, hfa] at hread
  | some A =>
    simp only [SymLoanTarget.read?, hfa] at hread
    cases he : A.entries[idx]? with
    | none => simp [he] at hread
    | some e =>
      rw [he] at hread; obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp hread
      have hpl := SymValCtx.extract?_eq_some_iff.mp hex
      have hex' : C.extract? vr = some v_old := hex
      have hsub_upd : ∀ e', (match e, C.plug w with
          | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
          | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
          | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
          | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
          | _, _ => none) = some e' → Ω₁ = Ω.updateAbsEntries aid (A.entries.set idx e') := fun e' he' => by
        simp only [SymLoanTarget.replaceWithVal?, hfa, he, hvr] at hupd
        have his : (C.extract? vr).isSome = true := by rw [hex']; rfl
        rw [his] at hupd
        cases hC : C with | hole => exact absurd rfl hnonHole | _ =>
          rw [← hC] at hupd; dsimp only at hupd; rw [he'] at hupd; cases hupd; rfl
      cases e with
      | borrowMut ℓ₀ v₀ =>
        simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
        cases C with
        | hole => exact absurd rfl hnonHole
        | borrowMut ℓ₁ C_in =>
          simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl; rcases hpl with ⟨rfl, rfl⟩
          exact Or.inl ⟨A, ℓ₀, C_in, rfl, rfl, he, hsub_upd (.borrowMut ℓ₀ (C_in.plug w)) rfl⟩
        | _ => simp [SymValCtx.plug] at hpl
      | loanShr ℓ₀ s₀ =>
        simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
        cases C with
        | hole => exact absurd rfl hnonHole
        | loanShr ℓ₁ C_in =>
          simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hpl; rcases hpl with ⟨rfl, rfl⟩
          exact Or.inr ⟨A, ℓ₀, C_in, rfl, rfl, he, hsub_upd (.loanShr ℓ₀ (C_in.plug w)) rfl⟩
        | _ => simp [SymValCtx.plug] at hpl
      | loanMut _ _ | borrowShr _ _ =>
        simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
        cases C with
        | hole => exact absurd rfl hnonHole
        | _ => simp [SymValCtx.plug] at hpl
      | _ => simp [AbsProjEntry.loanVal?] at hvr

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_symHole_write?_abs_eq {Ω Ω₁ : SymState} {h_u : SymHole} {w : SymVal}
    (hw : h_u.write? Ω w = some Ω₁) : Ω₁.abs = Ω.abs :=
  SymHole.write?_abs_eq hw

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem inshr_replaceTarget_F_abs_false {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {F_abs : AbsId → List AbsEntryFrac}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hF_len : ∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length) (aid : AbsId) :
    (match Ω₁.findAbs? aid with
     | some A => expandProjEntriesF (fun _ => false) (fun e => [e]) A.entries (F_abs aid)
     | none => F_abs aid) = F_abs aid := by
  have hflat : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es.length = fs.length → expandProjEntriesF (fun _ => false) (fun e => [e]) es fs = fs := by
    intro es fs hl; induction es generalizing fs with
    | nil => cases fs with | nil => rfl | cons _ _ => cases hl
    | cons _ _ ih => cases fs with | nil => cases hl | cons _ _ => simp [expandProjEntriesF, ih _ (Nat.succ.inj hl)]
  cases hfa : Ω₁.findAbs? aid with
  | none => rfl
  | some A =>
    have hid : A.id = aid := (findAbs?_id hfa).symm
    have hA_mem : A ∈ Ω₁.abs := List.mem_of_find?_eq_some hfa
    have hlen : A.entries.length = (F_abs aid).length := by
      cases t with
      | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA_mem; exact hid ▸ hF_len A hA_mem
      | absHole aid₀ idx C =>
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid₀ idx C rfl) hleaf hupd with
          ⟨A₀, ℓ_b, C_in, hfa₀, rfl, _, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa₀, rfl, _, rfl⟩
        all_goals
          have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa₀ (huniq aid₀ rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa₀ (huniq aid₀ rfl)
          rcases List.mem_cons.mp (hpΩ₁.subset hA_mem) with rfl | hrem
          · dsimp only at hid ⊢; rw [List.length_set, ← hid]; exact hF_len A₀ (List.mem_of_find?_eq_some hfa₀)
          · exact hid ▸ hF_len A (hpΩ.symm.subset (.tail _ hrem))
    exact hflat A.entries (F_abs aid) hlen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Generalization of `symExpand_replaceWithVal?_pure` without `t.insideLoanShr = false`.
    Preserves static loans, `.loanShr` hosting, `.loanMut` hosting, `extMutInState`, `AbsHostedLoanShr`,
    `hasLoanMutAt`, `loanMutEraseTyCompat`, `allLoans`, `containsBorrowShrRes`, and tracks `findLoanShr?`
    (returning either the unchanged snapshot `snap` or the updated ancestor `C_in.plug w` when `t`
    rewrote `v_old` inside `snap = C_in.plug v_old`). -/
theorem symExpand_replaceWithVal?_pure_any {sc_op : List TypeDeclId} {ext : ExtSigEnv} {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false)
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false)
    (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ) ∧
    (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ) ∧
    (∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ) ∧
    (∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ) ∧
    (∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty) ∧
    (∀ ℓ τ₂, loanMutEraseTyCompat Ω ℓ τ₂ = true → loanMutEraseTyCompat Ω' ℓ τ₂ = true) ∧
    (∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans) ∧
    (∀ ℓ, Ω'.containsBorrowShrRes ℓ → Ω.containsBorrowShrRes ℓ) ∧
    (StateWF krate sc_op ext Ω' → ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal},
      t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_in : SymValCtx, snap = C_in.plug v_old ∧ snap' = C_in.plug w ∧
          ∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms)) := by
  intro Ω'
  have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymLoanTarget.replaceWithVal?_staticLoans_eq (Ω' := Ω₁) hupd
  have hslot_map :
      (∀ x v', Ω'.getLocal? x = some (.live v') → ∃ v, Ω.getLocal? x = some (.live v) ∧
        (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ x v, Ω.getLocal? x = some (.live v) → ∃ v', Ω'.getLocal? x = some (.live v') ∧
        (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v', Ω'.getAnon? u = some v' → ∃ v, Ω.getAnon? u = some v ∧
        (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v, Ω.getAnon? u = some v → ∃ v', Ω'.getAnon? u = some v' ∧
        (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) := by
    cases t with
    | absHole aid idx C =>
      have hloc_eq : Ω'.locals = Ω.locals := by
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
      have han_eq : Ω'.anons = Ω.anons := by
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
      exact ⟨fun _ v' h => ⟨v', by simpa [SymState.getLocal?, hloc_eq] using h, Or.inl rfl⟩,
        fun _ v h => ⟨v, by simpa [SymState.getLocal?, hloc_eq] using h, Or.inl rfl⟩,
        fun _ v' h => ⟨v', by simpa [SymState.getAnon?, han_eq] using h, Or.inl rfl⟩,
        fun _ v h => ⟨v, by simpa [SymState.getAnon?, han_eq] using h, Or.inl rfl⟩⟩
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · refine ⟨fun x v' h => ?_, fun x v h => ?_, fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [Ω', SymState.getLocal?_setLocal_self] at h; subst h; exact ⟨v₀, hx, Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
        · by_cases hxy : x = x₂
          · subst hxy; rw [hx] at h; injection h with h; subst h
            exact ⟨C₂.plug w, by simp [Ω', SymState.getLocal?_setLocal_self], Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v, by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
      · refine ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩, fun u v' h => ?_, fun u v h => ?_⟩
        · by_cases huv : u = u₂
          · subst huv; simp [Ω', SymState.getAnon?_setAnon_self] at h; subst h; exact ⟨v₀, hu, Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
        · by_cases huv : u = u₂
          · subst huv; rw [hu] at h; cases h
            exact ⟨C₂.plug w, by simp [Ω', SymState.getAnon?_setAnon_self], Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
  have habs_map_back : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs → ∃ A₀ ∈ Ω.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧
      ∀ e' ∈ A'.entries, e' ∈ A₀.entries ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ ℓ C_in, .borrowMut ℓ (C_in.plug v_old) ∈ A₀.entries ∧ e' = .borrowMut ℓ (C_in.plug w)) ∨
        (∃ ℓ C_in, .loanShr ℓ (C_in.plug v_old) ∈ A₀.entries ∧ e' = .loanShr ℓ (C_in.plug w)) := fun {A'} hA' => by
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
    have hstep_b : ∀ e' ∈ A₁.entries.flatMap (fun e => if pred e then rep e else [e]), e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ with | false => simp [hp] at hm; exact Or.inl (hm ▸ he₀) | true => simp [hp] at hm; exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole _ =>
      rw [SymHole.write?_abs_eq hupd] at hA₁
      exact ⟨A₁, hA₁, rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
        ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, fun e' he' => ?_⟩
          rcases hstep_b e' he' with h1 | h2
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
            rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with (hl | rfl) | hr
            · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
            · exact Or.inr (Or.inr (Or.inl ⟨ℓ, C_in, List.mem_of_getElem? he₀, rfl⟩))
            · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
          · exact Or.inr (Or.inl h2)
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, fun e' he' => ?_⟩
          rcases hstep_b e' he' with h1 | h2
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀
            rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with (hl | rfl) | hr
            · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
            · exact Or.inr (Or.inr (Or.inr ⟨ℓ, C_in, List.mem_of_getElem? he₀, rfl⟩))
            · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
          · exact Or.inr (Or.inl h2)
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hno_l : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (s : SymVal), C_i.plug (.loanShr ℓ s) ≠ v_old := fun C_i _ _ h => by
    rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases C_i <;> simp [SymValCtx.plug] at h
  have hno_m : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (ty : SymTy), C_i.plug (.loanMut ℓ ty) ≠ v_old := fun C_i _ _ h => by
    rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases C_i <;> simp [SymValCtx.plug] at h
  -- Note: when `C₂` may enclose `.loanShr`, a `.loanShr ℓ snap` in the same slot can either be disjoint OR an ancestor of `C₂` (`snap = C_in.plug v_old ↦ C_in.plug w`) OR inside `C_in`!
  -- Here `hnl_o` / `hw_nl` force any `.loanShr ℓ s` in `C_in` to NOT lie strictly inside `v_old` or `w`, so any `.loanShr ℓ s` in `C₂.plug v_old` is EITHER disjoint from `C₂` OR an ancestor of `C₂`!
  have hctx_loanShr_upd : ∀ (C₁ C₂ : SymValCtx) (ℓ : LLBC.Loan) (sn : SymVal) (v_t v_new : SymVal),
      (∀ C_i : SymValCtx, C_i.plug (.loanShr ℓ sn) ≠ v_t) →
      (∀ ℓ', v_t.containsLoan ℓ' = false) →
      (∀ ℓ', v_new.containsLoan ℓ' = false) →
      C₁.plug (.loanShr ℓ sn) = C₂.plug v_t →
      ∃ C₁' sn', C₁'.plug (.loanShr ℓ sn') = C₂.plug v_new ∧
        (sn' = sn ∨ ∃ C_sub : SymValCtx, sn = C_sub.plug v_t ∧ sn' = C_sub.plug v_new ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ symsInVal (C₂.plug v_t)) := by
    intro C₁; induction C₁ with
    | hole =>
      intro C₂ ℓ sn v_t v_new _ hnl_t _ heq
      cases C₂ with
      | hole => exfalso; exact hno_l .hole ℓ sn (by have := congrArg SymVal.hasLoans heq; rw [hnl_t ℓ] at this; simp [SymValCtx.plug, SymVal.hasLoans] at this)
      | loanShr ℓ' C_i =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact ⟨.hole, C_i.plug v_new, rfl, Or.inr ⟨C_i, rfl, rfl, fun s hs => by
          simp only [SymValCtx.plug, symsInVal, collectInVal_loanShr, List.nil_append]
          exact (mem_symsInVal_plug C_i v_t s).mpr (Or.inl hs)⟩⟩
      | _ => exfalso; simp [SymValCtx.plug] at heq
    | box C₁' ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.box C₁'))
      | box C₂' =>
        simp only [SymValCtx.plug, SymVal.box.injEq] at heq
        obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n heq
        exact ⟨.box C₁'', sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
          ⟨C_s, h1, h2, fun s hs => by simpa [SymValCtx.plug, symsInVal, collectInVal_box] using h3 s hs⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | borrowMut ℓ₁ C₁' ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.borrowMut ℓ₁ C₁'))
      | borrowMut ℓ₂ C₂' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n heq
        exact ⟨.borrowMut ℓ₁ C₁'', sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
          ⟨C_s, h1, h2, fun s hs => by simpa [SymValCtx.plug, symsInVal, collectInVal_borrowMut] using h3 s hs⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | loanShr ℓ₁ C₁' ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.loanShr ℓ₁ C₁'))
      | loanShr ℓ₂ C₂' =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n heq
        exact ⟨.loanShr ℓ₁ C₁'', sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
          ⟨C_s, h1, h2, fun s hs => by simpa [SymValCtx.plug, symsInVal, collectInVal_loanShr] using h3 s hs⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | tuple p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.tuple p₁ C₁' q₁))
      | tuple p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n hm
          exact ⟨.tuple p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_tuple, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.tuple p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.tuple (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
    | variant t₁ v₁ d₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.variant t₁ v₁ d₁ p₁ C₁' q₁))
      | variant t₂ v₂ d₂ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n hm
          exact ⟨.variant t₁ v₁ d₁ p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_variant, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.variant t₁ v₁ d₁ p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.variant t₁ v₁ d₁ (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
    | array et₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.array et₁ p₁ C₁' q₁))
      | array et₂ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n hm
          exact ⟨.array et₁ p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_array, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.array et₁ p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.array et₁ (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
    | slice et₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn v_t v_new hnt hnl_t hnl_n heq
      cases C₂ with
      | hole => exact absurd heq (hnt (.slice et₁ p₁ C₁' q₁))
      | slice et₂ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn v_t v_new hnt hnl_t hnl_n hm
          exact ⟨.slice et₁ p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_slice, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.slice et₁ p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.slice et₁ (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
  have hctx_loanMut_upd : ∀ (C₁ C₂ : SymValCtx) (ℓ : LLBC.Loan) (ty : SymTy) (v_t v_new : SymVal),
      (∀ C_i : SymValCtx, C_i.plug (.loanMut ℓ ty) ≠ v_t) →
      (∀ ℓ', v_t.containsLoan ℓ' = false) →
      C₁.plug (.loanMut ℓ ty) = C₂.plug v_t →
      ∃ C₁', C₁'.plug (.loanMut ℓ ty) = C₂.plug v_new := by
    intro C₁; induction C₁ with
    | hole =>
      intro C₂ ℓ ty v_t v_new _ hnl_t heq
      cases C₂ with
      | hole => exfalso; have := congrArg SymVal.hasLoans heq; rw [hnl_t ℓ] at this; simp [SymValCtx.plug, SymVal.hasLoans] at this
      | _ => simp [SymValCtx.plug] at heq
    | box C₁' ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.box C₁'))
      | box C₂' => obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t (by simpa [SymValCtx.plug] using heq); exact ⟨.box C₁'', by simp [SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at heq
    | borrowMut ℓ₁ C₁' ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.borrowMut ℓ₁ C₁'))
      | borrowMut _ C₂' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t heq; exact ⟨.borrowMut ℓ₁ C₁'', by simp [SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at heq
    | loanShr ℓ₁ C₁' ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.loanShr ℓ₁ C₁'))
      | loanShr _ C₂' =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t heq; exact ⟨.loanShr ℓ₁ C₁'', by simp [SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at heq
    | tuple p₁ C₁' q₁ ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.tuple p₁ C₁' q₁))
      | tuple p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanMut ℓ ty)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t hm; exact ⟨.tuple p₁ C₁'' q₁, by simp [SymValCtx.plug, hp]⟩
        · exact ⟨.tuple p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), by simp [SymValCtx.plug, List.append_assoc]⟩
        · exact ⟨.tuple (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, by simp [SymValCtx.plug, List.append_assoc]⟩
      | _ => simp [SymValCtx.plug] at heq
    | variant t₁ v₁ d₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.variant t₁ v₁ d₁ p₁ C₁' q₁))
      | variant _ _ _ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanMut ℓ ty)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t hm; exact ⟨.variant t₁ v₁ d₁ p₁ C₁'' q₁, by simp [SymValCtx.plug, hp]⟩
        · exact ⟨.variant t₁ v₁ d₁ p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), by simp [SymValCtx.plug, List.append_assoc]⟩
        · exact ⟨.variant t₁ v₁ d₁ (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, by simp [SymValCtx.plug, List.append_assoc]⟩
      | _ => simp [SymValCtx.plug] at heq
    | array et₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.array et₁ p₁ C₁' q₁))
      | array _ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanMut ℓ ty)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t hm; exact ⟨.array et₁ p₁ C₁'' q₁, by simp [SymValCtx.plug, hp]⟩
        · exact ⟨.array et₁ p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), by simp [SymValCtx.plug, List.append_assoc]⟩
        · exact ⟨.array et₁ (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, by simp [SymValCtx.plug, List.append_assoc]⟩
      | _ => simp [SymValCtx.plug] at heq
    | slice et₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ ty v_t v_new hnt hnl_t heq; cases C₂ with
      | hole => exact absurd heq (hnt (.slice et₁ p₁ C₁' q₁))
      | slice _ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanMut ℓ ty)) (C₂'.plug v_t) heq with
          ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', hp⟩ := ih C₂' ℓ ty v_t v_new hnt hnl_t hm; exact ⟨.slice et₁ p₁ C₁'' q₁, by simp [SymValCtx.plug, hp]⟩
        · exact ⟨.slice et₁ p₁ C₁' (mid ++ C₂'.plug v_new :: q₂), by simp [SymValCtx.plug, List.append_assoc]⟩
        · exact ⟨.slice et₁ (p₂ ++ C₂'.plug v_new :: mid) C₁' q₁, by simp [SymValCtx.plug, List.append_assoc]⟩
      | _ => simp [SymValCtx.plug] at heq
  have hnl_v_all : ∀ ℓ, v_old.containsLoan ℓ = false := fun ℓ => by rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hnl_w_all : ∀ ℓ, w.containsLoan ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hc => by
    have hl := SymVal.hasLoans_of_containsLoan hc; rw [hw_nl] at hl; cases hl
  have hshr_iff : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ := fun ℓ => by
    constructor
    · rintro ⟨h', sn, hr'⟩; cases h' with
      | localHole x C =>
        simp only [SymHole.read?] at hr'; cases hx' : Ω'.getLocal? x <;> simp [hx'] at hr'
        rename_i sl; cases sl <;> simp at hr'; rename_i v'
        obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.localHole x C, sn, by simp [SymHole.read?, hx, hr']⟩
        · obtain ⟨C₁', sn', hp, _⟩ := hctx_loanShr_upd C C₂ ℓ sn w v_old
            (fun C_i h => absurd (congrArg SymVal.hasLoans h) (by simp [SymValCtx.plug, SymVal.hasLoans, hw_nl])) hnl_w_all hnl_v_all
            (SymValCtx.extract?_eq_some_iff.mp hr').symm
          exact ⟨.localHole x C₁', sn', by simp [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff, hp]⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hr'; cases hu' : Ω'.getAnon? u <;> simp [hu'] at hr'; rename_i v'
        obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.anonHole u C, sn, by simp [SymHole.read?, hu, hr']⟩
        · obtain ⟨C₁', sn', hp, _⟩ := hctx_loanShr_upd C C₂ ℓ sn w v_old
            (fun C_i h => absurd (congrArg SymVal.hasLoans h) (by simp [SymValCtx.plug, SymVal.hasLoans, hw_nl])) hnl_w_all hnl_v_all
            (SymValCtx.extract?_eq_some_iff.mp hr').symm
          exact ⟨.anonHole u C₁', sn', by simp [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff, hp]⟩
    · rintro ⟨h, sn, hr⟩; cases h with
      | localHole x C =>
        simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
        rename_i sl; cases sl <;> simp at hr; rename_i v₀
        obtain ⟨v', hx', hrel⟩ := hslot_map.2.1 x v₀ hx
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.localHole x C, sn, by simp [SymHole.read?, hx', hr]⟩
        · obtain ⟨C₁', sn', hp, _⟩ := hctx_loanShr_upd C C₂ ℓ sn v_old w (hno_l · ℓ sn) hnl_v_all hnl_w_all
            (SymValCtx.extract?_eq_some_iff.mp hr).symm
          exact ⟨.localHole x C₁', sn', by simp [SymHole.read?, hx', SymValCtx.extract?_eq_some_iff, hp]⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v₀
        obtain ⟨v', hu', hrel⟩ := hslot_map.2.2.2 u v₀ hu
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.anonHole u C, sn, by simp [SymHole.read?, hu', hr]⟩
        · obtain ⟨C₁', sn', hp, _⟩ := hctx_loanShr_upd C C₂ ℓ sn v_old w (hno_l · ℓ sn) hnl_v_all hnl_w_all
            (SymValCtx.extract?_eq_some_iff.mp hr).symm
          exact ⟨.anonHole u C₁', sn', by simp [SymHole.read?, hu', SymValCtx.extract?_eq_some_iff, hp]⟩
  have hmut_iff : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ := fun ℓ => by
    constructor
    · rintro ⟨h', ty, hr'⟩; cases h' with
      | localHole x C =>
        simp only [SymHole.read?] at hr'; cases hx' : Ω'.getLocal? x <;> simp [hx'] at hr'
        rename_i sl; cases sl <;> simp at hr'; rename_i v'
        obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.localHole x C, ty, by simp [SymHole.read?, hx, hr']⟩
        · obtain ⟨C₁', hp⟩ := hctx_loanMut_upd C C₂ ℓ ty w v_old
            (fun C_i h => absurd (congrArg SymVal.hasLoans h) (by simp [SymValCtx.plug, SymVal.hasLoans, hw_nl])) hnl_w_all
            (SymValCtx.extract?_eq_some_iff.mp hr').symm
          exact ⟨.localHole x C₁', ty, by simp [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff, hp]⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hr'; cases hu' : Ω'.getAnon? u <;> simp [hu'] at hr'; rename_i v'
        obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.anonHole u C, ty, by simp [SymHole.read?, hu, hr']⟩
        · obtain ⟨C₁', hp⟩ := hctx_loanMut_upd C C₂ ℓ ty w v_old
            (fun C_i h => absurd (congrArg SymVal.hasLoans h) (by simp [SymValCtx.plug, SymVal.hasLoans, hw_nl])) hnl_w_all
            (SymValCtx.extract?_eq_some_iff.mp hr').symm
          exact ⟨.anonHole u C₁', ty, by simp [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff, hp]⟩
    · rintro ⟨h, ty, hr⟩; cases h with
      | localHole x C =>
        simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
        rename_i sl; cases sl <;> simp at hr; rename_i v₀
        obtain ⟨v', hx', hrel⟩ := hslot_map.2.1 x v₀ hx
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.localHole x C, ty, by simp [SymHole.read?, hx', hr]⟩
        · obtain ⟨C₁', hp⟩ := hctx_loanMut_upd C C₂ ℓ ty v_old w (hno_m · ℓ ty) hnl_v_all
            (SymValCtx.extract?_eq_some_iff.mp hr).symm
          exact ⟨.localHole x C₁', ty, by simp [SymHole.read?, hx', SymValCtx.extract?_eq_some_iff, hp]⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v₀
        obtain ⟨v', hu', hrel⟩ := hslot_map.2.2.2 u v₀ hu
        rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
        · exact ⟨.anonHole u C, ty, by simp [SymHole.read?, hu', hr]⟩
        · obtain ⟨C₁', hp⟩ := hctx_loanMut_upd C C₂ ℓ ty v_old w (hno_m · ℓ ty) hnl_v_all
            (SymValCtx.extract?_eq_some_iff.mp hr).symm
          exact ⟨.anonHole u C₁', ty, by simp [SymHole.read?, hu', SymValCtx.extract?_eq_some_iff, hp]⟩
  refine ⟨hstat, hshr_iff, hmut_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ⟨hm, hbm⟩; refine ⟨hm, ?_⟩
    rcases hbm with ⟨x, v', hx', hv⟩ | ⟨u, v', hu', hv⟩ | ⟨A', hA', ha'⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
      exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.1 ℓ).mp hv⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
      exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.1 ℓ).mp hv⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha'
      refine Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ?_⟩)
      rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨ℓ_b, C_in, hm0, rfl⟩ | ⟨ℓ_s, C_in, hm0, rfl⟩
      · exact ⟨e', h0, hc'⟩
      · simp [AbsProjEntry.containsBorrowMut] at hc'
      · exact ⟨.borrowMut ℓ_b (C_in.plug v_old), hm0, by simpa [AbsProjEntry.containsBorrowMut, (hpl C_in).2.2.2.1 ℓ] using hc'⟩
      · exact ⟨.loanShr ℓ_s (C_in.plug v_old), hm0, by simpa [AbsProjEntry.containsBorrowMut, (hpl C_in).2.2.2.1 ℓ] using hc'⟩
  · intro ℓ ⟨A', hA', sn, hs⟩; obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'
    rcases heb (.loanShr ℓ sn) hs with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ | ⟨ℓ_s, C_in, hm0, heq⟩
    · exact ⟨A₀, hA₀, sn, h0⟩
    · cases hno
    · cases hno
    · cases heq; exact ⟨A₀, hA₀, C_in.plug v_old, hm0⟩
  · intro ℓ ty hm; rcases hm with ⟨x, v', hx', hv⟩ | ⟨u, v', hu', hv⟩ | ⟨A', hA', e', he', hs⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
      exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.2.1 ℓ ty).mp hv⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
      exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.2.1 ℓ ty).mp hv⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'
      rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨ℓ_b, C_in, hm0, rfl⟩ | ⟨ℓ_s, C_in, hm0, rfl⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, e', h0, hs⟩)
      · cases hs
      · exact Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by cases hs with | borrowMut hs' => exact .borrowMut (((hpl C_in).2.2.2.2.1 ℓ ty).mp hs')⟩)
      · exact Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by cases hs with | loanShr hs' => exact .loanShr (((hpl C_in).2.2.2.2.1 ℓ ty).mp hs')⟩)
  · intro ℓ τ₂ hc; unfold loanMutEraseTyCompat at hc ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hc ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro ⟨x, sl⟩ hm; cases sl with | dead _ => rfl | live v' =>
      obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v')).mp hm)
      have h0 := hc.1.1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx)
      exact hrel.elim (fun h => h ▸ h0) fun ⟨C, rfl, rfl⟩ => by simpa [(hpl C).2.2.2.2.2.1 ℓ τ₂] using h0
    · intro ⟨u, v'⟩ hm; obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' ((Ω'.getAnon?_eq_some_iff_mem_toList u v').mp hm)
      have h0 := hc.1.2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu)
      exact hrel.elim (fun h => h ▸ h0) fun ⟨C, rfl, rfl⟩ => by simpa [(hpl C).2.2.2.2.2.1 ℓ τ₂] using h0
    · intro A' hA' e' he'; obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'
      rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨ℓ_b, C_in, hm0, rfl⟩ | ⟨ℓ_s, C_in, hm0, rfl⟩
      · exact hc.2 A₀ hA₀ e' h0
      · rfl
      · have h0 := List.all_eq_true.mp (hc.2 A₀ hA₀) (.borrowMut ℓ_b (C_in.plug v_old)) hm0
        simpa [(hpl C_in).2.2.2.2.2.1 ℓ τ₂] using h0
      · have h0 := List.all_eq_true.mp (hc.2 A₀ hA₀) (.loanShr ℓ_s (C_in.plug v_old)) hm0
        simpa [(hpl C_in).2.2.2.2.2.1 ℓ τ₂] using h0
  · intro ℓ hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v', hx', hv⟩ | ⟨u, v', hu', hv⟩ | hst | ⟨A', hA', ha⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
      exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).1 ℓ) ▸ hv⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
      exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).1 ℓ) ▸ hv⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha
      refine Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ?_⟩))
      rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨ℓ_b, C_in, hm0, rfl⟩ | ⟨ℓ_s, C_in, hm0, rfl⟩
      · exact ⟨e', h0, hc'⟩
      · simp [AbsProjEntry.containsLoan] at hc'
      · exact ⟨.borrowMut ℓ_b (C_in.plug v_old), hm0, by simpa [AbsProjEntry.containsLoan, (hpl C_in).1 ℓ] using hc'⟩
      · exact ⟨.loanShr ℓ_s (C_in.plug v_old), hm0, by simpa [AbsProjEntry.containsLoan, (hpl C_in).1 ℓ] using hc'⟩
  · intro ℓ h; rcases h with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩ | ⟨A', hA', e', he', hs⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
      exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hs) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.1 ℓ).mp hs⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
      exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hs) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.1 ℓ).mp hs⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'
      rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨ℓ_b, C_in, hm0, rfl⟩ | ⟨ℓ_s, C_in, hm0, rfl⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, e', h0, hs⟩)
      · cases hs
      · exact Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, ((hpl C_in).2.2.1 ℓ).mp hs⟩)
      · exact Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, ((hpl C_in).2.2.1 ℓ).mp hs⟩)
  · intro hwf' ℓ t_l snap ht_l hr_l
    -- `t_l.read? Ω = some (.loanShr ℓ snap)` maps to an updated target/snapshot `snap'` in `Ω'`
    have hmap_old_new :
        (∃ x v C_1, Ω'.getLocal? x = some (.live v) ∧ C_1.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ x v C_1 C_sub, Ω'.getLocal? x = some (.live v) ∧
          snap = C_sub.plug v_old ∧ C_1.extract? v = some (.loanShr ℓ (C_sub.plug w)) ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms) ∨
        (∃ u v C_1, Ω'.getAnon? u = some v ∧ C_1.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ u v C_1 C_sub, Ω'.getAnon? u = some v ∧
          snap = C_sub.plug v_old ∧ C_1.extract? v = some (.loanShr ℓ (C_sub.plug w)) ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms) ∨
        (∃ B ∈ Ω'.abs, Ω'.findAbs? B.id = some B ∧ ∃ e ∈ B.entries, ∃ v C_1, e.val? = some v ∧
          (C_1.extract? v = some (.loanShr ℓ snap) ∨
            ∃ C_sub, snap = C_sub.plug v_old ∧ C_1.extract? v = some (.loanShr ℓ (C_sub.plug w)) ∧
              ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms)) := by
      cases t_l with
      | staticLoan _ _ _ | global _ _ => cases ht_l
      | symHole h_l => cases h_l with
        | localHole x C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr_l
          cases hx : Ω.getLocal? x <;> simp [hx] at hr_l; rename_i sl; cases sl <;> simp at hr_l; rename_i v₀
          obtain ⟨v', hx', hrel⟩ := hslot_map.2.1 x v₀ hx
          rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
          · exact Or.inl ⟨x, v₀, C, hx', hr_l⟩
          · obtain ⟨C₁', sn', hp, hor⟩ := hctx_loanShr_upd C C₂ ℓ snap v_old w (hno_l · ℓ snap) hnl_v_all hnl_w_all
              (SymValCtx.extract?_eq_some_iff.mp hr_l).symm
            rcases hor with rfl | ⟨C_sub, rfl, rfl, hsy⟩
            · exact Or.inl ⟨x, C₂.plug w, C₁', hx', SymValCtx.extract?_eq_some_iff.mpr hp.symm⟩
            · exact Or.inr (Or.inl ⟨x, C₂.plug w, C₁', C_sub, hx', rfl, SymValCtx.extract?_eq_some_iff.mpr hp.symm,
                fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, C₂.plug v_old, hx,
                  (mem_symsInVal_iff s _).mpr (hsy s hs)⟩)⟩)
        | anonHole u C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr_l
          cases hu : Ω.getAnon? u <;> simp [hu] at hr_l; rename_i v₀
          obtain ⟨v', hu', hrel⟩ := hslot_map.2.2.2 u v₀ hu
          rcases hrel with rfl | ⟨C₂, rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨u, v₀, C, hu', hr_l⟩))
          · obtain ⟨C₁', sn', hp, hor⟩ := hctx_loanShr_upd C C₂ ℓ snap v_old w (hno_l · ℓ snap) hnl_v_all hnl_w_all
              (SymValCtx.extract?_eq_some_iff.mp hr_l).symm
            rcases hor with rfl | ⟨C_sub, rfl, rfl, hsy⟩
            · exact Or.inr (Or.inr (Or.inl ⟨u, C₂.plug w, C₁', hu', SymValCtx.extract?_eq_some_iff.mpr hp.symm⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, C₂.plug w, C₁', C_sub, hu', rfl, SymValCtx.extract?_eq_some_iff.mpr hp.symm,
                fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, C₂.plug v_old, hu,
                  (mem_symsInVal_iff s _).mpr (hsy s hs)⟩))⟩)))
      | absHole aid₀ idx₀ C₀ =>
        simp only [SymReadTarget.read?] at hr_l; cases hfa₀ : Ω.findAbs? aid₀ <;> simp [hfa₀] at hr_l; rename_i A₀
        cases he₀ : A₀.entries[idx₀]? <;> simp [he₀] at hr_l; rename_i e₀
        rcases Option.bind_eq_some_iff.mp hr_l with ⟨v₀, hv₀, hex₀⟩
        have hA₀_mem := List.mem_of_find?_eq_some hfa₀; have he₀_mem := List.mem_of_getElem? he₀
        have hstep_b : ∀ {B : RegionAbs} {e : AbsProjEntry} {v : SymVal} {C : SymValCtx},
            B ∈ Ω'.abs → e ∈ B.entries → e.val? = some v →
            (C.extract? v = some (.loanShr ℓ snap) ∨
              ∃ C_sub, snap = C_sub.plug v_old ∧ C.extract? v = some (.loanShr ℓ (C_sub.plug w)) ∧
                ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms) → _ := fun {B e v C} hB he hv hcx =>
          Or.inr (Or.inr (Or.inr (Or.inr ⟨B, hB, abs_find_of_mem_nodup hwf'.allUniqueAbs hB, e, he, v, C, hv, hcx⟩)))
        have hflat_keep : ∀ {es : List AbsProjEntry} {e : AbsProjEntry}, e ∈ es → e.val?.isSome = true →
            e ∈ es.flatMap fun x => if pred x then rep x else [x] := fun he hvs =>
          List.mem_flatMap.mpr ⟨e, he, by cases hp : pred e with | true => obtain ⟨_, _, _, rfl⟩ := hpred e hp; simp [AbsProjEntry.val?] at hvs | false => simp [hp]⟩
        cases t with
        | symHole _ =>
          let B : RegionAbs := { A₀ with entries := A₀.entries.flatMap fun e => if pred e then rep e else [e] }
          have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₀, by rw [SymHole.write?_abs_eq hupd]; exact hA₀_mem, rfl⟩
          exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ (Or.inl hex₀)
        | absHole aid idx C_t =>
          rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t rfl) hleaf hupd with
            ⟨A_t, ℓ_b, C_in, hfa_t, rfl, he_t, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa_t, rfl, he_t, rfl⟩
          · let A₁ := if aid₀ == aid then { A_t with entries := A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) } else A₀
            have hA₁ : A₁ ∈ Ω₁.abs := by
              have hp := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa_t (huniq aid rfl)
              by_cases hid : aid₀ = aid
              · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with rfl; exact hp.symm.subset (.head _)
              · have hne : A₀.id ≠ aid := fun h => hid (findAbs?_id hfa₀ |>.symm.trans h)
                have hp0 := cntPerm_cons_removeAbs_of_findAbs? hfa_t (huniq aid rfl)
                have hr0 := (List.mem_cons.mp (hp0.subset hA₀_mem)).resolve_left fun h => hne (h ▸ (findAbs?_id hfa_t).symm)
                simp only [A₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]; exact hp.symm.subset (.tail _ hr0)
            let B : RegionAbs := { A₁ with entries := A₁.entries.flatMap fun e => if pred e then rep e else [e] }
            have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₁, hA₁, rfl⟩
            by_cases hid : aid₀ = aid
            · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with rfl; dsimp only [A₁] at hB
              by_cases hix : idx₀ = idx
              · subst hix; rw [he_t] at he₀; injection he₀ with rfl; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
                cases C₀ with
                | hole => simp [SymValCtx.extract?] at hex₀
                | borrowMut _ C₀' =>
                  simp only [SymValCtx.extract?] at hex₀
                  obtain ⟨C₁', sn', hp, hor⟩ := hctx_loanShr_upd C₀' C_in ℓ snap v_old w (hno_l · ℓ snap) hnl_v_all hnl_w_all
                    (SymValCtx.extract?_eq_some_iff.mp hex₀).symm
                  refine hstep_b hB (hflat_keep (List.mem_of_getElem? (by simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he_t).1])) rfl) rfl ?_
                  rcases hor with rfl | ⟨C_sub, rfl, rfl, hsy⟩
                  · exact Or.inl (by simp [SymValCtx.extract?, SymValCtx.extract?_eq_some_iff, hp])
                  · exact Or.inr ⟨C_sub, rfl, by simp [SymValCtx.extract?, SymValCtx.extract?_eq_some_iff, hp], fun s hs =>
                      (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa_t, List.any_eq_true.mpr
                        ⟨_, List.mem_of_getElem? he_t, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact hsy s hs⟩⟩))⟩
                | _ => simp [SymValCtx.extract?] at hex₀
              · exact hstep_b hB (hflat_keep (List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hix)]; exact he₀)) (by simp [hv₀])) hv₀ (Or.inl hex₀)
            · simp only [A₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hB
              exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ (Or.inl hex₀)
          · let A₁ := if aid₀ == aid then { A_t with entries := A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w)) } else A₀
            have hA₁ : A₁ ∈ Ω₁.abs := by
              have hp := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa_t (huniq aid rfl)
              by_cases hid : aid₀ = aid
              · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with rfl; exact hp.symm.subset (.head _)
              · have hne : A₀.id ≠ aid := fun h => hid (findAbs?_id hfa₀ |>.symm.trans h)
                have hp0 := cntPerm_cons_removeAbs_of_findAbs? hfa_t (huniq aid rfl)
                have hr0 := (List.mem_cons.mp (hp0.subset hA₀_mem)).resolve_left fun h => hne (h ▸ (findAbs?_id hfa_t).symm)
                simp only [A₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]; exact hp.symm.subset (.tail _ hr0)
            let B : RegionAbs := { A₁ with entries := A₁.entries.flatMap fun e => if pred e then rep e else [e] }
            have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₁, hA₁, rfl⟩
            by_cases hid : aid₀ = aid
            · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with rfl; dsimp only [A₁] at hB
              by_cases hix : idx₀ = idx
              · subst hix; rw [he_t] at he₀; injection he₀ with rfl; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
                cases C₀ with
                | hole =>
                  simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at hex₀
                  rcases hex₀ with ⟨rfl, rfl⟩
                  refine hstep_b hB (hflat_keep (List.mem_of_getElem? (by simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he_t).1])) rfl) rfl ?_
                  exact Or.inr ⟨C_in, rfl, rfl, fun s hs =>
                    (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa_t, List.any_eq_true.mpr
                      ⟨_, List.mem_of_getElem? he_t, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact (mem_symsInVal_plug C_in v_old s).mpr (.inl hs)⟩⟩))⟩
                | loanShr _ C₀' =>
                  simp only [SymValCtx.extract?] at hex₀
                  obtain ⟨C₁', sn', hp, hor⟩ := hctx_loanShr_upd C₀' C_in ℓ snap v_old w (hno_l · ℓ snap) hnl_v_all hnl_w_all
                    (SymValCtx.extract?_eq_some_iff.mp hex₀).symm
                  refine hstep_b hB (hflat_keep (List.mem_of_getElem? (by simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he_t).1])) rfl) rfl ?_
                  rcases hor with rfl | ⟨C_sub, rfl, rfl, hsy⟩
                  · exact Or.inl (by simp [SymValCtx.extract?, SymValCtx.extract?_eq_some_iff, hp])
                  · exact Or.inr ⟨C_sub, rfl, by simp [SymValCtx.extract?, SymValCtx.extract?_eq_some_iff, hp], fun s hs =>
                      (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa_t, List.any_eq_true.mpr
                        ⟨_, List.mem_of_getElem? he_t, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact hsy s hs⟩⟩))⟩
                | _ => simp [SymValCtx.extract?] at hex₀
              · exact hstep_b hB (hflat_keep (List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hix)]; exact he₀)) (by simp [hv₀])) hv₀ (Or.inl hex₀)
            · simp only [A₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hB
              exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ (Or.inl hex₀)
    have hhas : ∃ sn' : SymVal,
        (sn' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ sn' = C_sub.plug w ∧ ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms) ∧
        ((∃ x v C, Ω'.getLocal? x = some (.live v) ∧ C.extract? v = some (.loanShr ℓ sn')) ∨
         (∃ u v C, Ω'.getAnon? u = some v ∧ C.extract? v = some (.loanShr ℓ sn')) ∨
         (∃ B ∈ Ω'.abs, Ω'.findAbs? B.id = some B ∧ ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ C.extract? v = some (.loanShr ℓ sn'))) := by
      rcases hmap_old_new with ⟨x, v, C, hx, hex⟩ | ⟨x, v, C, C_s, hx, rfl, hex, hsy⟩ |
          ⟨u, v, C, hu, hex⟩ | ⟨u, v, C, C_s, hu, rfl, hex, hsy⟩ | ⟨B, hB, hfb, e, he, v, C, hv, hor⟩
      · exact ⟨snap, Or.inl rfl, Or.inl ⟨x, v, C, hx, hex⟩⟩
      · exact ⟨C_s.plug w, Or.inr ⟨C_s, rfl, rfl, hsy⟩, Or.inl ⟨x, v, C, hx, hex⟩⟩
      · exact ⟨snap, Or.inl rfl, Or.inr (Or.inl ⟨u, v, C, hu, hex⟩)⟩
      · exact ⟨C_s.plug w, Or.inr ⟨C_s, rfl, rfl, hsy⟩, Or.inr (Or.inl ⟨u, v, C, hu, hex⟩)⟩
      · rcases hor with hex | ⟨C_s, rfl, hex, hsy⟩
        · exact ⟨snap, Or.inl rfl, Or.inr (Or.inr ⟨B, hB, hfb, e, he, v, C, hv, hex⟩)⟩
        · exact ⟨C_s.plug w, Or.inr ⟨C_s, rfl, rfl, hsy⟩, Or.inr (Or.inr ⟨B, hB, hfb, e, he, v, C, hv, hex⟩)⟩
    obtain ⟨sn', hsn'_rel, hhas'⟩ := hhas
    have hf_some : ∃ t', findLoanShr? Ω' ℓ = some t' := by
      unfold findLoanShr?
      split; · exact ⟨_, rfl⟩
      split; · exact ⟨_, rfl⟩
      split; · exact ⟨_, rfl⟩
      exfalso; rename_i hn1 hn2 hn3
      rcases hhas' with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, hfb, e, he, v, C, hv, hex⟩
      · have hf := List.findSome?_eq_none_iff.mp hn1 (x, .live v) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        dsimp only at hf; rw [hx] at hf; obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_isSome_of_extract ℓ sn' C v hex); simp [hC] at hf
      · have hf := List.findSome?_eq_none_iff.mp hn2 (u, v) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        dsimp only at hf; rw [hu] at hf; obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_isSome_of_extract ℓ sn' C v hex); simp [hC] at hf
      · have hf := List.findSome?_eq_none_iff.mp hn3 B hB; dsimp only at hf; rw [hfb] at hf; simp only [Option.map_eq_none_iff] at hf
        have hs := findLoanShrInVal?_isSome_of_extract ℓ sn' C v hex; generalize B.entries = es at he hf
        revert hf; generalize (0 : Nat) = idx₀; intro hf; induction es generalizing idx₀ with | nil => cases he | cons e' rest ih =>
          conv at hf => lhs; whnf; rcases List.mem_cons.mp he with rfl | htl
          · obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hv, hC] at hf
          · cases hv' : e'.val? <;> simp [hv'] at hf
            · exact ih htl (idx₀ + 1) hf
            · cases hc : findLoanShrInVal? ℓ _ <;> simp [hc] at hf; exact ih htl (idx₀ + 1) hf
    obtain ⟨t', ht'⟩ := hf_some
    have huniq_le := (nodup_iff_count_le_one Ω'.allLoanDefs).mp hwf'.uniqueLoanDefs ℓ
    rw [SymState.count_allLoanDefs_eq Ω' ℓ] at huniq_le
    have hle_pos : 1 ≤ (Ω'.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ + (Ω'.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ + (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
      rcases hhas' with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex]; simp [SymVal.containsLoanShr]))
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        have h3 : (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ = (Ω'.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex]; simp [SymVal.containsLoanShr]))
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        have h3 : (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ = (Ω'.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex]; simp [SymVal.containsLoanShr]))
        have h2 : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry]; omega
        have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he
        have h4 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
        have h5 : (shrLoansInAbs B).count ℓ = (B.entries.map fun e₀ => (shrLoansInAbsEntry e₀).count ℓ).sum := by rw [shrLoansInAbs, count_flatMap_eq_sum]
        have h6 : (Ω'.abs.flatMap shrLoansInAbs).count ℓ = (Ω'.abs.map fun B₀ => (shrLoansInAbs B₀).count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
    rcases findLoanShr?_sound ht' with ⟨ht'_hole, snap_found, hr'⟩ | ⟨staticTy, hst', _⟩
    · refine ⟨t', sn', ht', ht'_hole, ?_, hsn'_rel⟩
      suffices hsn : snap_found = sn' from hsn ▸ hr'
      have hroot : ∀ t₀ s₀, t₀.isHoleTarget = true → t₀.read? Ω' = some (.loanShr ℓ s₀) →
          ∃ tag : LocalId ⊕ LLBC.Unnamed ⊕ AbsProjEntry, ∃ v C,
            (match tag with | .inl x => Ω'.getLocal? x = some (.live v) | .inr (.inl u) => Ω'.getAnon? u = some v
              | .inr (.inr e) => ∃ B ∈ Ω'.abs, e ∈ B.entries ∧ e.val? = some v) ∧ C.extract? v = some (.loanShr ℓ s₀) := fun t₀ s₀ ht₀ hr₀ => by
        cases t₀ with | staticLoan _ _ _ | global _ _ => cases ht₀ | symHole h₀ => cases h₀ with
          | localHole x C => simp [SymReadTarget.read?, SymHole.read?] at hr₀; cases hx : Ω'.getLocal? x <;> simp [hx] at hr₀; rename_i sl; cases sl with | dead _ => simp at hr₀ | live _ => exact ⟨.inl x, _, C, hx, hr₀⟩
          | anonHole u C => simp [SymReadTarget.read?, SymHole.read?] at hr₀; cases hu : Ω'.getAnon? u <;> simp [hu] at hr₀; exact ⟨.inr (.inl u), _, C, hu, hr₀⟩
        | absHole aid idx C => simp [SymReadTarget.read?] at hr₀; cases hf : Ω'.findAbs? aid <;> simp [hf] at hr₀; rename_i B
          cases he : B.entries[idx]? <;> simp [he] at hr₀; rcases Option.bind_eq_some_iff.mp hr₀ with ⟨v, hv, hex⟩
          exact ⟨.inr (.inr _), v, C, ⟨B, List.mem_of_find?_eq_some hf, List.mem_of_getElem? he, hv⟩, hex⟩
      obtain ⟨tag₁, v₁, C₁, hm₁, hex₁⟩ := hroot t' snap_found ht'_hole hr'
      have ⟨tag₂, v₂, C₂, hm₂, hex₂⟩ : ∃ tag : LocalId ⊕ LLBC.Unnamed ⊕ AbsProjEntry, ∃ v C,
          (match tag with | .inl x => Ω'.getLocal? x = some (.live v) | .inr (.inl u) => Ω'.getAnon? u = some v
            | .inr (.inr e) => ∃ B ∈ Ω'.abs, e ∈ B.entries ∧ e.val? = some v) ∧ C.extract? v = some (.loanShr ℓ sn') := by
        rcases hhas' with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
        · exact ⟨.inl x, v, C, hx, hex⟩
        · exact ⟨.inr (.inl u), v, C, hu, hex⟩
        · exact ⟨.inr (.inr e), v, C, ⟨B, hB, he, hv⟩, hex⟩
      have hc1 : 1 ≤ (shrLoansInVal v₁).count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v₁).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex₁]; simp [SymVal.containsLoanShr]))
      have hc2 : 1 ≤ (shrLoansInVal v₂).count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v₂).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex₂]; simp [SymVal.containsLoanShr]))
      have hma : ∀ {e v}, e.val? = some v → (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun {e v} hv => by
        cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry]; omega
      have hc_loc := count_flatMap_eq_sum Ω'.locals.toList (fun p => p.2.shrLoans) ℓ
      have hc_an := count_flatMap_eq_sum Ω'.anons.toList (fun p => shrLoansInVal p.2) ℓ
      have hc_abs := count_flatMap_eq_sum Ω'.abs shrLoansInAbs ℓ
      rcases tag₁ with x₁ | u₁ | e₁ <;> rcases tag₂ with x₂ | u₂ | e₂
      · have hm₁' := (Ω'.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁; have hm₂' := (Ω'.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂
        by_cases h : x₁ = x₂
        · subst h; dsimp at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂; have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) hm₁'
          exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap_found sn' (by dsimp at hc_loc; omega) hex₁ hex₂
        · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) hm₁' hm₂' (by intro he; cases he; exact h rfl); dsimp at hc_loc; omega
      · have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂); dsimp at hc_loc hc_an; omega
      · rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; have := hma hv₂; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₂
        have hcB := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_loc hc_abs; omega
      · have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂); dsimp at hc_loc hc_an; omega
      · have hm₁' := (Ω'.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁; have hm₂' := (Ω'.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂
        by_cases h : u₁ = u₂
        · subst h; dsimp at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂; have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) hm₁'
          exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap_found sn' (by dsimp at hc_an; omega) hex₁ hex₂
        · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) hm₁' hm₂' (by intro he; cases he; exact h rfl); dsimp at hc_an; omega
      · rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; have := hma hv₂; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₂
        have hcB := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_an hc_abs; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; have := hma hv₁; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
        have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_loc hc_abs; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; have := hma hv₁; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
        have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_an hc_abs; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; by_cases hB : B₁ = B₂
        · subst hB; have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; have h4 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
          by_cases heq : e₁ = e₂
          · subst heq; rw [hv₁] at hv₂; cases hv₂; have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have := hma hv₁
            exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap_found sn' (by dsimp at hc_abs; omega) hex₁ hex₂
          · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁ he₂ heq; have m1 := hma hv₁; have m2 := hma hv₂; dsimp at hc_abs; omega
        · have h4 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁ hB₂ hB
          have h2a := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h2b := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂
          have hcBa := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcBa; have hcBb := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcBb
          have m1 := hma hv₁; have m2 := hma hv₂; dsimp at hc_abs; omega
    · simp [hst'] at huniq_le; omega

/-! ### Section 1b: Context-Free Snapshot / Eval / Sum Preservation (`insideLoanShr` agnostic) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Backward snapshot tracking for any `SymHole` hosting `.loanShr ℓ_root snap'` in `Ω'`. -/
theorem symHole_read?_inShr_back {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hw_nl : w.hasLoans = false)
    (hread : t.read? Ω = some v_old) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    ∀ {h' : SymHole} {ℓ_root : LLBC.Loan} {snap' : SymVal},
      h'.read? Ω' = some (.loanShr ℓ_root snap') →
      ∃ (h₀ : SymHole) (snap_old : SymVal),
        h₀.read? Ω = some (.loanShr ℓ_root snap_old) ∧
        (snap' = snap_old ∨ ∃ C_sub : SymValCtx,
          snap_old = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms) := by
  intro Ω' h' ℓ_root snap' hr'
  have hno_w_shr : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (sn : SymVal), C_i.plug (.loanShr ℓ sn) ≠ w := fun C_i ℓ sn h => by
    have hcl : ∀ C_c : SymValCtx, (C_c.plug (.loanShr ℓ sn)).hasLoans = true := fun C_c => by
      induction C_c with
      | hole => simp [SymValCtx.plug, SymVal.hasLoans]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        simp [SymValCtx.plug, SymVal.hasLoans]; exact ⟨_, Or.inr (Or.inl rfl), ih⟩
    rw [← h, hcl C_i] at hw_nl; cases hw_nl
  have hnl_v_all : ∀ ℓ, v_old.containsLoan ℓ = false := fun ℓ => by rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [SymVal.containsLoan]
  have hnl_w_all : ∀ ℓ, w.containsLoan ℓ = false := fun ℓ => SymVal.containsLoan_false_of_hasLoans hw_nl ℓ
  have hctx_upd : ∀ (C₁ C₂ : SymValCtx) (ℓ : LLBC.Loan) (sn : SymVal),
      C₁.plug (.loanShr ℓ sn) = C₂.plug w →
      ∃ (C₁' : SymValCtx) (sn' : SymVal), C₁'.plug (.loanShr ℓ sn') = C₂.plug v_old ∧
        (sn = sn' ∨ ∃ C_sub : SymValCtx, sn' = C_sub.plug v_old ∧ sn = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ symsInVal (C₂.plug v_old)) := by
    intro C₁; induction C₁ with
    | hole =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr .hole ℓ sn)
      | loanShr ℓ' C_i =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact ⟨.hole, C_i.plug v_old, rfl, Or.inr ⟨C_i, rfl, rfl, fun s hs => by
          simp only [SymValCtx.plug, symsInVal, collectInVal_loanShr, List.nil_append]
          exact (mem_symsInVal_plug C_i v_old s).mpr (Or.inl hs)⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | box C₁' ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.box C₁') ℓ sn)
      | box C₂' =>
        obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn (by simpa [SymValCtx.plug] using heq)
        exact ⟨.box C₁'', sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
          ⟨C_s, h1, h2, fun s hs => by simpa [SymValCtx.plug, symsInVal, collectInVal_box] using h3 s hs⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | borrowMut ℓ₁ C₁' ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.borrowMut ℓ₁ C₁') ℓ sn)
      | borrowMut _ C₂' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn heq
        exact ⟨.borrowMut ℓ₁ C₁'', sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
          ⟨C_s, h1, h2, fun s hs => by simpa [SymValCtx.plug, symsInVal, collectInVal_borrowMut] using h3 s hs⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | loanShr ℓ₁ C₁' ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.loanShr ℓ₁ C₁') ℓ sn)
      | loanShr _ C₂' =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn heq
        exact ⟨.loanShr ℓ₁ C₁'', sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
          ⟨C_s, h1, h2, fun s hs => by simpa [SymValCtx.plug, symsInVal, collectInVal_loanShr] using h3 s hs⟩⟩
      | _ => simp [SymValCtx.plug] at heq
    | tuple p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.tuple p₁ C₁' q₁) ℓ sn)
      | tuple p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug w) heq with
          ⟨_, rfl, hm, rfl⟩ | ⟨_, mid, rfl, rfl, _⟩ | ⟨_, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn hm
          exact ⟨.tuple p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_tuple, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.tuple p₁ C₁' (mid ++ C₂'.plug v_old :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.tuple (p₂ ++ C₂'.plug v_old :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
    | variant t₁ v₁ d₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.variant t₁ v₁ d₁ p₁ C₁' q₁) ℓ sn)
      | variant _ _ _ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug w) heq with
          ⟨_, rfl, hm, rfl⟩ | ⟨_, mid, rfl, rfl, _⟩ | ⟨_, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn hm
          exact ⟨.variant t₁ v₁ d₁ p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_variant, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.variant t₁ v₁ d₁ p₁ C₁' (mid ++ C₂'.plug v_old :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.variant t₁ v₁ d₁ (p₂ ++ C₂'.plug v_old :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
    | array et₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.array et₁ p₁ C₁' q₁) ℓ sn)
      | array _ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug w) heq with
          ⟨_, rfl, hm, rfl⟩ | ⟨_, mid, rfl, rfl, _⟩ | ⟨_, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn hm
          exact ⟨.array et₁ p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_array, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.array et₁ p₁ C₁' (mid ++ C₂'.plug v_old :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.array et₁ (p₂ ++ C₂'.plug v_old :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
    | slice et₁ p₁ C₁' q₁ ih =>
      intro C₂ ℓ sn heq; cases C₂ with
      | hole => exact absurd heq (hno_w_shr (.slice et₁ p₁ C₁' q₁) ℓ sn)
      | slice _ p₂ C₂' q₂ =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩
        rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug (.loanShr ℓ sn)) (C₂'.plug w) heq with
          ⟨_, rfl, hm, rfl⟩ | ⟨_, mid, rfl, rfl, _⟩ | ⟨_, mid, rfl, rfl, _⟩
        · obtain ⟨C₁'', sn', hp, hor⟩ := ih C₂' ℓ sn hm
          exact ⟨.slice et₁ p₁ C₁'' q₁, sn', by simp [SymValCtx.plug, hp], hor.imp id fun ⟨C_s, h1, h2, h3⟩ =>
            ⟨C_s, h1, h2, fun s hs => by
              simp only [SymValCtx.plug, symsInVal, collectInVal_slice, List.mem_flatMap, List.mem_append, List.mem_cons]
              exact ⟨_, Or.inr (Or.inl rfl), h3 s hs⟩⟩⟩
        · exact ⟨.slice et₁ p₁ C₁' (mid ++ C₂'.plug v_old :: q₂), sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
        · exact ⟨.slice et₁ (p₂ ++ C₂'.plug v_old :: mid) C₁' q₁, sn, by simp [SymValCtx.plug, List.append_assoc], Or.inl rfl⟩
      | _ => simp [SymValCtx.plug] at heq
  cases t with
  | absHole aid idx C =>
    rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
      ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> exact ⟨h', snap', hr', Or.inl rfl⟩
  | symHole h_u =>
    rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
    · cases h' with
      | anonHole u C => exact ⟨.anonHole u C, snap', hr', Or.inl rfl⟩
      | localHole x C =>
        by_cases hxy : x = x₂
        · subst hxy; simp only [Ω', SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
          obtain ⟨C₁', sn', hp, hor⟩ := hctx_upd C C₂ ℓ_root snap' (SymValCtx.extract?_eq_some_iff.mp hr').symm
          refine ⟨.localHole x C₁', sn', by simp [SymHole.read?, hx, ← hrt, SymValCtx.extract?_eq_some_iff, hp], ?_⟩
          exact hor.imp id fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs =>
            (mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v₀, hx, (mem_symsInVal_iff s v₀).mpr (hrt ▸ h3 s hs)⟩)⟩
        · exact ⟨.localHole x C, snap', by simpa [Ω', SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hr', Or.inl rfl⟩
    · cases h' with
      | localHole x C => exact ⟨.localHole x C, snap', hr', Or.inl rfl⟩
      | anonHole u C =>
        by_cases huv : u = u₂
        · subst huv; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
          obtain ⟨C₁', sn', hp, hor⟩ := hctx_upd C C₂ ℓ_root snap' (SymValCtx.extract?_eq_some_iff.mp hr').symm
          refine ⟨.anonHole u C₁', sn', by simp [SymHole.read?, hu, ← hrt, SymValCtx.extract?_eq_some_iff, hp], ?_⟩
          exact hor.imp id fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs =>
            (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v₀, hu, (mem_symsInVal_iff s v₀).mpr (hrt ▸ h3 s hs)⟩))⟩
        · exact ⟨.anonHole u C, snap', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hr', Or.inl rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Replace `v_old` with `w` inside an arbitrary `C : SymValCtx` under a fixed `(Ω', Γ₂)`. -/
theorem evalSymVal_replaceInCtx_sameEnv {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω' : SymState} {Γ₂ : SymValEnv ctx} {v_old w : SymVal}
    (h_hole : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ w τ_sub a_sub) :
    ∀ (C : SymValCtx) (τ : SymTy) (a : ctx.carrier τ),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (C.plug v_old) τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (C.plug w) τ a := by
  have hlist : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (el : SymTy) (as' : List (ctx.carrier el)),
      (∀ τ_s a_s, EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (C_i.plug v_old) τ_s a_s →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (C_i.plug w) τ_s a_s) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ (pre ++ C_i.plug v_old :: post) el as' →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ (pre ++ C_i.plug w :: post) el as' := by
    intro pre C_i post el as' hih hev; induction pre generalizing as' with
    | nil => cases hev with | cons h1 h2 => exact .cons (hih _ _ h1) h2
    | cons p ps ih => cases hev with | cons h1 h2 => exact .cons h1 (ih _ h2)
  have htup : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (τs : List SymTy)
      (tup : rightProdType (τs.map ctx.carrier)),
      (∀ τ_s a_s, EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (C_i.plug v_old) τ_s a_s →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (C_i.plug w) τ_s a_s) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ (pre ++ C_i.plug v_old :: post) τs tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ (pre ++ C_i.plug w :: post) τs tup := by
    have hlen_tup : ∀ {fs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ fs τs tup → fs.length = τs.length := by
      intro fs τs tup h; induction h with | nil => rfl | single _ => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    intro pre C_i post τs tup hih hev; induction pre generalizing τs tup with
    | nil => cases hev with | single h1 => exact .single (hih _ _ h1) | cons h1 h2 => exact .cons (hih _ _ h1) h2
    | cons p ps ih =>
      have hl := hlen_tup hev
      cases τs with
      | nil => simp at hl
      | cons t₁ ts₁ => cases ts₁ with
        | nil => simp at hl
        | cons t₂ ts₂ =>
          cases hev with | cons h1 h2 => exact .cons h1 (ih _ _ h2)
  intro C τ a hev
  induction C generalizing τ a with
    | hole => exact h_hole τ a hev
    | box C_i ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ ((SymValCtx.box C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ ((SymValCtx.box C_i).plug w) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | box _ => intro a₀ h; cases h with | box hi => exact .box (ih _ _ hi)
      | _ => intro a₀ h; cases h
    | borrowMut _ C_i ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ ((SymValCtx.borrowMut ‹_› C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ ((SymValCtx.borrowMut ‹_› C_i).plug w) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | ref _ _ kd => intro a₀ h; cases kd with | Shared => cases h | Mut => cases h with | borrowMut hi => exact .borrowMut (ih _ _ hi)
      | _ => intro a₀ h; cases h
    | loanShr _ C_i ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ ((SymValCtx.loanShr ‹_› C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ ((SymValCtx.loanShr ‹_› C_i).plug w) τ₀ a₀ from hs τ a hev
      intro τ₀ a₀ h; induction h with
      | loanShr hi => exact .loanShr (ih _ _ hi)
      | pattern _ he ihp => exact .pattern ihp he
      | _ => contradiction
    | tuple pre C_i post ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.tuple (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.tuple (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | tuple τs => intro a₀ h; cases h with | tuple ht he ha => exact .tuple (htup pre C_i post τs _ ih ht) he ha
      | adt _ _ _ _ _ => intro a₀ h; cases h with | structAdt hf ht hp => exact .structAdt hf (htup pre C_i post _ _ ih ht) hp
      | _ => intro a₀ h; cases h
    | variant tyId vid disc pre C_i post ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.variant tyId vid disc (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.variant tyId vid disc (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | adt _ _ _ _ _ => intro a₀ h; cases h with | enumAdt hf ht hp => exact .enumAdt hf (htup pre C_i post _ _ ih ht) hp
      | _ => intro a₀ h; cases h
    | array et pre C_i post ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.array et (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.array et (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | array el len => intro a₀ h; cases h with | array ht hl he => exact .array ht (by simpa using hl) (hlist pre C_i post el _ ih he)
      | slice el => intro a₀ h; cases h with | arrayAsSlice ht he => exact .arrayAsSlice ht (hlist pre C_i post el _ ih he)
      | _ => intro a₀ h; cases h
    | slice et pre C_i post ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.slice et (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ (.slice et (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | slice el => intro a₀ h; cases h with | slice ht he => exact .slice ht (hlist pre C_i post el _ ih he)
      | array el len => intro a₀ h; cases h with | sliceAsArray ht hl he => exact .sliceAsArray ht (by simpa using hl) (hlist pre C_i post el _ ih he)
      | _ => intro a₀ h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  /-- Full `EvalSymVal` preservation allowing `findLoanShr? Ω' ℓ` to update `snap = C_sub.plug v_old`
      to `snap' = C_sub.plug w` (`t.insideLoanShr` arbitrary). -/
  theorem evalSymVal_replaceWithVal_inShr_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {v_old w : SymVal}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ (t' : SymReadTarget) (snap' : SymVal),
          findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
          (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
            ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀)
      (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v_old τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ w τ_sub a_sub) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a → (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v τ a
    | _, _, _, .bool b, _, _ => .bool b | _, _, _, .uint u n u' h, _, _ => .uint u n u' h | _, _, _, .sint i n i' h, _, _ => .sint i n i' h
    | _, _, _, .char c, _, _ => .char c | _, _, _, .fnDef hf he, _, _ => .fnDef hf he | _, _, _, .boxDerefPtr ht he, _, _ => .boxDerefPtr ht he
    | _, _, _, .sym hg ht he, hΓ, _ => .sym (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symB hg ht he, hΓ, _ => .symB (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symSliceAsArray hg ht he, hΓ, _ => .symSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symBSliceAsArray hg ht he, hΓ, _ => .symBSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .box hi, hΓ, hst => .box (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hi (fun s hs => hΓ s (by simpa [SymVal.containsSym] using hs)) hst)
    | _, _, _, .borrowMut hi, hΓ, hst => .borrowMut (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hi (fun s hs => hΓ s (by simpa [SymVal.containsSym] using hs)) hst)
    | _, _, _, .borrowShrLocal (ℓ := ℓ) (snap := snap) _ ht hr hs, _, hst => by
      obtain ⟨t', snap', hf', ht', hr', hor⟩ := hfind ht hr
      have hs' := evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hs (hsn snap ⟨ℓ, _, ht, hr⟩) hst
      rcases hor with rfl | ⟨_, rfl, rfl, _⟩
      · exact .borrowShrLocal hf' ht' hr' hs'
      · exact .borrowShrLocal hf' ht' hr' (evalSymVal_replaceInCtx_sameEnv h_hole_new _ _ _ hs')
    | _, _, _, .borrowRes (ℓ := ℓ) (snap := snap) _ ht hr hs, _, hst => by
      obtain ⟨t', snap', hf', ht', hr', hor⟩ := hfind ht hr
      have hs' := evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hs (hsn snap ⟨ℓ, _, ht, hr⟩) hst
      rcases hor with rfl | ⟨_, rfl, rfl, _⟩
      · exact .borrowRes hf' ht' hr' hs'
      · exact .borrowRes hf' ht' hr' (evalSymVal_replaceInCtx_sameEnv h_hole_new _ _ _ hs')
    | _, _, _, .borrowShrStatic h1 h2 h3 h4, _, _ => .borrowShrStatic h1 h2 h3 h4
    | _, _, _, .borrowShrDynStatic h1 h2 h3 h4 h5, _, hst => .borrowShrDynStatic ((hstat_eq _).trans h1) h2 (by rw [hst]; exact h3) h4 h5
    | _, _, _, .loanShr hs, hΓ, hst => .loanShr (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hs (fun s hs' => hΓ s (by simpa [SymVal.containsSym] using hs')) hst)
    | _, _, _, .array ht hl he, hΓ, hst => .array ht hl (evalSymValList_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .slice ht he, hΓ, hst => .slice ht (evalSymValList_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .arrayAsSlice ht he, hΓ, hst => .arrayAsSlice ht (evalSymValList_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .sliceAsArray ht hl he, hΓ, hst => .sliceAsArray ht hl (evalSymValList_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .tuple ht he ha, hΓ, hst => .tuple (evalSymValTuple_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) he ha
    | _, _, _, .pattern hb he, hΓ, hst => .pattern (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hb hΓ hst) he
    | _, _, _, .structAdt hf ht hp, hΓ, hst => .structAdt hf (evalSymValTuple_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) hp
    | _, _, _, .enumAdt hf ht hp, hΓ, hst => .enumAdt hf (evalSymValTuple_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) hp
  theorem evalSymValList_replaceWithVal_inShr_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {v_old w : SymVal}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ (t' : SymReadTarget) (snap' : SymVal),
          findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
          (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
            ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀)
      (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v_old τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ w τ_sub a_sub) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ₁ es elemTy as' → (∀ e ∈ es, ∀ σ, e.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ es elemTy as'
    | _, _, _, .nil _, _, _ => .nil _
    | _, _, _, .cons h1 h2, hΓ, hst => .cons (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h1 (hΓ _ (.head _)) hst) (evalSymValList_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h2 (fun g hg => hΓ g (.tail _ hg)) hst)
  theorem evalSymValTuple_replaceWithVal_inShr_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {v_old w : SymVal}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ (t' : SymReadTarget) (snap' : SymVal),
          findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
          (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
            ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀)
      (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v_old τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ w τ_sub a_sub) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ₁ vs τs tup → (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ vs τs tup
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .single h1, hΓ, hst => .single (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h1 (hΓ _ (.head _)) hst)
    | _, _, _, .cons h1 h2, hΓ, hst => .cons (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h1 (hΓ _ (.head _)) hst) (evalSymValTuple_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h2 (fun g hg => hΓ g (.tail _ hg)) hst)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Full `valShrFracSum` / `valResFracSum` / `valSymBShrFracSum` congruence for ANY `C : SymValCtx`
    (when `C` encloses an `ownsSnap = true` `.loanShr`, all three sums vanish identically at `.loanShr`). -/
theorem valFracSums_plug_congr_any (ownsSnap : LLBC.Loan → Bool) (Γ_symB Γ_symB' : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) {v_old w : SymVal}
    (h0o : ∀ F₀, valShrFracSum ownsSnap L F₀ ℓ_p v_old = 0 ∧ valResFracSum ownsSnap L F₀ ℓ_p v_old = 0)
    (h0w : ∀ F₀, valShrFracSum ownsSnap L F₀ ℓ_p w = 0 ∧ valResFracSum ownsSnap L F₀ ℓ_p w = 0)
    (hsb_eq : valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p w = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_old) :
    ∀ (C : SymValCtx) (F : BorShrFracMap),
      (∀ s ∈ symBsInCtx C, Γ_symB'.get? s = Γ_symB.get? s) →
      valShrFracSum ownsSnap L F ℓ_p (C.plug w) = valShrFracSum ownsSnap L F ℓ_p (C.plug v_old) ∧
      valResFracSum ownsSnap L F ℓ_p (C.plug w) = valResFracSum ownsSnap L F ℓ_p (C.plug v_old) ∧
      valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (C.plug w) = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old) := by
  have hsumL_rep : ∀ (f : Nat → SymVal → Rat) (fl : Nat → List SymVal → Rat),
      (∀ k x xs, fl k (x :: xs) = f k x + fl (k + 1) xs) →
      ∀ (k : Nat) (pre : List SymVal) (a b : SymVal) (post : List SymVal), f (k + pre.length) a = f (k + pre.length) b →
      fl k (pre ++ a :: post) = fl k (pre ++ b :: post) := fun f fl hrec k pre a b post hab => by
    induction pre generalizing k with
    | nil => simp only [List.nil_append, hrec]; exact congrArg (· + fl (k + 1) post) (by simpa using hab)
    | cons p ps ih => simp only [List.cons_append, hrec]; rw [ih (k + 1) ((by omega : k + 1 + ps.length = k + (ps.length + 1)) ▸ hab)]
  have hsbL_split : ∀ (Γ₀ : SymBValEnv) (pre : List SymVal) (mid : SymVal) (post : List SymVal),
      valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p (pre ++ mid :: post) =
        valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p pre + valSymBShrFracSum ownsSnap Γ₀ L ℓ_p mid +
          valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p post := by
    intro Γ₀ pre mid post; induction pre with
    | nil => simp only [List.nil_append]; conv => rhs; rw [valSymBShrFracSumList.eq_def]; simp
    | cons p ps ih =>
      simp only [List.cons_append]; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; arg 1; arg 1; rw [valSymBShrFracSumList.eq_def]
      dsimp only; rw [ih, Rat.add_assoc, Rat.add_assoc]
  have hsbL_congr : ∀ (xs : List SymVal), (∀ x ∈ xs, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s) →
      valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_p xs = valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p xs := by
    intro xs hx; induction xs with | nil => simp [valSymBShrFracSumList.eq_def] | cons x xs ih =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def,
        valSymBShrFracSum_congr_symB ownsSnap L ℓ_p x (hx x (.head _)), ih fun z hz => hx z (.tail _ hz)]
  intro C; induction C with
  | hole => intro F _; exact ⟨(h0w F).1.trans (h0o F).1.symm, (h0w F).2.trans (h0o F).2.symm, hsb_eq⟩
  | box C_i ih | borrowMut _ C_i ih =>
    intro F hsb; have h1 := ih F.atInner (by simpa [symBsInCtx, collectInCtx] using hsb)
    exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, h1.1], by simp [SymValCtx.plug, valResFracSum.eq_def, h1.2.1], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, h1.2.2]⟩
  | loanShr ℓ C_i ih =>
    intro F hsb
    cases hos : ownsSnap (L ℓ) with
    | true => exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, hos], by simp [SymValCtx.plug, valResFracSum.eq_def, hos], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, hos]⟩
    | false =>
      have h1 := ih F.atInner (by simpa [symBsInCtx, collectInCtx] using hsb)
      exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, hos, h1.1], by simp [SymValCtx.plug, valResFracSum.eq_def, hos, h1.2.1], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, hos, h1.2.2]⟩
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
    intro F hsb
    have hpre_b : ∀ x ∈ pre, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun x hx s hs => hsb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨x, hx, hs⟩)
    have hpost_b : ∀ x ∈ post, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun x hx s hs => hsb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨x, hx, hs⟩))
    have hi := ih (F.atIdx pre.length) (fun s hs => hsb s (by simp [symBsInCtx, collectInCtx, hs]))
    have heq1 : valShrFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug w :: post) = valShrFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug v_old :: post) :=
      hsumL_rep (fun k x => valShrFracSum ownsSnap L (F.atIdx k) ℓ_p x) (valShrFracSumList ownsSnap L F ℓ_p) (fun _ _ _ => valShrFracSumList.eq_def ..) 0 pre (C_i.plug w) (C_i.plug v_old) post (by simpa using hi.1)
    have heq2 : valResFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug w :: post) = valResFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug v_old :: post) :=
      hsumL_rep (fun k x => valResFracSum ownsSnap L (F.atIdx k) ℓ_p x) (valResFracSumList ownsSnap L F ℓ_p) (fun _ _ _ => valResFracSumList.eq_def ..) 0 pre (C_i.plug w) (C_i.plug v_old) post (by simpa using hi.2.1)
    have heq3 : valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_p (pre ++ C_i.plug w :: post) = valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (pre ++ C_i.plug v_old :: post) := by
      rw [hsbL_split Γ_symB' pre (C_i.plug w) post, hsbL_split Γ_symB pre (C_i.plug v_old) post, hsbL_congr pre hpre_b, hsbL_congr post hpost_b, hi.2.2]
    exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, heq1], by simp [SymValCtx.plug, valResFracSum.eq_def, heq2], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, heq3]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Generalization of `replaceWithVal?_env_back` allowing `t.insideLoanShr = true` (including
    `.absHole aid idx (.loanShr ℓ C_in)`). -/
theorem replaceWithVal?_env_back_any {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hw_sy : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs)
    (hw_syB : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    (∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → s₀ ∈ σs ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymTy Ω s₀ τ₀)) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → s₀ ∈ σs ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymBTy Ω s₀ τ₀)) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → s₀ ∈ σs → symValContainsSymTy s₀ τ₀ w) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → s₀ ∈ σs → symValContainsSymBTy s₀ τ₀ w) ∧
    (∀ ℓ ty_b,
      ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ symValContainsBorrowShrTy ℓ ty_b v') ∨
       (∃ u v', Ω'.getAnon? u = some v' ∧ symValContainsBorrowShrTy ℓ ty_b v') ∨
       (∃ A' ∈ Ω'.abs, (.borrowShr ℓ ty_b ∈ A'.entries) ∨
         (∃ ℓ' v', .loanShr ℓ' v' ∈ A'.entries ∧ symValContainsBorrowShrTy ℓ ty_b v') ∨
         (∃ ℓ' v', .borrowMut ℓ' v' ∈ A'.entries ∧ symValContainsBorrowShrTy ℓ ty_b v'))) →
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
         (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)))) ∧
    (∀ ℓ ty_b,
      ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ symValContainsBorrowResTy ℓ ty_b v') ∨
       (∃ u v', Ω'.getAnon? u = some v' ∧ symValContainsBorrowResTy ℓ ty_b v')) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) := by
  intro Ω'
  have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
  have hs_plug : ∀ (C : SymValCtx) s₀ τ₀, symValContainsSymTy s₀ τ₀ (C.plug w) →
      symValContainsSymTy s₀ τ₀ w ∨ symValContainsSymTy s₀ τ₀ (C.plug v_old) := fun C s₀ τ₀ hc => by
    induction C with
    | hole => exact Or.inl hc | box _ ih => cases hc with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hc with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hc with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hc with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hc with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hc with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hc with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hsb_plug : ∀ (C : SymValCtx) s₀ τ₀, symValContainsSymBTy s₀ τ₀ (C.plug w) →
      symValContainsSymBTy s₀ τ₀ w ∨ symValContainsSymBTy s₀ τ₀ (C.plug v_old) := fun C s₀ τ₀ hc => by
    induction C with
    | hole => exact Or.inl hc | box _ ih => cases hc with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hc with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hc with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hc with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hc with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hc with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hc with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hcs_sy : ∀ {s₀ τ₀ v}, symValContainsSymTy s₀ τ₀ v → v.containsSym s₀ = true := by
    intro s₀ τ₀ v h; induction h with
    | sym => simp [SymVal.containsSym]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
  have hn_sy : ∀ s₀ τ₀, SymStateContainsEnvSymTy Ω s₀ τ₀ → s₀ ∉ σs := fun s₀ τ₀ hs hm => by
    apply hfresh_σs s₀ hm; rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, hcs_sy hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hcs_sy hv⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simpa [AbsProjEntry.containsSym] using hcs_sy hv⟩⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simpa [AbsProjEntry.containsSym] using hcs_sy hv⟩⟩)
  have hn_syB : ∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω s₀ τ₀ → s₀ ∉ σs := fun s₀ τ₀ hs hm => by
    apply hfresh_σs s₀ hm; rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simpa [AbsProjEntry.containsSym] using val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simpa [AbsProjEntry.containsSym] using val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩⟩)
  have habs_back : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs → ∃ A₀ ∈ Ω.abs,
      ∀ e' ∈ A'.entries, e' ∈ A₀.entries ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ ℓ C_in, .borrowMut ℓ (C_in.plug v_old) ∈ A₀.entries ∧ e' = .borrowMut ℓ (C_in.plug w)) ∨
        (∃ ℓ C_in, .loanShr ℓ (C_in.plug v_old) ∈ A₀.entries ∧ e' = .loanShr ℓ (C_in.plug w)) := fun {A'} hA' => by
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
    have hstep_b : ∀ e' ∈ A₁.entries.flatMap (fun e => if pred e then rep e else [e]), e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ with | false => simp [hp] at hm; exact Or.inl (hm ▸ he₀) | true => simp [hp] at hm; exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁; exact ⟨A₁, hA₁, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
        ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, fun e' he' => ?_⟩
          rcases hstep_b e' he' with h1 | h2
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
            rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
            · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
            · exact Or.inr (Or.inr (Or.inl ⟨ℓ, C_in, List.mem_of_getElem? he₀, rfl⟩))
            · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
          · exact Or.inr (Or.inl h2)
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, fun e' he' => ?_⟩
          rcases hstep_b e' he' with h1 | h2
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀
            rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
            · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
            · exact Or.inr (Or.inr (Or.inr ⟨ℓ, C_in, List.mem_of_getElem? he₀, rfl⟩))
            · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
          · exact Or.inr (Or.inl h2)
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hloc_an_sy : ∀ v', (∃ x, Ω'.getLocal? x = some (.live v')) ∨ (∃ u, Ω'.getAnon? u = some v') →
      ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ v' → symValContainsSymTy s₀ τ₀ w ∨ SymStateContainsEnvSymTy Ω s₀ τ₀ := fun v' hva s₀ τ₀ hv' => by
    cases t with
    | absHole aid idx C =>
      have ⟨hl, ha⟩ : Ω'.locals = Ω.locals ∧ Ω'.anons = Ω.anons := by
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
      rcases hva with ⟨x, hx⟩ | ⟨u, hu⟩
      · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?, hl] using hx, hv'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?, ha] using hu, hv'⟩))
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact (hs_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inl ⟨x, v₀, hx, hrt ▸ h⟩
          · exact Or.inr (Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
      · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact (hs_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv'⟩))
  have h1 : ∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → symValContainsSymTy s₀ τ₀ w ∨ SymStateContainsEnvSymTy Ω s₀ τ₀ := fun s₀ τ₀ hs => by
    rcases hs with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ⟨ℓ, v', hbm, hv'⟩ | ⟨ℓ, sn, hsn, hv'⟩⟩
    · exact hloc_an_sy v' (Or.inl ⟨x, hx'⟩) s₀ τ₀ hv'
    · exact hloc_an_sy v' (Or.inr ⟨u, hu'⟩) s₀ τ₀ hv'
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbm with h0 | ⟨_, _, _, hno⟩ | ⟨ℓ_b, C_in, hm₀, heq⟩ | ⟨_, _, _, hno⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ, v', h0, hv'⟩⟩))
      · cases hno
      · injection heq with rfl rfl; exact (hs_plug C_in s₀ τ₀ hv').imp id fun h => Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ_b, C_in.plug v_old, hm₀, h⟩⟩))
      · cases hno
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hsn with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ | ⟨ℓ_s, C_in, hm₀, heq⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ, sn, h0, hv'⟩⟩))
      · cases hno
      · cases hno
      · injection heq with rfl rfl; exact (hs_plug C_in s₀ τ₀ hv').imp id fun h => Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ_s, C_in.plug v_old, hm₀, h⟩⟩))
  have hloc_an_syB : ∀ v', (∃ x, Ω'.getLocal? x = some (.live v')) ∨ (∃ u, Ω'.getAnon? u = some v') →
      ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ v' → symValContainsSymBTy s₀ τ₀ w ∨ SymStateContainsEnvSymBTy Ω s₀ τ₀ := fun v' hva s₀ τ₀ hv' => by
    cases t with
    | absHole aid idx C =>
      have ⟨hl, ha⟩ : Ω'.locals = Ω.locals ∧ Ω'.anons = Ω.anons := by
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
      rcases hva with ⟨x, hx⟩ | ⟨u, hu⟩
      · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?, hl] using hx, hv'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?, ha] using hu, hv'⟩))
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact (hsb_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inl ⟨x, v₀, hx, hrt ▸ h⟩
          · exact Or.inr (Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
      · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact (hsb_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv'⟩))
  have h2 : ∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → symValContainsSymBTy s₀ τ₀ w ∨ SymStateContainsEnvSymBTy Ω s₀ τ₀ := fun s₀ τ₀ hs => by
    rcases hs with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ⟨ℓ, v', hbm, hv'⟩ | ⟨ℓ, sn, hsn, hv'⟩⟩
    · exact hloc_an_syB v' (Or.inl ⟨x, hx'⟩) s₀ τ₀ hv'
    · exact hloc_an_syB v' (Or.inr ⟨u, hu'⟩) s₀ τ₀ hv'
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbm with h0 | ⟨_, _, _, hno⟩ | ⟨ℓ_b, C_in, hm₀, heq⟩ | ⟨_, _, _, hno⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ, v', h0, hv'⟩⟩))
      · cases hno
      · injection heq with rfl rfl; exact (hsb_plug C_in s₀ τ₀ hv').imp id fun h => Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ_b, C_in.plug v_old, hm₀, h⟩⟩))
      · cases hno
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hsn with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ | ⟨ℓ_s, C_in, hm₀, heq⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ, sn, h0, hv'⟩⟩))
      · cases hno
      · cases hno
      · injection heq with rfl rfl; exact (hsb_plug C_in s₀ τ₀ hv').imp id fun h => Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ_s, C_in.plug v_old, hm₀, h⟩⟩))
  refine ⟨fun s₀ τ₀ hs => (h1 s₀ τ₀ hs).elim (fun hw => Or.inl (hw_sy s₀ τ₀ hw)) fun h0 => Or.inr ⟨hn_sy s₀ τ₀ h0, h0⟩,
    fun s₀ τ₀ hs => (h2 s₀ τ₀ hs).elim (fun hw => Or.inl (hw_syB s₀ τ₀ hw)) fun h0 => Or.inr ⟨hn_syB s₀ τ₀ h0, h0⟩,
    fun s₀ τ₀ hs hm => (h1 s₀ τ₀ hs).elim id fun h0 => absurd hm (hn_sy s₀ τ₀ h0),
    fun s₀ τ₀ hs hm => (h2 s₀ τ₀ hs).elim id fun h0 => absurd hm (hn_syB s₀ τ₀ h0), ?_, ?_⟩
  · intro ℓ ty_b hr
    have hloc_an : ∀ v', (∃ x, Ω'.getLocal? x = some (.live v')) ∨ (∃ u, Ω'.getAnon? u = some v') → symValContainsBorrowShrTy ℓ ty_b v' → _ := fun v' hva hs => by
      cases t with
      | absHole aid idx C =>
        have ⟨hl, ha⟩ : Ω'.locals = Ω.locals ∧ Ω'.anons = Ω.anons := by
          rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
            ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
        rcases hva with ⟨x, hx⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨x, v', by simpa [SymState.getLocal?, hl] using hx, hs⟩
        · exact Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?, ha] using hu, hs⟩)
      | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · by_cases hxy : x = x₂
            · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
              exact Or.inl ⟨x, v₀, hx, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩
            · exact Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hs⟩
          · exact Or.inr (Or.inl ⟨u, v', hu', hs⟩)
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · exact Or.inl ⟨x, v', hx', hs⟩
          · by_cases huv : u = u₂
            · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
              exact Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩)
            · exact Or.inr (Or.inl ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hs⟩)
    rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩ | ⟨A', hA', hbs | ⟨ℓ', v', hsn, hs⟩ | ⟨ℓ', v', hbm, hs⟩⟩
    · exact hloc_an v' (Or.inl ⟨x, hx'⟩) hs
    · exact hloc_an v' (Or.inr ⟨u, hu'⟩) hs
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbs with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ <;> try cases hno
      exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inl h0⟩)
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hsn with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ | ⟨ℓ_s, C_in, hm₀, heq⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inl ⟨ℓ', v', h0, hs⟩)⟩)
      · cases hno
      · cases hno
      · injection heq with rfl rfl; exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inl ⟨ℓ_s, C_in.plug v_old, hm₀, ((hpl C_in).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩)⟩)
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbm with h0 | ⟨_, _, _, hno⟩ | ⟨ℓ_b, C_in, hm₀, heq⟩ | ⟨_, _, _, hno⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inr ⟨ℓ', v', h0, hs⟩)⟩)
      · cases hno
      · injection heq with rfl rfl; exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inr ⟨ℓ_b, C_in.plug v_old, hm₀, ((hpl C_in).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩)⟩)
      · cases hno
  · intro ℓ ty_b hr; cases t with
    | absHole aid idx C =>
      have ⟨hl, ha⟩ : Ω'.locals = Ω.locals ∧ Ω'.anons = Ω.anons := by
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
      rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
      · exact Or.inl ⟨x, v', by simpa [SymState.getLocal?, hl] using hx', hs⟩
      · exact Or.inr ⟨u, v', by simpa [SymState.getAnon?, ha] using hu', hs⟩
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact Or.inl ⟨x, v₀, hx, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.2 ℓ ty_b).mp hs⟩
          · exact Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hs⟩
        · exact Or.inr ⟨u, v', hu', hs⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · exact Or.inl ⟨x, v', hx', hs⟩
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact Or.inr ⟨u, v₀, hu, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.2 ℓ ty_b).mp hs⟩
          · exact Or.inr ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hs⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Generalization of `replaceWithVal?_containsSymB_back` allowing `t.insideLoanShr = true`. -/
theorem replaceWithVal?_containsSymB_back_any {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s) (hw_syB : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (_hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    ∀ s, Ω'.containsSymB s → s ∈ σs ∨ (s ∉ σs ∧ Ω.containsSymB s) := by
  intro Ω' s hc
  have hw_b : ∀ s₀, w.containsSymB s₀ = true → s₀ ∈ σs := fun s₀ hs₀ => by
    suffices hx : ∀ v : SymVal, v.containsSymB s₀ = true → ∃ τ₀, symValContainsSymBTy s₀ τ₀ v by
      obtain ⟨τ₀, hτ⟩ := hx w hs₀; exact hw_syB s₀ τ₀ hτ
    intro v; induction v using SymVal.ind with
    | symB _ τ => intro h; simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; exact ⟨τ, .symB⟩
    | box _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .box ht⟩
    | borrowMut _ _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .borrowMut ht⟩
    | loanShr _ _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .loanShr ht⟩
    | tuple fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .tuple hf ht⟩
    | variant _ _ _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .variant hf ht⟩
    | array _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .array hf ht⟩
    | slice _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .slice hf ht⟩
    | _ => intro h; simp [SymVal.containsSymB] at h
  have hcb_plug : ∀ (C : SymValCtx) v s, (C.plug v).containsSymB s = true → v.containsSymB s = true ∨ (C.plug v_old).containsSymB s = true := fun C v s h => by
    induction C with
    | hole => exact Or.inl h
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      exact (ih (by simpa [SymValCtx.plug, SymVal.containsSymB] using h)).imp id fun h' => by simpa [SymValCtx.plug, SymVal.containsSymB] using h'
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      obtain ⟨f, hf, hcf⟩ := h; rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨f, Or.inl h1, hcf⟩
      · exact (ih hcf).imp id fun h' => ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact Or.inr ⟨f, Or.inr (Or.inr h2), hcf⟩
  have hn_σ : Ω.containsSymB s → s ∉ σs := fun h hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (os_symStateContainsSymB_mem_allSyms h))
  have hstep_abs : ∀ (A₁ : RegionAbs) (ha' : (A₁.entries.flatMap fun e => if pred e then rep e else [e]).any (fun e => e.containsSymB s) = true)
      (hback_e : ∀ e' ∈ A₁.entries, (∃ A₀ ∈ Ω.abs, e' ∈ A₀.entries) ∨
        (∃ aid idx ℓ C_in A₀, A₀ ∈ Ω.abs ∧
          ((t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w)) ∨
           (t = .absHole aid idx (.loanShr ℓ C_in) ∧ A₀.entries[idx]? = some (.loanShr ℓ (C_in.plug v_old)) ∧ e' = .loanShr ℓ (C_in.plug w))))),
      s ∈ σs ∨ Ω.containsSymB s := fun A₁ ha' hback_e => by
    obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha'; obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'
    cases hp : pred e₀ with
    | true => simp [hp] at hm; exact Or.inl (hrep_b e₀ s hp e' hm hc')
    | false =>
      simp [hp] at hm; subst hm
      rcases hback_e e' he₀ with ⟨A₀, hA₀, hm₀⟩ | ⟨aid, idx, ℓ, C_in, A₀, hA₀, ⟨_, he₀_idx, rfl⟩ | ⟨_, he₀_idx, rfl⟩⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e', hm₀, hc'⟩⟩))
      · simp only [AbsProjEntry.containsSymB] at hc'
        rcases hcb_plug C_in w s hc' with hw | h0; exact Or.inl (hw_b s hw)
        exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀_idx, by simpa [AbsProjEntry.containsSymB] using h0⟩⟩))
      · simp only [AbsProjEntry.containsSymB] at hc'
        rcases hcb_plug C_in w s hc' with hw | h0; exact Or.inl (hw_b s hw)
        exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀_idx, by simpa [AbsProjEntry.containsSymB] using h0⟩⟩))
  have hstep_b : Ω'.containsSymB s → s ∈ σs ∨ Ω.containsSymB s := fun h => by
    cases t with
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · by_cases hxy : x = x₂
          · subst hxy; rw [show Ω'.getLocal? x = (Ω.setLocal x (.live (C₂.plug w))).getLocal? x from rfl, SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact (hcb_plug C₂ w s hv').imp (hw_b s) fun h0 => Or.inl ⟨x, v₀, hx, hrt ▸ h0⟩
          · exact Or.inr (Or.inl ⟨x, v', by rw [show Ω'.getLocal? x = (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x from rfl, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] at hx'; exact hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          rw [SymHole.write?_abs_eq hupd] at hA₁
          exact hstep_abs A₁ ha' fun e' he' => Or.inl ⟨A₁, hA₁, he'⟩
      · rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · by_cases huv : u = u₂
          · subst huv; rw [show Ω'.getAnon? u = (Ω.setAnon u (C₂.plug w)).getAnon? u from rfl, SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact (hcb_plug C₂ w s hv').imp (hw_b s) fun h0 => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h0⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by rw [show Ω'.getAnon? u = (Ω.setAnon u₂ (C₂.plug w)).getAnon? u from rfl, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] at hu'; exact hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          rw [SymHole.write?_abs_eq hupd] at hA₁
          exact hstep_abs A₁ ha' fun e' he' => Or.inl ⟨A₁, hA₁, he'⟩
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
        ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          refine hstep_abs A₁ ha' fun e' he' => ?_
          rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
            rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'; rcases he' with (hl | rfl) | hr
            · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
            · exact Or.inr ⟨aid, idx, ℓ, C_in, A₀, List.mem_of_find?_eq_some hfa, Or.inl ⟨rfl, he₀, rfl⟩⟩
            · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
          · exact Or.inl ⟨A₁, hpΩ.symm.subset (.tail _ hrem), he'⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          refine hstep_abs A₁ ha' fun e' he' => ?_
          rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀
            rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'; rcases he' with (hl | rfl) | hr
            · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
            · exact Or.inr ⟨aid, idx, ℓ, C_in, A₀, List.mem_of_find?_eq_some hfa, Or.inr ⟨rfl, he₀, rfl⟩⟩
            · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
          · exact Or.inl ⟨A₁, hpΩ.symm.subset (.tail _ hrem), he'⟩
  rcases hstep_b hc with hm | h0; exact Or.inl hm; exact Or.inr ⟨hn_σ h0, h0⟩

/-! ## Section 2: Nested `OwnValLoanFrac` / `AnonMutPayloads` & Slice-Agnostic Branch-3 -/

/-- Unified context-free `OwnValLoanFrac` replacement across ANY `C : SymValCtx`:
    stops at any `.loanShr ℓ_own` with `S.ownsSnapFn (L ℓ_own) = true`, traverses through
    `ownsSnap = false` `.loanShr`, and rewrites the hole `v_old ↦ w` (supporting even unsized
    `.borrowMut` pointees whenever `w` is not `.slice`). -/
theorem OwnValLoanFrac_replaceInCtx_any (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (v_old w : SymVal)
    (hw_nsl : ∀ et es, w ≠ .slice et es)
    (hhole : ∀ F_h τ_h v_sub,
      OwnValLoanFrac env L Γ Γ_symB S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F_h w τ_h v_sub) :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ s ∈ symsInCtx C, Γ'.get? s = Γ.get? s) →
      (∀ s ∈ symBsInCtx C, Γ_symB'.get? s = Γ_symB.get? s) →
      (∀ s e, s ∈ symBsInCtx C → Γ_symB.get? s = some e →
        ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s') →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_old) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug w) τ v_llbc := by
  have hlist : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
      (hC_i : ∀ F' τ' v_l',
        OwnValLoanFrac env L Γ Γ_symB S γt F' (C_i.plug v_old) τ' v_l' ⊢@{IProp GF}
          OwnValLoanFrac env L Γ' Γ_symB' S γt F' (C_i.plug w) τ' v_l')
      (hpre_s : ∀ f ∈ pre, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s)
      (hpre_b : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s)
      (hpre_ext : ∀ f ∈ pre, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e →
        ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s')
      (hpost_s : ∀ f ∈ post, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s)
      (hpost_b : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s)
      (hpost_ext : ∀ f ∈ post, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e →
        ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s')
      (F : BorShrFracMap) (k : Nat) (τs : List SymTy) (vs : List LLBCVal),
      OwnValLoanFracList env L Γ Γ_symB S γt F k (pre ++ C_i.plug v_old :: post) τs vs ⊢@{IProp GF}
        OwnValLoanFracList env L Γ' Γ_symB' S γt F k (pre ++ C_i.plug w :: post) τs vs := by
    intro pre C_i post hC_i hps hpb hpe hqs hqb hqe F k τs vs
    induction pre generalizing k τs vs with
    | nil =>
      cases τs with
      | nil => cases vs <;> (unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl)
      | cons t ts =>
        cases vs with
        | nil => unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
        | cons v vs =>
          simp only [List.nil_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k _ post t ts v vs).1.trans
            (.trans (BI.sep_mono (hC_i (F.atIdx k) t v) ?_)
              (OwnValLoanFracList_cons_iff env L Γ' Γ_symB' S γt F k _ post t ts v vs).2)
          exact (OwnValLoanFracList_congr_ctx env γt (k + 1) (fun _ _ => rfl) (fun g hg s hs => (hqs g hg s hs).symm)
            (fun g hg s hs => (hqb g hg s hs).symm)
            (fun g hg s e hs hgB => ⟨fun _ _ => rfl, fun s' hs' => (hqe g hg s e hs hgB s' hs').symm, fun _ _ => rfl⟩)
            (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
    | cons p ps ih =>
      cases τs with
      | nil => cases vs <;> (unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl)
      | cons t ts =>
        cases vs with
        | nil => unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
        | cons v vs =>
          simp only [List.cons_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k p _ t ts v vs).1.trans
            (.trans (BI.sep_mono ?_ (ih (fun g hg => hps g (.tail _ hg)) (fun g hg => hpb g (.tail _ hg))
              (fun g hg => hpe g (.tail _ hg)) (k + 1) ts vs))
              (OwnValLoanFracList_cons_iff env L Γ' Γ_symB' S γt F k p _ t ts v vs).2)
          exact (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun s hs => (hps p (.head _) s hs).symm)
            (fun s hs => (hpb p (.head _) s hs).symm)
            (fun s e hs hgB => ⟨fun _ _ => rfl, fun s' hs' => (hpe p (.head _) s e hs hgB s' hs').symm, fun _ _ => rfl⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)).1
  intro C; induction C with
  | hole => intro F τ v_llbc _ _ _; exact hhole F τ v_llbc
  | box C_i ih =>
    intro F τ v_llbc hs hb he
    suffices hrec : ∀ τ₀ v₀, OwnValLoanFrac env L Γ Γ_symB S γt F (.box (C_i.plug v_old)) τ₀ v₀ ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (.box (C_i.plug w)) τ₀ v₀ from hrec τ v_llbc
    intro τ₀ v₀; induction τ₀ generalizing v₀ with
    | pattern b p ihp =>
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).1.trans
        (.trans (ihp v₀) (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).2)
    | box iT => cases v₀ with
      | box p_heap in_v =>
        exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F _ iT p_heap in_v).1.trans
          (.trans (ih F.atInner iT in_v (by simpa [symsInCtx, collectInCtx] using hs)
            (by simpa [symBsInCtx, collectInCtx] using hb) (by simpa [symBsInCtx, collectInCtx] using he))
            (OwnValLoanFrac_box_iff env L Γ' Γ_symB' S γt F _ iT p_heap in_v).2)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | borrowMut ℓ C_i ih =>
    intro F τ v_llbc hs hb he
    suffices hrec : ∀ τ₀ v₀, OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (C_i.plug v_old)) τ₀ v₀ ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (.borrowMut ℓ (C_i.plug w)) τ₀ v₀ from hrec τ v_llbc
    intro τ₀ v₀; induction τ₀ generalizing v₀ with
    | pattern b p ihp =>
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).1.trans
        (.trans (ihp v₀) (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).2)
    | ref ρ iT kd => cases kd with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | Mut => cases huns : isUnsizedTarget env iT with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ _ ρ iT v₀ huns).1.trans ?_
          iintro ⟨%v_in, %hv, H⟩; iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ' Γ_symB' S γt F ℓ _ ρ iT v₀ huns).2
          iexists v_in; isplitr; · { ipureintro; exact hv }
          iapply (ih F.atInner iT v_in (by simpa [symsInCtx, collectInCtx] using hs)
            (by simpa [symBsInCtx, collectInCtx] using hb) (by simpa [symBsInCtx, collectInCtx] using he)); iexact H
        | true => cases hsem : env.resolveSem? iT with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [huns, hsem]; exact .rfl
          | some I =>
            have hunsz : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ _ ρ iT v₀ hsem hunsz).1.trans ?_
            iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩
            iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ' Γ_symB' S γt F ℓ _ ρ iT v₀ hsem hunsz).2
            iexists ℓ_w, p', v_in; isplitr; · { ipureintro; exact hv }; isplitr; · iexact Ha
            isplitl [Hdisj]
            · icases Hdisj with (%hl | Hrest); · ileft; ipureintro; exact hl
              · iright; icases Hrest with ⟨%p_th, %N, %am, %id, %off, #Ht, #Hp, %⟨m1, m2, m3, m4, m5⟩⟩
                iexists p_th, N, am, id, off
                isplitr; · { iexact Ht }
                isplitr; · { iexact Hp }
                ipureintro; refine ⟨m1, m2, m3, ?_, m5⟩
                cases C_i with
                | hole => rw [SymValCtx.plug]; cases w <;> (try exact absurd rfl (hw_nsl _ _)) <;> trivial
                | slice _ _ _ _ => simp [SymValCtx.plug] at m4 ⊢; exact m4
                | _ => simp [SymValCtx.plug]
            isplitl [Hpl]; · iexact Hpl
            iapply (ih F.atInner iT v_in (by simpa [symsInCtx, collectInCtx] using hs)
              (by simpa [symBsInCtx, collectInCtx] using hb) (by simpa [symBsInCtx, collectInCtx] using he)); iexact Hrec
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | loanShr ℓ C_i ih =>
    intro F τ v_llbc hs hb he
    have h1 := fun v' => ih F.atInner τ v' (by simpa [symsInCtx, collectInCtx] using hs)
      (by simpa [symBsInCtx, collectInCtx] using hb) (by simpa [symBsInCtx, collectInCtx] using he)
    simp only [SymValCtx.plug]; cases hp : S.get? (L ℓ) with
    | none =>
      refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ _ τ v_llbc hp).1.trans ?_
      iintro ⟨%u_sn, %hv, H⟩; iapply (OwnValLoanFrac_loanShr_unfolded_iff env L Γ' Γ_symB' S γt F ℓ _ τ v_llbc hp).2
      iexists u_sn; isplitr; · { ipureintro; exact hv }; iapply (h1 u_sn); iexact H
    | some pin₀ => cases hos : pin₀.ownsSnap with
      | true => exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ _ τ v_llbc hp hos).1.trans (OwnValLoanFrac_loanShr_pinned_iff env L Γ' Γ_symB' S γt F ℓ _ τ v_llbc hp hos).2
      | false =>
        refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ _ τ v_llbc hp hos).1.trans ?_
        iintro ⟨%hv, H⟩; iapply (OwnValLoanFrac_loanShr_compound_iff env L Γ' Γ_symB' S γt F ℓ _ τ v_llbc hp hos).2
        isplitr; · { ipureintro; exact hv }; iapply (h1 pin₀.valLlbc); iexact H
  | tuple pre C_i post ih =>
    intro F τ v_llbc hs hb he
    have hp_s : ∀ f ∈ pre, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩)
    have hq_s : ∀ f ∈ post, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩))
    have hp_b : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_b : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have hp_e : ∀ f ∈ pre, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_e : ∀ f ∈ post, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have ih' : ∀ F' τ' v_l', OwnValLoanFrac env L Γ Γ_symB S γt F' (C_i.plug v_old) τ' v_l' ⊢@{IProp GF} OwnValLoanFrac env L Γ' Γ_symB' S γt F' (C_i.plug w) τ' v_l' :=
      fun F' τ' v_l' => ih F' τ' v_l' (fun s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
        (fun s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))) (fun s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
    suffices hrec : ∀ τ₀ v₀, OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple (pre ++ C_i.plug v_old :: post)) τ₀ v₀ ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (.tuple (pre ++ C_i.plug w :: post)) τ₀ v₀ from hrec τ v_llbc
    intro τ₀ v₀; induction τ₀ generalizing v₀ with
    | pattern b p ihp =>
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).1.trans
        (.trans (ihp v₀) (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).2)
    | tuple τs => cases v₀ with
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F _ τs vs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hl⟩
        iapply (OwnValLoanFrac_tuple_iff env L Γ' Γ_symB' S γt F _ τs vs).2; isplitr; · { ipureintro; simpa using ⟨hl1, hl2⟩ }
        iapply (hlist pre C_i post ih' hp_s hp_b hp_e hq_s hqb hqe F 0 τs vs); iexact Hl
    | adt id rs ts cs trs => cases v₀ with
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | tuple vs => cases hft : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [hft]; exact .rfl
        | some fTys =>
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F _ id rs ts cs trs vs hft).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hl⟩
          iapply (OwnValLoanFrac_struct_iff env L Γ' Γ_symB' S γt F _ id rs ts cs trs vs hft).2; isplitr; · { ipureintro; simpa using ⟨hl1, hl2⟩ }
          iapply (hlist pre C_i post ih' hp_s hp_b hp_e hq_s hqb hqe F 0 fTys vs); iexact Hl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | variant tyId vid disc pre C_i post ih =>
    intro F τ v_llbc hs hb he
    have hp_s : ∀ f ∈ pre, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩)
    have hq_s : ∀ f ∈ post, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩))
    have hp_b : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_b : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have hp_e : ∀ f ∈ pre, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_e : ∀ f ∈ post, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have ih' : ∀ F' τ' v_l', OwnValLoanFrac env L Γ Γ_symB S γt F' (C_i.plug v_old) τ' v_l' ⊢@{IProp GF} OwnValLoanFrac env L Γ' Γ_symB' S γt F' (C_i.plug w) τ' v_l' :=
      fun F' τ' v_l' => ih F' τ' v_l' (fun s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
        (fun s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))) (fun s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
    suffices hrec : ∀ τ₀ v₀, OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tyId vid disc (pre ++ C_i.plug v_old :: post)) τ₀ v₀ ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (.variant tyId vid disc (pre ++ C_i.plug w :: post)) τ₀ v₀ from hrec τ v_llbc
    intro τ₀ v₀; induction τ₀ generalizing v₀ with
    | pattern b p ihp =>
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).1.trans
        (.trans (ihp v₀) (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).2)
    | adt id rs ts cs trs => cases v₀ with
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | variant d' vs =>
        by_cases hc : tyId = id ∧ disc = d'
        · rcases hc with ⟨rfl, rfl⟩; cases hvn : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [hvn]; exact .rfl
          | some vTys =>
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc _ rs ts cs trs vs hvn).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hl⟩
            iapply (OwnValLoanFrac_variant_iff env L Γ' Γ_symB' S γt F tyId vid disc _ rs ts cs trs vs hvn).2; isplitr; · { ipureintro; simpa using ⟨hl1, hl2⟩ }
            iapply (hlist pre C_i post ih' hp_s hp_b hp_e hq_s hqb hqe F 0 vTys vs); iexact Hl
        · have hf0 : (tyId == id && disc == d') = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; by_cases h1 : tyId = id; right; exact fun h2 => hc ⟨h1, h2⟩; left; exact h1
          unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [hf0]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | array et pre C_i post ih =>
    intro F τ v_llbc hs hb he
    have hp_s : ∀ f ∈ pre, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩)
    have hq_s : ∀ f ∈ post, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩))
    have hp_b : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_b : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have hp_e : ∀ f ∈ pre, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_e : ∀ f ∈ post, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have ih' : ∀ F' τ' v_l', OwnValLoanFrac env L Γ Γ_symB S γt F' (C_i.plug v_old) τ' v_l' ⊢@{IProp GF} OwnValLoanFrac env L Γ' Γ_symB' S γt F' (C_i.plug w) τ' v_l' :=
      fun F' τ' v_l' => ih F' τ' v_l' (fun s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
        (fun s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))) (fun s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
    suffices hrec : ∀ τ₀ v₀, OwnValLoanFrac env L Γ Γ_symB S γt F (.array et (pre ++ C_i.plug v_old :: post)) τ₀ v₀ ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (.array et (pre ++ C_i.plug w :: post)) τ₀ v₀ from hrec τ v_llbc
    intro τ₀ v₀; induction τ₀ generalizing v₀ with
    | pattern b p ihp =>
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).1.trans
        (.trans (ihp v₀) (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).2)
    | array el len => cases v₀ with
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et el _ len vs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hl⟩
        iapply (OwnValLoanFrac_array_iff env L Γ' Γ_symB' S γt F et el _ len vs).2; isplitr; · { ipureintro; simpa using ⟨hl1, hl2⟩ }
        rw [hl2]; iapply (hlist pre C_i post ih' hp_s hp_b hp_e hq_s hqb hqe F 0 _ vs); iexact Hl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | slice et pre C_i post ih =>
    intro F τ v_llbc hs hb he
    have hp_s : ∀ f ∈ pre, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩)
    have hq_s : ∀ f ∈ post, ∀ s, f.containsSym s = true → Γ'.get? s = Γ.get? s := fun f hf s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr h⟩))
    have hp_b : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_b : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun f hf s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have hp_e : ∀ f ∈ pre, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩)
    have hq_e : ∀ f ∈ post, ∀ s e, f.containsSymB s = true → Γ_symB.get? s = some e → ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s' := fun f hf s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr h⟩))
    have ih' : ∀ F' τ' v_l', OwnValLoanFrac env L Γ Γ_symB S γt F' (C_i.plug v_old) τ' v_l' ⊢@{IProp GF} OwnValLoanFrac env L Γ' Γ_symB' S γt F' (C_i.plug w) τ' v_l' :=
      fun F' τ' v_l' => ih F' τ' v_l' (fun s h => hs s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
        (fun s h => hb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))) (fun s e h => he s e (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h)))
    suffices hrec : ∀ τ₀ v₀, OwnValLoanFrac env L Γ Γ_symB S γt F (.slice et (pre ++ C_i.plug v_old :: post)) τ₀ v₀ ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt F (.slice et (pre ++ C_i.plug w :: post)) τ₀ v₀ from hrec τ v_llbc
    intro τ₀ v₀; induction τ₀ generalizing v₀ with
    | pattern b p ihp =>
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).1.trans
        (.trans (ihp v₀) (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F _ b p v₀ (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)).2)
    | slice el => cases v₀ with
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et el _ vs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hl⟩
        iapply (OwnValLoanFrac_slice_iff env L Γ' Γ_symB' S γt F et el _ vs).2; isplitr; · { ipureintro; simpa using ⟨hl1, hl2⟩ }
        rw [hl2]; iapply (hlist pre C_i post ih' hp_s hp_b hp_e hq_s hqb hqe F 0 _ vs); iexact Hl
    | array el len => cases v₀ with
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et el _ len vs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hl⟩
        iapply (OwnValLoanFrac_slice_at_array_iff env L Γ' Γ_symB' S γt F et el _ len vs).2; isplitr; · { ipureintro; simpa using ⟨hl1, hl2⟩ }
        rw [hl2]; iapply (hlist pre C_i post ih' hp_s hp_b hp_e hq_s hqb hqe F 0 _ vs); iexact Hl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Contextual `EvalSymVal` preservation across `v_old ↦ w` in ANY `C : SymValCtx` (`insideLoanShr` agnostic). -/
theorem evalSymVal_replaceInCtx_pres_inShr {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv ctx} {σs : List SymId} {v_old w : SymVal}
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, env'.vals σ τ₀ = env_exec.vals σ τ₀)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals w τ_sub a_sub)
    (h_hole_old : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals w τ_sub a_sub) :
    ∀ (C : SymValCtx), (∀ s ∈ symsInCtx C, s ∉ σs) → ∀ (τ : SymTy) (a : ctx.carrier τ),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (C.plug v_old) τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (C.plug w) τ a := by
  have hsib : ∀ (xs : List SymVal), (∀ f ∈ xs, ∀ s, f.containsSym s = true → s ∉ σs) →
      ∀ f ∈ xs, ∀ s, f.containsSym s = true → ∀ τ₀, env'.vals s τ₀ = env_exec.vals s τ₀ :=
    fun _ hxs f hf s hs τ₀ => henv_pres s (hxs f hf s hs) τ₀
  have hlist : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (el : SymTy) (as' : List (ctx.carrier el)),
      (∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (C_i.plug v_old) τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (C_i.plug w) τ_sub a_sub) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω env_exec.vals (pre ++ C_i.plug v_old :: post) el as' →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω' env'.vals (pre ++ C_i.plug w :: post) el as' := by
    intro pre C_i post el as' hpre hpost hih hev; induction pre generalizing as' with
    | nil => cases hev with | cons h1 h2 =>
      exact .cons (hih _ _ h1) (evalSymValList_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h2 (hsib post hpost) hstat_vals)
    | cons p ps ih => cases hev with | cons h1 h2 =>
      exact .cons (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h1 (hsib _ hpre p (.head _)) hstat_vals)
        (ih (fun g hg => hpre g (.tail _ hg)) _ h2)
  have htup : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map ctx.carrier)),
      (∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (C_i.plug v_old) τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (C_i.plug w) τ_sub a_sub) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω env_exec.vals (pre ++ C_i.plug v_old :: post) τs tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' env'.vals (pre ++ C_i.plug w :: post) τs tup := by
    have hlen_tup : ∀ {fs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω env_exec.vals fs τs tup → fs.length = τs.length := by
      intro fs τs tup h; induction h with | nil => rfl | single _ => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    intro pre C_i post τs tup hpre hpost hih hev; induction pre generalizing τs tup with
    | nil => cases hev with
      | single h1 => exact .single (hih _ _ h1)
      | cons h1 h2 => exact .cons (hih _ _ h1) (evalSymValTuple_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h2 (hsib post hpost) hstat_vals)
    | cons p ps ih =>
      have hl := hlen_tup hev
      cases τs with
      | nil => simp at hl
      | cons t₁ ts₁ => cases ts₁ with
        | nil => simp at hl
        | cons t₂ ts₂ => cases hev with | cons h1 h2 =>
          exact .cons (evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new h1 (hsib _ hpre p (.head _)) hstat_vals)
            (ih _ _ (fun g hg => hpre g (.tail _ hg)) h2)
  intro C hC τ a hev
  induction C generalizing τ a with
    | hole => exact h_hole_old τ a hev
    | box C_i ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals ((SymValCtx.box C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals ((SymValCtx.box C_i).plug w) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | box _ => intro a₀ h; cases h with | box hi => exact .box (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
      | _ => intro a₀ h; cases h
    | borrowMut ℓ C_i ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals ((SymValCtx.borrowMut ℓ C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals ((SymValCtx.borrowMut ℓ C_i).plug w) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | ref _ _ kd => intro a₀ h; cases kd with | Shared => cases h | Mut => cases h with | borrowMut hi => exact .borrowMut (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
      | _ => intro a₀ h; cases h
    | loanShr ℓ C_i ih =>
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals ((SymValCtx.loanShr ℓ C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals ((SymValCtx.loanShr ℓ C_i).plug w) τ₀ a₀ from hs τ a hev
      intro τ₀ a₀ h; induction h with
      | loanShr hi => exact .loanShr (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
      | pattern _ he ihp => exact .pattern ihp he
      | _ => contradiction
    | tuple pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.tuple (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.tuple (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | tuple τs => intro a₀ h; cases h with | tuple ht he ha => exact .tuple (htup pre C_i post τs _ hpre hpost (ih hC') ht) he ha
      | adt _ _ _ _ _ => intro a₀ h; cases h with | structAdt hf ht hp => exact .structAdt hf (htup pre C_i post _ _ hpre hpost (ih hC') ht) hp
      | _ => intro a₀ h; cases h
    | variant tyId vid disc pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.variant tyId vid disc (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.variant tyId vid disc (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | adt _ _ _ _ _ => intro a₀ h; cases h with | enumAdt hf ht hp => exact .enumAdt hf (htup pre C_i post _ _ hpre hpost (ih hC') ht) hp
      | _ => intro a₀ h; cases h
    | array et pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.array et (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.array et (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | array el len => intro a₀ h; cases h with | array ht hl he => exact .array ht (by simpa using hl) (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | slice el => intro a₀ h; cases h with | arrayAsSlice ht he => exact .arrayAsSlice ht (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | _ => intro a₀ h; cases h
    | slice et pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.slice et (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.slice et (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | slice el => intro a₀ h; cases h with | slice ht he => exact .slice ht (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | array el len => intro a₀ h; cases h with | sliceAsArray ht hl he => exact .sliceAsArray ht (by simpa using hl) (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | _ => intro a₀ h; cases h

/-- Generalization of `AnonBranch3WandTransport` dropping `C_in.insideLoanShr = false`. -/
noncomputable def AnonBranch3WandTransportAny {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) (v_old w : SymVal) : Prop :=
  ∀ (ℓ : LLBC.Loan) (C_in : SymValCtx) (τ_in : SymTy) (v_l : LLBCVal) (a_in : sc.ctx.carrier τ_in),
    (∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms) →
    (∀ s τ₀, (v_old = .sym s τ₀ ∨ v_old = .symB s τ₀) → s ∉ symsInCtx C_in ∧ s ∉ symBsInCtx C_in) →
    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (C_in.plug v_old) τ_in a_in →
    (∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a) →
    isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
    (∀ τ_sub, symValCtxHoleTy? sc.env.krate C_in τ_in = some τ_sub →
      ∀ σ τ_old, v_old = .sym σ τ_old →
        (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true ∧
        sc.env.resolve? τ_sub = sc.env.resolve? τ_old) →
    (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
        (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
        (vals_symB' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug v_old).containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug v_old) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug v_old) → Γ_symB'.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env_exec.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
       vals_symB'.StatTypeUniq⌝ -∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w (C_in.plug v_old) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w (C_in.plug v_old) τ_in) ⊢@{IProp GF}
    (∀ (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc)
        (Γ_symB'' : SymBValEnv) (S'' : ShrLoanPin T GF Eff pc)
        (vals_symB'' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug w).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug w) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug w) → Γ_symB''.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' vals_symB'' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env'.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB'' e₀.valSym τ_b a_b) ∧
       vals_symB''.StatTypeUniq⌝ -∗
      OwnValLoanFrac sc.env L'' Γ'' Γ_symB'' S'' γt F_w (C_in.plug w) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L'' Γ_symB'' S'' γt F_w (C_in.plug w) τ_in)

/-- Transport `AnonValMutPayloads` across `v_old ↦ w` inside ANY `C : SymValCtx` (`insideLoanShr` agnostic). -/
theorem anonValMutPayloads_replaceInCtx_any {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (placePin : BackSlotKey → List MrPlace)
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, env'.vals σ τ₀ = env_exec.vals σ τ₀)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hsr_loan : ∀ ℓ ∈ Ω.allLoans, ∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    {v_old w : SymVal}
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub)
    (h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub)
    (hbr3 : AnonBranch3WandTransportAny sc L γt slotRes slotRes' U Ω env_exec env' v_old w) :
    ∀ (C : SymValCtx),
      (∀ s ∈ symsInCtx C, s ∈ Ω.allSyms) →
      (∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans) →
      (∀ s τ₀, (v_old = .sym s τ₀ ∨ v_old = .symB s τ₀) → s ∉ symsInCtx C ∧ s ∉ symBsInCtx C) →
      ∀ (τ : SymTy) (v_llbc : LLBCVal),
        (∀ τ_sub, symValCtxHoleTy? sc.env.krate C τ = some τ_sub →
          ∀ σ τ_old, v_old = .sym σ τ_old → τ_sub.eqUpToErasedRegions τ_old = true) →
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (C.plug v_old) τ v_llbc ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin (C.plug w) τ v_llbc := by
  have hsib : ∀ (vs : List SymVal),
      (∀ f ∈ vs, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms) →
      (∀ f ∈ vs, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
      ∀ (f : SymVal), f ∈ vs → ∀ τ' v_l,
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin f τ' v_l ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin f τ' v_l := by
    intro vs hvs_s hvs_l f hf τ' v_l
    exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig τ' v_l
      (fun _ _ => rfl) (fun ℓ τ a hl => hsr_loan ℓ (hvs_l f hf ℓ hl) τ a)
      (fun u τ_in a_in hus _ _ hev => evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new hev
        (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hvs_s f hf s (hus s hs)))) τ₀) hstat_vals)
      (fun s τ₀ hs => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hvs_s f hf s hs))) τ₀)
      (fun σ₀ τ_b a_b hb heq => (henv_pres σ₀ (fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp
        (hvs_s f hf σ₀ (val_containsSym_of_containsSymB f (os_containsSymB_of_symValContains hb))))) τ_b).symm.trans heq)
      (fun ℓ_p w_p τ_p _ _ => by rw [hio_eq]; exact .rfl)
  have hlist_step : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal),
      (∀ τ' v_l,
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (C_i.plug v_old) τ' v_l ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin (C_i.plug w) τ' v_l) →
      (∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms) →
      (∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms) →
      (∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
      (∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
      ∀ (τs : List SymTy) (vs_l : List LLBCVal),
        AnonValMutPayloadsList sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (pre ++ C_i.plug v_old :: post) τs vs_l ⊢@{IProp GF}
          AnonValMutPayloadsList sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin (pre ++ C_i.plug w :: post) τs vs_l := by
    intro pre C_i post hih hps hpq hpl hql τs vs_l
    induction pre generalizing τs vs_l with
    | nil =>
      cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
      | cons t ts =>
        simp only [List.nil_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        refine BI.sep_mono (hih t _) ?_
        clear hih; induction post generalizing ts vs_l with
        | nil => cases ts <;> rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def] <;> exact .rfl
        | cons q qs ihq =>
          cases ts with
          | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
          | cons t' ts' =>
            rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
            exact BI.sep_mono (hsib (q :: qs) hpq hql q (.head _) t' _)
              (ihq (fun z hz => hpq z (.tail _ hz)) (fun z hz => hql z (.tail _ hz)) ts' vs_l.tail)
    | cons p ps ihp =>
      cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
      | cons t ts =>
        simp only [List.cons_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        exact BI.sep_mono (hsib (p :: ps) hps hpl p (.head _) t _)
          (ihp (fun z hz => hps z (.tail _ hz)) (fun z hz => hpl z (.tail _ hz)) ts _)
  intro C hC_s hC_l hnot_ctx τ v_llbc h_hole_erased
  induction C generalizing τ v_llbc with
  | hole =>
    exact (AnonValMutPayloads_emp_of_noBorrowMut sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin v_old hnbm_o τ v_llbc).1.trans
      (AnonValMutPayloads_emp_of_noBorrowMut sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin w hnbm_w τ v_llbc).2
  | loanShr _ _ _ =>
    induction τ with
    | pattern b _ ihp => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ihp
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
  | box C_i ih =>
    have h1 := ih (by simpa [symsInCtx, collectInCtx] using hC_s) (by simpa [loansInCtx, collectInCtx] using hC_l)
      (by simpa [symsInCtx, symBsInCtx, collectInCtx] using hnot_ctx)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | box τ_in =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact h1 τ_in _ (fun τ_sub hs => h_hole_erased τ_sub (by simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs))
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
  | borrowMut ℓ C_in _ =>
    have hCin_s : ∀ s ∈ symsInCtx C_in, s ∉ σs := fun s hs hm =>
      hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hC_s s (by simpa [symsInCtx, collectInCtx] using hs)))
    have hℓ_in : ℓ ∈ Ω.allLoans := hC_l ℓ (by simp [loansInCtx, collectInCtx])
    have hev_ctx : ∀ τ_in (a_in : sc.ctx.carrier τ_in),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (C_in.plug v_old) τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals (C_in.plug w) τ_in a_in :=
      evalSymVal_replaceInCtx_pres_inShr hstat_eq hfind hsn henv_pres hstat_vals h_hole_new h_hole_old C_in hCin_s
    have hpins : ∀ τ_in,
        NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) (C_in.plug v_old) τ_in ⊢@{IProp GF}
          NestedInnerAddrPins krate L env'.innerOrigin placePin ℓ (fun _ => 0) (C_in.plug w) τ_in := fun τ_in => by
      unfold NestedInnerAddrPins; rw [hio_eq]
      exact (nestedInnerAddrPinsStep_replaceInCtx (krate := krate) (L := L) (io := env'.innerOrigin) (placePin := placePin) (ℓ_outer := ℓ) hnbm_o hnbm_w C_in (fun _ => 0) τ_in).2.1
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | ref _ τ_in kd => cases kd with
      | Shared => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
      | Mut =>
        rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
        cases isUnsizedTarget sc.env τ_in with
        | true =>
          simp only [↓reduceIte]; iintro ⟨%a_in, %⟨he, hb⟩, Hp⟩
          iexists a_in; isplitr; · { ipureintro; exact ⟨hev_ctx τ_in a_in he, hb⟩ }; iapply hpins τ_in; iexact Hp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hr : sc.env.resolve? τ_in with
          | some H =>
            iintro ⟨%a_in, %p_loc, %⟨he, hb⟩, #Ha, Hpl, Hp⟩
            iexists a_in, p_loc; isplitr; · { ipureintro; exact ⟨hev_ctx τ_in a_in he, hb⟩ }
            isplitr; · { iexact Ha }
            isplitl [Hpl]; · { iexact Hpl }
            iapply hpins τ_in; iexact Hp
          | none =>
            let v_l := match v_llbc with | .borrowMut _ vi => vi | _ => .unit
            iintro ⟨%a_in, %⟨he, hb⟩, Hw, Hp⟩
            iexists a_in; isplitr; · { ipureintro; exact ⟨hev_ctx τ_in a_in he, hb⟩ }
            isplitl [Hw]
            · iapply (hbr3 ℓ C_in τ_in v_l a_in
                  (by simpa [symsInCtx, collectInCtx] using hC_s)
                  (by simpa [symsInCtx, symBsInCtx, collectInCtx] using hnot_ctx)
                  he (hsr_loan ℓ hℓ_in) (by assumption) hr
                  (fun τ_sub hs => h_hole_erased τ_sub (by simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs))); iexact Hw
            · iapply hpins τ_in; iexact Hp
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
  | tuple pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | tuple τs =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact hlist_step pre C_i post (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
        h_hole_erased τ_sub (by simp [symValCtxHoleTy?, ovsStripPatternsCore, hg, hs])) hps hpq hpl hql τs _
    | adt id rs ts cs trs =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      cases hst : structFieldSymTys? krate id rs ts cs trs with | none => exact .rfl | some fTys =>
        exact hlist_step pre C_i post (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
          h_hole_erased τ_sub (by simp [symValCtxHoleTy?, ovsStripPatternsCore, hst, hg, hs])) hps hpq hpl hql fTys _
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
  | variant tyId vid disc pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | adt id rs ts cs trs =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]; cases hen : enumVariantFieldSymTys? krate id vid disc rs ts cs trs with | none => exact .rfl | some vTys =>
          exact hlist_step pre C_i post (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
            h_hole_erased τ_sub (by simp [symValCtxHoleTy?, ovsStripPatternsCore, h, hen, hg, hs])) hps hpq hpl hql vTys _
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
  | array et pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | array el _ | slice el =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact hlist_step pre C_i post (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
        h_hole_erased τ_sub (by
          have hτ' : τ' = el := by
            have hh := Option.some.inj ((List.getElem?_eq_getElem (by simp; omega : pre.length < (List.replicate (pre.length + 1 + post.length) el).length)).symm.trans (by simpa [List.length_append, List.length_cons] using hg))
            simpa using hh
          subst hτ'; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)) hps hpq hpl hql _ _
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl
  | slice et pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | array el _ | slice el =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact hlist_step pre C_i post (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
        h_hole_erased τ_sub (by
          have hτ' : τ' = el := by
            have hh := Option.some.inj ((List.getElem?_eq_getElem (by simp; omega : pre.length < (List.replicate (pre.length + 1 + post.length) el).length)).symm.trans (by simpa [List.length_append, List.length_cons] using hg))
            simpa using hh
          subst hτ'; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)) hps hpq hpl hql _ _
    | _ => rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact .rfl

/-- Whole-bag `AnonMutPayloads` transport across `replaceWithVal?` + `stepE` (`insideLoanShr` agnostic). -/
theorem anonMutPayloads_replaceTarget_any {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (placePin : BackSlotKey → List MrPlace)
    {Ω Ω₁ : SymState} {env_exec env' : SymExecEnv sc.ctx} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId} (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (huniqueSym : Ω.UniqueSym) (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hread : t.read? Ω = some v_old) (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hstat_eq : ∀ ℓ, Ω₁.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hsr_loan : ∀ ℓ ∈ Ω.allLoans, ∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub)
    (h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env'.vals w τ_sub a_sub)
    (h_anon_erased : ∀ u₂ C₂ τ_u τ_sub, t = .symHole (.anonHole u₂ C₂) → anonTy? u₂ = some τ_u →
      symValCtxHoleTy? sc.env.krate C₂ τ_u = some τ_sub →
      ∀ σ τ_old, v_old = .sym σ τ_old →
        (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true ∧
        sc.env.resolve? τ_sub = sc.env.resolve? τ_old)
    (hbr3 : AnonBranch3WandTransportAny sc L γt slotRes slotRes' U Ω env_exec env' v_old w) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω' env' anonApp? llbcAnon := by
  intro Ω'
  have hallSymB_sub : ∀ {σ₀}, σ₀ ∈ Ω.allSymBs → σ₀ ∈ Ω.allSyms := fun h =>
    os_symStateContainsSymB_mem_allSyms ((mem_allSymBs_iff_containsSymB Ω _).mp h)
  have hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, env'.vals σ τ₀ = env_exec.vals σ τ₀ := by
    intro snap ⟨ℓ, t_l, _, hr⟩ σ hs τ₀
    refine henv_pres σ (fun hm => hfresh_σs σ hm ((mem_allSyms_iff_containsSym Ω σ).mp ?_)) τ₀
    cases t_l with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at *
    | symHole h_l => cases h_l with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i sl; cases sl <;> simp at hr; rename_i v₀
        exact Or.inl ⟨x, v₀, hx, by rw [← SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) σ (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff σ snap).mpr hs]))⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v₀
        exact Or.inr (Or.inl ⟨u, v₀, hu, by rw [← SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) σ (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff σ snap).mpr hs]))⟩)
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hf : Ω.findAbs? aid <;> simp [hf] at hr; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e
      rw [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v₀, hv₀, hex⟩
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
      have hvs : v₀.containsSym σ = true := by
        rw [← SymValCtx.extract?_eq_some_iff.mp hex, mem_symsInVal_iff]
        exact mem_symsInVal_plug C (.loanShr ℓ snap) σ (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff σ snap).mpr hs]))
      cases e <;> simp [AbsProjEntry.val?] at hv₀ <;> subst hv₀ <;> simpa [AbsProjEntry.containsSym] using hvs
  have hstat_eq' : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := hstat_eq
  cases t with
  | absHole aid idx C =>
    have han_eq : Ω'.anons = Ω.anons := by
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
        ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
    exact AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig anonTy?
      (fun _ _ => rfl) (fun ℓ _ τ a => hsr_loan ℓ ‹_› τ a)
      (fun u _ _ hus _ _ hev => evalSymVal_replaceWithVal_inShr_pres hstat_eq' hfind hsn h_hole_new hev
        (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hus s hs))) τ₀) hstat_vals)
      (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp hs)) τ₀)
      (fun σ₀ hmem τ_b a_b heq => (henv_pres σ₀ (fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hallSymB_sub hmem))) τ_b).symm.trans heq)
      (fun ℓ_p w_p τ_p _ _ _ => by rw [hio_eq]; exact .rfl) han_eq anonApp? llbcAnon
  | symHole h_u =>
    rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
    · have han_eq : Ω'.anons = Ω.anons := rfl
      exact AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig anonTy?
        (fun _ _ => rfl) (fun ℓ _ τ a => hsr_loan ℓ ‹_› τ a)
        (fun u _ _ hus _ _ hev => evalSymVal_replaceWithVal_inShr_pres hstat_eq' hfind hsn h_hole_new hev
          (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hus s hs))) τ₀) hstat_vals)
        (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp hs)) τ₀)
        (fun σ₀ hmem τ_b a_b heq => (henv_pres σ₀ (fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hallSymB_sub hmem))) τ_b).symm.trans heq)
        (fun ℓ_p w_p τ_p _ _ _ => by rw [hio_eq]; exact .rfl) han_eq anonApp? llbcAnon
    · have hp_old := osf_extTreeMap_erase_cons_perm Ω.anons hu
      have hp_new := osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu
      unfold AnonMutPayloads
      have han'_eq : Ω'.anons = Ω.anons.insert u₂ (C₂.plug w) := rfl
      rw [han'_eq]
      refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp_old).1.trans (.trans ?_ (BigSepL.bigSepL_perm (PROP := IProp GF) hp_new).2)
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
      refine BI.sep_mono ?_ ?_
      · rw [← hrt]; unfold AnonMutSlot
        cases h_au : anonTy? u₂ <;> cases anonApp? u₂ <;> try exact .rfl
        rename_i τ_u _
        refine anonValMutPayloads_replaceInCtx_any sc L γt slotRes slotRes' U placePin hfresh_σs hstat_eq' hfind hsn
          henv_pres hstat_vals hio_eq hsr_loan hnbm_o hnbm_w h_hole_new h_hole_old hbr3 C₂ ?_ ?_
          (fun s τ₀ hl => uniqueSym_anonCtx_disjoint huniqueSym hu C₂ hrt.symm hl) τ_u _
          (fun τ_sub hs => h_anon_erased u₂ C₂ τ_u τ_sub rfl h_au hs)
        · intro s hs; exact (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by
            rw [← hrt, mem_symsInVal_iff]; exact mem_symsInVal_plug C₂ v_old s (.inl hs)⟩))
        · intro ℓ hl; exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by
            rw [← hrt, mem_loansInVal_iff]; exact mem_loansInVal_plug C₂ v_old ℓ (.inl hl)⟩))
      · refine BigSepL.bigSepL_mono fun {_ p} hm => ?_
        let ⟨u, v⟩ := p
        have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
        rw [Std.ExtTreeMap.getElem?_erase] at hg
        split at hg <;> cases hg; rename_i huv hget
        have hu_m := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget)
        unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
        exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig _ (llbcAnon u)
          (fun _ _ => rfl) (fun ℓ τ a hl => hsr_loan ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu_m, hl⟩))) τ a)
          (fun u' _ _ hus _ _ hev => evalSymVal_replaceWithVal_inShr_pres hstat_eq' hfind hsn h_hole_new hev
            (fun s hs τ₀ => henv_pres s (fun hm' => hfresh_σs s hm' ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu_m, hus s hs⟩)))) τ₀) hstat_vals)
          (fun s hs τ₀ => henv_pres s (fun hm' => hfresh_σs s hm' ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu_m, hs⟩)))) τ₀)
          (fun σ₀ τ_b a_b hb heq => (henv_pres σ₀ (fun hm' => hfresh_σs σ₀ hm' ((mem_allSyms_iff_containsSym Ω σ₀).mpr (Or.inr (Or.inl ⟨u, v, hu_m, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hb)⟩)))) τ_b).symm.trans heq)
          (fun _ _ _ _ _ => by rw [hio_eq]; exact .rfl)

private theorem inshr_slice_ne_array {env : HiTypeEnv T GF Eff pc} {el : SymTy} {len : Nat}
    {H₁ H₂ : HiTyRel T GF Eff pc}
    (h1 : env.resolve? (.slice el) = some H₁) (h2 : env.resolve? (.array el len) = some H₂) :
    H₁ ≠ H₂ := by
  intro heq; subst heq
  have hf := resolveSymHiTyRel?_slice_unsized h1
  dsimp only [HiTypeEnv.resolve?] at h2; rw [resolveSymHiTyRel?_array] at h2
  cases hel : resolveSymHiTyRel? env el with
  | none => rw [hel] at h2; cases h2
  | some H_el =>
    rw [hel] at h2; dsimp only at h2
    split at h2 <;> (try cases h2)
    split at h2 <;> cases h2
    simp [arrayHiTyRel, arrayHiTyRelWithSem, arraySemTyInterp, arrayResolvedTy, LayoutStrategy.isSized] at hf

private theorem inshr_anonBranch3_list_unpack {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (vals : SymValEnv sc.ctx) :
    ∀ (k : Nat) (σs : List SymId) (tys tys' : List SymTy) (fs : FieldHiList T GF Eff pc)
      (tup : rightProdType (tys.map sc.ctx.carrier)) (vs : List LLBCVal) (F : BorShrFracMap),
      σs.Nodup → σs.length = tys.length → tys'.length = tys.length → vs.length = tys.length →
      ∀ (hfs : FieldHiListResolved sc.env tys fs),
      (∀ i (h1 : i < tys'.length) (h2 : i < tys.length), sc.env.resolve? tys'[i] = sc.env.resolve? tys[i]) →
      EnvBindsRightProd vals σs tys tup →
      (∀ s τ₀, (∃ p ∈ σs.zip tys, p = (s, τ₀)) → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ vals s τ₀) →
      OwnValLoanFracList sc.env L Γ Γ_symB S γt F k ((σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty) tys' vs ⊢@{IProp GF}
        ∃ b_fs : fs.HiTy,
          ⌜FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel tys fs hfs tup b_fs⌝ ∗
          fs.ownRelList γt b_fs vs
  | k, [], [], [], .nil, _, [], F, _, _, _, _, _, _, _, _ => by
    iintro _; iexists (); isplitr; · { ipureintro; trivial }; dsimp only [FieldHiList.ownRelList]; itrivial
  | k, [σ], [ty], [ty'], .cons H .nil, a, [v], F, _, _, _, _, hfs, hres_eq, hbind, hcoh => by
    have hres_f : sc.env.resolve? ty = some H := hfs.1
    have hres_f' : sc.env.resolve? ty' = some H := (hres_eq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).trans hres_f
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
    refine (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k (.sym σ ty) [] ty' [] v []).1.trans ?_
    iintro ⟨Hhd, _⟩
    unfold OwnValLoanFrac at Hhd; rw [ownValLoanFracCore.eq_def] at Hhd; dsimp only at Hhd; rw [hres_f'] at Hhd
    icases Hhd with ⟨%b₀, %hb₀, Hown⟩
    have hrel₀ : sc.bridge.rel ty H hres_f a b₀ := by
      rcases hcoh σ ty ⟨(σ, ty), .head _, rfl⟩ with ⟨H', hr', ah', al', hb', hv', hrel'⟩ | ⟨el, len, H_arr, hres_arr, ah', _, _, rfl, hb', _⟩
      · rcases hb₀ with ⟨b₁, hg₁, rfl, rfl⟩; rcases hb' with ⟨b₂, hg₂, hH, rfl⟩
        rw [hg₁] at hg₂; cases hg₂; cases hH
        have ha : al' = a := Option.some.inj (hv'.symm.trans hbind)
        rw [← ha]; exact hrel'
      · rcases hb₀ with ⟨b₁, hg₁, rfl, rfl⟩; rcases hb' with ⟨b₂, hg₂, hH, rfl⟩
        rw [hg₁] at hg₂; cases hg₂
        exact absurd hH (inshr_slice_ne_array hres_f hres_arr)
    iexists (b₀, ()); isplitr; · { ipureintro; exact hrel₀ }
    dsimp only [FieldHiList.ownRelList]; isplitl [Hown]; · iexact Hown; itrivial
  | k, σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, ty₁' :: ty₂' :: tys', .cons H₁ (.cons H₂ rest), (a₁, a_tl), v₁ :: v₂ :: vs, F,
      hnd, h1, h2, h3, hfs, hres_eq, hbind, hcoh => by
    rw [List.nodup_cons] at hnd; simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3
    have hres_f₁ : sc.env.resolve? ty₁ = some H₁ := hfs.1
    have hres_f₁' : sc.env.resolve? ty₁' = some H₁ := (hres_eq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).trans hres_f₁
    simp only [List.zip_cons_cons, List.map_cons]
    refine (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k (.sym σ₁ ty₁) _ ty₁' (ty₂' :: tys') v₁ (v₂ :: vs)).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    unfold OwnValLoanFrac at Hhd; rw [ownValLoanFracCore.eq_def] at Hhd; dsimp only at Hhd; rw [hres_f₁'] at Hhd
    icases Hhd with ⟨%b₁, %hb₁, Hown₁⟩
    have hrel₁ : sc.bridge.rel ty₁ H₁ hres_f₁ a₁ b₁ := by
      rcases hcoh σ₁ ty₁ ⟨(σ₁, ty₁), .head _, rfl⟩ with ⟨H', hr', ah', al', hb', hv', hrel'⟩ | ⟨el, len, H_arr, hres_arr, ah', _, _, rfl, hb', _⟩
      · rcases hb₁ with ⟨bx, hg₁, rfl, rfl⟩; rcases hb' with ⟨by_, hg₂, hH, rfl⟩
        rw [hg₁] at hg₂; cases hg₂; cases hH
        have ha : al' = a₁ := Option.some.inj (hv'.symm.trans hbind.1)
        rw [← ha]; exact hrel'
      · rcases hb₁ with ⟨bx, hg₁, rfl, rfl⟩; rcases hb' with ⟨by_, hg₂, hH, rfl⟩
        rw [hg₁] at hg₂; cases hg₂
        exact absurd hH (inshr_slice_ne_array hres_f₁ hres_arr)
    icases (inshr_anonBranch3_list_unpack sc L S γt Γ Γ_symB vals (k + 1) (σ₂ :: σs) (ty₂ :: tys) (ty₂' :: tys') (.cons H₂ rest) a_tl (v₂ :: vs) F
      hnd.2 h1 h2 h3 hfs.2 (fun i ha hb => hres_eq (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)) hbind.2
      (fun s τ₀ ⟨p, hp, hpe⟩ => hcoh s τ₀ ⟨p, .tail _ hp, hpe⟩)) $$ Htl with ⟨%b_tl, %hrel_tl, Hown_tl⟩
    iexists (b₁, b_tl); isplitr; · { ipureintro; exact ⟨hrel₁, hrel_tl⟩ }
    dsimp only [FieldHiList.ownRelList]; iframe Hown₁ Hown_tl
  | _, _, _, _, _, _, _, _, _, h1, h2, h3, hfs, _, _, _ => by
    exfalso
    cases ‹List SymId› <;> cases ‹List SymTy› <;> cases ‹List SymTy› <;> cases ‹FieldHiList T GF Eff pc› <;> cases ‹List LLBCVal› <;>
      simp [FieldHiListResolved] at h1 h2 h3 hfs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_containsSymTy_plug_of_hole {v : SymVal} {s : SymId} {τ₀ : SymTy} :
    ∀ C : SymValCtx, symValContainsSymTy s τ₀ v → symValContainsSymTy s τ₀ (C.plug v)
  | .hole, h => h
  | .box C, h => .box (inshr_containsSymTy_plug_of_hole C h)
  | .borrowMut _ C, h => .borrowMut (inshr_containsSymTy_plug_of_hole C h)
  | .loanShr _ C, h => .loanShr (inshr_containsSymTy_plug_of_hole C h)
  | .tuple _ C _, h => .tuple (by simp) (inshr_containsSymTy_plug_of_hole C h)
  | .variant _ _ _ _ C _, h => .variant (by simp) (inshr_containsSymTy_plug_of_hole C h)
  | .array _ _ C _, h => .array (by simp) (inshr_containsSymTy_plug_of_hole C h)
  | .slice _ _ C _, h => .slice (by simp) (inshr_containsSymTy_plug_of_hole C h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_containsSymTy_plug_cases {v : SymVal} {s : SymId} {τ₀ : SymTy} :
    ∀ C : SymValCtx, symValContainsSymTy s τ₀ (C.plug v) →
      symValContainsSymTy s τ₀ v ∨ (s ∈ symsInCtx C ∧ ∀ w', symValContainsSymTy s τ₀ (C.plug w'))
  | .hole, h => Or.inl h
  | .box C, .box h => (inshr_containsSymTy_plug_cases C h).imp id fun ⟨hm, hw⟩ =>
    ⟨by simpa [symsInCtx, collectInCtx] using hm, fun w' => .box (hw w')⟩
  | .borrowMut _ C, .borrowMut h => (inshr_containsSymTy_plug_cases C h).imp id fun ⟨hm, hw⟩ =>
    ⟨by simpa [symsInCtx, collectInCtx] using hm, fun w' => .borrowMut (hw w')⟩
  | .loanShr _ C, .loanShr h => (inshr_containsSymTy_plug_cases C h).imp id fun ⟨hm, hw⟩ =>
    ⟨by simpa [symsInCtx, collectInCtx] using hm, fun w' => .loanShr (hw w')⟩
  | .tuple pre C post, .tuple hf hc => by
    have hcs : ∀ {u}, symValContainsSymTy s τ₀ u → u.containsSym s = true := fun h => by
      induction h with
      | sym => simp [SymVal.containsSym]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
      | tuple h _ ih | variant h _ ih | array h _ ih | slice h _ ih => simp [SymVal.containsSym]; exact ⟨_, h, ih⟩
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s _).mpr (hcs hc)⟩,
        fun w' => .tuple (by simp [h1]) hc⟩
    · exact (inshr_containsSymTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .tuple (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s _).mpr (hcs hc)⟩),
        fun w' => .tuple (by simp [h2]) hc⟩
  | .variant _ _ _ pre C post, .variant hf hc => by
    have hcs : ∀ {u}, symValContainsSymTy s τ₀ u → u.containsSym s = true := fun h => by
      induction h with
      | sym => simp [SymVal.containsSym]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
      | tuple h _ ih | variant h _ ih | array h _ ih | slice h _ ih => simp [SymVal.containsSym]; exact ⟨_, h, ih⟩
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s _).mpr (hcs hc)⟩,
        fun w' => .variant (by simp [h1]) hc⟩
    · exact (inshr_containsSymTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .variant (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s _).mpr (hcs hc)⟩),
        fun w' => .variant (by simp [h2]) hc⟩
  | .array _ pre C post, .array hf hc => by
    have hcs : ∀ {u}, symValContainsSymTy s τ₀ u → u.containsSym s = true := fun h => by
      induction h with
      | sym => simp [SymVal.containsSym]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
      | tuple h _ ih | variant h _ ih | array h _ ih | slice h _ ih => simp [SymVal.containsSym]; exact ⟨_, h, ih⟩
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s _).mpr (hcs hc)⟩,
        fun w' => .array (by simp [h1]) hc⟩
    · exact (inshr_containsSymTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .array (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s _).mpr (hcs hc)⟩),
        fun w' => .array (by simp [h2]) hc⟩
  | .slice _ pre C post, .slice hf hc => by
    have hcs : ∀ {u}, symValContainsSymTy s τ₀ u → u.containsSym s = true := fun h => by
      induction h with
      | sym => simp [SymVal.containsSym]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
      | tuple h _ ih | variant h _ ih | array h _ ih | slice h _ ih => simp [SymVal.containsSym]; exact ⟨_, h, ih⟩
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s _).mpr (hcs hc)⟩,
        fun w' => .slice (by simp [h1]) hc⟩
    · exact (inshr_containsSymTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .slice (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s _).mpr (hcs hc)⟩),
        fun w' => .slice (by simp [h2]) hc⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_containsSymBTy_plug_cases {v : SymVal} {s : SymId} {τ₀ : SymTy} :
    ∀ C : SymValCtx, symValContainsSymBTy s τ₀ (C.plug v) →
      symValContainsSymBTy s τ₀ v ∨ (s ∈ symBsInCtx C ∧ ∀ w', symValContainsSymBTy s τ₀ (C.plug w'))
  | .hole, h => Or.inl h
  | .box C, .box h => (inshr_containsSymBTy_plug_cases C h).imp id fun ⟨hm, hw⟩ =>
    ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun w' => .box (hw w')⟩
  | .borrowMut _ C, .borrowMut h => (inshr_containsSymBTy_plug_cases C h).imp id fun ⟨hm, hw⟩ =>
    ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun w' => .borrowMut (hw w')⟩
  | .loanShr _ C, .loanShr h => (inshr_containsSymBTy_plug_cases C h).imp id fun ⟨hm, hw⟩ =>
    ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun w' => .loanShr (hw w')⟩
  | .tuple pre C post, .tuple hf hc => by
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩,
        fun w' => .tuple (by simp [h1]) hc⟩
    · exact (inshr_containsSymBTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .tuple (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩),
        fun w' => .tuple (by simp [h2]) hc⟩
  | .variant _ _ _ pre C post, .variant hf hc => by
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩,
        fun w' => .variant (by simp [h1]) hc⟩
    · exact (inshr_containsSymBTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .variant (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩),
        fun w' => .variant (by simp [h2]) hc⟩
  | .array _ pre C post, .array hf hc => by
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩,
        fun w' => .array (by simp [h1]) hc⟩
    · exact (inshr_containsSymBTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .array (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩),
        fun w' => .array (by simp [h2]) hc⟩
  | .slice _ pre C post, .slice hf hc => by
    simp only [SymValCtx.plug, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩,
        fun w' => .slice (by simp [h1]) hc⟩
    · exact (inshr_containsSymBTy_plug_cases C hc).imp id fun ⟨hm, hw⟩ =>
        ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun w' => .slice (by simp) (hw w')⟩
    · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s _).mpr (os_containsSymB_of_symValContains hc)⟩),
        fun w' => .slice (by simp [h2]) hc⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_mem_symBsInCtx_implies_symsInCtx {s : SymId} :
    ∀ C : SymValCtx, s ∈ symBsInCtx C → s ∈ symsInCtx C
  | .hole, h => by simp [symBsInCtx, collectInCtx] at h
  | .box C, h | .borrowMut _ C, h | .loanShr _ C, h =>
    by simpa [symBsInCtx, symsInCtx, collectInCtx] using inshr_mem_symBsInCtx_implies_symsInCtx C h
  | .tuple pre C post, h | .variant _ _ _ pre C post, h | .array _ pre C post, h | .slice _ pre C post, h => by
    simp only [symBsInCtx, symsInCtx, collectInCtx, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with (⟨f, hf, hm⟩ | hC) | ⟨f, hf, hm⟩
    · exact Or.inl (Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr (val_containsSym_of_containsSymB f ((mem_symBsInVal_iff s f).mp hm))⟩)
    · exact Or.inl (Or.inr (inshr_mem_symBsInCtx_implies_symsInCtx C hC))
    · exact Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr (val_containsSym_of_containsSymB f ((mem_symBsInVal_iff s f).mp hm))⟩

private theorem inshr_anonBranch3_plain_sym_finish {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    {Ω : SymState} {env_exec env' : SymExecEnv sc.ctx} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    {σ : SymId} {τ_old : SymTy} {w : SymVal}
    (hw_pl : w.isPlain = true) (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    {ℓ : LLBC.Loan} {C_in : SymValCtx} {τ_in : SymTy} {v_l : LLBCVal} {a_in : sc.ctx.carrier τ_in}
    (hCin_syms : ∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms)
    (hnot_ctx : ∀ s τ₀, (SymVal.sym σ τ_old = .sym s τ₀ ∨ SymVal.sym σ τ_old = .symB s τ₀) → s ∉ symsInCtx C_in ∧ s ∉ symBsInCtx C_in)
    (hsr_ℓ : ∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    {σ_ghost : SymId} {Γ'' : SymValTypedEnv T GF Eff pc} {ΓB'' : SymBValEnv}
    {S'' : ShrLoanPin T GF Eff pc} {L'' : LLBC.Loan → LLBC.Loan} {valsB'' : SymValEnv sc.ctx} {F_w : BorShrFracMap}
    (hstat_uniq : valsB''.StatTypeUniq)
    (hne_σ : σ_ghost ≠ σ) (hng_ctx : σ_ghost ∉ symsInCtx C_in)
    (hsp_ev : ∀ s₀ e₀, ΓB''.get? s₀ = some e₀ → e₀.valSym.containsSym σ_ghost = false ∧ e₀.inner.containsPlainSym σ_ghost = false)
    (hL'' : ∀ ℓ₀, (C_in.plug w).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀)
    (hsym'' : ∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug w) → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals s τ₀)
    (hsymB'' : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug w) → ΓB''.get? σ₀ = some e₀ →
      e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env'.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' e₀.valSym τ_b a_b)
    {H_old : HiTyRel T GF Eff pc} (hres_old : sc.env.resolve? τ_old = some H_old)
    (a_hi : H_old.HiTy) (a_old : sc.ctx.carrier τ_old)
    (hget_old : env_exec.vals σ τ_old = some a_old) (hrel_old : sc.bridge.rel τ_old H_old hres_old a_old a_hi) :
    let Γ' := (Γ''.copyKey σ_ghost σ).insert σ H_old a_hi
    let ΓB_ev := ΓB''.renamePlainSym σ_ghost σ
    (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv)
        (S' : ShrLoanPin T GF Eff pc) (vals_symB' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug (.sym σ τ_old)).containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug (.sym σ τ_old)) → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.sym σ τ_old)) → Γ_symB'.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env_exec.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
         vals_symB'.StatTypeUniq⌝ -∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w (C_in.plug (.sym σ τ_old)) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w (C_in.plug (.sym σ τ_old)) τ_in) -∗
    OwnValLoanFrac sc.env L'' Γ' ΓB_ev S'' γt F_w (C_in.plug (.sym σ τ_old)) τ_in v_l -∗
    LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
      OwnValShrOnly sc.env L'' ΓB'' S'' γt F_w (C_in.plug w) τ_in := by
  intro Γ' ΓB_ev; let Γ_ev := Γ''.copyKey σ_ghost σ; let valsB_ev := valsB''.copyKey σ_ghost σ
  have hno_ctx_plug : ∀ ℓ₀, (C_in.plug (.sym σ τ_old)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
    have hnl_s : (SymVal.sym σ τ_old).hasLoans = false := by simp [SymVal.hasLoans]
    have hnbsr_s : ∀ ℓ', (SymVal.sym σ τ_old).containsBorrowShrRes ℓ' = false := fun _ => by simp [SymVal.containsBorrowShrRes]
    have hnbm_s : ∀ ℓ', (SymVal.sym σ τ_old).containsBorrowMut ℓ' = false := fun _ => by simp [SymVal.containsBorrowMut]
    have hnl_w := (SymVal.isPlain_imp_hasNoLoansOrBorrows w hw_pl).1
    have hnbsr_w : ∀ ℓ', w.containsBorrowShrRes ℓ' = false := fun ℓ' => Bool.eq_false_iff.mpr fun ht => by
      have := SymVal.hasBorrows_of_containsBorrowShrRes ht; rw [(SymVal.isPlain_imp_hasNoLoansOrBorrows w hw_pl).2] at this; cases this
    have hnbm_w : ∀ ℓ', w.containsBorrowMut ℓ' = false := fun ℓ' => Bool.eq_false_iff.mpr fun ht => by
      have := SymVal.hasBorrows_of_containsBorrowMut ht; rw [(SymVal.isPlain_imp_hasNoLoansOrBorrows w hw_pl).2] at this; cases this
    have hpl := val_plug_inv_props hnl_s hnl_w hnbsr_s hnbsr_w hnbm_s hnbm_w C_in
    rw [hpl.1 ℓ₀] at hc; exact hL'' ℓ₀ hc
  have hsym_plug : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.sym σ τ_old)) →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s₀ τ₀ := fun s₀ τ₀ hs => by
    rcases inshr_containsSymTy_plug_cases C_in hs with h0 | ⟨hm_ctx, h_all⟩
    · cases h0; exact Or.inl ⟨H_old, hres_old, a_hi, a_old, SymValTypedEnv.binds_insert_self Γ_ev σ H_old a_hi, hget_old, hrel_old⟩
    · have hne : s₀ ≠ σ := fun h => (hnot_ctx σ τ_old (Or.inl rfl)).1 (h ▸ hm_ctx)
      have hne_g : s₀ ≠ σ_ghost := fun h => hng_ctx (h ▸ hm_ctx)
      have hns_σs : s₀ ∉ σs := fun hm => hfresh_σs s₀ hm ((mem_allSyms_iff_containsSym Ω s₀).mp (hCin_syms s₀ hm_ctx))
      have hco := hsym'' s₀ τ₀ (h_all w)
      have hbg : ∀ {H₀} {a₀ : H₀.HiTy}, Γ''.Binds s₀ H₀ a₀ → Γ'.Binds s₀ H₀ a₀ := fun hb =>
        (SymValTypedEnv.binds_insert_ne Γ_ev hne H_old a_hi).mpr ((SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hne_g).mpr hb)
      rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hr, ah, al, hbg hb, (henv_pres s₀ hns_σs τ₀).symm.trans hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (henv_pres s₀ hns_σs (.slice el)).symm.trans hsl,
          (henv_pres s₀ hns_σs (.array el len)).symm.trans harr, hl, hc, hrel⟩
  have hsymB_plug : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.sym σ τ_old)) → ΓB_ev.get? σ₀ = some e₀ →
      e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' valsB_ev s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env_exec.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev e₀.valSym τ_b a_b := by
    intro σ₀ τ_b e₀ hb hg
    rcases inshr_containsSymBTy_plug_cases C_in hb with h0 | ⟨hmB_ctx, h_all⟩
    · cases h0
    · rcases (by simpa using (SymBValEnv.get?_renamePlainSym σ_ghost σ ΓB'' σ₀).symm.trans hg) with ⟨e_old, hg_old, rfl⟩
      obtain ⟨horig, hplain, a_b, extShr, hev_b, heval_b⟩ := hsymB'' σ₀ τ_b e_old (h_all w) hg_old
      have hne_σ0_σs : σ₀ ∉ σs := fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hCin_syms σ₀ (inshr_mem_symBsInCtx_implies_symsInCtx C_in hmB_ctx)))
      refine ⟨horig, fun s τ₀ hs => ?_, a_b, extShr, (henv_pres σ₀ hne_σ0_σs τ_b).symm.trans hev_b,
        evalSymVal_renamePlainSym σ_ghost σ (fun _ => rfl) (fun u hu _ => SymValEnv.copyKey_ne valsB'' σ_ghost σ hu _) (fun _ _ => rfl) e_old.noSymB (hsp_ev σ₀ e_old hg_old).1 heval_b⟩
      have hs_rev := osib_renamePlainSym_containsSymTy_rev e_old.valSym (hsp_ev σ₀ e_old hg_old).1 (by
        clear hg_old a_b extShr hev_b heval_b horig hplain hmB_ctx h_all hb hg
        induction hs with
        | sym => exact .sym | box _ ih => exact .box ih | borrowMut _ ih => exact .borrowMut ih | loanShr _ ih => exact .loanShr ih
        | tuple hf _ ih => exact .tuple hf ih | variant hf _ ih => exact .variant hf ih | array hf _ ih => exact .array hf ih | slice hf _ ih => exact .slice hf ih)
      have hne_s_σ : s ≠ σ := fun h => by subst h; have := sb_containsSymTy_containsSym hs; rw [osib_renamePlainSym_containsSym_old_false hne_σ e_old.valSym e_old.noSymB] at this; cases this
      by_cases hsg : s = σ_ghost
      · subst hsg
        have hco := hplain σ τ₀ (by simpa using hs_rev)
        have hbg : ∀ {H₀} {a₀ : H₀.HiTy}, Γ''.Binds σ H₀ a₀ → Γ'.Binds σ_ghost H₀ a₀ := fun hb =>
          (SymValTypedEnv.binds_insert_ne Γ_ev hne_s_σ H_old a_hi).mpr ((SymValTypedEnv.binds_copyKey_self Γ'' σ_ghost σ).mpr hb)
        rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
        · exact Or.inl ⟨H, hr, ah, al, hbg hb, hv, hrel⟩
        · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, hsl, harr, hl, hc, hrel⟩
      · have hco := hplain s τ₀ (by simpa [beq_false_of_ne hsg] using hs_rev)
        have hbg : ∀ {H₀} {a₀ : H₀.HiTy}, Γ''.Binds s H₀ a₀ → Γ'.Binds s H₀ a₀ := fun hb =>
          (SymValTypedEnv.binds_insert_ne Γ_ev hne_s_σ H_old a_hi).mpr ((SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hsg).mpr hb)
        rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
        · exact Or.inl ⟨H, hr, ah, al, hbg hb, (SymValEnv.copyKey_ne valsB'' σ_ghost σ hsg τ₀).trans hv, hrel⟩
        · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (SymValEnv.copyKey_ne valsB'' σ_ghost σ hsg (.slice el)).trans hsl,
            (SymValEnv.copyKey_ne valsB'' σ_ghost σ hsg (.array el len)).trans harr, hl, hc, hrel⟩
  have hstat_ev_uniq : valsB_ev.StatTypeUniq := fun ℓ τ₁ τ₂ h1 h2 =>
    hstat_uniq ℓ τ₁ τ₂ (by simpa [valsB_ev, SymValEnv.copyKey] using h1) (by simpa [valsB_ev, SymValEnv.copyKey] using h2)
  iintro Hw Hfrac_old
  icases Hw $$ %L'' %Γ' %ΓB_ev %S'' %valsB_ev %F_w %⟨hno_ctx_plug, hsym_plug, hsymB_plug, hstat_ev_uniq⟩ Hfrac_old with ⟨Hpay, Hshr⟩
  isplitl [Hpay]
  · unfold LoanMutSlotPayload; dsimp only; split; · exact .rfl
  · exact BI.sep_mono .rfl (hsr_ℓ τ_in a_in)
  · iapply (OwnValShrOnly_evacuatePlainSym sc.env L'' ΓB'' S'' γt σ_ghost σ F_w (C_in.plug w) τ_in).1
    iapply (ownValShrOnly_replaceInCtx_symB_gen sc.env L'' ΓB_ev ΓB_ev S'' γt C_in F_w τ_in (fun _ _ => rfl))
    · intro F₀ τ_h _; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def, tgt_OwnValShrOnly_eq_emp_of_isPlain sc.env L'' ΓB_ev S'' γt F₀ w τ_h hw_pl]; exact .rfl
    · iexact Hshr

private theorem inshr_ownsSnap_replace_sym
    (env : HiTypeEnv T GF Eff pc) (L'' : LLBC.Loan → LLBC.Loan) (S'' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Γ_ev : SymValTypedEnv T GF Eff pc) (ΓB_ev : SymBValEnv)
    (σ : SymId) (τ_old : SymTy) (H_old : HiTyRel T GF Eff pc) (a_hi : H_old.HiTy)
    (C_out C_sub : SymValCtx) (ℓ_own : LLBC.Loan) (hp_own : S''.ownsSnapFn (L'' ℓ_own) = true)
    (hnot_σ : σ ∉ symsInCtx (C_out.comp (.loanShr ℓ_own C_sub)))
    (hB_ev : ∀ s₀ e₀, ΓB_ev.get? s₀ = some e₀ → e₀.valSym.containsSym σ = false ∧ e₀.inner.containsPlainSym σ = false)
    (w : SymVal) (F_w : BorShrFracMap) (τ_in : SymTy) (v_l : LLBCVal) :
    OwnValLoanFrac env L'' Γ_ev ΓB_ev S'' γt F_w ((C_out.comp (.loanShr ℓ_own C_sub)).plug w) τ_in v_l ⊢@{IProp GF}
      OwnValLoanFrac env L'' (Γ_ev.insert σ H_old a_hi) ΓB_ev S'' γt F_w ((C_out.comp (.loanShr ℓ_own C_sub)).plug (.sym σ τ_old)) τ_in v_l := by
  rw [SymValCtx.plug_comp, SymValCtx.plug_comp]
  have hno_c : σ ∉ symsInCtx C_out := fun hm => hnot_σ (by rw [← (symsInCtx_comp_perm C_out (.loanShr ℓ_own C_sub)).mem_iff]; exact List.mem_append_left _ hm)
  refine OwnValLoanFrac_replaceInCtx_any env L'' S'' γt Γ_ev (Γ_ev.insert σ H_old a_hi) ΓB_ev ΓB_ev
    (.loanShr ℓ_own (C_sub.plug w)) (.loanShr ℓ_own (C_sub.plug (.sym σ τ_old))) (fun _ _ h => by cases h)
    (fun F_h τ_h v_sub => by
      unfold ShrLoanPin.ownsSnapFn at hp_own; cases hp : S''.get? (L'' ℓ_own) with
      | none => simp [hp] at hp_own
      | some pin =>
        have hos : pin.ownsSnap = true := by simpa [hp] using hp_own
        exact (OwnValLoanFrac_loanShr_pinned_iff env L'' Γ_ev ΓB_ev S'' γt F_h ℓ_own _ τ_h v_sub hp hos).1.trans
          (OwnValLoanFrac_loanShr_pinned_iff env L'' (Γ_ev.insert σ H_old a_hi) ΓB_ev S'' γt F_h ℓ_own _ τ_h v_sub hp hos).2)
    C_out F_w τ_in v_l (fun s hm => SymValTypedEnv.get?_insert_ne Γ_ev (show s ≠ σ from fun he => hno_c (he ▸ hm)) H_old a_hi)
    (fun _ _ => rfl) fun s e _ hg s' hs' => SymValTypedEnv.get?_insert_ne Γ_ev (fun he => by
      subst he; rcases hs' with h1 | h2
      · rw [(hB_ev s e hg).1] at h1; cases h1
      · rw [(hB_ev s e hg).2] at h2; cases h2) H_old a_hi

/-- Unified slice-agnostic Branch-3 `AnonBranch3WandTransportAny` for plain `.sym σ τ_old ↦ w`
    expansions (`insideLoanShr` arbitrary, NO `symTyNoSlice`, NO `hnoBor_adt`, NO `resolve_*_shape`). -/
theorem anonBranch3_wand_replace_of_sym_any {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx} {σs : List SymId}
    {Γ₀ : SymValTypedEnv T GF Eff pc} {ΓB₀ : SymBValEnv} {S₀ : ShrLoanPin T GF Eff pc}
    {valsB₀ : SymValEnv sc.ctx} {extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ₀ ΓB₀ S₀ L env_exec valsB₀ extShr₀)
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    {σ : SymId} {τ_old : SymTy} {w : SymVal}
    {H_old : HiTyRel T GF Eff pc} (hres_old : sc.env.resolve? τ_old = some H_old)
    (a_old_hi : H_old.HiTy) (a_old_l1 : sc.ctx.carrier τ_old)
    (hget_old : env_exec.vals σ τ_old = some a_old_l1)
    (hrel_old : sc.bridge.rel τ_old H_old hres_old a_old_l1 a_old_hi)
    (hw_pl : w.isPlain = true) (hw_nbd : boxDerefPtrPlacesInVal w = []) (hnotSym : ∀ σ' τ', w ≠ .sym σ' τ') (hτ_ns : ∀ el, τ_old ≠ .slice el)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (h_hole : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ τ_old) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub) :
    AnonBranch3WandTransportAny sc L γt slotRes slotRes' U Ω env_exec env' (.sym σ τ_old) w := by
  intro ℓ C_in τ_in v_l a_in hCin_syms hnot_ctx hev_c hsr_ℓ _ _ h_hole_erased; iintro Hw
  iintro %L'' %Γ'' %ΓB'' %S'' %valsB'' %F_w %⟨hL'', hsym'', hsymB'', hstat_uniq⟩ Hfrac
  let σ_ghost := freshSymAbove Ω ΓB'' [] [C_in.plug w, C_in.plug (.sym σ τ_old)] [σ]
  have hsp := freshSymAbove_spec Ω ΓB'' [] [C_in.plug w, C_in.plug (.sym σ τ_old)] [σ]
  have hne_σ : σ_ghost ≠ σ := hsp.2.2.1 σ (.head _)
  have hng_ctx : σ_ghost ∉ symsInCtx C_in := fun hm => hsp.1 ((mem_allSyms_iff_containsSym Ω _).mp (hCin_syms _ hm))
  have hng_plug_w : (C_in.plug w).containsSym σ_ghost = false := hsp.2.2.2.1 (C_in.plug w) (.head _)
  have hng_w : w.containsSym σ_ghost = false := Bool.eq_false_iff.mpr fun hc => by
    have h1 := (mem_symsInVal_iff σ_ghost (C_in.plug w)).mp ((mem_symsInVal_plug C_in w σ_ghost).mpr (Or.inr ((mem_symsInVal_iff σ_ghost w).mpr hc)))
    rw [hng_plug_w] at h1; cases h1
  ihave Hfrac_ev := (OwnValLoanFrac_evacuatePlainSym sc.env L'' Γ'' ΓB'' S'' γt F_w (C_in.plug w) τ_in v_l σ_ghost σ
    hng_plug_w (fun s₀ e₀ _ hg => ⟨(hsp.2.2.2.2 s₀ e₀ hg).2.1, (hsp.2.2.2.2 s₀ e₀ hg).2.2⟩)).2 $$ Hfrac
  let Γ_ev := Γ''.copyKey σ_ghost σ; let ΓB_ev := ΓB''.renamePlainSym σ_ghost σ
  rcases inshr_ctx_decomposeAtPred (fun ℓ₀ => S''.ownsSnapFn (L'' ℓ₀)) C_in with hno | ⟨C_out, C_sub, ℓ_own, rfl, _, hp_own⟩
  · icases (expand_focus_ctx_holeTy C_in Γ_ev ΓB_ev γt F_w w τ_in v_l hno) $$ Hfrac_ev with ⟨%τ_sub, %v_sub, %hs_hole, Hsub, Hwand⟩
    obtain ⟨_, hev_hole⟩ := evalSymVal_ctx_extract hbcoh C_in (.sym σ τ_old) hs_hole hev_c
    have heq_sub := evalSymVal_sym_eqUpToErasedRegions_of_ne_slice hτ_ns hev_hole
    have heq_sub_raw := h_hole_erased τ_sub hs_hole σ τ_old rfl
    have hres_sub : sc.env.resolve? τ_sub = some H_old := heq_sub_raw.2.trans hres_old
    have hev_w_old : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_old a_old_l1 :=
      h_hole τ_old a_old_l1 (.sym hget_old ((eqUpToErasedRegions_iff τ_old τ_old).mpr rfl) rfl)
    let hcoh_sglob : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        { SymState.empty with staticLoans := Ω.staticLoans } Γ_ev ΓB_ev S'' L env' env'.vals ∅ :=
      { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf, sglobCoherent := hcoh.sglobCoherent
        symCoherent := fun _ _ hc => by rcases hc with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> simp [SymState.getLocal?, SymState.getAnon?, SymState.empty] at h
        symBCoherent := fun _ _ hc => by rcases hc with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> simp [SymState.getLocal?, SymState.getAnon?, SymState.empty] at h
        symBPlainSymCoherent := fun _ _ _ _ hc => by rcases hc with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> simp [SymState.getLocal?, SymState.getAnon?, SymState.empty] at h
        symBInnerCoherent := fun _ _ hc => by rcases hc with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> simp [SymState.getLocal?, SymState.getAnon?, SymState.empty] at h
        pinCoherent := fun _ _ _ _ _ _ ⟨h, hr⟩ => by cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
        shrLoanSnapEval := fun _ _ _ hc => by rcases hc with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> simp [SymState.getLocal?, SymState.getAnon?, SymState.empty] at h
        resLoanSnapEval := fun _ _ _ hc => by rcases hc with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [SymState.getLocal?, SymState.getAnon?, SymState.empty] at h }
    have hBind_w : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev env'.vals s₀ τ₀ := fun s₀ τ₀ hs => by
      have hne_g : s₀ ≠ σ_ghost := fun h => by subst h; have := sb_containsSymTy_containsSym hs; rw [hng_w] at this; cases this
      have hco := hsym'' s₀ τ₀ (inshr_containsSymTy_plug_of_hole C_in hs)
      rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hr, ah, al, (SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hne_g).mpr hb, hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, (SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hne_g).mpr hb, hsl, harr, hl, hc, hrel⟩
    have hnlb_w := (SymVal.hasNoLoansOrBorrows_iff w).mp (SymVal.isPlain_imp_hasNoLoansOrBorrows w hw_pl)
    have hno_symB_w : w.hasNoSymB = true := by
      suffices hgen : ∀ v : SymVal, v.isPlain = true → v.hasNoSymB = true from hgen w hw_pl
      intro v hv; induction v using SymVal.ind with
      | symB _ _ | borrowMut _ _ | loanShr _ _ => simp [SymVal.isPlain] at hv
      | box _ ih => simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.isPlain] using hv)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hv
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hv ⟨f, hf⟩)]
      | _ => simp [SymVal.hasNoSymB]
    ihave Hsub_L : OwnValLoanFrac sc.env L Γ_ev ΓB_ev S'' γt (F_w.atCtx C_in) w τ_sub v_sub $$ [Hsub]
    · iapply (OwnValLoanFrac_congr_ctx sc.env γt
        (fun ℓ' hl => absurd hl (by simp [(sb_val_noLoansBorrows_props w hnlb_w.1 hnlb_w.2 ℓ').1]))
        (fun _ _ => rfl) (fun s hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false hno_symB_w s]))
        (fun s _ hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false hno_symB_w s]))
        (fun ℓ' hl => by
          rcases hl with hls | hbs
          · exact absurd hls (by simp [(sb_val_noLoansBorrows_props w hnlb_w.1 hnlb_w.2 ℓ').2.1])
          · exact absurd hbs (by simp [(sb_val_noLoansBorrows_props w hnlb_w.1 hnlb_w.2 ℓ').2.2.1]))
        (fun _ _ => rfl)).1
      iexact Hsub
    icases (ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh hbcoh hcoh_sglob hBind_w hres_old hev_w_old
        hw_pl hw_nbd ((eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_sub_raw.1).symm) (Or.inl hnotSym)) $$ Hsub_L with ⟨%a_hi, %hrel_b, Hown_sub⟩
    let Γ' := Γ_ev.insert σ H_old a_hi
    ihave Hsym_hole : OwnValLoanFrac sc.env L'' Γ' ΓB_ev S'' γt (F_w.atCtx C_in) (.sym σ τ_old) τ_sub v_sub $$ [Hown_sub]
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, hres_sub]; iexists a_hi
      isplitr; · { ipureintro; exact SymValTypedEnv.binds_insert_self Γ_ev σ H_old a_hi }; iexact Hown_sub
    ihave Hfrac_old := Hwand $$ %Γ' %ΓB_ev %(.sym σ τ_old) [] Hsym_hole
    · ipureintro; refine ⟨fun s hs => ?_, fun _ _ => rfl, fun s e hs hg s' hs' => ?_, hno, Or.inr trivial⟩
      · have hne : s ≠ σ := fun h => (hnot_ctx σ τ_old (Or.inl rfl)).1 (h ▸ hs)
        exact SymValTypedEnv.get?_insert_ne Γ_ev hne H_old a_hi
      · rcases (by simpa using (SymBValEnv.get?_renamePlainSym σ_ghost σ ΓB'' s).symm.trans hg) with ⟨e₀, _, rfl⟩
        have hne : s' ≠ σ := fun h => by
          subst h; rcases hs' with h1 | h2
          · rw [osib_renamePlainSym_containsSym_old_false hne_σ e₀.valSym e₀.noSymB] at h1; cases h1
          · rw [symBInner_containsPlainSym_renamePlainSym_old_false hne_σ e₀.inner] at h2; cases h2
        exact SymValTypedEnv.get?_insert_ne Γ_ev hne H_old a_hi
    iapply (inshr_anonBranch3_plain_sym_finish sc L γt slotRes slotRes' U hfresh_σs
      hw_pl henv_pres hCin_syms hnot_ctx hsr_ℓ hstat_uniq hne_σ hng_ctx (fun s₀ e₀ hg => (hsp.2.2.2.2 s₀ e₀ hg).2)
      hL'' hsym'' hsymB'' hres_old a_hi a_old_l1 hget_old hrel_b)
    isplitl [Hw]; · iexact Hw
    iexact Hfrac_old
  · have hB_ev : ∀ s₀ e₀, ΓB_ev.get? s₀ = some e₀ → e₀.valSym.containsSym σ = false ∧ e₀.inner.containsPlainSym σ = false := fun s₀ e₀ hg => by
      rcases (by simpa using (SymBValEnv.get?_renamePlainSym σ_ghost σ ΓB'' s₀).symm.trans hg) with ⟨e, _, rfl⟩
      exact ⟨osib_renamePlainSym_containsSym_old_false hne_σ e.valSym e.noSymB, symBInner_containsPlainSym_renamePlainSym_old_false hne_σ e.inner⟩
    ihave Hfrac_old := (inshr_ownsSnap_replace_sym sc.env L'' S'' γt Γ_ev ΓB_ev σ τ_old H_old a_old_hi C_out C_sub ℓ_own hp_own
      (hnot_ctx σ τ_old (Or.inl rfl)).1 hB_ev w F_w τ_in v_l) $$ Hfrac_ev
    iapply (inshr_anonBranch3_plain_sym_finish sc L γt slotRes slotRes' U hfresh_σs
      hw_pl henv_pres hCin_syms hnot_ctx hsr_ℓ hstat_uniq hne_σ hng_ctx (fun s₀ e₀ hg => (hsp.2.2.2.2 s₀ e₀ hg).2)
      hL'' hsym'' hsymB'' hres_old a_old_hi a_old_l1 hget_old hrel_old)
    isplitl [Hw]; · iexact Hw
    iexact Hfrac_old

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_getElem?_zip_eq_some {α β : Type _} :
    ∀ (xs : List α) (ys : List β) (i : Nat) {a : α} {b : β},
      (xs.zip ys)[i]? = some (a, b) → xs[i]? = some a ∧ ys[i]? = some b
  | _ :: _, _ :: _, 0, _, _, h => by
    simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | _ :: xs, _ :: ys, i + 1, _, _, h => eadt_getElem?_zip_eq_some xs ys i h
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_nodup_zip_eq {α β : Type _} :
    ∀ {xs : List α} {ys : List β} {a : α} {b₁ b₂ : β},
      xs.Nodup → (a, b₁) ∈ xs.zip ys → (a, b₂) ∈ xs.zip ys → b₁ = b₂
  | x :: xs, _ :: ys, a, b₁, b₂, hnd, h1, h2 => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · exact (congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm
    · have ha : a = x := congrArg Prod.fst h1'
      subst ha; exact absurd (List.of_mem_zip h2').1 hnd.1
    · have ha : a = x := congrArg Prod.fst h2'
      subst ha; exact absurd (List.of_mem_zip h1').1 hnd.1
    · exact eadt_nodup_zip_eq hnd.2 h1' h2'
  | [], _, _, _, _, _, h1, _ | _, [], _, _, _, _, h1, _ => by simp at h1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_ty?_tuple_step (f : SymVal) (fs : List SymVal) :
    (SymVal.tuple (f :: fs)).ty? =
      Option.bind f.ty? (fun t => match (SymVal.tuple fs).ty? with
        | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none) := by
  have h_opt : ∀ (t : SymTy) (o : Option (List SymTy)),
      Option.map SymTy.tuple (do let ts ← o; Pure.pure (t :: ts)) =
        match Option.map SymTy.tuple o with | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none :=
    fun t o => by cases o <;> rfl
  conv => lhs; rw [SymVal.ty?.eq_def]; dsimp only; arg 2; whnf
  cases hf : f.ty? with
  | none => dsimp only; rw [hf]; rfl
  | some t =>
    dsimp only; rw [hf]; dsimp only
    conv => rhs; rw [Option.bind_some, SymVal.ty?.eq_def]; dsimp only
    exact h_opt t _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_plug_ty?_eq {v_old w : SymVal}
    (hty : v_old.ty? = w.ty?) (hw : ∀ τ, w ≠ .ignored τ) (hv : ∀ τ, v_old ≠ .ignored τ) :
    ∀ C : SymValCtx, (C.plug w).ty? = (C.plug v_old).ty? ∧
      (∀ τ, C.plug w ≠ .ignored τ) ∧ (∀ τ, C.plug v_old ≠ .ignored τ) := by
  have htuple_rep : ∀ (pre : List SymVal) (a b : SymVal) (post : List SymVal),
      a.ty? = b.ty? → (SymVal.tuple (pre ++ a :: post)).ty? = (SymVal.tuple (pre ++ b :: post)).ty? := by
    intro pre a b post hab; induction pre with
    | nil => simp only [List.nil_append, eadt_ty?_tuple_step, hab]
    | cons p ps ih => simp only [List.cons_append, eadt_ty?_tuple_step, ih]
  intro C; induction C with
  | hole => exact ⟨hty.symm, hw, hv⟩
  | box C ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    simp only [SymValCtx.plug]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]; simp only [ih.1]
  | borrowMut _ C ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    simp only [SymValCtx.plug]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]; simp only [ih.1]
  | loanShr _ C ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    simp only [SymValCtx.plug]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]; exact ih.1
  | tuple pre C post ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    exact htuple_rep pre (C.plug w) (C.plug v_old) post ih.1
  | variant _ _ _ pre C post ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    simp only [SymValCtx.plug]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]
  | array et pre C post ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    simp only [SymValCtx.plug]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]; simp
  | slice et pre C post ih =>
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    simp only [SymValCtx.plug]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_plug_absBorrowMutPointeeTy?_eq {v_old w : SymVal}
    (hty : v_old.ty? = w.ty?) (hw : ∀ τ, w ≠ .ignored τ) (hv : ∀ τ, v_old ≠ .ignored τ)
    (C : SymValCtx) :
    (C.plug w).absBorrowMutPointeeTy? = (C.plug v_old).absBorrowMutPointeeTy? := by
  have h1 := eadt_plug_ty?_eq hty hw hv C
  have hnot_ig : ∀ u : SymVal, (∀ τ, u ≠ .ignored τ) → u.absBorrowMutPointeeTy? = u.ty? := fun u hu => by
    cases u <;> simp [SymVal.absBorrowMutPointeeTy?]
    exact absurd rfl (hu _)
  rw [hnot_ig _ h1.2.1, hnot_ig _ h1.2.2, h1.1]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Proves `AbsTargetPointeePreserved Ω t w` for ANY target `t` (`.symHole` or `.absHole`)
    whenever `v_old.ty? = w.ty?` and neither `v_old` nor `w` is `.ignored`. -/
theorem expandAdt_absTargetPointeePreserved_of_ty?_eq
    {Ω : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (hty : v_old.ty? = w.ty?) (hw : ∀ τ, w ≠ .ignored τ) (hv : ∀ τ, v_old ≠ .ignored τ)
    (hlook : t.read? Ω = some v_old)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) :
    AbsTargetPointeePreserved Ω t w := by
  intro aid idx C ht A hfa ℓ v he
  subst ht
  simp only [SymLoanTarget.read?, hfa, he, AbsProjEntry.loanVal?, Option.bind_some] at hlook
  have hpl := SymValCtx.extract?_eq_some_iff.mp hlook
  cases C with
  | hole => exact absurd rfl (hnonHole aid idx .hole rfl)
  | borrowMut ℓ' C_in =>
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl
    rcases hpl with ⟨rfl, hpl_in⟩
    refine ⟨C_in.plug w, rfl, ?_⟩
    rw [hpl_in]
    exact eadt_plug_absBorrowMutPointeeTy?_eq hty hw hv C_in
  | box _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
    simp [SymValCtx.plug] at hpl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_symList_ty? :
    ∀ (σs : List SymId) (tys : List SymTy), σs.length = tys.length →
      (SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty)).ty? = some (.tuple tys)
  | [], [], _ => by simp only [List.zip_nil_left, List.map_nil]; rw [SymVal.ty?.eq_def]; rfl
  | σ :: σs, ty :: tys, hl => by
    simp only [List.zip_cons_cons, List.map_cons, eadt_ty?_tuple_step]
    rw [eadt_symList_ty? σs tys (Nat.succ.inj hl)]; rw [SymVal.ty?.eq_def]; rfl
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_mkSymList_ty? :
    ∀ (σs : List SymId) (tys : List SymTy), σs.length = tys.length →
      (SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)).ty? = some (.tuple tys)
  | [], [], _ => by simp only [List.zip_nil_left, List.map_nil]; rw [SymVal.ty?.eq_def]; rfl
  | σ :: σs, ty :: tys, hl => by
    simp only [List.zip_cons_cons, List.map_cons, eadt_ty?_tuple_step]
    have hmk : (SymVal.mkSym σ ty).ty? = some ty := by
      cases hb : ty.hasBorrows <;> simp only [SymVal.mkSym, hb, ↓reduceIte, Bool.false_eq_true] <;>
        rw [SymVal.ty?.eq_def]
    rw [hmk, eadt_mkSymList_ty? σs tys (Nat.succ.inj hl)]; rfl
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_map_zip_mkSym_eq_sym :
    ∀ (σs : List SymId) (tys : List SymTy),
      (∀ ty ∈ tys, ty.hasBorrows = false) →
      ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) =
        ((σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty)
  | [], _, _ | _, [], _ => by simp
  | σ :: σs, ty :: tys, hnb => by
    simp only [List.zip_cons_cons, List.map_cons, SymVal.mkSym, hnb ty (.head _), Bool.false_eq_true, ↓reduceIte]
    exact congrArg _ (eadt_map_zip_mkSym_eq_sym σs tys fun t ht => hnb t (.tail _ ht))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_envBindsRightProd_congr_mem {ctx : PolyTyCtx Eff krate fd}
    {vals₁ vals₂ : SymValEnv ctx} :
    ∀ {σs : List SymId} {tys : List SymTy} {tup : rightProdType (tys.map ctx.carrier)},
      (∀ s ∈ σs, ∀ τ, vals₂ s τ = vals₁ s τ) →
      EnvBindsRightProd vals₁ σs tys tup → EnvBindsRightProd vals₂ σs tys tup
  | [], [], _, _, h => h
  | [σ], [ty], a, hcon, h => (hcon σ (.head _) ty).trans h
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, (a₁, tl), hcon, ⟨h1, h2⟩ =>
    ⟨(hcon σ₁ (.head _) ty₁).trans h1, eadt_envBindsRightProd_congr_mem (fun s hs τ => hcon s (.tail _ hs) τ) h2⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_sym_list_facts (σs : List SymId) (tys : List SymTy) :
    let fs := (σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty
    (SymVal.tuple fs).hasLoans = false ∧
    (∀ ℓ, (SymVal.tuple fs).containsBorrowShrRes ℓ = false) ∧
    (∀ ℓ, (SymVal.tuple fs).containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal (.tuple fs) = [] ∧
    (∀ τ, SymVal.tuple fs ≠ .ignored τ) ∧
    (∀ s₀ τ₀, ¬ symValContainsSymBTy s₀ τ₀ (.tuple fs)) := by
  intro fs
  have hm : ∀ f ∈ fs, f.hasLoans = false ∧ (∀ ℓ, f.containsBorrowShrRes ℓ = false) ∧
      (∀ ℓ, f.containsBorrowMut ℓ = false) ∧ boxDerefPtrPlacesInVal f = [] ∧
      (∀ s₀ τ₀, ¬ symValContainsSymBTy s₀ τ₀ f) := fun f hf => by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨by rw [SymVal.hasLoans.eq_def], (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]),
      (fun _ => by rw [SymVal.containsBorrowMut.eq_def]), by simp [boxDerefPtrPlacesInVal], fun _ _ hc => by cases hc⟩
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), fun s₀ τ₀ hc => by cases hc with | tuple hf hcf => exact (hm _ hf).2.2.2.2 s₀ τ₀ hcf⟩
  · rw [SymVal.hasLoans.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hf⟩; simp [(hm f hf).1]
  · intro ℓ; rw [SymVal.containsBorrowShrRes.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hf⟩; simp [(hm f hf).2.1 ℓ]
  · intro ℓ; rw [SymVal.containsBorrowMut.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hf⟩; simp [(hm f hf).2.2.1 ℓ]
  · rw [boxDerefPtrPlacesInVal.eq_def, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _; exact (hm f hf).2.2.2.1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_mkSym_val_facts (σs : List SymId) (tys : List SymTy)
    (_hlen : σs.length = tys.length) (hnodup : σs.Nodup) :
    let w := SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    w.hasLoans = false ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧
    (∀ τ, w ≠ .ignored τ) ∧
    (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs) ∧
    (∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs) ∧
    (∀ s₀ τ₁ τ₂, symValContainsSymBTy s₀ τ₁ w → symValContainsSymBTy s₀ τ₂ w → τ₁ = τ₂) ∧
    (∀ s, w.containsSym s = true → s ∈ σs) := by
  intro w
  have hm : ∀ f ∈ (σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty,
      f.hasLoans = false ∧ (∀ ℓ, f.containsBorrowShrRes ℓ = false) ∧
      (∀ ℓ, f.containsBorrowMut ℓ = false) ∧ boxDerefPtrPlacesInVal f = [] := fun f hf => by
    obtain ⟨⟨_, ty⟩, _, rfl⟩ := List.mem_map.mp hf
    cases hb : ty.hasBorrows <;> simp only [SymVal.mkSym, hb, ↓reduceIte, Bool.false_eq_true] <;>
      exact ⟨by rw [SymVal.hasLoans.eq_def], (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]),
        (fun _ => by rw [SymVal.containsBorrowMut.eq_def]), by simp [boxDerefPtrPlacesInVal]⟩
  have hmk_b : ∀ s₀ τ₀ f, f ∈ (σs.zip tys).map (fun (σ', ty) => SymVal.mkSym σ' ty) →
      symValContainsSymBTy s₀ τ₀ f → (s₀, τ₀) ∈ σs.zip tys := fun s₀ τ₀ f hf hcf => by
    obtain ⟨⟨σ', ty⟩, hm', rfl⟩ := List.mem_map.mp hf
    cases hb : ty.hasBorrows <;> simp only [SymVal.mkSym, hb, ↓reduceIte, Bool.false_eq_true] at hcf <;> cases hcf
    exact hm'
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by dsimp only [w] at h; cases h), ?_, ?_, ?_, ?_⟩
  · dsimp only [w]; rw [SymVal.hasLoans.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hf⟩; simp [(hm f hf).1]
  · intro ℓ; dsimp only [w]; rw [SymVal.containsBorrowShrRes.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hf⟩; simp [(hm f hf).2.1 ℓ]
  · intro ℓ; dsimp only [w]; rw [SymVal.containsBorrowMut.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hf⟩; simp [(hm f hf).2.2.1 ℓ]
  · dsimp only [w]; rw [boxDerefPtrPlacesInVal.eq_def, List.flatMap_eq_nil_iff]; intro ⟨f, hf⟩ _; exact (hm f hf).2.2.2
  · intro s₀ τ₀ hc; dsimp only [w] at hc; cases hc with | tuple hf hcf =>
      obtain ⟨⟨σ', ty⟩, hm', rfl⟩ := List.mem_map.mp hf
      cases hb : ty.hasBorrows <;> simp only [SymVal.mkSym, hb, ↓reduceIte, Bool.false_eq_true] at hcf <;> cases hcf
      exact (List.of_mem_zip hm').1
  · intro s₀ τ₀ hc; dsimp only [w] at hc; cases hc with | tuple hf hcf => exact (List.of_mem_zip (hmk_b s₀ τ₀ _ hf hcf)).1
  · intro s₀ τ₁ τ₂ hc1 hc2; dsimp only [w] at hc1 hc2
    cases hc1 with | tuple hf1 hcf1 => cases hc2 with | tuple hf2 hcf2 =>
      exact eadt_nodup_zip_eq hnodup (hmk_b s₀ τ₁ _ hf1 hcf1) (hmk_b s₀ τ₂ _ hf2 hcf2)
  · intro s hs; simp only [w, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs
    obtain ⟨f, hf, hcf⟩ := hs; obtain ⟨⟨σ', ty⟩, hm', rfl⟩ := List.mem_map.mp hf
    cases hb : ty.hasBorrows <;> simp [SymVal.mkSym, hb, SymVal.containsSym] at hcf <;> exact hcf ▸ (List.of_mem_zip hm').1

/-- `CharonStateInterpBody`-guarded ledger & `.symB` enclosing-`.loanShr` `ownsSnap = false` witness for target `(t, τ_old, v_old)`. -/
abbrev ExpandAdtOwnsSnapNoSymBHyp {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc) (t : SymLoanTarget) (τ_old : SymTy) (v_old : SymVal) : Prop :=
  CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
    ⌜(∀ e_led ∈ wit.ledger.entries, e_led.pin.ownsSnap = true → e_led.snap.hasNoSymB = true) ∧
     (∀ σ, v_old = .symB σ τ_old →
       (∀ h, t = .symHole h → ∀ ℓ, ctxEnclosesLoanShr ℓ h.ctx = true → wit.S.ownsSnapFn (wit.L ℓ) = false) ∧
       (∀ aid idx C, t = .absHole aid idx C → ∀ ℓ, ctxEnclosesLoanShr ℓ C = true → wit.S.ownsSnapFn (wit.L ℓ) = false))⌝ ∗
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin

/-- `CharonStateInterpBody`-guarded hole-type alignment for target `(t, τ_old, v_old)`. -/
abbrev ExpandAdtHoleTyMatchHyp {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc) (t : SymLoanTarget) (τ_old : SymTy) (v_old : SymVal) : Prop :=
  CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
    ⌜∀ (τ_h : SymTy),
      ((∃ (x : LocalId) (C : SymValCtx) (τ_top : SymTy), t = .symHole (.localHole x C) ∧ sc.localTy? x = some τ_top ∧ symValCtxHoleTy? sc.env.krate C τ_top = some τ_h) ∨
       (∃ (u : LLBC.Unnamed) (C : SymValCtx) (τ_top : SymTy), t = .symHole (.anonHole u C) ∧ wit.anonTy? u = some τ_top ∧ symValCtxHoleTy? sc.env.krate C τ_top = some τ_h) ∨
       (∃ (e_led : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms) (C : SymValCtx),
          e_led ∈ wit.ledger.entries ∧ e_led.snap = C.plug v_old ∧ symValCtxHoleTy? sc.env.krate C e_led.τ_snap = some τ_h) ∨
       (∃ (cfg : DropGlueRootSlotCfg sc.env) (ℓ_r : LLBC.Loan) (C_in : SymValCtx),
          sc.dropRoot? = some cfg ∧ t = .symHole (.localHole 1 (.borrowMut ℓ_r C_in)) ∧ symValCtxHoleTy? sc.env.krate C_in cfg.innerSymTy = some τ_h)) →
      (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true ∧
      (∀ σ, v_old = .sym σ τ_old → sc.env.resolve? τ_h = sc.env.resolve? τ_old)⌝ ∗
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin

/-- `OwnValLoanFrac`-guarded `.absHole` stripped hole-type alignment for target `(t, τ_old, v_old)`. -/
abbrev ExpandAdtAbsHoleTyAlignedHyp {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (t : SymLoanTarget) (τ_old : SymTy) (v_old : SymVal) : Prop :=
  ∀ (aid idx : AbsId) (ℓ : LLBC.Loan) (C_in : SymValCtx) (F_in : BorShrFracMap) (A : RegionAbs) (v_llbc : LLBCVal),
    (t = .absHole aid idx (.borrowMut ℓ C_in) ∨ t = .absHole aid idx (.loanShr ℓ C_in)) →
    (∀ σ, v_old = .symB σ τ_old → ∀ ℓ_c, ctxEnclosesLoanShr ℓ_c C_in = true → wit.S.ownsSnapFn (wit.L ℓ_c) = false) →
    StateWF krate sc.opaqueAdts sc.ext Ω →
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
    SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
    CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag →
    A ∈ Ω.abs → A.id = aid → (A.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∨ A.entries[idx]? = some (.loanShr ℓ (C_in.plug v_old))) →
    (∃ τ_v : SymTy, OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt F_in (C_in.plug v_old) τ_v v_llbc) ⊢@{IProp GF}
      ∃ τ_v : SymTy, ⌜∀ τ_sub, symValCtxHoleTy? sc.env.krate C_in τ_v = some τ_sub →
        (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true⌝ ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt F_in (C_in.plug v_old) τ_v v_llbc

/-- Precompose a `CharonSlotResWit` along `boxSlotResKey σ σ'` (mapping `.proj` keys only). -/
noncomputable def boxSlotResWit_precomp {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap sc.ctx GF} (σ σ' : SymId) :
    Option (CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes) →
    Option (CharonSlotResWit sc.env sc.ctx sc.bridge L γt (slotRes.precomp (boxSlotResKey σ σ')))
  | none => none
  | some w => some
    { placePin := fun k => w.placePin (boxSlotResKey σ σ' k)
      wireOrig? := fun k => w.wireOrig? (boxSlotResKey σ σ' k)
      loanOrig? := w.loanOrig?
      loanResKind := w.loanResKind
      wireOuterLoanOf := fun k => w.wireOuterLoanOf (boxSlotResKey σ σ' k)
      opaqueSpec := w.opaqueSpec
      shrPoolOf := fun k => w.shrPoolOf (boxSlotResKey σ σ' k)
      subTicketOf := fun k => w.subTicketOf (boxSlotResKey σ σ' k)
      ticketOf := fun k => w.ticketOf (boxSlotResKey σ σ' k)
      loanTicketOf := w.loanTicketOf
      edge_emp := w.edge_emp
      loan_some_emp := w.loan_some_emp
      loan_none_equiv := w.loan_none_equiv
      loan_slice_emp := w.loan_slice_emp
      wire_equiv := w.wire_equiv
      proj_equiv := fun s r τ a => by dsimp only [SlotResMap.precomp, boxSlotResKey]; exact w.proj_equiv (if s == σ' then σ else s) r τ a
      outerToPipe_erased := w.outerToPipe_erased }

theorem expandAdtHoleTyMatch_of_holeTyped {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω env_exec}
    {extPin : CharonExtPinHook T GF sc} {t : SymLoanTarget} {σ : SymId} {τ_old : SymTy}
    (hlook : t.read? Ω = some (.sym σ τ_old))
    (hHoleTyped : ExpandSymHoleTyped sc Ω wit t τ_old) :
    ExpandAdtHoleTyMatchHyp sc γt γf fr Ω env_exec wit extPin t τ_old (.sym σ τ_old) := by
  iintro H; isplitr
  · ipureintro; intro τ_h hcase
    have hh := hHoleTyped (.sym σ τ_old) τ_h hlook ⟨σ, rfl⟩ hcase
    exact ⟨hh.1, fun _ _ => hh.2⟩
  · iexact H

abbrev ExpandAdtSymBEntryReadyHyp {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) {γt : LLBCThreadId}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (t : SymLoanTarget) (σ : SymId) (ty_old : SymTy) (var? : Option (VariantId × Int))
    (subTys : List SymTy) : Prop :=
  StateWF krate sc.opaqueAdts sc.ext Ω →
  t.read? Ω = some (.symB σ ty_old) →
  SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
    Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
  SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
  SymBExpandEntryReady sc.env Ω wit.Γ_symB σ ty_old var? subTys

abbrev ExpandAdtSlotResTupleReadyHyp {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (extPin : CharonExtPinHook T GF sc)
    (wit : CharonStateWit sc γt Ω env_exec) (t : SymLoanTarget) (σ : SymId)
    (elemTys : List SymTy) (σs : List SymId) (a_tup : sc.ctx.carrier (.tuple elemTys)) : Prop :=
  CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
    ∃ (slotRes' : SlotResMap sc.ctx GF) (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')),
      ⌜(∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = wit.slotRes k τ a) ∧
       SlotResEraseCoherent sc.ctx slotRes' wit.L wit.U (· ∈ Ω₁.allLoans) ∧
       ExpandAdtTupleSlotRes sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U Ω₁.abs
         σ σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup)⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin

abbrev ExpandAdtSlotResAdtReadyHyp {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (extPin : CharonExtPinHook T GF sc)
    (wit : CharonStateWit sc γt Ω env_exec) (t : SymLoanTarget) (σ : SymId)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (var? : Option (VariantId × Int)) (fieldTys : List SymTy) (σs : List SymId)
    (a_adt : sc.ctx.carrier (.adt id rs ts cs trs)) : Prop :=
  CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
    ∃ (slotRes' : SlotResMap sc.ctx GF) (origTup : rightProdType (fieldTys.map sc.ctx.carrier))
      (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')),
      ⌜(∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = wit.slotRes k τ a) ∧
       SlotResEraseCoherent sc.ctx slotRes' wit.L wit.U (· ∈ Ω₁.allLoans) ∧
       match var? with
       | none =>
         sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some origTup ∧
         ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U
           Ω₁.abs σ id rs ts cs trs none fieldTys origTup σs
       | some (vid, _) =>
         ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨fieldTys, origTup⟩) ∧
         ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U
           Ω₁.abs σ id rs ts cs trs (some vid) fieldTys origTup σs⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin

end ReorgSoundExpandAdtInShrSec

end Aeneas.IrisWP
