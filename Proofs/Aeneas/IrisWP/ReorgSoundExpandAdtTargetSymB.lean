/-
  Phase-2 Wave-3B Branch-3 `.sym` & `.symB` Wand Builders (`Aeneas.IrisWP.ReorgSoundExpandAdtTargetSymB`,
  companion to `ReorgSoundExpandAdtTarget` for Milestone `M49a`).

  Exports:
  - `anonBranch3_wand_replace_of_sym` (plain `.sym σ τ_old ↦ w`)
  - `EnvBindsRightProd`, `EnvBindsRightProd_of_bindSymsRightProd`, `EnvBindsRightProd_of_bindSymPairsTyped`
  - `anonBranch3_wand_replace_of_symB` (borrow-bearing `.symB σ ty_old ↦ w` for `.box`, `.tuple`, struct `.adt`, & 1-variant enum `.adt`)
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtTarget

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

section ReorgSoundExpandAdtTargetSymBSec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sb_containsSymTy_containsSym {σ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ τ₀ v) : v.containsSym σ = true := by
  induction h with
  | sym => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hf, ih⟩

theorem sb_hasNoSymB_imp_containsSymB_false {v : SymVal} (h : v.hasNoSymB = true) (s : SymId) :
    v.containsSymB s = false := by
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hfb : f.hasNoSymB = true := by
      cases hc : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hc] at this
    simpa using ih f hf hfb
  | _ => simp [SymVal.containsSymB]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sb_mem_symBsInCtx_implies_mem_symsInCtx {s : SymId} :
    ∀ C : SymValCtx, s ∈ symBsInCtx C → s ∈ symsInCtx C
  | .hole, h => by simp [symBsInCtx, collectInCtx] at h
  | .box C, h | .borrowMut _ C, h | .loanShr _ C, h =>
    by simpa [symBsInCtx, symsInCtx, collectInCtx] using sb_mem_symBsInCtx_implies_mem_symsInCtx C h
  | .tuple pre C post, h | .variant _ _ _ pre C post, h | .array _ pre C post, h | .slice _ pre C post, h => by
    simp only [symBsInCtx, symsInCtx, collectInCtx, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with (⟨f, hf, hm⟩ | hC) | ⟨f, hf, hm⟩
    · exact Or.inl (Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr (val_containsSym_of_containsSymB f ((mem_symBsInVal_iff s f).mp hm))⟩)
    · exact Or.inl (Or.inr (sb_mem_symBsInCtx_implies_mem_symsInCtx C hC))
    · exact Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr (val_containsSym_of_containsSymB f ((mem_symBsInVal_iff s f).mp hm))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_symB_get_some {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {σ : SymId} {τ_old : SymTy} (hns : ∀ el, τ_old ≠ .slice el) :
    ∀ {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.symB σ τ_old) τ a →
      ∃ a_old : ctx.carrier τ_old, vals σ τ_old = some a_old
  | .pattern _ _, _, .pattern hb _ => evalSymVal_symB_get_some hns hb
  | _, _, .symB hg _ _ => ⟨_, hg⟩
  | _, _, .symBSliceAsArray _ _ _ => absurd rfl (hns _)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sb_structAdtFields?_enum {opaqueAdts : List TypeDeclId} {aliasFuel : Nat}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {fieldTys : List SymTy}
    (hf : structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel = some (some (vid, disc), fieldTys)) :
    ∃ vd, enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) aliasFuel = some (vd, fieldTys) :=
  structAdtFields?_to_enumAdtVariantFields? hf

theorem tgt_OwnValShrOnly_eq_emp_of_isPlain (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy), v.isPlain = true →
      OwnValShrOnly env L Γ_symB S γt F v τ ⊣⊢@{IProp GF} iprop(emp) := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' τ', ownValShrOnlyCore env L Γ_symB S γt true F' f τ' ⊣⊢@{IProp GF} iprop(emp)) →
      ownValShrOnlyListCore env L Γ_symB S γt true F k fs τs ⊣⊢@{IProp GF} iprop(emp) := by
    intro F k fs; induction fs generalizing k with
    | nil => intro τs _; cases τs <;> rw [ownValShrOnlyListCore.eq_def] <;> exact .rfl
    | cons f fs ih =>
      intro τs h; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def]; dsimp only
        exact (BI.sep_congr (h f (.head _) (F.atIdx k) t) (ih (k + 1) ts fun z hz => h z (.tail _ hz))).trans BI.emp_sep
  intro F v τ hp; unfold OwnValShrOnly
  induction v using SymVal.ind generalizing F τ with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => rw [ownValShrOnlyCore.eq_def]; exact .rfl
  | box _ ih =>
    rw [ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | box i => exact ih F.atInner i (by simpa [SymVal.isPlain] using hp)
    | _ => exact .rfl
  | tuple fs ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | tuple τs => exact hlist F 0 fs τs fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | adt id rs ts cs trs =>
      dsimp only
      cases structFieldSymTys? env.krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys => exact hlist F 0 fs fTys fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | _ => exact .rfl
  | variant tyId vid disc fs ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | adt _ rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => exact .rfl | some vTys => exact hlist F 0 fs vTys fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
      · exact .rfl
    | _ => exact .rfl
  | array _ es ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | array _ _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | _ => exact .rfl
  | slice _ es ih =>
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | slice _ | array _ _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hp ⟨f, hf⟩)
    | _ => exact .rfl
  | symB _ _ | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp [SymVal.isPlain] at hp

theorem tgt_ownSymBInnerShrOnlyCore_congr_symB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      ownSymBInnerShrOnlyCore env L Γ₁ S γt s v τ = ownSymBInnerShrOnlyCore env L Γ₂ S γt s v τ := by
  have hlist : ∀ (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' τ', ownValShrOnlyCore env L Γ₁ S γt allowSymB F' f τ' = ownValShrOnlyCore env L Γ₂ S γt allowSymB F' f τ') →
      ownValShrOnlyListCore env L Γ₁ S γt allowSymB F k fs τs = ownValShrOnlyListCore env L Γ₂ S γt allowSymB F k fs τs := by
    intro allowSymB F k fs; induction fs generalizing k with
    | nil => intro τs _; cases τs <;> rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
    | cons f fs ih =>
      intro τs h; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
      | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
        rw [h f (.head _) (F.atIdx k) t, ih (k + 1) ts fun z hz => h z (.tail _ hz)]
  have hfalse : ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      ownValShrOnlyCore env L Γ₁ S γt false F v τ = ownValShrOnlyCore env L Γ₂ S γt false F v τ := by
    intro F v τ; induction v using SymVal.ind generalizing F τ with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    | symB _ _ =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; simp only [Bool.false_eq_true, ↓reduceDIte]
    | loanShr ℓ _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none => exact ih F.atInner τ
      | some e =>
        by_cases ho : e.ownsSnap = true
        · simp only [ho, ↓reduceIte]
        · simp only [ho]; exact ih F.atInner τ
    | box _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | box i => exact ih F.atInner i
      | _ => rfl
    | borrowMut _ _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ i kd => cases kd with | Shared => rfl | Mut => exact ih F.atInner i
      | _ => rfl
    | tuple fs ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | tuple τs => exact hlist false F 0 fs τs ih
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? env.krate id rs ts cs trs with
        | none => rfl | some fTys => exact hlist false F 0 fs fTys ih
      | _ => rfl
    | variant tyId vid disc fs ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | adt id rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact hlist false F 0 fs vTys ih
        · rfl
      | _ => rfl
    | array _ es ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | array el _ => exact hlist false F 0 es _ ih
      | _ => rfl
    | slice _ es ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | slice el | array el _ => exact hlist false F 0 es _ ih
      | _ => rfl
  intro s; induction s using SymBInnerSnap.ind with
  | none => intros; rw [ownSymBInnerShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro v τ; rw [ownSymBInnerShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ i kd => cases kd with | Mut => rfl | Shared => dsimp only; rw [hfalse F_in v_in i, ih v_in i]
    | _ => rfl
  | fields ss ih =>
    have hlistI : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ f₀ t₀, ownSymBInnerShrOnlyCore env L Γ₁ S γt x f₀ t₀ = ownSymBInnerShrOnlyCore env L Γ₂ S γt x f₀ t₀) →
        ownSymBInnerShrOnlyListCore env L Γ₁ S γt xs fs τs = ownSymBInnerShrOnlyListCore env L Γ₂ S γt xs fs τs := by
      intro xs; induction xs with | nil => intros; rw [ownSymBInnerShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def] | cons x xs ihx =>
        intro fs τs hx; cases fs <;> cases τs <;> rw [ownSymBInnerShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]
        dsimp only; rw [hx x (.head _) _ _, ihx _ _ fun y hy => hx y (.tail _ hy)]
    intro v τ; rw [ownSymBInnerShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]; dsimp only
    cases v with
    | box _ =>
      cases ovsStripPatternsCore τ with
      | box _ => dsimp only; cases ss with | nil => rfl | cons s tl => cases tl with | nil => exact ih s (.head _) _ _ | cons _ _ => rfl
      | _ => rfl
    | borrowMut _ _ =>
      cases ovsStripPatternsCore τ with
      | ref _ _ kd =>
        cases kd with
        | Shared => rfl
        | Mut => dsimp only; cases ss with | nil => rfl | cons s tl => cases tl with | nil => exact ih s (.head _) _ _ | cons _ _ => rfl
      | _ => rfl
    | tuple _ =>
      cases ovsStripPatternsCore τ with
      | tuple _ => dsimp only; split <;> first | exact hlistI ss _ _ ih | rfl
      | adt _ _ _ _ _ =>
        dsimp only
        cases structFieldSymTys? env.krate _ _ _ _ _ with
        | none => rfl
        | some _ => dsimp only; split <;> first | exact hlistI ss _ _ ih | rfl
      | _ => rfl
    | variant _ _ _ _ =>
      cases ovsStripPatternsCore τ with
      | adt _ _ _ _ _ =>
        dsimp only; split
        · cases enumVariantFieldSymTys? env.krate _ _ _ _ _ _ _ with
          | none => rfl
          | some _ => dsimp only; split <;> first | exact hlistI ss _ _ ih | rfl
        · rfl
      | _ => rfl
    | array _ _ =>
      cases ovsStripPatternsCore τ with
      | array _ _ => dsimp only; split <;> first | exact hlistI ss _ _ ih | rfl
      | _ => rfl
    | slice _ _ =>
      cases ovsStripPatternsCore τ with
      | slice _ => dsimp only; split <;> first | exact hlistI ss _ _ ih | rfl
      | array _ _ => dsimp only; split <;> first | exact hlistI ss _ _ ih | rfl
      | _ => rfl
    | _ => rfl

theorem tgt_ownValShrOnlyCore_congr_symB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (allowSymB : Bool) (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      (allowSymB = true → ∀ s, v.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
      ownValShrOnlyCore env L Γ₁ S γt allowSymB F v τ = ownValShrOnlyCore env L Γ₂ S γt allowSymB F v τ := by
  have hlist : ∀ (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' τ', ownValShrOnlyCore env L Γ₁ S γt allowSymB F' f τ' = ownValShrOnlyCore env L Γ₂ S γt allowSymB F' f τ') →
      ownValShrOnlyListCore env L Γ₁ S γt allowSymB F k fs τs = ownValShrOnlyListCore env L Γ₂ S γt allowSymB F k fs τs := by
    intro allowSymB F k fs; induction fs generalizing k with
    | nil => intro τs _; cases τs <;> rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
    | cons f fs ih =>
      intro τs h; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
      | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
        rw [h f (.head _) (F.atIdx k) t, ih (k + 1) ts fun z hz => h z (.tail _ hz)]
  have hfalse : ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      ownValShrOnlyCore env L Γ₁ S γt false F v τ = ownValShrOnlyCore env L Γ₂ S γt false F v τ := by
    intro F v τ; induction v using SymVal.ind generalizing F τ with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    | symB _ _ =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; simp only [Bool.false_eq_true, ↓reduceDIte]
    | loanShr ℓ _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none => exact ih F.atInner τ
      | some e =>
        by_cases ho : e.ownsSnap = true
        · simp only [ho, ↓reduceIte]
        · simp only [ho]; exact ih F.atInner τ
    | box _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | box i => exact ih F.atInner i
      | _ => rfl
    | borrowMut _ _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ i kd => cases kd with | Shared => rfl | Mut => exact ih F.atInner i
      | _ => rfl
    | tuple fs ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | tuple τs => exact hlist false F 0 fs τs ih
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? env.krate id rs ts cs trs with
        | none => rfl | some fTys => exact hlist false F 0 fs fTys ih
      | _ => rfl
    | variant tyId vid disc fs ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | adt id rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact hlist false F 0 fs vTys ih
        · rfl
      | _ => rfl
    | array _ es ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | array el _ => exact hlist false F 0 es _ ih
      | _ => rfl
    | slice _ es ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | slice el | array el _ => exact hlist false F 0 es _ ih
      | _ => rfl
  intro allowSymB F v τ hΓ; cases allowSymB with | false => exact hfalse F v τ | true =>
    induction v using SymVal.ind generalizing F τ with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    | symB σ _ =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, hΓ rfl σ (by simp [SymVal.containsSymB])]
      cases Γ₂.get? σ with | none => rfl | some e => dsimp only; rw [hfalse e.fracMap e.valSym τ, tgt_ownSymBInnerShrOnlyCore_congr_symB env L Γ₁ Γ₂ S γt e.inner e.valSym e.origTy]
    | loanShr ℓ _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none => exact ih F.atInner τ fun _ s hs => hΓ rfl s (by simpa [SymVal.containsSymB] using hs)
      | some e =>
        by_cases ho : e.ownsSnap = true
        · simp only [ho, ↓reduceIte]
        · simp only [ho]; exact ih F.atInner τ fun _ s hs => hΓ rfl s (by simpa [SymVal.containsSymB] using hs)
    | box _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | box i => exact ih F.atInner i fun _ s hs => hΓ rfl s (by simpa [SymVal.containsSymB] using hs)
      | _ => rfl
    | borrowMut _ _ ih =>
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ i kd => cases kd with | Shared => rfl | Mut => exact ih F.atInner i fun _ s hs => hΓ rfl s (by simpa [SymVal.containsSymB] using hs)
      | _ => rfl
    | tuple fs ih =>
      have hm : ∀ f ∈ fs, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hΓ rfl s (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | tuple τs => exact hlist true F 0 fs τs fun f hf F' τ' => ih f hf F' τ' fun _ => hm f hf
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? env.krate id rs ts cs trs with
        | none => rfl | some fTys => exact hlist true F 0 fs fTys fun f hf F' τ' => ih f hf F' τ' fun _ => hm f hf
      | _ => rfl
    | variant tyId vid disc fs ih =>
      have hm : ∀ f ∈ fs, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hΓ rfl s (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | adt id rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact hlist true F 0 fs vTys fun f hf F' τ' => ih f hf F' τ' fun _ => hm f hf
        · rfl
      | _ => rfl
    | array _ es ih =>
      have hm : ∀ f ∈ es, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hΓ rfl s (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | array el _ => exact hlist true F 0 es _ fun f hf F' τ' => ih f hf F' τ' fun _ => hm f hf
      | _ => rfl
    | slice _ es ih =>
      have hm : ∀ f ∈ es, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hΓ rfl s (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | slice el | array el _ => exact hlist true F 0 es _ fun f hf F' τ' => ih f hf F' τ' fun _ => hm f hf
      | _ => rfl

private theorem ownValShrOnlyCore_allowSymB_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy), v.hasNoSymB = true →
      ownValShrOnlyCore env L Γ_symB S γt true F v τ = ownValShrOnlyCore env L Γ_symB S γt false F v τ := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' τ', ownValShrOnlyCore env L Γ_symB S γt true F' f τ' = ownValShrOnlyCore env L Γ_symB S γt false F' f τ') →
      ownValShrOnlyListCore env L Γ_symB S γt true F k fs τs = ownValShrOnlyListCore env L Γ_symB S γt false F k fs τs := by
    intro F k fs; induction fs generalizing k with
    | nil => intro τs _; cases τs <;> rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
    | cons f fs ih =>
      intro τs h; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
      | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
        rw [h f (.head _) (F.atIdx k) t, ih (k + 1) ts fun z hz => h z (.tail _ hz)]
  intro F v τ hnb; induction v using SymVal.ind generalizing F τ with
  | symB _ _ => simp [SymVal.hasNoSymB] at hnb
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
  | loanShr ℓ _ ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases S.get? (L ℓ) with
    | none => exact ih F.atInner τ (by simpa [SymVal.hasNoSymB] using hnb)
    | some e =>
      by_cases ho : e.ownsSnap = true
      · simp only [ho, ↓reduceIte]
      · simp only [ho]; exact ih F.atInner τ (by simpa [SymVal.hasNoSymB] using hnb)
  | box _ ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | box i => exact ih F.atInner i (by simpa [SymVal.hasNoSymB] using hnb)
    | _ => rfl
  | borrowMut _ _ ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ i kd => cases kd with | Shared => rfl | Mut => exact ih F.atInner i (by simpa [SymVal.hasNoSymB] using hnb)
    | _ => rfl
  | tuple fs ih =>
    have hm : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb; cases hb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | tuple τs => exact hlist F 0 fs τs fun f hf F' τ' => ih f hf F' τ' (hm f hf)
    | adt id rs ts cs trs =>
      dsimp only
      cases structFieldSymTys? env.krate id rs ts cs trs with
      | none => rfl | some fTys => exact hlist F 0 fs fTys fun f hf F' τ' => ih f hf F' τ' (hm f hf)
    | _ => rfl
  | variant tyId vid disc fs ih =>
    have hm : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb; cases hb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | adt id rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => rfl | some vTys => exact hlist F 0 fs vTys fun f hf F' τ' => ih f hf F' τ' (hm f hf)
      · rfl
    | _ => rfl
  | array _ es ih =>
    have hm : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb; cases hb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | array el _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hm f hf)
    | _ => rfl
  | slice _ es ih =>
    have hm : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb; cases hb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | slice el | array el _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hm f hf)
    | _ => rfl

theorem ownValShrOnly_replaceInCtx_symB_wand (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {v₁ v₂ : SymVal} :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy),
      (∀ s, s ∈ symBsInCtx C → Γ₁.get? s = Γ₂.get? s) →
      (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C τ = some τ_sub⌝ -∗
        OwnValShrOnly env L Γ₁ S γt (F.atCtx C) v₁ τ_sub -∗ OwnValShrOnly env L Γ₂ S γt (F.atCtx C) v₂ τ_sub) -∗
      OwnValShrOnly env L Γ₁ S γt F (C.plug v₁) τ -∗ OwnValShrOnly env L Γ₂ S γt F (C.plug v₂) τ := by
  have hlist_go : ∀ (F : BorShrFracMap) (k : Nat) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (τs : List SymTy),
      (∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
      (∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
      (∀ t_mid, ⌜τs[pre.length]? = some t_mid⌝ -∗
        OwnValShrOnly env L Γ₁ S γt (F.atIdx (k + pre.length)) (C_i.plug v₁) t_mid -∗
          OwnValShrOnly env L Γ₂ S γt (F.atIdx (k + pre.length)) (C_i.plug v₂) t_mid) -∗
      ownValShrOnlyListCore env L Γ₁ S γt true F k (pre ++ C_i.plug v₁ :: post) τs -∗
      ownValShrOnlyListCore env L Γ₂ S γt true F k (pre ++ C_i.plug v₂ :: post) τs := by
    intro F k pre C_i post τs hpre hpost; induction pre generalizing k τs with
    | nil =>
      cases τs with
      | nil => simp only [List.nil_append, ownValShrOnlyListCore.eq_def]; iintro _ H; iexact H
      | cons t ts =>
        simp only [List.nil_append]; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
        iintro Hih ⟨Ht, Hrest⟩
        isplitl [Hih Ht]
        · ihave Ht' : OwnValShrOnly env L Γ₁ S γt (F.atIdx (k + ([] : List SymVal).length)) (C_i.plug v₁) t $$ [Ht]
          · unfold OwnValShrOnly; iexact Ht
          ihave Ht'' := Hih $$ %t %rfl Ht'
          irevert Ht''; unfold OwnValShrOnly; iintro Ht''; iexact Ht''
        · suffices hsuf : ∀ (post' : List SymVal) (k' : Nat) (ts' : List SymTy),
              (∀ f ∈ post', ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
              ownValShrOnlyListCore env L Γ₁ S γt true F k' post' ts' ⊢@{IProp GF}
                ownValShrOnlyListCore env L Γ₂ S γt true F k' post' ts' by
            iapply (hsuf post (k + 1) ts hpost); iexact Hrest
          intro post'; induction post' with
          | nil => intro k' ts' _; cases ts' <;> rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def] <;> try exact .rfl
          | cons q qs ihq =>
            intro k' ts' hp; cases ts' with
            | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
            | cons t' ts'' =>
              rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
              rw [tgt_ownValShrOnlyCore_congr_symB env L Γ₁ Γ₂ S γt true _ q t' (fun _ => hp q (.head _))]
              exact BI.sep_mono .rfl (ihq (k' + 1) ts'' fun z hz => hp z (.tail _ hz))
    | cons p ps ih =>
      cases τs with
      | nil => simp only [List.cons_append, ownValShrOnlyListCore.eq_def]; iintro _ H; iexact H
      | cons t ts =>
        simp only [List.cons_append]; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
        rw [tgt_ownValShrOnlyCore_congr_symB env L Γ₁ Γ₂ S γt true _ p t (fun _ => hpre p (.head _))]
        iintro Hih ⟨Hp, Htl⟩; isplitl [Hp]; · iexact Hp
        ihave Hhole : (∀ t_mid, ⌜ts[ps.length]? = some t_mid⌝ -∗
            OwnValShrOnly env L Γ₁ S γt (F.atIdx (k + 1 + ps.length)) (C_i.plug v₁) t_mid -∗
            OwnValShrOnly env L Γ₂ S γt (F.atIdx (k + 1 + ps.length)) (C_i.plug v₂) t_mid) $$ [Hih]
        · iintro %t_mid %hm Ht
          have heq : (k + 1) + ps.length = k + (ps.length + 1) := by omega
          irevert Ht; rw [heq]; iintro Ht; iapply Hih $$ %t_mid [] Ht; ipureintro; simpa using hm
        ihave H2 := (ih (k + 1) ts (fun z hz => hpre z (.tail _ hz))) $$ Hhole Htl
        iexact H2
  intro C; induction C with
  | hole => intro F τ _; rw [BorShrFracMap.atCtx_hole]; simp only [SymValCtx.plug]; iintro Hh H1; iapply Hh $$ %τ [] H1; ipureintro; rfl
  | box C_i ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases hs : ovsStripPatternsCore τ with
    | box i =>
      dsimp only; iintro Hh H1
      have hF_eq : F.atInner.atCtx C_i = F.atCtx (.box C_i) := (BorShrFracMap.atCtx_box C_i F).symm
      ihave Hhole : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i i = some τ_sub⌝ -∗
          OwnValShrOnly env L Γ₁ S γt (F.atInner.atCtx C_i) v₁ τ_sub -∗
          OwnValShrOnly env L Γ₂ S γt (F.atInner.atCtx C_i) v₂ τ_sub) $$ [Hh]
      · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
        iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hτ]
      ihave H1' : OwnValShrOnly env L Γ₁ S γt F.atInner (C_i.plug v₁) i $$ [H1]
      · unfold OwnValShrOnly; iexact H1
      ihave H2 := (ih F.atInner i (by simpa [symBsInCtx, collectInCtx] using hctx)) $$ Hhole H1'
      irevert H2; unfold OwnValShrOnly; iintro H2; iexact H2
    | _ => dsimp only; iintro _ H1; iexact H1
  | borrowMut _ C_i ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases hs : ovsStripPatternsCore τ with
    | ref _ i kd => cases kd with
      | Shared => dsimp only; iintro _ H1; iexact H1
      | Mut =>
        dsimp only; iintro Hh H1
        have hF_eq : F.atInner.atCtx C_i = F.atCtx (.borrowMut ‹_› C_i) := (BorShrFracMap.atCtx_borrowMut _ C_i F).symm
        ihave Hhole : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i i = some τ_sub⌝ -∗
            OwnValShrOnly env L Γ₁ S γt (F.atInner.atCtx C_i) v₁ τ_sub -∗
            OwnValShrOnly env L Γ₂ S γt (F.atInner.atCtx C_i) v₂ τ_sub) $$ [Hh]
        · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
          iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hτ]
        ihave H1' : OwnValShrOnly env L Γ₁ S γt F.atInner (C_i.plug v₁) i $$ [H1]
        · unfold OwnValShrOnly; iexact H1
        ihave H2 := (ih F.atInner i (by simpa [symBsInCtx, collectInCtx] using hctx)) $$ Hhole H1'
        irevert H2; unfold OwnValShrOnly; iintro H2; iexact H2
    | _ => dsimp only; iintro _ H1; iexact H1
  | loanShr ℓ C_i ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases S.get? (L ℓ) with
    | none =>
      dsimp only; iintro Hh H1
      have hF_eq : F.atInner.atCtx C_i = F.atCtx (.loanShr ℓ C_i) := (BorShrFracMap.atCtx_loanShr ℓ C_i F).symm
      ihave Hhole : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i τ = some τ_sub⌝ -∗
          OwnValShrOnly env L Γ₁ S γt (F.atInner.atCtx C_i) v₁ τ_sub -∗
          OwnValShrOnly env L Γ₂ S γt (F.atInner.atCtx C_i) v₂ τ_sub) $$ [Hh]
      · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
        iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hτ]
      ihave H1' : OwnValShrOnly env L Γ₁ S γt F.atInner (C_i.plug v₁) τ $$ [H1]
      · unfold OwnValShrOnly; iexact H1
      ihave H2 := (ih F.atInner τ (by simpa [symBsInCtx, collectInCtx] using hctx)) $$ Hhole H1'
      irevert H2; unfold OwnValShrOnly; iintro H2; iexact H2
    | some e =>
      dsimp only; by_cases ho : e.ownsSnap = true
      · simp only [ho, ↓reduceIte]; iintro _ H1; iexact H1
      · simp only [Bool.eq_false_iff.mpr ho, Bool.false_eq_true, ↓reduceIte]; iintro Hh H1
        have hF_eq : F.atInner.atCtx C_i = F.atCtx (.loanShr ℓ C_i) := (BorShrFracMap.atCtx_loanShr ℓ C_i F).symm
        ihave Hhole : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i τ = some τ_sub⌝ -∗
            OwnValShrOnly env L Γ₁ S γt (F.atInner.atCtx C_i) v₁ τ_sub -∗
            OwnValShrOnly env L Γ₂ S γt (F.atInner.atCtx C_i) v₂ τ_sub) $$ [Hh]
        · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
          iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hτ]
        ihave H1' : OwnValShrOnly env L Γ₁ S γt F.atInner (C_i.plug v₁) τ $$ [H1]
        · unfold OwnValShrOnly; iexact H1
        ihave H2 := (ih F.atInner τ (by simpa [symBsInCtx, collectInCtx] using hctx)) $$ Hhole H1'
        irevert H2; unfold OwnValShrOnly; iintro H2; iexact H2
  | tuple pre C_i post ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    have hp1 : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩)
    have hp2 : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩))
    have hc : ∀ s ∈ symBsInCtx C_i, Γ₁.get? s = Γ₂.get? s := fun s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
    have hF_eq : (F.atIdx (0 + pre.length)).atCtx C_i = F.atCtx (.tuple pre C_i post) := by
      simp only [Nat.zero_add]; exact (BorShrFracMap.atCtx_tuple pre C_i post F).symm
    cases hs : ovsStripPatternsCore τ with
    | tuple τs =>
      iintro Hh H1
      ihave Hhole : (∀ t_mid, ⌜τs[pre.length]? = some t_mid⌝ -∗
          OwnValShrOnly env L Γ₁ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₁) t_mid -∗
          OwnValShrOnly env L Γ₂ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₂) t_mid) $$ [Hh]
      · iintro %t_mid %hm Ht
        ihave Hsub : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i t_mid = some τ_sub⌝ -∗
            OwnValShrOnly env L Γ₁ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₁ τ_sub -∗
            OwnValShrOnly env L Γ₂ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₂ τ_sub) $$ [Hh]
        · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
          iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hm, hτ]
        iapply (ih (F.atIdx (0 + pre.length)) t_mid hc) $$ Hsub Ht
      iapply (hlist_go F 0 pre C_i post τs hp1 hp2) $$ Hhole H1
    | adt id rs ts cs trs =>
      dsimp only
      cases hst : structFieldSymTys? env.krate id rs ts cs trs with
      | none => iintro _ H1; iexact H1
      | some fTys =>
        iintro Hh H1
        ihave Hhole : (∀ t_mid, ⌜fTys[pre.length]? = some t_mid⌝ -∗
            OwnValShrOnly env L Γ₁ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₁) t_mid -∗
            OwnValShrOnly env L Γ₂ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₂) t_mid) $$ [Hh]
        · iintro %t_mid %hm Ht
          ihave Hsub : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i t_mid = some τ_sub⌝ -∗
              OwnValShrOnly env L Γ₁ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₁ τ_sub -∗
              OwnValShrOnly env L Γ₂ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₂ τ_sub) $$ [Hh]
          · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
            iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hst, hm, hτ]
          iapply (ih (F.atIdx (0 + pre.length)) t_mid hc) $$ Hsub Ht
        iapply (hlist_go F 0 pre C_i post fTys hp1 hp2) $$ Hhole H1
    | _ => iintro _ H1; iexact H1
  | variant tyId vid disc pre C_i post ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    have hp1 : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩)
    have hp2 : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩))
    have hc : ∀ s ∈ symBsInCtx C_i, Γ₁.get? s = Γ₂.get? s := fun s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
    have hF_eq : (F.atIdx (0 + pre.length)).atCtx C_i = F.atCtx (.variant tyId vid disc pre C_i post) := by
      simp only [Nat.zero_add]; exact (BorShrFracMap.atCtx_variant tyId vid disc pre C_i post F).symm
    cases hs : ovsStripPatternsCore τ with
    | adt id rs ts cs trs =>
      dsimp only; by_cases ht : (tyId == id) = true
      · simp only [ht, ↓reduceIte]
        rcases beq_iff_eq.mp ht with rfl
        cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => iintro _ H1; iexact H1
        | some vTys =>
          iintro Hh H1
          ihave Hhole : (∀ t_mid, ⌜vTys[pre.length]? = some t_mid⌝ -∗
              OwnValShrOnly env L Γ₁ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₁) t_mid -∗
              OwnValShrOnly env L Γ₂ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₂) t_mid) $$ [Hh]
          · iintro %t_mid %hm Ht
            ihave Hsub : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i t_mid = some τ_sub⌝ -∗
                OwnValShrOnly env L Γ₁ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₁ τ_sub -∗
                OwnValShrOnly env L Γ₂ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₂ τ_sub) $$ [Hh]
            · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
              iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hen, hm, hτ]
            iapply (ih (F.atIdx (0 + pre.length)) t_mid hc) $$ Hsub Ht
          iapply (hlist_go F 0 pre C_i post vTys hp1 hp2) $$ Hhole H1
      · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]; iintro _ H1; iexact H1
    | _ => iintro _ H1; iexact H1
  | array elTy pre C_i post ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    have hp1 : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩)
    have hp2 : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩))
    have hc : ∀ s ∈ symBsInCtx C_i, Γ₁.get? s = Γ₂.get? s := fun s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
    have hF_eq : (F.atIdx (0 + pre.length)).atCtx C_i = F.atCtx (.array elTy pre C_i post) := by
      simp only [Nat.zero_add]; exact (BorShrFracMap.atCtx_array elTy pre C_i post F).symm
    cases hs : ovsStripPatternsCore τ with
    | array el _ =>
      simp only [List.length_append, List.length_cons]
      iintro Hh H1
      ihave Hhole : (∀ t_mid, ⌜(List.replicate (pre.length + (post.length + 1)) el)[pre.length]? = some t_mid⌝ -∗
          OwnValShrOnly env L Γ₁ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₁) t_mid -∗
          OwnValShrOnly env L Γ₂ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₂) t_mid) $$ [Hh]
      · iintro %t_mid %hm Ht
        have hget : (List.replicate (pre.length + (post.length + 1)) el)[pre.length]? = some el := by simp
        rw [hget] at hm; injection hm with he_m; subst he_m
        ihave Hsub : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i el = some τ_sub⌝ -∗
            OwnValShrOnly env L Γ₁ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₁ τ_sub -∗
            OwnValShrOnly env L Γ₂ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₂ τ_sub) $$ [Hh]
        · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
          iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hτ]
        iapply (ih (F.atIdx (0 + pre.length)) el hc) $$ Hsub Ht
      iapply (hlist_go F 0 pre C_i post (List.replicate (pre.length + (post.length + 1)) el) hp1 hp2) $$ Hhole H1
    | _ => iintro _ H1; iexact H1
  | slice elTy pre C_i post ih =>
    intro F τ hctx; unfold OwnValShrOnly
    rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    have hp1 : ∀ f ∈ pre, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩)
    have hp2 : ∀ f ∈ post, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s := fun f hf s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symBsInVal_iff s f).mpr hs⟩))
    have hc : ∀ s ∈ symBsInCtx C_i, Γ₁.get? s = Γ₂.get? s := fun s hs => hctx s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
    have hF_eq : (F.atIdx (0 + pre.length)).atCtx C_i = F.atCtx (.slice elTy pre C_i post) := by
      simp only [Nat.zero_add]; exact (BorShrFracMap.atCtx_slice elTy pre C_i post F).symm
    cases hs : ovsStripPatternsCore τ with
    | slice el | array el _ =>
      simp only [List.length_append, List.length_cons]
      iintro Hh H1
      ihave Hhole : (∀ t_mid, ⌜(List.replicate (pre.length + (post.length + 1)) el)[pre.length]? = some t_mid⌝ -∗
          OwnValShrOnly env L Γ₁ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₁) t_mid -∗
          OwnValShrOnly env L Γ₂ S γt (F.atIdx (0 + pre.length)) (C_i.plug v₂) t_mid) $$ [Hh]
      · iintro %t_mid %hm Ht
        have hget : (List.replicate (pre.length + (post.length + 1)) el)[pre.length]? = some el := by simp
        rw [hget] at hm; injection hm with he_m; subst he_m
        ihave Hsub : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C_i el = some τ_sub⌝ -∗
            OwnValShrOnly env L Γ₁ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₁ τ_sub -∗
            OwnValShrOnly env L Γ₂ S γt ((F.atIdx (0 + pre.length)).atCtx C_i) v₂ τ_sub) $$ [Hh]
        · iintro %τ_sub %hτ Hv; irevert Hv; rw [hF_eq]; unfold OwnValShrOnly; iintro Hv
          iapply Hh $$ %τ_sub [] Hv; ipureintro; simp [symValCtxHoleTy?, hs, hτ]
        iapply (ih (F.atIdx (0 + pre.length)) el hc) $$ Hsub Ht
      iapply (hlist_go F 0 pre C_i post (List.replicate (pre.length + (post.length + 1)) el) hp1 hp2) $$ Hhole H1
    | _ => iintro _ H1; iexact H1

theorem ownValShrOnly_replaceInCtx_symB_gen (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {v₁ v₂ : SymVal} :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy),
      (∀ s, s ∈ symBsInCtx C → Γ₁.get? s = Γ₂.get? s) →
      (∀ F₀ τ_sub, symValCtxHoleTy? env.krate C τ = some τ_sub →
        OwnValShrOnly env L Γ₁ S γt F₀ v₁ τ_sub ⊢@{IProp GF} OwnValShrOnly env L Γ₂ S γt F₀ v₂ τ_sub) →
      OwnValShrOnly env L Γ₁ S γt F (C.plug v₁) τ ⊢@{IProp GF} OwnValShrOnly env L Γ₂ S γt F (C.plug v₂) τ := by
  intro C F τ hctx hhole; iintro H1
  ihave Hhole : (∀ τ_sub, ⌜symValCtxHoleTy? env.krate C τ = some τ_sub⌝ -∗
      OwnValShrOnly env L Γ₁ S γt (F.atCtx C) v₁ τ_sub -∗ OwnValShrOnly env L Γ₂ S γt (F.atCtx C) v₂ τ_sub) $$ []
  · iintro %τ_sub %hτ Hv; iapply (hhole (F.atCtx C) τ_sub hτ); iexact Hv
  iapply (ownValShrOnly_replaceInCtx_symB_wand env L Γ₁ Γ₂ S γt C F τ hctx) $$ Hhole H1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sb_val_noLoansBorrows_props : ∀ (v : SymVal),
    v.hasLoans = false → v.hasBorrows = false →
    ∀ (ℓ : LLBC.Loan), v.containsLoan ℓ = false ∧ v.containsLoanShr ℓ = false ∧
      v.containsBorrowShrRes ℓ = false ∧ v.containsBorrowMut ℓ = false := by
  intro v hnl hnb ℓ
  induction v using SymVal.ind with
  | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hnl
  | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ => simp [SymVal.hasBorrows] at hnb
  | borrowFake _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ | symB _ _ | bot _ | ignored _ =>
    exact ⟨by simp [SymVal.containsLoan], by simp [SymVal.containsLoanShr], by simp [SymVal.containsBorrowShrRes], by simp [SymVal.containsBorrowMut]⟩
  | box _ ih =>
    have h1 := ih (by simpa [SymVal.hasLoans] using hnl) (by simpa [SymVal.hasBorrows] using hnb)
    exact ⟨by simpa [SymVal.containsLoan] using h1.1, by simpa [SymVal.containsLoanShr] using h1.2.1,
      by simpa [SymVal.containsBorrowShrRes] using h1.2.2.1, by simpa [SymVal.containsBorrowMut] using h1.2.2.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hf_l : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hnl
      exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hf_b : ∀ f ∈ fs, f.hasBorrows = false := fun f hf => by
      rw [SymVal.hasBorrows, List.any_eq_false] at hnb
      exact Bool.eq_false_iff.mpr fun ht => hnb ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; simp [(ih f hf (hf_l f hf) (hf_b f hf)).1]
    · simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; simp [(ih f hf (hf_l f hf) (hf_b f hf)).2.1]
    · simp only [SymVal.containsBorrowShrRes, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; simp [(ih f hf (hf_l f hf) (hf_b f hf)).2.2.1]
    · simp only [SymVal.containsBorrowMut, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; simp [(ih f hf (hf_l f hf) (hf_b f hf)).2.2.2]

/-- Branch-3 `AnonBranch3WandTransport` builder for plain `.sym σ τ_old ↦ w` expansions. -/
theorem anonBranch3_wand_replace_of_sym {krate : Crate} {fd : FunDecl}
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
    (hw_pl : w.isPlain = true) (hw_nbd : boxDerefPtrPlacesInVal w = []) (hτ_ns : ∀ el, τ_old ≠ .slice el)
    (hnotSym : ∀ σ' τ', w ≠ .sym σ' τ')
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (h_hole : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ τ_old) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub) :
    AnonBranch3WandTransportStatUniq sc L γt slotRes slotRes' U Ω env_exec env' (.sym σ τ_old) w := by
  intro ℓ C_in τ_in v_l a_in hns_in hCin_syms hnot_ctx hev_c hsr_ℓ _ _ h_hole_erased; iintro Hw
  iintro %L'' %Γ'' %ΓB'' %S'' %valsB'' %F_w %⟨hL'', hsym'', hsymB'', huniq_stat''⟩ Hfrac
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
  have hno_in : ∀ ℓ₀, ctxEnclosesLoanShr ℓ₀ C_in = true → S''.ownsSnapFn (L'' ℓ₀) = false := fun ℓ₀ hl => by
    rw [ctxEnclosesLoanShr_false_of_not_inside C_in hns_in] at hl; cases hl
  icases (expand_focus_ctx_holeTy C_in (Γ''.copyKey σ_ghost σ) (ΓB''.renamePlainSym σ_ghost σ) γt F_w w τ_in v_l hno_in) $$ Hfrac_ev with ⟨%τ_sub, %v_sub, %hs_hole, Hsub, Hwand⟩
  obtain ⟨a_hole, hev_hole⟩ := evalSymVal_ctx_extract hbcoh C_in (.sym σ τ_old) hs_hole hev_c
  obtain ⟨a_old, hget_old⟩ := evalSymVal_sym_get_some hτ_ns hev_hole
  have heq_sub : τ_sub.eqUpToErasedRegions τ_old = true := h_hole_erased τ_sub hs_hole σ τ_old rfl
  have hres_sub : sc.env.resolve? τ_sub = some H_old := (hbcoh.hEraseRes (eadt_eqUpToErasedRegions_symm heq_sub)).symm.trans hres_old
  have hev_w_old : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_old a_old :=
    h_hole τ_old a_old (.sym hget_old ((eqUpToErasedRegions_iff τ_old τ_old).mpr rfl) rfl)
  let Γ_ev := Γ''.copyKey σ_ghost σ
  let ΓB_ev := ΓB''.renamePlainSym σ_ghost σ
  let valsB_ev := valsB''.copyKey σ_ghost σ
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
  have hBind_w : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev env'.vals s₀ τ₀ := fun s₀ τ₀ hs => by
    have hne_g : s₀ ≠ σ_ghost := fun h => by subst h; have := sb_containsSymTy_containsSym hs; rw [hng_w] at this; cases this
    have hco := hsym'' s₀ τ₀ (symValContainsSymTy_plug_of_hole C_in hs)
    rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
    · exact Or.inl ⟨H, hr, ah, al, (SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hne_g).mpr hb, hv, hrel⟩
    · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, (SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hne_g).mpr hb, hsl, harr, hl, hc, hrel⟩
  have hnlb_w := (SymVal.hasNoLoansOrBorrows_iff w).mp (SymVal.isPlain_imp_hasNoLoansOrBorrows w hw_pl)
  have hnl_w := hnlb_w.1
  have hnb_w := hnlb_w.2
  have hno_symB_w : w.hasNoSymB = true := by
    suffices hgen : ∀ v : SymVal, v.isPlain = true → v.hasNoSymB = true from hgen w hw_pl
    intro v hv; induction v using SymVal.ind with
    | symB _ _ | borrowMut _ _ | loanShr _ _ => simp [SymVal.isPlain] at hv
    | box _ ih => simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.isPlain] using hv)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hv
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]; intro ⟨f, hf⟩ _
      have := ih f hf (hv ⟨f, hf⟩); simp [this]
    | _ => simp [SymVal.hasNoSymB]
  ihave Hsub_L : OwnValLoanFrac sc.env L Γ_ev ΓB_ev S'' γt (F_w.atCtx C_in) w τ_sub v_sub $$ [Hsub]
  · iapply (OwnValLoanFrac_congr_ctx sc.env γt
      (fun ℓ' hl => absurd hl (by simp [(sb_val_noLoansBorrows_props w hnl_w hnb_w ℓ').1]))
      (fun _ _ => rfl)
      (fun s hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false hno_symB_w s]))
      (fun s _ hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false hno_symB_w s]))
      (fun ℓ' hl => by
        rcases hl with hls | hbs
        · exact absurd hls (by simp [(sb_val_noLoansBorrows_props w hnl_w hnb_w ℓ').2.1])
        · exact absurd hbs (by simp [(sb_val_noLoansBorrows_props w hnl_w hnb_w ℓ').2.2.1]))
      (fun _ _ => rfl)).1
    iexact Hsub
  icases (ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh hbcoh hcoh_sglob hBind_w hres_old hev_w_old
      hw_pl hw_nbd (eqUpToErasedRegions_stripPatterns_cong (eadt_eqUpToErasedRegions_symm heq_sub)) (Or.inl hnotSym)) $$ Hsub_L with ⟨%a_hi, %hrel_old, Hown_sub⟩
  let Γ' := Γ_ev.insert σ H_old a_hi
  ihave Hsym_hole : OwnValLoanFrac sc.env L'' Γ' ΓB_ev S'' γt (F_w.atCtx C_in) (.sym σ τ_old) τ_sub v_sub $$ [Hown_sub]
  · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, hres_sub]; iexists a_hi
    isplitr; · { ipureintro; exact SymValTypedEnv.binds_insert_self Γ_ev σ H_old a_hi }; iexact Hown_sub
  ihave Hfrac_old := Hwand $$ %Γ' %ΓB_ev %(.sym σ τ_old) [] Hsym_hole
  · ipureintro; refine ⟨fun s hs => ?_, fun _ _ => rfl, fun s e hs hg s' hs' => ?_, hno_in, Or.inr trivial⟩
    · have hne : s ≠ σ := fun h => (hnot_ctx σ τ_old (Or.inl rfl)).1 (h ▸ hs)
      exact SymValTypedEnv.get?_insert_ne Γ_ev hne H_old a_hi
    · rcases (by simpa using (SymBValEnv.get?_renamePlainSym σ_ghost σ ΓB'' s).symm.trans hg) with ⟨e₀, _, rfl⟩
      have hne : s' ≠ σ := fun h => by
        subst h; rcases hs' with h1 | h2
        · dsimp only [SymBValEntry.renamePlainSym] at h1
          rw [osib_renamePlainSym_containsSym_old_false hne_σ e₀.valSym e₀.noSymB] at h1; cases h1
        · dsimp only [SymBValEntry.renamePlainSym] at h2
          rw [symBInner_containsPlainSym_renamePlainSym_old_false hne_σ e₀.inner] at h2; cases h2
      exact SymValTypedEnv.get?_insert_ne Γ_ev hne H_old a_hi
  have hno_ctx_plug : ∀ ℓ₀, (C_in.plug (.sym σ τ_old)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
    have hnl_s : (SymVal.sym σ τ_old).hasLoans = false := by simp [SymVal.hasLoans]
    have hnbsr_s : ∀ ℓ', (SymVal.sym σ τ_old).containsBorrowShrRes ℓ' = false := fun _ => by simp [SymVal.containsBorrowShrRes]
    have hnbm_s : ∀ ℓ', (SymVal.sym σ τ_old).containsBorrowMut ℓ' = false := fun _ => by simp [SymVal.containsBorrowMut]
    have hnbsr_w : ∀ ℓ', w.containsBorrowShrRes ℓ' = false := fun ℓ' => (sb_val_noLoansBorrows_props w hnl_w hnb_w ℓ').2.2.1
    have hnbm_w : ∀ ℓ', w.containsBorrowMut ℓ' = false := fun ℓ' => (sb_val_noLoansBorrows_props w hnl_w hnb_w ℓ').2.2.2
    have hpl := val_plug_inv_props hnl_s hnl_w hnbsr_s hnbsr_w hnbm_s hnbm_w C_in
    rw [← hpl.1 ℓ₀] at hc; exact hL'' ℓ₀ hc
  have hsym_plug : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.sym σ τ_old)) →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s₀ τ₀ := fun s₀ τ₀ hs => by
    rcases symValContainsSymTy_plug_cases C_in hs with h0 | ⟨hm_ctx, h_all⟩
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
    rcases symValContainsSymBTy_plug_cases C_in hb with h0 | ⟨hmB_ctx, h_all⟩
    · cases h0
    · rcases (by simpa using (SymBValEnv.get?_renamePlainSym σ_ghost σ ΓB'' σ₀).symm.trans hg) with ⟨e_old, hg_old, rfl⟩
      obtain ⟨horig, hplain, a_b, extShr, hev_b, heval_b⟩ := hsymB'' σ₀ τ_b e_old (h_all w) hg_old
      have hne_σ0_σs : σ₀ ∉ σs := fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hCin_syms σ₀ (sb_mem_symBsInCtx_implies_mem_symsInCtx C_in hmB_ctx)))
      have hfr_e := (hsp.2.2.2.2 σ₀ e_old hg_old).2.1
      refine ⟨horig, fun s τ₀ hs => ?_, a_b, extShr, (henv_pres σ₀ hne_σ0_σs τ_b).symm.trans hev_b,
        evalSymVal_renamePlainSym σ_ghost σ (fun _ => SymValEnv.copyKey_self valsB'' σ_ghost σ _) (fun u hu _ => SymValEnv.copyKey_ne valsB'' σ_ghost σ hu _) (fun _ _ => rfl) e_old.noSymB hfr_e heval_b⟩
      have hs_rev := osib_renamePlainSym_containsSymTy_rev e_old.valSym hfr_e hs
      have hne_s_σ : s ≠ σ := fun h => by subst h; have hcs := sb_containsSymTy_containsSym hs; dsimp only [SymBValEntry.renamePlainSym] at hcs; rw [osib_renamePlainSym_containsSym_old_false hne_σ e_old.valSym e_old.noSymB] at hcs; cases hcs
      by_cases hsg : s = σ_ghost
      · have hsg' : (s == σ_ghost) = true := beq_iff_eq.mpr hsg
        have hs_rev' : symValContainsSymTy σ τ₀ e_old.valSym := by simpa [σ_ghost, hsg'] using hs_rev
        have hco := hplain σ τ₀ hs_rev'
        have hbg : ∀ {H₀} {a₀ : H₀.HiTy}, Γ''.Binds σ H₀ a₀ → Γ'.Binds s H₀ a₀ := fun hb => by
          rw [hsg]; exact (SymValTypedEnv.binds_insert_ne Γ_ev (hsg ▸ hne_s_σ) H_old a_hi).mpr ((SymValTypedEnv.binds_copyKey_self Γ'' σ_ghost σ).mpr hb)
        rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
        · exact Or.inl ⟨H, hr, ah, al, hbg hb, (by rw [hsg]; exact (SymValEnv.copyKey_self valsB'' σ_ghost σ τ₀).trans hv), hrel⟩
        · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (by rw [hsg]; exact (SymValEnv.copyKey_self valsB'' σ_ghost σ (.slice el)).trans hsl),
            (by rw [hsg]; exact (SymValEnv.copyKey_self valsB'' σ_ghost σ (.array el len)).trans harr), hl, hc, hrel⟩
      · have hco := hplain s τ₀ (by simpa [σ_ghost, beq_false_of_ne hsg] using hs_rev)
        have hbg : ∀ {H₀} {a₀ : H₀.HiTy}, Γ''.Binds s H₀ a₀ → Γ'.Binds s H₀ a₀ := fun hb =>
          (SymValTypedEnv.binds_insert_ne Γ_ev hne_s_σ H_old a_hi).mpr ((SymValTypedEnv.binds_copyKey_ne Γ'' σ_ghost σ hsg).mpr hb)
        rcases hco with ⟨H, hr, ah, al, hb, hv, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
        · exact Or.inl ⟨H, hr, ah, al, hbg hb, (SymValEnv.copyKey_ne valsB'' σ_ghost σ hsg τ₀).trans hv, hrel⟩
        · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (SymValEnv.copyKey_ne valsB'' σ_ghost σ hsg (.slice el)).trans hsl,
            (SymValEnv.copyKey_ne valsB'' σ_ghost σ hsg (.array el len)).trans harr, hl, hc, hrel⟩
  have huniq_stat_ev : valsB_ev.StatTypeUniq := huniq_stat''
  icases Hw $$ %L'' %Γ' %ΓB_ev %S'' %valsB_ev %F_w %⟨hno_ctx_plug, hsym_plug, hsymB_plug, huniq_stat_ev⟩ Hfrac_old with ⟨Hpay, Hshr⟩
  isplitl [Hpay]
  · unfold LoanMutSlotPayload; dsimp only; split
    · exact .rfl
    · exact BI.sep_mono .rfl (hsr_ℓ τ_in a_in)
  · iapply (OwnValShrOnly_evacuatePlainSym sc.env L'' ΓB'' S'' γt σ_ghost σ F_w (C_in.plug w) τ_in).1
    iapply (ownValShrOnly_replaceInCtx_symB_gen (v₁ := .sym σ τ_old) (v₂ := w)
      sc.env L'' ΓB_ev ΓB_ev S'' γt C_in F_w τ_in (fun _ _ => rfl))
    · intro F₀ τ_h _; iintro Hh
      ihave H0 := (tgt_OwnValShrOnly_eq_emp_of_isPlain sc.env L'' ΓB_ev S'' γt F₀ (.sym σ τ_old) τ_h (by simp [SymVal.isPlain])).1 $$ Hh
      iapply (tgt_OwnValShrOnly_eq_emp_of_isPlain sc.env L'' ΓB_ev S'' γt F₀ w τ_h hw_pl).2
      iexact H0
    · iexact Hshr

/-! ### Branch-3 `.symB` Wand Builder (`anonBranch3_wand_replace_of_symB`) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem EnvBindsRightProd_of_bindSymsRightProd {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ {σs : List SymId} {tys : List SymTy} {tup : rightProdType (tys.map ctx.carrier)} {Γ₀ Γ₁ : SymValEnv ctx},
      σs.Nodup → bindSymsRightProd? ctx σs tys tup Γ₀ = some Γ₁ → EnvBindsRightProd Γ₁ σs tys tup
  | [], [], _, _, _, _, _ => trivial
  | [s], [ty], a, Γ₀, Γ₁, _, h => by
    simp only [bindSymsRightProd?, Option.some.injEq] at h; subst h; exact SymValEnv.insert_self Γ₀ s ty a
  | s₁ :: s₂ :: ss, ty₁ :: ty₂ :: ts, (a₁, a_tl), Γ₀, Γ₁, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hnot : s₁ ∉ s₂ :: ss := hnd.1
    have htail := EnvBindsRightProd_of_bindSymsRightProd hnd.2 h
    have hpres : ∀ (l₁ : List SymId) (l₂ : List SymTy) (tp : rightProdType (l₂.map ctx.carrier)) (V₀ V₁ : SymValEnv ctx),
        s₁ ∉ l₁ → bindSymsRightProd? ctx l₁ l₂ tp V₀ = some V₁ → V₁ s₁ ty₁ = V₀ s₁ ty₁ := fun l₁ => by
      induction l₁ with
      | nil => intro l₂ tp V₀ V₁ _ hm; cases l₂ <;> simp [bindSymsRightProd?] at hm; subst hm; rfl
      | cons u us ihu =>
        intro l₂ tp V₀ V₁ hnu hm; cases l₂ with | nil => simp [bindSymsRightProd?] at hm | cons t ts =>
          cases us with
          | nil =>
            cases ts with
            | nil =>
              simp [bindSymsRightProd?] at hm; subst hm
              exact SymValEnv.insert_ne V₀ t ty₁ tp (Or.inl fun he => hnu (he ▸ .head _))
            | cons _ _ => simp [bindSymsRightProd?] at hm
          | cons u₂ us =>
            cases ts with
            | nil => simp [bindSymsRightProd?] at hm
            | cons t₂ ts =>
              exact (ihu (t₂ :: ts) tp.2 (V₀.insert u t tp.1) V₁ (fun hc => hnu (.tail _ hc)) hm).trans
                (SymValEnv.insert_ne V₀ t ty₁ tp.1 (Or.inl fun he => hnu (he ▸ .head _)))
    refine ⟨?_, htail⟩
    rw [hpres (s₂ :: ss) (ty₂ :: ts) a_tl (Γ₀.insert s₁ ty₁ a₁) Γ₁ hnot h]
    exact SymValEnv.insert_self Γ₀ s₁ ty₁ a₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem EnvBindsRightProd_of_bindSymPairsTyped {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ {σs : List SymId} {tys : List SymTy} {tup : rightProdType (tys.map ctx.carrier)} {Γ₀ Γ₁ : SymValEnv ctx},
      σs.Nodup → σs.length = tys.length →
      bindSymPairsTyped? ctx (σs.zip tys) (unpackRightProd ctx tys tup) Γ₀ = some Γ₁ →
      EnvBindsRightProd Γ₁ σs tys tup
  | [], [], _, _, _, _, _, _ => trivial
  | [s], [ty], a, Γ₀, Γ₁, _, _, h => by
    simp only [List.zip_cons_cons, List.zip_nil_left, unpackRightProd, bindSymPairsTyped?,
      dite_true, cast_eq, Option.some.injEq] at h
    subst h; exact SymValEnv.insert_self Γ₀ s ty a
  | s₁ :: s₂ :: ss, ty₁ :: ty₂ :: ts, (a₁, a_tl), Γ₀, Γ₁, hnd, hlen, h => by
    rw [List.nodup_cons] at hnd
    have hlen' : (s₂ :: ss).length = (ty₂ :: ts).length := by simpa using hlen
    simp only [List.zip_cons_cons, unpackRightProd, bindSymPairsTyped?, dite_true, cast_eq] at h
    have htail := EnvBindsRightProd_of_bindSymPairsTyped hnd.2 hlen' h
    have hpres : ∀ (ps : List (SymId × SymTy)) (vs : List (Σ τ : SymTy, ctx.carrier τ)) (V₀ V₁ : SymValEnv ctx),
        (∀ p ∈ ps, p.1 ≠ s₁) → bindSymPairsTyped? ctx ps vs V₀ = some V₁ → V₁ s₁ ty₁ = V₀ s₁ ty₁ := fun ps => by
      induction ps with
      | nil => intro vs V₀ V₁ _ hm; cases vs <;> cases hm <;> rfl
      | cons p ps ihp =>
        intro vs V₀ V₁ hnp hm; cases vs with | nil => cases hm | cons v vs =>
          simp only [bindSymPairsTyped?] at hm; split at hm <;> try cases hm
          exact (ihp vs _ V₁ (fun q hq => hnp q (.tail _ hq)) hm).trans
            (SymValEnv.insert_ne V₀ p.2 ty₁ _ (Or.inl (hnp p (.head _)).symm))
    refine ⟨?_, htail⟩
    rw [hpres ((s₂ :: ss).zip (ty₂ :: ts)) (unpackRightProd ctx (ty₂ :: ts) a_tl) (Γ₀.insert s₁ ty₁ a₁) Γ₁
      (fun q hq he => hnd.1 (he ▸ (List.of_mem_zip hq).1)) h]
    exact SymValEnv.insert_self Γ₀ s₁ ty₁ a₁

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def sbEvacPlainEnv {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (base : SymId) (env' : SymExecEnv ctx) :
    Nat → List SymId → List SymTy →
    SymValTypedEnv T GF Eff pc → SymValEnv ctx →
    SymValTypedEnv T GF Eff pc × SymValEnv ctx
  | _, [], _, Γ, vb => (Γ, vb)
  | _, _, [], Γ, vb => (Γ, vb)
  | k, σᵢ :: ss, tyᵢ :: ts, Γ, vb =>
    let p := sbEvacPlainEnv base env' (k + 1) ss ts Γ vb
    if tyᵢ.hasBorrows then p
    else
      (p.1.copyKey (base + k) σᵢ,
       { p.2 with sym := fun s τ => if s == base + k then env'.vals σᵢ τ else p.2 s τ })

theorem sbEvacPlainEnv_lt {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (base : SymId) (env' : SymExecEnv ctx) {s : SymId} :
    ∀ (k : Nat) (ss : List SymId) (ts : List SymTy) (Γ : SymValTypedEnv T GF Eff pc) (vb : SymValEnv ctx),
      s < base →
      (sbEvacPlainEnv base env' k ss ts Γ vb).1.get? s = Γ.get? s ∧
      ∀ τ, (sbEvacPlainEnv base env' k ss ts Γ vb).2 s τ = vb s τ := by
  intro k ss ts Γ vb hlt
  induction ss generalizing k ts Γ vb with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons σ₀ ss ih =>
    cases ts with
    | nil => exact ⟨rfl, fun _ => rfl⟩
    | cons ty₀ ts =>
      have ih1 := ih (k + 1) ts Γ vb
      dsimp only [sbEvacPlainEnv]; split
      · exact ih1
      · have hne : s ≠ base + k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right base k))
        exact ⟨(SymValTypedEnv.get?_copyKey_ne _ (base + k) _ hne).trans ih1.1,
          fun τ => by dsimp only; simp [beq_false_of_ne hne, ih1.2 τ]⟩

theorem sbEvacPlainEnv_stat {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (base : SymId) (env' : SymExecEnv ctx) :
    ∀ (k : Nat) (ss : List SymId) (ts : List SymTy) (Γ : SymValTypedEnv T GF Eff pc) (vb : SymValEnv ctx) ℓ τ,
      (sbEvacPlainEnv base env' k ss ts Γ vb).2.stat ℓ τ = vb.stat ℓ τ
  | _, [], _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, _ => rfl
  | k, _ :: ss, _ :: ts, Γ, vb, ℓ, τ => by
    dsimp only [sbEvacPlainEnv]; split <;> exact sbEvacPlainEnv_stat base env' (k + 1) ss ts Γ vb ℓ τ

theorem sbEvacPlainEnv_at {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (base : SymId) (env' : SymExecEnv ctx) {σⱼ : SymId} {tyⱼ : SymTy} :
    ∀ (k j : Nat) (ss : List SymId) (ts : List SymTy) (Γ : SymValTypedEnv T GF Eff pc) (vb : SymValEnv ctx),
      (∀ s ∈ ss, s < base) →
      ss[j]? = some σⱼ → ts[j]? = some tyⱼ → tyⱼ.hasBorrows = false →
      (sbEvacPlainEnv base env' k ss ts Γ vb).1.get? (base + (k + j)) = Γ.get? σⱼ ∧
      ∀ τ, (sbEvacPlainEnv base env' k ss ts Γ vb).2 (base + (k + j)) τ = env'.vals σⱼ τ := by
  intro k j ss ts Γ vb hss hs ht hbf
  induction ss generalizing k j ts Γ vb with
  | nil => simp at hs
  | cons σ₀ ss ih =>
    cases ts with
    | nil => simp at ht
    | cons ty₀ ts =>
      have h₀_lt : σ₀ < base := hss σ₀ (.head _)
      have htl_lt : ∀ s ∈ ss, s < base := fun s hm => hss s (.tail _ hm)
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst ht
        have hlt_p := (sbEvacPlainEnv_lt base env' (k + 1) ss ts Γ vb h₀_lt).1
        dsimp only [sbEvacPlainEnv]; simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ⟨hs ▸ ((SymValTypedEnv.get?_copyKey_self _ (base + k) σ₀).trans hlt_p), fun τ => by simp [hs]⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hs ht
        have ih1 := ih (k + 1) j ts Γ vb htl_lt hs ht
        have heq : base + ((k + 1) + j) = base + (k + (j + 1)) := by simp only [Nat.add_left_comm, Nat.add_comm]
        rw [heq] at ih1
        dsimp only [sbEvacPlainEnv]; split
        · exact ih1
        · have hne : base + (k + (j + 1)) ≠ base + k :=
            Nat.ne_of_gt (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos j)) base)
          exact ⟨(SymValTypedEnv.get?_copyKey_ne _ (base + k) _ hne).trans ih1.1,
            fun τ => by dsimp only; simp [beq_false_of_ne hne, ih1.2 τ]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sb_mem_avoid_lt_freshSymAbove {Ω : SymState} {ΓB : SymBValEnv} {cs : List SymId}
    {snaps : List SymVal} {avoid : List SymId} {x : SymId} (hx : x ∈ avoid) :
    x < freshSymAbove Ω ΓB cs snaps avoid := by
  have hfold_mono : ∀ (zs : List Nat) (a b : Nat), a ≤ b → a ≤ zs.foldl max b := fun zs => by
    induction zs with
    | nil => exact fun _ _ h => h
    | cons u us ihu => intro a b hab; exact ihu a (max b u) (Nat.le_trans hab (Nat.le_max_left b u))
  have hmem_fold : ∀ (ys : List Nat) (init z : Nat), z ∈ ys → z ≤ ys.foldl max init := by
    intro ys; induction ys with
    | nil => intro _ _ hz; cases hz
    | cons y ys ih =>
      intro init z hz; rcases List.mem_cons.mp hz with rfl | htl
      · exact hfold_mono ys z (max init z) (Nat.le_max_right init z)
      · exact ih (max init y) z htl
  rw [freshSymAbove, Nat.add_comm 1]
  exact Nat.lt_succ_of_le (hmem_fold _ 0 x (by simp only [List.mem_append, hx, true_or, or_true]))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sb_foldl_max_insert_range (X Y B : List Nat) (σ : Nat)
    (h : 1 + (X ++ (Y ++ B)).foldl max 0 ≤ σ) :
    1 + (X ++ (Y ++ (List.range σ ++ B))).foldl max 0 ≤ σ := by
  have hfold_le : ∀ (ys : List Nat) (init : Nat),
      init < σ → (∀ x ∈ ys, x < σ) → ys.foldl max init < σ := by
    intro ys; induction ys with
    | nil => intro init hi _; exact hi
    | cons y ys ih =>
      intro init hi hy
      exact ih (max init y) (Nat.max_lt.mpr ⟨hi, hy y (.head _)⟩) fun z hz => hy z (.tail _ hz)
  have hfold_mono : ∀ (zs : List Nat) (a b : Nat), a ≤ b → a ≤ zs.foldl max b := fun zs => by
    induction zs with
    | nil => exact fun _ _ h => h
    | cons u us ihu => intro a b hab; exact ihu a (max b u) (Nat.le_trans hab (Nat.le_max_left b u))
  have hmem_fold : ∀ (ys : List Nat) (init z : Nat), z ∈ ys → z ≤ ys.foldl max init := by
    intro ys; induction ys with
    | nil => intro _ _ hz; cases hz
    | cons y ys ih =>
      intro init z hz; rcases List.mem_cons.mp hz with rfl | htl
      · exact hfold_mono ys z (max init z) (Nat.le_max_right init z)
      · exact ih (max init y) z htl
  have hσ_pos : 0 < σ := by omega
  have hlt : ∀ x ∈ X ++ (Y ++ (List.range σ ++ B)), x < σ := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hx | hy | hr | hb
    · have := hmem_fold (X ++ (Y ++ B)) 0 x (List.mem_append_left _ hx); omega
    · have := hmem_fold (X ++ (Y ++ B)) 0 x (List.mem_append_right _ (List.mem_append_left _ hy)); omega
    · exact List.mem_range.mp hr
    · have := hmem_fold (X ++ (Y ++ B)) 0 x (List.mem_append_right _ (List.mem_append_right _ hb)); omega
  have hf := hfold_le (X ++ (Y ++ (List.range σ ++ B))) 0 hσ_pos hlt
  omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sb_freshSymAbove_ge_full {Ω : SymState} {ΓB : SymBValEnv} {cs : List SymId} {snaps : List SymVal} {avoid : List SymId}
    {σ : SymId} (hge : freshSymAbove Ω ΓB cs snaps avoid ≤ σ) :
    ¬ Ω.containsSym σ ∧ (∀ x ∈ avoid, σ ≠ x) ∧ (∀ sn ∈ snaps, sn.containsSym σ = false) ∧
    (∀ s₀ e₀, ΓB.get? s₀ = some e₀ → s₀ ≠ σ ∧ e₀.valSym.containsSym σ = false ∧ e₀.inner.containsPlainSym σ = false) := by
  have hsp := freshSymAbove_spec Ω ΓB (cs ++ List.range σ) snaps avoid
  have hge' : σ ≤ freshSymAbove Ω ΓB (cs ++ List.range σ) snaps avoid := by
    by_cases hlt : freshSymAbove Ω ΓB (cs ++ List.range σ) snaps avoid < σ
    · exact absurd (List.mem_append_right _ (List.mem_range.mpr hlt)) hsp.2.1
    · exact Nat.le_of_not_lt hlt
  have hle' : freshSymAbove Ω ΓB (cs ++ List.range σ) snaps avoid ≤ σ := by
    unfold freshSymAbove at hge ⊢
    simp only [List.append_assoc] at hge ⊢
    exact sb_foldl_max_insert_range Ω.allSyms cs _ σ hge
  have heq : freshSymAbove Ω ΓB (cs ++ List.range σ) snaps avoid = σ := Nat.le_antisymm hle' hge'
  rw [heq] at hsp
  exact ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩

theorem sbEvalEmptyStaticCongr {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare} {vals₁ vals₂ : SymValEnv ctx}
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (h_sym : ∀ s, v.containsSym s = true → ∀ τ₀, vals₂ s τ₀ = vals₁ s τ₀)
    (h_stat : ∀ ℓ τ₀, vals₂.stat ℓ τ₀ = vals₁.stat ℓ τ₀)
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) vals₁ v τ a) :
    EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) vals₂ v τ a :=
  evalSymVal_replaceWithVal_pres (fun _ => rfl)
    (fun {ℓ} {t} {snap} ht hr => by
      exfalso; cases t with
      | staticLoan _ _ _ | global _ _ => cases ht
      | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      | absHole _ _ _ => simp [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?, SymState.empty] at hr)
    (fun _ ⟨_, t, ht, hr⟩ => by
      exfalso; cases t with
      | staticLoan _ _ _ | global _ _ => cases ht
      | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      | absHole _ _ _ => simp [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?, SymState.empty] at hr)
    hev h_sym h_stat

theorem sbOssBindCongr {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv ctx} {s₁ s₂ : SymId} {τ₀ : SymTy}
    (hΓ : Γ₂.get? s₂ = Γ₁.get? s₁) (hv : ∀ τ, vals₂ s₂ τ = vals₁ s₁ τ)
    (h : OssSymBindingCoherent env ctx bridge Γ₁ vals₁ s₁ τ₀) :
    OssSymBindingCoherent env ctx bridge Γ₂ vals₂ s₂ τ₀ := by
  have hbg : ∀ {H : HiTyRel T GF Eff pc} {a : H.HiTy}, Γ₁.Binds s₁ H a → Γ₂.Binds s₂ H a := fun ⟨b, hg, hH, hval⟩ => ⟨b, hΓ.trans hg, hH, hval⟩
  rcases h with ⟨H, hr, ah, al, hb, h1, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
  · exact Or.inl ⟨H, hr, ah, al, hbg hb, (hv τ₀).trans h1, hrel⟩
  · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (hv (.slice el)).trans hsl, (hv (.array el len)).trans harr, hl, hc, hrel⟩

private theorem sb_ownValLoanFracCore_pattern_mpr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (w : SymVal) (hw : (∃ fs, w = .tuple fs) ∨ (∃ tid vid disc fs, w = .variant tid vid disc fs) ∨ (∃ inner, w = .box inner)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      ownValLoanFracCore env L Γ Γ_symB S γt false F w (ovsStripPatternsCore τ) v_llbc ⊢@{IProp GF}
        ownValLoanFracCore env L Γ Γ_symB S γt false F w τ v_llbc
  | .pattern base pat, v_llbc => by
    refine (sb_ownValLoanFracCore_pattern_mpr env L Γ Γ_symB S γt F w hw base v_llbc).trans ?_
    rcases hw with ⟨fs, rfl⟩ | ⟨tid, vid, disc, fs, rfl⟩ | ⟨inner, rfl⟩ <;>
      (conv => rhs; rw [ownValLoanFracCore.eq_def]; dsimp only) <;> exact .rfl
  | .scalar _, _ | .tuple _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ | .box _, _
  | .ref _ _ _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .traitType _ _, _ | .never, _ => .rfl

theorem sbExtractList {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv)
    (S'' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (valsB'' : SymValEnv sc.ctx)
    (env' : SymExecEnv sc.ctx) (base : SymId)
    (hsp_ΓB : ∀ s₀ e₀, ΓB''.get? s₀ = some e₀ →
      (∀ x, e₀.valSym.containsSym x = true → x < base) ∧
      (∀ x, e₀.inner.containsPlainSym x = true → x < base)) :
    ∀ (k : Nat) (σs : List SymId) (tys tys₂ : List SymTy) (vs : List LLBCVal)
      (tup : rightProdType (tys.map sc.ctx.carrier))
      (Γ_ev : SymValTypedEnv T GF Eff pc) (valsB_ev : SymValEnv sc.ctx),
      σs.length = tys.length → tys₂.length = tys.length → vs.length = tys.length →
      (∀ s < base, Γ_ev.get? s = Γ''.get? s ∧ ∀ τ, valsB_ev s τ = valsB'' s τ) →
      (∀ ℓ τ, valsB_ev.stat ℓ τ = valsB''.stat ℓ τ) →
      (∀ j σⱼ tyⱼ, σs[j]? = some σⱼ → tys[j]? = some tyⱼ → tyⱼ.hasBorrows = false →
        Γ_ev.get? (base + (k + j)) = Γ''.get? σⱼ ∧ ∀ τ, valsB_ev (base + (k + j)) τ = env'.vals σⱼ τ) →
      EnvBindsRightProd env'.vals σs tys tup →
      (∀ σᵢ tyᵢ, (σᵢ, tyᵢ) ∈ σs.zip tys → tyᵢ.hasBorrows = false →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals σᵢ tyᵢ) →
      (∀ σᵢ tyᵢ eᵢ, (σᵢ, tyᵢ) ∈ σs.zip tys → tyᵢ.hasBorrows = true → ΓB''.get? σᵢ = some eᵢ →
        eᵢ.origTy = tyᵢ ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ eᵢ.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier tyᵢ) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env'.vals σᵢ tyᵢ = some a_b ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' eᵢ.valSym tyᵢ a_b) →
      ∀ F_w : BorShrFracMap,
      OwnValLoanFracList sc.env L'' Γ'' ΓB'' S'' γt F_w k ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs ⊢@{IProp GF}
        ∃ (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (fs_b : List BorShrFracMap),
          ⌜vs_b.length = tys.length ∧ ss_b.length = tys.length ∧ fs_b.length = tys.length ∧
           (∀ f ∈ vs_b, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true) ∧
           (∀ p ∈ vs_b.zip tys, p.2.hasBorrows = false → p.1.isPlain = true) ∧
           (∀ s τ₀, (∃ f ∈ vs_b, symValContainsSymTy s τ₀ f) →
             OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
           EvalSymValTuplePerFieldExt sc valsB_ev vs_b tys tup ∧
           (∀ i fᵢ sᵢ Fᵢ tyᵢ, vs_b[i]? = some fᵢ → ss_b[i]? = some sᵢ → fs_b[i]? = some Fᵢ → tys[i]? = some tyᵢ →
             (tyᵢ.hasBorrows = false → ∃ σᵢ, σs[i]? = some σᵢ ∧ fᵢ = .sym (base + (k + i)) tyᵢ ∧ sᵢ = .none ∧ Fᵢ = BorShrFracMap.empty) ∧
             (tyᵢ.hasBorrows = true → ∃ σᵢ eᵢ, σs[i]? = some σᵢ ∧ ΓB''.get? σᵢ = some eᵢ ∧ fᵢ = eᵢ.valSym ∧ sᵢ = eᵢ.inner ∧ Fᵢ = eᵢ.fracMap ∧ eᵢ.origTy = tyᵢ))⌝ ∗
          (∀ (F_old : BorShrFracMap),
            ⌜∀ j Fⱼ, fs_b[j]? = some Fⱼ → F_old.atIdx (k + j) = Fⱼ⌝ -∗
            ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old k vs_b tys₂ vs ∗
            OwnSymBInnerList sc.env L'' Γ_ev ΓB'' S'' γt ss_b vs_b tys)
  | k, [], [], [], [], _, Γ_ev, valsB_ev, _, _, _, _, _, _, _, _, _, F_w => by
    iintro _; iexists [], [], []
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ ⟨_, h, _⟩ => by cases h),
        trivial, fun i _ _ _ _ hf => by simp at hf⟩
    · iintro %F_old _
      isplitl []
      · rw [ownValLoanFracListCore.eq_def]; itrivial
      · iapply (OwnSymBInnerList_nil_iff sc.env L'' Γ_ev ΓB'' S'' γt).mpr; itrivial
  | k, [σ₁], [ty₁], [ty₂], [v₁], tup, Γ_ev, valsB_ev, _, _, _, h_lt, hstat_ev, h_at, hbind, hsym_w, hsymB_w, F_w => by
    have hstep_hd : OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt (F_w.atIdx k) (SymVal.mkSym σ₁ ty₁) ty₂ v₁ ⊢@{IProp GF}
        ∃ (f₁ : SymVal) (s₁ : SymBInnerSnap) (F₁ : BorShrFracMap),
          ⌜f₁.hasNoSymB = true ∧ f₁.hasLoans = false ∧ f₁.canMove = true ∧
           (ty₁.hasBorrows = false → f₁.isPlain = true) ∧
           (∀ s τ₀, symValContainsSymTy s τ₀ f₁ → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
           (∃ extShr, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev f₁ ty₁ tup) ∧
           ((ty₁.hasBorrows = false → f₁ = .sym (base + (k + 0)) ty₁ ∧ s₁ = .none ∧ F₁ = BorShrFracMap.empty) ∧
            (ty₁.hasBorrows = true → ∃ e₁, ΓB''.get? σ₁ = some e₁ ∧ f₁ = e₁.valSym ∧ s₁ = e₁.inner ∧ F₁ = e₁.fracMap ∧ e₁.origTy = ty₁))⌝ ∗
          (∀ (F_h : BorShrFracMap), ⌜F_h = F₁⌝ -∗
            ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_h f₁ ty₂ v₁ ∗
            OwnSymBInner sc.env L'' Γ_ev ΓB'' S'' γt s₁ f₁ ty₁) := by
      cases hb : ty₁.hasBorrows with
      | false =>
        simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
        have hat := h_at 0 σ₁ ty₁ rfl rfl hb
        have hco := sbOssBindCongr hat.1 hat.2 (hsym_w σ₁ ty₁ (.head _) hb)
        have hev_a : valsB_ev (base + (k + 0)) ty₁ = some tup := (hat.2 ty₁).trans hbind
        iintro H0; iexists (.sym (base + (k + 0)) ty₁), .none, BorShrFracMap.empty
        isplitr
        · ipureintro; refine ⟨(by simp [SymVal.hasNoSymB]), (by simp [SymVal.hasLoans]), (by simp [SymVal.canMove]), (fun _ => by simp [SymVal.isPlain]), fun s τ₀ hs => by cases hs; exact hco,
            ⟨∅, .sym hev_a ((eqUpToErasedRegions_iff ty₁ ty₁).mpr rfl) rfl⟩,
            fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
        · iintro %F_h _; isplitl [H0]
          · irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
            cases sc.env.resolve? ty₂ with
            | none => iintro H; iexact H
            | some H_r =>
              iintro ⟨%a, %hb', Ho⟩; iexists a; isplitr
              · ipureintro; rcases hb' with ⟨b, hg, hH, hv⟩; exact ⟨b, hat.1.trans hg, hH, hv⟩
              · iexact Ho
          · iapply (OwnSymBInner_none_iff sc.env L'' Γ_ev ΓB'' S'' γt (.sym (base + (k + 0)) ty₁) ty₁).mpr; itrivial
      | true =>
        simp only [SymVal.mkSym, hb, ↓reduceIte]
        iintro H0; icases (OwnValLoanFrac_symB_iff sc.env L'' Γ'' ΓB'' S'' γt (F_w.atIdx k) σ₁ ty₁ ty₂ v₁).1 $$ H0 with ⟨%e₁, %hg₁, Hv₁, Hin₁⟩
        obtain ⟨horig, hpl₁, a_b, extShr, ha_b, hev_b⟩ := hsymB_w σ₁ ty₁ e₁ (.head _) hb hg₁
        have ha_eq : a_b = tup := Option.some.inj (ha_b.symm.trans hbind); subst ha_eq
        have hsp1 := hsp_ΓB σ₁ e₁ hg₁
        have hev_ev := sbEvalEmptyStaticCongr (vals₁ := valsB'') (vals₂ := valsB_ev)
          (fun s hs τ₀ => (h_lt s (hsp1.1 s hs)).2 τ₀) hstat_ev hev_b
        iexists e₁.valSym, e₁.inner, e₁.fracMap
        isplitr
        · ipureintro; refine ⟨e₁.noSymB, e₁.noLoans, e₁.canMove, (fun h => by cases h),
            fun s τ₀ hs => sbOssBindCongr (h_lt s (hsp1.1 s (sb_containsSymTy_containsSym hs))).1 (h_lt s (hsp1.1 s (sb_containsSymTy_containsSym hs))).2 (hpl₁ s τ₀ hs),
            ⟨extShr, hev_ev⟩, (fun h => by cases h), fun _ => ⟨e₁, hg₁, rfl, rfl, rfl, horig⟩⟩
        · iintro %F_h %rfl; isplitl [Hv₁]
          · iapply (ownValLoanFracCore_congr_ctx sc.env γt false (fun _ _ => rfl)
              (fun s hs => (h_lt s (hsp1.1 s hs)).1.symm)
              (fun s hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s]))
              (fun s _ hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s]))
              (fun _ _ => rfl) (fun _ _ => rfl)).1
            iexact Hv₁
          · rw [← horig]; iapply (OwnSymBInner_congr_ctx sc.env γt e₁.inner e₁.valSym e₁.origTy
              (fun _ _ => rfl) (fun s hs => (h_lt s (hsp1.2 s hs)).1.symm) (fun _ _ => rfl)).1; iexact Hin₁
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
    refine (OwnValLoanFracList_cons_iff sc.env L'' Γ'' ΓB'' S'' γt F_w k _ [] ty₂ [] v₁ []).1.trans ?_
    iintro ⟨Hhd, _⟩
    icases hstep_hd $$ Hhd with ⟨%f₁, %s₁, %F₁, %⟨h1, h2, h3, h4, h5, h6, h7a, h7b⟩, Hhw⟩
    iexists [f₁], [s₁], [F₁]
    isplitr
    · ipureintro; refine ⟨rfl, rfl, rfl, (fun f hf => by simp at hf; subst hf; exact ⟨h1, h2, h3⟩),
        (fun p hp => by simp at hp; subst hp; exact h4),
        (fun s τ₀ ⟨f, hf, hsf⟩ => by simp at hf; subst hf; exact h5 s τ₀ hsf),
        h6, fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hF ht => ?_⟩
      cases i with | succ _ => simp at hf | zero =>
        simp at hf hs hF ht; subst hf hs hF ht
        exact ⟨fun h => ⟨σ₁, rfl, h7a h⟩, fun h => let ⟨e₁, he⟩ := h7b h; ⟨σ₁, e₁, rfl, he⟩⟩
    · iintro %F_old %hF_old
      icases Hhw $$ %(F_old.atIdx k) [] with ⟨Hv', Hin'⟩
      · ipureintro; simpa using hF_old 0 F₁ rfl
      · isplitl [Hv']
        · rw [ownValLoanFracListCore.eq_def]; isplitl [Hv']; · iexact Hv'
          · rw [ownValLoanFracListCore.eq_def]; itrivial
        · iapply (OwnSymBInnerList_cons_iff sc.env L'' Γ_ev ΓB'' S'' γt s₁ [] f₁ [] ty₁ []).2
          isplitl [Hin']; · iexact Hin'
          · iapply (OwnSymBInnerList_nil_iff sc.env L'' Γ_ev ΓB'' S'' γt).2; itrivial
  | k, σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, ty₂₁ :: ty₂₂ :: tys₂, v₁ :: v₂ :: vs, (a₁, a_tl),
      Γ_ev, valsB_ev, hlen1, hlen2, hlen3, h_lt, hstat_ev, h_at, hbind, hsym_w, hsymB_w, F_w => by
    have hlen1' : (σ₂ :: σs).length = (ty₂ :: tys).length := by simpa using hlen1
    have hlen2' : (ty₂₂ :: tys₂).length = (ty₂ :: tys).length := by simpa using hlen2
    have hlen3' : (v₂ :: vs).length = (ty₂ :: tys).length := by simpa using hlen3
    have hstep_hd : OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt (F_w.atIdx k) (SymVal.mkSym σ₁ ty₁) ty₂₁ v₁ ⊢@{IProp GF}
        ∃ (f₁ : SymVal) (s₁ : SymBInnerSnap) (F₁ : BorShrFracMap),
          ⌜f₁.hasNoSymB = true ∧ f₁.hasLoans = false ∧ f₁.canMove = true ∧
           (ty₁.hasBorrows = false → f₁.isPlain = true) ∧
           (∀ s τ₀, symValContainsSymTy s τ₀ f₁ → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
           (∃ extShr, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev f₁ ty₁ a₁) ∧
           ((ty₁.hasBorrows = false → f₁ = .sym (base + (k + 0)) ty₁ ∧ s₁ = .none ∧ F₁ = BorShrFracMap.empty) ∧
            (ty₁.hasBorrows = true → ∃ e₁, ΓB''.get? σ₁ = some e₁ ∧ f₁ = e₁.valSym ∧ s₁ = e₁.inner ∧ F₁ = e₁.fracMap ∧ e₁.origTy = ty₁))⌝ ∗
          (∀ (F_h : BorShrFracMap), ⌜F_h = F₁⌝ -∗
            ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_h f₁ ty₂₁ v₁ ∗
            OwnSymBInner sc.env L'' Γ_ev ΓB'' S'' γt s₁ f₁ ty₁) := by
      cases hb : ty₁.hasBorrows with
      | false =>
        simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
        have hat := h_at 0 σ₁ ty₁ rfl rfl hb
        have hco := sbOssBindCongr hat.1 hat.2 (hsym_w σ₁ ty₁ (.head _) hb)
        have hev_a : valsB_ev (base + (k + 0)) ty₁ = some a₁ := (hat.2 ty₁).trans hbind.1
        iintro H0; iexists (.sym (base + (k + 0)) ty₁), .none, BorShrFracMap.empty
        isplitr
        · ipureintro; refine ⟨(by simp [SymVal.hasNoSymB]), (by simp [SymVal.hasLoans]), (by simp [SymVal.canMove]), (fun _ => by simp [SymVal.isPlain]), fun s τ₀ hs => by cases hs; exact hco,
            ⟨∅, .sym hev_a ((eqUpToErasedRegions_iff ty₁ ty₁).mpr rfl) rfl⟩,
            fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
        · iintro %F_h _; isplitl [H0]
          · irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
            cases sc.env.resolve? ty₂₁ with
            | none => iintro H; iexact H
            | some H_r =>
              iintro ⟨%a, %hb', Ho⟩; iexists a; isplitr
              · ipureintro; rcases hb' with ⟨b, hg, hH, hv⟩; exact ⟨b, hat.1.trans hg, hH, hv⟩
              · iexact Ho
          · iapply (OwnSymBInner_none_iff sc.env L'' Γ_ev ΓB'' S'' γt (.sym (base + (k + 0)) ty₁) ty₁).mpr; itrivial
      | true =>
        simp only [SymVal.mkSym, hb, ↓reduceIte]
        iintro H0; icases (OwnValLoanFrac_symB_iff sc.env L'' Γ'' ΓB'' S'' γt (F_w.atIdx k) σ₁ ty₁ ty₂₁ v₁).1 $$ H0 with ⟨%e₁, %hg₁, Hv₁, Hin₁⟩
        obtain ⟨horig, hpl₁, a_b, extShr, ha_b, hev_b⟩ := hsymB_w σ₁ ty₁ e₁ (.head _) hb hg₁
        have ha_eq : a_b = a₁ := Option.some.inj (ha_b.symm.trans hbind.1); subst ha_eq
        have hsp1 := hsp_ΓB σ₁ e₁ hg₁
        have hev_ev := sbEvalEmptyStaticCongr (vals₁ := valsB'') (vals₂ := valsB_ev)
          (fun s hs τ₀ => (h_lt s (hsp1.1 s hs)).2 τ₀) hstat_ev hev_b
        iexists e₁.valSym, e₁.inner, e₁.fracMap
        isplitr
        · ipureintro; refine ⟨e₁.noSymB, e₁.noLoans, e₁.canMove, (fun h => by cases h),
            fun s τ₀ hs => sbOssBindCongr (h_lt s (hsp1.1 s (sb_containsSymTy_containsSym hs))).1 (h_lt s (hsp1.1 s (sb_containsSymTy_containsSym hs))).2 (hpl₁ s τ₀ hs),
            ⟨extShr, hev_ev⟩, (fun h => by cases h), fun _ => ⟨e₁, hg₁, rfl, rfl, rfl, horig⟩⟩
        · iintro %F_h %rfl; isplitl [Hv₁]
          · iapply (ownValLoanFracCore_congr_ctx sc.env γt false (fun _ _ => rfl)
              (fun s hs => (h_lt s (hsp1.1 s hs)).1.symm)
              (fun s hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s]))
              (fun s _ hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s]))
              (fun _ _ => rfl) (fun _ _ => rfl)).1
            iexact Hv₁
          · rw [← horig]; iapply (OwnSymBInner_congr_ctx sc.env γt e₁.inner e₁.valSym e₁.origTy
              (fun _ _ => rfl) (fun s hs => (h_lt s (hsp1.2 s hs)).1.symm) (fun _ _ => rfl)).1; iexact Hin₁
    have htl := sbExtractList sc L'' Γ'' ΓB'' S'' γt valsB'' env' base hsp_ΓB
      (k + 1) (σ₂ :: σs) (ty₂ :: tys) (ty₂₂ :: tys₂) (v₂ :: vs) a_tl Γ_ev valsB_ev
      hlen1' hlen2' hlen3' h_lt hstat_ev
      (fun j σⱼ tyⱼ hs ht hbf => by
        have hat := h_at (j + 1) σⱼ tyⱼ (by simp [hs]) (by simp [ht]) hbf
        have heq : base + ((k + 1) + j) = base + (k + (j + 1)) := by simp only [Nat.add_left_comm, Nat.add_comm]
        rw [heq]; exact hat)
      hbind.2 (fun σᵢ tyᵢ hm => hsym_w σᵢ tyᵢ (.tail _ hm)) (fun σᵢ tyᵢ eᵢ hm => hsymB_w σᵢ tyᵢ eᵢ (.tail _ hm)) F_w
    simp only [List.zip_cons_cons, List.map_cons] at htl ⊢
    refine (OwnValLoanFracList_cons_iff sc.env L'' Γ'' ΓB'' S'' γt F_w k _ _ ty₂₁ (ty₂₂ :: tys₂) v₁ (v₂ :: vs)).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    icases hstep_hd $$ Hhd with ⟨%f₁, %s₁, %F₁, %⟨h1, h2, h3, h4, h5, h6, h7a, h7b⟩, Hhw⟩
    icases htl $$ Htl with ⟨%vs_t, %ss_t, %fs_t, %⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩, Htw⟩
    iexists (f₁ :: vs_t), (s₁ :: ss_t), (F₁ :: fs_t)
    isplitr
    · ipureintro; refine ⟨by simp [ht1], by simp [ht2], by simp [ht3], ?_, ?_, ?_, ?_, fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hF ht => ?_⟩
      · intro f hf; rcases List.mem_cons.mp hf with rfl | hmem; exact ⟨h1, h2, h3⟩; exact ht4 f hmem
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem; exact h4; exact ht5 p hmem
      · intro s τ₀ ⟨f, hf, hsf⟩; rcases List.mem_cons.mp hf with rfl | hmem; exact h5 s τ₀ hsf; exact ht6 s τ₀ ⟨f, hmem, hsf⟩
      · cases vs_t with | nil => simp at ht1 | cons f₂ vs_t' => exact ⟨h6, ht7⟩
      · cases i with
        | zero => simp at hf hs hF ht; subst hf hs hF ht; exact ⟨fun h => ⟨σ₁, rfl, h7a h⟩, fun h => let ⟨e₁, he⟩ := h7b h; ⟨σ₁, e₁, rfl, he⟩⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hf hs hF ht
          have htj := ht8 j fᵢ sᵢ Fᵢ tyᵢ hf hs hF ht
          have heq : base + ((k + 1) + j) = base + (k + (j + 1)) := by simp only [Nat.add_left_comm, Nat.add_comm]
          exact ⟨fun h => let ⟨σⱼ, hm⟩ := htj.1 h; ⟨σⱼ, by simpa [heq] using hm⟩, fun h => let ⟨σⱼ, eⱼ, hm⟩ := htj.2 h; ⟨σⱼ, eⱼ, by simpa [heq] using hm⟩⟩
    · iintro %F_old %hF_old
      icases Hhw $$ %(F_old.atIdx k) [] with ⟨Hv', Hin'⟩
      · ipureintro; simpa using hF_old 0 F₁ rfl
      icases Htw $$ %F_old [] with ⟨Htv', Htin'⟩
      · ipureintro; intro j Fⱼ hj
        have hdj := hF_old (j + 1) Fⱼ (by simpa using hj)
        have heq : k + (j + 1) = (k + 1) + j := by omega
        exact heq ▸ hdj
      isplitl [Hv' Htv']
      · have hl_eq : ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old k
            (f₁ :: vs_t) (ty₂₁ :: ty₂₂ :: tys₂) (v₁ :: v₂ :: vs) =
            iprop(ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false (F_old.atIdx k) f₁ ty₂₁ v₁ ∗
              ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old (k + 1) vs_t (ty₂₂ :: tys₂) (v₂ :: vs)) := by
          rw [ownValLoanFracListCore.eq_def]
        rw [hl_eq]; isplitl [Hv']; · iexact Hv'
        iexact Htv'
      · iapply (OwnSymBInnerList_cons_iff sc.env L'' Γ_ev ΓB'' S'' γt s₁ ss_t f₁ vs_t ty₁ (ty₂ :: tys)).2
        iframe Hin' Htin'
  | _, [], _ :: _, _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, [], _, _ :: _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, [], _, _, _ :: _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, _ :: _, [], _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, _ :: _, _, [], _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, _ :: _, _, _, [], _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, [_], _ :: _ :: _, _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, [_], _, _ :: _ :: _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, [_], _, _, _ :: _ :: _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, _ :: _ :: _, [_], _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, _ :: _ :: _, _, [_], _, _, _, _, h1, h2, h3, _, _, _, _, _, _, _
  | _, _ :: _ :: _, _, _, [_], _, _, _, h1, h2, h3, _, _, _, _, _, _, _ => by
    exfalso; simp only [List.length_cons, List.length_nil] at h1 h2 h3; omega

theorem sbRepackShrOnlyList (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (ΓB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (k : Nat) (σs : List SymId) (tys τs₂ : List SymTy)
      (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (fs_b : List BorShrFracMap)
      (F_old F_w : BorShrFracMap),
      σs.length = tys.length → vs_b.length = tys.length → ss_b.length = tys.length → fs_b.length = tys.length →
      (∀ i Fᵢ, fs_b[i]? = some Fᵢ → F_old.atIdx (k + i) = Fᵢ) →
      (∀ (i : Nat) fᵢ sᵢ Fᵢ tyᵢ, vs_b[i]? = some fᵢ → ss_b[i]? = some sᵢ → fs_b[i]? = some Fᵢ → tys[i]? = some tyᵢ →
        (tyᵢ.hasBorrows = false → fᵢ.isPlain = true ∧ sᵢ = .none) ∧
        (tyᵢ.hasBorrows = true → ∃ σᵢ eᵢ, σs[i]? = some σᵢ ∧ ΓB.get? σᵢ = some eᵢ ∧ fᵢ = eᵢ.valSym ∧ sᵢ = eᵢ.inner ∧ Fᵢ = eᵢ.fracMap ∧ eᵢ.origTy = tyᵢ)) →
      ownValShrOnlyListCore env L ΓB S γt false F_old k vs_b τs₂ ∗
      ownSymBInnerShrOnlyListCore env L ΓB S γt ss_b vs_b tys ⊢@{IProp GF}
        ownValShrOnlyListCore env L ΓB S γt true F_w k ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) τs₂
  | _, [], [], τs₂, [], [], [], _, _, _, _, _, _, _, _ => by
    rw [List.zip_nil_left, List.map_nil]; simp only [ownValShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]; iintro ⟨_, _⟩; itrivial
  | k, σ₁ :: σs, ty₁ :: tys, τs₂, f₁ :: vs_b, s₁ :: ss_b, F₁ :: fs_b, F_old, F_w, h1, h2, h3, h4, hF, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3 h4
    cases τs₂ with
    | nil => simp only [List.zip_cons_cons, List.map_cons]; simp only [ownValShrOnlyListCore.eq_def]; iintro _; itrivial
    | cons τ₂₁ τs₂ =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]
      have hhd_m := hmem 0 f₁ s₁ F₁ ty₁ rfl rfl rfl rfl
      have htl := sbRepackShrOnlyList env L ΓB S γt (k + 1) σs tys τs₂ vs_b ss_b fs_b F_old F_w h1 h2 h3 h4
        (fun i Fᵢ hi => by have := hF (i + 1) Fᵢ (by simpa using hi); exact Nat.add_right_comm k 1 i ▸ this)
        (fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hFi ht => by
          have := hmem (i + 1) fᵢ sᵢ Fᵢ tyᵢ (by simpa using hf) (by simpa using hs) (by simpa using hFi) (by simpa using ht)
          exact ⟨fun h => this.1 h, fun h => let ⟨σᵢ, eᵢ, hsi, rest⟩ := this.2 h; ⟨σᵢ, eᵢ, by simpa using hsi, rest⟩⟩)
      iintro ⟨⟨Hv1, Htv⟩, ⟨Hin1, Htin⟩⟩
      isplitr [Htv Htin]
      · cases hb : ty₁.hasBorrows with
        | false =>
          simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
          have hrw0 : ownValShrOnlyCore env L ΓB S γt true (F_w.atIdx k) (.sym σ₁ ty₁) τ₂₁ = iprop(emp) := by
            rw [ownValShrOnlyCore.eq_def]
          rw [hrw0]; itrivial
        | true =>
          obtain ⟨σ₁', e₁, hs1, hg1, hf1, hsi1, hFi1, horig1⟩ := hhd_m.2 hb
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hs1; subst hs1
          simp only [SymVal.mkSym, hb, ↓reduceIte]
          have hrw : ownValShrOnlyCore env L ΓB S γt true (F_w.atIdx k) (.symB σ₁ ty₁) τ₂₁ =
              iprop(ownValShrOnlyCore env L ΓB S γt false e₁.fracMap e₁.valSym τ₂₁ ∗
                ownSymBInnerShrOnlyCore env L ΓB S γt e₁.inner e₁.valSym e₁.origTy) := by
            rw [ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, hg1]
          rw [hrw]
          have hFeq : F_old.atIdx k = e₁.fracMap := (hF 0 F₁ rfl).trans hFi1
          rw [← hf1, ← hsi1, ← horig1, ← hFeq]; iframe Hv1 Hin1
      · iapply htl; iframe Htv Htin
  | _, [], _ :: _, _, _, _, _, _, _, h1, h2, h3, h4, _, _
  | _, _ :: _, [], _, _, _, _, _, _, h1, h2, h3, h4, _, _
  | _, _, [], _, _ :: _, _, _, _, _, h1, h2, h3, h4, _, _
  | _, _, _ :: _, _, [], _, _, _, _, h1, h2, h3, h4, _, _
  | _, _, [], _, _, _ :: _, _, _, _, h1, h2, h3, h4, _, _
  | _, _, _ :: _, _, _, [], _, _, _, h1, h2, h3, h4, _, _
  | _, _, [], _, _, _, _ :: _, _, _, h1, h2, h3, h4, _, _
  | _, _, _ :: _, _, _, _, [], _, _, h1, h2, h3, h4, _, _ => by
    exfalso; simp only [List.length_cons, List.length_nil] at h1 h2 h3 h4; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sb_structAdtFields?_to_fieldSymTys
    {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    (hadt : structAdtFields? krateEnv opaqueAdts id rs ts cs trs = some (var?, fieldTys)) :
    match var? with
    | none => structFieldSymTys? krateEnv id rs ts cs trs = some fieldTys
    | some (vid, disc) => enumVariantFieldSymTys? krateEnv id vid disc rs ts cs trs = some fieldTys := by
  have hadt' := hadt
  dsimp only [structAdtFields?] at hadt'
  cases hop : opaqueAdts.contains id <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hadt'
  · cases htd : (krateEnv.typeDecls[id]?).join <;> simp only [htd] at hadt'
    · cases hadt'
    · rename_i td
      split at hadt'; · cases hadt'
      split at hadt'; · cases hadt'
      cases hkind : td.kind with
      | Struct fields =>
        rw [hkind] at hadt'; dsimp only at hadt'
        split at hadt'; · cases hadt'
        rename_i rawTys hmap
        dsimp only at hadt'
        split at hadt'; · cases hadt'
        rename_i hns
        simp only [Pure.pure] at hadt'
        rcases hadt' with ⟨rfl, rfl⟩
        have hlist : SymTy.ofLLBCTyList? krateEnv 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 = some rawTys := by
          clear htd hkind hadt hns
          induction fields generalizing rawTys with
          | nil => cases hmap; rw [SymTy.ofLLBCTyList?.eq_def]; rfl
          | cons f fs ih =>
            rw [List.map_cons, SymTy.ofLLBCTyList?.eq_def]; dsimp only
            change Option.bind (SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty))
              (fun y => Option.bind _ (fun ys => some (y :: ys))) = some rawTys at hmap
            cases hy : SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty) with
            | none => rw [hy] at hmap; cases hmap
            | some y =>
              rw [hy] at hmap; dsimp only [Option.bind] at hmap
              split at hmap; · cases hmap
              rename_i ys hys; cases hmap; simp [ih ys hys, Pure.pure]
        simp only [structFieldSymTys?, htd, hkind, hlist]
      | Enum vs =>
        rw [hkind] at hadt'
        cases vs with
        | nil => cases hadt'
        | cons vd tl =>
          cases tl with
          | cons _ _ => cases hadt'
          | nil =>
            dsimp only at hadt'
            split at hadt'; · cases hadt'
            rename_i rawTys hmap
            dsimp only at hadt'
            split at hadt'; · cases hadt'
            rename_i hns
            simp only [Pure.pure] at hadt'
            rcases hadt' with ⟨rfl, rfl⟩
            have hlist : SymTy.ofLLBCTyList? krateEnv 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 = some rawTys := by
              clear htd hkind hadt hns
              generalize vd.fields = vfs at hmap ⊢
              induction vfs generalizing rawTys with
              | nil => cases hmap; rw [SymTy.ofLLBCTyList?.eq_def]; rfl
              | cons f fs ih =>
                rw [List.map_cons, SymTy.ofLLBCTyList?.eq_def]; dsimp only
                change Option.bind (SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty))
                  (fun y => Option.bind _ (fun ys => some (y :: ys))) = some rawTys at hmap
                cases hy : SymTy.ofLLBCTy? krateEnv 16 (substLLBCConstsSym cs f.ty) with
                | none => rw [hy] at hmap; cases hmap
                | some y =>
                  rw [hy] at hmap; dsimp only [Option.bind] at hmap
                  split at hmap; · cases hmap
                  rename_i ys hys; cases hmap; simp [ih ys hys, Pure.pure]
            simp only [enumVariantFieldSymTys?, htd, hkind, List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte, hlist]
      | Union _ | Opaque | Alias _ | Error _ => rw [hkind] at hadt'; cases hadt'
  · cases hadt'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sb_ovsStripPatternsCore_ne_pattern : ∀ (τ b : SymTy) (pat : TypePattern),
    ovsStripPatternsCore τ ≠ .pattern b pat
  | .pattern t _, b, pat => sb_ovsStripPatternsCore_ne_pattern t b pat
  | .scalar _, _, _ | .tuple _, _, _ | .array _ _, _, _ | .slice _, _, _ | .adt _ _ _ _ _, _, _
  | .box _, _, _ | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _
  | .typeVar _, _, _ | .traitType _ _, _, _ | .never, _, _ => by intro h; cases h

private theorem sb_hextr_tuple_or_struct {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L'' : LLBC.Loan → LLBC.Loan) (Γ'' Γ_ev : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv)
    (S'' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F_hole : BorShrFracMap)
    (σs : List SymId) (subTys : List SymTy) (hlen_σ : σs.length = subTys.length)
    (ty_old : SymTy)
    (hshr_split_ok : ∀ (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (_F_old : BorShrFracMap) (_τ_s : SymTy),
      vs_b.length = subTys.length → ss_b.length = subTys.length →
      ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (.tuple vs_b) ty_old ⊢@{IProp GF}
        ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b subTys)
    (τ_sub : SymTy) (v_sub : LLBCVal) :
    let w := SymVal.tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt F_hole w τ_sub v_sub ⊢@{IProp GF}
      ∃ (tys₂ : List SymTy) (vs_l : List LLBCVal),
        ⌜tys₂.length = subTys.length ∧ vs_l.length = subTys.length⌝ ∗
        OwnValLoanFracList sc.env L'' Γ'' ΓB'' S'' γt F_hole 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs_l ∗
        (∀ vs_b F_old, ⌜vs_b.length = subTys.length⌝ -∗
          ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old 0 vs_b tys₂ vs_l -∗
          ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old (.tuple vs_b) τ_sub v_sub) ∗
        (∀ vs_b ss_b F_old, ⌜vs_b.length = subTys.length ∧ ss_b.length = subTys.length⌝ -∗
          ownValShrOnlyCore sc.env L'' ΓB'' S'' γt false F_old (.tuple vs_b) τ_sub ∗
          ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (.tuple vs_b) ty_old -∗
          ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt false F_old 0 vs_b tys₂ ∗
          ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b subTys) ∗
        (ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt true F_hole 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ -∗
          OwnValShrOnly sc.env L'' ΓB'' S'' γt F_hole w τ_sub) := by
  intro w
  have hnot_w : (∀ s τ₀, w ≠ .sym s τ₀ ∧ w ≠ .symB s τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧
      (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀) := by
    dsimp only [w]
    exact ⟨fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩, (fun _ _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  refine (ownValLoanFrac_stripPatterns_mp w hnot_w τ_sub v_sub).trans ?_
  cases hst : ovsStripPatternsCore τ_sub with
  | tuple τs₂ =>
    cases v_sub with
    | tuple vs_l =>
      refine (OwnValLoanFrac_tuple_iff sc.env L'' Γ'' ΓB'' S'' γt F_hole _ τs₂ vs_l).1.trans ?_
      iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_map, List.length_zip, hlen_σ, Nat.min_self] at hl1 hl2
      iexists τs₂, vs_l; isplitr; · ipureintro; exact ⟨hl1.symm, hl2⟩
      isplitl [Hlist]; · iexact Hlist
      isplitr
      · iintro %vs_b %F_old %hlv Hlist'
        iapply (sb_ownValLoanFracCore_pattern_mpr sc.env L'' Γ_ev ΓB'' S'' γt F_old (.tuple vs_b) (Or.inl ⟨vs_b, rfl⟩))
        rw [hst, ownValLoanFracCore.eq_def]; dsimp only
        have hc : (vs_b.length == τs₂.length && vs_l.length == vs_b.length) = true := by
          simp [hlv, hl1, hl2]
        simp only [hc, ↓reduceIte]; iexact Hlist'
      isplitr
      · iintro %vs_b %ss_b %F_old %⟨hlv, hls⟩ ⟨H1, H2⟩
        rw [ownValShrOnlyCore.eq_def]; simp only [hst]
        isplitl [H1]; · iexact H1
        iapply (hshr_split_ok vs_b ss_b F_old τ_sub hlv hls); iexact H2
      · iintro H; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def]; simp only [hst]; iexact H
    | _ => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; cases hf
  | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
    cases hft : structFieldSymTys? sc.env.krate id₂ rs₂ ts₂ cs₂ trs₂ with
    | none => cases v_sub <;> (dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; (try simp only [hft]); iintro %hf; cases hf)
    | some fTys₂ => cases v_sub with
      | tuple vs_l =>
        refine (OwnValLoanFrac_struct_iff sc.env L'' Γ'' ΓB'' S'' γt F_hole _ id₂ rs₂ ts₂ cs₂ trs₂ vs_l hft).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hmap_len : ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty).length = subTys.length := by
          simp only [List.length_map, List.length_zip, hlen_σ, Nat.min_self]
        rw [hmap_len] at hl1 hl2
        iexists fTys₂, vs_l; isplitr; · ipureintro; exact ⟨hl1.symm, hl2⟩
        isplitl [Hlist]; · iexact Hlist
        isplitr
        · iintro %vs_b %F_old %hlv Hlist'
          iapply (sb_ownValLoanFracCore_pattern_mpr sc.env L'' Γ_ev ΓB'' S'' γt F_old (.tuple vs_b) (Or.inl ⟨vs_b, rfl⟩))
          rw [hst, ownValLoanFracCore.eq_def]; dsimp only
          have hc : (vs_b.length == fTys₂.length && vs_l.length == vs_b.length) = true := by
            simp [hlv, ← hl1, hl2]
          simp only [hft, hc, ↓reduceIte]; iexact Hlist'
        isplitr
        · iintro %vs_b %ss_b %F_old %⟨hlv, hls⟩ ⟨H1, H2⟩
          rw [ownValShrOnlyCore.eq_def]; simp only [hst, hft]
          isplitl [H1]; · iexact H1
          iapply (hshr_split_ok vs_b ss_b F_old τ_sub hlv hls); iexact H2
        · iintro H; dsimp only [w]; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def]; simp only [hst, hft]; iexact H
      | _ => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; (try simp only [hft]); iintro %hf; cases hf
  | pattern _ _ => exact absurd hst (sb_ovsStripPatternsCore_ne_pattern _ _ _)
  | _ => cases v_sub <;> (dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; cases hf)

private theorem sb_hextr_variant {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L'' : LLBC.Loan → LLBC.Loan) (Γ'' Γ_ev : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv)
    (S'' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F_hole : BorShrFracMap)
    (id : TypeDeclId) (vid : VariantId) (disc : Int)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (σs : List SymId) (subTys : List SymTy) (hlen_σ : σs.length = subTys.length)
    (hen_old : enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some subTys)
    (τ_sub : SymTy) (v_sub : LLBCVal) :
    let w := SymVal.variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt F_hole w τ_sub v_sub ⊢@{IProp GF}
      ∃ (tys₂ : List SymTy) (vs_l : List LLBCVal),
        ⌜tys₂.length = subTys.length ∧ vs_l.length = subTys.length⌝ ∗
        OwnValLoanFracList sc.env L'' Γ'' ΓB'' S'' γt F_hole 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs_l ∗
        (∀ vs_b F_old, ⌜vs_b.length = subTys.length⌝ -∗
          ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old 0 vs_b tys₂ vs_l -∗
          ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old (.variant id vid disc vs_b) τ_sub v_sub) ∗
        (∀ vs_b ss_b F_old, ⌜vs_b.length = subTys.length ∧ ss_b.length = subTys.length⌝ -∗
          ownValShrOnlyCore sc.env L'' ΓB'' S'' γt false F_old (.variant id vid disc vs_b) τ_sub ∗
          ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (.variant id vid disc vs_b) (.adt id rs ts cs trs) -∗
          ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt false F_old 0 vs_b tys₂ ∗
          ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b subTys) ∗
        (ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt true F_hole 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ -∗
          OwnValShrOnly sc.env L'' ΓB'' S'' γt F_hole w τ_sub) := by
  intro w
  have hnot_w : (∀ s τ₀, w ≠ .sym s τ₀ ∧ w ≠ .symB s τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧
      (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀) := by
    dsimp only [w]
    exact ⟨fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩, (fun _ _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  refine (ownValLoanFrac_stripPatterns_mp w hnot_w τ_sub v_sub).trans ?_
  cases hst : ovsStripPatternsCore τ_sub with
  | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
    cases v_sub with
    | variant d₂ vs_l =>
      by_cases hc : id = id₂ ∧ disc = d₂
      · rcases hc with ⟨rfl, rfl⟩
        cases hen : enumVariantFieldSymTys? sc.env.krate id vid disc rs₂ ts₂ cs₂ trs₂ with
        | none => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; iintro %hf; cases hf
        | some vTys₂ =>
          refine (OwnValLoanFrac_variant_iff sc.env L'' Γ'' ΓB'' S'' γt F_hole id vid disc _ rs₂ ts₂ cs₂ trs₂ vs_l hen).1.trans ?_
          iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_map, List.length_zip, hlen_σ, Nat.min_self] at hl1 hl2
          iexists vTys₂, vs_l; isplitr; · ipureintro; exact ⟨hl1.symm, hl2⟩
          isplitl [Hlist]; · iexact Hlist
          isplitr
          · iintro %vs_b %F_old %hlv Hlist'
            iapply (sb_ownValLoanFracCore_pattern_mpr sc.env L'' Γ_ev ΓB'' S'' γt F_old (.variant id vid disc vs_b) (Or.inr (Or.inl ⟨id, vid, disc, vs_b, rfl⟩)))
            rw [hst, ownValLoanFracCore.eq_def]; dsimp only
            have hc2 : (vs_b.length == vTys₂.length && vs_l.length == vs_b.length) = true := by
              simp [hlv, hl1, hl2]
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen, hc2]; iexact Hlist'
          isplitr
          · iintro %vs_b %ss_b %F_old %⟨hlv, hls⟩ ⟨H1, H2⟩
            rw [ownValShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]
            simp only [ovsStripPatternsCore, hst, hen, hen_old, hlv, hls, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            iframe H1 H2
          · iintro H; dsimp only [w]; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def]; simp only [hst, beq_self_eq_true, ↓reduceIte, hen]; iexact H
      · have hf0 : (id == id₂ && disc == d₂) = false := by
          rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
          by_cases h1 : id = id₂
          · right; exact fun h2 => hc ⟨h1, h2⟩
          · left; exact h1
        dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; simp only [hf0, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
    | _ => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; cases hf
  | pattern _ _ => exact absurd hst (sb_ovsStripPatternsCore_ne_pattern _ _ _)
  | _ => cases v_sub <;> (dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; cases hf)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sb_shape_elim {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ty_old : SymTy} {var? : Option (VariantId × Int)} {subTys : List SymTy} :
    (match ty_old, var? with
      | .box innerTy, none => subTys = [innerTy]
      | .tuple elemTys, none => subTys = elemTys
      | .adt id rs ts cs trs, none => structAdtFields? krate opaqueAdts id rs ts cs trs = some (none, subTys)
      | .adt id rs ts cs trs, some (vid, disc) => structAdtFields? krate opaqueAdts id rs ts cs trs = some (some (vid, disc), subTys)
      | _, _ => False) →
    (∃ innerTy, ty_old = .box innerTy) ∨ (∃ elemTys, ty_old = .tuple elemTys) ∨
      (∃ id rs ts cs trs, ty_old = .adt id rs ts cs trs) := by
  cases ty_old <;> cases var? <;> intro h <;> first
    | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩) | cases h

/-- Pointwise `ownsSnap = false` inner step of `anonBranch3_wand_replace_of_symB`
    (reusable both when `C_in.insideLoanShr = false` and inside `ReorgSoundExpandAdtInShrBody`
    when `inshr_ctx_decomposeAtPred` shows no enclosing `.loanShr` has `ownsSnap = true`). -/
theorem anonBranch3_wand_replace_of_symB_at {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    {Ω : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {σ : SymId} {ty_old : SymTy} {var? : Option (VariantId × Int)} {subTys : List SymTy} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hnd : σs.Nodup) (hlen_σ : σs.length = subTys.length)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (h_shape :
      match ty_old, var? with
      | .box innerTy, none => subTys = [innerTy]
      | .tuple elemTys, none => subTys = elemTys
      | .adt id rs ts cs trs, none =>
          structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (none, subTys)
      | .adt id rs ts cs trs, some (vid, disc) =>
          structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (some (vid, disc), subTys)
      | _, _ => False)
    (h_env_vals : ∀ (a_old : sc.ctx.carrier ty_old),
      env_exec.vals σ ty_old = some a_old →
      ∃ tup : rightProdType (subTys.map sc.ctx.carrier),
        (match ty_old, var? with
         | .box innerTy, none => ∀ (h : subTys = [innerTy]),
             cast (congrArg (fun ts => rightProdType (ts.map sc.ctx.carrier)) h) tup =
               cast (sc.ctx.carrier_box innerTy) a_old
         | .tuple elemTys, none => ∀ (h : subTys = elemTys),
             cast (congrArg (fun ts => rightProdType (ts.map sc.ctx.carrier)) h) tup =
               cast (sc.ctx.carrier_tuple elemTys) a_old
         | .adt id rs ts cs trs, none =>
             sc.ctx.adtCodec.unpackStruct? id rs ts cs trs subTys a_old = some tup
         | .adt id rs ts cs trs, some (vid, _) =>
             ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_old = some (vid, disc', ⟨subTys, tup⟩)
         | _, _ => False) ∧
        EnvBindsRightProd env'.vals σs subTys tup)
    {ℓ : LLBC.Loan} {C_in : SymValCtx} {τ_in : SymTy} {v_l : LLBCVal} {a_in : sc.ctx.carrier τ_in}
    (hCin_syms : ∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms)
    (hnot_ctx : ∀ s τ₀, (SymVal.symB σ ty_old = .sym s τ₀ ∨ SymVal.symB σ ty_old = .symB s τ₀) →
      s ∉ symsInCtx C_in ∧ s ∉ symBsInCtx C_in)
    (hev_c : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (C_in.plug (.symB σ ty_old)) τ_in a_in)
    (hsr_ℓ : ∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    {L'' : LLBC.Loan → LLBC.Loan} {Γ'' : SymValTypedEnv T GF Eff pc}
    {ΓB'' : SymBValEnv} {S'' : ShrLoanPin T GF Eff pc}
    {valsB'' : SymValEnv sc.ctx} {F_w : BorShrFracMap}
    (hL'' : ∀ ℓ₀, (C_in.plug (match ty_old, var? with
      | .box innerTy, _ => .box (SymVal.mkSym (σs[0]?.getD 0) innerTy)
      | .tuple _, _ => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt _ _ _ _ _, none => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt id _ _ _ _, some (vid, disc) => .variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | _, _ => .unit)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀)
    (hsym'' : ∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug (match ty_old, var? with
      | .box innerTy, _ => .box (SymVal.mkSym (σs[0]?.getD 0) innerTy)
      | .tuple _, _ => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt _ _ _ _ _, none => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt id _ _ _ _, some (vid, disc) => .variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | _, _ => .unit)) → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals s τ₀)
    (hsymB'' : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (match ty_old, var? with
      | .box innerTy, _ => .box (SymVal.mkSym (σs[0]?.getD 0) innerTy)
      | .tuple _, _ => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt _ _ _ _ _, none => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt id _ _ _ _, some (vid, disc) => .variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | _, _ => .unit)) → ΓB''.get? σ₀ = some e₀ →
      e₀.origTy = τ_b ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env'.vals σ₀ τ_b = some a_b ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' e₀.valSym τ_b a_b)
    (huniq_stat : valsB''.StatTypeUniq)
    (hno_in : ∀ ℓ₀, ctxEnclosesLoanShr ℓ₀ C_in = true → S''.ownsSnapFn (L'' ℓ₀) = false) :
    let w := match ty_old, var? with
      | .box innerTy, _ => .box (SymVal.mkSym (σs[0]?.getD 0) innerTy)
      | .tuple _, _ => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt _ _ _ _ _, none => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt id _ _ _ _, some (vid, disc) => .variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | _, _ => .unit
    (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
        (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
        (vals_symB' : SymValEnv sc.ctx) (F_w' : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug (.symB σ ty_old)) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → Γ_symB'.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env_exec.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
       vals_symB'.StatTypeUniq⌝ -∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w' (C_in.plug (.symB σ ty_old)) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w' (C_in.plug (.symB σ ty_old)) τ_in) -∗
    OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt F_w (C_in.plug w) τ_in v_l -∗
    LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
      OwnValShrOnly sc.env L'' ΓB'' S'' γt F_w (C_in.plug w) τ_in := by
  intro w; iintro Hw Hfrac
  icases (expand_focus_ctx_holeTy C_in Γ'' ΓB'' γt F_w w τ_in v_l hno_in) $$ Hfrac with ⟨%τ_sub, %v_sub, %hs_hole, Hsub, Hwand⟩
  obtain ⟨a_hole, hev_hole⟩ := evalSymVal_ctx_extract hbcoh C_in (.symB σ ty_old) hs_hole hev_c
  obtain ⟨a_old, hget_old⟩ := evalSymVal_symB_get_some (fun _ h => by cases ty_old <;> cases var? <;> simp at h_shape <;> cases h) hev_hole
  obtain ⟨tup, htup_shape, hbind_tup⟩ := h_env_vals a_old hget_old
  let base := freshSymAbove Ω ΓB'' [] [C_in.plug w, C_in.plug (.symB σ ty_old)] (σ :: σs)
  have hsp : ∀ x ≥ base, ¬ Ω.containsSym x ∧ (∀ a ∈ σ :: σs, x ≠ a) ∧ (∀ sn ∈ [C_in.plug w, C_in.plug (.symB σ ty_old)], sn.containsSym x = false) ∧
      (∀ s₀ e₀, ΓB''.get? s₀ = some e₀ → s₀ ≠ x ∧ e₀.valSym.containsSym x = false ∧ e₀.inner.containsPlainSym x = false) :=
    fun x hx => sb_freshSymAbove_ge_full hx
  have hlt_all : ∀ s ∈ Ω.allSyms, s < base := fun s hs => Classical.byContradiction fun hge =>
    (hsp s (Nat.le_of_not_lt hge)).1 ((mem_allSyms_iff_containsSym Ω s).mp hs)
  have hlt_ΓB : ∀ s₀ e₀, ΓB''.get? s₀ = some e₀ → s₀ < base ∧ (∀ x, e₀.valSym.containsSym x = true → x < base) ∧ (∀ x, e₀.inner.containsPlainSym x = true → x < base) :=
    fun s₀ e₀ hg => ⟨Classical.byContradiction (fun hge => ((hsp s₀ (Nat.le_of_not_lt hge)).2.2.2 s₀ e₀ hg).1 rfl),
      fun x hx => Classical.byContradiction (fun hge => by
        have h1 := ((hsp x (Nat.le_of_not_lt hge)).2.2.2 s₀ e₀ hg).2.1
        rw [h1] at hx; cases hx),
      fun x hx => Classical.byContradiction (fun hge => by
        have h2 := ((hsp x (Nat.le_of_not_lt hge)).2.2.2 s₀ e₀ hg).2.2
        rw [h2] at hx; cases hx)⟩
  let Γ_ev := (sbEvacPlainEnv base env' 0 σs subTys Γ'' valsB'').1
  let valsB_ev := (sbEvacPlainEnv base env' 0 σs subTys Γ'' valsB'').2
  have h_lt : ∀ s < base, Γ_ev.get? s = Γ''.get? s ∧ ∀ τ, valsB_ev s τ = valsB'' s τ :=
    fun _ hs => sbEvacPlainEnv_lt base env' 0 σs subTys Γ'' valsB'' hs
  have hstat_ev : ∀ ℓ τ, valsB_ev.stat ℓ τ = valsB''.stat ℓ τ := sbEvacPlainEnv_stat base env' 0 σs subTys Γ'' valsB''
  have h_at : ∀ j σⱼ tyⱼ, σs[j]? = some σⱼ → subTys[j]? = some tyⱼ → tyⱼ.hasBorrows = false →
      Γ_ev.get? (base + (0 + j)) = Γ''.get? σⱼ ∧ ∀ τ, valsB_ev (base + (0 + j)) τ = env'.vals σⱼ τ :=
    fun j _ _ hs ht hb => sbEvacPlainEnv_at base env' 0 j σs subTys Γ'' valsB''
      (fun s hm => sb_mem_avoid_lt_freshSymAbove (.tail _ hm)) hs ht hb
  have hw_pl : w.hasLoans = false ∧ (∀ ℓ', w.containsBorrowShrRes ℓ' = false) ∧ (∀ ℓ', w.containsBorrowMut ℓ' = false) := by
    have hmk_f : ∀ s t, (SymVal.mkSym s t).hasLoans = false ∧ (∀ ℓ', (SymVal.mkSym s t).containsBorrowShrRes ℓ' = false) ∧
        (∀ ℓ', (SymVal.mkSym s t).containsBorrowMut ℓ' = false) := fun s t => by
      cases ht : t.hasBorrows <;>
        exact ⟨by simp [SymVal.mkSym, ht, SymVal.hasLoans],
          fun ℓ' => by simp [SymVal.mkSym, ht, SymVal.containsBorrowShrRes],
          fun ℓ' => by simp [SymVal.mkSym, ht, SymVal.containsBorrowMut]⟩
    cases ty_old with
    | box innerTy =>
      cases var? with
      | some _ => simp at h_shape
      | none => simp only [w, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut]; exact hmk_f _ _
    | tuple elemTys =>
      cases var? with
      | some _ => simp at h_shape
      | none =>
        simp only [w]
        exact ⟨by simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
          fun ℓ' => by simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
          fun ℓ' => by simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
    | adt _ _ _ _ _ =>
      cases var? with
      | none =>
        simp only [w]
        exact ⟨by simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
          fun ℓ' => by simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
          fun ℓ' => by simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
      | some _ =>
        simp only [w]
        exact ⟨by simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
          fun ℓ' => by simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
          fun ℓ' => by simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
    | _ => cases var? <;> simp at h_shape
  have hno_ctx_plug : ∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
    have hpl := val_plug_inv_props (v_old := .symB σ ty_old) (w := w) (by simp [SymVal.hasLoans]) hw_pl.1
      (fun _ => by simp [SymVal.containsBorrowShrRes]) hw_pl.2.1 (fun _ => by simp [SymVal.containsBorrowMut]) hw_pl.2.2 C_in
    rw [← hpl.1 ℓ₀] at hc; exact hL'' ℓ₀ hc
  have hw_field_sy : ∀ σᵢ tyᵢ, (σᵢ, tyᵢ) ∈ σs.zip subTys → tyᵢ.hasBorrows = false →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals σᵢ tyᵢ := fun σᵢ tyᵢ hmz hbf => by
    have hm_w : symValContainsSymTy σᵢ tyᵢ w := by
      cases ty_old with
      | box innerTy =>
        cases var? with
        | some _ => simp at h_shape
        | none =>
          simp only at h_shape; subst h_shape; cases σs with | nil => simp at hlen_σ | cons s₀ ss => cases ss with | cons _ _ => simp at hlen_σ | nil =>
            simp at hmz; rcases hmz with ⟨rfl, rfl⟩; simp only [w]; exact .box (by simp [SymVal.mkSym, hbf]; exact .sym)
      | tuple _ =>
        cases var? with | some _ => simp at h_shape | none =>
          simp only [w]; exact .tuple (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbf]; exact .sym)
      | adt _ _ _ _ _ =>
        cases var? with
        | none => simp only [w]; exact .tuple (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbf]; exact .sym)
        | some _ => simp only [w]; exact .variant (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbf]; exact .sym)
      | _ => cases var? <;> simp at h_shape
    exact hsym'' σᵢ tyᵢ (symValContainsSymTy_plug_of_hole C_in hm_w)
  have hw_field_syB : ∀ σᵢ tyᵢ eᵢ, (σᵢ, tyᵢ) ∈ σs.zip subTys → tyᵢ.hasBorrows = true → ΓB''.get? σᵢ = some eᵢ →
      eᵢ.origTy = tyᵢ ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ eᵢ.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier tyᵢ) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env'.vals σᵢ tyᵢ = some a_b ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' eᵢ.valSym tyᵢ a_b := fun σᵢ tyᵢ eᵢ hmz hbt hg => by
    have hm_w : symValContainsSymBTy σᵢ tyᵢ w := by
      cases ty_old with
      | box innerTy =>
        cases var? with
        | some _ => simp at h_shape
        | none =>
          simp only at h_shape; subst h_shape; cases σs with | nil => simp at hlen_σ | cons s₀ ss => cases ss with | cons _ _ => simp at hlen_σ | nil =>
            simp at hmz; rcases hmz with ⟨rfl, rfl⟩; simp only [w]; exact .box (by simp [SymVal.mkSym, hbt]; exact .symB)
      | tuple _ =>
        cases var? with | some _ => simp at h_shape | none =>
          simp only [w]; exact .tuple (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbt]; exact .symB)
      | adt _ _ _ _ _ =>
        cases var? with
        | none => simp only [w]; exact .tuple (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbt]; exact .symB)
        | some _ => simp only [w]; exact .variant (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbt]; exact .symB)
      | _ => cases var? <;> simp at h_shape
    have hmem_plug : ∀ C : SymValCtx, symValContainsSymBTy σᵢ tyᵢ (C.plug w) := fun C => by
      induction C with
      | hole => exact hm_w
      | box _ ih => exact .box ih
      | borrowMut _ _ ih => exact .borrowMut ih
      | loanShr _ _ ih => exact .loanShr ih
      | tuple _ _ _ ih => exact .tuple (by simp) ih
      | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
      | array _ _ _ _ ih => exact .array (by simp) ih
      | slice _ _ _ _ ih => exact .slice (by simp) ih
    exact hsymB'' σᵢ tyᵢ eᵢ (hmem_plug C_in) hg
  have hfinish : ∀ (e_old : SymBValEntry),
      e_old.origTy = ty_old →
      (∀ s τ₀, symValContainsSymTy s τ₀ e_old.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) →
      (∃ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare,
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev e_old.valSym ty_old a_old) →
      (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
        ⌜(∀ σ, σ ∈ symsInCtx C_in → Γ'.get? σ = Γ''.get? σ) ∧
         (∀ σ, σ ∈ symBsInCtx C_in → Γ_symB'.get? σ = ΓB''.get? σ) ∧
         (∀ σ e, σ ∈ symBsInCtx C_in → ΓB''.get? σ = some e →
           ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ''.get? σ') ∧
         (∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → S''.ownsSnapFn (L'' ℓ) = false) ∧
         (isUnsizedTarget sc.env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
        OwnValLoanFrac sc.env L'' Γ' Γ_symB' S'' γt (F_w.atCtx C_in) v_hole' τ_sub v_sub -∗
        OwnValLoanFrac sc.env L'' Γ' Γ_symB' S'' γt F_w (C_in.plug v_hole') τ_in v_l) ∗
      (∀ (L''_i : LLBC.Loan → LLBC.Loan) (Γ''_i : SymValTypedEnv T GF Eff pc) (ΓB''_i : SymBValEnv)
        (S''_i : ShrLoanPin T GF Eff pc) (valsB''_i : SymValEnv sc.ctx) (F_w_i : BorShrFracMap),
        ⌜(∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L''_i ℓ₀ = L ℓ₀) ∧
         (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.symB σ ty_old)) → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ''_i env_exec.vals s₀ τ₀) ∧
         (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → ΓB''_i.get? σ₀ = some e₀ →
           e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ''_i valsB''_i s τ₀) ∧
           ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
             env_exec.vals σ₀ τ_b = some a_b ∧
             EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB''_i e₀.valSym τ_b a_b) ∧
         valsB''_i.StatTypeUniq⌝ -∗
        OwnValLoanFrac sc.env L''_i Γ''_i ΓB''_i S''_i γt F_w_i (C_in.plug (.symB σ ty_old)) τ_in v_l -∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
          OwnValShrOnly sc.env L''_i ΓB''_i S''_i γt F_w_i (C_in.plug (.symB σ ty_old)) τ_in) ∗
      (OwnValLoanFrac sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) (.symB σ ty_old) τ_sub v_sub) ∗
      (OwnValShrOnly sc.env L'' (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) (.symB σ ty_old) τ_sub -∗
        OwnValShrOnly sc.env L'' ΓB'' S'' γt (F_w.atCtx C_in) w τ_sub) ⊢@{IProp GF}
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L'' ΓB'' S'' γt F_w (C_in.plug w) τ_in := by
    intro e_old horig_old hplain_old ⟨ext_old, heval_old⟩
    let ΓB_ev := ΓB''.insert σ e_old
    have hsym_plug : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.symB σ ty_old)) →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev env_exec.vals s₀ τ₀ := fun s₀ τ₀ hs => by
      rcases symValContainsSymTy_plug_cases C_in hs with h0 | ⟨hm_ctx, h_all⟩
      · cases h0
      · have hm_om := hCin_syms s₀ hm_ctx
        have hns_σs : s₀ ∉ σs := fun hm => hfresh_σs s₀ hm ((mem_allSyms_iff_containsSym Ω s₀).mp hm_om)
        exact sbOssBindCongr (h_lt s₀ (hlt_all s₀ hm_om)).1 (fun τ => (henv_pres s₀ hns_σs τ).symm) (hsym'' s₀ τ₀ (h_all w))
    have hsymB_plug : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → ΓB_ev.get? σ₀ = some e₀ →
        e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env_exec.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev e₀.valSym τ_b a_b := by
      intro σ₀ τ_b e₀ hb hg
      rcases symValContainsSymBTy_plug_cases C_in hb with h0 | ⟨hmB_ctx, h_all⟩
      · cases h0; simp only [ΓB_ev, SymBValEnv.get?_insert_self, Option.some.injEq] at hg; subst hg
        exact ⟨horig_old, hplain_old, a_old, ext_old, hget_old, heval_old⟩
      · have hne : σ₀ ≠ σ := fun h => (hnot_ctx σ ty_old (Or.inr rfl)).2 (h ▸ hmB_ctx)
        rw [SymBValEnv.get?_insert_ne ΓB'' hne e_old] at hg
        obtain ⟨horig, hplain, a_b, extShr, hev_b, heval_b⟩ := hsymB'' σ₀ τ_b e₀ (h_all w) hg
        have hns_σs : σ₀ ∉ σs := fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hCin_syms σ₀ (sb_mem_symBsInCtx_implies_mem_symsInCtx C_in hmB_ctx)))
        have hsp_e := hlt_ΓB σ₀ e₀ hg
        exact ⟨horig, fun s τ₀ hs => sbOssBindCongr (h_lt s (hsp_e.2.1 s (sb_containsSymTy_containsSym hs))).1
            (h_lt s (hsp_e.2.1 s (sb_containsSymTy_containsSym hs))).2 (hplain s τ₀ hs),
          a_b, extShr, (henv_pres σ₀ hns_σs τ_b).symm.trans hev_b,
          sbEvalEmptyStaticCongr (fun s hs τ₀ => (h_lt s (hsp_e.2.1 s hs)).2 τ₀) hstat_ev heval_b⟩
    iintro ⟨Hwand_i, Hw_i, Hhole_old, Hshr_hole_w⟩
    ihave Hfrac_old := Hwand_i $$ %Γ_ev %ΓB_ev %(.symB σ ty_old) [] Hhole_old
    · ipureintro; refine ⟨fun s hs => (h_lt s (hlt_all s (hCin_syms s hs))).1,
        fun s hs => SymBValEnv.get?_insert_ne ΓB'' (show s ≠ σ from fun h => (hnot_ctx σ ty_old (Or.inr rfl)).2 (h ▸ hs)) e_old,
        fun s e hs hg s' hs' => ?_, hno_in, Or.inr trivial⟩
      rcases hs' with h1 | h2
      · exact (h_lt s' ((hlt_ΓB s e hg).2.1 s' h1)).1
      · exact (h_lt s' ((hlt_ΓB s e hg).2.2 s' h2)).1
    have huniq_stat_ev : valsB_ev.StatTypeUniq := fun ℓ τ₁ τ₂ h1 h2 =>
      huniq_stat ℓ τ₁ τ₂ (by simpa [hstat_ev] using h1) (by simpa [hstat_ev] using h2)
    icases Hw_i $$ %L'' %Γ_ev %ΓB_ev %S'' %valsB_ev %F_w %⟨hno_ctx_plug, hsym_plug, hsymB_plug, huniq_stat_ev⟩ Hfrac_old with ⟨Hpay, Hshr⟩
    isplitl [Hpay]
    · unfold LoanMutSlotPayload; dsimp only; split
      · exact .rfl
      · exact BI.sep_mono .rfl (hsr_ℓ τ_in a_in)
    · ihave Hhole : (∀ τ_h, ⌜symValCtxHoleTy? sc.env.krate C_in τ_in = some τ_h⌝ -∗
          OwnValShrOnly sc.env L'' ΓB_ev S'' γt (F_w.atCtx C_in) (.symB σ ty_old) τ_h -∗
          OwnValShrOnly sc.env L'' ΓB'' S'' γt (F_w.atCtx C_in) w τ_h) $$ [Hshr_hole_w]
      · iintro %τ_h %hτ Hh
        have hτ_eq : τ_h = τ_sub := Option.some.inj (hτ.symm.trans hs_hole)
        subst hτ_eq; iapply Hshr_hole_w; iexact Hh
      iapply (ownValShrOnly_replaceInCtx_symB_wand sc.env L'' ΓB_ev ΓB'' S'' γt C_in F_w τ_in
        (fun s hs => SymBValEnv.get?_insert_ne ΓB'' (show s ≠ σ from fun h => (hnot_ctx σ ty_old (Or.inr rfl)).2 (h ▸ hs)) e_old)) $$ Hhole Hshr
  have hlist_path :
      ∀ (hmk_e : List SymVal → SymVal)
        (h_ev_old : ∀ (vs_b : List SymVal) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          vs_b.length = subTys.length →
          EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev vs_b subTys tup →
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev (hmk_e vs_b) ty_old a_old)
        (h_nofB : ∀ vs_b, (∀ f ∈ vs_b, f.hasNoSymB = true) → (hmk_e vs_b).hasNoSymB = true)
        (h_noL : ∀ vs_b, (∀ f ∈ vs_b, f.hasLoans = false) → (hmk_e vs_b).hasLoans = false)
        (h_cm : ∀ vs_b, (∀ f ∈ vs_b, f.canMove = true) → (hmk_e vs_b).canMove = true)
        (h_sy_mem : ∀ vs_b s τ₀, symValContainsSymTy s τ₀ (hmk_e vs_b) → ∃ f ∈ vs_b, symValContainsSymTy s τ₀ f)
        (h_inner_repack : ∀ (vs_b : List SymVal) (ss_b : List SymBInnerSnap),
          vs_b.length = subTys.length → ss_b.length = subTys.length →
          OwnSymBInnerList sc.env L'' Γ_ev ΓB'' S'' γt ss_b vs_b subTys ⊢@{IProp GF}
            OwnSymBInner sc.env L'' Γ_ev ΓB'' S'' γt (.fields ss_b) (hmk_e vs_b) ty_old)
        (h_extract : OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) w τ_sub v_sub ⊢@{IProp GF}
          ∃ (tys₂ : List SymTy) (vs_l : List LLBCVal),
            ⌜tys₂.length = subTys.length ∧ vs_l.length = subTys.length⌝ ∗
            OwnValLoanFracList sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs_l ∗
            (∀ vs_b F_old, ⌜vs_b.length = subTys.length⌝ -∗
              ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old 0 vs_b tys₂ vs_l -∗
              ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old (hmk_e vs_b) τ_sub v_sub) ∗
            (∀ vs_b ss_b F_old, ⌜vs_b.length = subTys.length ∧ ss_b.length = subTys.length⌝ -∗
              ownValShrOnlyCore sc.env L'' ΓB'' S'' γt false F_old (hmk_e vs_b) τ_sub ∗
              ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (hmk_e vs_b) ty_old -∗
              ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt false F_old 0 vs_b tys₂ ∗
              ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b subTys) ∗
            (ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt true (F_w.atCtx C_in) 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ -∗
              OwnValShrOnly sc.env L'' ΓB'' S'' γt (F_w.atCtx C_in) w τ_sub)),
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C_in → Γ'.get? σ = Γ''.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C_in → Γ_symB'.get? σ = ΓB''.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C_in → ΓB''.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ''.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → S''.ownsSnapFn (L'' ℓ) = false) ∧
           (isUnsizedTarget sc.env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac sc.env L'' Γ' Γ_symB' S'' γt (F_w.atCtx C_in) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac sc.env L'' Γ' Γ_symB' S'' γt F_w (C_in.plug v_hole') τ_in v_l) ∗
        (∀ (L''_i : LLBC.Loan → LLBC.Loan) (Γ''_i : SymValTypedEnv T GF Eff pc) (ΓB''_i : SymBValEnv)
          (S''_i : ShrLoanPin T GF Eff pc) (valsB''_i : SymValEnv sc.ctx) (F_w_i : BorShrFracMap),
          ⌜(∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L''_i ℓ₀ = L ℓ₀) ∧
           (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.symB σ ty_old)) → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ''_i env_exec.vals s₀ τ₀) ∧
           (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → ΓB''_i.get? σ₀ = some e₀ →
             e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ''_i valsB''_i s τ₀) ∧
             ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
               env_exec.vals σ₀ τ_b = some a_b ∧
               EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB''_i e₀.valSym τ_b a_b) ∧
           valsB''_i.StatTypeUniq⌝ -∗
          OwnValLoanFrac sc.env L''_i Γ''_i ΓB''_i S''_i γt F_w_i (C_in.plug (.symB σ ty_old)) τ_in v_l -∗
          LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
            OwnValShrOnly sc.env L''_i ΓB''_i S''_i γt F_w_i (C_in.plug (.symB σ ty_old)) τ_in) ∗
        OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) w τ_sub v_sub ⊢@{IProp GF}
        LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
          OwnValShrOnly sc.env L'' ΓB'' S'' γt F_w (C_in.plug w) τ_in := by
    intro hmk_e h_ev_old h_nofB h_noL h_cm h_sy_mem h_inner_repack h_extract
    iintro ⟨Hwand_i, Hw_i, Hsub_i⟩
    icases h_extract $$ Hsub_i with ⟨%tys₂, %vs_l, %⟨ht2, hv2⟩, Hlist, Hfrac_repack, Hshr_split, Hshr_repack⟩
    icases (sbExtractList sc L'' Γ'' ΓB'' S'' γt valsB'' env' base (fun s₀ e₀ hg => (hlt_ΓB s₀ e₀ hg).2)
      0 σs subTys tys₂ vs_l tup Γ_ev valsB_ev hlen_σ ht2 hv2 h_lt hstat_ev h_at hbind_tup hw_field_sy hw_field_syB (F_w.atCtx C_in)) $$ Hlist with
      ⟨%vs_b, %ss_b, %fs_b, %⟨hlv, hls, hlf, hwf_b, hpl_b, hco_b, hper_b, helem_b⟩, Hwand_b⟩
    obtain ⟨ext_old, heval_tup⟩ := evalSymValTuple_of_perFieldExt_of_statUniq sc
      (fun ℓ τ₁ τ₂ h1 h2 => huniq_stat ℓ τ₁ τ₂ (by simpa [hstat_ev] using h1) (by simpa [hstat_ev] using h2))
      vs_b subTys tup hlv hper_b
    let F_old := BorShrFracMap.ofFields fs_b
    have hF_idx : ∀ j Fⱼ, fs_b[j]? = some Fⱼ → F_old.atIdx (0 + j) = Fⱼ := fun j Fⱼ hj => by
      simp only [Nat.zero_add]; exact BorShrFracMap.ofFields_atIdx fs_b hj
    icases Hwand_b $$ %F_old [] with ⟨Hfrac_l, Hin_l⟩
    · ipureintro; exact hF_idx
    let e_old : SymBValEntry :=
      ⟨hmk_e vs_b, ty_old, F_old, h_nofB vs_b fun f hf => (hwf_b f hf).1,
        h_noL vs_b fun f hf => (hwf_b f hf).2.1, h_cm vs_b fun f hf => (hwf_b f hf).2.2, .fields ss_b⟩
    ihave H_hole_frac : OwnValLoanFrac sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) (.symB σ ty_old) τ_sub v_sub $$ [Hfrac_l Hin_l Hfrac_repack]
    · iapply (OwnValLoanFrac_symB_of_get?_iff sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) σ ty_old τ_sub v_sub (SymBValEnv.get?_insert_self ΓB'' σ e_old)).2
      isplitl [Hfrac_l Hfrac_repack]
      · iapply (ownValLoanFracCore_congr_ctx sc.env γt false (fun _ _ => rfl) (fun _ _ => rfl)
          (fun s hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e_old.noSymB s]))
          (fun s _ hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e_old.noSymB s]))
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        iapply Hfrac_repack $$ %vs_b %F_old [] Hfrac_l; ipureintro; exact hlv
      · iapply (OwnSymBInner_congr_ctx sc.env γt e_old.inner e_old.valSym e_old.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
        iapply (h_inner_repack vs_b ss_b hlv hls); iexact Hin_l
    iapply hfinish e_old rfl (fun s τ₀ hs => let ⟨f, hf, hsf⟩ := h_sy_mem vs_b s τ₀ hs; hco_b s τ₀ ⟨f, hf, hsf⟩)
      ⟨ext_old, h_ev_old vs_b ext_old hlv heval_tup⟩
    isplitl [Hwand_i]; · iexact Hwand_i
    isplitl [Hw_i]; · iexact Hw_i
    isplitl [H_hole_frac]; · iexact H_hole_frac
    iintro Hshr_e
    have heq_shr : ownValShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt true (F_w.atCtx C_in) (.symB σ ty_old) τ_sub =
        iprop(ownValShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt false e_old.fracMap e_old.valSym τ_sub ∗
          ownSymBInnerShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt e_old.inner e_old.valSym e_old.origTy) := by
      rw [ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, SymBValEnv.get?_insert_self]
    irevert Hshr_e; unfold OwnValShrOnly; rw [heq_shr]; iintro ⟨H1, H2⟩
    ihave H1' : ownValShrOnlyCore sc.env L'' ΓB'' S'' γt false F_old (hmk_e vs_b) τ_sub $$ [H1]
    · rw [tgt_ownValShrOnlyCore_congr_symB sc.env L'' (ΓB''.insert σ e_old) ΓB'' S'' γt false F_old (hmk_e vs_b) τ_sub (fun h => by cases h)]; iexact H1
    ihave H2' : ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (hmk_e vs_b) ty_old $$ [H2]
    · rw [tgt_ownSymBInnerShrOnlyCore_congr_symB sc.env L'' (ΓB''.insert σ e_old) ΓB'' S'' γt (.fields ss_b) (hmk_e vs_b) ty_old]; iexact H2
    ihave Hsp_s := Hshr_split $$ %vs_b %ss_b %F_old %(by exact ⟨hlv, hls⟩) [H1' H2']
    · iframe H1' H2'
    iapply Hshr_repack
    iapply sbRepackShrOnlyList sc.env L'' ΓB'' S'' γt 0 σs subTys tys₂ vs_b ss_b fs_b F_old (F_w.atCtx C_in) hlen_σ hlv hls hlf hF_idx
      fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hFi ht =>
        have hmi := helem_b i fᵢ sᵢ Fᵢ tyᵢ hf hs hFi ht
        ⟨fun h => let ⟨_, _, hf', hs', _⟩ := hmi.1 h; ⟨by rw [hf']; simp [SymVal.isPlain], hs'⟩,
         fun h => let ⟨σᵢ, eᵢ, hsi, hg, hf', hs', hFi', ho⟩ := hmi.2 h; ⟨σᵢ, eᵢ, hsi, hg, hf', hs', hFi', ho⟩⟩
    iexact Hsp_s
  cases hty : ty_old with
  | box innerTy =>
    subst hty
    cases hvar : var? with
    | some _ => simp [hvar] at h_shape
    | none =>
      subst hvar; simp only at h_shape; subst h_shape
      cases σs with
      | nil => simp at hlen_σ
      | cons σ' ss =>
        cases ss with
        | cons _ _ => simp at hlen_σ
        | nil =>
          have htup_eq : tup = cast (sc.ctx.carrier_box innerTy) a_old := htup_shape rfl
          have hbind1 : env'.vals σ' innerTy = some (cast (sc.ctx.carrier_box innerTy) a_old) := by
            simpa [EnvBindsRightProd, htup_eq] using hbind_tup
          have hw_eq : w = .box (SymVal.mkSym σ' innerTy) := rfl
          have hnot_w : (∀ s τ₀, w ≠ .sym s τ₀ ∧ w ≠ .symB s τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧ (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀) := by
            dsimp only [w]
            exact ⟨fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
          ihave Hsub_s := (ownValLoanFrac_stripPatterns_mp w hnot_w τ_sub v_sub) $$ Hsub
          cases hst : ovsStripPatternsCore τ_sub with
          | box τ_in_sub =>
            cases v_sub with
            | box p_heap inner_v =>
              irevert Hsub_s; dsimp only [w]; simp only [List.getElem?_cons_zero, Option.getD_some]; iintro Hsub_s
              ihave Hbox := (OwnValLoanFrac_box_iff sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) (SymVal.mkSym σ' innerTy) τ_in_sub p_heap inner_v).1 $$ Hsub_s
              cases hb : innerTy.hasBorrows with
              | false =>
                irevert Hbox; simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; iintro Hbox
                have hat := h_at 0 σ' innerTy rfl rfl hb
                have hco := sbOssBindCongr hat.1 hat.2 (hw_field_sy σ' innerTy (.head _) hb)
                have hev_a : valsB_ev (base + (0 + 0)) innerTy = some (cast (sc.ctx.carrier_box innerTy) a_old) := (hat.2 innerTy).trans hbind1
                let e_old : SymBValEntry :=
                  ⟨.box (.sym (base + 0) innerTy), .box innerTy, BorShrFracMap.empty.ofInner, (by simp [SymVal.hasNoSymB]), (by simp [SymVal.hasLoans]), (by simp [SymVal.canMove]), .fields [.none]⟩
                ihave Hfrac_box : OwnValLoanFrac sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) (.symB σ (.box innerTy)) τ_sub (.box p_heap inner_v) $$ [Hbox]
                · iapply (OwnValLoanFrac_symB_of_get?_iff sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) σ (.box innerTy) τ_sub (.box p_heap inner_v) (SymBValEnv.get?_insert_self ΓB'' σ e_old)).2
                  isplitl [Hbox]
                  · iapply (sb_ownValLoanFracCore_pattern_mpr sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt e_old.fracMap (.box (.sym (base + 0) innerTy)) (Or.inr (Or.inr ⟨_, rfl⟩)))
                    rw [hst, ownValLoanFracCore.eq_def]; dsimp only [e_old, ovsStripPatternsCore, BorShrFracMap.ofInner_atInner]
                    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
                    cases sc.env.resolve? τ_in_sub with
                    | none => iexact Hbox
                    | some H_r =>
                      icases Hbox with ⟨%a, %hb', Ho⟩; iexists a; isplitr
                      · ipureintro; rcases hb' with ⟨b, hg, hH, hv⟩; exact ⟨b, hat.1.trans hg, hH, hv⟩
                      · iexact Ho
                  · iapply (OwnSymBInner_fields_box_iff sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt .none (.sym (base + 0) innerTy) innerTy).2
                    iapply (OwnSymBInner_none_iff sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (.sym (base + 0) innerTy) innerTy).2; itrivial
                have hw_b : w = .box (.sym σ' innerTy) := by
                  dsimp only [w]; simp only [List.getElem?_cons_zero, Option.getD_some, SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
                have hfin' := hfinish; rw [hw_b] at hfin'
                have hplain_e : ∀ s τ₀, symValContainsSymTy s τ₀ e_old.valSym →
                    OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀ := fun s τ₀ hs => by
                  dsimp only [e_old] at hs; cases hs with | box hs' => cases hs'; exact hco
                have hev_e : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans ∅)
                    valsB_ev e_old.valSym (.box innerTy) a_old := by
                  dsimp only [e_old]
                  simpa only [cast_cast, cast_eq] using
                    EvalSymVal.box (.sym hev_a ((eqUpToErasedRegions_iff innerTy innerTy).mpr rfl) rfl)
                iapply hfin' e_old rfl hplain_e ⟨∅, hev_e⟩
                isplitl [Hwand]; · { iintro %Γ' %ΓB' %v' %hctx H'; iapply Hwand $$ %Γ' %ΓB' %v' [] H'; ipureintro; exact hctx }
                isplitl [Hw]; · iexact Hw
                isplitl [Hfrac_box]; · iexact Hfrac_box
                iintro _; unfold OwnValShrOnly
                have hshr_goal : ownValShrOnlyCore sc.env L'' ΓB'' S'' γt true (F_w.atCtx C_in) (.box (.sym σ' innerTy)) τ_sub =
                    iprop(emp) := by
                  rw [ownValShrOnlyCore.eq_def]; dsimp only; rw [hst]; dsimp only; rw [ownValShrOnlyCore.eq_def]
                rw [hshr_goal]; itrivial
              | true =>
                irevert Hbox; simp only [SymVal.mkSym, hb, ↓reduceIte]; iintro Hbox
                icases (OwnValLoanFrac_symB_iff sc.env L'' Γ'' ΓB'' S'' γt ((F_w.atCtx C_in).atInner) σ' innerTy τ_in_sub inner_v).1 $$ Hbox with ⟨%e₁, %hg₁, Hv₁, Hin₁⟩
                obtain ⟨horig, hpl₁, a_b, extShr, ha_b, hev_b⟩ := hw_field_syB σ' innerTy e₁ (.head _) hb hg₁
                have ha_eq : a_b = cast (sc.ctx.carrier_box innerTy) a_old := Option.some.inj (ha_b.symm.trans hbind1)
                subst ha_eq
                have hsp1 := (hlt_ΓB σ' e₁ hg₁).2
                have hev_ev := sbEvalEmptyStaticCongr (vals₁ := valsB'') (vals₂ := valsB_ev)
                  (fun s hs τ₀ => (h_lt s (hsp1.1 s hs)).2 τ₀) hstat_ev hev_b
                let e_old : SymBValEntry :=
                  ⟨.box e₁.valSym, .box innerTy, e₁.fracMap.ofInner, (by simpa [SymVal.hasNoSymB] using e₁.noSymB),
                    (by simpa [SymVal.hasLoans] using e₁.noLoans), (by simpa [SymVal.canMove] using e₁.canMove), .fields [e₁.inner]⟩
                ihave Hfrac_box : OwnValLoanFrac sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) (.symB σ (.box innerTy)) τ_sub (.box p_heap inner_v) $$ [Hv₁ Hin₁]
                · iapply (OwnValLoanFrac_symB_of_get?_iff sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt (F_w.atCtx C_in) σ (.box innerTy) τ_sub (.box p_heap inner_v) (SymBValEnv.get?_insert_self ΓB'' σ e_old)).2
                  isplitl [Hv₁]
                  · iapply (sb_ownValLoanFracCore_pattern_mpr sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt e_old.fracMap (.box e₁.valSym) (Or.inr (Or.inr ⟨e₁.valSym, rfl⟩)))
                    rw [hst]
                    have hbox_eq : ownValLoanFracCore sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt false e_old.fracMap (.box e₁.valSym) (.box τ_in_sub) (.box p_heap inner_v) =
                        ownValLoanFracCore sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt false e₁.fracMap e₁.valSym τ_in_sub inner_v := by
                      rw [ownValLoanFracCore.eq_def]; dsimp only [e_old]; rw [BorShrFracMap.ofInner_atInner]
                    rw [hbox_eq]
                    iapply (ownValLoanFracCore_congr_ctx sc.env γt false (fun _ _ => rfl) (fun s hs => (h_lt s (hsp1.1 s hs)).1.symm)
                      (fun s hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s]))
                      (fun s _ hs => absurd hs (by simp [sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s]))
                      (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hv₁
                  · iapply (OwnSymBInner_fields_box_iff sc.env L'' Γ_ev (ΓB''.insert σ e_old) S'' γt e₁.inner e₁.valSym innerTy).2
                    rw [← horig]; iapply (OwnSymBInner_congr_ctx sc.env γt e₁.inner e₁.valSym e₁.origTy
                      (fun _ _ => rfl) (fun s hs => (h_lt s (hsp1.2 s hs)).1.symm) (fun _ _ => rfl)).1; iexact Hin₁
                have hw_b : w = .box (.symB σ' innerTy) := by
                  dsimp only [w]; simp only [List.getElem?_cons_zero, Option.getD_some, SymVal.mkSym, hb, ↓reduceIte]
                have hfin' := hfinish; rw [hw_b] at hfin'
                have hplain_e : ∀ s τ₀, symValContainsSymTy s τ₀ (.box e₁.valSym) →
                    OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀ := by
                  intro s τ₀ hs
                  cases hs with
                  | box hs' =>
                    exact sbOssBindCongr (h_lt s (hsp1.1 s (sb_containsSymTy_containsSym hs'))).1
                      (h_lt s (hsp1.1 s (sb_containsSymTy_containsSym hs'))).2 (hpl₁ s τ₀ hs')
                iapply hfin' e_old rfl hplain_e ⟨extShr, by simpa using EvalSymVal.box hev_ev⟩
                isplitl [Hwand]; · { iintro %Γ' %ΓB' %v' %hctx H'; iapply Hwand $$ %Γ' %ΓB' %v' [] H'; ipureintro; exact hctx }
                isplitl [Hw]; · iexact Hw
                isplitl [Hfrac_box]; · iexact Hfrac_box
                iintro Hshr_e; irevert Hshr_e; unfold OwnValShrOnly
                have heq_b : ownValShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt true (F_w.atCtx C_in) (.symB σ (.box innerTy)) τ_sub =
                    iprop(ownValShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt false e_old.fracMap e_old.valSym τ_sub ∗
                      ownSymBInnerShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt e_old.inner e_old.valSym e_old.origTy) := by
                  rw [ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, SymBValEnv.get?_insert_self]
                rw [heq_b]
                iintro ⟨H1, H2⟩
                have hshr_goal : ownValShrOnlyCore sc.env L'' ΓB'' S'' γt true (F_w.atCtx C_in) (.box (.symB σ' innerTy)) τ_sub =
                    ownValShrOnlyCore sc.env L'' ΓB'' S'' γt true (F_w.atCtx C_in).atInner (.symB σ' innerTy) τ_in_sub := by
                  rw [ownValShrOnlyCore.eq_def]; simp only [hst]
                rw [hshr_goal]
                have heq_r : ownValShrOnlyCore sc.env L'' ΓB'' S'' γt true (F_w.atCtx C_in).atInner (.symB σ' innerTy) τ_in_sub =
                    iprop(ownValShrOnlyCore sc.env L'' ΓB'' S'' γt false e₁.fracMap e₁.valSym τ_in_sub ∗
                      ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt e₁.inner e₁.valSym e₁.origTy) := by
                  rw [ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, hg₁]
                rw [heq_r]
                have h1_eq : ownValShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt false e_old.fracMap e_old.valSym τ_sub =
                    ownValShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt false e₁.fracMap e₁.valSym τ_in_sub := by
                  dsimp only [e_old]; rw [ownValShrOnlyCore.eq_def]; simp only [hst, BorShrFracMap.ofInner_atInner]
                have h2_eq : ownSymBInnerShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt e_old.inner e_old.valSym e_old.origTy =
                    ownSymBInnerShrOnlyCore sc.env L'' (ΓB''.insert σ e_old) S'' γt e₁.inner e₁.valSym innerTy := by
                  dsimp only [e_old]; rw [ownSymBInnerShrOnlyCore.eq_def]; simp only [ovsStripPatternsCore]
                irevert H1 H2; rw [h1_eq, h2_eq]
                iintro H1 H2; isplitl [H1]
                · rw [tgt_ownValShrOnlyCore_congr_symB sc.env L'' (ΓB''.insert σ e_old) ΓB'' S'' γt false e₁.fracMap e₁.valSym τ_in_sub (fun h => by cases h)]; iexact H1
                · rw [← horig, tgt_ownSymBInnerShrOnlyCore_congr_symB sc.env L'' (ΓB''.insert σ e_old) ΓB'' S'' γt e₁.inner e₁.valSym e₁.origTy]; iexact H2
            | _ => irevert Hsub_s; dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; cases hf
          | pattern _ _ => exact absurd hst (sb_ovsStripPatternsCore_ne_pattern _ _ _)
          | _ => irevert Hsub_s; dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; cases hf
  | tuple elemTys =>
    subst hty
    cases hvar : var? with
    | some _ => simp [hvar] at h_shape
    | none =>
      subst hvar; simp only at h_shape; subst h_shape
      have h_shr_ok : ∀ (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (F_old : BorShrFracMap) (τ_s : SymTy),
          vs_b.length = subTys.length → ss_b.length = subTys.length →
          ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (.tuple vs_b) (.tuple subTys) ⊢@{IProp GF}
            ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b subTys := by
        intro vs_b ss_b _ _ hlv hls; rw [ownSymBInnerShrOnlyCore.eq_def]
        simp only [ovsStripPatternsCore, hlv, hls, beq_self_eq_true, Bool.and_self, ↓reduceIte]; exact .rfl
      iapply (hlist_path SymVal.tuple
        (fun vs_b extShr _ hev_tup => .tuple hev_tup (sc.ctx.carrier_tuple subTys) (by
          exact eq_of_heq ((cast_heq _ a_old).symm.trans ((heq_of_eq (htup_shape rfl)).symm.trans (cast_heq _ tup).symm))))
        (fun vs_b hf => by simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hm⟩; simp [hf f hm])
        (fun vs_b hf => by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hm⟩; simp [hf f hm])
        (fun vs_b hf => by simp only [SymVal.canMove, List.all_eq_true, List.mem_attach, true_implies]; intro ⟨f, hm⟩; exact hf f hm)
        (fun vs_b s τ₀ hc => by cases hc with | tuple hf hcf => exact ⟨_, hf, hcf⟩)
        (fun vs_b ss_b hlv hls => by
          iintro Hin; iapply (OwnSymBInner_fields_tuple_iff sc.env L'' Γ_ev ΓB'' S'' γt ss_b vs_b subTys).2
          isplitr; · { ipureintro; exact ⟨hls.trans hlv.symm, hlv⟩ }; iexact Hin)
        (sb_hextr_tuple_or_struct sc L'' Γ'' Γ_ev ΓB'' S'' γt (F_w.atCtx C_in) σs subTys hlen_σ (.tuple subTys) h_shr_ok τ_sub v_sub))
      isplitl [Hwand]; · { iintro %Γ' %ΓB' %v' %hctx H'; iapply Hwand $$ %Γ' %ΓB' %v' [] H'; ipureintro; exact hctx }
      isplitl [Hw]; · iexact Hw
      iexact Hsub
  | adt id rs ts cs trs =>
    subst hty
    cases hvar : var? with
    | none =>
      subst hvar; simp only at h_shape
      have hst_old : structFieldSymTys? sc.env.krate id rs ts cs trs = some subTys := by
        rw [sc.henv_krate]; exact sb_structAdtFields?_to_fieldSymTys h_shape
      have h_shr_ok : ∀ (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (F_old : BorShrFracMap) (τ_s : SymTy),
          vs_b.length = subTys.length → ss_b.length = subTys.length →
          ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (.tuple vs_b) (.adt id rs ts cs trs) ⊢@{IProp GF}
            ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b subTys := by
        intro vs_b ss_b _ _ hlv hls; rw [ownSymBInnerShrOnlyCore.eq_def]
        simp only [ovsStripPatternsCore, hst_old, hlv, hls, beq_self_eq_true, Bool.and_self, ↓reduceIte]; exact .rfl
      iapply (hlist_path SymVal.tuple
        (fun vs_b extShr _ hev_tup => .structAdt (structAdtFields?_fuel_mono hbcoh.aliasFuel_le h_shape) hev_tup
          (sc.ctx.adtCodec.struct_unpack_pack id rs ts cs trs subTys a_old tup htup_shape))
        (fun vs_b hf => by simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hm⟩; simp [hf f hm])
        (fun vs_b hf => by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hm⟩; simp [hf f hm])
        (fun vs_b hf => by simp only [SymVal.canMove, List.all_eq_true, List.mem_attach, true_implies]; intro ⟨f, hm⟩; exact hf f hm)
        (fun vs_b s τ₀ hc => by cases hc with | tuple hf hcf => exact ⟨_, hf, hcf⟩)
        (fun vs_b ss_b hlv hls => by
          iintro Hin; iapply (OwnSymBInner_fields_struct_iff sc.env L'' Γ_ev ΓB'' S'' γt ss_b vs_b id rs ts cs trs hst_old).2
          isplitr; · { ipureintro; exact ⟨hls.trans hlv.symm, hlv⟩ }; iexact Hin)
        (sb_hextr_tuple_or_struct sc L'' Γ'' Γ_ev ΓB'' S'' γt (F_w.atCtx C_in) σs subTys hlen_σ (.adt id rs ts cs trs) h_shr_ok τ_sub v_sub))
      isplitl [Hwand]; · { iintro %Γ' %ΓB' %v' %hctx H'; iapply Hwand $$ %Γ' %ΓB' %v' [] H'; ipureintro; exact hctx }
      isplitl [Hw]; · iexact Hw
      iexact Hsub
    | some p =>
      rcases p with ⟨vid, disc⟩
      subst hvar; simp only at h_shape
      obtain ⟨vd, hvd⟩ := sb_structAdtFields?_enum h_shape
      have hen_old : enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some subTys := by
        rw [sc.henv_krate]; exact sb_structAdtFields?_to_fieldSymTys h_shape
      obtain ⟨disc', hunp⟩ := htup_shape
      iapply (hlist_path (SymVal.variant id vid disc)
        (fun vs_b extShr _ hev_tup => .enumAdt (enumAdtVariantFields?_fuel_mono hbcoh.aliasFuel_le hvd) hev_tup
          (sc.ctx.adtCodec.variant_unpack_pack id rs ts cs trs a_old vid disc' subTys tup hunp))
        (fun vs_b hf => by simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hm⟩; simp [hf f hm])
        (fun vs_b hf => by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hm⟩; simp [hf f hm])
        (fun vs_b hf => by simp only [SymVal.canMove, List.all_eq_true, List.mem_attach, true_implies]; intro ⟨f, hm⟩; exact hf f hm)
        (fun vs_b s τ₀ hc => by cases hc with | variant hf hcf => exact ⟨_, hf, hcf⟩)
        (fun vs_b ss_b hlv hls => by
          iintro Hin; iapply (OwnSymBInner_fields_variant_iff sc.env L'' Γ_ev ΓB'' S'' γt ss_b id vid disc vs_b rs ts cs trs hen_old).2
          isplitr; · { ipureintro; exact ⟨hls.trans hlv.symm, hlv⟩ }; iexact Hin)
        (sb_hextr_variant sc L'' Γ'' Γ_ev ΓB'' S'' γt (F_w.atCtx C_in) id vid disc rs ts cs trs σs subTys hlen_σ hen_old τ_sub v_sub))
      isplitl [Hwand]; · { iintro %Γ' %ΓB' %v' %hctx H'; iapply Hwand $$ %Γ' %ΓB' %v' [] H'; ipureintro; exact hctx }
      isplitl [Hw]; · iexact Hw
      iexact Hsub
  | _ => exfalso; rcases sb_shape_elim h_shape with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [hty] at h <;> cases h

/-- Unified Branch-3 `AnonBranch3WandTransportStatUniq` builder for borrow-bearing `.symB σ ty_old ↦ w` expansions
    covering `.box`, `.tuple`, transparent structs (`.adt`, `var? = none`), and 1-variant enums (`.adt`, `var? = some (vid, disc)`),
    using `SymValEnv.StatTypeUniq` with zero `AnonBranch3SymBExtShrCompat` (`[P1-B107-2]`). -/
theorem anonBranch3_wand_replace_of_symB {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    {Ω : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {σ : SymId} {ty_old : SymTy} {var? : Option (VariantId × Int)} {subTys : List SymTy} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hnd : σs.Nodup) (hlen_σ : σs.length = subTys.length)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (h_shape :
      match ty_old, var? with
      | .box innerTy, none => subTys = [innerTy]
      | .tuple elemTys, none => subTys = elemTys
      | .adt id rs ts cs trs, none =>
          structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (none, subTys)
      | .adt id rs ts cs trs, some (vid, disc) =>
          structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (some (vid, disc), subTys)
      | _, _ => False)
    (h_env_vals : ∀ (a_old : sc.ctx.carrier ty_old),
      env_exec.vals σ ty_old = some a_old →
      ∃ tup : rightProdType (subTys.map sc.ctx.carrier),
        (match ty_old, var? with
         | .box innerTy, none => ∀ (h : subTys = [innerTy]),
             cast (congrArg (fun ts => rightProdType (ts.map sc.ctx.carrier)) h) tup =
               cast (sc.ctx.carrier_box innerTy) a_old
         | .tuple elemTys, none => ∀ (h : subTys = elemTys),
             cast (congrArg (fun ts => rightProdType (ts.map sc.ctx.carrier)) h) tup =
               cast (sc.ctx.carrier_tuple elemTys) a_old
         | .adt id rs ts cs trs, none =>
             sc.ctx.adtCodec.unpackStruct? id rs ts cs trs subTys a_old = some tup
         | .adt id rs ts cs trs, some (vid, _) =>
             ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_old = some (vid, disc', ⟨subTys, tup⟩)
         | _, _ => False) ∧
        EnvBindsRightProd env'.vals σs subTys tup) :
    let w := match ty_old, var? with
      | .box innerTy, _ => .box (SymVal.mkSym (σs[0]?.getD 0) innerTy)
      | .tuple _, _ => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt _ _ _ _ _, none => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt id _ _ _ _, some (vid, disc) => .variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | _, _ => .unit
    AnonBranch3WandTransportStatUniq sc L γt slotRes slotRes' U Ω env_exec env' (.symB σ ty_old) w := by
  intro w ℓ C_in τ_in v_l a_in hns_in hCin_syms hnot_ctx hev_c hsr_ℓ _ _ _; iintro Hw
  iintro %L'' %Γ'' %ΓB'' %S'' %valsB'' %F_w %⟨hL'', hsym'', hsymB'', huniq_stat⟩ Hfrac
  have hno_in : ∀ ℓ₀, ctxEnclosesLoanShr ℓ₀ C_in = true → S''.ownsSnapFn (L'' ℓ₀) = false := fun ℓ₀ hl => by
    rw [ctxEnclosesLoanShr_false_of_not_inside C_in hns_in] at hl; cases hl
  iapply (anonBranch3_wand_replace_of_symB_at sc hbcoh L γt slotRes slotRes' U
    hfresh_σs hnd hlen_σ henv_pres h_shape h_env_vals
    hCin_syms hnot_ctx hev_c hsr_ℓ hL'' hsym'' hsymB'' huniq_stat hno_in) $$ Hw Hfrac

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_bindSymsRightProd?_some_of_length {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy) (tup : rightProdType (tys.map ctx.carrier)) (Γ : SymValEnv ctx),
      σs.length = tys.length → ∃ Γ', bindSymsRightProd? ctx σs tys tup Γ = some Γ'
  | [], [], _, Γ, _ => ⟨Γ, rfl⟩
  | [_], [_], _, _, _ => ⟨_, rfl⟩
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, (a₁, tl), Γ, hl =>
    eadt_bindSymsRightProd?_some_of_length (σ₂ :: σs) (ty₂ :: tys) tl (Γ.insert σ₁ ty₁ a₁) (Nat.succ.inj hl)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by simp at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_bindSymsRightProd?_pres_ne {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy) (tup : rightProdType (tys.map ctx.carrier))
      (Γ₀ Γ₁ : SymValEnv ctx) (s : SymId),
      s ∉ σs → bindSymsRightProd? ctx σs tys tup Γ₀ = some Γ₁ →
      (∀ τ, Γ₁ s τ = Γ₀ s τ) ∧ (∀ ℓ τ, Γ₁.stat ℓ τ = Γ₀.stat ℓ τ)
  | [], tys, _, Γ₀, Γ₁, _, _, h => by cases tys <;> cases h; exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | [σ₁], tys, tup, Γ₀, Γ₁, s, hns, h => by
    cases tys with | nil => cases h | cons t₁ ts => cases ts with
    | cons _ _ => simp [bindSymsRightProd?] at h
    | nil =>
      simp only [bindSymsRightProd?, Option.some.injEq] at h; subst h
      exact ⟨fun τ => SymValEnv.insert_ne Γ₀ t₁ τ tup (Or.inl fun he => hns (he ▸ .head _)), fun _ _ => rfl⟩
  | σ₁ :: σ₂ :: σs, tys, tup, Γ₀, Γ₁, s, hns, h => by
    cases tys with | nil => cases h | cons t₁ ts => cases ts with | nil => cases h | cons t₂ ts =>
      have ih := eadt_bindSymsRightProd?_pres_ne (σ₂ :: σs) (t₂ :: ts) tup.2 (Γ₀.insert σ₁ t₁ tup.1) Γ₁ s (fun hm => hns (.tail _ hm)) h
      exact ⟨fun τ => (ih.1 τ).trans (SymValEnv.insert_ne Γ₀ t₁ τ tup.1 (Or.inl fun he => hns (he ▸ .head _))), ih.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_bindSymsRightProd?_stat_eq {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy) (tup : rightProdType (tys.map ctx.carrier))
      (Γ₀ Γ₁ : SymValEnv ctx),
      bindSymsRightProd? ctx σs tys tup Γ₀ = some Γ₁ → ∀ ℓ τ, Γ₁.stat ℓ τ = Γ₀.stat ℓ τ
  | [], tys, _, Γ₀, Γ₁, h => by cases tys <;> cases h; exact fun _ _ => rfl
  | [σ₁], tys, tup, Γ₀, Γ₁, h => by
    cases tys with | nil => cases h | cons t₁ ts => cases ts with
    | cons _ _ => simp [bindSymsRightProd?] at h
    | nil => simp only [bindSymsRightProd?, Option.some.injEq] at h; subst h; exact fun _ _ => rfl
  | σ₁ :: σ₂ :: σs, tys, tup, Γ₀, Γ₁, h => by
    cases tys with | nil => cases h | cons t₁ ts => cases ts with | nil => cases h | cons t₂ ts =>
      exact eadt_bindSymsRightProd?_stat_eq (σ₂ :: σs) (t₂ :: ts) tup.2 (Γ₀.insert σ₁ t₁ tup.1) Γ₁ h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_bindSymPairsTyped?_unpackRightProd_eq {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy) (tup : rightProdType (tys.map ctx.carrier)) (Γ₀ : SymValEnv ctx),
      σs.length = tys.length →
      bindSymPairsTyped? ctx (σs.zip tys) (unpackRightProd ctx tys tup) Γ₀ = bindSymsRightProd? ctx σs tys tup Γ₀
  | [], [], _, _, _ => rfl
  | [s], [ty], a, Γ₀, _ => by
    simp [List.zip_cons_cons, unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?]
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, (a₁, tl), Γ₀, hl => by
    simp only [List.zip_cons_cons, unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?]
    exact eadt_bindSymPairsTyped?_unpackRightProd_eq (σ₂ :: σs) (ty₂ :: tys) tl (Γ₀.insert σ₁ ty₁ a₁) (Nat.succ.inj hl)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by simp at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_wire_ne_proj {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {ectx : EdgeResCtx ctx GF} {aid : AbsId} {p : BackSlotKey × SymTy}
    (hp : p ∈ ectx.inWiresOf aid ∨ p ∈ ectx.outWiresOf aid) :
    ∀ s r, p.1 ≠ .proj s r := by
  intro s r he
  rcases hp with h | h
  · simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨_, _, _⟩, _, h1⟩ | ⟨⟨_, _, _⟩, _, h1⟩ <;> subst h1 <;> cases he
  · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨_, _, _⟩, _, h1⟩ | ⟨⟨_, _, _⟩, _, h1⟩ <;> subst h1 <;> cases he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_absTargetPointeePreserved_of_noBorrowMutHole
    {Ω : SymState} {t : SymLoanTarget} {w : SymVal}
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
    {v_old : SymVal} (hlook : t.read? Ω = some v_old) :
    AbsTargetPointeePreserved Ω t w := by
  intro aid idx C ht A hfa ℓ v he; subst ht
  simp only [SymLoanTarget.read?, hfa, he, AbsProjEntry.loanVal?, Option.bind_some] at hlook
  have hpl := SymValCtx.extract?_eq_some_iff.mp hlook
  cases C with
  | hole => exact absurd rfl (hnonHole.1 aid idx .hole rfl)
  | borrowMut ℓ' C_in =>
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl
    exact absurd rfl (hnonHole.2 aid idx ℓ' C_in)
  | box _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
    simp [SymValCtx.plug] at hpl

end ReorgSoundExpandAdtTargetSymBSec

end Aeneas.IrisWP
