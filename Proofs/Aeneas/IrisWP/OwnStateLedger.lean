/-
  Sealed State Interpretation Core, Shared-Loan Ledgers, Local/Anon/Static Focusers, &
  Complement Relocation (`Aeneas.IrisWP.OwnStateLedger`, Milestone `M47` Part 1 / Barrier `B3a`).
-/
import Proofs.Aeneas.IrisWP.OwnStateInterpBase
import Proofs.Aeneas.IrisWP.OwnStateInterpSubst
import Proofs.Aeneas.IrisWP.OwnStateDagCore
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `LoanPlaceBounds`, `AbsShrLoanLedger`, `CharonStateWit`, `CharonStateInterp`, & `DagWirePredsCoherent` -/

section CoreStateInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Persistent place-bounds invariant mapping `loanTy? ℓ_phys = some ty_mr` and `(ℓ_phys ↦addr p)`
    to `PlaceInboundsForTy T ty_mr p` (indexed by physical `ℓ_phys`). -/
noncomputable def LoanPlaceBounds (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) : IProp GF :=
  iprop(□ ∀ (ℓ_phys : LLBC.Loan) (ty_mr : _root_.MiniRust.Ty) (p : MrPlace),
    ⌜loanTy? ℓ_phys = some ty_mr⌝ -∗
    (ℓ_phys ↦addr p) -∗
    PlaceInboundsForTy T ty_mr p)

instance instPersistentLoanPlaceBounds (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) :
    Persistent (PROP := IProp GF) (LoanPlaceBounds T loanTy?) := by
  unfold LoanPlaceBounds; infer_instance

theorem LoanPlaceBounds.empty :
    ⊢@{IProp GF} LoanPlaceBounds (GF := GF) T (fun _ => none) := by
  unfold LoanPlaceBounds
  imodintro; iintro %ℓ %ty %p %h _
  cases h

theorem LoanPlaceBounds.lookup {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    {ℓ_phys : LLBC.Loan} {ty_mr : _root_.MiniRust.Ty} {p : MrPlace}
    (hget : loanTy? ℓ_phys = some ty_mr) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (ℓ_phys ↦addr p) -∗
      PlaceInboundsForTy T ty_mr p := by
  unfold LoanPlaceBounds
  iintro #Hlb #Haddr
  iapply Hlb $$ %ℓ_phys %ty_mr %p [] Haddr
  ipureintro; exact hget

theorem LoanPlaceBounds.lookup_hi {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    {ℓ_phys : LLBC.Loan} {H : HiTyRel T GF Eff pc} {p : MrPlace}
    (hget : loanTy? ℓ_phys = some H.semInterp.resolvedTy.ty) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (ℓ_phys ↦addr p) -∗
      PlaceInboundsFor H p :=
  LoanPlaceBounds.lookup hget

theorem LoanPlaceBounds.insert {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (ℓ₀ : LLBC.Loan) (ty₀ : _root_.MiniRust.Ty) (p₀ : MrPlace) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (ℓ₀ ↦addr p₀) -∗
      PlaceInboundsForTy T ty₀ p₀ -∗
      LoanPlaceBounds (GF := GF) T (fun ℓ => if ℓ == ℓ₀ then some ty₀ else loanTy? ℓ) := by
  unfold LoanPlaceBounds
  iintro #Hlb #Haddr0 #Hinb0
  imodintro; iintro %ℓ %ty %p %hget #Haddr
  by_cases heq : ℓ = ℓ₀
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
    subst hget
    ihave %hp := loanAddrTok_agree_wand $$ Haddr Haddr0
    subst hp
    iexact Hinb0
  · have hbf : (ℓ == ℓ₀) = false := beq_false_of_ne heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hget
    iapply Hlb $$ %ℓ %ty %p [] Haddr
    ipureintro; exact hget

theorem LoanPlaceBounds.insert_hi {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (ℓ₀ : LLBC.Loan) (H : HiTyRel T GF Eff pc) (p₀ : MrPlace) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (ℓ₀ ↦addr p₀) -∗
      PlaceInboundsFor H p₀ -∗
      LoanPlaceBounds (GF := GF) T
        (fun ℓ => if ℓ == ℓ₀ then some H.semInterp.resolvedTy.ty else loanTy? ℓ) :=
  LoanPlaceBounds.insert ℓ₀ H.semInterp.resolvedTy.ty p₀

theorem LoanPlaceBounds.insert_of_stack_local {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (fr : StackFrame (BasicMem T)) (x : LocalId) (id : AllocId) (ba : Address)
    (ty : _root_.MiniRust.Ty) (sz : Size) (al : Align) (ℓ₀ : LLBC.Loan)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : 0 < ba) (hal : al.isAligned ba = true)
    (hinb_end : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      localPlace T fr x id ba ty sz al -∗
      (ℓ₀ ↦addr stackPlace id ba) -∗
      LoanPlaceBounds (GF := GF) T (fun ℓ => if ℓ == ℓ₀ then some ty else loanTy? ℓ) := by
  iintro #Hlb #Hloc #Haddr
  iapply (LoanPlaceBounds.insert ℓ₀ ty (stackPlace id ba)) $$ Hlb Haddr
  unfold PlaceInboundsForTy; rw [hlay]
  isplitr
  · ipureintro; exact ⟨hpos, hal, hinb_end⟩
  · iunfold localPlace at Hloc
    icases Hloc with ⟨_, #Hinfo⟩
    ihave #Hlive := (live_place_inbounds_of_whole_alloc id .Stack ba sz al) $$ Hinfo
    dsimp only [stackPlace, ThinPointer.widen]; iexact Hlive

theorem LoanPlaceBounds.insert_sub_place {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (p_parent : MrPlace) (parentTy childTy : _root_.MiniRust.Ty)
    (parentSz childSz : Size) (parentAl childAl : Align) (off : Offset) (ℓ₀ : LLBC.Loan)
    (hlay_p : parentTy.layout? T = some (.Sized parentSz parentAl))
    (hlay_c : childTy.layout? T = some (.Sized childSz childAl))
    (hfit : off.raw + childSz.raw ≤ parentSz.raw)
    (hal_c : childAl.isAligned (p_parent.ptr.thin_pointer.addr + off.bytes) = true) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      PlaceInboundsForTy T parentTy p_parent -∗
      (ℓ₀ ↦addr placeOffset p_parent off) -∗
      LoanPlaceBounds (GF := GF) T (fun ℓ => if ℓ == ℓ₀ then some childTy else loanTy? ℓ) := by
  iintro #Hlb #Hinb_p #Haddr
  iapply (LoanPlaceBounds.insert ℓ₀ childTy (placeOffset p_parent off)) $$ Hlb Haddr
  irevert Hinb_p; unfold PlaceInboundsForTy; rw [hlay_p]; iintro ⟨%hb_p, #Hlive_p⟩
  rw [hlay_c]
  have hfit_bytes : off.bytes + childSz.bytes ≤ parentSz.bytes := by
    simp only [Size.bytes, Int.ofNat_eq_natCast]; exact_mod_cast hfit
  isplitr
  · ipureintro; exact hb_p.sub_place hfit_bytes hal_c
  · iapply (live_place_inbounds_offset p_parent parentSz off childSz hfit) $$ Hlive_p

theorem LoanPlaceBounds.insert_dropGlue_target {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (L : LLBC.Loan → LLBC.Loan) (cfg : DropGlueRootSlotCfg env) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (L cfg.ptrLoan ↦addr cfg.p_target) -∗
      PlaceInboundsFor cfg.H_ty cfg.p_target -∗
      LoanPlaceBounds (GF := GF) T
        (fun ℓ => if ℓ == L cfg.ptrLoan then some cfg.H_ty.semInterp.resolvedTy.ty else loanTy? ℓ) :=
  LoanPlaceBounds.insert_hi (L cfg.ptrLoan) cfg.H_ty cfg.p_target

/-! ### Self-Contained `Rat` Vanishing & `AbsShrLoanLedger` (`AbsHostedLoanShr`) -/

private theorem os_rat_sum_nonneg {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))

private theorem os_rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy), Rat.add_zero]

theorem os_rat_sum_eq {α : Type _} (xs : List α) (f g : α → Rat)
    (hf : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy)]

private theorem os_rat_add_eq_zero_iff_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have _ := ha; have _ := hb; have _ := hab
  constructor <;> grind

private theorem os_mem_le_rat_sum {α : Type _} (xs : List α) (f : α → Rat) (x : α)
    (hnn : ∀ y ∈ xs, 0 ≤ f y) (hx : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have h2 := os_rat_sum_nonneg ys f (fun z hz => hnn z (.tail _ hz)); grind
    · have h1 := hnn y (.head _); have h2 := ih (fun z hz => hnn z (.tail _ hz)) htl; grind

private theorem os_valShrFracSum_le_list {krate : Crate} {ownsSnap : LLBC.Loan → Bool}
    {Ω : SymState} {Γ_symB : SymBValEnv}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId} (ℓ : LLBC.Loan) :
    (∀ x v, Ω.getLocal? x = some (.live v) →
      valShrFracSum ownsSnap id (F_loc x) ℓ v ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) ∧
    (∀ u v, Ω.getAnon? u = some v →
      valShrFracSum ownsSnap id (F_anon u) ℓ v ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) ∧
    (∀ A ∈ Ω.abs,
      absEntriesShrFracSum ownsSnap id A.entries (F_abs A.id) ℓ ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) := by
  have hsymB := valSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ
  have hpb_nn : ∀ es, 0 ≤ absProjBorrowsShrFracSum krate Γ_symB id ℓ es := fun es => by
    unfold absProjBorrowsShrFracSum; refine os_rat_sum_nonneg _ _ fun e _ => ?_
    cases e with
    | projBorrows σ _ R =>
      dsimp only; cases Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id R ℓ _ _ _) (symBInnerFracSum_nonneg krate id R ℓ _)
    | _ => exact Rat.le_refl
  have hloc_f_nn : ∀ p ∈ Ω.locals.toList, 0 ≤ match p.2 with
      | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap id (F_loc p.1) ℓ v + valSymBShrFracSum ownsSnap Γ_symB id ℓ v :=
    fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live v => exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ v) (hsymB v)
  have han_f_nn : ∀ p ∈ Ω.anons.toList, 0 ≤ valShrFracSum ownsSnap id (F_anon p.1) ℓ p.2 + valSymBShrFracSum ownsSnap Γ_symB id ℓ p.2 :=
    fun ⟨_, v⟩ _ => Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ v) (hsymB v)
  have habs_f_nn : ∀ A ∈ Ω.abs, 0 ≤ absEntriesShrFracSum ownsSnap id A.entries (F_abs A.id) ℓ +
      absProjBorrowsShrFracSum krate Γ_symB id ℓ A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB id A.entries (F_abs A.id) ℓ :=
    fun A _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ownsSnap id ℓ _ _) (hpb_nn A.entries)) (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ _ _)
  have hloc_nn := os_rat_sum_nonneg _ _ hloc_f_nn
  have han_nn := os_rat_sum_nonneg _ _ han_f_nn
  have habs_nn := os_rat_sum_nonneg _ _ habs_f_nn
  have hcomp_nn : 0 ≤ complSymsShrFracSum krate Γ_symB id ℓ complSyms := by
    unfold complSymsShrFracSum; refine os_rat_sum_nonneg _ _ fun σ _ => ?_
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id [.erased] ℓ _ _ _) (symBInnerFracSum_nonneg krate id [.erased] ℓ _)
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    have hle1 := os_mem_le_rat_sum Ω.locals.toList _ (x, .live v) hloc_f_nn ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    dsimp only at hle1; have := hsymB v; unfold stateShrFracSumSym stateShrFracSumPhys; grind
  · intro u v hu
    have hle1 := os_mem_le_rat_sum Ω.anons.toList _ (u, v) han_f_nn ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    dsimp only at hle1; have := hsymB v; unfold stateShrFracSumSym stateShrFracSumPhys; grind
  · intro A hA
    have hle1 := os_mem_le_rat_sum Ω.abs _ A habs_f_nn hA
    have := hpb_nn A.entries; have := absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ A.entries (F_abs A.id)
    unfold stateShrFracSumSym stateShrFracSumPhys; grind

private theorem os_valResFracSum_le_state {ownsSnap : LLBC.Loan → Bool} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} (ℓ : LLBC.Loan) :
    (∀ x v, Ω.getLocal? x = some (.live v) →
      valResFracSum ownsSnap id (F_loc x) ℓ v ≤ stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) ∧
    (∀ u v, Ω.getAnon? u = some v →
      valResFracSum ownsSnap id (F_anon u) ℓ v ≤ stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) ∧
    (∀ A ∈ Ω.abs,
      absEntriesResFracSum ownsSnap id A.entries (F_abs A.id) ℓ ≤
        stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) := by
  have hloc_f_nn : ∀ p ∈ Ω.locals.toList, 0 ≤ match p.2 with
      | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap id (F_loc p.1) ℓ v :=
    fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live v => exact valResFracSum_nonneg ownsSnap id ℓ _ _
  have han_f_nn : ∀ p ∈ Ω.anons.toList, 0 ≤ valResFracSum ownsSnap id (F_anon p.1) ℓ p.2 :=
    fun ⟨_, _⟩ _ => valResFracSum_nonneg ownsSnap id ℓ _ _
  have habs_f_nn : ∀ A ∈ Ω.abs, 0 ≤ absEntriesResFracSum ownsSnap id A.entries (F_abs A.id) ℓ :=
    fun A _ => absEntriesResFracSum_nonneg ownsSnap id ℓ A.entries (F_abs A.id)
  have hloc_nn := os_rat_sum_nonneg _ _ hloc_f_nn
  have han_nn := os_rat_sum_nonneg _ _ han_f_nn
  have habs_nn := os_rat_sum_nonneg _ _ habs_f_nn
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    have hle1 := os_mem_le_rat_sum Ω.locals.toList _ (x, .live v) hloc_f_nn ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    dsimp only at hle1; unfold stateResOnlyFracSum; grind
  · intro u v hu
    have hle1 := os_mem_le_rat_sum Ω.anons.toList _ (u, v) han_f_nn ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    dsimp only at hle1; unfold stateResOnlyFracSum; grind
  · intro A hA
    have hle1 := os_mem_le_rat_sum Ω.abs _ A habs_f_nn hA
    unfold stateResOnlyFracSum; grind

private theorem os_containsBorrowRes_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsBorrowRes ℓ) = false) :
    ∀ f ∈ fs, f.containsBorrowRes ℓ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr fun hc => h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩) hc

private theorem os_containsBorrowShrRes_of_leaf {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, symValContainsBorrowShrLeaf ℓ v → v.containsBorrowShrRes ℓ = true
  | _, .borrowShr => by simp [SymVal.containsBorrowShrRes]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsBorrowShrRes] using os_containsBorrowShrRes_of_leaf h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, os_containsBorrowShrRes_of_leaf h⟩

mutual
  private theorem os_valShrFracSum_eq_valResFracSum_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        (¬ symValContainsBorrowShrLeaf ℓ_root v) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v = 0) →
        valShrFracSum ownsSnap L F ℓ_phys v = valResFracSum ownsSnap L F ℓ_phys v
    | F, .borrowShr ℓ _ => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]; dsimp only; split
      · rename_i hEq
        have h0 := halias ℓ (fun he => by subst he; exact hroot .borrowShr) (beq_iff_eq.mp hEq)
        rw [valShrFracSum.eq_def] at h0; simpa using h0
      · rfl
    | F, .loanShr ℓ snap => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]; dsimp only; split
      · rfl
      · rename_i hos
        refine os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner snap
          (fun h => hroot (.loanShr h)) (fun ℓ' hne hL => ?_)
        have h0 := halias ℓ' hne hL; rw [valShrFracSum.eq_def] at h0; simpa [hos] using h0
    | F, .box inner => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      exact os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (fun h => hroot (.box h)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0)
    | F, .borrowMut _ inner => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      exact os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (fun h => hroot (.borrowMut h)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0)
    | F, .tuple fs => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      exact os_valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (fun f hf h => hroot (.tuple hf h)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0)
    | F, .variant _ _ _ fs => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      exact os_valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (fun f hf h => hroot (.variant hf h)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0)
    | F, .array _ fs => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      exact os_valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (fun f hf h => hroot (.array hf h)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0)
    | F, .slice _ fs => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      exact os_valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (fun f hf h => hroot (.slice hf h)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0)
    | _, .borrowRes _ _ | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _ | _, .boxDerefPtr _ _ | _, .borrowFake _ => fun _ _ => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem os_valShrFracSumList_eq_valResFracSumList_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        (∀ f ∈ fs, ¬ symValContainsBorrowShrLeaf ℓ_root f) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valShrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k fs = 0) →
        valShrFracSumList ownsSnap L F ℓ_phys k fs = valResFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => fun _ _ => by rw [valShrFracSumList.eq_def, valResFracSumList.eq_def]
    | F, k, f :: fs => fun hroot halias => by
      rw [valShrFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only
      have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F.atIdx k) ℓ f = 0 ∧
          valShrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ (k + 1) fs = 0 := fun ℓ hne hL => by
        have h0 := halias ℓ hne hL; rw [valShrFracSumList.eq_def] at h0
        exact os_rat_add_eq_zero_iff_nonneg (valShrFracSum_nonneg _ id ℓ _ f) (valShrFracSumList_nonneg _ id ℓ F (k + 1) fs) h0
      rw [os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F.atIdx k) f
          (hroot f (.head _)) (fun ℓ hne hL => (hpart ℓ hne hL).1),
        os_valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F (k + 1) fs
          (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)]
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem os_valResFracSum_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        v.containsBorrowRes ℓ_root = false →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v = 0) →
        valResFracSum ownsSnap L F ℓ_phys v = 0
    | F, .borrowRes ℓ _ => fun hroot halias => by
      rw [valResFracSum.eq_def]; dsimp only; split
      · rename_i hEq
        have h0 := halias ℓ (fun he => by subst he; simp [SymVal.containsBorrowRes] at hroot) (beq_iff_eq.mp hEq)
        rw [valResFracSum.eq_def] at h0; simpa using h0
      · rfl
    | F, .loanShr ℓ snap => fun hroot halias => by
      rw [valResFracSum.eq_def]; dsimp only; split
      · rfl
      · rename_i hos
        refine os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner snap
          (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ' hne hL => ?_)
        have h0 := halias ℓ' hne hL; rw [valResFracSum.eq_def] at h0; simpa [hos] using h0
    | F, .box inner => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .borrowMut _ inner => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .tuple fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact os_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (os_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .variant _ _ _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact os_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (os_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .array _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact os_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (os_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .slice _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact os_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (os_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowShr _ _ | _, .borrowFake _ => fun _ _ => by rw [valResFracSum.eq_def]
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem os_valResFracSumList_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        (∀ f ∈ fs, f.containsBorrowRes ℓ_root = false) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k fs = 0) →
        valResFracSumList ownsSnap L F ℓ_phys k fs = 0
    | _, _, [] => fun _ _ => by rw [valResFracSumList.eq_def]
    | F, k, f :: fs => fun hroot halias => by
      rw [valResFracSumList.eq_def]; dsimp only
      have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F.atIdx k) ℓ f = 0 ∧
          valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ (k + 1) fs = 0 := fun ℓ hne hL => by
        have h0 := halias ℓ hne hL; rw [valResFracSumList.eq_def] at h0
        exact os_rat_add_eq_zero_iff_nonneg (valResFracSum_nonneg _ id ℓ _ f) (valResFracSumList_nonneg _ id ℓ F (k + 1) fs) h0
      rw [os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F.atIdx k) f
          (hroot f (.head _)) (fun ℓ hne hL => (hpart ℓ hne hL).1),
        os_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F (k + 1) fs
          (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2),
        Rat.add_zero]
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem os_absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∀ ty, e ≠ .borrowShr ℓ_root ty) ∧
        (∀ ℓ v, e = .borrowMut ℓ v → ¬ symValContainsBorrowShrLeaf ℓ_root v) ∧
        (∀ ℓ snap, e = .loanShr ℓ snap → ¬ symValContainsBorrowShrLeaf ℓ_root snap)) →
      (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0) →
      absEntriesShrFracSum ownsSnap L es fs ℓ_phys = absEntriesResFracSum ownsSnap L es fs ℓ_phys
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesShrFracSum, absEntriesResFracSum]
  | e :: es, f :: fs, hroot, halias => by
    rw [absEntriesShrFracSum_cons, absEntriesResFracSum_cons]
    have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntryFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f = 0 ∧
        absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0 := fun ℓ hne hL => by
      have h0 := halias ℓ hne hL; rw [absEntriesShrFracSum_cons] at h0
      exact os_rat_add_eq_zero_iff_nonneg (absEntryFracVal_nonneg _ id ℓ e f) (absEntriesShrFracSum_nonneg _ id ℓ es fs) h0
    have ⟨hbs, hbm, hls⟩ := hroot e (.head _)
    have hhd : absEntryFracVal ownsSnap L ℓ_phys e f = absEntryResFracVal ownsSnap L ℓ_phys e f := by
      cases e with
      | borrowShr ℓ' ty => cases f with | none | sub _ => rfl | shr q =>
        dsimp only [absEntryFracVal, absEntryResFracVal]; split
        · rename_i hEq
          have hh := (hpart ℓ' (fun he => by subst he; exact hbs ty rfl) (beq_iff_eq.mp hEq)).1
          dsimp only [absEntryFracVal, id] at hh; simpa using hh
        · rfl
      | borrowMut ℓ' v => cases f with | none | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | shr _ => rfl | sub F_in =>
        dsimp only [absEntryFracVal, absEntryResFracVal]; split
        · rfl
        · rename_i hos
          refine os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in snap (hls ℓ' snap rfl) (fun ℓ hne hL => ?_)
          have hh := (hpart ℓ hne hL).1; dsimp only [absEntryFracVal] at hh; simpa [hos] using hh
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => cases f <;> rfl
    rw [hhd, os_absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys es fs
      (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)]

private theorem os_absEntriesResFracSum_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∀ ℓ v, e = .borrowMut ℓ v → v.containsBorrowRes ℓ_root = false) ∧
        (∀ ℓ snap, e = .loanShr ℓ snap → snap.containsBorrowRes ℓ_root = false)) →
      (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0) →
      absEntriesResFracSum ownsSnap L es fs ℓ_phys = 0
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesResFracSum]
  | e :: es, f :: fs, hroot, halias => by
    rw [absEntriesResFracSum_cons]
    have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntryResFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f = 0 ∧
        absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0 := fun ℓ hne hL => by
      have h0 := halias ℓ hne hL; rw [absEntriesResFracSum_cons] at h0
      exact os_rat_add_eq_zero_iff_nonneg (absEntryResFracVal_nonneg _ id ℓ e f) (absEntriesResFracSum_nonneg _ id ℓ es fs) h0
    have ⟨hbm, hls⟩ := hroot e (.head _)
    have hhd0 : absEntryResFracVal ownsSnap L ℓ_phys e f = 0 := by
      cases e with
      | borrowMut ℓ' v => cases f with | none | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | shr _ => rfl | sub F_in =>
        dsimp only [absEntryResFracVal]; split
        · rfl
        · rename_i hos
          refine os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in snap (hls ℓ' snap rfl) (fun ℓ hne hL => ?_)
          have hh := (hpart ℓ hne hL).1; dsimp only [absEntryResFracVal] at hh; simpa [hos] using hh
      | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => cases f <;> rfl
    rw [hhd0, Rat.zero_add]
    exact os_absEntriesResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys es fs
      (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)

private theorem os_not_containsBorrowShr_of_not_containsBorrowShrRes {Ω : SymState} {ℓ : LLBC.Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) : ¬ SymStateContainsBorrowShr Ω ℓ := by
  rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, en, hen, hm⟩)
  · exact hno (Or.inl ⟨x, v, hx, os_containsBorrowShrRes_of_leaf hv⟩)
  · exact hno (Or.inr (Or.inl ⟨u, v, hu, os_containsBorrowShrRes_of_leaf hv⟩))
  · have hce : en.containsBorrowShrRes ℓ = true := by
      cases en with
      | borrowShr ℓ' _ => dsimp only at hm; subst hm; simp [AbsProjEntry.containsBorrowShrRes]
      | borrowMut _ v | loanShr _ v => simp [AbsProjEntry.containsBorrowShrRes, os_containsBorrowShrRes_of_leaf hm]
      | _ => exact False.elim hm
    exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨en, hen, hce⟩⟩))

private theorem os_stateShrFracSumPhys_eq_zero_of_not_containsBorrowShrRes
    (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root)
    (hshadow : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms = 0 := by
  have hnoShr := os_not_containsBorrowShr_of_not_containsBorrowShrRes hno
  obtain ⟨⟨hsym_loc, hsym_an, hsym_abs, hsym_comp⟩, ⟨hal_shr, hal_res⟩⟩ := hshadow
  have hsh0 : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
      stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms = 0 :=
    fun ℓ hne hL => (hal_shr ℓ hne hL).resolve_right hnoShr
  have heq_res : stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms =
      stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys := by
    unfold stateShrFracSumPhys stateResOnlyFracSum
    rw [hsym_comp.resolve_right hnoShr, Rat.add_zero]
    congr 1
    · congr 1
      · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
          have h1 := os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F_loc x) v
            (fun hc => hnoShr (Or.inl ⟨x, v, hx, hc⟩)) fun ℓ hne hL => by
              have := hsh0 ℓ hne hL
              have := (os_valShrFracSum_le_list (krate := krate) (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
                (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ).1 x v hx
              have := valShrFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ (F_loc x) v; grind
          dsimp only; rw [h1, (hsym_loc x v hx).resolve_right hnoShr, Rat.add_zero]
      · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        have h1 := os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F_anon u) v
          (fun hc => hnoShr (Or.inr (Or.inl ⟨u, v, hu, hc⟩))) fun ℓ hne hL => by
            have := hsh0 ℓ hne hL
            have := (os_valShrFracSum_le_list (krate := krate) (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
              (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ).2.1 u v hu
            have := valShrFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ (F_anon u) v; grind
        dsimp only; rw [h1, (hsym_an u v hu).resolve_right hnoShr, Rat.add_zero]
    · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
      have h1 := os_absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys A.entries (F_abs A.id)
        (fun en hen => ⟨fun ty heq => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .borrowShr ℓ_root ty, hen, rfl⟩)),
          fun ℓ v heq hc => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ v, hen, hc⟩)),
          fun ℓ snap heq hc => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .loanShr ℓ snap, hen, hc⟩))⟩)
        fun ℓ hne hL => by
          have := hsh0 ℓ hne hL
          have := (os_valShrFracSum_le_list (krate := krate) (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
            (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ).2.2 A hA
          have := absEntriesShrFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ A.entries (F_abs A.id); grind
      rw [h1, Rat.add_assoc, (hsym_abs A hA).resolve_right hnoShr, Rat.add_zero]
  have hres0 : stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys = 0 := by
    unfold stateResOnlyFracSum
    rw [os_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by cases s with | dead _ => rfl | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        refine os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F_loc x) v
          (Bool.eq_false_iff.mpr fun hc => hno (Or.inl ⟨x, v, hx, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩))
          fun ℓ hne hL => by
            have := hal_res ℓ hne hL
            have := (os_valResFracSum_le_state (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
              (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ).1 x v hx
            have := valResFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ (F_loc x) v; grind),
      os_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        refine os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F_anon u) v
          (Bool.eq_false_iff.mpr fun hc => hno (Or.inr (Or.inl ⟨u, v, hu, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩)))
          fun ℓ hne hL => by
            have := hal_res ℓ hne hL
            have := (os_valResFracSum_le_state (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
              (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ).2.1 u v hu
            have := valResFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ (F_anon u) v; grind),
      os_rat_sum_eq_zero Ω.abs _ (fun A hA =>
        os_absEntriesResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys A.entries (F_abs A.id)
          (fun en hen => ⟨fun ℓ v heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩)),
            fun ℓ snap heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩))⟩)
          fun ℓ hne hL => by
            have := hal_res ℓ hne hL
            have := (os_valResFracSum_le_state (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
              (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ).2.2 A hA
            have := absEntriesResFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ A.entries (F_abs A.id); grind)]
    simp [Rat.add_zero]
  exact heq_res.trans hres0

/-- A symbolic shared loan `ℓ` hosted inside `A.entries` for some `A ∈ Ω.abs`. -/
def AbsHostedLoanShr (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ∃ A ∈ Ω.abs, ∃ snap : SymVal, .loanShr ℓ snap ∈ A.entries

/-- Lookup total required fraction for `ℓ_root` inside `shrReqs : List (LLBC.Loan × Qp)`. -/
def shrReqsLookup (reqs : List (LLBC.Loan × Qp)) (ℓ_root : LLBC.Loan) : Option Qp :=
  (reqs.find? (fun p => p.1 == ℓ_root)).map Prod.snd

/-- Single entry in `AbsShrLoanLedger` tracking an `A.entries`-hosted `.loanShr ℓ_root snap`
    (for both external `canEnd = false` `A_ext` inputs and `canEnd = true` internal shared-return
    abstractions): balances `optQpVal q_ret + stateShrFracSumPhys ... = optQpVal q_tot`, where
    `q_tot = some 1` for `A.canEnd = false` and `q_tot = shrReqsLookup (shrReqs aid) ℓ_root` for
    `A.canEnd = true`. -/
structure AbsShrLoanLedgerEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (complSyms : List SymId := []) : Type 2 where
  aid      : AbsId
  ℓ_root   : LLBC.Loan
  ℓ_phys   : LLBC.Loan
  pin      : ShrLoanPinEntry T GF Eff pc
  q_ret    : Option Qp
  q_tot    : Option Qp
  hosted   : ∃ A ∈ Ω.abs, A.id = aid ∧ ∃ snap : SymVal, .loanShr ℓ_root snap ∈ A.entries
  hL       : L ℓ_root = ℓ_phys
  hS       : S.get? ℓ_phys = some pin
  hq_tot   :
    (∀ A ∈ Ω.abs, A.id = aid → A.canEnd = false → q_tot = some 1) ∧
    (∀ A ∈ Ω.abs, A.id = aid → A.canEnd = true → q_tot = shrReqsLookup (shrReqs aid) ℓ_root)
  hsum     : optQpVal q_ret +
    stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms =
    optQpVal q_tot
  hshadow  : RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms

namespace AbsShrLoanLedgerEntry

noncomputable def retTok {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms) :
    IProp GF :=
  match e.q_ret with
  | some q => e.pin.tokOf γt q e.ℓ_phys
  | none => iprop(emp)

/-- When `¬ Ω.containsBorrowShrRes e.ℓ_root`, `stateShrFracSumPhys = 0`, so `optQpVal e.q_ret = optQpVal e.q_tot`. -/
theorem retTok_eq_tot_of_not_containsBorrowShrRes
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
    (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root) :
    optQpVal e.q_ret = optQpVal e.q_tot := by
  have hzero := os_stateShrFracSumPhys_eq_zero_of_not_containsBorrowShrRes
    S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs e.ℓ_root e.ℓ_phys complSyms hno e.hshadow
  have hs := e.hsum
  rw [hzero, Rat.add_zero] at hs
  exact hs

/-- Deposit a released shared-borrow fraction `q_add` into an `AbsShrLoanLedgerEntry` (e.g., on
    `endShrBorHole` / overwrite / `MergeAbs.shrCancel`), combining `e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys`
    into `e'.retTok`. -/
theorem deposit
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB Γ_symB' : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)} {complSyms complSyms' : List SymId}
    (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
    (q_add : Qp) (q_tot' : Option Qp)
    (hhost' : ∃ A ∈ Ω'.abs, A.id = e.aid ∧ ∃ snap : SymVal, .loanShr e.ℓ_root snap ∈ A.entries)
    (hq_tot' :
      (∀ A ∈ Ω'.abs, A.id = e.aid → A.canEnd = false → q_tot' = some 1) ∧
      (∀ A ∈ Ω'.abs, A.id = e.aid → A.canEnd = true → q_tot' = shrReqsLookup (shrReqs' e.aid) e.ℓ_root))
    (hsum' :
      optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
        stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_phys complSyms' =
      optQpVal q_tot')
    (hshadow' : RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_root e.ℓ_phys complSyms') :
    let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' :=
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
        q_tot := q_tot', hosted := hhost', hL := e.hL, hS := e.hS
        hq_tot := hq_tot', hsum := hsum', hshadow := hshadow' }
    e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys ⊢@{IProp GF} e'.retTok := by
  dsimp only [retTok]
  cases hqr : e.q_ret with
  | none => iintro ⟨_, Htok⟩; iexact Htok
  | some q =>
    iintro ⟨H1, H2⟩
    iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).mpr
    iframe H1 H2

end AbsShrLoanLedgerEntry

/-- Whole-state ledger covering every `A.entries`-hosted `.loanShr ℓ_root snap` in `Ω.abs`. -/
structure AbsShrLoanLedger (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (complSyms : List SymId := []) : Type 2 where
  entries   : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
  nodupRoot : (entries.map (·.ℓ_root)).Nodup
  covers    : ∀ ℓ_root : LLBC.Loan, AbsHostedLoanShr Ω ℓ_root → ∃ e ∈ entries, e.ℓ_root = ℓ_root

namespace AbsShrLoanLedger

noncomputable def inv {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms) :
    IProp GF :=
  iprop([∗list] e ∈ l.entries, e.retTok)

def empty {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (complSyms : List SymId := []) :
    AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt SymState.empty F_loc F_anon F_abs shrReqs complSyms where
  entries := []
  nodupRoot := .nil
  covers _ h := by rcases h with ⟨A, hA, _⟩; cases hA

theorem empty_inv {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (complSyms : List SymId := []) :
    (empty env L Γ_symB S γt F_loc F_anon F_abs shrReqs complSyms).inv ⊣⊢@{IProp GF} emp := by
  unfold inv empty; exact BigSepL.bigSepL_nil

private theorem nodup_map_append_cons {α β : Type _} (f : α → β)
    {pre post : List α} {e : α} (hnd : ((pre ++ e :: post).map f).Nodup) :
    ((pre ++ post).map f).Nodup ∧ ∀ x ∈ pre ++ post, f x ≠ f e := by
  rw [List.map_append, List.map_cons] at hnd
  have hperm : (pre.map f ++ f e :: post.map f).Perm (f e :: (pre.map f ++ post.map f)) :=
    List.perm_middle
  have hnd' := List.nodup_cons.mp (hperm.nodup_iff.mp hnd)
  refine ⟨by simpa [List.map_append] using hnd'.2, fun x hx heq => ?_⟩
  apply hnd'.1; rw [← heq, ← List.map_append]; exact List.mem_map_of_mem hx

/-- Split `absLedger.inv` at a hosted shared-loan entry `ℓ_root` (`AbsHostedLoanShr Ω ℓ_root`). -/
theorem split_at_hosted {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
    {ℓ_root : LLBC.Loan} (hosted : AbsHostedLoanShr Ω ℓ_root) :
    l.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) := by
  obtain ⟨e, hmem, rfl⟩ := l.covers ℓ_root hosted
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hnd_all := l.nodupRoot; rw [hsplit] at hnd_all
  obtain ⟨hnd_rem, hne_rem⟩ := nodup_map_append_cons AbsShrLoanLedgerEntry.ℓ_root hnd_all
  iintro Hinv
  irevert Hinv; unfold inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨He, Hpost⟩
  iexists e, (pre ++ post)
  isplitr
  · ipureintro
    refine ⟨rfl, hnd_rem, hne_rem, fun ℓ' hne' hhost' => ?_⟩
    obtain ⟨e', hmem', heq'⟩ := l.covers ℓ' hhost'
    rw [hsplit, List.mem_append, List.mem_cons] at hmem'
    rcases hmem' with hp | (rfl | hq)
    · exact ⟨e', List.mem_append_left _ hp, heq'⟩
    · exact absurd heq'.symm hne'
    · exact ⟨e', List.mem_append_right _ hq, heq'⟩
  isplitl [He]; · iexact He
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost

/-- Extract `e.retTok` together with `optQpVal e.q_ret = optQpVal e.q_tot` when `¬ Ω.containsBorrowShrRes ℓ_root`
    (`endShrLoan` on an abstraction-hosted shared loan or `FinalSymDag` `A_ext` return discharge). -/
theorem extract_of_not_containsBorrowShrRes {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
    {ℓ_root : LLBC.Loan} (hosted : AbsHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root) :
    l.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ optQpVal e.q_ret = optQpVal e.q_tot ∧
          (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) := by
  iintro Hinv
  icases l.split_at_hosted hosted $$ Hinv with ⟨%e, %rem, %⟨hroot, hnd, hne, hcov⟩, He, Hrem⟩
  have hqt : optQpVal e.q_ret = optQpVal e.q_tot :=
    e.retTok_eq_tot_of_not_containsBorrowShrRes (hroot ▸ hno)
  iexists e, rem
  isplitr; · ipureintro; exact ⟨hroot, hqt, hnd, hne, hcov⟩
  iframe He Hrem

/-- Generic context/state transport of `AbsShrLoanLedger` across equal-root-set state transitions. -/
theorem transport_congr {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} {F_loc₁ F_loc₂ : LocalId → BorShrFracMap}
    {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac}
    {shrReqs₁ shrReqs₂ : AbsId → List (LLBC.Loan × Qp)} {complSyms₁ complSyms₂ : List SymId}
    (l : AbsShrLoanLedger T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁)
    (hsub : ∀ ℓ_root, AbsHostedLoanShr Ω₂ ℓ_root → AbsHostedLoanShr Ω₁ ℓ_root)
    (hL : ∀ e ∈ l.entries, L₂ e.ℓ_root = e.ℓ_phys)
    (hS : ∀ e ∈ l.entries, S₂.get? e.ℓ_phys = some e.pin)
    (hhost : ∀ e ∈ l.entries, AbsHostedLoanShr Ω₁ e.ℓ_root →
      ∃ A ∈ Ω₂.abs, A.id = e.aid ∧ ∃ snap : SymVal, .loanShr e.ℓ_root snap ∈ A.entries)
    (hqt : ∀ e ∈ l.entries,
      (∀ A ∈ Ω₂.abs, A.id = e.aid → A.canEnd = false → e.q_tot = some 1) ∧
      (∀ A ∈ Ω₂.abs, A.id = e.aid → A.canEnd = true → e.q_tot = shrReqsLookup (shrReqs₂ e.aid) e.ℓ_root))
    (hsum : ∀ e ∈ l.entries,
      stateShrFracSumPhys S₂.ownsSnapFn env.krate Ω₂ Γ_symB₂ L₂ F_loc₂ F_anon₂ F_abs₂ e.ℓ_phys complSyms₂ =
        stateShrFracSumPhys S₁.ownsSnapFn env.krate Ω₁ Γ_symB₁ L₁ F_loc₁ F_anon₁ F_abs₁ e.ℓ_phys complSyms₁)
    (hsh : ∀ e ∈ l.entries,
      RootShrShadowed env.krate S₂.ownsSnapFn Ω₂ Γ_symB₂ L₂ F_loc₂ F_anon₂ F_abs₂ e.ℓ_root e.ℓ_phys complSyms₂) :
    ∃ l' : AbsShrLoanLedger T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂,
      l.inv ⊢@{IProp GF} l'.inv := by
  let tr : ∀ e ∈ l.entries,
      AbsShrLoanLedgerEntry T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂ :=
    fun e he =>
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
        hosted := hhost e he (let ⟨A, hA, _, sn, hs⟩ := e.hosted; ⟨A, hA, sn, hs⟩)
        hL := hL e he, hS := hS e he, hq_tot := hqt e he
        hsum := by rw [hsum e he]; exact e.hsum
        hshadow := hsh e he }
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap_eq : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) := by
    dsimp only [entries']; rw [List.map_map]
    suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁))
        (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂),
        (∀ e he, (tx e he).ℓ_root = e.ℓ_root) →
        (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map (·.ℓ_root) from
      h l.entries tr (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hcov' : ∀ ℓ_r, AbsHostedLoanShr Ω₂ ℓ_r → ∃ e ∈ entries', e.ℓ_root = ℓ_r := fun ℓ hr => by
    obtain ⟨e, he, rfl⟩ := l.covers ℓ (hsub ℓ hr)
    exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩
  refine ⟨{ entries := entries', nodupRoot := hmap_eq ▸ l.nodupRoot, covers := hcov' }, ?_⟩
  · unfold inv; dsimp only [entries']
    suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁))
        (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h l.entries tr (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · rw [hr e (.head _)]; iexact He
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx))); iexact Hes

end AbsShrLoanLedger

/-! ### `CharonWireCoherent`, `AllShrRefLoansPinned`, `UnsizeReadyInv`, `CharonStateWit`, `CharonStateInterp`, & `DagWirePredsCoherent` -/

theorem os_containsRegion_of_giveBackSlotTy?_some (r : RegionVar) :
    ∀ {ty τ_s : SymTy}, ty.giveBackSlotTy? [r] = some τ_s → ty.containsRegion r = true
  | .ref ρ inner .Mut, τ_s, h => by
    rw [SymTy.giveBackSlotTy?] at h
    split at h
    · rename_i hc; simp only [List.contains_iff_mem, List.mem_singleton] at hc
      rw [SymTy.containsRegion_iff_mem_allRegions, SymTy.allRegions]; exact hc ▸ .head _
    · rw [SymTy.containsRegion_iff_mem_allRegions, SymTy.allRegions]
      exact .tail _ ((SymTy.containsRegion_iff_mem_allRegions r inner).mp
        (os_containsRegion_of_giveBackSlotTy?_some r h))
  | .box inner, τ_s, h => by
    rw [SymTy.giveBackSlotTy?] at h
    simpa only [SymTy.containsRegion, SymTy.allRegions] using os_containsRegion_of_giveBackSlotTy?_some r h
  | .pattern inner _, τ_s, h => by
    rw [SymTy.giveBackSlotTy?] at h
    simpa only [SymTy.containsRegion, SymTy.allRegions] using os_containsRegion_of_giveBackSlotTy?_some r h
  | .array elem _, τ_s, h => by
    simp only [SymTy.giveBackSlotTy?, Option.map_eq_some_iff] at h
    rcases h with ⟨t, ht, _⟩
    simpa only [SymTy.containsRegion, SymTy.allRegions] using os_containsRegion_of_giveBackSlotTy?_some r ht
  | .slice elem, τ_s, h => by
    simp only [SymTy.giveBackSlotTy?, Option.map_eq_some_iff] at h
    rcases h with ⟨t, ht, _⟩
    simpa only [SymTy.containsRegion, SymTy.allRegions] using os_containsRegion_of_giveBackSlotTy?_some r ht
  | .tuple elems, τ_s, h => by
    rw [SymTy.giveBackSlotTy?] at h
    have hne : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := fun he => by
      rw [he] at h; cases h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filterMap] at ht; rcases ht with ⟨⟨e, he⟩, _, hgb⟩
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    have hc := (SymTy.containsRegion_iff_mem_allRegions r e).mp (os_containsRegion_of_giveBackSlotTy?_some r hgb)
    rw [SymTy.containsRegion_iff_mem_allRegions, SymTy.allRegions, List.mem_flatMap]
    exact ⟨⟨e, he⟩, List.mem_attach _ _, hc⟩
  | .adt id rs ts cs trs, τ_s, h => by
    rw [SymTy.giveBackSlotTy?] at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true'] at hc
      rw [SymTy.containsRegion_iff_mem_allRegions, SymTy.allRegions, List.mem_append, List.mem_append]
      rcases hc with ⟨r₀, hr₀, hrc⟩ | hne
      · simp only [List.contains_iff_mem, List.mem_singleton] at hrc
        exact Or.inl (Or.inl (hrc ▸ hr₀))
      · have hne' : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := fun h1 => by
          rw [h1] at hne; cases hne
        obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne'
        rw [List.mem_filterMap] at ht; rcases ht with ⟨⟨e, he⟩, _, hgb⟩
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        have hc_e := (SymTy.containsRegion_iff_mem_allRegions r e).mp (os_containsRegion_of_giveBackSlotTy?_some r hgb)
        exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨⟨e, he⟩, List.mem_attach _ _, hc_e⟩))
    · cases h
  | .scalar _, _, h | .rawPtr _ _, _, h | .fnDef _ _, _, h | .fnPtr _ _, _, h
  | .typeVar _, _, h | .traitType _ _, _, h | .never, _, h | .ref _ _ .Shared, _, h => by
    simp [SymTy.giveBackSlotTy?] at h
termination_by ty => sizeOf ty

/-- Pure wire-coherence invariant linking `ectx.{innerIn, innerOut, outerPipeIn, outerPipeOut}`
    directly to live `parents` and borrow/loan entries in `Ω` (Round-3 hardened across
    `MergeAbs.mutCancel`, outlives `main` children, and `reborrowMutBorAbs`). -/
structure CharonWireCoherent {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {GF : BundledGFunctors}
    (Ω : SymState) (innerOrigin : LLBC.Loan → LLBC.Loan) (ectx : EdgeResCtx ctx GF) : Prop where
  outerPipeIn_backed : ∀ C ∈ Ω.abs, ∀ x ∈ ectx.outerPipeIn C.id,
    ∃ P ∈ Ω.abs, P.id ∈ C.parents ∧ x ∈ ectx.outerPipeOut P.id
  innerIn_backed : ∀ C ∈ Ω.abs, ∀ (o : LLBC.Loan) (r : RegionVar) (τ : SymTy),
    (o, r, τ) ∈ ectx.innerIn C.id →
    r ∈ C.regions ∧ r ≠ .erased ∧
      ((∃ P ∈ Ω.abs, P.id ∈ C.parents ∧
          ∃ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ P.entries ∧ v₀.absBorrowMutPointeeTy? = some ty₀ ∧
            ty₀.hasBorrows = true ∧ innerOrigin ℓ₀ = o ∧
            ∃ τ', ty₀.giveBackSlotTy? [r] = some τ' ∧
              (mutBorrowLoanTyCompat τ' τ = true ∨ mutBorrowLoanTyCompat τ τ' = true)) ∨
       (∃ M ∈ Ω.abs, M.id ∈ C.parents ∧
          (M.canEnd = false ∨
           ∃ P_out ∈ Ω.abs, ∃ τ_out, M.id ∈ P_out.parents ∧
             (o, r, τ_out) ∈ ectx.innerOut P_out.id ∧
             (mutBorrowLoanTyCompat τ τ_out = true ∨ mutBorrowLoanTyCompat τ_out τ = true))))
  innerOut_backed : ∀ P ∈ Ω.abs, ∀ (o : LLBC.Loan) (r : RegionVar) (τ : SymTy),
    (o, r, τ) ∈ ectx.innerOut P.id →
    r ∈ P.regions ∧ r ≠ .erased ∧
      ((∃ A_loan ∈ Ω.abs, A_loan.id ∈ P.parents ∧
          ∃ ℓ ty_in, .loanMut ℓ ty_in ∈ A_loan.entries ∧ ty_in.hasBorrows = true ∧
            innerOrigin ℓ = o ∧
            ∃ τ', ty_in.giveBackSlotTy? [r] = some τ' ∧
              (mutBorrowLoanTyCompat τ' τ = true ∨ mutBorrowLoanTyCompat τ τ' = true)) ∨
       (∃ M ∈ Ω.abs, M.id ∈ P.parents ∧
          (M.canEnd = false ∨
           ∃ C_in ∈ Ω.abs, ∃ τ_in, M.id ∈ C_in.parents ∧
             (o, r, τ_in) ∈ ectx.innerIn C_in.id ∧
             (mutBorrowLoanTyCompat τ_in τ = true ∨ mutBorrowLoanTyCompat τ τ_in = true))))
  loanMut_origin_ty_compat : ∀ A₁ ∈ Ω.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
    ∀ A₂ ∈ Ω.abs, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
    innerOrigin ℓ₁ = innerOrigin ℓ₂ →
    ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
      mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true

omit [LLBCBaseGS GF] in
theorem CharonWireCoherent.empty {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (innerOrigin : LLBC.Loan → LLBC.Loan) (ectx : EdgeResCtx ctx GF) :
    CharonWireCoherent SymState.empty innerOrigin ectx :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h)⟩

omit [LLBCBaseGS GF] in
theorem CharonWireCoherent.perm {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω₁ Ω₂ : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hperm : Ω₁.abs.Perm Ω₂.abs) (hw : CharonWireCoherent Ω₁ innerOrigin ectx) :
    CharonWireCoherent Ω₂ innerOrigin ectx where
  outerPipeIn_backed C hC x hx :=
    let ⟨P, hP, hp1, hp2⟩ := hw.outerPipeIn_backed C (hperm.symm.subset hC) x hx
    ⟨P, hperm.subset hP, hp1, hp2⟩
  innerIn_backed C hC o r τ hm := by
    obtain ⟨hr, hne, hdisj⟩ := hw.innerIn_backed C (hperm.symm.subset hC) o r τ hm
    refine ⟨hr, hne, ?_⟩
    rcases hdisj with ⟨P, hP, hp⟩ | ⟨M, hM, hm_par, hsub⟩
    · exact Or.inl ⟨P, hperm.subset hP, hp⟩
    · refine Or.inr ⟨M, hperm.subset hM, hm_par, ?_⟩
      rcases hsub with hcan | ⟨P_out, hPo, τ_out, rest⟩
      · exact Or.inl hcan
      · exact Or.inr ⟨P_out, hperm.subset hPo, τ_out, rest⟩
  innerOut_backed P hP o r τ hm := by
    obtain ⟨hr, hne, hdisj⟩ := hw.innerOut_backed P (hperm.symm.subset hP) o r τ hm
    refine ⟨hr, hne, ?_⟩
    rcases hdisj with ⟨A, hA, ha⟩ | ⟨M, hM, hm_par, hsub⟩
    · exact Or.inl ⟨A, hperm.subset hA, ha⟩
    · refine Or.inr ⟨M, hperm.subset hM, hm_par, ?_⟩
      rcases hsub with hcan | ⟨C_in, hCi, τ_in, rest⟩
      · exact Or.inl hcan
      · exact Or.inr ⟨C_in, hperm.subset hCi, τ_in, rest⟩
  loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ :=
    hw.loanMut_origin_ty_compat A₁ (hperm.symm.subset hA₁) ℓ₁ ty₁ he₁ A₂ (hperm.symm.subset hA₂)

omit [LLBCBaseGS GF] in
theorem CharonWireCoherent.inWiresOf_nil_of_parents_nil {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hw : CharonWireCoherent Ω innerOrigin ectx)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hpar : A.parents = []) :
    ectx.inWiresOf A.id = [] := by
  have hi : ectx.innerIn A.id = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨o, r, τ⟩ hm => by
    rcases (hw.innerIn_backed A hA o r τ hm).2.2 with ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ <;>
      simp [hpar] at hp
  have ho : ectx.outerPipeIn A.id = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hm => by
    obtain ⟨_, _, hp, _⟩ := hw.outerPipeIn_backed A hA x hm; rw [hpar] at hp; cases hp
  simp [EdgeResCtx.inWiresOf, hi, ho]

omit [LLBCBaseGS GF] in
theorem CharonWireCoherent.inWiresOf_nil_of_canEnd_parents_nil {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hw : CharonWireCoherent Ω innerOrigin ectx)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (_hcan : A.canEnd = true) (hpar : A.parents = []) :
    ectx.inWiresOf A.id = [] :=
  hw.inWiresOf_nil_of_parents_nil hA hpar

/-- Pure shared-loan pinning invariant ensuring every live `.loanShr`/`.borrowShr`/`.borrowRes`
    inside `Ω`, active/complement `Γ_symB` entries, and ledger snapshots maps via `L` to a pinned
    entry in `S` (`[P1-2]`, eliminating `∀ wit` hypotheses on `statRes_lookup_or_pin`). -/
def AllShrRefLoansPinned (Ω : SymState) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (snaps : List SymVal) (complSyms : List SymId) : Prop :=
  (∀ x v, Ω.getLocal? x = some (.live v) → ∀ ℓ,
    (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true) ∧
  (∀ u v, Ω.getAnon? u = some v → ∀ ℓ,
    (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true) ∧
  (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ,
    (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true) ∧
  (∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
    (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
    (∀ v_in F_in ℓ, e.innerSnap? = some (v_in, F_in) →
      (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true)) ∧
  (∀ sn ∈ snaps, ∀ ℓ,
    (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true)

theorem AllShrRefLoansPinned.empty (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) :
    AllShrRefLoansPinned SymState.empty Γ_symB S L [] [] :=
  ⟨(fun _ _ hx => by simp [SymState.empty, SymState.getLocal?] at hx),
   (fun _ _ hu => by simp [SymState.empty, SymState.getAnon?] at hu),
   (fun _ hA => by cases hA),
   (fun _ _ h => by
     exfalso
     rcases h with (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩) | hc
     · simp [SymState.empty, SymState.getLocal?] at hx
     · simp [SymState.empty, SymState.getAnon?] at hu
     · cases hA
     · cases hc),
   (fun _ h => by cases h)⟩

theorem AllShrRefLoansPinned.mono_S {Ω : SymState} {Γ_symB : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps : List SymVal} {complSyms : List SymId}
    (hmono : ∀ ℓp, (S₁.get? ℓp).isSome = true → (S₂.get? ℓp).isSome = true)
    (h : AllShrRefLoansPinned Ω Γ_symB S₁ L snaps complSyms) :
    AllShrRefLoansPinned Ω Γ_symB S₂ L snaps complSyms :=
  ⟨fun x v hx ℓ hlr => hmono _ (h.1 x v hx ℓ hlr),
   fun u v hu ℓ hlr => hmono _ (h.2.1 u v hu ℓ hlr),
   fun A hA e he ℓ hlr => hmono _ (h.2.2.1 A hA e he ℓ hlr),
   fun σ e hc hg => ⟨fun ℓ hb => hmono _ ((h.2.2.2.1 σ e hc hg).1 ℓ hb),
     fun v_in F_in ℓ hsn hlr => hmono _ ((h.2.2.2.1 σ e hc hg).2 v_in F_in ℓ hsn hlr)⟩,
   fun sn hsn ℓ hlr => hmono _ (h.2.2.2.2 sn hsn ℓ hlr)⟩

/-- `U`-none readiness of `slotRes (.loan ℓ)` for unsized `.slice → .array` conversion. -/
noncomputable def SlotResSliceArrayReady {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (slotRes : SlotResMap ctx GF)
    (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat)
    (activeLoan : LLBC.Loan → Prop) : Prop :=
  ∀ (ℓ : LLBC.Loan) (e₁ e₂ : SymTy) (len : Nat),
    activeLoan ℓ → U (L ℓ) = none →
    e₁.eqUpToRegions e₂ = true → ∀ (her : e₁.eraseSlotTy = e₂.eraseSlotTy)
      (a₁ : ctx.carrier (.slice e₁)) (a₂ : ctx.carrier (.array e₂ len)),
      (cast (ctx.carrier_slice e₁) a₁).length = len →
      cast (ctx.carrier_array e₂ len) a₂ =
        (cast (ctx.carrier_slice e₁) a₁).map (cast (ctx.carrier_eq_of_eraseSlotTy_eq her)) →
      slotRes (.loan ℓ) (.slice e₁) a₁ ⊢@{IProp GF}
        slotRes (.loan ℓ) (.array e₂ len) a₂

/-- Combined `unsizeArrayMut` readiness invariant eliminating `∀ wit` hypotheses on
    `CharonStateInterp_registerUnsizedLoan` (`[P1-1]` & Round-3 `[P1-2]`). -/
noncomputable def UnsizeReadyInv {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (slotRes : SlotResMap ctx GF)
    (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat) (Ω : SymState) : Prop :=
  SlotResSliceArrayReady ctx slotRes L U
    (fun ℓ => ℓ ∈ Ω.allLoans ∧ ∃ ℓ_arr e_arr len_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len_arr) ∧ L ℓ = L ℓ_arr) ∧
  (∀ ℓ_arr e_arr len_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len_arr) → U (L ℓ_arr) = none →
    ∀ A ∈ Ω.abs,
      (∀ ℓ' ty e_sl, .loanMut ℓ' ty ∈ A.entries → ovsStripPatternsCore ty = .slice e_sl → L ℓ' ≠ L ℓ_arr) ∧
      (∀ ℓ' v τ e_sl, .borrowMut ℓ' v ∈ A.entries → v.absBorrowMutPointeeTy? = some τ →
        ovsStripPatternsCore τ = .slice e_sl → L ℓ' ≠ L ℓ_arr)) ∧
  (∀ ℓ e_arr len_arr n, hasLoanMutAt Ω ℓ (.array e_arr len_arr) → U (L ℓ) = some n → n = len_arr) ∧
  (∀ ℓ₁ ℓ₂ e₁ e₂ len₁ len₂,
    hasLoanMutAt Ω ℓ₁ (.array e₁ len₁) → hasLoanMutAt Ω ℓ₂ (.array e₂ len₂) →
    L ℓ₁ = L ℓ₂ → len₁ = len₂)

omit [LLBCBaseGS GF] in
theorem UnsizeReadyInv.empty {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (slotRes : SlotResMap ctx GF) (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat) :
    UnsizeReadyInv ctx slotRes L U SymState.empty := by
  have hno : ∀ ℓ ty, ¬ hasLoanMutAt SymState.empty ℓ ty := fun ℓ ty hm => by
    rcases hm with ⟨x, _, hx, _⟩ | ⟨u, _, hu, _⟩ | ⟨A, hA, _⟩
    · simp [SymState.empty, SymState.getLocal?] at hx
    · simp [SymState.empty, SymState.getAnon?] at hu
    · cases hA
  exact ⟨(fun _ _ _ _ ⟨_, _, _, _, hm, _⟩ => absurd hm (hno _ _)),
    (fun _ _ _ hm => absurd hm (hno _ _)), (fun _ _ _ _ hm => absurd hm (hno _ _)),
    (fun _ _ _ _ _ _ hm => absurd hm (hno _ _))⟩

/-- Filter `Ω.staticLoans` down to fixed crate globals registered in `sglob` (`[P1-3]`),
    separating crate globals (`L ℓ = ℓ`, backed by `sglob` & `statRes`) from dynamic `&'static T`
    shared-borrow loans minted by `ProjOutputDag.sharedStatic` (`InitSymDag` / `SymEval.call`). -/
def _root_.Aeneas.Sym.SymState.crateStaticView
    (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) : SymState :=
  { Ω with staticLoans := Ω.staticLoans.filter (fun ℓ _ => sglob.entries.any (fun e => e.staticLoan == ℓ)) }

@[simp] theorem crateStaticView_locals (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) :
    (Ω.crateStaticView sglob).locals = Ω.locals := rfl
@[simp] theorem crateStaticView_anons (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) :
    (Ω.crateStaticView sglob).anons = Ω.anons := rfl
@[simp] theorem crateStaticView_abs (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) :
    (Ω.crateStaticView sglob).abs = Ω.abs := rfl
@[simp] theorem crateStaticView_getLocal? (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) (x : LocalId) :
    (Ω.crateStaticView sglob).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem crateStaticView_getAnon? (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) (u : LLBC.Unnamed) :
    (Ω.crateStaticView sglob).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem crateStaticView_findAbs? (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) (aid : AbsId) :
    (Ω.crateStaticView sglob).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem crateStaticView_substLoan (sglob : StaticGlobalEnv T GF Eff pc)
    (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    (Ω.substLoan ℓ_new ℓ_old).crateStaticView sglob = (Ω.crateStaticView sglob).substLoan ℓ_new ℓ_old := rfl
@[simp] theorem crateStaticView_substSymB (sglob : StaticGlobalEnv T GF Eff pc)
    (Ω : SymState) (σ_new σ_old : SymId) :
    (Ω.substSymB σ_new σ_old).crateStaticView sglob = (Ω.crateStaticView sglob).substSymB σ_new σ_old := rfl

theorem crateStaticView_getStaticLoan? (sglob : StaticGlobalEnv T GF Eff pc) (Ω : SymState) (ℓ : LLBC.Loan) :
    (Ω.crateStaticView sglob).getStaticLoan? ℓ =
      if sglob.entries.any (fun e => e.staticLoan == ℓ) then Ω.getStaticLoan? ℓ else none := by
  dsimp only [SymState.crateStaticView, SymState.getStaticLoan?]
  rw [Std.ExtTreeMap.getElem?_filter']
  cases Ω.staticLoans[ℓ]? <;> simp [Option.filter]

theorem crateStaticView_getStaticLoan?_eq_some_iff (sglob : StaticGlobalEnv T GF Eff pc)
    (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) :
    (Ω.crateStaticView sglob).getStaticLoan? ℓ = some ty ↔
      Ω.getStaticLoan? ℓ = some ty ∧ sglob.entries.any (fun e => e.staticLoan == ℓ) = true := by
  rw [crateStaticView_getStaticLoan?]
  by_cases h : sglob.entries.any (fun e => e.staticLoan == ℓ) = true <;> simp [h]

theorem crateStaticView_getStaticLoan?_of_mem (sglob : StaticGlobalEnv T GF Eff pc)
    (Ω : SymState) {ℓ : LLBC.Loan} {eg : StaticGlobalEntry T GF Eff pc}
    (hmem : eg ∈ sglob.entries) (hloan : eg.staticLoan = ℓ) :
    (Ω.crateStaticView sglob).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by
  have hany : sglob.entries.any (fun e => e.staticLoan == ℓ) = true :=
    List.any_eq_true.mpr ⟨eg, hmem, beq_iff_eq.mpr hloan⟩
  simp [crateStaticView_getStaticLoan?, hany]

/-- Single bundled existential witness for `CharonStateInterp` (`Type 2`). -/
structure CharonStateWit {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : Type 2 where
  L         : LLBC.Loan → LLBC.Loan
  Γ         : SymValTypedEnv T GF Eff pc
  Γ_symB    : SymBValEnv
  S         : ShrLoanPin T GF Eff pc
  anonTy?   : LLBC.Unnamed → Option SymTy
  F_loc     : LocalId → BorShrFracMap
  F_anon    : LLBC.Unnamed → BorShrFracMap
  F_abs     : AbsId → List AbsEntryFrac
  complSyms : List SymId
  llbcLoc   : LocalId → LLBCVal
  llbcAnon  : LLBC.Unnamed → LLBCVal
  slotRes   : SlotResMap sc.ctx GF
  U         : LLBC.Loan → Option Nat := fun _ => none
  ectx      : EdgeResCtx sc.ctx GF
  edges     : List (HandoffEdge sc.ctx GF)
  shrReqs   : AbsId → List (LLBC.Loan × Qp) := fun _ => []
  loanTy?   : LLBC.Loan → Option _root_.MiniRust.Ty
  ledger    : LocalShrLoanLedger T GF Eff pc sc.env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms
  absLedger     : AbsShrLoanLedger T GF Eff pc sc.env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms
  statRes       : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω.crateStaticView sc.sglob)
  extShrRetired : List (LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc) := []

/-- Unsealed state interpretation body for `CharonStateInterp`. -/
noncomputable def CharonStateInterpBody {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) : IProp GF :=
  iprop(
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env_exec⌝ ∗
    ⌜RootLoanMapInj sc.ext (Ω.crateStaticView sc.sglob) sc.sglob wit.L⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω⌝ ∗
    sc.sglob.inv ∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.shrReqs wit.F_abs Ω ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    ([∗list] r ∈ wit.extShrRetired, r.2.2.tokOf γt 1 r.2.1))

/-- Sealed top-level symbolic state interpretation (`M47`): marked `@[irreducible]` so `whnf`
    never unfolds it inside Wave-3B/3C proofs. -/
@[irreducible] noncomputable def CharonStateInterp {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : IProp GF :=
  iprop(∃ wit : CharonStateWit sc γt Ω env_exec,
    CharonStateInterpBody sc γt γf fr Ω env_exec wit)

/-- All conjuncts of `CharonStateInterpBody` except `OwnLocalSlots`, enabling clean split/rejoin
    around `LUpd1` local-slot accessors (`M48..M66`). -/
noncomputable def CharonStateRestExceptLocals {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) : IProp GF :=
  iprop(
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env_exec⌝ ∗
    ⌜RootLoanMapInj sc.ext (Ω.crateStaticView sc.sglob) sc.sglob wit.L⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω⌝ ∗
    sc.sglob.inv ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.shrReqs wit.F_abs Ω ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    ([∗list] r ∈ wit.extShrRetired, r.2.2.tokOf γt 1 r.2.1))

/-- Companion `DagWirePreds` coherence bundle (`OwnStateSpecs` companion, zero edits to `OwnStateSpecs.lean`),
    pairing `wirePreds` with a per-region shared-loan settling resource `shrSettled : RegionVar → IProp GF`. -/
structure DagWirePredsCoherent {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  wirePreds  : DagWirePreds T GF Eff pc ctx
  shrSettled : RegionVar → IProp GF := fun _ => iprop(emp)

end CoreStateInterp

/-! ## Section 2: Zero-Unfold Wave-3B / Wave-3C API (`M48..M66`) -/

section ZeroUnfoldAPI

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem os_findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.id = aid := by
  dsimp only [SymState.findAbs?] at h; generalize Ω.abs = xs at h
  induction xs with | nil => simp at h | cons B Bs ih =>
    simp only [List.find?_cons] at h; cases hb : B.id == aid
    · simp only [hb] at h; exact ih h
    · simp only [hb, Option.some.injEq] at h; subst h; exact beq_iff_eq.mp hb

theorem os_rootLoanMapInj_of_sub {ext : ExtSigEnv} {Ω₁ Ω₂ : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hinj : RootLoanMapInj ext Ω₁ sglob L)
    (hstat : ∀ ℓ ty, Ω₂.getStaticLoan? ℓ = some ty → Ω₁.getStaticLoan? ℓ = some ty)
    (hsubR : ∀ ℓ, IsPhysicalRootLoan ext Ω₂ ℓ → IsPhysicalRootLoan ext Ω₁ ℓ)
    (hsubNS : ∀ ℓ, (SymHoleHostedLoanShr Ω₂ ℓ ∨ SymHoleHostedLoanMut Ω₂ ℓ ∨ ExtMutInNonEndAbs ext Ω₂ ℓ) →
      SymHoleHostedLoanShr Ω₁ ℓ ∨ SymHoleHostedLoanMut Ω₁ ℓ ∨ ExtMutInNonEndAbs ext Ω₁ ℓ) :
    RootLoanMapInj ext Ω₂ sglob L :=
  ⟨fun ℓ ty h => hinj.staticId ℓ ty (hstat ℓ ty h),
   fun ℓ₁ ℓ₂ h1 h2 => hinj.rootInj ℓ₁ ℓ₂ (hsubR ℓ₁ h1) (hsubR ℓ₂ h2),
   fun ℓ hns => hinj.nonStaticDisj ℓ (hsubNS ℓ hns)⟩

theorem os_extract_containsLoanShr_false {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) (w : SymVal), (C.plug w).containsLoanShr ℓ = false → w.containsLoanShr ℓ = false
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h =>
    os_extract_containsLoanShr_false C' w (by simpa [SymValCtx.plug, SymVal.containsLoanShr] using h)
  | .loanShr _ C', w, h =>
    os_extract_containsLoanShr_false C' w (by simp [SymValCtx.plug, SymVal.containsLoanShr] at h; exact h.2)
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h | .array _ _ C' _, w, h | .slice _ _ C' _, w, h =>
    os_extract_containsLoanShr_false C' w (by
      rw [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr fun ht => h ⟨_, by simp⟩ (List.mem_attach _ _) ht)

theorem os_extract_containsBorrowShrRes_false {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) (w : SymVal), (C.plug w).containsBorrowShrRes ℓ = false → w.containsBorrowShrRes ℓ = false
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h | .loanShr _ C', w, h =>
    os_extract_containsBorrowShrRes_false C' w (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using h)
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h | .array _ _ C' _, w, h | .slice _ _ C' _, w, h =>
    os_extract_containsBorrowShrRes_false C' w (by
      rw [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr fun ht => h ⟨_, by simp⟩ (List.mem_attach _ _) ht)

theorem os_containsSymB_of_symValContains {σ : SymId} :
    ∀ {v : SymVal} {τ : SymTy}, symValContainsSymBTy σ τ v → v.containsSymB σ = true
  | _, _, .symB => by simp [SymVal.containsSymB]
  | _, _, .box h | _, _, .borrowMut h | _, _, .loanShr h => by
    simpa [SymVal.containsSymB] using os_containsSymB_of_symValContains h
  | _, _, .tuple hm h | _, _, .variant hm h | _, _, .array hm h | _, _, .slice hm h => by
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, os_containsSymB_of_symValContains h⟩

theorem os_localLedger_transport
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω₁ Ω₂ : SymState}
    {F_loc₁ F_loc₂ : LocalId → BorShrFracMap} {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac} {cs₁ cs₂ : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L₁ Γ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁)
    (tr : ∀ e ∈ l.entries, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂)
    (hroot : ∀ e he, (tr e he).ℓ_root = e.ℓ_root)
    (hret : ∀ e he, (tr e he).retTok = e.retTok)
    (hcov : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → SymHoleHostedLoanShr Ω₁ ℓ_r)
    (hsnap : ∀ e he, (tr e he).snap = e.snap := by intros; rfl) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂,
      (l.inv ⊢@{IProp GF} l'.inv) ∧ l'.entries.map (·.snap) = l.entries.map (·.snap) := by
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) := by
    dsimp only [entries']; rw [List.map_map]; clear hret hcov hsnap
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).ℓ_root = e.ℓ_root) →
        (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map (·.ℓ_root) from
      h l.entries tr hroot
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hmap_sn : entries'.map (·.snap) = l.entries.map (·.snap) := by
    dsimp only [entries']; rw [List.map_map]; clear hret hcov hroot
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).snap = e.snap) →
        (xs.attach.map fun p => (tx p.1 p.2).snap) = xs.map (·.snap) from
      h l.entries tr hsnap
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hinv : l.inv ⊢@{IProp GF} ([∗list] e ∈ entries', e.retTok) := by
    unfold LocalShrLoanLedger.inv; dsimp only [entries']; clear hmap hmap_sn hroot hsnap hcov
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h l.entries tr hret
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · rw [hr e (.head _)]; iexact He
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx))); iexact Hes
  have hcov' : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → ∃ e ∈ entries', e.ℓ_root = ℓ_r := fun ℓ_r hr => by
    obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov ℓ_r hr)
    exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, hroot e he⟩
  exact ⟨{ entries := entries', nodupRoot := hmap ▸ l.nodupRoot, covers := hcov' }, hinv, hmap_sn⟩

/-! ### 2.1 Seal / Unseal & Pure / Persistent Extractors -/

theorem CharonStateInterp_unfold (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊣⊢@{IProp GF}
      iprop(∃ wit : CharonStateWit sc γt Ω env_exec,
        CharonStateInterpBody sc γt γf fr Ω env_exec wit) := by
  unfold CharonStateInterp; exact .rfl

theorem CharonStateInterp_intro {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω env_exec := by
  refine BI.entails_trans ?_ (CharonStateInterp_unfold sc γt γf fr Ω env_exec).2
  iintro H; iexists wit; iexact H

theorem CharonStateInterp_elim {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {Q : IProp GF}
    (h : ∀ wit : CharonStateWit sc γt Ω env_exec,
      CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF} Q) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF} Q := by
  refine (CharonStateInterp_unfold sc γt γf fr Ω env_exec).1.trans ?_
  iintro ⟨%wit, H⟩
  iapply h wit; iexact H

theorem CharonStateInterpBody_split_locals (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊣⊢@{IProp GF}
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  unfold CharonStateInterpBody CharonStateRestExceptLocals
  isplit
  · iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, #Hbdp, Hdag, Hshr, Hled, Habs, Hstat, Hcomp, #Hlb, Hret⟩
    isplitl [Hloc]; · iexact Hloc
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact hextra
    iframe Hsglob Han Hbdp Hdag Hshr Hled Habs Hstat Hcomp Hlb Hret
  · iintro ⟨Hloc, %hwf, %hcoh, %hinj, %hextra, #Hsglob, Han, #Hbdp, Hdag, Hshr, Hled, Habs, Hstat, Hcomp, #Hlb, Hret⟩
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact hextra
    iframe Hsglob Hloc Han Hbdp Hdag Hshr Hled Habs Hstat Hcomp Hlb Hret

theorem CharonStateRestExceptLocals_frame (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) {fr fr' : StackFrame (BasicMem T)}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (hp : ∀ x, FramePreservesLocal fr fr' x) :
    CharonStateRestExceptLocals sc γt fr Ω env_exec wit ⊢@{IProp GF}
      CharonStateRestExceptLocals sc γt fr' Ω env_exec wit := by
  unfold CharonStateRestExceptLocals
  iintro ⟨H1, H2, H3, H4, H5, Han, Hbdp, Hrest⟩
  iframe H1 H2 H3 H4 H5 Han Hrest
  iapply (BoxDerefPtrCoherence_frame sc.env sc.localPty? wit.llbcLoc wit.llbcAnon Ω hp)
  iexact Hbdp

theorem CharonStateInterp_stateWF (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗ CharonStateInterp sc γt γf fr Ω env_exec := by
  refine CharonStateInterp_elim fun wit => ?_
  unfold CharonStateInterpBody
  iintro ⟨%hwf, Hrest⟩
  isplitr; · ipureintro; exact hwf
  iapply (CharonStateInterp_intro wit)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf
  iexact Hrest

theorem CharonStateInterp_sglob_inv (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      sc.sglob.inv ∗ CharonStateInterp sc γt γf fr Ω env_exec := by
  refine CharonStateInterp_elim fun wit => ?_
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hrest⟩
  isplitr; · iexact Hsglob
  iapply (CharonStateInterp_intro wit)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact hextra
  isplitr; · iexact Hsglob
  iexact Hrest

theorem CharonStateInterp_boxDerefPtrsAlive (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ⌜Ω.boxDerefPtrsAlive⌝ ∗ CharonStateInterp sc γt γf fr Ω env_exec := by
  refine CharonStateInterp_elim fun wit => ?_
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, #Hbdp, Hrest⟩
  icases BoxDerefPtrCoherence_alive sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω $$ Hbdp with %halive
  isplitr; · ipureintro; exact halive
  iapply (CharonStateInterp_intro wit)
  unfold CharonStateInterpBody
  iframe H1 H2 H3 H4 H5 H6 H7 Hbdp Hrest

theorem os_findLoanShr?_hole_congr_same {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) (habs : Ω₁.abs = Ω₂.abs)
    {ℓ : LLBC.Loan} {t : SymReadTarget}
    (ht : t.isHoleTarget = true) (hf : findLoanShr? Ω₁ ℓ = some t) :
    findLoanShr? Ω₂ ℓ = some t := by
  have hgetL : ∀ x, Ω₁.getLocal? x = Ω₂.getLocal? x := fun x => by simp [SymState.getLocal?, hloc]
  have hgetA : ∀ u, Ω₁.getAnon? u = Ω₂.getAnon? u := fun u => by simp [SymState.getAnon?, han]
  have hfindB : ∀ aid, Ω₁.findAbs? aid = Ω₂.findAbs? aid := fun aid => by simp [SymState.findAbs?, habs]
  dsimp only [findLoanShr?] at hf ⊢
  simp only [hloc, han, habs, hgetL, hgetA, hfindB] at hf ⊢
  split at hf
  · exact hf
  · split at hf
    · exact hf
    · split at hf
      · exact hf
      · cases hst : Ω₁.getStaticLoan? ℓ <;> simp [hst] at hf; subst t; cases ht

theorem os_evalSymVal_congr_same_holes {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ_l1 : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) (habs : Ω₁.abs = Ω₂.abs)
    (hstat : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s := by intro _ _ _ h; exact h) :
    ∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ_l1 v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ_l1 v τ a := by
  have hread : ∀ (t : SymReadTarget), t.read? Ω₂ = t.read? Ω₁ := fun t => by
    cases t with
    | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han]
    | absHole _ _ _ => simp [SymReadTarget.read?, SymState.findAbs?, habs]
    | staticLoan _ _ _ | global _ _ => rfl
  intro v τ a h
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ_l1 v τ a)
    (motive_2 := fun vs el as' _ => EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ_l1 vs el as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ_l1 vs τs tup)
    (fun b => .bool b) (fun uty n u hu => .uint uty n u hu) (fun ity n i hi => .sint ity n i hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym hg hty heq) (fun hg hty heq => .symB hg hty heq)
    (fun hg hty heq => .symSliceAsArray hg hty heq) (fun hg hty heq => .symBSliceAsArray hg hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr _ ih => .borrowShrLocal (os_findLoanShr?_hole_congr_same hloc han habs ht hf) ht ((hread _).trans hr) ih)
    (fun hf ht hr _ ih => .borrowRes (os_findLoanShr?_hole_congr_same hloc han habs ht hf) ht ((hread _).trans hr) ih)
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq => .borrowShrDynStatic (hstat _ _ hnot hs) hnot hget hty heq)
    (fun _ ih => .loanShr ih) (fun hty hlen _ ih => .array hty hlen ih) (fun hty _ ih => .slice hty ih)
    (fun hty _ ih => .arrayAsSlice hty ih) (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) h

theorem SymEnvCoherence.staticSigValid_of_crateStaticView
    {opaqueAdts : List TypeDeclId} {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env_exec : SymExecEnv ctx}
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      (Ω.crateStaticView sglob) Γ Γ_symB S L env_exec) :
    StaticGlobalSigValid Ω sglobSig := fun gid entry hs => by
  have ⟨h1, h2⟩ := hcoh.staticSigValid gid entry hs
  exact ⟨((crateStaticView_getStaticLoan?_eq_some_iff sglob Ω entry.loanId entry.symTy).mp h1).1, h2⟩

theorem CharonStateInterp_evalSymVal_total (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {v : SymVal} {τ : SymTy}
    (hinΩ : (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v))
    (hty : SymValTypedForEval krate sc.opaqueAdts sc.ctx env_exec.vals v τ) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ⌜∃ a_l1, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a_l1⌝ ∗
      CharonStateInterp sc γt γf fr Ω env_exec := by
  refine CharonStateInterp_elim fun wit => ?_
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, Hrest⟩
  isplitr
  · ipureintro
    obtain ⟨a_l1, hev⟩ := hcoh.evalSymVal_total hinΩ hty
    exact ⟨a_l1, os_evalSymVal_congr_same_holes (Ω₁ := Ω.crateStaticView sc.sglob) (Ω₂ := Ω) rfl rfl rfl
      (fun ℓ ty_s _ h => ((crateStaticView_getStaticLoan?_eq_some_iff sc.sglob Ω ℓ ty_s).mp h).1) hev⟩
  iapply (CharonStateInterp_intro wit)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  iexact Hrest

theorem CharonStateInterp_frame (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (hp : ∀ x, FramePreservesLocal fr fr' x) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr' Ω env_exec := by
  refine CharonStateInterp_elim fun wit => .trans ?_ (CharonStateInterp_intro (fr := fr') wit)
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, Hloc, Han, Hbdp, Hrest⟩
  iframe H1 H2 H3 H4 H5 Han Hrest
  isplitl [Hloc]
  · iapply (OwnLocalSlots_frame_at sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω
      (fun y _ _ => hp y))
    iexact Hloc
  · iapply (BoxDerefPtrCoherence_frame sc.env sc.localPty? wit.llbcLoc wit.llbcAnon Ω hp)
    iexact Hbdp

theorem CharonStateInterpBody_wireCoherent (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; · ipureintro; exact hextra.1
  iframe H1 H2 H3 Hrest; ipureintro; exact hextra

theorem CharonStateInterpBody_innerOrigin_used (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ⌜∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, Hdag, Hrest⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%hhead, Hlist⟩
  isplitr; · ipureintro; exact hhead.2.2.2.2.2.2.2.1
  iframe H1 H2 H3 H4 H5 H6 H7 H8 Hrest
  isplitr; · ipureintro; exact hhead
  iexact Hlist

theorem CharonStateInterp_innerOrigin_used (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ⌜∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins⌝ ∗
      CharonStateInterp sc γt γf fr Ω env_exec := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_innerOrigin_used sc γt γf fr Ω env_exec wit).trans ?_
  iintro ⟨%hu, Hb⟩; isplitr; · ipureintro; exact hu
  iapply (CharonStateInterp_intro wit); iexact Hb

/-! ### 2.2 Ghost Relocation of Retired `complSyms` (`CharonStateInterp_evacuateComplSym`) -/

private theorem os_complSymsShrFracSum_evac (krate : Crate) (Γ_symB Γ_symB' : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ σ_ghost : SymId)
    (hΓ' : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s) :
    complSymsShrFracSum krate Γ_symB' L ℓ_phys (complSyms.map fun s => if s == σ then σ_ghost else s) =
      complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
  unfold complSymsShrFracSum
  rw [List.map_map]
  congr 1; apply List.map_congr_left; intro s hs
  dsimp only [Function.comp_def]
  rw [hΓ' s hs]

private theorem os_complSymsTokBag_evac (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) (σ σ_ghost : SymId)
    (hΓ' : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s) :
    ComplSymsTokBag krate L Γ_symB S γt complSyms ⊣⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB' S γt (complSyms.map fun s => if s == σ then σ_ghost else s) := by
  unfold ComplSymsTokBag
  rw [BigSepL.bigSepL_map]
  have hcongr : ∀ s ∈ complSyms,
      ComplSymTokEntry krate L Γ_symB S γt s =
        ComplSymTokEntry krate L Γ_symB' S γt (if s == σ then σ_ghost else s) := fun s hs => by
    unfold ComplSymTokEntry; rw [hΓ' s hs]
  suffices h : ∀ xs : List SymId, (∀ s ∈ xs, ComplSymTokEntry krate L Γ_symB S γt s =
      ComplSymTokEntry krate L Γ_symB' S γt (if s == σ then σ_ghost else s)) →
      ([∗list] x ∈ xs, ComplSymTokEntry krate L Γ_symB S γt x) ⊣⊢@{IProp GF}
        ([∗list] x ∈ xs, ComplSymTokEntry krate L Γ_symB' S γt (if x == σ then σ_ghost else x)) from
    h complSyms hcongr
  intro xs hxs; induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ s => ComplSymTokEntry krate L Γ_symB S γt s)).trans
      (.trans (BI.sep_congr (BI.BiEntails.of_eq (hxs x (.head _))) (ih fun y hy => hxs y (.tail _ hy)))
        (BigSepL.bigSepL_cons (PROP := IProp GF)
          (Φ := fun _ s => ComplSymTokEntry krate L Γ_symB' S γt (if s == σ then σ_ghost else s))).symm)

private theorem os_get?_eq_none_of_not_mem_fst {Γ_symB : SymBValEnv} {σ : SymId}
    (h : σ ∉ Γ_symB.map.toList.map Prod.fst) : Γ_symB.get? σ = none := by
  cases hg : Γ_symB.get? σ with
  | none => rfl
  | some e =>
    exfalso; apply h
    exact List.mem_map.mpr ⟨(σ, e), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩

private theorem os_val_containsSym_of_containsSymB {s : SymId} (v : SymVal)
    (h : v.containsSymB s = true) : v.containsSym s = true := by
  induction v using SymVal.ind with
  | symB _ _ => simpa [SymVal.containsSymB, SymVal.containsSym] using h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymVal.containsSymB, SymVal.containsSym] using ih (by simpa [SymVal.containsSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsSymB] at h

private theorem os_symStateContainsSymB_mem_allSyms {Ω : SymState} {s : SymId}
    (h : Ω.containsSymB s) : s ∈ Ω.allSyms := by
  apply (mem_allSyms_iff_containsSym Ω s).mpr
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩
  · exact Or.inl ⟨x, v, hx, os_val_containsSym_of_containsSymB v hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, os_val_containsSym_of_containsSymB v hv⟩)
  · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hAc
    refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e with
    | borrowMut _ v | loanShr _ v =>
      simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using os_val_containsSym_of_containsSymB v hce
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using hce
    | _ => simp [AbsProjEntry.containsSymB] at hce

theorem os_containsSymB_implies_mem_allSyms {Ω : SymState} {s : SymId}
    (h : (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsSymB s = true) ∨
         (∃ u v, Ω.getAnon? u = some v ∧ v.containsSymB s = true) ∨
         (∃ A ∈ Ω.abs, ∃ e ∈ A.entries, ovsAbsEntryContainsSymB e s = true)) :
    s ∈ Ω.allSyms := by
  have hval : ∀ v : SymVal, v.containsSymB s = true → v.containsSym s = true := fun v hc => by
    induction v using SymVal.ind with
    | symB _ _ => simpa [SymVal.containsSymB, SymVal.containsSym] using hc
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.containsSymB, SymVal.containsSym] using ih (by simpa [SymVal.containsSymB] using hc)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
      rcases hc with ⟨f, hf, hcf⟩
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨f, hf, ih f hf hcf⟩
    | _ => simp [SymVal.containsSymB] at hc
  apply (mem_allSyms_iff_containsSym Ω s).mpr
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hce⟩
  · exact Or.inl ⟨x, v, hx, hval v hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, hval v hv⟩)
  · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e with
    | borrowMut _ v | loanShr _ v =>
      simp only [ovsAbsEntryContainsSymB] at hce
      simp [AbsProjEntry.containsSym, hval v hce]
    | projBorrows _ _ _ =>
      simp only [ovsAbsEntryContainsSymB] at hce
      simpa [AbsProjEntry.containsSym] using hce
    | _ => simp [ovsAbsEntryContainsSymB] at hce

mutual
  private theorem os_valSymBShrFracSum_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ v : SymVal, (∀ s, v.containsSymB s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) →
        valSymBShrFracSum ownsSnap Γ_symB₁ L ℓ_phys v = valSymBShrFracSum ownsSnap Γ_symB₂ L ℓ_phys v
    | .symB s _, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [hΓ s (by simp [SymVal.containsSymB])]
    | .loanShr _ snap, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      split
      · rfl
      · exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys snap
          (fun s hs => hΓ s (by simp [SymVal.containsSymB, hs]))
    | .box inner, hΓ | .borrowMut _ inner, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys inner
        (fun s hs => hΓ s (by simp [SymVal.containsSymB, hs]))
    | .tuple fs, hΓ | .variant _ _ _ fs, hΓ | .array _ fs, hΓ | .slice _ fs, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact os_valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys fs fun f hf s hs => hΓ s (by
        simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
    | .borrowFake _, _ | .sym _ _, _ | .ignored _, _ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem os_valSymBShrFracSumList_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ gs : List SymVal,
        (∀ g ∈ gs, ∀ s, g.containsSymB s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) →
        valSymBShrFracSumList ownsSnap Γ_symB₁ L ℓ_phys gs =
          valSymBShrFracSumList ownsSnap Γ_symB₂ L ℓ_phys gs
    | [], _ => by simp [valSymBShrFracSumList.eq_def]
    | g :: gs, hgs => by
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys g (hgs g (.head _)),
        os_valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys gs (fun z hz => hgs z (.tail _ hz))]
  termination_by gs _ => (sizeOf gs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem os_absProjBorrowsShrFracSum_congr_symB (krate : Crate)
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (es : List AbsProjEntry)
    (hΓ : ∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) :
    absProjBorrowsShrFracSum krate Γ_symB₁ L ℓ_phys es =
      absProjBorrowsShrFracSum krate Γ_symB₂ L ℓ_phys es := by
  unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e he
  cases e with
  | projBorrows s _ R => dsimp only; rw [hΓ (.projBorrows s _ R) he s (by simp [ovsAbsEntryContainsSymB])]
  | _ => rfl

private theorem os_absEntriesSymBShrFracSum_congr_symB (ownsSnap : LLBC.Loan → Bool)
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) →
      absEntriesSymBShrFracSum ownsSnap Γ_symB₁ L es fs ℓ_phys =
        absEntriesSymBShrFracSum ownsSnap Γ_symB₂ L es fs ℓ_phys
  | [], _, _ | _, [], _ => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs, hΓ => by
    rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons,
      os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_phys es fs (fun g hg => hΓ g (.tail _ hg))]
    congr 1; cases e with
    | borrowMut _ v =>
      cases f with
      | none | shr _ => cases v <;> rfl
      | sub _ =>
        cases v with
        | ignored _ => rfl
        | _ =>
          dsimp only [absEntrySymBShrFracVal]
          exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys _
            (fun s hs => hΓ (.borrowMut _ _) (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs))
    | loanShr _ snap =>
      cases f with
      | none | shr _ => rfl
      | sub _ =>
        dsimp only [absEntrySymBShrFracVal]; split
        · rfl
        · exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys snap
            (fun s hs => hΓ (.loanShr _ _) (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs))
    | _ => cases f <;> rfl

private theorem os_stateShrFracSumPhys_evac
    (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState)
    (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ σ_ghost : SymId)
    (hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = Γ_symB.get? s)
    (hΓ_comp : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s) :
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB' L F_loc F_anon F_abs ℓ_phys
        (complSyms.map fun s => if s == σ then σ_ghost else s) =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  unfold stateShrFracSumPhys
  rw [os_complSymsShrFracSum_evac krate Γ_symB Γ_symB' L ℓ_phys complSyms σ σ_ghost hΓ_comp]
  have hloc : (Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys v)).sum =
      (Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)).sum := by
    refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
    cases s with
    | dead _ => rfl
    | live v =>
      dsimp only
      have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
      rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
        hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs'⟩)))]
  have han : (Ω.anons.toList.map (fun p => valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys p.2)).sum =
      (Ω.anons.toList.map (fun p => valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2)).sum := by
    refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
    rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
      hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs'⟩))))]
  have habs : (Ω.abs.map (fun A => absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum krate Γ_symB' L ℓ_phys A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB' L A.entries (F_abs A.id) ℓ_phys)).sum =
      (Ω.abs.map (fun A => absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_phys)).sum := by
    refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
    rw [os_absProjBorrowsShrFracSum_congr_symB krate L ℓ_phys A.entries (fun e he s' hs' =>
          hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩)))),
        os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_phys A.entries (F_abs A.id) (fun e he s' hs' =>
          hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩))))]
  change ((Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys v)).sum +
      (Ω.anons.toList.map (fun p => valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys p.2)).sum) +
      (Ω.abs.map (fun A => absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum krate Γ_symB' L ℓ_phys A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB' L A.entries (F_abs A.id) ℓ_phys)).sum +
      complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms =
    ((Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)).sum +
      (Ω.anons.toList.map (fun p => valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2)).sum) +
      (Ω.abs.map (fun A => absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_phys)).sum +
      complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms
  rw [hloc, han, habs]

private theorem os_rootShrShadowed_evac
    (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ σ_ghost : SymId)
    (hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = Γ_symB.get? s)
    (hΓ_comp : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s)
    (hsh : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω Γ_symB' L F_loc F_anon F_abs ℓ_root ℓ_phys
      (complSyms.map fun s => if s == σ then σ_ghost else s) := by
  have heq_sym : ∀ ℓ_v, stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB' F_loc F_anon F_abs ℓ_v
        (complSyms.map fun s => if s == σ then σ_ghost else s) =
      stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms := fun ℓ_v =>
    os_stateShrFracSumPhys_evac (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB Γ_symB' id F_loc F_anon F_abs
      ℓ_v complSyms σ σ_ghost hΓ_active hΓ_comp
  obtain ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ := hsh
  refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, ?_⟩,
    ⟨fun ℓ_v hne hL => ?_, hr⟩⟩
  · rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
      hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs'⟩)))]; exact hl x v hx
  · rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
      hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs'⟩))))]; exact ha u v hu
  · rw [os_absProjBorrowsShrFracSum_congr_symB krate L ℓ_phys A.entries (fun e he s' hs' =>
        hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩)))),
      os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_phys A.entries (F_abs A.id) (fun e he s' hs' =>
        hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩))))]
    exact hab A hA
  · rw [os_complSymsShrFracSum_evac krate Γ_symB Γ_symB' L ℓ_phys complSyms σ σ_ghost hΓ_comp]; exact hcp
  · rw [heq_sym ℓ_v]; exact hs ℓ_v hne hL

/-- Relocate any retired `σ ∈ wit.complSyms` colliding with a fresh `.symB σ` (`hfresh : Ω.SymFresh σ`)
    to a fresh ghost id `σ_ghost`, preserving `Ω`, `env_exec`, `L`, `S`, `F_loc`, `F_anon`, `F_abs`
    and all 14 conjuncts of `CharonStateInterpBody` with `σ ∉ complSyms'`. -/
theorem CharonStateInterpBody_evacuateComplSym
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {σ : SymId} (_hfresh : Ω.SymFresh σ) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜σ ∉ wit'.complSyms ∧ wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.S = wit.S ∧
          wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  by_cases hmem : σ ∈ wit.complSyms
  · let gKeys := wit.Γ_symB.map.toList.map Prod.fst
    let snapSyms := wit.ledger.entries.flatMap fun e => symBsInVal e.snap
    let allUsed := Ω.allSyms ++ wit.complSyms ++ gKeys ++ snapSyms
    let σ_ghost : SymId := listMaxNat allUsed + 1
    have hlt : listMaxNat allUsed < σ_ghost := Nat.lt_succ_self _
    have hnot_all := not_mem_of_listMaxNat_lt hlt
    have hng_Ω : σ_ghost ∉ Ω.allSyms := fun h =>
      hnot_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    have hng_comp : σ_ghost ∉ wit.complSyms := fun h =>
      hnot_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    have hng_gkeys : σ_ghost ∉ gKeys := fun h =>
      hnot_all (List.mem_append_left _ (List.mem_append_right _ h))
    have hng_snaps : σ_ghost ∉ snapSyms := fun h =>
      hnot_all (List.mem_append_right _ h)
    have hne_σ_ghost : σ_ghost ≠ σ := fun heq => hng_comp (heq ▸ hmem)
    let complSyms' := wit.complSyms.map fun s => if s == σ then σ_ghost else s
    let Γ_symB' := match wit.Γ_symB.get? σ with
      | some e => wit.Γ_symB.insert σ_ghost e
      | none => wit.Γ_symB
    have hnot_mem' : σ ∉ complSyms' := by
      intro hc; rw [List.mem_map] at hc; rcases hc with ⟨s₀, _, heq⟩
      by_cases hs : s₀ = σ
      · simp only [hs, beq_self_eq_true, ↓reduceIte] at heq; exact hne_σ_ghost heq
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at heq; exact hs heq
    have hΓ_ne_ghost : ∀ s, s ≠ σ_ghost → Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hne => by
      dsimp only [Γ_symB']; cases wit.Γ_symB.get? σ with
      | none => rfl
      | some e => exact SymBValEnv.get?_insert_ne wit.Γ_symB hne e
    have hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
      hΓ_ne_ghost s (fun heq => hng_Ω (heq ▸ hs))
    have hΓ_comp : ∀ s ∈ wit.complSyms,
        Γ_symB'.get? (if s == σ then σ_ghost else s) = wit.Γ_symB.get? s := fun s hs => by
      by_cases hsq : s = σ
      · rw [hsq]; simp only [beq_self_eq_true, ↓reduceIte]; dsimp only [Γ_symB']
        cases hget : wit.Γ_symB.get? σ with
        | none => exact os_get?_eq_none_of_not_mem_fst hng_gkeys
        | some e => exact SymBValEnv.get?_insert_self wit.Γ_symB σ_ghost e
      · simp only [beq_false_of_ne hsq, Bool.false_eq_true, ↓reduceIte]
        exact hΓ_ne_ghost s (fun heq => hng_comp (heq ▸ hs))
    obtain ⟨ledger', hLedgerTrans, hsn_eq⟩ := os_localLedger_transport wit.ledger
      (fun e he =>
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted, hL := e.hL, hS := e.hS
          hsum := by
            rw [os_stateShrFracSumPhys_evac wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB Γ_symB'
              wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys wit.complSyms σ σ_ghost hΓ_active hΓ_comp]
            exact e.hsum
          hshadow := os_rootShrShadowed_evac sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB Γ_symB'
            wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_root e.ℓ_phys wit.complSyms σ σ_ghost hΓ_active hΓ_comp e.hshadow
          unshareWand := e.unshareWand
          ownSnapToFrac := fun L' Γ' Γ_symB₁' S' hL hΓ hΓB hS v' =>
            e.ownSnapToFrac L' Γ' Γ_symB₁' S' hL hΓ (fun s hs => by
              have hmem_s : s ∈ snapSyms := List.mem_flatMap.mpr ⟨e, he, (mem_symBsInVal_iff s e.snap).mpr hs⟩
              exact (hΓB s hs).trans (hΓ_ne_ghost s (fun heq => hng_snaps (heq ▸ hmem_s)))) hS v' })
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    iintro Hbody
    unfold CharonStateInterpBody
    icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hlist; unfold InterpAbsDag; isplitr
      · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      · iexact Hlist
    ihave Hdag0 := hdag_repack $$ HdagL
    obtain ⟨absLedger', hAbsTrans⟩ := wit.absLedger.transport_congr
      (L₂ := wit.L) (Γ_symB₂ := Γ_symB') (S₂ := wit.S) (Ω₂ := Ω)
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := complSyms')
      (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
      (fun e _ => os_stateShrFracSumPhys_evac wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB Γ_symB'
        wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys wit.complSyms σ σ_ghost hΓ_active hΓ_comp)
      (fun e _ => os_rootShrShadowed_evac sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB Γ_symB'
        wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_root e.ℓ_phys wit.complSyms σ σ_ghost hΓ_active hΓ_comp e.hshadow)
    have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (Ω.crateStaticView sc.sglob) wit.Γ Γ_symB' wit.S wit.L env_exec :=
      { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
        symCoherent := hcoh.symCoherent
        symBCoherent := fun s τ' hc => by
          obtain ⟨e, a_l1, heq, hget, hvis, hev⟩ := hcoh.symBCoherent s τ' hc
          have hmem_s : s ∈ Ω.allSyms := by
            rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
            · exact os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hs⟩)
            · exact os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hs⟩))
          exact ⟨e, a_l1, heq, (hΓ_active s hmem_s).trans hget, hvis, hev⟩
        pinCoherent := hcoh.pinCoherent, sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := hcoh.shrLoanSnapEval, resLoanSnapEval := hcoh.resLoanSnapEval }
    have hpin_all' : AllShrRefLoansPinned Ω Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) complSyms' := by
      refine ⟨hpin_all.1, hpin_all.2.1, hpin_all.2.2.1, fun s e hc hg => ?_, hsn_eq ▸ hpin_all.2.2.2.2⟩
      rcases hc with hsΩ | hs_comp
      · have hm := os_symStateContainsSymB_mem_allSyms hsΩ
        exact hpin_all.2.2.2.1 s e (Or.inl hsΩ) ((hΓ_active s hm).symm.trans hg)
      · rw [List.mem_map] at hs_comp
        rcases hs_comp with ⟨s₀, hs₀, rfl⟩
        exact hpin_all.2.2.2.1 s₀ e (Or.inr hs₀) ((hΓ_comp s₀ hs₀).symm.trans hg)
    ihave Hdag' := (InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S
        (fun _ _ => rfl) hsr_d) $$ Hdag0
    let wit' : CharonStateWit sc γt Ω env_exec :=
      { wit with
        Γ_symB := Γ_symB', complSyms := complSyms'
        ledger := ledger', absLedger := absLedger' }
    iexists wit'
    isplitr
    · ipureintro; exact ⟨hnot_mem', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact ⟨hwire, hpin_all', huns⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]
    · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot?
        wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun x v hx s hs => (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs⟩))).symm)
        (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
      iexact Hloc
    isplitl [Han]
    · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun u v hu s hs => (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))).symm)
        (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
      iexact Han
    isplitr; · iexact Hbdp
    isplitl [Hdag']
    · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; · { ipureintro; exact hh }; iexact Hl
    isplitl [HshrDag]
    · iapply (InterpAbsShrDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S
        (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun A hA e he s hs => (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))).symm)
        (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ _ _ _ _ => rfl)).1
      iexact HshrDag
    isplitl [Hled]; · iapply hLedgerTrans; iexact Hled
    isplitl [HabsLed]; · iapply hAbsTrans; iexact HabsLed
    isplitl [Hstat]; · iexact Hstat
    isplitl [Hcomp]
    · iapply (os_complSymsTokBag_evac sc.env.krate wit.L wit.Γ_symB Γ_symB' wit.S γt
        wit.complSyms σ σ_ghost hΓ_comp).1
      iexact Hcomp
    iframe Hlb Hret
  · iintro H
    iexists wit
    isplitr; · ipureintro; exact ⟨hmem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    iexact H

theorem CharonStateInterp_evacuateComplSym
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ : SymId} (hfresh : Ω.SymFresh σ) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜σ ∉ wit'.complSyms⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_evacuateComplSym sc γt γf fr Ω env_exec wit hfresh).trans ?_
  iintro ⟨%wit', %hm, Hb⟩
  iexists wit'; isplitr; · ipureintro; exact hm.1
  iexact Hb

/-! ### 2.3 Locals, `drop_glue`, & Anonymous Slot Focusers -/

theorem CharonStateInterpBody_lupd_local_ownValPlace_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id ba)
            v_sym τ_x pty (wit.llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_lupd_live_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc (E := E) (F := F) Ω hndg hget hty hpty)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_lupd_dead_uninit_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = true) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜wit.llbcLoc x = .bot ∧ sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id ba) pty .bot ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_lupd_dead_uninit_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc (E := E) (F := F) Ω hndg hget hty hpty hskip)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_lupd_live_bot_uninit_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {τ_b τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live (.bot τ_b)))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜wit.llbcLoc x = .bot ∧ sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id ba) pty .bot ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_lupd_live_bot_uninit_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc (E := E) (F := F) Ω hndg hget hty hpty)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_lupd_dropGlueRoot_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} (cfg : DropGlueRootSlotCfg sc.env) (hcfg : sc.dropRoot? = some cfg)
    {ℓ : LLBC.Loan} {v_in : SymVal}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ v_in))) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
          ⌜ℓ = cfg.ptrLoan ∧ wit.llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
            sc.env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
            rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
            0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
            SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
          alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ ∗
          ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
          (wit.L cfg.ptrLoan ↦addr cfg.p_target) ∗
          (∃ v_in_llbc : LLBCVal,
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc 1) v_in cfg.innerSymTy v_in_llbc) ∗
          (∀ (v_in' : SymVal) (v_in_llbc' : LLBCVal) (F_1' : BorShrFracMap) (E' F' : CoPset),
            ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) -∗
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc' -∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_1' v_in' cfg.innerSymTy v_in_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = 1 then F_1' else wit.F_loc y) (some cfg) wit.llbcLoc
                (Ω.setLocal 1 (.live (.borrowMut cfg.ptrLoan v_in'))))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · irevert Hloc; rw [hcfg]; iintro Hloc
    iapply (OwnLocalSlots_dropGlueRoot_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc cfg wit.llbcLoc (E := E) (F := F) Ω hget)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_dropGlueRoot_extract_final
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (cfg : DropGlueRootSlotCfg sc.env) (hcfg : sc.dropRoot? = some cfg)
    {ℓ : LLBC.Loan} {ty_b : SymTy}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ (.bot ty_b)))) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      (∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
        ⌜ℓ = cfg.ptrLoan ∧ wit.llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
          sc.env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
          rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
          0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
          SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
        locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
        (wit.L cfg.ptrLoan ↦addr cfg.p_target) ∗
        cfg.H_ty.deinitPlace cfg.p_target ∗
        ([∗list] p ∈ (Ω.locals.erase 1).toList,
          OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc (some cfg) wit.llbcLoc p.1 p.2)) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · irevert Hloc; rw [hcfg]; iintro Hloc
    iapply (OwnLocalSlots_dropGlueRoot_extract_final sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc cfg wit.llbcLoc Ω hget)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_storageLive_skip
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = true) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc
        (Ω.storageLive x τ_x) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_storageLive_skip sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc hndg hget hty hpty hskip)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_storageLive_fresh
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    {id : AllocId} {ba : Address} {sz : Size} {al : Align} {rty : ResolvedTy}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = false)
    (hres : sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hpos : 0 < ba) (hal : al.isAligned ba = true)
    (hinb : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true)
    (hpres : ∀ y, y ≠ x → FramePreservesLocal fr fr' y) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
      localPlace T fr' x id ba rty.ty sz al -∗
      locOwn (GF := GF) γf (.alloc id) pty .bot -∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc
        (Ω.storageLive x τ_x) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  iintro Hbody #Hloc' Hown
  icases (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1 $$ Hbody with ⟨Hloc, Hrest⟩
  isplitl [Hloc Hown]
  · iapply (OwnLocalSlots_storageLive_fresh sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf
      wit.F_loc wit.llbcLoc hndg hget hty hpty hns hres hlay hpos hal hinb hpres)
      $$ Hloc Hloc' Hown
  · iexact Hrest

theorem CharonStateInterpBody_storageDead_skip_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_x τ_d : SymTy} {pty : PolyTyId} {v_sym : SymVal}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hkill : Ω.killLocal x τ_d = some Ω')
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = true) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      (∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (wit.llbcLoc x) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) v_sym τ_x (wit.llbcLoc x) ∗
        (locOwn (GF := GF) γf (.alloc id) pty .bot -∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot?
            (fun y => if y = x then .bot else wit.llbcLoc y) Ω')) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_storageDead_skip_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc hndg hget hkill hty hpty hskip)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_storageDead_deinit_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_x τ_d : SymTy} {pty : PolyTyId} {v_sym : SymVal}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hkill : Ω.killLocal x τ_d = some Ω')
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = false) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      (∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (wit.llbcLoc x) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) v_sym τ_x (wit.llbcLoc x) ∗
        (∀ fr' : StackFrame (BasicMem T),
          ⌜fr'.locals.get ⟨mkName x⟩ = none ∧ ∀ y, y ≠ x → FramePreservesLocal fr fr' y⌝ -∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot?
            (fun y => if y = x then .bot else wit.llbcLoc y) Ω')) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_storageDead_deinit_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc hndg hget hkill hty hpty hns)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_alloc_anon
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {u : LLBC.Unnamed} (v_sym : SymVal) (τ_u : SymTy) (F_u : BorShrFracMap) (v_llbc : LLBCVal)
    (hnone : Ω.getAnon? u = none) :
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u v_sym τ_u v_llbc -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        (fun w => if w = u then some τ_u else wit.anonTy? w)
        (fun w => if w = u then F_u else wit.F_anon w)
        (fun w => if w = u then v_llbc else wit.llbcAnon w)
        (Ω.setAnon u v_sym) :=
  OwnAnonSlots_alloc_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon
    Ω v_sym τ_u F_u v_llbc hnone

theorem CharonStateInterpBody_focus_anon
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
      ∃ τ_u : SymTy,
        ⌜wit.anonTy? u = some τ_u⌝ ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) v_sym τ_u (wit.llbcAnon u) ∗
        (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_u' : BorShrFracMap),
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u' v_sym' τ_u v_llbc' -∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy?
            (fun w => if w = u then F_u' else wit.F_anon w)
            (fun w => if w = u then v_llbc' else wit.llbcAnon w)
            (Ω.setAnon u v_sym')) :=
  OwnAnonSlots_focus_val sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hsome

theorem CharonStateInterpBody_erase_anon
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
      ∃ τ_u : SymTy,
        ⌜wit.anonTy? u = some τ_u⌝ ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) v_sym τ_u (wit.llbcAnon u) ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) :=
  OwnAnonSlots_erase_plain sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hsome

/-! ### 2.4 Ledgers (`SymHole` & `Abs`), Static Reserve, `LoanPlaceBounds`, & Unsized Array Pin -/

theorem CharonStateInterpBody_endShrLoan_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root) (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    wit.ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        ([∗list] x ∈ rem, x.retTok) ∗
        ((e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
          |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
            ownValPlace sc.env.hκ.toInstCtx γt e.place e.polyTy v' ∗
            (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
            NaPool γt F_na) :=
  LocalShrLoanLedger_endShrLoan_extract wit.ledger hosted hno E F_na hsub

theorem CharonStateInterpBody_activateResBor_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ_root) (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    wit.ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        ([∗list] x ∈ rem, x.retTok) ∗
        (∀ (F_bor : BorShrFracMap) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
           (v_res_llbc : LLBCVal),
          ⌜stateResOnlyFracSum wit.S.ownsSnapFn Ω wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys =
              optQpVal (F_bor.get? [] ℓ_root)⌝ -∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor (.borrowRes ℓ_root ty_b)
            (.ref ρ innerTy .Mut) v_res_llbc -∗
          (e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
          |={E}=> ∃ v' : LLBCVal,
            ⌜ShareRel v' e.pin.valLlbc ∧ v_res_llbc = .borrowRes e.ℓ_phys⌝ ∗
            ownValPlace sc.env.hκ.toInstCtx γt e.place e.polyTy v' ∗
            (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
            NaPool γt F_na) :=
  LocalShrLoanLedger_activateResBor_extract wit.ledger hosted hnoShr E F_na hsub

theorem CharonStateInterpBody_absLedger_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_root : LLBC.Loan} (hosted : AbsHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root) :
    wit.absLedger.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ optQpVal e.q_ret = optQpVal e.q_tot ∧
          (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) :=
  wit.absLedger.extract_of_not_containsBorrowShrRes hosted hno

theorem CharonStateInterpBody_statRes_halve_pinned
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ : LLBC.Loan} {symTy : SymTy}
    {H_p : HiTyRel T GF Eff pc} {a_p : H_p.HiTy} {w_pin : H_p.ShrWit} {u_pin : LLBCVal}
    (hstat : (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ = some symTy) (hpin : wit.S.Pins ℓ H_p a_p w_pin u_pin) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ (q_read : Qp) (wit' : CharonStateWit sc γt Ω env_exec),
        ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired⌝ ∗
        hiLoanShrTok H_p γt q_read ℓ a_p w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  icases StaticShrLoanReserve_halve_pinned wit.statRes hstat hpin $$ Hstat with
    ⟨%q_read, %statRes', Htok, Hstat'⟩
  let wit' : CharonStateWit sc γt Ω env_exec := { wit with statRes := statRes' }
  iexists q_read, wit'
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitl [Htok]; · iexact Htok
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact hextra
  iframe Hsglob Hloc Han Hbdp Hdag HshrDag Hled HabsLed Hstat' Hcomp Hlb Hret

theorem CharonStateInterpBody_loanPlaceBounds_lookup
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_phys : LLBC.Loan} {ty_mr : _root_.MiniRust.Ty} {p : MrPlace}
    (hget : wit.loanTy? ℓ_phys = some ty_mr) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
      (ℓ_phys ↦addr p) -∗
      PlaceInboundsForTy T ty_mr p ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, #Hlb, H16⟩ #Haddr
  ihave #Hinb := (LoanPlaceBounds.lookup (GF := GF) hget) $$ Hlb Haddr
  isplitr; · iexact Hinb
  · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 Hlb H16

theorem CharonStateInterpBody_loanPlaceBounds_insert
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ₀ : LLBC.Loan) (ty₀ : _root_.MiniRust.Ty) (p₀ : MrPlace) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
      (ℓ₀ ↦addr p₀) -∗
      PlaceInboundsForTy T ty₀ p₀ -∗
      CharonStateInterpBody sc γt γf fr Ω env_exec
        { wit with loanTy? := fun ℓ => if ℓ == ℓ₀ then some ty₀ else wit.loanTy? ℓ } := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, #Hlb, H16⟩ #Haddr #Hinb
  ihave #Hlb' := (LoanPlaceBounds.insert (GF := GF) ℓ₀ ty₀ p₀) $$ Hlb Haddr Hinb
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 Hlb' H16

/-- Extend `wit.U` on physical loan `L ℓ_arr` when unsizing `&mut [T; len] → &mut [T]`
    (`unsizeArrayMut`), updating `InterpAbsDag` via R3 `InterpAbsDag_congr_ctx` and
    `UnsizeReadyInv` monotonically from `(harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len))`
    (`0` `∀ wit` premises!). -/
theorem CharonStateInterpBody_registerUnsizedLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ_arr : LLBC.Loan) (len : Nat)
    (harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len)) :
    let U' : LLBC.Loan → Option Nat := fun ℓp => if ℓp == wit.L ℓ_arr then some len else wit.U ℓp
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      CharonStateInterpBody sc γt γf fr Ω env_exec { wit with U := U' } := by
  intro U'
  rcases harr with ⟨e_arr, harr⟩
  unfold CharonStateInterpBody
  iintro ⟨#H1, #H2, #H3, %⟨hwire, hpin_all, hsr_ready, hsl_disj, hlen_u, hlen_same⟩, #H5, Hloc, Han, #Hbdp, Hdag, Hrest⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩, HdagL⟩
  have hsr' : SlotResEraseCoherent sc.ctx wit.slotRes wit.L U' (· ∈ Ω.allLoans) := by
    refine ⟨hsr.1, fun ℓ e₁ e₂ len' hact heq her a₁ a₂ hU' hlen hcast => ?_⟩
    by_cases hhit : wit.L ℓ = wit.L ℓ_arr
    · have hlen_eq : len' = len := by
        simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'; exact hU'.symm
      subst hlen_eq
      cases hU0 : wit.U (wit.L ℓ) with
      | none => exact hsr_ready ℓ e₁ e₂ len' ⟨hact, ℓ_arr, e_arr, len', harr, hhit⟩ hU0 heq her a₁ a₂ hlen hcast
      | some len₀ =>
        have hlen0_eq : len₀ = len' := hlen_u ℓ_arr e_arr len' len₀ harr (hhit ▸ hU0)
        exact hsr.2 ℓ e₁ e₂ len' hact heq her a₁ a₂ (hlen0_eq ▸ hU0) hlen hcast
    · have hU_eq : wit.U (wit.L ℓ) = some len' := by
        dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
      exact hsr.2 ℓ e₁ e₂ len' hact heq her a₁ a₂ hU_eq hlen hcast
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L U' Ω := by
    refine ⟨fun ℓ e₁ e₂ len' hact hU' => hsr_ready ℓ e₁ e₂ len' hact (by
        by_cases hhit : wit.L ℓ = wit.L ℓ_arr
        · simp [U', hhit] at hU'
        · simpa only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] using hU'),
      fun ℓ₀ e₀ len₀ hm₀ hU0 => hsl_disj ℓ₀ e₀ len₀ hm₀ (by
        by_cases hhit : wit.L ℓ₀ = wit.L ℓ_arr
        · simp [U', hhit] at hU0
        · simpa only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] using hU0),
      fun ℓ e₀ len₀ n hm₀ hU' => by
        by_cases hhit : wit.L ℓ = wit.L ℓ_arr
        · simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'
          exact hU'.symm.trans (hlen_same ℓ_arr ℓ e_arr e₀ len len₀ harr hm₀ hhit.symm)
        · have hU0 : wit.U (wit.L ℓ) = some n := by
            dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
          exact hlen_u ℓ e₀ len₀ n hm₀ hU0,
      hlen_same⟩
  have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hlist; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩
    · iexact Hlist
  ihave Hdag0 := hdag_repack $$ HdagL
  ihave Hdag' := (InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S
    (fun _ _ => rfl) hsr' (fun A hA ℓ τ hor ⟨e_sl, hsl⟩ => by
      cases hU0 : wit.U (wit.L ℓ_arr) with
      | some len₀ =>
        have hlen_eq : len₀ = len := hlen_u ℓ_arr e_arr len len₀ harr hU0
        by_cases hhit : wit.L ℓ = wit.L ℓ_arr
        · simp [U', hhit, hU0, hlen_eq]
        · simp only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte]
      | none =>
        have hne : wit.L ℓ ≠ wit.L ℓ_arr := by
          rcases hor with hl | ⟨v, hb, hpt⟩
          · exact (hsl_disj ℓ_arr e_arr len harr hU0 A hA).1 ℓ τ e_sl hl hsl
          · exact (hsl_disj ℓ_arr e_arr len harr hU0 A hA).2 ℓ v τ e_sl hb hpt hsl
        simp only [U', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte])) $$ Hdag0
  isplitr; · iexact H1
  isplitr; · iexact H2
  isplitr; · iexact H3
  isplitr; · ipureintro; exact ⟨hwire, hpin_all, huns'⟩
  isplitr; · iexact H5
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitr; · iexact Hbdp
  isplitl [Hdag']
  · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; · { ipureintro; exact hh }; iexact Hl
  · iexact Hrest

theorem CharonStateInterp_registerUnsizedLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_arr : LLBC.Loan) (len : Nat)
    (harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len)) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω env_exec := by
  refine CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_registerUnsizedLoan sc γt γf fr Ω env_exec wit ℓ_arr len harr).trans
      (CharonStateInterp_intro _)

private theorem os_ownsSnap_false_of_get?_none {S : ShrLoanPin T GF Eff pc} {ℓ : LLBC.Loan}
    (h : S.get? ℓ = none) : S.ownsSnapFn ℓ = false := by
  simp [ShrLoanPin.ownsSnapFn, h]

private theorem os_valShrFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ)) →
      valShrFracSum o₁ L F ℓ_phys v = valShrFracSum o₂ L F ℓ_phys v := by
  intro v ho; induction v using SymVal.ind generalizing F with
  | loanShr ℓ snap ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]
    split
    · rfl
    · exact ih F.atInner (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
  | box inner ih | borrowMut _ inner ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih F.atInner (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hm : ∀ f ∈ fs, ∀ ℓ, f.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ) := fun f hf ℓ h =>
      ho ℓ (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h⟩)
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valShrFracSum o₁ L F' ℓ_phys g = valShrFracSum o₂ L F' ℓ_phys g) →
        valShrFracSumList o₁ L F ℓ_phys k gs = valShrFracSumList o₂ L F ℓ_phys k gs from
      this 0 fs fun g hg F' => ih g hg F' (hm g hg)
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ihg => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def]

private theorem os_valResFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ)) →
      valResFracSum o₁ L F ℓ_phys v = valResFracSum o₂ L F ℓ_phys v := by
  intro v ho; induction v using SymVal.ind generalizing F with
  | loanShr ℓ snap ih =>
    rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]
    split
    · rfl
    · exact ih F.atInner (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
  | box inner ih | borrowMut _ inner ih =>
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    exact ih F.atInner (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hm : ∀ f ∈ fs, ∀ ℓ, f.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ) := fun f hf ℓ h =>
      ho ℓ (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h⟩)
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valResFracSum o₁ L F' ℓ_phys g = valResFracSum o₂ L F' ℓ_phys g) →
        valResFracSumList o₁ L F ℓ_phys k gs = valResFracSumList o₂ L F ℓ_phys k gs from
      this 0 fs fun g hg F' => ih g hg F' (hm g hg)
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]
    | cons g gs ihg => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _ => rw [valResFracSum.eq_def, valResFracSum.eq_def]

private theorem os_containsLoanShr_imp_hasLoans_false {v : SymVal} (h : v.hasLoans = false) (ℓ : LLBC.Loan) :
    v.containsLoanShr ℓ = false := by
  induction v using SymVal.ind with
  | loanShr _ _ _ => simp [SymVal.hasLoans] at h
  | box _ ih | borrowMut _ _ ih => simp [SymVal.hasLoans] at h; simpa [SymVal.containsLoanShr] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasLoans, List.any_eq_false] at h
    rw [SymVal.containsLoanShr, List.any_eq_false]; intro ⟨f, hf⟩ _
    dsimp only; have hih := ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
    simp [hih]
  | _ => simp [SymVal.containsLoanShr]

private theorem os_valSymBShrFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ)) →
      valSymBShrFracSum o₁ Γ_symB L ℓ_phys v = valSymBShrFracSum o₂ Γ_symB L ℓ_phys v := by
  intro v ho; induction v using SymVal.ind with
  | symB σ _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    cases Γ_symB.get? σ with
    | none => rfl
    | some e =>
      exact os_valShrFracSum_congr_ownsSnap o₁ o₂ L e.fracMap ℓ_phys e.valSym
        (fun ℓ h => by have hf := os_containsLoanShr_imp_hasLoans_false e.noLoans ℓ; rw [hf] at h; cases h)
  | loanShr ℓ snap ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]
    split
    · rfl
    · exact ih (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
  | box inner ih | borrowMut _ inner ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    exact ih (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hm : ∀ f ∈ fs, ∀ ℓ, f.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ) := fun f hf ℓ h =>
      ho ℓ (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h⟩)
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    suffices ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum o₁ Γ_symB L ℓ_phys g = valSymBShrFracSum o₂ Γ_symB L ℓ_phys g) →
        valSymBShrFracSumList o₁ Γ_symB L ℓ_phys gs = valSymBShrFracSumList o₂ Γ_symB L ℓ_phys gs from
      this fs fun g hg => ih g hg (hm g hg)
    intro gs hih; induction gs with
    | nil => rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
    | cons g gs ihg => rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _), ihg (fun z hz => hih z (.tail _ hz))]
  | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]

private theorem os_absEntries_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, ∀ ℓ, e.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ)) →
      absEntriesShrFracSum o₁ L es fs ℓ_phys = absEntriesShrFracSum o₂ L es fs ℓ_phys ∧
      absEntriesSymBShrFracSum o₁ Γ_symB L es fs ℓ_phys = absEntriesSymBShrFracSum o₂ Γ_symB L es fs ℓ_phys ∧
      absEntriesResFracSum o₁ L es fs ℓ_phys = absEntriesResFracSum o₂ L es fs ℓ_phys
  | [], _, _ | _, [], _ => by simp [absEntriesShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
  | e :: es, f :: fs, ho => by
    have ih := os_absEntries_congr_ownsSnap o₁ o₂ Γ_symB L ℓ_phys es fs (fun g hg => ho g (.tail _ hg))
    rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_cons,
        absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons,
        absEntriesResFracSum_cons, absEntriesResFracSum_cons, ih.1, ih.2.1, ih.2.2]
    have he := ho e (.head _)
    refine ⟨congrArg (· + _) ?_, congrArg (· + _) ?_, congrArg (· + _) ?_⟩
    · cases e with
      | borrowMut _ v =>
        cases f with
        | none | shr _ => cases v <;> rfl
        | sub F_in =>
          cases v with
          | ignored _ => rfl
          | _ =>
            dsimp only [absEntryFracVal]
            exact os_valShrFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys _
              (fun ℓ h => he ℓ (by simpa [AbsProjEntry.containsLoanShr] using h))
      | loanShr ℓ snap =>
        cases f with
        | none | shr _ => rfl
        | sub F_in =>
          dsimp only [absEntryFracVal]; rw [he ℓ (by simp [AbsProjEntry.containsLoanShr])]
          split; · rfl
          · exact os_valShrFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys snap
              (fun ℓ' h => he ℓ' (by simp [AbsProjEntry.containsLoanShr, h]))
      | _ => cases f <;> rfl
    · cases e with
      | borrowMut _ v =>
        cases f with
        | none | shr _ => cases v <;> rfl
        | sub _ =>
          cases v with
          | ignored _ => rfl
          | _ =>
            dsimp only [absEntrySymBShrFracVal]
            exact os_valSymBShrFracSum_congr_ownsSnap o₁ o₂ Γ_symB L ℓ_phys _
              (fun ℓ h => he ℓ (by simpa [AbsProjEntry.containsLoanShr] using h))
      | loanShr ℓ snap =>
        cases f with
        | none | shr _ => rfl
        | sub _ =>
          dsimp only [absEntrySymBShrFracVal]; rw [he ℓ (by simp [AbsProjEntry.containsLoanShr])]
          split; · rfl
          · exact os_valSymBShrFracSum_congr_ownsSnap o₁ o₂ Γ_symB L ℓ_phys snap
              (fun ℓ' h => he ℓ' (by simp [AbsProjEntry.containsLoanShr, h]))
      | _ => cases f <;> rfl
    · cases e with
      | borrowMut _ v =>
        cases f with
        | none | shr _ => cases v <;> rfl
        | sub F_in =>
          cases v with
          | ignored _ => rfl
          | _ =>
            dsimp only [absEntryResFracVal]
            exact os_valResFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys _
              (fun ℓ h => he ℓ (by simpa [AbsProjEntry.containsLoanShr] using h))
      | loanShr ℓ snap =>
        cases f with
        | none | shr _ => rfl
        | sub F_in =>
          dsimp only [absEntryResFracVal]; rw [he ℓ (by simp [AbsProjEntry.containsLoanShr])]
          split; · rfl
          · exact os_valResFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys snap
              (fun ℓ' h => he ℓ' (by simp [AbsProjEntry.containsLoanShr, h]))
      | _ => cases f <;> rfl

private theorem os_containsSymB_of_ovsAbsEntryContainsSymB (e : AbsProjEntry) (σ : SymId)
    (h : ovsAbsEntryContainsSymB e σ = true) : e.containsSymB σ = true := by
  cases e <;> simp only [ovsAbsEntryContainsSymB, AbsProjEntry.containsSymB] at h ⊢ <;>
    first | exact h | cases h

/-- First-time or cached materialization of a `'static` literal loan `ℓ ∈ Ω.staticLoans`:
    - When already `.pinned` in `wit.statRes`, halves `q_res` in 0 steps (`S' = wit.S`).
    - When `.unmaterialized` (`wit.S.get? ℓ = none`), materializes via `StaticShrLoanReserve_lookup_or_pin`
      and transports all remaining `CharonStateInterpBody` conjuncts across `S' := wit.S.insert ℓ ...`. -/
theorem CharonStateInterpBody_statRes_lookup_or_pin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ : LLBC.Loan} {symTy : SymTy} (hstat : (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      |={⊤}=> ∃ (S' : ShrLoanPin T GF Eff pc) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp)
        (wit' : CharonStateWit sc γt Ω env_exec),
        ⌜wit'.S = S' ∧ eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ S'.Pins ℓ eg.H eg.hiVal w_pin u_pin ∧
          (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = wit.S.get? ℓ') ∧
          (∀ ℓ' H' a' w' u', wit.S.Pins ℓ' H' a' w' u' → S'.Pins ℓ' H' a' w' u') ∧
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  obtain ⟨x, hx_mem, hx⟩ := wit.statRes.covers ℓ symTy hstat
  have hL_id : wit.L ℓ = ℓ := by
    have hstL := wit.statRes.staticL x hx_mem
    rwa [hx] at hstL
  rcases x with ⟨⟨ℓ₀, τ₀⟩, entry⟩; dsimp only at hx; cases hx
  cases entry with
  | pinned eg hmem hloan hsym w_pin u_pin _ hpin =>
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
    icases StaticShrLoanReserve_halve_pinned wit.statRes hstat hpin $$ Hstat with
      ⟨%q_read, %statRes', Htok, Hstat'⟩
    imodintro
    let wit' : CharonStateWit sc γt Ω env_exec := { wit with statRes := statRes' }
    iexists wit.S, eg, w_pin, u_pin, q_read, wit'
    isplitr
    · ipureintro; exact ⟨rfl, hmem, hloan, hsym, hL_id, hpin, (fun _ _ => rfl), fun _ _ _ _ _ h => h,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    isplitl [Htok]; · iexact Htok
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact hextra
    iframe Hsglob Hloc Han Hbdp Hdag HshrDag Hled HabsLed Hstat' Hcomp Hlb Hret
  | unmaterialized eg₀ _ _ _ hunp =>
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hlist; unfold InterpAbsDag; isplitr
      · ipureintro; exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      · iexact Hlist
    ihave Hdag0 := hdag_repack $$ HdagL
    have hne_pin : ∀ {ℓ'}, (wit.S.get? (wit.L ℓ')).isSome = true → wit.L ℓ' ≠ ℓ := fun hp heq => by
      rw [heq, hunp] at hp; cases hp
    have hloc_fr : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ ℓ', wit.L ℓ' = ℓ →
        v.containsLoanShr ℓ' = false ∧ v.containsBorrowShrRes ℓ' = false := fun x v hx ℓ' heq =>
      ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.1 x v hx ℓ' (Or.inl h)) heq,
       Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.1 x v hx ℓ' (Or.inr h)) heq⟩
    have han_fr : ∀ u v, Ω.getAnon? u = some v → ∀ ℓ', wit.L ℓ' = ℓ →
        v.containsLoanShr ℓ' = false ∧ v.containsBorrowShrRes ℓ' = false := fun u v hu ℓ' heq =>
      ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.1 u v hu ℓ' (Or.inl h)) heq,
       Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.1 u v hu ℓ' (Or.inr h)) heq⟩
    have habs_fr : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ',
        (e.containsLoanShr ℓ' = true ∨ e.containsBorrowShrRes ℓ' = true) → wit.L ℓ' ≠ ℓ :=
      fun A hA e he ℓ' hlr => hne_pin (hpin_all.2.2.1 A hA e he ℓ' hlr)
    have hsb_fr : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
        (∀ ℓ', wit.L ℓ' = ℓ → e.valSym.containsBorrowShrRes ℓ' = false) ∧
        (∀ v_in F_in ℓ', e.innerSnap? = some (v_in, F_in) → wit.L ℓ' = ℓ →
          v_in.containsLoanShr ℓ' = false ∧ v_in.containsBorrowShrRes ℓ' = false) := fun σ e hc hg =>
      ⟨fun ℓ' heq => Bool.eq_false_iff.mpr fun h => hne_pin ((hpin_all.2.2.2.1 σ e hc hg).1 ℓ' h) heq,
       fun v_in F_in ℓ' hsn heq =>
        ⟨Bool.eq_false_iff.mpr fun h => hne_pin ((hpin_all.2.2.2.1 σ e hc hg).2 v_in F_in ℓ' hsn (Or.inl h)) heq,
         Bool.eq_false_iff.mpr fun h => hne_pin ((hpin_all.2.2.2.1 σ e hc hg).2 v_in F_in ℓ' hsn (Or.inr h)) heq⟩⟩
    have hled_fr : ∀ e ∈ wit.ledger.entries, ∀ ℓ', wit.L ℓ' = ℓ →
        e.snap.containsLoanShr ℓ' = false ∧ e.snap.containsBorrowShrRes ℓ' = false := fun e he ℓ' heq =>
      ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ' (Or.inl h)) heq,
       Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ' (Or.inr h)) heq⟩
    imod (StaticShrLoanReserve_lookup_or_pin wit.statRes hstat (fun _ => hlit)) $$
      [Hstat] with ⟨%S', %eg, %w_pin, %u_pin, %q_read, %statRes', %⟨hmem, rfl, hsym, hpin', hS'_ne, hS'_mono⟩, Htok, Hstat'⟩
    · iframe Hsglob Hstat
    have hS_snap : ∀ ℓ', wit.L ℓ' ≠ eg.staticLoan → S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') :=
      fun _ hne => hS'_ne _ hne
    have hloc_S : ∀ x v, Ω.getLocal? x = some (.live v) →
        ∀ ℓ', (v.containsLoanShr ℓ' = true ∨ v.containsBorrowShrRes ℓ' = true) →
          S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') := fun x v hx ℓ' hlr => by
      apply hS_snap; intro heq; have hf := hloc_fr x v hx ℓ' heq; rcases hlr with h1 | h2 <;> simp_all
    have han_S : ∀ u v, Ω.getAnon? u = some v →
        ∀ ℓ', (v.containsLoanShr ℓ' = true ∨ v.containsBorrowShrRes ℓ' = true) →
          S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') := fun u v hu ℓ' hlr => by
      apply hS_snap; intro heq; have hf := han_fr u v hu ℓ' heq; rcases hlr with h1 | h2 <;> simp_all
    have habs_S : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ',
        (e.containsLoanShr ℓ' = true ∨ e.containsBorrowShrRes ℓ' = true) →
          S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') := fun A hA e he ℓ' hlr =>
      hS_snap ℓ' (habs_fr A hA e he ℓ' hlr)
    have hsb_ext : ∀ P : SymId → Prop,
        (∀ σ e, P σ → wit.Γ_symB.get? σ = some e →
          ∀ ℓ', wit.L ℓ' = eg.staticLoan → e.valSym.containsBorrowShrRes ℓ' = false) →
        ∀ σ entry, P σ → wit.Γ_symB.get? σ = some entry →
          (∀ ℓ', entry.valSym.containsLoan ℓ' = true → wit.L ℓ' = wit.L ℓ') ∧
          (∀ σ', entry.valSym.containsSym σ' = true → wit.Γ.get? σ' = wit.Γ.get? σ') ∧
          (∀ ℓ', (entry.valSym.containsLoanShr ℓ' = true ∨ entry.valSym.containsBorrowShrRes ℓ' = true) →
            S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ')) := fun P hP σ entry hs hg =>
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ' hlr => by
        apply hS_snap; intro heq
        rcases hlr with h1 | h2
        · have hl := os_containsLoanShr_imp_hasLoans_false entry.noLoans ℓ'; rw [hl] at h1; cases h1
        · have hb := hP σ entry hs hg ℓ' heq; rw [hb] at h2; cases h2⟩
    have hsb_in : ∀ P : SymId → Prop,
        (∀ σ e, P σ → wit.Γ_symB.get? σ = some e → ∀ v_in F_in ℓ',
          e.innerSnap? = some (v_in, F_in) → wit.L ℓ' = eg.staticLoan →
          v_in.containsLoanShr ℓ' = false ∧ v_in.containsBorrowShrRes ℓ' = false) →
        ∀ σ entry v_in F_in, P σ → wit.Γ_symB.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
          (∀ ℓ', v_in.containsLoan ℓ' = true → wit.L ℓ' = wit.L ℓ') ∧
          (∀ ℓ', (v_in.containsLoanShr ℓ' = true ∨ v_in.containsBorrowShrRes ℓ' = true) →
            S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ')) := fun P hP σ entry v_in F_in hs hg hsn =>
      ⟨fun _ _ => rfl, fun ℓ' hlr => by
        apply hS_snap; intro heq
        have hf := hP σ entry hs hg v_in F_in ℓ' hsn heq
        rcases hlr with h1 | h2 <;> simp_all⟩
    have ho_eq_val : ∀ v : SymVal,
        (∀ ℓ', wit.L ℓ' = eg.staticLoan → v.containsLoanShr ℓ' = false) →
        ∀ ℓ', v.containsLoanShr ℓ' = true → S'.ownsSnapFn (wit.L ℓ') = wit.S.ownsSnapFn (wit.L ℓ') :=
      fun v hv ℓ' hc => by
        have hne : wit.L ℓ' ≠ eg.staticLoan := fun heq => by rw [hv ℓ' heq] at hc; cases hc
        simp [ShrLoanPin.ownsSnapFn, hS_snap ℓ' hne]
    have ho_eq_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ',
        e.containsLoanShr ℓ' = true → S'.ownsSnapFn (wit.L ℓ') = wit.S.ownsSnapFn (wit.L ℓ') :=
      fun A hA e he ℓ' hc => by
        have hne : wit.L ℓ' ≠ eg.staticLoan := habs_fr A hA e he ℓ' (Or.inl hc)
        simp [ShrLoanPin.ownsSnapFn, hS_snap ℓ' hne]
    have hphys_gen : ∀ (o₁ o₂ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) ℓ_phys,
        (∀ v : SymVal, (∀ ℓ', wit.L ℓ' = eg.staticLoan → v.containsLoanShr ℓ' = false) →
          ∀ ℓ', v.containsLoanShr ℓ' = true → o₁ (L₀ ℓ') = o₂ (L₀ ℓ')) →
        (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ', e.containsLoanShr ℓ' = true → o₁ (L₀ ℓ') = o₂ (L₀ ℓ')) →
        stateShrFracSumPhys o₁ sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys o₂ sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms := by
      intro o₁ o₂ L₀ ℓ_phys hv_eq ha_eq; unfold stateShrFracSumPhys
      have hloc : (Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₁ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys v)).sum =
          (Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₂ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys v)).sum := by
        refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm; dsimp only
          rw [os_valShrFracSum_congr_ownsSnap _ _ L₀ (wit.F_loc x) ℓ_phys v (hv_eq v fun ℓ' h => (hloc_fr x v hx ℓ' h).1),
              os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB L₀ ℓ_phys v (hv_eq v fun ℓ' h => (hloc_fr x v hx ℓ' h).1)]
      have han : (Ω.anons.toList.map (fun p => valShrFracSum o₁ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys p.2)).sum =
          (Ω.anons.toList.map (fun p => valShrFracSum o₂ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys p.2)).sum := by
        refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm; dsimp only
        rw [os_valShrFracSum_congr_ownsSnap _ _ L₀ (wit.F_anon u) ℓ_phys v (hv_eq v fun ℓ' h => (han_fr u v hu ℓ' h).1),
            os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB L₀ ℓ_phys v (hv_eq v fun ℓ' h => (han_fr u v hu ℓ' h).1)]
      have habs : (Ω.abs.map (fun A => absEntriesShrFracSum o₁ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₁ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum =
          (Ω.abs.map (fun A => absEntriesShrFracSum o₂ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₂ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum := by
        refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
        have h1 := os_absEntries_congr_ownsSnap o₁ o₂ wit.Γ_symB L₀ ℓ_phys A.entries (wit.F_abs A.id) (ha_eq A hA)
        rw [h1.1, h1.2.1]
      change ((Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₁ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys v)).sum +
          (Ω.anons.toList.map (fun p => valShrFracSum o₁ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys p.2)).sum) +
          (Ω.abs.map (fun A => absEntriesShrFracSum o₁ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₁ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum +
          complSymsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys wit.complSyms =
        ((Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₂ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys v)).sum +
          (Ω.anons.toList.map (fun p => valShrFracSum o₂ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys p.2)).sum) +
          (Ω.abs.map (fun A => absEntriesShrFracSum o₂ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₂ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum +
          complSymsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys wit.complSyms
      rw [hloc, han, habs]
    have hphys_eq : ∀ ℓ_phys,
        stateShrFracSumPhys S'.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms :=
      fun ℓ_phys => hphys_gen S'.ownsSnapFn wit.S.ownsSnapFn wit.L ℓ_phys ho_eq_val ho_eq_abs
    have hsh_tr : ∀ ℓ_root ℓ_phys,
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
        RootShrShadowed sc.env.krate S'.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
      intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
      refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, hcp⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
      · rw [os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB wit.L ℓ_phys v (ho_eq_val v fun ℓ' h => (hloc_fr x v hx ℓ' h).1)]; exact hl x v hx
      · rw [os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB wit.L ℓ_phys v (ho_eq_val v fun ℓ' h => (han_fr u v hu ℓ' h).1)]; exact ha u v hu
      · rw [(os_absEntries_congr_ownsSnap S'.ownsSnapFn wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys A.entries (wit.F_abs A.id) (ho_eq_abs A hA)).2.1]; exact hab A hA
      · rw [show stateShrFracSumSym (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms =
            stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from
          hphys_gen (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v ho_eq_val ho_eq_abs]
        exact hs ℓ_v hne hL
      · rw [show stateResOnlyFracSum (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v =
            stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v from by
          unfold stateResOnlyFracSum; congr 1
          · congr 1
            · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
              cases s with | dead _ => rfl | live v =>
                exact os_valResFracSum_congr_ownsSnap _ _ id (wit.F_loc x) ℓ_v v (ho_eq_val v fun ℓ' h => (hloc_fr x v ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm) ℓ' h).1)
            · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm =>
                os_valResFracSum_congr_ownsSnap _ _ id (wit.F_anon u) ℓ_v v (ho_eq_val v fun ℓ' h => (han_fr u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm) ℓ' h).1)
          · refine os_rat_sum_eq Ω.abs _ _ fun A hA =>
              (os_absEntries_congr_ownsSnap (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
                wit.Γ_symB id ℓ_v A.entries (wit.F_abs A.id) (ho_eq_abs A hA)).2.2]
        exact hr ℓ_v hne hL
    obtain ⟨ledger', hLedTrans, hsn_eq⟩ := os_localLedger_transport wit.ledger
      (fun e he =>
        have hne_p : e.ℓ_phys ≠ eg.staticLoan := fun hp => by have hS := e.hS; rw [hp, hunp] at hS; cases hS
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
          ownSnapRel := e.ownSnapRel, hosted := e.hosted, hL := e.hL
          hS := (hS'_ne e.ℓ_phys hne_p).trans e.hS
          hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
          hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand
          ownSnapToFrac := fun L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hS1 v' =>
            e.ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 (fun ℓ' hlr =>
              (hS1 ℓ' hlr).trans (hS_snap ℓ' fun heq => by
                have hf := hled_fr e he ℓ' heq
                rcases hlr with h1 | h2 <;> simp_all)) v' })
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    obtain ⟨absLedger', hAbsTrans⟩ := wit.absLedger.transport_congr
      (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := S') (Ω₂ := Ω)
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
      (fun _ h => h) (fun e _ => e.hL)
      (fun e _ => (hS'_ne e.ℓ_phys (fun hp => by have hS := e.hS; rw [hp, hunp] at hS; cases hS)).trans e.hS)
      (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
      (fun e _ => hphys_eq e.ℓ_phys) (fun e _ => hsh_tr e.ℓ_root e.ℓ_phys e.hshadow)
    have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB S' wit.L env_exec :=
      { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
        symCoherent := hcoh.symCoherent, symBCoherent := hcoh.symBCoherent
        pinCoherent := fun ℓ_r sn H_r a_r w_r u_r ⟨h_r, hr_r⟩ hp_r => by
          have hne : wit.L ℓ_r ≠ eg.staticLoan := fun heq => by
            rcases h_r with ⟨x, C⟩ | ⟨u, C⟩
            · simp only [SymHole.read?] at hr_r; cases hx : Ω.getLocal? x <;> simp [hx] at hr_r
              rename_i s; cases s <;> simp at hr_r; rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr_r
              have hc0 := os_extract_containsLoanShr_false C (.loanShr ℓ_r sn) (hr_r ▸ (hloc_fr x v₀ hx ℓ_r heq).1)
              simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc0; exact hc0.1 rfl
            · simp only [SymHole.read?] at hr_r; cases hu : Ω.getAnon? u <;> simp [hu] at hr_r
              rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr_r
              have hc0 := os_extract_containsLoanShr_false C (.loanShr ℓ_r sn) (hr_r ▸ (han_fr u v₀ hu ℓ_r heq).1)
              simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc0; exact hc0.1 rfl
          unfold ShrLoanPin.Pins at hp_r; rw [hS_snap ℓ_r hne] at hp_r
          exact hcoh.pinCoherent ℓ_r sn H_r a_r w_r u_r ⟨h_r, hr_r⟩ hp_r
        sglobCoherent := hcoh.sglobCoherent, shrLoanSnapEval := hcoh.shrLoanSnapEval, resLoanSnapEval := hcoh.resLoanSnapEval }
    ihave Hdag' := (InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S S'
      (fun _ _ => rfl) hsr_d) $$ Hdag0
    have hpin_all' : AllShrRefLoansPinned Ω wit.Γ_symB S' wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
      have hmonoS : ∀ ℓp, (wit.S.get? ℓp).isSome = true → (S'.get? ℓp).isSome = true := fun ℓp h0 => by
        have hne : ℓp ≠ eg.staticLoan := fun h => by rw [h, hunp] at h0; cases h0
        rwa [hS'_ne ℓp hne]
      exact hsn_eq ▸ hpin_all.mono_S hmonoS
    imodintro
    let wit' : CharonStateWit sc γt Ω env_exec :=
      { wit with S := S', ledger := ledger', absLedger := absLedger', statRes := statRes' }
    iexists S', eg, w_pin, u_pin, q_read, wit'
    isplitr
    · ipureintro; exact ⟨rfl, hmem, rfl, hsym, hL_id, hpin', hS'_ne, hS'_mono,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    isplitl [Htok]; · iexact Htok
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact ⟨hwire, hpin_all', huns⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]
    · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot?
        wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ => rfl)
        (fun x v hx σ entry hs hg =>
          have hh := hsb_ext (fun s => Ω.containsSymB s)
            (fun s e₀ hs₀ hg₀ => (hsb_fr s e₀ (Or.inl hs₀) hg₀).1)
            σ entry (Or.inl ⟨x, v, hx, hs⟩) hg
          ⟨hh.1, hh.2.1, fun ℓ' hlr => (hh.2.2 ℓ' hlr).symm⟩)
        (fun x v hx ℓ' hlr => (hloc_S x v hx ℓ' hlr).symm) (fun _ _ _ _ => rfl)).1
      iexact Hloc
    isplitl [Han]
    · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun u v hu σ entry hs hg =>
          have hh := hsb_ext (fun s => Ω.containsSymB s)
            (fun s e₀ hs₀ hg₀ => (hsb_fr s e₀ (Or.inl hs₀) hg₀).1)
            σ entry (Or.inr (Or.inl ⟨u, v, hu, hs⟩)) hg
          ⟨hh.1, hh.2.1, fun ℓ' hlr => (hh.2.2 ℓ' hlr).symm⟩)
        (fun u v hu ℓ' hlr => (han_S u v hu ℓ' hlr).symm) (fun _ _ _ _ => rfl)).1
      iexact Han
    isplitr; · iexact Hbdp
    isplitl [Hdag']
    · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; · { ipureintro; exact hh }; iexact Hl
    isplitl [HshrDag]
    · iapply (InterpAbsShrDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S S'
        (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun A hA e he σ entry hs hg =>
          have hh := hsb_ext (fun s => Ω.containsSymB s)
            (fun s e₀ hs₀ hg₀ => (hsb_fr s e₀ (Or.inl hs₀) hg₀).1)
            σ entry (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, os_containsSymB_of_ovsAbsEntryContainsSymB e σ hs⟩⟩)) hg
          ⟨hh.1, hh.2.1, fun ℓ' hlr => (hh.2.2 ℓ' hlr).symm⟩)
        (fun A hA e he σ entry v_in F_in hs hg hsn =>
          have hh := hsb_in (fun s => Ω.containsSymB s)
            (fun s e₀ hs₀ hg₀ => (hsb_fr s e₀ (Or.inl hs₀) hg₀).2)
            σ entry v_in F_in (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, os_containsSymB_of_ovsAbsEntryContainsSymB e σ hs⟩⟩)) hg hsn
          ⟨hh.1, fun ℓ' hlr => (hh.2 ℓ' hlr).symm⟩)
        (fun A hA e he ℓ' hlr => (habs_S A hA e he ℓ' hlr).symm)).1
      iexact HshrDag
    isplitl [Hled]; · iapply hLedTrans; iexact Hled
    isplitl [HabsLed]; · iapply hAbsTrans; iexact HabsLed
    isplitl [Hstat']; · iexact Hstat'
    isplitl [Hcomp]
    · iapply (ComplSymsTokBag_congr_env sc.env.krate γt wit.complSyms
        (fun _ _ => rfl)
        (fun σ hσ entry hg ℓ' hb => ⟨rfl, (hsb_ext (· ∈ wit.complSyms)
          (fun s e₀ hs₀ hg₀ => (hsb_fr s e₀ (Or.inr hs₀) hg₀).1) σ entry hσ hg).2.2 ℓ' (Or.inr hb) |>.symm⟩)
        (fun σ hσ entry v_in F_in hg hsn ℓ' hb => ⟨rfl, (hsb_in (· ∈ wit.complSyms)
          (fun s e₀ hs₀ hg₀ => (hsb_fr s e₀ (Or.inr hs₀) hg₀).2) σ entry v_in F_in hσ hg hsn).2 ℓ' (Or.inr hb) |>.symm⟩)).1
      iexact Hcomp
    iframe Hlb Hret

/-- Unsealed-output static global lookup/pin (`[P2-1]`), exposing `wit'.L ℓ = ℓ` and `wit'.S.Pins` before re-sealing. -/
theorem CharonStateInterp_statRes_lookup_or_pin_with_pins (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ wit'.S.Pins ℓ eg.H eg.hiVal w_pin u_pin⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  refine CharonStateInterp_elim fun wit => (CharonStateInterpBody_statRes_lookup_or_pin sc γt γf fr Ω env_exec wit hstat hlit).trans ?_
  iintro H; imod H with ⟨%S', %eg, %w_pin, %u_pin, %q_read, %wit', %hm, Htok, Hb⟩
  imodintro; iexists wit', eg, w_pin, u_pin, q_read
  rcases hm with ⟨hS_eq, hmem, hloan, hsym, hL_id, hpin, _⟩
  isplitr; · ipureintro; exact ⟨hmem, hloan, hsym, hL_id, hS_eq ▸ hpin⟩
  isplitl [Htok]; · iexact Htok
  iexact Hb

/-- Direct `OwnValLoanFrac` static-borrow producer (`EvalRval.refSharedStatic` / `constRefGlobal` / `constStr`, `[P2-1]`). -/
theorem CharonStateInterp_statRes_borrowShr (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy} (ρ : RegionVar) (innerTy : SymTy)
    (hstat : (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ wit'.S.Pins ℓ eg.H eg.hiVal w_pin u_pin⌝ ∗
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (BorShrFracMap.const q_read) (.borrowShr ℓ symTy) (.ref ρ innerTy .Shared) (.borrowShr ℓ) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  refine (CharonStateInterp_statRes_lookup_or_pin_with_pins sc γt γf fr Ω env_exec hstat hlit).trans ?_
  iintro H; imod H with ⟨%wit', %eg, %w_pin, %u_pin, %q_read, %⟨hmem, hloan, hsym, hL_id, hpin⟩, Htok, Hb⟩
  imodintro; iexists wit', eg, w_pin, u_pin, q_read
  isplitr; · ipureintro; exact ⟨hmem, hloan, hsym, hL_id, hpin⟩
  isplitl [Htok]
  · have hpin_L : wit'.S.Pins (wit'.L ℓ) eg.H eg.hiVal w_pin u_pin := by rwa [hL_id]
    have hnat := OwnValLoanFrac_borrowShr_of_native sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
      (BorShrFracMap.const q_read) ℓ symTy ρ innerTy (q := q_read) (by simp [BorShrFracMap.const]) hpin_L
    rw [hL_id] at hnat; iapply hnat; dsimp only [ShrLoanPinEntry.tokOf]; iexact Htok
  · iexact Hb

/-- Convenience wrapper keyed directly by `(hsglob : sc.sglobSig gid = some entry)` (`[P1-3]`/`[P2-1]`). -/
theorem CharonStateInterp_sglobSig_lookup_or_pin_with_pins (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {gid : GlobalDeclId}
    {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx} (hsglob : sc.sglobSig gid = some entry)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = entry.loanId → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = entry.loanId ∧ eg.symTy = entry.symTy ∧
          wit'.L entry.loanId = entry.loanId ∧ wit'.S.Pins entry.loanId eg.H eg.hiVal w_pin u_pin⌝ ∗
        hiLoanShrTok eg.H γt q_read entry.loanId eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  refine CharonStateInterp_elim fun wit => ?_
  iintro Hbody
  have hpure : CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ⌜(Ω.crateStaticView sc.sglob).getStaticLoan? entry.loanId = some entry.symTy⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
    unfold CharonStateInterpBody; iintro ⟨%hwf, %hcoh, Hrest⟩
    isplitr; · ipureintro; exact (hcoh.staticSigValid gid entry hsglob).1
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    iexact Hrest
  icases hpure $$ Hbody with ⟨%hstat, Hbody⟩
  ihave Hres := (CharonStateInterpBody_statRes_lookup_or_pin sc γt γf fr Ω env_exec wit hstat hlit) $$ Hbody
  imod Hres with ⟨%S', %eg, %w_pin, %u_pin, %q_read, %wit', %hm, Htok, Hb⟩
  imodintro; iexists wit', eg, w_pin, u_pin, q_read
  rcases hm with ⟨hS_eq, hmem, hloan, hsym, hL_id, hpin, _⟩
  isplitr; · ipureintro; exact ⟨hmem, hloan, hsym, hL_id, hS_eq ▸ hpin⟩
  isplitl [Htok]; · iexact Htok
  iexact Hb

theorem CharonStateInterp_statRes_lookup_or_pin (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (eg : StaticGlobalEntry T GF Eff pc) (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterp sc γt γf fr Ω env_exec := by
  refine (CharonStateInterp_statRes_lookup_or_pin_with_pins sc γt γf fr Ω env_exec hstat hlit).trans ?_
  iintro H; imod H with ⟨%wit', %eg, %w_pin, %u_pin, %q_read, %⟨hmem, hloan, hsym, _, _⟩, Htok, Hb⟩
  imodintro; iexists eg, w_pin, u_pin, q_read
  isplitr; · ipureintro; exact ⟨hmem, hloan, hsym⟩
  isplitl [Htok]; · iexact Htok
  iapply (CharonStateInterp_intro wit'); iexact Hb

end ZeroUnfoldAPI

end Aeneas.IrisWP