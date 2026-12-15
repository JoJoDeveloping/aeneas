/-
  Phase-2 State Interpretation Core & Shared-Loan Ledgers
  (`Aeneas.IrisWP.OwnStateLedgerCore`, Milestone `M47` Part 1a / Phase 2).
  Contains `LoanPlaceBounds`, `AbsShrLoanLedger`, `CharonWireCoherent`, `AllShrRefLoansPinned`,
  `UnsizeReadyInv`, `DynStaticShrLoanReserve`, `ExtRootLoanMapInj`, `SymBLeafCoherent`,
  `CharonStateWit`, `CharonStateInterpBody`, `CallShrWandsBag` & `extShrLoans` helpers.
-/
import Proofs.Aeneas.IrisWP.OwnStateInterpBase
import Proofs.Aeneas.IrisWP.OwnStateInterpSubst
import Proofs.Aeneas.IrisWP.OwnStateDagCore
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
set_option autoImplicit false
set_option relaxedAutoImplicit false
local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero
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

/-! ## Section 1: `LoanPlaceBounds`, `Rat` Helpers, & `AbsShrLoanLedger` -/
section CoreStateInterp
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
/-- Persistent place-bounds & alignment invariant mapping `loanTy? ℓ_phys = some ty_mr` and
    `(ℓ_phys ↦addr p)` to `⌜p.aligned = true⌝ ∗ PlaceInboundsForTy T ty_mr p` (indexed by physical `ℓ_phys`). -/
noncomputable def LoanPlaceBounds (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) : IProp GF :=
  iprop(□ ∀ (ℓ_phys : LLBC.Loan) (ty_mr : _root_.MiniRust.Ty) (p : MrPlace),
    ⌜loanTy? ℓ_phys = some ty_mr⌝ -∗
    (ℓ_phys ↦addr p) -∗
    (⌜p.aligned = true⌝ ∗ PlaceInboundsForTy T ty_mr p))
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
      (⌜p.aligned = true⌝ ∗ PlaceInboundsForTy T ty_mr p) := by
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
      (⌜p.aligned = true⌝ ∗ PlaceInboundsFor H p) :=
  LoanPlaceBounds.lookup hget
theorem LoanPlaceBounds.insert {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (ℓ₀ : LLBC.Loan) (ty₀ : _root_.MiniRust.Ty) (p₀ : MrPlace) (hal : p₀.aligned = true) :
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
    isplitr; { ipureintro; exact hal }
    · iexact Hinb0
  · have hbf : (ℓ == ℓ₀) = false := beq_false_of_ne heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hget
    iapply Hlb $$ %ℓ %ty %p [] Haddr
    ipureintro; exact hget
theorem LoanPlaceBounds.insert_hi {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (ℓ₀ : LLBC.Loan) (H : HiTyRel T GF Eff pc) (p₀ : MrPlace) (hal : p₀.aligned = true) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (ℓ₀ ↦addr p₀) -∗
      PlaceInboundsFor H p₀ -∗
      LoanPlaceBounds (GF := GF) T
        (fun ℓ => if ℓ == ℓ₀ then some H.semInterp.resolvedTy.ty else loanTy? ℓ) :=
  LoanPlaceBounds.insert ℓ₀ H.semInterp.resolvedTy.ty p₀ hal
omit [LLBCBaseGS GF] in
theorem StaticPlaceInboundsForTy_to_placeInboundsForTy {ty : _root_.MiniRust.Ty} {p : MrPlace} :
    StaticPlaceInboundsForTy T ty p ⊢@{IProp GF} PlaceInboundsForTy T ty p := by
  unfold StaticPlaceInboundsForTy PlaceInboundsForTy
  cases ty.layout? T with
  | none => exact .rfl
  | some lay =>
    cases lay with
    | Sized _ _ => iintro ⟨%h, #Hi⟩; isplitr; { ipureintro; exact h }; iexact Hi
    | Slice _ _ =>
      unfold StaticSlicePlaceInbounds SlicePlaceInbounds
      iintro ⟨%hal, Hs⟩; isplitr; { ipureintro; exact hal }
      cases p.ptr.metadata with
      | none => iexact Hs
      | some md => cases md with
        | ElementCount _ => icases Hs with ⟨%h, #Hi⟩; isplitr; { ipureintro; exact h }; iexact Hi
        | VTablePointer _ => iexact Hs
    | TraitObject _ | Tuple _ _ => exact .rfl
theorem StaticPlaceInboundsFor_to_placeInboundsFor {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {H : HiTyRel T GF Eff pc} {p : MrPlace} :
    StaticPlaceInboundsFor H p ⊢@{IProp GF} PlaceInboundsFor H p :=
  StaticPlaceInboundsForTy_to_placeInboundsForTy
/-- Bridge `StaticGlobalEnv.loanPlaceBounds` (`[P1-SG-1]`) to `LoanPlaceBounds`. -/
theorem StaticGlobalEnv.loanPlaceBounds_to_loanPlaceBounds
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} (sglob : StaticGlobalEnv T GF Eff pc) :
    sglob.inv ⊢@{IProp GF}
      LoanPlaceBounds (GF := GF) T (fun ℓ => (sglob.lookupByLoan? ℓ).map (·.H.semInterp.resolvedTy.ty)) := by
  refine sglob.loanPlaceBounds.trans ?_
  unfold StaticLoanPlaceBounds LoanPlaceBounds
  iintro #Hlb; imodintro; iintro %ℓ %ty %p %hget #Haddr
  icases Hlb $$ %ℓ %ty %p [] Haddr with ⟨%hal, #Hinb⟩; { ipureintro; exact hget }
  isplitr; { ipureintro; exact hal }
  iapply StaticPlaceInboundsForTy_to_placeInboundsForTy; iexact Hinb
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
  iapply (LoanPlaceBounds.insert ℓ₀ ty (stackPlace id ba) rfl) $$ Hlb Haddr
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
    (hal_p : p_parent.aligned = true)
    (hlay_p : parentTy.layout? T = some (.Sized parentSz parentAl))
    (hlay_c : childTy.layout? T = some (.Sized childSz childAl))
    (hfit : off.raw + childSz.raw ≤ parentSz.raw)
    (hal_c : childAl.isAligned (p_parent.ptr.thin_pointer.addr + off.bytes) = true) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      PlaceInboundsForTy T parentTy p_parent -∗
      (ℓ₀ ↦addr placeOffset p_parent off) -∗
      LoanPlaceBounds (GF := GF) T (fun ℓ => if ℓ == ℓ₀ then some childTy else loanTy? ℓ) := by
  iintro #Hlb #Hinb_p #Haddr
  iapply (LoanPlaceBounds.insert ℓ₀ childTy (placeOffset p_parent off) (by simpa using hal_p)) $$ Hlb Haddr
  irevert Hinb_p; unfold PlaceInboundsForTy; rw [hlay_p]; iintro ⟨%hb_p, #Hlive_p⟩
  rw [hlay_c]
  have hfit_bytes : off.bytes + childSz.bytes ≤ parentSz.bytes := by
    simp only [Size.bytes, Int.ofNat_eq_natCast]; exact_mod_cast hfit
  isplitr
  · ipureintro; exact hb_p.sub_place hfit_bytes hal_c
  · iapply (live_place_inbounds_offset p_parent parentSz off childSz hfit) $$ Hlive_p
theorem LoanPlaceBounds.insert_dropGlue_target {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (L : LLBC.Loan → LLBC.Loan) (cfg : DropGlueRootSlotCfg env) (hal : cfg.p_target.aligned = true) :
    LoanPlaceBounds (GF := GF) T loanTy? -∗
      (L cfg.ptrLoan ↦addr cfg.p_target) -∗
      PlaceInboundsFor cfg.H_ty cfg.p_target -∗
      LoanPlaceBounds (GF := GF) T
        (fun ℓ => if ℓ == L cfg.ptrLoan then some cfg.H_ty.semInterp.resolvedTy.ty else loanTy? ℓ) :=
  LoanPlaceBounds.insert_hi (L cfg.ptrLoan) cfg.H_ty cfg.p_target hal

/-! ### Self-Contained `Rat` Vanishing & `AbsShrLoanLedger` (`AbsHostedLoanShr`) -/
theorem os_rat_sum_nonneg {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))
theorem os_rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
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
theorem os_rat_add_eq_zero_iff_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have _ := ha; have _ := hb; have _ := hab
  constructor <;> grind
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
      | borrowShr ℓ' ty => cases f with | none | parked | sub _ => rfl | shr q =>
        dsimp only [absEntryFracVal, absEntryResFracVal]; split
        · rename_i hEq
          have hh := (hpart ℓ' (fun he => by subst he; exact hbs ty rfl) (beq_iff_eq.mp hEq)).1
          dsimp only [absEntryFracVal, id] at hh; simpa using hh
        · rfl
      | borrowMut ℓ' v => cases f with | none | parked | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | parked | shr _ => rfl | sub F_in =>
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
      | borrowMut ℓ' v => cases f with | none | parked | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact os_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | parked | shr _ => rfl | sub F_in =>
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
theorem os_stateShrFracSumSym_eq_zero_of_not_containsBorrowShrRes
    (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState) (Γ_symB : SymBValEnv)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_root : LLBC.Loan) (complSyms : List SymId)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root)
    (hsymB : SymBShrReachableShadowed krate ownsSnap Ω Γ_symB id F_abs ℓ_root ℓ_root complSyms) :
    stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms = 0 := by
  have hnoShr := os_not_containsBorrowShr_of_not_containsBorrowShrRes hno
  have hnoAbs : ¬ AbsProjShadowsBorrowShr Ω ℓ_root := fun h => hnoShr h.toContainsBorrowShr
  obtain ⟨hsym_loc, hsym_an, hsym_abs, hsym_comp⟩ := hsymB
  have heq_res : stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms =
      stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ_root := by
    unfold stateShrFracSumSym stateShrFracSumPhys stateResOnlyFracSum
    rw [hsym_comp.resolve_right hnoAbs, Rat.add_zero]
    congr 1
    · congr 1
      · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
          have h1 := os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap id ℓ_root ℓ_root (F_loc x) v
            (fun hc => hnoShr (Or.inl ⟨x, v, hx, hc⟩)) (fun ℓ hne hL => absurd hL hne)
          dsimp only; rw [h1, (hsym_loc x v hx).resolve_right hnoAbs, Rat.add_zero]
      · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        have h1 := os_valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap id ℓ_root ℓ_root (F_anon u) v
          (fun hc => hnoShr (Or.inr (Or.inl ⟨u, v, hu, hc⟩))) (fun ℓ hne hL => absurd hL hne)
        dsimp only; rw [h1, (hsym_an u v hu).resolve_right hnoAbs, Rat.add_zero]
    · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
      have h1 := os_absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero ownsSnap id ℓ_root ℓ_root A.entries (F_abs A.id)
        (fun en hen => ⟨fun ty heq => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .borrowShr ℓ_root ty, hen, rfl⟩)),
          fun ℓ v heq hc => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ v, hen, hc⟩)),
          fun ℓ snap heq hc => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .loanShr ℓ snap, hen, hc⟩))⟩)
        (fun ℓ hne hL => absurd hL hne)
      rw [h1, Rat.add_assoc, (hsym_abs A hA).resolve_right hnoAbs, Rat.add_zero]
  have hres0 : stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ_root = 0 := by
    unfold stateResOnlyFracSum
    rw [os_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by cases s with | dead _ => rfl | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        exact os_valResFracSum_eq_zero_of_alias_zero ownsSnap id ℓ_root ℓ_root (F_loc x) v
          (Bool.eq_false_iff.mpr fun hc => hno (Or.inl ⟨x, v, hx, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩))
          (fun ℓ hne hL => absurd hL hne)),
      os_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        exact os_valResFracSum_eq_zero_of_alias_zero ownsSnap id ℓ_root ℓ_root (F_anon u) v
          (Bool.eq_false_iff.mpr fun hc => hno (Or.inr (Or.inl ⟨u, v, hu, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩)))
          (fun ℓ hne hL => absurd hL hne)),
      os_rat_sum_eq_zero Ω.abs _ (fun A hA =>
        os_absEntriesResFracSum_eq_zero_of_alias_zero ownsSnap id ℓ_root ℓ_root A.entries (F_abs A.id)
          (fun en hen => ⟨fun ℓ v heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩)),
            fun ℓ snap heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩))⟩)
          (fun ℓ hne hL => absurd hL hne))]
    simp [Rat.add_zero]
  exact heq_res.trans hres0
/-- A symbolic shared loan `ℓ` hosted inside `A.entries` for some `A ∈ Ω.abs`. -/
def AbsHostedLoanShr (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ∃ A ∈ Ω.abs, ∃ snap : SymVal, .loanShr ℓ snap ∈ A.entries
/-- Lookup total required fraction for `ℓ_root` inside `shrReqs : List (LLBC.Loan × Qp)`. -/
def shrReqsLookup (reqs : List (LLBC.Loan × Qp)) (ℓ_root : LLBC.Loan) : Option Qp :=
  (reqs.find? (fun p => p.1 == ℓ_root)).map Prod.snd
/-- Single entry in `AbsShrLoanLedger` tracking an `A.entries`-hosted `.loanShr ℓ_root snap`
    using symbolic `stateShrFracSumSym` at `ℓ_root`, optional `cancelledSym ℓ_root` from parked
    cancelled caller borrows, and explicit `q_tot : Qp`. -/
structure AbsShrLoanLedgerEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (complSyms : List SymId := [])
    (cancelledSym : LLBC.Loan → Rat := fun _ => 0) : Type 2 where
  aid      : AbsId
  ℓ_root   : LLBC.Loan
  ℓ_phys   : LLBC.Loan
  pin      : ShrLoanPinEntry T GF Eff pc
  q_ret    : Option Qp
  q_tot    : Qp
  hosted   : ∃ A ∈ Ω.abs, A.id = aid ∧ ∃ snap : SymVal, .loanShr ℓ_root snap ∈ A.entries
  hL       : L ℓ_root = ℓ_phys
  hS       : S.get? ℓ_phys = some pin
  hq_tot   : ∀ A ∈ Ω.abs, A.id = aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs aid) ℓ_root = some q → q = q_tot
  hscaledQtot : pin.isScaledHi = true → q_tot = 1 := by intro h; try rfl; try cases h
  hsum     : optQpVal q_ret +
    stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms +
    cancelledSym ℓ_root =
    q_tot.val
namespace AbsShrLoanLedgerEntry
noncomputable def retTok {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym : LLBC.Loan → Rat}
    (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym) :
    IProp GF :=
  match e.q_ret with
  | some q => e.pin.tokOf γt q e.ℓ_phys
  | none => iprop(emp)
theorem retTok_eq_tot_of_not_containsBorrowShrRes
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym : LLBC.Loan → Rat}
    (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root)
    (hsymB : SymBShrReachableShadowed env.krate (fun ℓ => S.ownsSnapFn (L ℓ)) Ω Γ_symB id F_abs e.ℓ_root e.ℓ_root complSyms)
    (hcanc0 : cancelledSym e.ℓ_root = 0 := by rfl) :
    e.q_ret = some e.q_tot := by
  have hzero := os_stateShrFracSumSym_eq_zero_of_not_containsBorrowShrRes
    (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs e.ℓ_root complSyms hno hsymB
  have hs := e.hsum
  rw [hzero, hcanc0, Rat.add_zero, Rat.add_zero] at hs
  cases hqr : e.q_ret with
  | none =>
    rw [hqr, optQpVal_none] at hs
    exfalso; have := e.q_tot.2; rw [← hs] at this; exact absurd this (by decide)
  | some q =>
    rw [hqr, optQpVal_some] at hs
    exact congrArg some (Subtype.ext hs)
theorem deposit
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ_symB Γ_symB' : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)} {complSyms complSyms' : List SymId}
    {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (q_add : Qp) (q_tot' : Qp)
    (hL' : L' e.ℓ_root = e.ℓ_phys)
    (hhost' : ∃ A ∈ Ω'.abs, A.id = e.aid ∧ ∃ snap : SymVal, .loanShr e.ℓ_root snap ∈ A.entries)
    (hq_tot' : ∀ A ∈ Ω'.abs, A.id = e.aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs' e.aid) e.ℓ_root = some q → q = q_tot')
    (hscaledQtot' : e.pin.isScaledHi = true → q_tot' = 1)
    (hsum' :
      optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
        stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L' ℓ)) env.krate Ω' Γ_symB' F_loc' F_anon' F_abs' e.ℓ_root complSyms' +
        cancelledSym' e.ℓ_root =
      q_tot'.val) :
    let e' : AbsShrLoanLedgerEntry T GF Eff pc env L' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
        q_tot := q_tot', hosted := hhost', hL := hL', hS := e.hS
        hq_tot := hq_tot', hscaledQtot := hscaledQtot', hsum := hsum' }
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
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (complSyms : List SymId := [])
    (cancelledSym : LLBC.Loan → Rat := fun _ => 0) : Type 2 where
  entries   : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
  nodupRoot : (entries.map (·.ℓ_root)).Nodup
  covers    : ∀ ℓ_root : LLBC.Loan, AbsHostedLoanShr Ω ℓ_root → ∃ e ∈ entries, e.ℓ_root = ℓ_root
namespace AbsShrLoanLedger
noncomputable def inv {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym) :
    IProp GF :=
  iprop([∗list] e ∈ l.entries, e.retTok)
def empty {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (complSyms : List SymId := []) (cancelledSym : LLBC.Loan → Rat := fun _ => 0) :
    AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt SymState.empty F_loc F_anon F_abs shrReqs complSyms cancelledSym where
  entries := []
  nodupRoot := .nil
  covers _ h := by rcases h with ⟨A, hA, _⟩; cases hA
theorem empty_inv {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (complSyms : List SymId := []) (cancelledSym : LLBC.Loan → Rat := fun _ => 0) :
    (empty env L Γ_symB S γt F_loc F_anon F_abs shrReqs complSyms cancelledSym).inv ⊣⊢@{IProp GF} emp := by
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
theorem split_at_hosted {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    {ℓ_root : LLBC.Loan} (hosted : AbsHostedLoanShr Ω ℓ_root) :
    l.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) := by
  obtain ⟨e, hmem, rfl⟩ := l.covers ℓ_root hosted
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hnd_all := l.nodupRoot; rw [hsplit] at hnd_all
  obtain ⟨hnd_rem, hne_rem⟩ := nodup_map_append_cons AbsShrLoanLedgerEntry.ℓ_root hnd_all
  iintro Hinv; irevert Hinv; unfold inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨He, Hpost⟩
  iexists e, (pre ++ post); isplitr
  · ipureintro; refine ⟨rfl, hnd_rem, hne_rem, fun ℓ' hne' hhost' => ?_⟩
    obtain ⟨e', hmem', heq'⟩ := l.covers ℓ' hhost'
    rw [hsplit, List.mem_append, List.mem_cons] at hmem'
    rcases hmem' with hp | (rfl | hq)
    · exact ⟨e', List.mem_append_left _ hp, heq'⟩
    · exact absurd heq'.symm hne'
    · exact ⟨e', List.mem_append_right _ hq, heq'⟩
  isplitl [He]; { iexact He }
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost
theorem extract_of_not_containsBorrowShrRes {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    {ℓ_root : LLBC.Loan} (hosted : AbsHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root)
    (hsymB : SymBShrReachableShadowed env.krate (fun ℓ => S.ownsSnapFn (L ℓ)) Ω Γ_symB id F_abs ℓ_root ℓ_root complSyms)
    (hcanc0 : cancelledSym ℓ_root = 0 := by rfl) :
    l.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
        ⌜e.ℓ_root = ℓ_root ∧ e.q_ret = some e.q_tot ∧
          (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) := by
  iintro Hinv
  icases l.split_at_hosted hosted $$ Hinv with ⟨%e, %rem, %⟨hroot, hnd, hne, hcov⟩, He, Hrem⟩
  have hqt : e.q_ret = some e.q_tot :=
    e.retTok_eq_tot_of_not_containsBorrowShrRes (hroot ▸ hno) (hroot ▸ hsymB) (hroot ▸ hcanc0)
  iexists e, rem
  isplitr; { ipureintro; exact ⟨hroot, hqt, hnd, hne, hcov⟩ }
  iframe He Hrem
theorem transport_congr_full {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} {F_loc₁ F_loc₂ : LocalId → BorShrFracMap}
    {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac}
    {shrReqs₁ shrReqs₂ : AbsId → List (LLBC.Loan × Qp)} {complSyms₁ complSyms₂ : List SymId}
    {cancelledSym₁ cancelledSym₂ : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁ cancelledSym₁)
    (hsub : ∀ ℓ_root, AbsHostedLoanShr Ω₂ ℓ_root → AbsHostedLoanShr Ω₁ ℓ_root)
    (hL : ∀ e ∈ l.entries, L₂ e.ℓ_root = e.ℓ_phys)
    (hS : ∀ e ∈ l.entries, S₂.get? e.ℓ_phys = some e.pin)
    (hhost : ∀ e ∈ l.entries, AbsHostedLoanShr Ω₁ e.ℓ_root →
      ∃ A ∈ Ω₂.abs, A.id = e.aid ∧ ∃ snap : SymVal, .loanShr e.ℓ_root snap ∈ A.entries)
    (hqt : ∀ e ∈ l.entries,
      ∀ A ∈ Ω₂.abs, A.id = e.aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs₂ e.aid) e.ℓ_root = some q → q = e.q_tot)
    (hsum : ∀ e ∈ l.entries,
      stateShrFracSumSym (fun ℓ => S₂.ownsSnapFn (L₂ ℓ)) env.krate Ω₂ Γ_symB₂ F_loc₂ F_anon₂ F_abs₂ e.ℓ_root complSyms₂ +
        cancelledSym₂ e.ℓ_root =
      stateShrFracSumSym (fun ℓ => S₁.ownsSnapFn (L₁ ℓ)) env.krate Ω₁ Γ_symB₁ F_loc₁ F_anon₁ F_abs₁ e.ℓ_root complSyms₁ +
        cancelledSym₁ e.ℓ_root) :
    ∃ l' : AbsShrLoanLedger T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂ cancelledSym₂,
      (l.inv ⊢@{IProp GF} l'.inv) ∧
      (∀ e' ∈ l'.entries, ∃ e ∈ l.entries,
        e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧
        e'.pin = e.pin ∧ e'.q_ret = e.q_ret ∧ e'.q_tot = e.q_tot) := by
  let tr : ∀ e ∈ l.entries,
      AbsShrLoanLedgerEntry T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂ cancelledSym₂ :=
    fun e he =>
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
        hosted := hhost e he (let ⟨A, hA, _, sn, hs⟩ := e.hosted; ⟨A, hA, sn, hs⟩)
        hL := hL e he, hS := hS e he, hq_tot := hqt e he, hscaledQtot := e.hscaledQtot
        hsum := by rw [Rat.add_assoc, hsum e he, ← Rat.add_assoc]; exact e.hsum }
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap_eq : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) := by
    dsimp only [entries']; rw [List.map_map]
    suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁ cancelledSym₁))
        (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂ cancelledSym₂),
        (∀ e he, (tx e he).ℓ_root = e.ℓ_root) → (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map (·.ℓ_root) from
      h l.entries tr (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hcov' : ∀ ℓ_r, AbsHostedLoanShr Ω₂ ℓ_r → ∃ e ∈ entries', e.ℓ_root = ℓ_r := fun ℓ hr => by
    obtain ⟨e, he, rfl⟩ := l.covers ℓ (hsub ℓ hr)
    exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩
  refine ⟨{ entries := entries', nodupRoot := hmap_eq ▸ l.nodupRoot, covers := hcov' }, ?_, fun e' he' => ?_⟩
  · unfold inv; dsimp only [entries']
    suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁ cancelledSym₁))
        (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂ cancelledSym₂),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h l.entries tr (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; { rw [hr e (.head _)]; iexact He }
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx))); iexact Hes
  · simp only [entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩; exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem transport_congr {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} {F_loc₁ F_loc₂ : LocalId → BorShrFracMap}
    {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac}
    {shrReqs₁ shrReqs₂ : AbsId → List (LLBC.Loan × Qp)} {complSyms₁ complSyms₂ : List SymId}
    {cancelledSym₁ cancelledSym₂ : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ shrReqs₁ complSyms₁ cancelledSym₁)
    (hsub : ∀ ℓ_root, AbsHostedLoanShr Ω₂ ℓ_root → AbsHostedLoanShr Ω₁ ℓ_root)
    (hL : ∀ e ∈ l.entries, L₂ e.ℓ_root = e.ℓ_phys)
    (hS : ∀ e ∈ l.entries, S₂.get? e.ℓ_phys = some e.pin)
    (hhost : ∀ e ∈ l.entries, AbsHostedLoanShr Ω₁ e.ℓ_root →
      ∃ A ∈ Ω₂.abs, A.id = e.aid ∧ ∃ snap : SymVal, .loanShr e.ℓ_root snap ∈ A.entries)
    (hqt : ∀ e ∈ l.entries,
      ∀ A ∈ Ω₂.abs, A.id = e.aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs₂ e.aid) e.ℓ_root = some q → q = e.q_tot)
    (hsum : ∀ e ∈ l.entries,
      stateShrFracSumSym (fun ℓ => S₂.ownsSnapFn (L₂ ℓ)) env.krate Ω₂ Γ_symB₂ F_loc₂ F_anon₂ F_abs₂ e.ℓ_root complSyms₂ +
        cancelledSym₂ e.ℓ_root =
      stateShrFracSumSym (fun ℓ => S₁.ownsSnapFn (L₁ ℓ)) env.krate Ω₁ Γ_symB₁ F_loc₁ F_anon₁ F_abs₁ e.ℓ_root complSyms₁ +
        cancelledSym₁ e.ℓ_root) :
    ∃ l' : AbsShrLoanLedger T GF Eff pc env L₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ shrReqs₂ complSyms₂ cancelledSym₂,
      l.inv ⊢@{IProp GF} l'.inv :=
  let ⟨l', hi, _⟩ := l.transport_congr_full hsub hL hS hhost hqt hsum
  ⟨l', hi⟩
end AbsShrLoanLedger

/-! ## Section 2: `CharonWireCoherent` (`M.canEnd = false`), `DynStaticShrLoanReserve`,
    `SymBLeafCoherent`, `CharonExtPinHook`, & `CharonStateInterp` (`FullRootLoanMapInj`) -/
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
/-- Phase-2 simplified wire-coherence invariant linking `ectx.{innerIn, innerOut, outerPipeIn, outerPipeOut}`
    directly to live `parents` and borrow/loan entries in `Ω` (strictly `M.canEnd = false` fallback
    after dropping the obsolete `M.canEnd = true` sibling disjunct).
    Includes `[P1-6]` `borrowMut_origin_inj`, exact `innerIn_backed`/`innerOut_backed` types, and
    `mergeAbs`-invariant existential completeness (`innerOut_unsplit_complete_exact` &
    `innerIn_unreleased_complete_exact`). -/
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
            ty₀.giveBackSlotTy? [r] = some τ) ∨
       (∃ M ∈ Ω.abs, M.id ∈ C.parents ∧ M.canEnd = false))
  innerOut_backed : ∀ P ∈ Ω.abs, ∀ (o : LLBC.Loan) (r : RegionVar) (τ : SymTy),
    (o, r, τ) ∈ ectx.innerOut P.id →
    r ∈ P.regions ∧ r ≠ .erased ∧
      ((∃ A_loan ∈ Ω.abs, A_loan.id ∈ P.parents ∧
          ∃ ℓ ty_in, .loanMut ℓ ty_in ∈ A_loan.entries ∧ ty_in.hasBorrows = true ∧
            innerOrigin ℓ = o ∧
            ty_in.giveBackSlotTy? [r] = some τ) ∨
       (∃ M ∈ Ω.abs, M.id ∈ P.parents ∧ M.canEnd = false))
  loanMut_origin_ty_compat : ∀ A₁ ∈ Ω.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
    ∀ A₂ ∈ Ω.abs, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
    innerOrigin ℓ₁ = innerOrigin ℓ₂ →
    ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
      mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true
  /-- `[P1-6]` + `[d1cdfc44 P1-1]` Distinct active borrow-bearing `.borrowMut` entries within the
      same endable abstraction `A ∈ Ω.abs` have injective `innerOrigin` values (discharging
      `hdisj_outSyms` `Nodup` in `endAbsDag`). -/
  borrowMut_origin_inj : ∀ A ∈ Ω.abs, A.canEnd = true →
    ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ A.entries →
    v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
    ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ A.entries →
    v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
    ℓ₁ ≠ ℓ₂ → innerOrigin ℓ₁ ≠ innerOrigin ℓ₂
  /-- `[P1-Stage-1]` + `[P1-6]` Existential entry-guarded completeness + exactness for unsplit mutable loans:
      whenever `.loanMut ℓ ty_in ∈ A_outer.entries` (`ty_in.hasBorrows = true`)
      and some direct child pipe `P₀ ∈ Ω.abs` (`A_outer.id ∈ P₀.parents`, `r ∈ P₀.regions`)
      covers `r` (`r ≠ .erased`, `ty_in.containsRegion r = true`, `ty_in.giveBackSlotTy? [r] = some τ`),
      some direct child pipe `P_target ∈ Ω.abs` holds `(innerOrigin ℓ, r, τ) ∈ ectx.innerOut P_target.id`
      with exact type `τ₀ = τ`. Dropping all three `.canEnd = true` flags handles `A_main('a)`,
      cross-`canEnd` `mergeAbs`, and `splitPendingMutBorrow{,Multi}` cleanly while `InitSymDag`
      remains vacuously satisfied (no `.loanMut` in entry abstractions). -/
  innerOut_unsplit_complete_exact : ∀ A_outer ∈ Ω.abs,
    ∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A_outer.entries → ty_in.hasBorrows = true →
    ∀ r τ, r ≠ .erased → ty_in.containsRegion r = true → ty_in.giveBackSlotTy? [r] = some τ →
    (∃ P₀ ∈ Ω.abs, A_outer.id ∈ P₀.parents ∧ r ∈ P₀.regions) →
      ∃ P_target ∈ Ω.abs, A_outer.id ∈ P_target.parents ∧ r ∈ P_target.regions ∧
        (innerOrigin ℓ, r, τ) ∈ ectx.innerOut P_target.id ∧
        (∀ τ₀, (innerOrigin ℓ, r, τ₀) ∈ ectx.innerOut P_target.id → τ₀ = τ)
  /-- `[P1-Stage-1]` + `[P1-6]` Existential entry-guarded completeness + exactness for unreleased mutable borrows:
      whenever `.borrowMut ℓ v₀ ∈ P.entries` (`P.canEnd = true`, `v₀.absBorrowMutPointeeTy? = some ty₀`,
      `ty₀.hasBorrows = true`) and some direct child `C₀ ∈ Ω.abs` (`P.id ∈ C₀.parents`, `r ∈ C₀.regions`)
      covers `r` (`r ≠ .erased`, `ty₀.containsRegion r = true`, `ty₀.giveBackSlotTy? [r] = some τ`),
      some direct child `C_target ∈ Ω.abs` holds `(innerOrigin ℓ, r, τ) ∈ ectx.innerIn C_target.id`
      with exact type `τ₀ = τ`. Existential target survives sibling `mergeAbs`; deactivates once `P` ends. -/
  innerIn_unreleased_complete_exact : ∀ P ∈ Ω.abs, P.canEnd = true →
    ∀ ℓ v₀ ty₀, .borrowMut ℓ v₀ ∈ P.entries →
    v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
    ∀ r τ, r ≠ .erased → ty₀.containsRegion r = true → ty₀.giveBackSlotTy? [r] = some τ →
    (∃ C₀ ∈ Ω.abs, P.id ∈ C₀.parents ∧ r ∈ C₀.regions) →
      ∃ C_target ∈ Ω.abs, P.id ∈ C_target.parents ∧ r ∈ C_target.regions ∧
        (innerOrigin ℓ, r, τ) ∈ ectx.innerIn C_target.id ∧
        (∀ τ₀, (innerOrigin ℓ, r, τ₀) ∈ ectx.innerIn C_target.id → τ₀ = τ)
omit [LLBCBaseGS GF] in
theorem CharonWireCoherent.empty {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (innerOrigin : LLBC.Loan → LLBC.Loan) (ectx : EdgeResCtx ctx GF) :
    CharonWireCoherent SymState.empty innerOrigin ectx :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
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
    rcases hdisj with ⟨P, hP, hp⟩ | ⟨M, hM, hm_par, hcan⟩
    · exact Or.inl ⟨P, hperm.subset hP, hp⟩
    · exact Or.inr ⟨M, hperm.subset hM, hm_par, hcan⟩
  innerOut_backed P hP o r τ hm := by
    obtain ⟨hr, hne, hdisj⟩ := hw.innerOut_backed P (hperm.symm.subset hP) o r τ hm
    refine ⟨hr, hne, ?_⟩
    rcases hdisj with ⟨A, hA, ha⟩ | ⟨M, hM, hm_par, hcan⟩
    · exact Or.inl ⟨A, hperm.subset hA, ha⟩
    · exact Or.inr ⟨M, hperm.subset hM, hm_par, hcan⟩
  loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ :=
    hw.loanMut_origin_ty_compat A₁ (hperm.symm.subset hA₁) ℓ₁ ty₁ he₁ A₂ (hperm.symm.subset hA₂)
  borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ :=
    hw.borrowMut_origin_inj A (hperm.symm.subset hA) hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁
  innerOut_unsplit_complete_exact A_o hAo ℓ ty_in hmem htb r τ hne hcr hgb := by
    rintro ⟨P₀, hP₀, hp, hr⟩
    obtain ⟨P_t, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw.innerOut_unsplit_complete_exact A_o (hperm.symm.subset hAo) ℓ ty_in hmem htb r τ hne hcr hgb
        ⟨P₀, hperm.symm.subset hP₀, hp, hr⟩
    exact ⟨P_t, hperm.subset hPt, hp_t, hr_t, hin_t, hex_t⟩
  innerIn_unreleased_complete_exact P hP hcP ℓ v₀ ty₀ hmem hpt htb r τ hne hcr hgb := by
    rintro ⟨C₀, hC₀, hp, hr⟩
    obtain ⟨C_t, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw.innerIn_unreleased_complete_exact P (hperm.symm.subset hP) hcP ℓ v₀ ty₀ hmem hpt htb r τ hne hcr hgb
        ⟨C₀, hperm.symm.subset hC₀, hp, hr⟩
    exact ⟨C_t, hperm.subset hCt, hp_t, hr_t, hin_t, hex_t⟩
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
    entry in `S`. -/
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
    (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
      (S.get? (L ℓ)).isSome = true)) ∧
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
     fun ℓ hlr => hmono _ ((h.2.2.2.1 σ e hc hg).2 ℓ hlr)⟩,
   fun sn hsn ℓ hlr => hmono _ (h.2.2.2.2 sn hsn ℓ hlr)⟩
/-- `U`-none readiness of `slotRes (.loan ℓ)` for unsized `.slice → .array` conversion. -/
noncomputable def SlotResSliceArrayReady {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (slotRes : SlotResMap ctx GF)
    (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat)
    (activeLoan : LLBC.Loan → Prop) : Prop :=
  ∀ (ℓ : LLBC.Loan) (e₁ e₂ : SymTy) (len : Nat),
    activeLoan ℓ → U (L ℓ) = none →
    e₁.eqUpToRegions e₂ = true → ∀ (her : e₁.eraseSlotTy = e₂.eraseSlotTy)
      (_hnb : e₂.hasBorrows = false)
      (a₁ : ctx.carrier (.slice e₁)) (a₂ : ctx.carrier (.array e₂ len)),
      (cast (ctx.carrier_slice e₁) a₁).length = len →
      cast (ctx.carrier_array e₂ len) a₂ =
        (cast (ctx.carrier_slice e₁) a₁).map (cast (ctx.carrier_eq_of_eraseSlotTy_eq her)) →
      slotRes (.loan ℓ) (.slice e₁) a₁ ⊢@{IProp GF}
        slotRes (.loan ℓ) (.array e₂ len) a₂
/-- Combined `unsizeArrayMut` readiness invariant. -/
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
/-- Filter `Ω.staticLoans` down to fixed crate globals registered in `sglobSig`,
    separating crate globals (`L ℓ = ℓ`, backed by `sglob` & `statRes`) from dynamic `&'static T`
    shared-borrow loans minted by `ProjOutputDag.sharedStatic` (`InitSymDag` / `SymEval.call`,
    backed by `dynStatRes`). -/
noncomputable def _root_.Aeneas.Sym.SymState.crateStaticView
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) : SymState :=
  open Classical in
  { Ω with staticLoans := Ω.staticLoans.filter (fun ℓ _ =>
      decide (∃ gid e, sglobSig gid = some e ∧ e.loanId = ℓ)) }
@[simp] theorem crateStaticView_locals {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) :
    (Ω.crateStaticView sglobSig).locals = Ω.locals := rfl
@[simp] theorem crateStaticView_anons {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) :
    (Ω.crateStaticView sglobSig).anons = Ω.anons := rfl
@[simp] theorem crateStaticView_abs {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) :
    (Ω.crateStaticView sglobSig).abs = Ω.abs := rfl
@[simp] theorem crateStaticView_getLocal? {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (x : LocalId) :
    (Ω.crateStaticView sglobSig).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem crateStaticView_getAnon? {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (u : LLBC.Unnamed) :
    (Ω.crateStaticView sglobSig).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem crateStaticView_findAbs? {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (aid : AbsId) :
    (Ω.crateStaticView sglobSig).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem crateStaticView_substLoan {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    (Ω.substLoan ℓ_new ℓ_old).crateStaticView sglobSig = (Ω.crateStaticView sglobSig).substLoan ℓ_new ℓ_old := rfl
@[simp] theorem crateStaticView_substSymB {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (σ_new σ_old : SymId) :
    (Ω.substSymB σ_new σ_old).crateStaticView sglobSig = (Ω.crateStaticView sglobSig).substSymB σ_new σ_old := rfl
theorem crateStaticView_getStaticLoan? {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (ℓ : LLBC.Loan) :
    (Ω.crateStaticView sglobSig).getStaticLoan? ℓ =
      open Classical in
      if ∃ gid e, sglobSig gid = some e ∧ e.loanId = ℓ then Ω.getStaticLoan? ℓ else none := by
  classical
  dsimp only [SymState.crateStaticView, SymState.getStaticLoan?]
  rw [Std.ExtTreeMap.getElem?_filter']
  cases Ω.staticLoans[ℓ]? <;> simp [Option.filter]
theorem crateStaticView_getStaticLoan?_eq_some_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) :
    (Ω.crateStaticView sglobSig).getStaticLoan? ℓ = some ty ↔
      Ω.getStaticLoan? ℓ = some ty ∧ ∃ gid e, sglobSig gid = some e ∧ e.loanId = ℓ := by
  classical
  rw [crateStaticView_getStaticLoan?]
  by_cases h : ∃ gid e, sglobSig gid = some e ∧ e.loanId = ℓ <;> simp [h]
theorem crateStaticView_getStaticLoan?_of_sglobSig {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState)
    {gid : GlobalDeclId} {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd ctx}
    (hsg : sglobSig gid = some entry) :
    (Ω.crateStaticView sglobSig).getStaticLoan? entry.loanId = Ω.getStaticLoan? entry.loanId := by
  classical
  have h : ∃ gid entry', sglobSig gid = some entry' ∧ entry'.loanId = entry.loanId := ⟨gid, entry, hsg, rfl⟩
  simp only [crateStaticView_getStaticLoan?, h, ↓reduceIte]

/-! ### `DynStaticShrLoanReserve`: Dynamic `&'static T` Shared-Loan Reserve (Phase 2 Problem 3) -/
/-- Reserve entry backing a dynamic `&'static T` shared loan `(ℓ, symTy) ∈ Ω.staticLoans`
    not belonging to `sglob.entries` (e.g., minted by `ProjOutputDag.sharedStatic` at `InitSymDag`). -/
structure DynStaticShrLoanReserveEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (vals : SymValEnv ctx)
    (ℓ : LLBC.Loan) (symTy : SymTy) : Type 2 where
  H      : HiTyRel T GF Eff pc
  hres   : env.resolve? symTy = some H
  a_hi   : H.HiTy
  a_l1   : ctx.carrier symTy
  w_pin  : H.ShrWit
  u_pin  : LLBCVal
  q_res  : Qp
  hstat  : vals.stat ℓ symTy = some a_l1
  hrel   : bridge.rel symTy H hres a_l1 a_hi
  hpin   : S.Pins (L ℓ) H a_hi w_pin u_pin
namespace DynStaticShrLoanReserveEntry
noncomputable def resTok {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {vals : SymValEnv ctx}
    {ℓ : LLBC.Loan} {symTy : SymTy}
    (e : DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals ℓ symTy) : IProp GF :=
  hiLoanShrTok e.H γt e.q_res (L ℓ) e.a_hi e.w_pin e.u_pin
theorem halve_pinned {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {vals : SymValEnv ctx}
    {ℓ : LLBC.Loan} {symTy : SymTy}
    (e : DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals ℓ symTy) :
    let e' : DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals ℓ symTy :=
      { e with q_res := e.q_res.half }
    e.resTok ⊢@{IProp GF}
      e'.resTok ∗ hiLoanShrTok e.H γt e.q_res.half (L ℓ) e.a_hi e.w_pin e.u_pin := by
  dsimp only [resTok]
  exact (hiLoanShrTok_half e.H γt e.q_res (L ℓ) e.a_hi e.w_pin e.u_pin).1
end DynStaticShrLoanReserveEntry
/-- Whole-state reserve covering every dynamic `&'static T` loan `(ℓ, symTy) ∈ Ω.staticLoans`
    (`∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ`). -/
structure DynStaticShrLoanReserve (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (vals : SymValEnv ctx) (Ω : SymState) : Type 2 where
  entries    : List (Σ p : LLBC.Loan × SymTy,
    DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals p.1 p.2)
  nodupLoans : (entries.map (fun x => x.1.1)).Nodup
  covers     : ∀ ℓ symTy, Ω.getStaticLoan? ℓ = some symTy →
    (∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ) →
    ∃ x ∈ entries, x.1 = (ℓ, symTy)
  statUniq   : vals.StatTypeUniq := by
    first
    | assumption
    | solve_by_elim [DynStaticShrLoanReserve.statUniq]
    | (intro _ _ _ h1 _; simp +zetaDelta [SymValEnv.empty, SymExecEnv.empty] at h1)
namespace DynStaticShrLoanReserve
noncomputable def inv {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {vals : SymValEnv ctx} {Ω : SymState}
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω) : IProp GF :=
  [∗list] x ∈ res.entries, x.2.resTok
def empty {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (vals : SymValEnv ctx)
    (hstatUniq : vals.StatTypeUniq := by intro _ _ _ h1 _; simp +zetaDelta [SymValEnv.empty, SymExecEnv.empty] at h1) :
    DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals SymState.empty where
  entries := []
  nodupLoans := .nil
  covers _ _ h _ := by simp at h
  statUniq := hstatUniq
theorem empty_inv {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (vals : SymValEnv ctx)
    (hstatUniq : vals.StatTypeUniq := by intro _ _ _ h1 _; simp +zetaDelta [SymValEnv.empty, SymExecEnv.empty] at h1) :
    (empty env ctx bridge sglobSig S L γt vals hstatUniq).inv ⊣⊢@{IProp GF} emp := by
  unfold inv empty; exact BigSepL.bigSepL_nil
theorem halve_pinned {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {vals : SymValEnv ctx} {Ω : SymState}
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω)
    {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hnonGlob : ∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ) :
    res.inv ⊢@{IProp GF}
      ∃ (e : DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals ℓ symTy)
        (res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω),
        hiLoanShrTok e.H γt e.q_res.half (L ℓ) e.a_hi e.w_pin e.u_pin ∗ res'.inv := by
  obtain ⟨⟨p, ep⟩, hmem, rfl⟩ := res.covers ℓ symTy hstat hnonGlob
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  let e' : DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals ℓ symTy :=
    { ep with q_res := ep.q_res.half }
  let entries' := pre ++ ⟨(ℓ, symTy), e'⟩ :: post
  have hnd' : (entries'.map (fun x => x.1.1)).Nodup := by
    have hnd := res.nodupLoans; rw [hsplit] at hnd
    simpa [entries', List.map_append] using hnd
  have hcov' : ∀ ℓ' ty', Ω.getStaticLoan? ℓ' = some ty' →
      (∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ') →
      ∃ x ∈ entries', x.1 = (ℓ', ty') := fun ℓ' ty' hst hng => by
    obtain ⟨x, hx, hxp⟩ := res.covers ℓ' ty' hst hng
    rw [hsplit, List.mem_append, List.mem_cons] at hx
    rcases hx with hp | rfl | hq
    · exact ⟨x, List.mem_append_left _ hp, hxp⟩
    · exact ⟨⟨(ℓ, symTy), e'⟩, List.mem_append_right _ (.head _), hxp⟩
    · exact ⟨x, List.mem_append_right _ (.tail _ hq), hxp⟩
  let res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω :=
    { entries := entries', nodupLoans := hnd', covers := hcov', statUniq := res.statUniq }
  iintro Hinv
  irevert Hinv; unfold inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨He, Hpost⟩
  icases ep.halve_pinned $$ He with ⟨He', Htok⟩
  iexists ep, res'
  isplitl [Htok]; { iexact Htok }
  dsimp only [res', entries']
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hpre]; { iexact Hpre }
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  iframe He' Hpost
theorem transport_congr {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {vals₁ vals₂ : SymValEnv ctx} {Ω₁ Ω₂ : SymState}
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S₁ L₁ γt vals₁ Ω₁)
    (hstat : ∀ ℓ symTy, Ω₂.getStaticLoan? ℓ = some symTy →
      (∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some symTy)
    (hL : ∀ p e, ⟨p, e⟩ ∈ res.entries → L₂ p.1 = L₁ p.1)
    (hS : ∀ p e, ⟨p, e⟩ ∈ res.entries → S₂.Pins (L₂ p.1) e.H e.a_hi e.w_pin e.u_pin)
    (hvals : ∀ p e, ⟨p, e⟩ ∈ res.entries → vals₂.stat p.1 p.2 = some e.a_l1)
    (hstatUniq : vals₂.StatTypeUniq := by
      first
      | assumption
      | exact res.statUniq
      | (intro ℓ τ₁ τ₂ h1 h2; try simp only [*] at h1 h2; exact res.statUniq ℓ τ₁ τ₂ h1 h2)) :
    ∃ res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S₂ L₂ γt vals₂ Ω₂,
      res.inv ⊢@{IProp GF} res'.inv := by
  let tr : ∀ x ∈ res.entries, Σ p : LLBC.Loan × SymTy,
      DynStaticShrLoanReserveEntry T GF env ctx bridge S₂ L₂ γt vals₂ p.1 p.2 := fun x hx =>
    ⟨x.1, { x.2 with hstat := hvals x.1 x.2 hx, hpin := hS x.1 x.2 hx }⟩
  let entries' := res.entries.attach.map fun p => tr p.1 p.2
  have hmap : entries'.map (fun x => x.1.1) = res.entries.map (fun x => x.1.1) := by
    dsimp only [entries']; rw [List.map_map]
    suffices h : ∀ (xs : List (Σ p : LLBC.Loan × SymTy,
          DynStaticShrLoanReserveEntry T GF env ctx bridge S₁ L₁ γt vals₁ p.1 p.2))
        (tx : ∀ x ∈ xs, Σ p : LLBC.Loan × SymTy,
          DynStaticShrLoanReserveEntry T GF env ctx bridge S₂ L₂ γt vals₂ p.1 p.2),
        (∀ x hx, (tx x hx).1 = x.1) →
        (xs.attach.map fun p => (tx p.1 p.2).1.1) = xs.map (fun x => x.1.1) from
      h res.entries tr (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; rfl | cons x xs ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr x (.head _)]
      exact congrArg _ (ih (fun y hy => tx y (.tail _ hy)) (fun y hy => hr y (.tail _ hy)))
  have hcov' : ∀ ℓ symTy, Ω₂.getStaticLoan? ℓ = some symTy →
      (∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ) →
      ∃ x ∈ entries', x.1 = (ℓ, symTy) := fun ℓ ty hst hng => by
    obtain ⟨x, hx, hxp⟩ := res.covers ℓ ty (hstat ℓ ty hst hng) hng
    exact ⟨tr x hx, List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩, hxp⟩
  refine ⟨{ entries := entries', nodupLoans := hmap ▸ res.nodupLoans, covers := hcov', statUniq := hstatUniq }, ?_⟩
  unfold inv; dsimp only [entries']
  suffices h : ∀ (xs : List (Σ p : LLBC.Loan × SymTy,
        DynStaticShrLoanReserveEntry T GF env ctx bridge S₁ L₁ γt vals₁ p.1 p.2))
      (tx : ∀ x ∈ xs, Σ p : LLBC.Loan × SymTy,
        DynStaticShrLoanReserveEntry T GF env ctx bridge S₂ L₂ γt vals₂ p.1 p.2),
      (∀ x hx, (tx x hx).2.resTok = x.2.resTok) →
      ([∗list] x ∈ xs, x.2.resTok) ⊢@{IProp GF} ([∗list] x ∈ (xs.attach.map fun p => tx p.1 p.2), x.2.resTok) from
    h res.entries tr fun x hx => by
      dsimp only [tr, DynStaticShrLoanReserveEntry.resTok]; rw [hL x.1 x.2 hx]
  intro xs; induction xs with | nil => intro _ _; exact .rfl | cons x xs ih =>
    intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hx]; { rw [hr x (.head _)]; iexact Hx }
    · iapply (ih (fun y hy => tx y (.tail _ hy)) (fun y hy => hr y (.tail _ hy))); iexact Hxs
end DynStaticShrLoanReserve

/-! ### Eager-`.loanShr` `OwnAbsShrEntryEager` & `InterpAbsShrDagEager` (`[P1-Stage-2]`, `[P1-Merge-2]`) -/
private theorem os_list_perm_filter_not {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := os_list_perm_filter_not p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm
/-- Eager-`.loanShr` shared entry (`[P1-Stage-2]`): keeps `.loanShr` `InterpAbsEntryF` resources
    eagerly outside the `shrReqs` wand, while delaying only non-`.loanShr` entries (`!p.1.isLoanShr`)
    behind `InterpAbsLoanShrIn ... shrReqs`. Enables `absEndSharedLoanDrop` to extract `.loanShr ℓ snap`
    unconditionally even when surviving `shrReqs ≠ []`. -/
noncomputable def OwnAbsShrEntryEager
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs) (fs : List AbsEntryFrac) : IProp GF :=
  iprop(⌜A.entries.length = fs.length⌝ ∗
    ([∗list] p ∈ (A.entries.zip fs).filter (fun p => p.1.isLoanShr),
      InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
    match shrReqs with
    | [] =>
      ([∗list] p ∈ (A.entries.zip fs).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)
    | reqs =>
      (NaPool γt (↑unsyncN) -∗
        InterpAbsLoanShrIn S L γt reqs -∗
        |={⊤}=> NaPool γt (↑unsyncN) ∗
          ([∗list] p ∈ (A.entries.zip fs).filter (fun p => !p.1.isLoanShr),
            InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)))
theorem OwnAbsShrEntryEager.to_OwnAbsShrEntry
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs) (fs : List AbsEntryFrac) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A fs ⊢@{IProp GF}
      OwnAbsShrEntry env L Γ Γ_symB S γt shrReqs A fs := by
  have hp : (A.entries.zip fs).Perm
      ((A.entries.zip fs).filter (fun p => p.1.isLoanShr) ++
       (A.entries.zip fs).filter (fun p => !p.1.isLoanShr)) :=
    os_list_perm_filter_not (fun p => p.1.isLoanShr) (A.entries.zip fs)
  unfold OwnAbsShrEntryEager OwnAbsShrEntry
  cases shrReqs with
  | nil =>
    iintro ⟨%hl, Hl, Hnl⟩
    unfold InterpAbsEntriesF; isplitr; { ipureintro; exact hl }
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp).2
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    iframe Hl Hnl
  | cons p reqs =>
    iintro ⟨%hl, Hl, Hw⟩ Hpool Hreqs
    imod Hw $$ Hpool Hreqs with ⟨Hpool', Hnl⟩
    imodintro; isplitl [Hpool']; { iexact Hpool' }
    unfold InterpAbsEntriesF; isplitr; { ipureintro; exact hl }
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp).2
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    iframe Hl Hnl
theorem OwnAbsShrEntryEager.fire_shrReqs
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs) (fs : List AbsEntryFrac) :
    NaPool γt (↑unsyncN) -∗
    InterpAbsLoanShrIn S L γt shrReqs -∗
    OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A fs -∗
    |={⊤}=> NaPool γt (↑unsyncN) ∗ InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs := by
  iintro Hpool Hreqs He
  iapply (OwnAbsShrEntry_fire env L Γ Γ_symB S γt shrReqs A fs) $$ Hpool Hreqs
  iapply (OwnAbsShrEntryEager.to_OwnAbsShrEntry env L Γ Γ_symB S γt shrReqs A fs)
  iexact He
/-- Extract a single eager `.loanShr ℓ snap` (`idx`) directly from `OwnAbsShrEntryEager`
    without firing `shrReqs` (`absEndSharedLoanDrop` fix `[P1-Stage-2]`). -/
theorem OwnAbsShrEntryEager.extract_loanShr_split
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs) (fs : List AbsEntryFrac)
    {pre suf : List AbsProjEntry} {f_pre f_suf : List AbsEntryFrac}
    {ℓ : LLBC.Loan} {snap : SymVal} {f_drop : AbsEntryFrac}
    (hA : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hfs : fs = f_pre ++ [f_drop] ++ f_suf) (hlen : pre.length = f_pre.length) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A fs ⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt (.loanShr ℓ snap) f_drop ∗
      OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs
        { A with entries := pre ++ suf } (f_pre ++ f_suf) := by
  have hzip_old : A.entries.zip fs = pre.zip f_pre ++ (.loanShr ℓ snap, f_drop) :: suf.zip f_suf := by
    rw [hA, hfs]; simp only [List.append_assoc, List.singleton_append]; rw [List.zip_append hlen, List.zip_cons_cons]
  have hzip_new : (pre ++ suf).zip (f_pre ++ f_suf) = pre.zip f_pre ++ suf.zip f_suf :=
    List.zip_append hlen
  have hf_l : ((A.entries.zip fs).filter (fun p => p.1.isLoanShr)).Perm
      ((.loanShr ℓ snap, f_drop) :: (((pre ++ suf).zip (f_pre ++ f_suf)).filter (fun p => p.1.isLoanShr))) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_cons]
    simp only [AbsProjEntry.isLoanShr, ↓reduceIte]
    exact List.perm_middle
  have hf_nl : (A.entries.zip fs).filter (fun p => !p.1.isLoanShr) =
      ((pre ++ suf).zip (f_pre ++ f_suf)).filter (fun p => !p.1.isLoanShr) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_cons]
    simp [AbsProjEntry.isLoanShr]
  unfold OwnAbsShrEntryEager
  iintro ⟨%hl, Hl, Hnl⟩
  have hl' : (pre ++ suf).length = (f_pre ++ f_suf).length := by
    rw [hA, hfs] at hl; simp only [List.length_append, List.length_singleton] at hl ⊢; omega
  icases (BigSepL.bigSepL_perm (PROP := IProp GF) hf_l).1 $$ Hl with Hl'
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hl' with ⟨Hdrop, Hrem_l⟩
  isplitl [Hdrop]; { iexact Hdrop }
  isplitr; { ipureintro; exact hl' }
  isplitl [Hrem_l]; { iexact Hrem_l }
  rw [← hf_nl]; iexact Hnl
private def osUnparkFoldFracs : List CallParkedBorrow → List AbsEntryFrac → List AbsEntryFrac
  | [], fs => fs
  | p :: ps, fs => osUnparkFoldFracs ps (fs.set p.idx (match fs[p.idx]? with | some (.shr q₀) => .shr (q₀ + p.q_in) | _ => .shr p.q_in))
private theorem os_unparkFoldFracs_len : ∀ (ps : List CallParkedBorrow) (fs : List AbsEntryFrac), (osUnparkFoldFracs ps fs).length = fs.length
  | [], _ => rfl | p :: ps, fs => by simp [osUnparkFoldFracs, os_unparkFoldFracs_len ps _]
private theorem os_parkedAct_sum_pos {ps : List CallParkedBorrow} {p : CallParkedBorrow} (hp : p ∈ ps) :
    0 < ((ps.filter fun q => q.idx == p.idx).map (·.q_in.val)).sum := by
  induction ps with | nil => cases hp | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have hpos : 0 < p.q_in.val := p.q_in.2
      have hnn := os_rat_sum_nonneg (xs.filter fun q => q.idx == p.idx) (·.q_in.val) fun q _ => Rat.le_of_lt q.q_in.2
      grind
    · split
      · simp only [List.map_cons, List.sum_cons]; have hpos : 0 < x.q_in.val := x.q_in.2; have hih := ih htl; grind
      · exact ih htl
private theorem os_interpAbsEntriesF_unpark_step {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (ℓ_in : LLBC.Loan) (ty : SymTy) (q_in : Qp) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) (idx : Nat),
      es.length = fs.length → es[idx]? = some (.borrowShr ℓ_in ty) →
      (fs[idx]? = some .parked ∨ ∃ q₀, fs[idx]? = some (.shr q₀)) →
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ∗ InterpAbsLoanShrIn S L γt [(ℓ_in, q_in)] ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt es (fs.set idx (match fs[idx]? with | some (.shr q₀) => .shr (q₀ + q_in) | _ => .shr q_in))
  | [], _, _, _, h, _ => by simp at h | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | e :: es, f :: fs, 0, _, hget, hcur => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; simp only [List.set_cons_zero, List.getElem?_cons_zero]
    unfold InterpAbsEntriesF; simp only [List.zip_cons_cons]; iintro ⟨⟨%hl, Hz⟩, Hin⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hz with ⟨Hd, Htl⟩
    icases (InterpAbsLoanShrIn_cons S L γt (ℓ_in, q_in) []).mp $$ Hin with ⟨Htok, _⟩
    isplitr; { ipureintro; simpa using hl }
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr [Htl]
    · irevert Hd Htok; unfold InterpAbsEntryF; dsimp only; cases hS : S.get? (L ℓ_in) with
      | none => cases f <;> (iintro %hf _; exact False.elim hf)
      | some pin => cases f with
        | parked => iintro _ Ht; iexact Ht
        | shr q₀ => iintro H0 Ht; iapply ((pin.instFractionalTokOf γt (L ℓ_in)).fractional q₀ q_in).mpr; iframe H0 Ht
        | none | sub _ => exfalso; rcases hcur with h | ⟨_, h⟩ <;> simp at h
    · iexact Htl
  | e :: es, f :: fs, idx + 1, hlen, hget, hcur => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen; simp only [List.getElem?_cons_succ] at hget hcur ⊢; simp only [List.set_cons_succ]
    unfold InterpAbsEntriesF; simp only [List.zip_cons_cons]; iintro ⟨⟨%hl, Hz⟩, Hin⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hz with ⟨Hd, Htl⟩
    ihave Htail : InterpAbsEntriesF env L Γ Γ_symB S γt es fs $$ [Htl]; { unfold InterpAbsEntriesF; isplitr; { ipureintro; simpa using hl }; iexact Htl }
    ihave Hih := (os_interpAbsEntriesF_unpark_step ℓ_in ty q_in es fs idx hlen hget hcur) $$ [Htail Hin]; { iframe Htail Hin }
    iunfold InterpAbsEntriesF at Hih; icases Hih with ⟨_, Htl'⟩
    isplitr; { ipureintro; simpa [List.length_set] using hl }
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hd Htl'
private theorem os_unparkFoldFracs_spec {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {es : List AbsProjEntry} :
    ∀ (ps : List CallParkedBorrow) (fs : List AbsEntryFrac),
      es.length = fs.length → (∀ p ∈ ps, ∃ ty, es[p.idx]? = some (.borrowShr p.ℓ_in ty)) →
      (∀ idx, (∃ p ∈ ps, p.idx = idx) → fs[idx]? = some .parked ∨ ∃ q₀, fs[idx]? = some (.shr q₀)) →
      (InterpAbsEntriesF env L Γ Γ_symB S γt es fs ∗ InterpAbsLoanShrIn S L γt (ps.map fun p => (p.ℓ_in, p.q_in)) ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt es (osUnparkFoldFracs ps fs)) ∧
      ∀ idx, ((∀ p ∈ ps, p.idx ≠ idx) → (osUnparkFoldFracs ps fs)[idx]? = fs[idx]?) ∧
        ((∃ p ∈ ps, p.idx = idx) → ∃ q_fin, (osUnparkFoldFracs ps fs)[idx]? = some (.shr q_fin) ∧
          q_fin.val = (match fs[idx]? with | some (.shr q₀) => q₀.val | _ => 0) + ((ps.filter fun p => p.idx == idx).map (·.q_in.val)).sum)
  | [], fs, _, _, _ => ⟨BI.sep_emp.1, fun _ => ⟨fun _ => rfl, fun ⟨_, h, _⟩ => by cases h⟩⟩
  | p :: ps, fs, hlen, hty, hcur => by
    obtain ⟨ty, hget_p⟩ := hty p (.head _); have hcur_p := hcur p.idx ⟨p, .head _, rfl⟩
    let fs₁ := fs.set p.idx (match fs[p.idx]? with | some (.shr q₀) => .shr (q₀ + p.q_in) | _ => .shr p.q_in)
    have hlt_p : p.idx < fs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hget_p).1
    have hcur₁ : ∀ idx, (∃ q ∈ ps, q.idx = idx) → fs₁[idx]? = some .parked ∨ ∃ q₀, fs₁[idx]? = some (.shr q₀) := fun idx ⟨q, hqm, hqi⟩ => by
      by_cases hi : idx = p.idx
      · subst hi; simp only [fs₁, List.getElem?_set_self hlt_p]; right; cases fs[p.idx]? with | none => exact ⟨_, rfl⟩ | some f => cases f <;> exact ⟨_, rfl⟩
      · simp only [fs₁, List.getElem?_set_ne (Ne.symm hi)]; exact hcur idx ⟨q, .tail _ hqm, hqi⟩
    obtain ⟨ih_sep, ih_pur⟩ := os_unparkFoldFracs_spec ps fs₁ (hlen.trans List.length_set.symm) (fun q hq => hty q (.tail _ hq)) hcur₁
    dsimp only [osUnparkFoldFracs]
    refine ⟨?_, fun idx => ⟨fun hne => by rw [(ih_pur idx).1 (fun q hq => hne q (.tail _ hq))]; simp [fs₁, List.getElem?_set_ne (hne p (.head _))], fun hex => ?_⟩⟩
    · iintro ⟨Hfs, Hps⟩; simp only [List.map_cons]; icases (InterpAbsLoanShrIn_cons S L γt (p.ℓ_in, p.q_in) _).mp $$ Hps with ⟨Hp, Htl⟩
      iapply ih_sep; isplitr [Htl]
      · iapply (os_interpAbsEntriesF_unpark_step p.ℓ_in ty p.q_in es fs p.idx hlen hget_p hcur_p); isplitl [Hfs]; { iexact Hfs }
        iapply (InterpAbsLoanShrIn_cons S L γt (p.ℓ_in, p.q_in) []).mpr; isplitl [Hp]; { iexact Hp }; rw [InterpAbsLoanShrIn_nil]; itrivial
      · iexact Htl
    · by_cases hi : p.idx = idx
      · subst hi; obtain ⟨q₁, hq1_g, hq1_v⟩ : ∃ q₀, fs₁[p.idx]? = some (.shr q₀) ∧ q₀.val = (match fs[p.idx]? with | some (.shr q₀) => q₀.val | _ => 0) + p.q_in.val := by
          simp only [fs₁, List.getElem?_set_self hlt_p]; rcases hcur_p with h | ⟨q₀, h⟩ <;> rw [h] <;> exact ⟨_, rfl, by simp⟩
        by_cases hex_tl : ∃ q ∈ ps, q.idx = p.idx
        · obtain ⟨q_fin, hq_g, hq_v⟩ := (ih_pur p.idx).2 hex_tl; refine ⟨q_fin, hq_g, ?_⟩
          rw [hq_v, hq1_g]; dsimp only; rw [hq1_v]; simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; exact Rat.add_assoc _ _ _
        · have hnone : ∀ q ∈ ps, q.idx ≠ p.idx := fun q hq he => hex_tl ⟨q, hq, he⟩
          have hfilt0 : ((ps.filter fun q => q.idx == p.idx).map (·.q_in.val)).sum = 0 := by
            simp [List.eq_nil_iff_forall_not_mem.mpr fun q hq => hnone q (List.mem_filter.mp hq).1 (beq_iff_eq.mp (List.mem_filter.mp hq).2)]
          refine ⟨q₁, (ih_pur p.idx).1 hnone ▸ hq1_g, ?_⟩; rw [hq1_v]; simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hfilt0, Rat.add_zero]
      · have hex_tl : ∃ q ∈ ps, q.idx = idx := by rcases hex with ⟨q, hq, hqi⟩; rcases List.mem_cons.mp hq with rfl | htl; exact absurd hqi hi; exact ⟨q, htl, hqi⟩
        obtain ⟨q_fin, hq_g, hq_v⟩ := (ih_pur idx).2 hex_tl
        exact ⟨q_fin, hq_g, by rw [hq_v]; simp only [fs₁, List.getElem?_set_ne hi, List.filter_cons, beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte]⟩
/-- Merge unparked active tokens `parkedAct` into `OwnAbsShrEntryEager env ... [] A (F_abs_free A.id)`
    to recover `InterpAbsEntriesF env ... A.entries (F_abs A.id)`. -/
theorem OwnAbsShrEntryEager.unpark_to_entriesF {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω : SymState} {A : RegionAbs} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt} {parkedAct : List CallParkedBorrow}
    (hA : A ∈ Ω.abs) (hcoh : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (hp_ok : ∀ p ∈ parkedAct, p.isCancelled = false ∧ p.aid = A.id ∧ ∃ ty, A.entries[p.idx]? = some (.borrowShr p.ℓ_in ty))
    (hp_sum : ∀ idx, ((parkedAct.filter fun p => p.idx == idx).map (·.q_in.val)).sum = bag.parkedActiveFracAt A.id idx) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A (F_abs_free A.id) ∗ InterpAbsLoanShrIn S L γt (parkedAct.map fun p => (p.ℓ_in, p.q_in)) ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs A.id) := by
  obtain ⟨_, _, hloop, _⟩ := hcoh; obtain ⟨_, hl1, hl2, hAloop⟩ := hloop A hA
  have hcur : ∀ idx, (∃ p ∈ parkedAct, p.idx = idx) → (F_abs_free A.id)[idx]? = some .parked ∨ ∃ q₀, (F_abs_free A.id)[idx]? = some (.shr q₀) := fun idx ⟨p, hp, hpi⟩ => by
    subst hpi; obtain ⟨_, _, ty, hget⟩ := hp_ok p hp
    rcases (hAloop p.idx (.borrowShr p.ℓ_in ty) hget).2 with ⟨h0_p, _⟩ | ⟨_, _, _, ⟨hpk, _⟩ | ⟨q_f, hsh, _⟩⟩
    · exfalso; have hpos : 0 < bag.parkedActiveFracAt A.id p.idx := hp_sum p.idx ▸ os_parkedAct_sum_pos hp
      rw [h0_p] at hpos; exact absurd hpos (by decide)
    · exact Or.inl hpk
    · exact Or.inr ⟨q_f, hsh⟩
  obtain ⟨hsep, hpur⟩ := os_unparkFoldFracs_spec (env := env) (L := L) (Γ := Γ) (Γ_symB := Γ_symB)
    (S := S) (γt := γt) parkedAct (F_abs_free A.id) hl2.symm (fun p hp => (hp_ok p hp).2.2) hcur
  have hfold_eq : osUnparkFoldFracs parkedAct (F_abs_free A.id) = F_abs A.id := by
    apply List.ext_getElem?; intro idx; by_cases hi : idx < A.entries.length
    · rcases Option.isSome_iff_exists.mp (by simp [hi] : A.entries[idx]?.isSome) with ⟨e, he⟩; have hAe := hAloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        by_cases hex : ∃ p ∈ parkedAct, p.idx = idx
        · obtain ⟨q_fin, hq_get, hq_val⟩ := (hpur idx).2 hex; obtain ⟨p, hp, hpi⟩ := hex
          have hpos : 0 < bag.parkedActiveFracAt A.id idx := hp_sum idx ▸ hpi ▸ os_parkedAct_sum_pos hp
          rcases hAe.2 with ⟨h0, _⟩ | ⟨_, q_tot, hfa, hsub⟩
          · rw [h0] at hpos; exact absurd hpos (by decide)
          · have hqeq : q_fin = q_tot := Subtype.ext (by
              rw [hq_val, hp_sum idx]; rcases hsub with ⟨hpk, hq⟩ | ⟨q_f, hsh, hq⟩; { rw [hpk, ← hq]; exact Rat.zero_add _ }; { rw [hsh, hq] })
            rw [hq_get, hqeq, hfa]
        · have hnone : ∀ p ∈ parkedAct, p.idx ≠ idx := fun p hp h => hex ⟨p, hp, h⟩
          have h0_sum : bag.parkedActiveFracAt A.id idx = 0 := by rw [← hp_sum idx]; simp [List.eq_nil_iff_forall_not_mem.mpr fun p hp => hnone p (List.mem_filter.mp hp).1 (beq_iff_eq.mp (List.mem_filter.mp hp).2)]
          rw [(hpur idx).1 hnone]; rcases hAe.2 with ⟨_, hfeq⟩ | ⟨hpos, _⟩; exact hfeq; rw [h0_sum] at hpos; exact absurd hpos (by decide)
      | _ => have hnone : ∀ p ∈ parkedAct, p.idx ≠ idx := fun p hp heq => by obtain ⟨_, _, ty, hget⟩ := hp_ok p hp; rw [heq, he] at hget; cases hget
             rw [(hpur idx).1 hnone]; exact hAe
    · have hge : A.entries.length ≤ idx := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none (by rw [os_unparkFoldFracs_len, hl2]; exact hge), List.getElem?_eq_none (by rw [hl1]; exact hge)]
  rw [← hfold_eq]; iintro ⟨He, Hact⟩
  ihave He' := (OwnAbsShrEntryEager.to_OwnAbsShrEntry env L Γ Γ_symB S γt [] A (F_abs_free A.id)) $$ He
  irevert He'; rw [OwnAbsShrEntry_nil]; iintro He'; iapply hsep; iframe He' Hact
/-- Whole-DAG eager shared-fraction invariant (`[P1-Stage-2]`, `[P1-Merge-2]`):
    keeps every `.loanShr` eager via `OwnAbsShrEntryEager`. -/
noncomputable def InterpAbsShrDagEager
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) : IProp GF :=
  iprop(
    ⌜((Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst).Nodup ∧
     (∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries) ∧
     (∀ aid, Ω.AbsIdFresh aid → shrReqs aid = [])⌝ ∗
    ([∗list] A ∈ Ω.abs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id)))
theorem InterpAbsShrDagEager.to_InterpAbsShrDag
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω := by
  unfold InterpAbsShrDagEager InterpAbsShrDag
  iintro ⟨%⟨h1, h2, h3⟩, Hl⟩
  isplitr; { ipureintro; exact ⟨h1, h2, h3⟩ }
  iapply (BigSepL.bigSepL_mono fun {_} {A} _ =>
    OwnAbsShrEntryEager.to_OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id))
  iexact Hl
theorem InterpAbsShrDagEager_empty
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F_abs : AbsId → List AbsEntryFrac) {Ω : SymState} (hnil : Ω.abs = []) :
    ⊢@{IProp GF} InterpAbsShrDagEager env L Γ Γ_symB S γt (fun _ => []) F_abs Ω := by
  unfold InterpAbsShrDagEager
  isplitr; { ipureintro; rw [hnil]; simp }
  · rw [hnil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
private theorem os_perm_flatMap {α β : Type _} (f : α → List β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y zs => simpa only [List.flatMap_cons, ← List.append_assoc] using (List.perm_append_comm (l₁ := f y) (l₂ := f x)).append_right (zs.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem InterpAbsShrDagEager_absPerm
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} (hperm : Ω₁.abs.Perm Ω₂.abs) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω₁ ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω₂ := by
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨((os_perm_flatMap (fun A => shrReqs A.id) hperm).map Prod.fst).nodup_iff.mp hnd,
      fun A hA => hmem A (hperm.symm.subset hA),
      fun aid haid => hfr aid fun ⟨A, hA, hid⟩ => haid ⟨A, hperm.subset hA, hid⟩⟩
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1; iexact Hlist
theorem OwnAbsShrEntryEager_congr_ctx
    (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (shrReqs : List (LLBC.Loan × Qp))
    (A : RegionAbs) (fs : List AbsEntryFrac)
    (hL : ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hL_req : ∀ p ∈ shrReqs, L₁ p.1 = L₂ p.1)
    (hS_req : ∀ p ∈ shrReqs, S₁.get? (L₁ p.1) = S₂.get? (L₂ p.1)) :
    OwnAbsShrEntryEager env L₁ Γ₁ Γ_symB₁ S₁ γt shrReqs A fs ⊣⊢@{IProp GF}
      OwnAbsShrEntryEager env L₂ Γ₂ Γ_symB₂ S₂ γt shrReqs A fs := by
  have hmem_congr : ∀ pred : (AbsProjEntry × AbsEntryFrac) → Bool,
      ([∗list] p ∈ (A.entries.zip fs).filter pred, InterpAbsEntryF env L₁ Γ₁ Γ_symB₁ S₁ γt p.1 p.2) ⊣⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip fs).filter pred, InterpAbsEntryF env L₂ Γ₂ Γ_symB₂ S₂ γt p.1 p.2) := fun pred => by
    have hdir : ∀ (La Lb : LLBC.Loan → LLBC.Loan) (Γa Γb : SymValTypedEnv T GF Eff pc)
        (Γba Γbb : SymBValEnv) (Sa Sb : ShrLoanPin T GF Eff pc),
        (∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true → La ℓ = Lb ℓ) →
        (∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γa.get? σ = Γb.get? σ) →
        (∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γba.get? σ = Γbb.get? σ) →
        (∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true → Γba.get? σ = some entry →
          (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → La ℓ = Lb ℓ) ∧
          (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
            Γa.get? σ' = Γb.get? σ') ∧
          (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
              entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
            Sa.get? (La ℓ) = Sb.get? (Lb ℓ))) →
        (∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
          Sa.get? (La ℓ) = Sb.get? (Lb ℓ)) →
        ([∗list] p ∈ (A.entries.zip fs).filter pred, InterpAbsEntryF env La Γa Γba Sa γt p.1 p.2) ⊢@{IProp GF}
          ([∗list] p ∈ (A.entries.zip fs).filter pred, InterpAbsEntryF env Lb Γb Γbb Sb γt p.1 p.2) := by
      intro La Lb Γa Γb Γba Γbb Sa Sb hLab hΓab hΓbab hExtab hSab
      apply BigSepL.bigSepL_mono
      intro _ ⟨e, f⟩ hm
      have he : e ∈ A.entries := (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm)).1).1
      exact (InterpAbsEntryF_congr_ctx env γt f (hLab e he) (hΓab e he) (hΓbab e he) (hExtab e he) (hSab e he)).1
    refine ⟨hdir L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ hL hΓ hΓ_symB hSymB_ext hS,
      hdir L₂ L₁ Γ₂ Γ₁ Γ_symB₂ Γ_symB₁ S₂ S₁ (fun e he ℓ h => (hL e he ℓ h).symm)
        (fun e he σ h => (hΓ e he σ h).symm) (fun e he σ h => (hΓ_symB e he σ h).symm)
        (fun e he σ entry hs hg =>
          ⟨fun ℓ h => ((hSymB_ext e he σ entry hs ((hΓ_symB e he σ hs).trans hg)).1 ℓ h).symm,
           fun σ' h => ((hSymB_ext e he σ entry hs ((hΓ_symB e he σ hs).trans hg)).2.1 σ' h).symm,
           fun ℓ h => ((hSymB_ext e he σ entry hs ((hΓ_symB e he σ hs).trans hg)).2.2 ℓ h).symm⟩)
        (fun e he ℓ h => (hS e he ℓ h).symm)⟩
  have h1 := hmem_congr (fun p => p.1.isLoanShr)
  have h2 := hmem_congr (fun p => !p.1.isLoanShr)
  unfold OwnAbsShrEntryEager
  cases shrReqs with
  | nil => exact BI.sep_congr .rfl (BI.sep_congr h1 h2)
  | cons p reqs =>
    have hreq := InterpAbsLoanShrIn_congr_ctx γt (p :: reqs) hL_req hS_req
    refine BI.sep_congr .rfl (BI.sep_congr h1 ?_)
    isplit <;> iintro H Hpool Hreqs
    · ihave Hreqs' := hreq.2 $$ Hreqs
      imod H $$ Hpool Hreqs' with ⟨Hpool', Hnl⟩
      imodintro; isplitl [Hpool']; { iexact Hpool' }
      iapply h2.1; iexact Hnl
    · ihave Hreqs' := hreq.1 $$ Hreqs
      imod H $$ Hpool Hreqs' with ⟨Hpool', Hnl⟩
      imodintro; isplitl [Hpool']; { iexact Hpool' }
      iapply h2.2; iexact Hnl
theorem InterpAbsShrDagEager_congr_ctx
    {env : HiTypeEnv T GF Eff pc}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
    (S₁ S₂ : ShrLoanPin T GF Eff pc) {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState}
    (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ,
      (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsShrDagEager env L₁ Γ₁ Γ_symB₁ S₁ γt shrReqs F_abs Ω ⊣⊢@{IProp GF}
      InterpAbsShrDagEager env L₂ Γ₂ Γ_symB₂ S₂ γt shrReqs F_abs Ω := by
  have hcongr : ∀ (La Lb : LLBC.Loan → LLBC.Loan) (Γa Γb : SymValTypedEnv T GF Eff pc)
      (Γba Γbb : SymBValEnv) (Sa Sb : ShrLoanPin T GF Eff pc),
      (∀ ℓ ∈ Ω.allLoans, La ℓ = Lb ℓ) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γa.get? σ = Γb.get? σ) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γba.get? σ = Γbb.get? σ) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
        Γba.get? σ = some entry →
        (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → La ℓ = Lb ℓ) ∧
        (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
          Γa.get? σ' = Γb.get? σ') ∧
        (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
            entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
          Sa.get? (La ℓ) = Sb.get? (Lb ℓ))) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ,
        (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
        Sa.get? (La ℓ) = Sb.get? (Lb ℓ)) →
      InterpAbsShrDagEager env La Γa Γba Sa γt shrReqs F_abs Ω ⊢@{IProp GF}
        InterpAbsShrDagEager env Lb Γb Γbb Sb γt shrReqs F_abs Ω := by
    intro La Lb Γa Γb Γba Γbb Sa Sb hLab hΓab hΓbab hExtab hSab
    unfold InterpAbsShrDagEager
    iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
    isplitr; { ipureintro; exact ⟨hnd, hmem, hfr⟩ }
    iapply (BigSepL.bigSepL_mono fun {_} {A} hm =>
      let hA := List.mem_of_getElem? hm
      (OwnAbsShrEntryEager_congr_ctx env γt (shrReqs A.id) A (F_abs A.id)
        (fun e he ℓ hcl => hLab ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr
          (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hcl⟩⟩)))))
        (hΓab A hA) (hΓbab A hA) (hExtab A hA) (hSab A hA)
        (fun p hp => by
          obtain ⟨snap, hsn⟩ := hmem A hA p hp
          exact hLab p.1 ((mem_allLoans_iff_containsLoan Ω p.1).mpr
            (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr p.1 snap, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))))
        (fun p hp => by
          obtain ⟨snap, hsn⟩ := hmem A hA p hp
          exact hSab A hA (.loanShr p.1 snap) hsn p.1 (Or.inl (by simp [AbsProjEntry.containsLoanShr])))).1)
    iexact Hlist
  refine ⟨hcongr L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ hL hΓ hΓ_symB hSymB_ext hS,
    hcongr L₂ L₁ Γ₂ Γ₁ Γ_symB₂ Γ_symB₁ S₂ S₁ (fun ℓ h => (hL ℓ h).symm)
      (fun A hA e he σ h => (hΓ A hA e he σ h).symm)
      (fun A hA e he σ h => (hΓ_symB A hA e he σ h).symm)
      (fun A hA e he σ entry hs hg =>
        ⟨fun ℓ h => ((hSymB_ext A hA e he σ entry hs ((hΓ_symB A hA e he σ hs).trans hg)).1 ℓ h).symm,
         fun σ' h => ((hSymB_ext A hA e he σ entry hs ((hΓ_symB A hA e he σ hs).trans hg)).2.1 σ' h).symm,
         fun ℓ h => ((hSymB_ext A hA e he σ entry hs ((hΓ_symB A hA e he σ hs).trans hg)).2.2 ℓ h).symm⟩)
      (fun A hA e he ℓ h => (hS A hA e he ℓ h).symm)⟩

/-! ### `SymBLeafCoherent`, `CharonExtPinHook`, `CharonStateWit`, & `CharonStateInterp` -/
/-- Coherence of a single Layer-1 / Layer-2 binding `(σ, τ')` under `(Γ, vals)`. -/
def SymBindingCoherent {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (Γ : SymValTypedEnv T GF Eff pc) (vals : SymValEnv ctx)
    (σ : SymId) (τ' : SymTy) : Prop :=
  (∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ' = some H)
    (a_hi : H.HiTy) (a_l1 : ctx.carrier τ'),
    Γ.Binds σ H a_hi ∧ vals σ τ' = some a_l1 ∧ bridge.rel τ' H hres a_l1 a_hi) ∨
  (∃ (elemTy' : SymTy) (len : Nat)
    (H : HiTyRel T GF Eff pc) (hres : env.resolve? (.array elemTy' len) = some H)
    (a_hi : H.HiTy) (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len)),
    τ' = .slice elemTy' ∧
    Γ.Binds σ H a_hi ∧
    vals σ (.slice elemTy') = some a_sl ∧
    vals σ (.array elemTy' len) = some a_arr ∧
    (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
    cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
    bridge.rel (.array elemTy' len) H hres a_arr a_hi)
/-- Typed plain-`.sym` membership predicate over recursive `SymBInnerSnap` trees (`[P1-1]`). -/
abbrev SymBInnerSnap.ContainsPlainSymTy (σ : SymId) (τ₀ : SymTy) : SymBInnerSnap → Prop :=
  SymBInnerContainsSymTy σ τ₀
theorem SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy
    {σ : SymId} {τ₀ : SymTy} :
    ∀ {s : SymBInnerSnap}, s.ContainsPlainSymTy σ τ₀ → s.containsPlainSym σ = true :=
  fun h => h.containsPlainSym
/-- Retired-`.sym` leaf coherence inside active `Γ_symB` entries relative to ghost `vals_symB`
    and runtime `env_exec.vals`. -/
def SymBLeafCoherent {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (vals_symB : SymValEnv ctx) (env_exec : SymExecEnv ctx) : Prop :=
  (∀ s ∈ Ω.allSyms, ∀ τ, vals_symB s τ = env_exec.vals s τ) ∧
  (∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → vals_symB.stat ℓ ty = env_exec.vals.stat ℓ ty) ∧
  (∀ σ e, Ω.containsSymB σ → Γ_symB.get? σ = some e →
    (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → SymBindingCoherent env ctx bridge Γ vals_symB s τ₀) ∧
    (∀ s τ₀, e.inner.ContainsPlainSymTy s τ₀ → SymBindingCoherent env ctx bridge Γ vals_symB s τ₀))
/-- Sync `vals_symB` at `σ` to `env_vals` before inserting `(σ, τ, a)` so all `τ' ≠ τ` agree with `env_vals`. -/
def _root_.Aeneas.Sym.SymValEnv.syncAndInsert {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (vals_symB env_vals : SymValEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) : SymValEnv ctx :=
  ({ vals_symB with sym := fun s' τ' => if s' == σ then env_vals s' τ' else vals_symB s' τ' }).insert σ τ a
theorem SymBLeafCoherent_syncAndInsert_evacuated {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {Ω Ω' : SymState}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec : SymExecEnv ctx}
    {σ : SymId} {τ : SymTy} {a : ctx.carrier τ}
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (hsub_symB : ∀ σ₀, Ω'.containsSymB σ₀ → Ω.containsSymB σ₀)
    (hevac : ∀ σ₀ e, Ω'.containsSymB σ₀ → Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀)
    (hΩ'_all : ∀ s ∈ Ω'.allSyms, s = σ ∨ s ∈ Ω.allSyms)
    (hsub_stat : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty := by intro _ _ h; exact h) :
    SymBLeafCoherent env ctx bridge Ω' Γ Γ_symB
      (vals_symB.syncAndInsert env_exec.vals σ τ a) (env_exec.insertVal σ τ a) := by
  have hcontains_of_ty : ∀ {s : SymId} {τ₀ : SymTy} {v : SymVal},
      symValContainsSymTy s τ₀ v → v.containsSym s = true := by
    intro s τ₀ v h; induction h <;> simp_all [SymVal.containsSym]
    all_goals exact ⟨_, ‹_›, ‹_›⟩
  have hsync_ne : ∀ {s : SymId} (τ₀ : SymTy), s ≠ σ →
      (vals_symB.syncAndInsert env_exec.vals σ τ a) s τ₀ = vals_symB s τ₀ := by
    intro s τ₀ hne
    change (({ vals_symB with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB s' τ' }).insert σ τ a) s τ₀ = vals_symB s τ₀
    rw [SymValEnv.insert_ne _ τ τ₀ a (Or.inl hne)]
    change (if s == σ then env_exec.vals s τ₀ else vals_symB s τ₀) = vals_symB s τ₀
    simp [beq_false_of_ne hne]
  have hbind_ne : ∀ {s : SymId} {τ₀ : SymTy}, s ≠ σ →
      SymBindingCoherent env ctx bridge Γ vals_symB s τ₀ →
      SymBindingCoherent env ctx bridge Γ (vals_symB.syncAndInsert env_exec.vals σ τ a) s τ₀ := by
    intro s τ₀ hne hbc
    rcases hbc with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
        ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, (hsync_ne τ₀ hne).trans hv, hrel⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb,
        (hsync_ne (.slice el) hne).trans hsl, (hsync_ne (.array el len) hne).trans harr, hl, hc, hrel⟩
  refine ⟨fun s hs τ₀ => ?_, fun ℓ ty hst => hsb.2.1 ℓ ty (hsub_stat ℓ ty hst), fun σ₀ e hσ₀ hg => ?_⟩
  · rcases hΩ'_all s hs with rfl | hsΩ
    · by_cases hτ : τ₀ = τ
      · subst hτ
        change (({ vals_symB with sym := fun s' τ' => if s' == s then env_exec.vals s' τ' else vals_symB s' τ' }).insert s τ₀ a) s τ₀ =
          (env_exec.vals.insert s τ₀ a) s τ₀
        simp [SymValEnv.insert_self]
      · change (({ vals_symB with sym := fun s' τ' => if s' == s then env_exec.vals s' τ' else vals_symB s' τ' }).insert s τ a) s τ₀ =
          (env_exec.vals.insert s τ a) s τ₀
        rw [SymValEnv.insert_ne _ τ τ₀ a (Or.inr hτ), SymValEnv.insert_ne _ τ τ₀ a (Or.inr hτ)]
        change (if s == s then env_exec.vals s τ₀ else vals_symB s τ₀) = env_exec.vals s τ₀
        simp
    · by_cases hst : s = σ ∧ τ₀ = τ
      · obtain ⟨rfl, rfl⟩ := hst
        change (({ vals_symB with sym := fun s' τ' => if s' == s then env_exec.vals s' τ' else vals_symB s' τ' }).insert s τ₀ a) s τ₀ =
          (env_exec.vals.insert s τ₀ a) s τ₀
        simp [SymValEnv.insert_self]
      · have hne : s ≠ σ ∨ τ₀ ≠ τ := by
          by_cases hs1 : s = σ; { exact Or.inr fun ht => hst ⟨hs1, ht⟩ }; { exact Or.inl hs1 }
        change (({ vals_symB with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB s' τ' }).insert σ τ a) s τ₀ =
          (env_exec.vals.insert σ τ a) s τ₀
        rw [SymValEnv.insert_ne _ τ τ₀ a hne, SymValEnv.insert_ne _ τ τ₀ a hne]
        change (if s == σ then env_exec.vals s τ₀ else vals_symB s τ₀) = env_exec.vals s τ₀
        by_cases hs1 : s = σ
        · subst hs1; simp
        · simp [beq_false_of_ne hs1, hsb.1 s hsΩ τ₀]
  · have hb0 := hsb.2.2 σ₀ e (hsub_symB σ₀ hσ₀) hg
    have he0 := hevac σ₀ e hσ₀ hg
    refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
    · have hne : s ≠ σ := fun heq => by subst heq; have hc := hcontains_of_ty hs; rw [he0.1] at hc; cases hc
      exact hbind_ne hne (hb0.1 s τ₀ hs)
    · have hne : s ≠ σ := fun heq => by subst heq; exact absurd hs (he0.2 τ₀)
      exact hbind_ne hne (hb0.2 s τ₀ hs)
theorem SymBLeafCoherent_insertVal_evacuated {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {Ω Ω' : SymState}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec : SymExecEnv ctx}
    {σ : SymId} {τ : SymTy} {a : ctx.carrier τ}
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (hsub_symB : ∀ σ₀, Ω'.containsSymB σ₀ → Ω.containsSymB σ₀)
    (hsync : ∀ τ₀, τ₀ ≠ τ → vals_symB σ τ₀ = env_exec.vals σ τ₀)
    (hevac : ∀ σ₀ e, Ω'.containsSymB σ₀ → Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀)
    (hΩ'_all : ∀ s ∈ Ω'.allSyms, s = σ ∨ s ∈ Ω.allSyms)
    (hsub_stat : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty := by intro _ _ h; exact h) :
    SymBLeafCoherent env ctx bridge Ω' Γ Γ_symB (vals_symB.insert σ τ a) (env_exec.insertVal σ τ a) := by
  have hcontains_of_ty : ∀ {s : SymId} {τ₀ : SymTy} {v : SymVal},
      symValContainsSymTy s τ₀ v → v.containsSym s = true := by
    intro s τ₀ v h; induction h <;> simp_all [SymVal.containsSym]
    all_goals exact ⟨_, ‹_›, ‹_›⟩
  have hbind_ne : ∀ {s : SymId} {τ₀ : SymTy}, s ≠ σ →
      SymBindingCoherent env ctx bridge Γ vals_symB s τ₀ →
      SymBindingCoherent env ctx bridge Γ (vals_symB.insert σ τ a) s τ₀ := by
    intro s τ₀ hne hbc
    rcases hbc with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
        ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, (SymValEnv.insert_ne _ τ τ₀ a (Or.inl hne)).trans hv, hrel⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb,
        (SymValEnv.insert_ne _ τ (.slice el) a (Or.inl hne)).trans hsl,
        (SymValEnv.insert_ne _ τ (.array el len) a (Or.inl hne)).trans harr, hl, hc, hrel⟩
  refine ⟨fun s hs τ₀ => ?_, fun ℓ ty hst => hsb.2.1 ℓ ty (hsub_stat ℓ ty hst), fun σ₀ e hσ₀ hg => ?_⟩
  · rcases hΩ'_all s hs with rfl | hsΩ
    · by_cases hτ : τ₀ = τ
      · subst hτ; exact (SymValEnv.insert_self vals_symB s τ₀ a).trans (SymValEnv.insert_self env_exec.vals s τ₀ a).symm
      · change (vals_symB.insert s τ a) s τ₀ = (env_exec.vals.insert s τ a) s τ₀
        rw [SymValEnv.insert_ne _ τ τ₀ a (Or.inr hτ), SymValEnv.insert_ne _ τ τ₀ a (Or.inr hτ)]
        exact hsync τ₀ hτ
    · by_cases hst : s = σ ∧ τ₀ = τ
      · obtain ⟨rfl, rfl⟩ := hst
        exact (SymValEnv.insert_self vals_symB s τ₀ a).trans (SymValEnv.insert_self env_exec.vals s τ₀ a).symm
      · have hne : s ≠ σ ∨ τ₀ ≠ τ := by
          by_cases hs1 : s = σ; { exact Or.inr fun ht => hst ⟨hs1, ht⟩ }; { exact Or.inl hs1 }
        change (vals_symB.insert σ τ a) s τ₀ = (env_exec.vals.insert σ τ a) s τ₀
        rw [SymValEnv.insert_ne _ τ τ₀ a hne, SymValEnv.insert_ne _ τ τ₀ a hne]
        exact hsb.1 s hsΩ τ₀
  · have hb0 := hsb.2.2 σ₀ e (hsub_symB σ₀ hσ₀) hg
    have he0 := hevac σ₀ e hσ₀ hg
    refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
    · have hne : s ≠ σ := fun heq => by subst heq; have hc := hcontains_of_ty hs; rw [he0.1] at hc; cases hc
      exact hbind_ne hne (hb0.1 s τ₀ hs)
    · have hne : s ≠ σ := fun heq => by subst heq; exact absurd hs (he0.2 τ₀)
      exact hbind_ne hne (hb0.2 s τ₀ hs)

/-! ### `ExtRootLoanMapInj` (`ExtMutInState`, without `AbsHostedLoanShrPA`) -/
/-- Extended physical root loans for `ExtRootLoanMapInj`: `SymHole`-hosted `.loanShr`, static loans
    (`(Ω.getStaticLoan? ℓ).isSome = true`, covering both crate globals and dynamic `&'static T`),
    `SymHole`-hosted `.loanMut`, and `ExtMutInState`. -/
def IsExtPhysicalRootLoan (ext : ExtSigEnv) (Ω : SymState)
    (_sglob : StaticGlobalEnv T GF Eff pc) (ℓ : LLBC.Loan) : Prop :=
  SymHoleHostedLoanShr Ω ℓ ∨
  (Ω.getStaticLoan? ℓ).isSome = true ∨
  SymHoleHostedLoanMut Ω ℓ ∨
  ExtMutInState ext Ω ℓ
/-- Physical-root-loan injectivity of `L` on raw `Ω` with full-state `ExtMutInState` coverage
    and disjointness between `SymHole`-hosted and `Ω.abs`-hosted shared loans. -/
structure ExtRootLoanMapInj (ext : ExtSigEnv) (Ω : SymState)
    (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) : Prop where
  staticId : ∀ e ∈ sglob.entries, ∀ ty, Ω.getStaticLoan? e.staticLoan = some ty → L e.staticLoan = e.staticLoan
  rootInj : ∀ ℓ₁ ℓ₂,
    IsExtPhysicalRootLoan ext Ω sglob ℓ₁ → IsExtPhysicalRootLoan ext Ω sglob ℓ₂ → L ℓ₁ = L ℓ₂ → ℓ₁ = ℓ₂
  nonStaticDisj :
    ∀ ℓ, (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ) →
      ∀ e ∈ sglob.entries, L ℓ ≠ e.staticLoan
  symAbsPhysDisj :
    ∀ ℓ₁ ℓ₂, SymHoleHostedLoanShr Ω ℓ₁ → AbsHostedLoanShr Ω ℓ₂ → L ℓ₁ ≠ L ℓ₂
namespace ExtRootLoanMapInj
theorem empty (ext : ExtSigEnv) (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    ExtRootLoanMapInj ext SymState.empty sglob L where
  staticId _ _ _ h := by simp at h
  rootInj ℓ₁ _ h1 := by
    exfalso
    rcases h1 with ⟨h, _, hr⟩ | hst | ⟨h, _, hr⟩ | ⟨_, hbm⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · simp at hst
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · rcases hbm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
      · simp [SymState.getLocal?, SymState.empty] at hx
      · simp [SymState.getAnon?, SymState.empty] at hu
      · cases hA
  nonStaticDisj ℓ h := by
    exfalso
    rcases h with ⟨h, _, hr⟩ | ⟨h, _, hr⟩ | ⟨_, hbm⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · rcases hbm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
      · simp [SymState.getLocal?, SymState.empty] at hx
      · simp [SymState.getAnon?, SymState.empty] at hu
      · cases hA
  symAbsPhysDisj ℓ₁ _ h1 := by
    exfalso
    rcases h1 with ⟨h, _, hr⟩
    cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
theorem toRootLoanMapInj {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {ext : ExtSigEnv} {Ω : SymState} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {L : LLBC.Loan → LLBC.Loan}
    (hsig : ∀ gid entry, sglobSig gid = some entry → ∃ eg ∈ sglob.entries, eg.staticLoan = entry.loanId)
    (hf : ExtRootLoanMapInj ext Ω sglob L) :
    RootLoanMapInj ext (Ω.crateStaticView sglobSig) sglob L where
  staticId ℓ ty h := by
    rw [crateStaticView_getStaticLoan?_eq_some_iff] at h
    obtain ⟨hΩ, gid, entry, hsg, rfl⟩ := h
    obtain ⟨eg, heg, heq⟩ := hsig gid entry hsg
    rw [← heq]; exact hf.staticId eg heg ty (heq ▸ hΩ)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have lift : ∀ {ℓ}, IsPhysicalRootLoan ext (Ω.crateStaticView sglobSig) ℓ →
        IsExtPhysicalRootLoan ext Ω sglob ℓ := fun h => by
      rcases h with ⟨sh, sn, hr⟩ | hst | ⟨sh, ty, hr⟩ | ⟨he, A, hA, _, hbm⟩
      · exact Or.inl ⟨sh, sn, by cases sh <;> simpa [SymHole.read?] using hr⟩
      · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hst
        obtain ⟨hΩ, _⟩ := (crateStaticView_getStaticLoan?_eq_some_iff sglobSig Ω _ ty).mp hty
        exact Or.inr (Or.inl (by simp [hΩ]))
      · exact Or.inr (Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa [SymHole.read?] using hr⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨he, Or.inr (Or.inr ⟨A, by simpa using hA, hbm⟩)⟩))
    exact hf.rootInj ℓ₁ ℓ₂ (lift h1) (lift h2) heq
  nonStaticDisj ℓ hns e he := by
    refine hf.nonStaticDisj ℓ ?_ e he
    rcases hns with ⟨sh, sn, hr⟩ | ⟨sh, ty, hr⟩ | ⟨hext, A, hA, hc, hbm⟩
    · exact Or.inl ⟨sh, sn, by cases sh <;> simpa [SymHole.read?] using hr⟩
    · exact Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa [SymHole.read?] using hr⟩)
    · exact Or.inr (Or.inr ⟨hext, Or.inr (Or.inr ⟨A, by simpa using hA, hbm⟩)⟩)
theorem mono {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : ExtRootLoanMapInj ext Ω sglob L)
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty → Ω.getStaticLoan? e.staticLoan = some ty)
    (hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan ext Ω' sglob ℓ → IsExtPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hsubSymShr : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ)
    (hsubAbsShr : ∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ) :
    ExtRootLoanMapInj ext Ω' sglob L where
  staticId e he ty h := hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he
  symAbsPhysDisj ℓ₁ ℓ₂ h1 h2 := hf.symAbsPhysDisj ℓ₁ ℓ₂ (hsubSymShr ℓ₁ h1) (hsubAbsShr ℓ₂ h2)
theorem alias_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : ExtRootLoanMapInj ext Ω sglob L) (ℓ_fresh ℓ₀ : LLBC.Loan)
    (hnotRoot : ¬ IsExtPhysicalRootLoan ext Ω' sglob ℓ_fresh)
    (hnotAbs : ¬ AbsHostedLoanShr Ω' ℓ_fresh)
    (hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan ext Ω' sglob ℓ → IsExtPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hsubSymShr : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ)
    (hsubAbsShr : ∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ)
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty → Ω.getStaticLoan? e.staticLoan = some ty) :
    ExtRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_fresh then L ℓ₀ else L ℓ') where
  staticId e he ty h := by
    have hne : e.staticLoan ≠ ℓ_fresh := fun heq =>
      hnotRoot (heq ▸ Or.inr (Or.inl (by simp [h])))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h1)
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h2)
    simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
    exact hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := by
    have hr : IsExtPhysicalRootLoan ext Ω' sglob ℓ := by
      rcases hns with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    have hne : ℓ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ hr)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he
  symAbsPhysDisj ℓ₁ ℓ₂ h1 h2 := by
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ Or.inl h1)
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hnotAbs (h ▸ h2)
    simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte]
    exact hf.symAbsPhysDisj ℓ₁ ℓ₂ (hsubSymShr ℓ₁ h1) (hsubAbsShr ℓ₂ h2)
theorem fresh_root_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : ExtRootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_phys : LLBC.Loan)
    (hfreshRoot : ¬ IsExtPhysicalRootLoan ext Ω sglob ℓ_new)
    (hfreshAbs : ¬ AbsHostedLoanShr Ω ℓ_new)
    (hdisjNew : ¬ (SymHoleHostedLoanShr Ω' ℓ_new ∧ AbsHostedLoanShr Ω' ℓ_new))
    (hnewNotStat : ∀ ty, Ω'.getStaticLoan? ℓ_new ≠ some ty)
    (hphysFresh : ∀ ℓ, IsExtPhysicalRootLoan ext Ω sglob ℓ → L ℓ ≠ ℓ_phys)
    (hphysFreshAbs : ∀ ℓ, AbsHostedLoanShr Ω ℓ → L ℓ ≠ ℓ_phys)
    (hphysNonStat : ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan)
    (hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan ext Ω' sglob ℓ → ℓ = ℓ_new ∨ IsExtPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      ℓ = ℓ_new ∨
        (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hsubSymShr : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → ℓ = ℓ_new ∨ SymHoleHostedLoanShr Ω ℓ)
    (hsubAbsShr : ∀ ℓ, AbsHostedLoanShr Ω' ℓ → ℓ = ℓ_new ∨ AbsHostedLoanShr Ω ℓ)
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty → Ω.getStaticLoan? e.staticLoan = some ty) :
    ExtRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_new then ℓ_phys else L ℓ') where
  staticId e he ty h := by
    have hne : e.staticLoan ≠ ℓ_new := fun heq => hnewNotStat ty (heq ▸ h)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    rcases hsubRoot ℓ₁ h1 with rfl | h1' <;> rcases hsubRoot ℓ₂ h2 with rfl | h2'
    · rfl
    · have hne2 : ℓ₂ ≠ ℓ₁ := fun h => hfreshRoot (h ▸ h2')
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne2] at heq
      exact absurd heq.symm (hphysFresh ℓ₂ h2')
    · have hne1 : ℓ₁ ≠ ℓ₂ := fun h => hfreshRoot (h ▸ h1')
      simp only [beq_false_of_ne hne1, beq_self_eq_true, ↓reduceIte] at heq
      exact absurd heq (hphysFresh ℓ₁ h1')
    · have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfreshRoot (h ▸ h1')
      have hne2 : ℓ₂ ≠ ℓ_new := fun h => hfreshRoot (h ▸ h2')
      simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
      exact hf.rootInj ℓ₁ ℓ₂ h1' h2' heq
  nonStaticDisj ℓ hns e he := by
    rcases hsubNonStat ℓ hns with rfl | hns'
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hphysNonStat e he
    · have hr : IsExtPhysicalRootLoan ext Ω sglob ℓ := by
        rcases hns' with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
      have hne : ℓ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hr)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hf.nonStaticDisj ℓ hns' e he
  symAbsPhysDisj ℓ₁ ℓ₂ h1 h2 := by
    rcases hsubSymShr ℓ₁ h1 with rfl | h1' <;> rcases hsubAbsShr ℓ₂ h2 with rfl | h2'
    · exact absurd ⟨h1, h2⟩ hdisjNew
    · have hne2 : ℓ₂ ≠ ℓ₁ := fun h => hfreshAbs (h ▸ h2')
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne2]
      exact (hphysFreshAbs ℓ₂ h2').symm
    · have hne1 : ℓ₁ ≠ ℓ₂ := fun h => hfreshRoot (h ▸ Or.inl h1')
      simp only [beq_false_of_ne hne1, beq_self_eq_true, ↓reduceIte]
      exact hphysFresh ℓ₁ (Or.inl h1')
    · have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfreshRoot (h ▸ Or.inl h1')
      have hne2 : ℓ₂ ≠ ℓ_new := fun h => hfreshAbs (h ▸ h2')
      simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte]
      exact hf.symAbsPhysDisj ℓ₁ ℓ₂ h1' h2'
/-- Extend `ExtRootLoanMapInj` when pushing a fresh `AbsHostedLoanShr` loan `ℓ_new ↦ ℓ_phys`
    where `ℓ_phys` avoids all `SymHoleHostedLoanShr` loans (`symAbsPhysDisj`). -/
theorem push_abs_shr {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hf : ExtRootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_phys : LLBC.Loan)
    (hfreshRoot : ¬ IsExtPhysicalRootLoan ext Ω sglob ℓ_new)
    (hnewNotStat : ∀ ty, Ω'.getStaticLoan? ℓ_new ≠ some ty)
    (hphysSymFresh : ∀ ℓ, SymHoleHostedLoanShr Ω ℓ → L ℓ ≠ ℓ_phys)
    (hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan ext Ω' sglob ℓ → IsExtPhysicalRootLoan ext Ω sglob ℓ)
    (hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ))
    (hsubSymShr : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ)
    (hsubAbsShr : ∀ ℓ, AbsHostedLoanShr Ω' ℓ → ℓ = ℓ_new ∨ AbsHostedLoanShr Ω ℓ)
    (hstatEq : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty → Ω.getStaticLoan? e.staticLoan = some ty) :
    ExtRootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_new then ℓ_phys else L ℓ') where
  staticId e he ty h := by
    have hne : e.staticLoan ≠ ℓ_new := fun heq => hnewNotStat ty (heq ▸ h)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.staticId e he ty (hstatEq e he ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hsubRoot ℓ₁ h1)
    have hne2 : ℓ₂ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hsubRoot ℓ₂ h2)
    simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
    exact hf.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := by
    have hr : IsExtPhysicalRootLoan ext Ω sglob ℓ := by
      rcases hsubNonStat ℓ hns with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    have hne : ℓ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hr)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hf.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he
  symAbsPhysDisj ℓ₁ ℓ₂ h1 h2 := by
    have h1' := hsubSymShr ℓ₁ h1
    have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfreshRoot (h ▸ Or.inl h1')
    simp only [beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte]
    rcases hsubAbsShr ℓ₂ h2 with rfl | h2'
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hphysSymFresh ℓ₁ h1'
    · by_cases h2n : ℓ₂ = ℓ_new
      · subst h2n; simp only [beq_self_eq_true, ↓reduceIte]; exact hphysSymFresh ℓ₁ h1'
      · simp only [beq_false_of_ne h2n, Bool.false_eq_true, ↓reduceIte]; exact hf.symAbsPhysDisj ℓ₁ ℓ₂ h1' h2'
end ExtRootLoanMapInj
theorem FullRootLoanMapInj.toExtRootLoanMapInj {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hstat : ∀ ℓ, (Ω.getStaticLoan? ℓ).isSome = true → ∃ e ∈ sglob.entries, e.staticLoan = ℓ)
    (hdisj : ∀ ℓ₁ ℓ₂, SymHoleHostedLoanShr Ω ℓ₁ → AbsHostedLoanShr Ω ℓ₂ → L ℓ₁ ≠ L ℓ₂)
    (hf : FullRootLoanMapInj ext Ω sglob L) : ExtRootLoanMapInj ext Ω sglob L :=
  ⟨hf.staticId,
   fun ℓ₁ ℓ₂ h1 h2 =>
     have lift : ∀ {ℓ}, IsExtPhysicalRootLoan ext Ω sglob ℓ → IsFullPhysicalRootLoan ext Ω sglob ℓ :=
       fun h => h.imp_right fun h => h.imp (fun hs => let ⟨e, he, hq⟩ := hstat _ hs; ⟨e, he, hq, hs⟩) id
     hf.rootInj ℓ₁ ℓ₂ (lift h1) (lift h2),
   hf.nonStaticDisj, hdisj⟩
/-- Separated opaque borrow-bearing ADT handle entry (`Batch 158 [P1-HM-2]`). -/
structure OpaqueSymBEntry (T : Type) [Target T] {Eff : _root_.ITree.Effect.{0}}
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors.{0}) : Type 2 where
  σ      : SymId
  id     : TypeDeclId
  rs     : List RegionVar
  ts     : List SymTy
  cs     : List Int
  trs    : List SymTraitRef
  v_llbc : LLBCVal
  mv     : MrValue
  ty_mr  : _root_.MiniRust.Ty
  res    : IProp GF
def OpaqueSymBEntry.renameSymB {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {GF : BundledGFunctors.{0}}
    (σ_new σ_old : SymId) (e : OpaqueSymBEntry T ctx GF) : OpaqueSymBEntry T ctx GF :=
  { e with σ := if e.σ == σ_old then σ_new else e.σ }
/-- Non-circular witness-sharing hook for `CharonExtPinInv` (`M64`, reading strictly `Ω` and
    the exact 9 raw `wit` fields `L`, `S`, `slotRes`, `U`, `edges`, `ectx`, `F_abs`, `shrReqs`,
    `extShrRetired`). Defaulted to `fun _ _ _ _ _ _ _ _ _ _ => True`. -/
abbrev CharonExtPinHook (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) : Type 1 :=
  SymState → (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc →
    SlotResMap sc.ctx GF → (LLBC.Loan → Option Nat) →
    List (HandoffEdge sc.ctx GF) → EdgeResCtx sc.ctx GF →
    (AbsId → List AbsEntryFrac) → (AbsId → List (LLBC.Loan × Qp)) →
    List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) → Prop
/-- Single bundled existential witness for `CharonStateInterp` (`Type 2`). -/
structure CharonStateWit {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : Type 2 where
  L         : LLBC.Loan → LLBC.Loan
  Γ         : SymValTypedEnv T GF Eff pc
  Γ_symB    : SymBValEnv
  vals_symB : SymValEnv sc.ctx := env_exec.vals
  S         : ShrLoanPin T GF Eff pc
  anonTy?   : LLBC.Unnamed → Option SymTy
  anonApp?  : LLBC.Unnamed → Option TyApp := fun _ => none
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
  shrReqsNil : ∀ aid, shrReqs aid = [] := by
    intro aid; try rfl
    try simp +zetaDelta [*]
  loanTy?   : LLBC.Loan → Option _root_.MiniRust.Ty
  ledger    : LocalShrLoanLedger T GF Eff pc sc.env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms
  callShrBag    : CallShrWandsBag T GF Eff pc S L γt := CallShrWandsBag.empty S L γt
  callShrBagRetPinned :
    ∀ w ∈ callShrBag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true := by
    intro _ h; simp +zetaDelta [CallShrWandsBag.empty] at h
  callShrBagParkedPinned :
    ∀ w ∈ callShrBag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true := by
    intro _ h; simp +zetaDelta [CallShrWandsBag.empty] at h
  callShrSubpinsPinned :
    ∀ s ∈ callShrBag.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (S.get? (L ℓ)).isSome = true) := by
    intro _ h; simp +zetaDelta [CallShrWandsBag.empty] at h
  absLedger     : AbsShrLoanLedger T GF Eff pc sc.env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms callShrBag.cancelledFracSym
  statRes       : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω.crateStaticView sc.sglobSig)
  dynStatRes    : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S L γt env_exec.vals Ω
  extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) := []
  localShrSide  : LocalShrSidecar T GF Eff pc sc.env γt := LocalShrSidecar.empty sc.env γt
  absShrSide    : AbsShrSidecar T GF Eff pc sc.env γt := AbsShrSidecar.empty sc.env γt
  placePin      : BackSlotKey → List MrPlace := fun _ => []
  slotResWit    : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes) := none
  Γ_symB_free   : SymBValEnv := Γ_symB
  F_abs_free    : AbsId → List AbsEntryFrac := F_abs
  extShrLoans   : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅
  extShrLoansSub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ sc.ext.shrLoans := by
    intro _ _ h; simp +zetaDelta at h
  opaqueSymBBag : List (OpaqueSymBEntry T sc.ctx GF) := []
attribute [simp] CharonStateWit.shrReqsNil
noncomputable def CharonExtRetEntryProp {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt))
    (r : LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) : IProp GF :=
  iprop(r.2.2.2.tokOf γt r.2.2.1 r.2.1 ∨
    ⌜r.2.2.2.isCallRetHi = false ∧
      ∃ rel ∈ relays, rel.ℓ_phys = r.2.1 ∧ rel.q_tot = r.2.2.1 ∧ rel.pin = r.2.2.2⌝)
noncomputable def CharonExtRetInv {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt))
    (extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc))
    (ectx : EdgeResCtx ctx GF := {})
    (opaqueBag : List (OpaqueSymBEntry T ctx GF) := []) : IProp GF :=
  iprop(([∗list] r ∈ extRet, CharonExtRetEntryProp relays r) ∗ ectx.spWireInv ∗
    ([∗list] e ∈ opaqueBag, e.res))
theorem CharonExtRetInv_nil {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)) :
    CharonExtRetInv (ctx := ctx) relays [] ({} : EdgeResCtx ctx GF) ⊣⊢@{IProp GF} iprop(emp) := by
  unfold CharonExtRetInv
  exact (BI.sep_congr BigSepL.bigSepL_nil (BI.sep_congr EdgeResCtx.spWireInv_empty BigSepL.bigSepL_nil)).trans
    (BI.emp_sep.trans BI.emp_sep)
theorem CharonExtRetList_congr_relays {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {relays₁ : List (CallRelayLedgerEntry T GF Eff pc S₁ L₁ γt)} {relays₂ : List (CallRelayLedgerEntry T GF Eff pc S₂ L₂ γt)}
    (extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc))
    (hrel : ∀ rel₁ ∈ relays₁, rel₁.pin.isCallRetHi = false →
      ∃ rel₂ ∈ relays₂, rel₂.ℓ_phys = rel₁.ℓ_phys ∧ rel₂.q_tot = rel₁.q_tot ∧ rel₂.pin = rel₁.pin) :
    ([∗list] r ∈ extRet, CharonExtRetEntryProp relays₁ r) ⊢@{IProp GF} ([∗list] r ∈ extRet, CharonExtRetEntryProp relays₂ r) := by
  apply BigSepL.bigSepL_mono; intro _ r _; unfold CharonExtRetEntryProp; iintro (Htok | %⟨hcr, rel₁, hm₁, hp, hq, hpin⟩)
  · ileft; iexact Htok
  · obtain ⟨rel₂, hm₂, hp₂, hq₂, hpin₂⟩ := hrel rel₁ hm₁ (hpin ▸ hcr); iright; ipureintro; exact ⟨hcr, rel₂, hm₂, hp₂.trans hp, hq₂.trans hq, hpin₂.trans hpin⟩
theorem CharonExtRetInv_congr {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {relays₁ : List (CallRelayLedgerEntry T GF Eff pc S₁ L₁ γt)} {relays₂ : List (CallRelayLedgerEntry T GF Eff pc S₂ L₂ γt)}
    {extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)} {ectx₁ ectx₂ : EdgeResCtx ctx GF}
    {opaqueBag₁ opaqueBag₂ : List (OpaqueSymBEntry T ctx GF)}
    (hrel : ∀ rel₁ ∈ relays₁, rel₁.pin.isCallRetHi = false →
      ∃ rel₂ ∈ relays₂, rel₂.ℓ_phys = rel₁.ℓ_phys ∧ rel₂.q_tot = rel₁.q_tot ∧ rel₂.pin = rel₁.pin)
    (hsp : ectx₁.spWireInv ⊢@{IProp GF} ectx₂.spWireInv := by exact .rfl)
    (hop : ([∗list] e ∈ opaqueBag₁, e.res) ⊢@{IProp GF} ([∗list] e ∈ opaqueBag₂, e.res) := by exact .rfl) :
    CharonExtRetInv relays₁ extRet ectx₁ opaqueBag₁ ⊢@{IProp GF}
      CharonExtRetInv relays₂ extRet ectx₂ opaqueBag₂ :=
  BI.sep_mono (CharonExtRetList_congr_relays extRet hrel) (BI.sep_mono hsp hop)
/-- Pure hole-hosting & `LLBCVal`-pinning invariant for `wit.opaqueSymBBag` (reduces to `True` on `[]`). -/
def OpaqueSymBBagCoherent {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (bag : List (OpaqueSymBEntry T sc.ctx GF)) : Prop :=
  (bag.map (·.σ)).Nodup ∧
  ∀ e ∈ bag,
    e.id ∈ sc.opaqueAdts ∧
    (∃ h : SymHole, h.read? Ω = some (.symB e.σ (.adt e.id e.rs e.ts e.cs e.trs))) ∧
    (∀ h : SymHole, ∀ τ', h.read? Ω = some (.symB e.σ τ') →
      τ' = .adt e.id e.rs e.ts e.cs e.trs ∧ holeLLBCVal? llbcLoc llbcAnon h = some e.v_llbc)
theorem OpaqueSymBBagCoherent.nil {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    OpaqueSymBBagCoherent sc Ω llbcLoc llbcAnon [] := ⟨.nil, fun _ h => by cases h⟩
def SymValHasMutBorrow : SymVal → Bool
  | .borrowMut _ _ => true
  | .box inner | .loanShr _ inner => SymValHasMutBorrow inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; SymValHasMutBorrow f
  | _ => false
termination_by v => sizeOf v
/-- Pure snapshot & context alignment between `Ω.abs` `.loanShr` entries and `wit.absShrSide` (`[P1-BOR-7B]`). -/
def AbsShrSidecarStateAligned {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (Ω : SymState) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (side : AbsShrSidecar T GF Eff pc env γt) : Prop :=
  ∀ A ∈ Ω.abs, ∀ ℓ snap, .loanShr ℓ snap ∈ A.entries →
    ∀ s ∈ side.entries, s.ℓ_root = ℓ →
      s.snap = snap ∧ snap.hasNoSymB = true ∧
      (s.topLevelOnly = false →
        snap.hasLoans = false ∧ SymValHasMutBorrow snap = false ∧
        (s.pin.ownsSnap = true → snap.hasBorrows = false) ∧
        (∀ ℓ₀, snap.containsLoan ℓ₀ = true → L ℓ₀ = s.L₀ ℓ₀) ∧
        (∀ σ, snap.containsSym σ = true → Γ.get? σ = s.Γ₀.get? σ) ∧
        (∀ σ, snap.containsSymB σ = true → Γ_symB.get? σ = s.Γ_symB₀.get? σ) ∧
        (∀ ℓ₀, (snap.containsLoanShr ℓ₀ = true ∨ snap.containsBorrowShrRes ℓ₀ = true) →
          S.get? (L ℓ₀) = s.S₀.get? (s.L₀ ℓ₀)))
theorem AbsShrSidecarStateAligned.empty_side {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (Ω : SymState) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) :
    AbsShrSidecarStateAligned Ω L Γ Γ_symB S (AbsShrSidecar.empty env γt) :=
  fun _ _ _ _ _ _ hs => by cases hs
/-- Semantic resolvability of borrow-free `.borrowMut` pointees in endable abstractions (`Batch 155 [P1-1]`). -/
def CharonEndableFlatMutResolvable {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState) : Prop :=
  ∀ A ∈ Ω.abs, A.canEnd = true →
    ∀ ℓ v ty, .borrowMut ℓ v ∈ A.entries → v.absBorrowMutPointeeTy? = some ty →
    ty.hasBorrows = false → Nonempty (sc.ctx.carrier ty) →
    (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H) ∧
    ((∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → isUnsizedTarget sc.env ty = true)
/-- Bundled Pass-6 pure invariants of `CharonStateInterpBody`. -/
structure CharonPass6Coh {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) : Prop where
  slotResWitSome   : wit.slotResWit.isSome = true
  ledgerPolyCompat : ∀ e ∈ wit.ledger.entries,
    SymTyAppCompat sc.env e.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e.polyTy)
  absShrAligned    : AbsShrSidecarStateAligned Ω wit.L wit.Γ wit.Γ_symB wit.S wit.absShrSide
  endableFlatMut   : CharonEndableFlatMutResolvable sc Ω
  opaqueBagCoh     : OpaqueSymBBagCoherent sc Ω wit.llbcLoc wit.llbcAnon wit.opaqueSymBBag
/-- Unsealed state interpretation body for `CharonStateInterp` (20 conjuncts). -/
noncomputable def CharonStateInterpBody {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans⌝ ∗
    ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      CharonPass6Coh sc γt Ω env_exec wit ∧
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
    sc.sglob.inv ∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
    wit.callShrBag.inv ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    wit.dynStatRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag)
/-- Sealed top-level symbolic state interpretation (`M47`): marked `@[irreducible]`. -/
@[irreducible] noncomputable def CharonStateInterp {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(∃ wit : CharonStateWit sc γt Ω env_exec,
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin)
/-- All conjuncts of `CharonStateInterpBody` except `OwnLocalSlots`. -/
noncomputable def CharonStateRestExceptLocals {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans⌝ ∗
    ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      CharonPass6Coh sc γt Ω env_exec wit ∧
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
    sc.sglob.inv ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
    wit.callShrBag.inv ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    wit.dynStatRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag)
/-- Companion `DagWirePreds` coherence bundle (`OwnStateSpecs` companion). -/
structure DagWirePredsCoherent {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  wirePreds  : DagWirePreds T GF Eff pc ctx
  shrSettled : RegionVar → IProp GF := fun _ => iprop(emp)
end CoreStateInterp

/-! ## Section 3: Zero-Unfold Core API & Pure Extractors -/
section ZeroUnfoldCoreAPI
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
theorem os_extRootLoanMapInj_of_sub {ext : ExtSigEnv} {Ω₁ Ω₂ : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hinj : ExtRootLoanMapInj ext Ω₁ sglob L)
    (hstat : ∀ e ∈ sglob.entries, ∀ ty, Ω₂.getStaticLoan? e.staticLoan = some ty → Ω₁.getStaticLoan? e.staticLoan = some ty)
    (hsubR : ∀ ℓ, IsExtPhysicalRootLoan ext Ω₂ sglob ℓ → IsExtPhysicalRootLoan ext Ω₁ sglob ℓ)
    (hsubNS : ∀ ℓ, (SymHoleHostedLoanShr Ω₂ ℓ ∨
        SymHoleHostedLoanMut Ω₂ ℓ ∨ ExtMutInState ext Ω₂ ℓ) →
      (SymHoleHostedLoanShr Ω₁ ℓ ∨
        SymHoleHostedLoanMut Ω₁ ℓ ∨ ExtMutInState ext Ω₁ ℓ))
    (hsubSymShr : ∀ ℓ, SymHoleHostedLoanShr Ω₂ ℓ → SymHoleHostedLoanShr Ω₁ ℓ)
    (hsubAbsShr : ∀ ℓ, AbsHostedLoanShr Ω₂ ℓ → AbsHostedLoanShr Ω₁ ℓ) :
    ExtRootLoanMapInj ext Ω₂ sglob L :=
  hinj.mono hstat hsubR hsubNS hsubSymShr hsubAbsShr
private theorem os_absEntry_containsLoan_of_containsBorrowShrRes {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : e.containsBorrowShrRes ℓ = true) : e.containsLoan ℓ = true := by
  cases e with
  | borrowShr _ _ => simpa [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] using h
  | borrowMut _ v | loanShr _ v =>
    simp only [AbsProjEntry.containsBorrowShrRes] at h
    simp [AbsProjEntry.containsLoan, SymVal.containsLoan_of_containsBorrowShrRes h]
  | _ => simp [AbsProjEntry.containsBorrowShrRes] at h
theorem os_extShrLoans_none_of_loanFresh {ext : ExtSigEnv} {Ω : SymState}
    {opaqueAdts : List TypeDeclId}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hsub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ ext.shrLoans)
    {ℓ : LLBC.Loan} (hfresh : Ω.LoanFresh ℓ) :
    extShrLoans[ℓ]? = none := by
  cases h : extShrLoans[ℓ]? with
  | none => rfl
  | some ty =>
    exfalso
    obtain ⟨A, hA, _, hbor⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ (hsub ℓ ty h)
    rw [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hbor
    obtain ⟨e, he, hce⟩ := hbor
    exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
      ⟨e, he, os_absEntry_containsLoan_of_containsBorrowShrRes hce⟩⟩)))
theorem os_extShrLoans_none_of_substLoan {ext : ExtSigEnv} {Ω : SymState}
    {opaqueAdts : List TypeDeclId}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hsub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ ext.shrLoans)
    {ℓ_new ℓ_old : LLBC.Loan} (hfresh : Ω.LoanFresh ℓ_new)
    (hwf' : StateWF krate opaqueAdts ext (Ω.substLoan ℓ_new ℓ_old)) :
    extShrLoans[ℓ_new]? = none ∧ extShrLoans[ℓ_old]? = none := by
  have hnew : extShrLoans[ℓ_new]? = none := os_extShrLoans_none_of_loanFresh hwf hsub hfresh
  refine ⟨hnew, ?_⟩
  cases h : extShrLoans[ℓ_old]? with
  | none => rfl
  | some ty =>
    exfalso
    have hmem_old : ℓ_old ∈ ext.shrLoans := hsub ℓ_old ty h
    have hne : ℓ_new ≠ ℓ_old := fun heq => by
      subst heq; rw [hnew] at h; cases h
    obtain ⟨A', hA', _, hbor⟩ := hwf'.countingWF.shrBacked.extShrInNonEndAbs ℓ_old hmem_old
    simp only [SymState.substLoan, List.mem_map] at hA'
    obtain ⟨A, _, rfl⟩ := hA'
    rw [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hbor
    obtain ⟨e', he', hce'⟩ := hbor
    simp only [RegionAbs.substLoan, List.mem_map] at he'
    obtain ⟨e, _, rfl⟩ := he'
    have hval_ne : ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ_old = false := fun v => by
      induction v using SymVal.ind with
      | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
        simp only [SymVal.substLoan, SymVal.containsBorrowShrRes]
        by_cases h0 : ℓ₀ = ℓ_old
        · simp [h0, beq_false_of_ne hne.symm]
        · simp [beq_false_of_ne h0, beq_false_of_ne (Ne.symm h0)]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using ih
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map,
          SymVal.containsBorrowShrRes, List.any_eq_false]
        intro ⟨g, hg⟩ _; simp only [List.mem_map] at hg
        rcases hg with ⟨f, hf, rfl⟩; simp [ih f hf]
      | _ => simp [SymVal.substLoan, SymVal.containsBorrowShrRes]
    cases e with
    | borrowShr ℓ₀ _ =>
      simp only [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowShrRes] at hce'
      by_cases h0 : ℓ₀ = ℓ_old <;> simp_all [beq_false_of_ne, Ne.symm]
    | borrowMut _ v | loanShr _ v =>
      simp only [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowShrRes] at hce'
      rw [hval_ne v] at hce'; cases hce'
    | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowShrRes] at hce'
private theorem os_extract_containsSym_of_plug_core {s : SymId} :
    ∀ {C : SymValCtx} {w : SymVal}, (C.plug w).containsSym s = false → w.containsSym s = false
  | .hole, _, h => h
  | .box _ , _, h | .borrowMut _ _, _, h | .loanShr _ _, _, h =>
    os_extract_containsSym_of_plug_core (by simpa [SymValCtx.plug, SymVal.containsSym] using h)
  | .tuple _ C _, w, h | .variant _ _ _ _ C _, w, h | .array _ _ C _, w, h | .slice _ _ C _, w, h =>
    os_extract_containsSym_of_plug_core (by
      rw [SymValCtx.plug, SymVal.containsSym, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr fun ht => h ⟨C.plug w, by simp⟩ (List.mem_attach _ _) ht)
private theorem os_extract_containsSymB_of_plug_core {σ : SymId} :
    ∀ {C : SymValCtx} {w : SymVal}, (C.plug w).containsSymB σ = false → w.containsSymB σ = false
  | .hole, _, h => h
  | .box _ , _, h | .borrowMut _ _, _, h | .loanShr _ _, _, h =>
    os_extract_containsSymB_of_plug_core (by simpa [SymValCtx.plug, SymVal.containsSymB] using h)
  | .tuple _ C _, w, h | .variant _ _ _ _ C _, w, h | .array _ _ C _, w, h | .slice _ _ C _, w, h =>
    os_extract_containsSymB_of_plug_core (by
      rw [SymValCtx.plug, SymVal.containsSymB, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr fun ht => h ⟨C.plug w, by simp⟩ (List.mem_attach _ _) ht)
private theorem os_val_containsSym_of_containsSymB_core {s : SymId} (v : SymVal)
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
/-- Every `.sym` / `.symB` inside `snap` where `h.read? Ω = some (.loanShr ℓ snap)` lies in `Ω.allSyms`
    (and every `.symB` in `snap` satisfies `Ω.containsSymB`). -/
theorem os_symHole_read?_loanShr_syms_in_state {Ω : SymState} {h : SymHole}
    {ℓ : LLBC.Loan} {snap : SymVal} (hr : h.read? Ω = some (.loanShr ℓ snap)) :
    (∀ s, snap.containsSym s = true → s ∈ Ω.allSyms) ∧
    (∀ σ, snap.containsSymB σ = true → σ ∈ Ω.allSyms) ∧
    (∀ σ, snap.containsSymB σ = true → Ω.containsSymB σ) := by
  have hc : ∀ s, snap.containsSym s = true → s ∈ Ω.allSyms := fun s hs => by
    apply (mem_allSyms_iff_containsSym Ω s).mpr
    have hex_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
        root.containsSym s = true := fun {C root} hc => by
      apply Classical.byContradiction; intro hf
      have hfalse := os_extract_containsSym_of_plug_core (SymValCtx.extract?_eq_some_iff.mp hc ▸ Bool.eq_false_iff.mpr hf)
      simp only [SymVal.containsSym, hs] at hfalse; cases hfalse
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i sl; cases sl <;> simp only at hr <;> try contradiction
      exact Or.inl ⟨x, _, hx, hex_sub hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, hex_sub hr⟩)
  have hcb : ∀ σ, snap.containsSymB σ = true → Ω.containsSymB σ := fun σ hσ => by
    have hex_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
        root.containsSymB σ = true := fun {C root} hc => by
      apply Classical.byContradiction; intro hf
      have hfalse := os_extract_containsSymB_of_plug_core (SymValCtx.extract?_eq_some_iff.mp hc ▸ Bool.eq_false_iff.mpr hf)
      simp only [SymVal.containsSymB, hσ] at hfalse; cases hfalse
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i sl; cases sl <;> simp only at hr <;> try contradiction
      exact Or.inl ⟨x, _, hx, hex_sub hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, hex_sub hr⟩)
  exact ⟨hc, fun σ hσ => hc σ (os_val_containsSym_of_containsSymB_core snap hσ), hcb⟩
/-- Every `.sym` / `.symB` inside `e.snap` lives in `Ω.allSyms` via `e.hosted`
    (and every `.symB` in `e.snap` satisfies `Ω.containsSymB`). -/
theorem os_localLedgerEntry_snap_syms_in_state
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms) :
    (∀ s, e.snap.containsSym s = true → s ∈ Ω.allSyms) ∧
    (∀ σ, e.snap.containsSymB σ = true → σ ∈ Ω.allSyms) ∧
    (∀ σ, e.snap.containsSymB σ = true → Ω.containsSymB σ) :=
  let ⟨_, hr⟩ := e.hosted
  os_symHole_read?_loanShr_syms_in_state hr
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
      exact Bool.eq_false_iff.mpr fun ht => h ⟨C'.plug w, by simp⟩ (List.mem_attach _ _) ht)
theorem os_extract_containsBorrowShrRes_false {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) (w : SymVal), (C.plug w).containsBorrowShrRes ℓ = false → w.containsBorrowShrRes ℓ = false
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h | .loanShr _ C', w, h =>
    os_extract_containsBorrowShrRes_false C' w (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using h)
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h | .array _ _ C' _, w, h | .slice _ _ C' _, w, h =>
    os_extract_containsBorrowShrRes_false C' w (by
      rw [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr fun ht => h ⟨C'.plug w, by simp⟩ (List.mem_attach _ _) ht)
theorem os_containsSymB_of_symValContains {σ : SymId} :
    ∀ {v : SymVal} {τ : SymTy}, symValContainsSymBTy σ τ v → v.containsSymB σ = true
  | _, _, .symB => by simp [SymVal.containsSymB]
  | _, _, .box h | _, _, .borrowMut h | _, _, .loanShr h => by
    simpa [SymVal.containsSymB] using os_containsSymB_of_symValContains h
  | _, _, .tuple hm h | _, _, .variant hm h | _, _, .array hm h | _, _, .slice hm h => by
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, os_containsSymB_of_symValContains h⟩
theorem os_localLedger_transport_full
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω₁ Ω₂ : SymState}
    {F_loc₁ F_loc₂ : LocalId → BorShrFracMap} {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac} {cs₁ cs₂ : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁)
    (tr : ∀ e ∈ l.entries, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂)
    (hroot : ∀ e he, (tr e he).ℓ_root = e.ℓ_root)
    (hret : ∀ e he, (tr e he).retTok = e.retTok)
    (hcov : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → SymHoleHostedLoanShr Ω₁ ℓ_r)
    (hsnap : ∀ e he, (tr e he).snap = e.snap := by intros; rfl) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂,
      (l.inv ⊢@{IProp GF} l'.inv) ∧ l'.entries.map (·.snap) = l.entries.map (·.snap) ∧
      (∀ e' ∈ l'.entries, ∃ e, ∃ he : e ∈ l.entries, e' = tr e he) := by
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) := by
    dsimp only [entries']; rw [List.map_map]; clear hret hcov hsnap
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).ℓ_root = e.ℓ_root) →
        (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map (·.ℓ_root) from
      h l.entries tr hroot
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hmap_sn : entries'.map (·.snap) = l.entries.map (·.snap) := by
    dsimp only [entries']; rw [List.map_map]; clear hret hcov hroot
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).snap = e.snap) →
        (xs.attach.map fun p => (tx p.1 p.2).snap) = xs.map (·.snap) from
      h l.entries tr hsnap
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hinv : l.inv ⊢@{IProp GF} ([∗list] e ∈ entries', e.retTok) := by
    unfold LocalShrLoanLedger.inv; dsimp only [entries']; clear hmap hmap_sn hroot hsnap hcov
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h l.entries tr hret
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; { rw [hr e (.head _)]; iexact He }
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx))); iexact Hes
  have hcov' : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → ∃ e ∈ entries', e.ℓ_root = ℓ_r := fun ℓ_r hr => by
    obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov ℓ_r hr)
    exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, hroot e he⟩
  refine ⟨{ entries := entries', nodupRoot := hmap ▸ l.nodupRoot, covers := hcov' }, hinv, hmap_sn, fun e' he' => ?_⟩
  simp only [entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
  rcases he' with ⟨e, he, rfl⟩
  exact ⟨e, he, rfl⟩
theorem os_localLedger_transport
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω₁ Ω₂ : SymState}
    {F_loc₁ F_loc₂ : LocalId → BorShrFracMap} {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac} {cs₁ cs₂ : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁)
    (tr : ∀ e ∈ l.entries, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂)
    (hroot : ∀ e he, (tr e he).ℓ_root = e.ℓ_root)
    (hret : ∀ e he, (tr e he).retTok = e.retTok)
    (hcov : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → SymHoleHostedLoanShr Ω₁ ℓ_r)
    (hsnap : ∀ e he, (tr e he).snap = e.snap := by intros; rfl) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂,
      (l.inv ⊢@{IProp GF} l'.inv) ∧ l'.entries.map (·.snap) = l.entries.map (·.snap) :=
  let ⟨l', hi, hsn, _⟩ := os_localLedger_transport_full l tr hroot hret hcov hsnap
  ⟨l', hi, hsn⟩

/-! ### 3.1 Seal / Unseal & Pure / Persistent Extractors -/
theorem CharonStateInterp_unfold (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊣⊢@{IProp GF}
      iprop(∃ wit : CharonStateWit sc γt Ω env_exec,
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin) := by
  unfold CharonStateInterp; exact .rfl
theorem CharonStateInterp_intro {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPin : CharonExtPinHook T GF sc}
    (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine BI.entails_trans ?_ (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin).2
  iintro H; iexists wit; iexact H
theorem CharonStateInterp_elim {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPin : CharonExtPinHook T GF sc}
    {Q : IProp GF}
    (h : ∀ wit : CharonStateWit sc γt Ω env_exec,
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF} Q) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF} Q := by
  refine (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin).1.trans ?_
  iintro ⟨%wit, H⟩
  iapply h wit; iexact H
theorem os_bag_parkedActiveFracAt_congr {S₁ S₂ : ShrLoanPin T GF Eff pc}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (b₁ : CallShrWandsBag T GF Eff pc S₁ L₁ γt) (b₂ : CallShrWandsBag T GF Eff pc S₂ L₂ γt)
    (heq : b₁.wands.map (fun w => w.parkedIn.map fun p => (p.isCancelled, p.aid, p.idx, p.q_in)) =
      b₂.wands.map (fun w => w.parkedIn.map fun p => (p.isCancelled, p.aid, p.idx, p.q_in)))
    (aid : AbsId) (idx : Nat) :
    b₁.parkedActiveFracAt aid idx = b₂.parkedActiveFracAt aid idx := by
  unfold CallShrWandsBag.parkedActiveFracAt; congr 1
  have haux : ∀ (ws₁ : List (CallShrRegionWand T GF Eff pc S₁ L₁ γt))
      (ws₂ : List (CallShrRegionWand T GF Eff pc S₂ L₂ γt)),
      ws₁.map (fun w => w.parkedIn.map fun p => (p.isCancelled, p.aid, p.idx, p.q_in)) =
        ws₂.map (fun w => w.parkedIn.map fun p => (p.isCancelled, p.aid, p.idx, p.q_in)) →
      (ws₁.flatMap fun w => w.parkedIn.map fun p =>
        if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)) =
      (ws₂.flatMap fun w => w.parkedIn.map fun p =>
        if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)) := by
    intro ws₁; induction ws₁ with
    | nil => intro ws₂ h; cases ws₂ <;> simp at h; rfl
    | cons w₁ ws₁ ih =>
      intro ws₂ h; cases ws₂ with | nil => simp at h | cons w₂ ws₂ =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.flatMap_cons, ih ws₂ h.2]
        congr 1; have hp1 := h.1; clear ih h ws₁ ws₂
        generalize w₁.parkedIn = psA, w₂.parkedIn = psB at hp1 ⊢; clear w₁ w₂
        induction psA generalizing psB with
        | nil => cases psB <;> simp_all
        | cons p₁ ps₁ ihp =>
          cases psB with | nil => simp at hp1 | cons p₂ ps₂ =>
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hp1
            rcases hp1 with ⟨⟨hc, ha, hi, hq⟩, htl⟩
            simp only [List.map_cons, hc, ha, hi, hq]
            exact congrArg _ (ihp ps₂ htl)
  exact haux b₁.wands b₂.wands heq
theorem os_interpAbsLoanShrIn_substLoan {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (reqs : List (LLBC.Loan × Qp)), (∀ p ∈ reqs, p.1 ≠ ℓ_new) →
      InterpAbsLoanShrIn S L' γt (reqs.map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2)) ⊣⊢@{IProp GF}
        InterpAbsLoanShrIn S L γt reqs
  | [], _ => by simp only [List.map_nil, InterpAbsLoanShrIn_nil]; exact .rfl
  | p :: reqs, hfr => by
    have hne := hfr p (.head _)
    have hL_eq : L' (if p.1 == ℓ_old then ℓ_new else p.1) = L p.1 := by
      by_cases h0 : p.1 = ℓ_old; { subst h0; simp [hL_new] }; { simp [beq_false_of_ne h0, hL_ne p.1 hne] }
    simp only [List.map_cons]
    refine (InterpAbsLoanShrIn_cons S L' γt _ _).trans (.trans ?_ (InterpAbsLoanShrIn_cons S L γt p reqs).symm)
    dsimp only; rw [hL_eq]
    exact BI.sep_congr .rfl (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne reqs fun q hq => hfr q (.tail _ hq))
theorem os_nodup_ren_loan {xs : List LLBC.Loan} (hnd : xs.Nodup)
    (ℓ_new ℓ_old : LLBC.Loan) (hfr : ∀ x ∈ xs, x ≠ ℓ_new) :
    (xs.map fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ).Nodup := by
  induction xs with | nil => exact .nil | cons x xs ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 fun z hz => hfr z (.tail _ hz)⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hx := hfr x (.head _); have hy_ne := hfr y (.tail _ hy)
    by_cases a : y = ℓ_old <;> by_cases b : x = ℓ_old
    · exact hnd.1 ((b.trans a.symm) ▸ hy)
    · simp [a, b] at heq; exact hx heq.symm
    · simp [a, b] at heq; exact hy_ne heq
    · simp [a, b] at heq; exact hnd.1 (heq ▸ hy)
theorem CharonStateInterpBody_split_locals (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊣⊢@{IProp GF}
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody CharonStateRestExceptLocals
  isplit
  · iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    isplitl [Hloc]; { iexact Hloc }
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact hextra }
    iframe Hsglob Han Hpoly HanonMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
  · iintro ⟨Hloc, %hwf, %hcoh, %hinj, %hextra, #Hsglob, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact hextra }
    iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
theorem CharonStateRestExceptLocals_frame (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) {fr fr' : StackFrame (BasicMem T)}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hp : ∀ x, FramePreservesLocal fr fr' x) :
    CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin ⊢@{IProp GF}
      CharonStateRestExceptLocals sc γt fr' Ω env_exec wit extPin := by
  unfold CharonStateRestExceptLocals
  iintro ⟨H1, H2, H3, H4, H5, Han, Hpoly, HanonMut, Hbdp, Hrest⟩
  iframe H1 H2 H3 H4 H5 Han Hpoly HanonMut Hrest
  iapply (BoxDerefPtrCoherence_frame sc.env sc.localPty? wit.llbcLoc wit.llbcAnon Ω hp)
  iexact Hbdp
theorem CharonStateInterp_stateWF (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗ CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_; unfold CharonStateInterpBody; iintro ⟨%hwf, Hrest⟩
  isplitr; { ipureintro; exact hwf }; iapply (CharonStateInterp_intro wit); unfold CharonStateInterpBody
  isplitr; { ipureintro; exact hwf }; iexact Hrest
theorem CharonStateInterp_sglob_inv (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      sc.sglob.inv ∗ CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_; unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hrest⟩; isplitr; { iexact Hsglob }
  iapply (CharonStateInterp_intro wit); unfold CharonStateInterpBody
  isplitr; { ipureintro; exact hwf }; isplitr; { ipureintro; exact hcoh }; isplitr; { ipureintro; exact hinj }
  isplitr; { ipureintro; exact hextra }; isplitr; { iexact Hsglob }; iexact Hrest
theorem CharonStateInterpBody_extRootLoanMapInj (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, %hinj, Hrest⟩
  isplitr; { ipureintro; exact hinj }; iframe H1 H2 Hrest; ipureintro; exact hinj
theorem CharonStateInterpBody_rootLoanMapInj (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜RootLoanMapInj sc.ext (Ω.crateStaticView sc.sglobSig) sc.sglob wit.L⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, %hcoh, %hinj, Hrest⟩
  have hsig : ∀ gid entry, sc.sglobSig gid = some entry → ∃ eg ∈ sc.sglob.entries, eg.staticLoan = entry.loanId :=
    fun gid entry hsg => let ⟨eg, _, hlk, hl, _⟩ := hcoh.sglobCoherent gid entry hsg; ⟨eg, StaticGlobalEnv.lookup?_some_mem hlk, hl.symm⟩
  isplitr; { ipureintro; exact hinj.toRootLoanMapInj hsig }
  iframe H1 Hrest; isplitr; { ipureintro; exact hcoh }; { ipureintro; exact hinj }
theorem CharonStateInterpBody_localLedger_qRet_some (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.1 }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_localShrSide_covers (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜wit.localShrSide.Covers wit.ledger⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.2.1.to_none }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_localShrSide_covers_addrPins (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins)⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.2.1 }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_absShrSide_covers (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.2.2.1.to_none }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_absShrSide_covers_addrPins (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins)⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.2.2.1 }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_pass6Coh (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜CharonPass6Coh sc γt Ω env_exec wit⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.2.2.2.2.2.1 }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_slotResWit_isSome (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜wit.slotResWit.isSome = true⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin :=
  (CharonStateInterpBody_pass6Coh sc γt γf fr Ω env_exec wit extPin).trans
    (BI.sep_mono (BI.pure_mono CharonPass6Coh.slotResWitSome) .rfl)
theorem CharonStateInterpBody_ledgerPolyCompat (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜∀ e ∈ wit.ledger.entries, SymTyAppCompat sc.env e.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e.polyTy)⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin :=
  (CharonStateInterpBody_pass6Coh sc γt γf fr Ω env_exec wit extPin).trans
    (BI.sep_mono (BI.pure_mono CharonPass6Coh.ledgerPolyCompat) .rfl)
theorem CharonStateInterpBody_absShrAligned (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜AbsShrSidecarStateAligned Ω wit.L wit.Γ wit.Γ_symB wit.S wit.absShrSide⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin :=
  (CharonStateInterpBody_pass6Coh sc γt γf fr Ω env_exec wit extPin).trans
    (BI.sep_mono (BI.pure_mono CharonPass6Coh.absShrAligned) .rfl)
theorem CharonStateInterpBody_endableFlatMut (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜CharonEndableFlatMutResolvable sc Ω⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin :=
  (CharonStateInterpBody_pass6Coh sc γt γf fr Ω env_exec wit extPin).trans
    (BI.sep_mono (BI.pure_mono CharonPass6Coh.endableFlatMut) .rfl)
theorem CharonStateInterp_endableFlatMut (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜CharonEndableFlatMutResolvable sc Ω⌝ ∗ CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => (CharonStateInterpBody_endableFlatMut sc γt γf fr Ω env_exec wit extPin).trans ?_
  iintro ⟨%he, Hb⟩; isplitr; { ipureintro; exact he }; iapply (CharonStateInterp_intro wit); iexact Hb
theorem CharonStateInterpBody_opaqueBagCoh (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜OpaqueSymBBagCoherent sc Ω wit.llbcLoc wit.llbcAnon wit.opaqueSymBBag⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin :=
  (CharonStateInterpBody_pass6Coh sc γt γf fr Ω env_exec wit extPin).trans
    (BI.sep_mono (BI.pure_mono CharonPass6Coh.opaqueBagCoh) .rfl)
theorem CharonStateInterpBody_extPin (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.2.2.2.2.2.2.2.2.2.2 }; iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterp_extPin_elim (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc) {Q : IProp GF}
    (h : ∀ wit : CharonStateWit sc γt Ω env_exec,
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF} Q) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF} Q := by
  refine CharonStateInterp_elim fun wit => (CharonStateInterpBody_extPin sc γt γf fr Ω env_exec wit extPin).trans ?_
  iintro ⟨%hp, Hb⟩; iapply h wit hp; iexact Hb
theorem CharonStateInterpBody_interpAbsShrDagEager (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
  unfold CharonStateInterpBody; iintro ⟨_, _, _, _, _, _, _, _, _, _, _, Hshr, _⟩; iexact Hshr
theorem CharonStateInterpBody_interpAbsShrDag (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
  unfold CharonStateInterpBody; iintro ⟨_, _, _, _, _, _, _, _, _, _, _, Hshr, _⟩
  iapply (InterpAbsShrDagEager.to_InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω); iexact Hshr
theorem CharonStateInterp_boxDerefPtrsAlive (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜Ω.boxDerefPtrsAlive⌝ ∗ CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_; unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, #Hbdp, Hrest⟩
  icases BoxDerefPtrCoherence_alive sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω $$ Hbdp with %halive
  isplitr; { ipureintro; exact halive }
  iapply (CharonStateInterp_intro wit); unfold CharonStateInterpBody; iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 Hbdp Hrest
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
theorem CharonStateInterp_evalSymVal_total (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {v : SymVal} {τ : SymTy}
    (hinΩ : (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v))
    (hty : SymValTypedForEval krate sc.opaqueAdts sc.ctx env_exec.vals v τ)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜∃ a_l1, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a_l1⌝ ∗
      CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, Hrest⟩
  isplitr
  · ipureintro; exact hcoh.evalSymVal_total hinΩ hty
  iapply (CharonStateInterp_intro wit)
  unfold CharonStateInterpBody
  isplitr; { ipureintro; exact hwf }
  isplitr; { ipureintro; exact hcoh }
  iexact Hrest
theorem CharonStateInterp_frame (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (hp : ∀ x, FramePreservesLocal fr fr' x)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr' Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => .trans ?_ (CharonStateInterp_intro (fr := fr') wit)
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, Hloc, Han, Hpoly, HanonMut, Hbdp, Hrest⟩
  iframe H1 H2 H3 H4 H5 Han Hpoly HanonMut Hrest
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
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, %hextra, Hrest⟩
  isplitr; { ipureintro; exact hextra.1 }
  iframe H1 H2 H3 Hrest; ipureintro; exact hextra
theorem CharonStateInterpBody_innerOrigin_used (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, Hdag, Hrest⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%hhead, Hlist⟩
  isplitr; { ipureintro; exact hhead.2.2.2.2.2.2.2.1 }
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 Hrest
  isplitr; { ipureintro; exact hhead }
  iexact Hlist
theorem CharonStateInterp_innerOrigin_used (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins⌝ ∗
      CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_innerOrigin_used sc γt γf fr Ω env_exec wit extPin).trans ?_
  iintro ⟨%hu, Hb⟩; isplitr; { ipureintro; exact hu }
  iapply (CharonStateInterp_intro wit); iexact Hb
theorem os_valShrFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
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
theorem os_valResFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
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
theorem os_containsLoanShr_imp_hasLoans_false {v : SymVal} (h : v.hasLoans = false) (ℓ : LLBC.Loan) :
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
private theorem os_symBInner_shrFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (s : SymBInnerSnap) :
    s.shrFracSum o₁ L ℓ_phys = s.shrFracSum o₂ L ℓ_phys := by
  induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]
  | shr v_in F_in sub _ hnl _ ih =>
    rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    rw [os_valShrFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys v_in
      (fun ℓ h => by rw [os_containsLoanShr_imp_hasLoans_false hnl ℓ] at h; cases h), ih]
  | fields ss ih =>
    rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    induction ss with
    | nil => rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]
    | cons s ss ihs =>
      rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [ih s (.head _), ihs (fun g hg => ih g (.tail _ hg))]
theorem os_valSymBShrFracSum_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ)) →
      valSymBShrFracSum o₁ Γ_symB L ℓ_phys v = valSymBShrFracSum o₂ Γ_symB L ℓ_phys v := by
  intro v ho; induction v using SymVal.ind with
  | symB σ _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    cases Γ_symB.get? σ with
    | none => rfl
    | some e =>
      dsimp only
      rw [os_valShrFracSum_congr_ownsSnap o₁ o₂ L e.fracMap ℓ_phys e.valSym
        (fun ℓ h => by have hf := os_containsLoanShr_imp_hasLoans_false e.noLoans ℓ; rw [hf] at h; cases h),
        os_symBInner_shrFracSum_congr_ownsSnap o₁ o₂ L ℓ_phys e.inner]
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
theorem os_absEntries_congr_ownsSnap (o₁ o₂ : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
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
      | borrowMut _ v => cases f with
        | sub F_in => (cases v with | ignored _ => rfl | _ => exact os_valShrFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys _ (fun ℓ h => he ℓ (by simpa [AbsProjEntry.containsLoanShr] using h)))
        | _ => cases v <;> rfl
      | loanShr ℓ snap => cases f with
        | sub F_in => dsimp only [absEntryFracVal]; rw [he ℓ (by simp [AbsProjEntry.containsLoanShr])]; (split; { rfl }; { exact os_valShrFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys snap (fun ℓ' h => he ℓ' (by simp [AbsProjEntry.containsLoanShr, h])) })
        | _ => rfl
      | _ => cases f <;> rfl
    · cases e with
      | borrowMut _ v => cases f with
        | sub _ => (cases v with | ignored _ => rfl | _ => exact os_valSymBShrFracSum_congr_ownsSnap o₁ o₂ Γ_symB L ℓ_phys _ (fun ℓ h => he ℓ (by simpa [AbsProjEntry.containsLoanShr] using h)))
        | _ => cases v <;> rfl
      | loanShr ℓ snap => cases f with
        | sub _ => dsimp only [absEntrySymBShrFracVal]; rw [he ℓ (by simp [AbsProjEntry.containsLoanShr])]; (split; { rfl }; { exact os_valSymBShrFracSum_congr_ownsSnap o₁ o₂ Γ_symB L ℓ_phys snap (fun ℓ' h => he ℓ' (by simp [AbsProjEntry.containsLoanShr, h])) })
        | _ => rfl
      | _ => cases f <;> rfl
    · cases e with
      | borrowMut _ v => cases f with
        | sub F_in => (cases v with | ignored _ => rfl | _ => exact os_valResFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys _ (fun ℓ h => he ℓ (by simpa [AbsProjEntry.containsLoanShr] using h)))
        | _ => cases v <;> rfl
      | loanShr ℓ snap => cases f with
        | sub F_in => dsimp only [absEntryResFracVal]; rw [he ℓ (by simp [AbsProjEntry.containsLoanShr])]; (split; { rfl }; { exact os_valResFracSum_congr_ownsSnap o₁ o₂ L F_in ℓ_phys snap (fun ℓ' h => he ℓ' (by simp [AbsProjEntry.containsLoanShr, h])) })
        | _ => rfl
      | _ => cases f <;> rfl
/-- Plain-`.sym` membership predicate (ignoring `.symB` leaves), used to keep `.sym` freshness
    cleanly decoupled from `.symB` renamings (`substSymB`). -/
def _root_.Aeneas.Sym.SymVal.containsPlainSym (σ : SymId) : SymVal → Bool
  | .sym σ' _ => σ == σ' | .symB _ _ => false
  | .box inner | .borrowMut _ inner | .loanShr _ inner => inner.containsPlainSym σ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun f => have : sizeOf f.val < sizeOf fs := List.sizeOf_lt_of_mem f.property; f.val.containsPlainSym σ
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _
  | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .ignored _ => false
termination_by v => sizeOf v
theorem os_containsPlainSym_implies_containsSym (σ : SymId) :
    ∀ v : SymVal, v.containsPlainSym σ = true → v.containsSym σ = true
  | .sym _ _, h => by simpa [SymVal.containsPlainSym, SymVal.containsSym] using h
  | .box inner, h | .borrowMut _ inner, h | .loanShr _ inner, h => by
    rw [SymVal.containsPlainSym] at h; simpa [SymVal.containsSym] using os_containsPlainSym_implies_containsSym σ inner h
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    rw [SymVal.containsPlainSym, List.any_eq_true] at h; rcases h with ⟨⟨f, hf⟩, _, hfp⟩
    have : sizeOf f < sizeOf fs := List.sizeOf_lt_of_mem hf
    rw [SymVal.containsSym, List.any_eq_true]
    exact ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, os_containsPlainSym_implies_containsSym σ f hfp⟩
  | .symB _ _, h | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h
  | .bot _, h | .loanMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .ignored _, h => by
    simp [SymVal.containsPlainSym] at h
termination_by v => sizeOf v
end ZeroUnfoldCoreAPI
end Aeneas.IrisWP
