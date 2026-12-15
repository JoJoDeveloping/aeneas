/-
  Phase-2 Step Helpers for `ReorgOneWithEnv.endAbsDag` (`Aeneas.IrisWP.ReorgSoundEndAbsDag`):
  joint `.projBorrows` pin extraction, ledger deposits, `complSyms` evacuation,
  `InterpAbsShrDagEager` / `CallShrWandsBag` step helpers, and shared-fraction conservation.
-/
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsDagCore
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
attribute [local simp] Rat.zero_add Rat.add_zero
/-! ## Section 1: Joint `.projBorrows` Pin Extraction, Ledger Deposits, `complSyms` Evacuation, & `InterpAbsShrDagEager` Helpers -/
section DagLedgerAndShrHelpers
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
theorem dag_perm_sum_eq {α : Type _} (f : α → Rat) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.map f).sum = (ys.map f).sum
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp only [List.map_cons, List.sum_cons, dag_perm_sum_eq f h]
  | _, _, .swap x y zs => by simp only [List.map_cons, List.sum_cons]; grind
  | _, _, .trans h1 h2 => (dag_perm_sum_eq f h1).trans (dag_perm_sum_eq f h2)
/-- Non-negative fraction pin-token bucket indexed by physical loan `ℓ_phys` and `r : Rat`. -/
noncomputable def dagOptPinTok (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) (r : Rat) : IProp GF :=
  if h : 0 < r then
    match S.get? ℓ_phys with
    | some pin => pin.tokOf γt ⟨r, h⟩ ℓ_phys
    | none => iprop(⌜False⌝)
  else iprop(emp)
private theorem dag_optPinTok_zero (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) :
    dagOptPinTok S γt ℓ_phys 0 ⊣⊢@{IProp GF} emp := by
  unfold dagOptPinTok
  have hn : ¬ (0 < (0 : Rat)) := by decide
  simp only [hn, ↓reduceDIte]
  exact .rfl
private theorem dag_optPinTok_nonneg_of_not_pos {r : Rat} (_hnn : 0 ≤ r) (hn : ¬ (0 < r)) :
    r = 0 := by
  grind
private theorem dag_optPinTok_add (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) {r₁ r₂ : Rat} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) :
    dagOptPinTok S γt ℓ_phys r₁ ∗ dagOptPinTok S γt ℓ_phys r₂ ⊢@{IProp GF}
      dagOptPinTok S γt ℓ_phys (r₁ + r₂) := by
  by_cases hp1 : 0 < r₁ <;> by_cases hp2 : 0 < r₂
  · have hp12 : 0 < r₁ + r₂ := by grind
    unfold dagOptPinTok
    simp only [hp1, hp2, hp12, ↓reduceDIte]
    cases S.get? ℓ_phys with
    | none => iintro ⟨%hf, _⟩; cases hf
    | some pin =>
      have hqeq : (⟨r₁, hp1⟩ : Qp) + ⟨r₂, hp2⟩ = ⟨r₁ + r₂, hp12⟩ := Subtype.ext rfl
      rw [← hqeq]
      exact (pin.instFractionalTokOf γt ℓ_phys).fractional ⟨r₁, hp1⟩ ⟨r₂, hp2⟩ |>.2
  · have hz2 := dag_optPinTok_nonneg_of_not_pos h2 hp2; subst hz2
    simp only [Rat.add_zero]; iintro ⟨H1, _⟩; iexact H1
  · have hz1 := dag_optPinTok_nonneg_of_not_pos h1 hp1; subst hz1
    simp only [Rat.zero_add]; iintro ⟨_, H2⟩; iexact H2
  · have hz1 := dag_optPinTok_nonneg_of_not_pos h1 hp1
    have hz2 := dag_optPinTok_nonneg_of_not_pos h2 hp2
    subst hz1 hz2; simp only [Rat.add_zero]
    iintro _; iapply (dag_optPinTok_zero S γt ℓ_phys).2; itrivial
private theorem dag_optPinToks_empty (L_map : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (r : LLBC.Loan → Rat) :
    ∀ xs : List LLBC.Loan, (∀ x ∈ xs, r x = 0) →
      iprop(emp) ⊢@{IProp GF} ([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (r x))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: rest, hr => by
    iintro _
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · rw [hr x (.head _)]; iapply (dag_optPinTok_zero S γt (L_map x)).2; itrivial
    · iapply (dag_optPinToks_empty L_map S γt r rest (fun y hy => hr y (.tail _ hy))); itrivial
private theorem dag_optPinToks_add (L_map : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r₁ r₂ : LLBC.Loan → Rat) (hr1 : ∀ x, 0 ≤ r₁ x) (hr2 : ∀ x, 0 ≤ r₂ x) :
    ∀ xs : List LLBC.Loan,
      ([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (r₁ x)) ∗
      ([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (r₂ x)) ⊢@{IProp GF}
        ([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (r₁ x + r₂ x))
  | [] => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: rest => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2h, H2t⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1h H2h]
    · iapply (dag_optPinTok_add S γt (L_map x) (hr1 x) (hr2 x)); iframe H1h H2h
    · iapply (dag_optPinToks_add L_map S γt r₁ r₂ hr1 hr2 rest); iframe H1t H2t
private theorem dag_optPinToks_extract_single (L_map : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_t : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp) (hpin : S.get? (L_map ℓ_t) = some pin) :
    ∀ xs : List LLBC.Loan, xs.Nodup →
      pin.tokOf γt q (L_map ℓ_t) ⊢@{IProp GF}
        ([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (if ℓ_t == x then q.val else 0))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases heq : ℓ_t = x
    · subst heq
      iintro Htok
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Htok]
      · simp only [beq_self_eq_true, ↓reduceIte]
        unfold dagOptPinTok
        have hpos : 0 < q.val := q.2
        simp only [hpos, ↓reduceDIte, hpin]
        iexact Htok
      · iapply (dag_optPinToks_empty L_map S γt _ rest fun y hy => by
          have hne : (ℓ_t == y) = false := beq_false_of_ne fun h => hnd.1 (h ▸ hy)
          simp [hne])
        itrivial
    · iintro Htok
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · have hne : (ℓ_t == x) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        iapply (dag_optPinTok_zero S γt (L_map x)).2; itrivial
      · iapply (dag_optPinToks_extract_single L_map S γt ℓ_t pin q hpin rest hnd.2); iexact Htok
private theorem dag_optPinToks_congr_fn (L_map : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (xs : List LLBC.Loan) (f g : LLBC.Loan → Rat) (h : ∀ x, f x = g x) :
    iprop([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (f x)) =
      iprop([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (g x)) :=
  congrArg (fun fn : LLBC.Loan → Rat => iprop([∗list] x ∈ xs, dagOptPinTok S γt (L_map x) (fn x)))
    (funext h)
private theorem dag_optPinToks_congr_fn_id
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (xs : List LLBC.Loan) (f g : LLBC.Loan → Rat) (h : ∀ x, f x = g x) :
    iprop([∗list] x ∈ xs, dagOptPinTok S γt x (f x)) =
      iprop([∗list] x ∈ xs, dagOptPinTok S γt x (g x)) :=
  dag_optPinToks_congr_fn id S γt xs f g h
private theorem dag_optPinToks_empty_id (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r : LLBC.Loan → Rat) (xs : List LLBC.Loan) (hr : ∀ x ∈ xs, r x = 0) :
    iprop(emp) ⊢@{IProp GF} ([∗list] x ∈ xs, dagOptPinTok S γt x (r x)) :=
  dag_optPinToks_empty id S γt r xs hr
private theorem dag_optPinToks_add_id (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r₁ r₂ : LLBC.Loan → Rat) (hr1 : ∀ x, 0 ≤ r₁ x) (hr2 : ∀ x, 0 ≤ r₂ x) (xs : List LLBC.Loan) :
    ([∗list] x ∈ xs, dagOptPinTok S γt x (r₁ x)) ∗ ([∗list] x ∈ xs, dagOptPinTok S γt x (r₂ x)) ⊢@{IProp GF}
      ([∗list] x ∈ xs, dagOptPinTok S γt x (r₁ x + r₂ x)) :=
  dag_optPinToks_add id S γt r₁ r₂ hr1 hr2 xs
private theorem dag_optPinToks_extract_single_id (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_t : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp) (hpin : S.get? ℓ_t = some pin)
    (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    pin.tokOf γt q ℓ_t ⊢@{IProp GF} ([∗list] x ∈ xs, dagOptPinTok S γt x (if ℓ_t == x then q.val else 0)) :=
  dag_optPinToks_extract_single id S γt ℓ_t pin q hpin xs hnd
private theorem dag_optPinToks_extract_single_joint (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (physTargets symTargets : List LLBC.Loan)
    (hnd_p : physTargets.Nodup) (hnd_s : symTargets.Nodup)
    (hdisj : ∀ ℓ_p ∈ physTargets, ∀ ℓ_s ∈ symTargets, L ℓ_s ≠ ℓ_p)
    (ℓ : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp) (hpin : S.get? (L ℓ) = some pin) :
    pin.tokOf γt q (L ℓ) ⊢@{IProp GF}
      ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (if L ℓ == ℓ_p then q.val else 0)) ∗
      ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (if ℓ == ℓ_s then q.val else 0)) := by
  by_cases hm : ℓ ∈ symTargets
  · iintro Htok
    isplitr [Htok]
    · iapply (dag_optPinToks_empty_id S γt _ physTargets fun ℓ_p hp => by
        have hne : L ℓ ≠ ℓ_p := hdisj ℓ_p hp ℓ hm
        simp [beq_false_of_ne hne])
      itrivial
    · iapply (dag_optPinToks_extract_single L S γt ℓ pin q hpin symTargets hnd_s)
      iexact Htok
  · iintro Htok
    isplitl [Htok]
    · iapply (dag_optPinToks_extract_single_id S γt (L ℓ) pin q hpin physTargets hnd_p)
      iexact Htok
    · iapply (dag_optPinToks_empty L S γt _ symTargets fun ℓ_s hs => by
        have hne : ℓ ≠ ℓ_s := fun he => hm (he ▸ hs)
        simp [beq_false_of_ne hne])
      itrivial
private theorem dag_typedValShrFracSumList_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
      0 ≤ typedValShrFracSumList krate L R F ℓ_phys k fs τs
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
    rw [typedValShrFracSumList.eq_def]; exact Rat.le_refl
  | k, f :: fs, t :: ts, F => by
    rw [typedValShrFracSumList.eq_def]
    exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_phys f (F.atIdx k) t)
      (dag_typedValShrFracSumList_nonneg krate L R ℓ_phys (k + 1) fs ts F)
private theorem dag_typedValShrTokBag_extract_joint (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (physTargets symTargets : List LLBC.Loan) (hnd_p : physTargets.Nodup) (hnd_s : symTargets.Nodup)
    (hdisj : ∀ ℓ_p ∈ physTargets, ∀ ℓ_s ∈ symTargets, L ℓ_s ≠ ℓ_p) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      typedValShrTokBag krate L S γt R F v τ ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (typedValShrFracSum krate L R F ℓ_p v τ)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (typedValShrFracSum krate id R F ℓ_s v τ)) := by
  have hzero_both : ∀ (fp fs : LLBC.Loan → Rat), (∀ ℓ_p, fp ℓ_p = 0) → (∀ ℓ_s, fs ℓ_s = 0) →
      iprop(emp) ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (fp ℓ_p)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (fs ℓ_s)) := fun fp fs hfp hfs => by
    iintro _; isplitl []
    · iapply (dag_optPinToks_empty_id S γt fp physTargets fun ℓ_p _ => hfp ℓ_p); itrivial
    · iapply (dag_optPinToks_empty L S γt fs symTargets fun ℓ_s _ => hfs ℓ_s); itrivial
  have hwrap : ∀ {P : IProp GF} (fp₁ fp₂ fs₁ fs₂ : LLBC.Loan → Rat),
      (∀ ℓ_p, fp₁ ℓ_p = fp₂ ℓ_p) → (∀ ℓ_s, fs₁ ℓ_s = fs₂ ℓ_s) →
      (P ⊢@{IProp GF} ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (fp₁ ℓ_p)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (fs₁ ℓ_s))) →
      P ⊢@{IProp GF} ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (fp₂ ℓ_p)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (fs₂ ℓ_s)) := fun fp₁ fp₂ fs₁ fs₂ hp hs h => by
    rwa [← dag_optPinToks_congr_fn_id S γt physTargets fp₁ fp₂ hp, ← dag_optPinToks_congr_fn L S γt symTargets fs₁ fs₂ hs]
  have hlist : ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
        (∀ f ∈ fs, ∀ F' τ', typedValShrTokBag krate L S γt R F' f τ' ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (typedValShrFracSum krate L R F' ℓ_p f τ')) ∗
          ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (typedValShrFracSum krate id R F' ℓ_s f τ'))) →
        typedValShrTokBagList krate L S γt R F k fs τs ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (typedValShrFracSumList krate L R F ℓ_p k fs τs)) ∗
          ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (typedValShrFracSumList krate id R F ℓ_s k fs τs)) := by
    intro k fs; induction fs generalizing k with
    | nil => intro τs F _; cases τs <;> rw [typedValShrTokBagList.eq_def] <;>
        exact hzero_both _ _ (fun _ => by rw [typedValShrFracSumList.eq_def]) (fun _ => by rw [typedValShrFracSumList.eq_def])
    | cons f fs ih =>
      intro τs F hrec; cases τs with
      | nil => rw [typedValShrTokBagList.eq_def]; exact hzero_both _ _ (fun _ => by rw [typedValShrFracSumList.eq_def]) (fun _ => by rw [typedValShrFracSumList.eq_def])
      | cons t ts =>
        rw [typedValShrTokBagList.eq_def]; iintro ⟨Hh, Ht⟩
        icases hrec f (.head _) (F.atIdx k) t $$ Hh with ⟨Hhp, Hhs⟩
        icases ih (k + 1) ts F (fun g hg => hrec g (.tail _ hg)) $$ Ht with ⟨Htp, Hts⟩
        isplitl [Hhp Htp]
        · rw [← dag_optPinToks_congr_fn_id S γt physTargets
            (fun ℓ_p => typedValShrFracSum krate L R (F.atIdx k) ℓ_p f t + typedValShrFracSumList krate L R F ℓ_p (k + 1) fs ts)
            (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p k (f :: fs) (t :: ts))
            (fun ℓ_p => by conv => rhs; rw [typedValShrFracSumList.eq_def])]
          iapply (dag_optPinToks_add_id S γt _ _ (fun ℓ_p => typedValShrFracSum_nonneg krate L R ℓ_p f (F.atIdx k) t)
            (fun ℓ_p => dag_typedValShrFracSumList_nonneg krate L R ℓ_p (k + 1) fs ts F) physTargets); iframe Hhp Htp
        · rw [← dag_optPinToks_congr_fn L S γt symTargets
            (fun ℓ_s => typedValShrFracSum krate id R (F.atIdx k) ℓ_s f t + typedValShrFracSumList krate id R F ℓ_s (k + 1) fs ts)
            (fun ℓ_s => typedValShrFracSumList krate id R F ℓ_s k (f :: fs) (t :: ts))
            (fun ℓ_s => by conv => rhs; rw [typedValShrFracSumList.eq_def])]
          iapply (dag_optPinToks_add L S γt _ _ (fun ℓ_s => typedValShrFracSum_nonneg krate id R ℓ_s f (F.atIdx k) t)
            (fun ℓ_s => dag_typedValShrFracSumList_nonneg krate id R ℓ_s (k + 1) fs ts F) symTargets); iframe Hhs Hts
  intro F v; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ ty_b =>
    intro τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | ref ρ _ rk =>
      cases rk with
      | Mut => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
      | Shared =>
        dsimp only; by_cases hc : R.contains ρ = true
        · simp only [hc, ↓reduceIte]
          cases hp : S.get? (L ℓ) with
          | none => iintro %hf; cases hf
          | some pin =>
            cases hq : F.get? [] ℓ with
            | none => iintro %hf; cases hf
            | some q =>
              have hmem : ρ ∈ R := List.contains_iff_mem.mp hc
              exact hwrap _ _ _ _ (fun ℓ_p => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hst]; simp [hmem, hq, optQpVal])
                (fun ℓ_s => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hst]; simp [hmem, hq, optQpVal])
                (dag_optPinToks_extract_single_joint L S γt physTargets symTargets hnd_p hnd_s hdisj ℓ pin q hp)
        · have hcf : R.contains ρ = false := Bool.eq_false_iff.mpr hc; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hnm : ρ ∉ R := fun hm => by rw [List.contains_iff_mem.mpr hm] at hcf; cases hcf
          exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hst]; simp [hnm])
            (fun _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hst]; simp [hnm])
    | _ => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
  | box inner ih =>
    intro τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | box innerTy =>
      exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
        (fun ℓ_s => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]) (ih F.atInner innerTy)
    | _ => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
  | tuple fs ih =>
    intro τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | tuple τs =>
      exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
        (fun ℓ_s => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]) (hlist 0 fs τs F ih)
    | adt id' rs ts cs trs =>
      dsimp only; cases hs : structFieldSymTys? krate id' rs ts cs trs with
      | none => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]; simp [hs]) (fun _ => by rw [typedValShrFracSum.eq_def, hst]; simp [hs])
      | some fTys =>
        exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; simp [hs])
          (fun ℓ_s => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; simp [hs]) (hlist 0 fs fTys F ih)
    | _ => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
  | variant tyId vid disc fs ih =>
    intro τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; by_cases h1 : tyId = tyId'
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]; simp [hen]) (fun _ => by rw [typedValShrFracSum.eq_def, hst]; simp [hen])
        | some vTys =>
          exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; simp [hen])
            (fun ℓ_s => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; simp [hen]) (hlist 0 fs vTys F ih)
      · have h1f : (tyId == tyId') = false := beq_false_of_ne h1; simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]; simp [h1f]) (fun _ => by rw [typedValShrFracSum.eq_def, hst]; simp [h1f])
    | _ => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
  | array elemTy es ih =>
    intro τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | array elemTy' _ =>
      exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
        (fun ℓ_s => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]) (hlist 0 es (List.replicate es.length elemTy') F ih)
    | _ => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
  | slice elemTy es ih =>
    intro τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | slice elemTy' | array elemTy' _ =>
      exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
        (fun ℓ_s => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]) (hlist 0 es (List.replicate es.length elemTy') F ih)
    | _ => exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def, hst]) (fun _ => by rw [typedValShrFracSum.eq_def, hst])
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowMut _ _ _ | loanShr _ _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro τ; rw [typedValShrTokBag.eq_def]
    exact hzero_both _ _ (fun _ => by rw [typedValShrFracSum.eq_def]) (fun _ => by rw [typedValShrFracSum.eq_def])
private theorem dag_symBInnerTokBagCore_extract_joint (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (physTargets symTargets : List LLBC.Loan) (hnd_p : physTargets.Nodup) (hnd_s : symTargets.Nodup)
    (hdisj : ∀ ℓ_p ∈ physTargets, ∀ ℓ_s ∈ symTargets, L ℓ_s ≠ ℓ_p) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      symBInnerTokBagCore krate L S γt R snap v_sym τ ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (symBInnerFracSumCore krate L R ℓ_p snap v_sym τ)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (symBInnerFracSumCore krate id R ℓ_s snap v_sym τ)) := by
  have hzero_both : ∀ (fp fs : LLBC.Loan → Rat), (∀ ℓ_p, fp ℓ_p = 0) → (∀ ℓ_s, fs ℓ_s = 0) →
      iprop(emp) ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (fp ℓ_p)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (fs ℓ_s)) := fun fp fs hfp hfs => by
    iintro _; isplitl []
    · iapply (dag_optPinToks_empty_id S γt fp physTargets fun ℓ_p _ => hfp ℓ_p); itrivial
    · iapply (dag_optPinToks_empty L S γt fs symTargets fun ℓ_s _ => hfs ℓ_s); itrivial
  have hwrap : ∀ {P : IProp GF} (fp₁ fp₂ fs₁ fs₂ : LLBC.Loan → Rat),
      (∀ ℓ_p, fp₁ ℓ_p = fp₂ ℓ_p) → (∀ ℓ_s, fs₁ ℓ_s = fs₂ ℓ_s) →
      (P ⊢@{IProp GF} ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (fp₁ ℓ_p)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (fs₁ ℓ_s))) →
      P ⊢@{IProp GF} ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (fp₂ ℓ_p)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (fs₂ ℓ_s)) := fun fp₁ fp₂ fs₁ fs₂ hp hs h => by
    rwa [← dag_optPinToks_congr_fn_id S γt physTargets fp₁ fp₂ hp, ← dag_optPinToks_congr_fn L S γt symTargets fs₁ fs₂ hs]
  have hlist : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ w t, symBInnerTokBagCore krate L S γt R x w t ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (symBInnerFracSumCore krate L R ℓ_p x w t)) ∗
          ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (symBInnerFracSumCore krate id R ℓ_s x w t))) →
        symBInnerTokBagListCore krate L S γt R xs fs τs ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (symBInnerFracSumListCore krate L R ℓ_p xs fs τs)) ∗
          ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (symBInnerFracSumListCore krate id R ℓ_s xs fs τs)) := by
    intro xs; induction xs with
    | nil => intro fs τs _; cases fs <;> cases τs <;> rw [symBInnerTokBagListCore.eq_def] <;>
        exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumListCore.eq_def]) (fun _ => by rw [symBInnerFracSumListCore.eq_def])
    | cons x xs ihx =>
      intro fs τs hih; cases fs with
      | nil => cases τs <;> rw [symBInnerTokBagListCore.eq_def] <;>
          exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumListCore.eq_def]) (fun _ => by rw [symBInnerFracSumListCore.eq_def])
      | cons f fs => cases τs with
          | nil =>
            rw [symBInnerTokBagListCore.eq_def]
            exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumListCore.eq_def]) (fun _ => by rw [symBInnerFracSumListCore.eq_def])
          | cons t ts =>
            rw [symBInnerTokBagListCore.eq_def]; iintro ⟨Hh, Ht⟩
            icases hih x (.head _) f t $$ Hh with ⟨Hhp, Hhs⟩
            icases ihx fs ts (fun z hz => hih z (.tail _ hz)) $$ Ht with ⟨Htp, Hts⟩
            isplitl [Hhp Htp]
            · rw [← dag_optPinToks_congr_fn_id S γt physTargets
                (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p x f t + symBInnerFracSumListCore krate L R ℓ_p xs fs ts)
                (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p (x :: xs) (f :: fs) (t :: ts))
                (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumListCore.eq_def])]
              iapply (dag_optPinToks_add_id S γt _ _ (fun ℓ_p => symBInnerFracSumCore_nonneg krate L R ℓ_p x f t)
                (fun ℓ_p => symBInnerFracSumListCore_nonneg krate L R ℓ_p xs fs ts) physTargets); iframe Hhp Htp
            · rw [← dag_optPinToks_congr_fn L S γt symTargets
                (fun ℓ_s => symBInnerFracSumCore krate id R ℓ_s x f t + symBInnerFracSumListCore krate id R ℓ_s xs fs ts)
                (fun ℓ_s => symBInnerFracSumListCore krate id R ℓ_s (x :: xs) (f :: fs) (t :: ts))
                (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumListCore.eq_def])]
              iapply (dag_optPinToks_add L S γt _ _ (fun ℓ_s => symBInnerFracSumCore_nonneg krate id R ℓ_s x f t)
                (fun ℓ_s => symBInnerFracSumListCore_nonneg krate id R ℓ_s xs fs ts) symTargets); iframe Hhs Hts
  intro snap; induction snap using SymBInnerSnap.ind with
  | none =>
    intro v_sym τ; rw [symBInnerTokBagCore.eq_def]
    exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def]) (fun _ => by rw [symBInnerFracSumCore.eq_def])
  | shr v_in F_in sub h1 h2 h3 ih =>
    intro v_sym τ; rw [symBInnerTokBagCore.eq_def]; dsimp only
    cases hst : ovsStripPatterns τ with
    | ref _ innerTy rk =>
      cases rk with
      | Mut => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
      | Shared =>
        iintro ⟨H1, H2⟩
        icases dag_typedValShrTokBag_extract_joint krate L S γt R physTargets symTargets hnd_p hnd_s hdisj F_in v_in innerTy $$ H1 with ⟨H1p, H1s⟩
        icases ih v_in innerTy $$ H2 with ⟨H2p, H2s⟩
        isplitl [H1p H2p]
        · rw [← dag_optPinToks_congr_fn_id S γt physTargets
            (fun ℓ_p => typedValShrFracSum krate L R F_in ℓ_p v_in innerTy + symBInnerFracSumCore krate L R ℓ_p sub v_in innerTy)
            (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.shr v_in F_in sub h1 h2 h3) v_sym τ)
            (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])]
          iapply (dag_optPinToks_add_id S γt _ _ (fun ℓ_p => typedValShrFracSum_nonneg krate L R ℓ_p v_in F_in innerTy)
            (fun ℓ_p => symBInnerFracSumCore_nonneg krate L R ℓ_p sub v_in innerTy) physTargets); iframe H1p H2p
        · rw [← dag_optPinToks_congr_fn L S γt symTargets
            (fun ℓ_s => typedValShrFracSum krate id R F_in ℓ_s v_in innerTy + symBInnerFracSumCore krate id R ℓ_s sub v_in innerTy)
            (fun ℓ_s => symBInnerFracSumCore krate id R ℓ_s (.shr v_in F_in sub h1 h2 h3) v_sym τ)
            (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])]
          iapply (dag_optPinToks_add L S γt _ _ (fun ℓ_s => typedValShrFracSum_nonneg krate id R ℓ_s v_in F_in innerTy)
            (fun ℓ_s => symBInnerFracSumCore_nonneg krate id R ℓ_s sub v_in innerTy) symTargets); iframe H1s H2s
    | _ => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
  | fields ss ih =>
    intro v_sym τ; rw [symBInnerTokBagCore.eq_def]; dsimp only
    cases v_sym <;> cases hst : ovsStripPatterns τ <;>
      try (exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]))
    · rename_i fs τs; dsimp only
      by_cases hl : (ss.length == fs.length && fs.length == τs.length) = true
      · simp only [hl, ↓reduceIte]
        exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
          (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (hlist ss fs τs ih)
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]
        exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
    · rename_i fs id' rs ts cs trs; dsimp only
      cases hf : structFieldSymTys? krate id' rs ts cs trs with
      | none => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hf]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hf])
      | some fTys =>
        dsimp only; by_cases hl : (ss.length == fs.length && fs.length == fTys.length) = true
        · simp only [hl, ↓reduceIte]
          exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hf, hl])
            (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hf, hl]) (hlist ss fs fTys ih)
        · simp only [hl, Bool.false_eq_true, ↓reduceIte]
          exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hf, hl]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hf, hl])
    · rename_i tyId vid disc fs tyId' rs ts cs trs; dsimp only
      by_cases htid : (tyId == tyId') = true
      · simp only [htid, ↓reduceIte]
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen])
        | some vTys =>
          dsimp only; by_cases hl : (ss.length == fs.length && fs.length == vTys.length) = true
          · simp only [hl, ↓reduceIte]
            exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen, hl])
              (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen, hl]) (hlist ss fs vTys ih)
          · simp only [hl, Bool.false_eq_true, ↓reduceIte]
            exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen, hl]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen, hl])
      · simp only [htid, Bool.false_eq_true, ↓reduceIte]
        exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid])
    · rename_i _ es elemTy' _; dsimp only; by_cases hl : (ss.length == es.length) = true
      · simp only [hl, ↓reduceIte]
        exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
          (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (hlist ss es (List.replicate es.length elemTy') ih)
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]
        exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
    · rename_i _ es elemTy' _; dsimp only; by_cases hl : (ss.length == es.length) = true
      · simp only [hl, ↓reduceIte]
        exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
          (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (hlist ss es (List.replicate es.length elemTy') ih)
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]
        exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
    · rename_i _ es elemTy'; dsimp only; by_cases hl : (ss.length == es.length) = true
      · simp only [hl, ↓reduceIte]
        exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
          (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (hlist ss es (List.replicate es.length elemTy') ih)
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]
        exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hl])
    · rename_i inner innerTy; cases ss with
      | nil => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
      | cons s ss' => cases ss' with
        | nil =>
          exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])
            (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]) (ih s (.head _) inner innerTy)
        | cons _ _ => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
    · rename_i _ inner _ innerTy rk; cases rk with
      | Shared => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
      | Mut => cases ss with
        | nil => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
        | cons s ss' => cases ss' with
          | nil =>
            exact hwrap _ _ _ _ (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])
              (fun ℓ_s => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]) (ih s (.head _) inner innerTy)
          | cons _ _ => exact hzero_both _ _ (fun _ => by rw [symBInnerFracSumCore.eq_def, hst]) (fun _ => by rw [symBInnerFracSumCore.eq_def, hst])
theorem dag_absProjBorrows_extract_joint (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (physTargets symTargets : List LLBC.Loan)
    (hnd_p : physTargets.Nodup) (hnd_s : symTargets.Nodup)
    (hdisj : ∀ ℓ_p ∈ physTargets, ∀ ℓ_s ∈ symTargets, L ℓ_s ≠ ℓ_p) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s es)) ∗
        ([∗list] p ∈ (es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)
  | [], _ => by
    iintro _
    simp only [List.zip_nil_left, List.filter_nil]
    isplitl []
    · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p []) physTargets fun _ _ => rfl); itrivial
    isplitl []
    · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s []) symTargets fun _ _ => rfl); itrivial
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es, [] => by
    iintro H
    icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (e :: es) [] $$ H with %hl
    simp at hl
  | e :: es, f :: fs => by
    iintro H
    icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1 $$ H with ⟨Hhd, Htl⟩
    icases dag_absProjBorrows_extract_joint env L Γ Γ_symB S γt physTargets symTargets
        hnd_p hnd_s hdisj es fs $$ Htl with ⟨Hp_tl, Hs_tl, Hbs_tl⟩
    have hpb_nn : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (es' : List AbsProjEntry) (ℓ₀ : LLBC.Loan),
        0 ≤ absProjBorrowsShrFracSum env.krate Γ_symB L₀ ℓ₀ es' := fun L₀ es' ℓ₀ => by
      unfold absProjBorrowsShrFracSum
      refine os_rat_sum_nonneg _ _ fun e' _ => ?_
      cases e' with
      | projBorrows σ _ R =>
        dsimp only; cases Γ_symB.get? σ with
        | none => exact Rat.le_refl
        | some _ =>
          exact Rat.add_nonneg (typedValShrFracSum_nonneg env.krate L₀ R ℓ₀ _ _ _)
            (symBInnerFracSum_nonneg env.krate L₀ R ℓ₀ _)
      | _ => exact Rat.le_refl
    have hstep_non :
        (match e with | .borrowShr _ _ => false | _ => true) →
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)) -∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s es)) -∗
        ([∗list] p ∈ (es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) -∗
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [e])) -∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [e])) -∗
        ([∗list] ℓ_p ∈ physTargets, dagOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p (e :: es))) ∗
        ([∗list] ℓ_s ∈ symTargets, dagOptPinTok S γt (L ℓ_s) (absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s (e :: es))) ∗
        ([∗list] p ∈ ((e :: es).zip (f :: fs)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
      intro hne
      have hfil : ((e :: es).zip (f :: fs)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false) =
          (es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false) := by
        cases e <;> simp at hne ⊢
      rw [hfil]
      iintro Hp_tl' Hs_tl' Hbs_tl' Hp_hd Hs_hd
      isplitl [Hp_tl' Hp_hd]
      · have heqp := dag_optPinToks_congr_fn_id S γt physTargets
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [e] +
            absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p (e :: es))
          (fun ℓ_p => by simp [absProjBorrowsShrFracSum])
        rw [← heqp]
        iapply (dag_optPinToks_add_id S γt _ _ (fun ℓ_p => hpb_nn L [e] ℓ_p) (fun ℓ_p => hpb_nn L es ℓ_p) physTargets)
        iframe Hp_hd Hp_tl'
      isplitr [Hbs_tl']
      · have heqs := dag_optPinToks_congr_fn L S γt symTargets
          (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [e] +
            absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s es)
          (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s (e :: es))
          (fun ℓ_s => by simp [absProjBorrowsShrFracSum])
        rw [← heqs]
        iapply (dag_optPinToks_add L S γt _ _ (fun ℓ_s => hpb_nn id [e] ℓ_s) (fun ℓ_s => hpb_nn id es ℓ_s) symTargets)
        iframe Hs_hd Hs_tl'
      · iexact Hbs_tl'
    cases e with
    | borrowShr ℓ ty =>
      simp only [List.zip_cons_cons, List.filter_cons, ↓reduceIte]
      have heqp := dag_optPinToks_congr_fn_id S γt physTargets
        (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)
        (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p (.borrowShr ℓ ty :: es))
        (fun ℓ_p => by simp [absProjBorrowsShrFracSum])
      have heqs := dag_optPinToks_congr_fn L S γt symTargets
        (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s es)
        (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s (.borrowShr ℓ ty :: es))
        (fun ℓ_s => by simp [absProjBorrowsShrFracSum])
      rw [← heqp, ← heqs]
      isplitl [Hp_tl]; { iexact Hp_tl }
      isplitl [Hs_tl]; { iexact Hs_tl }
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd Hbs_tl
    | projBorrows σ ty R =>
      iunfold InterpAbsEntryF at Hhd
      cases hg : Γ_symB.get? σ with
      | none =>
        iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [] []
        · iexact Hp_tl
        · iexact Hs_tl
        · iexact Hbs_tl
        · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.projBorrows σ ty R]) physTargets fun _ _ => by simp [absProjBorrowsShrFracSum, hg]); itrivial
        · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.projBorrows σ ty R]) symTargets fun _ _ => by simp [absProjBorrowsShrFracSum, hg]); itrivial
      | some entry =>
        icases Hhd with ⟨_, Hhd⟩; iunfold InterpAbsEntry at Hhd; irevert Hhd; dsimp only; rw [hg]; dsimp only; iintro ⟨H1, H2⟩
        icases dag_typedValShrTokBag_extract_joint env.krate L S γt R physTargets symTargets hnd_p hnd_s hdisj
            entry.fracMap entry.valSym entry.origTy $$ H1 with ⟨H1p, H1s⟩
        iunfold symBInnerTokBag at H2; icases dag_symBInnerTokBagCore_extract_joint env.krate L S γt R physTargets symTargets hnd_p hnd_s hdisj
            entry.inner entry.valSym entry.origTy $$ H2 with ⟨H2p, H2s⟩
        have heqp := dag_optPinToks_congr_fn_id S γt physTargets
          (fun ℓ_p => typedValShrFracSum env.krate L R entry.fracMap ℓ_p entry.valSym entry.origTy +
            symBInnerFracSum env.krate L R ℓ_p entry)
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.projBorrows σ ty R])
          (fun ℓ_p => by simp [absProjBorrowsShrFracSum, hg])
        have heqs := dag_optPinToks_congr_fn L S γt symTargets
          (fun ℓ_s => typedValShrFracSum env.krate id R entry.fracMap ℓ_s entry.valSym entry.origTy +
            symBInnerFracSum env.krate id R ℓ_s entry)
          (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.projBorrows σ ty R])
          (fun ℓ_s => by simp [absProjBorrowsShrFracSum, hg])
        iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [H1p H2p] [H1s H2s]
        · iexact Hp_tl
        · iexact Hs_tl
        · iexact Hbs_tl
        · rw [← heqp]
          iapply (dag_optPinToks_add_id S γt _ _
            (fun ℓ_p => typedValShrFracSum_nonneg env.krate L R ℓ_p _ _ _)
            (fun ℓ_p => symBInnerFracSum_nonneg env.krate L R ℓ_p entry) physTargets)
          unfold symBInnerFracSum; iframe H1p H2p
        · rw [← heqs]
          iapply (dag_optPinToks_add L S γt _ _
            (fun ℓ_s => typedValShrFracSum_nonneg env.krate id R ℓ_s _ _ _)
            (fun ℓ_s => symBInnerFracSum_nonneg env.krate id R ℓ_s entry) symTargets)
          unfold symBInnerFracSum; iframe H1s H2s
    | loanMut a b =>
      iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [] []; { iexact Hp_tl }; { iexact Hs_tl }; { iexact Hbs_tl }
      · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.loanMut a b]) physTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
      · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.loanMut a b]) symTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
    | borrowMut a b =>
      iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [] []; { iexact Hp_tl }; { iexact Hs_tl }; { iexact Hbs_tl }
      · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.borrowMut a b]) physTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
      · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.borrowMut a b]) symTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
    | loanShr a b =>
      iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [] []; { iexact Hp_tl }; { iexact Hs_tl }; { iexact Hbs_tl }
      · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.loanShr a b]) physTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
      · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.loanShr a b]) symTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
    | projLoans a b c =>
      iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [] []; { iexact Hp_tl }; { iexact Hs_tl }; { iexact Hbs_tl }
      · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.projLoans a b c]) physTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
      · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.projLoans a b c]) symTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
    | symProj a b c d =>
      iapply (hstep_non rfl) $$ [Hp_tl] [Hs_tl] [Hbs_tl] [] []; { iexact Hp_tl }; { iexact Hs_tl }; { iexact Hbs_tl }
      · iapply (dag_optPinToks_empty_id S γt (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.symProj a b c d]) physTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
      · iapply (dag_optPinToks_empty L S γt (fun ℓ_s => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_s [.symProj a b c d]) symTargets fun _ _ => by simp [absProjBorrowsShrFracSum]); itrivial
theorem dag_ledger_deposit_list
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_p, 0 ≤ f ℓ_p) (hcons : ∀ ℓ_phys,
      (∃ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r ∧ L ℓ_r = ℓ_phys) →
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB' L F_loc F_anon' F_abs' ℓ_phys complSyms' + f ℓ_phys =
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms)
    (hsh_pres : ∀ ℓ_r ℓ_p,
      SymHoleHostedLoanShr Ω' ℓ_r → L ℓ_r = ℓ_p →
      RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB' L F_loc F_anon' F_abs' ℓ_r ℓ_p complSyms')
    (hhost_pres : ∀ ℓ_r snap, (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
      ∃ h' : SymHole, h'.read? Ω' = some (.loanShr ℓ_r snap)) :
    ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
      (∀ e ∈ xs, ∀ σ, e.snap.containsSym σ = true → Γ'.get? σ = Γ.get? σ) →
      (∀ e ∈ xs, ∀ σ, e.snap.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) →
      (∀ e ∈ xs, ∀ σ entry, e.snap.containsSymB σ = true → Γ_symB'.get? σ = some entry →
        ∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
          Γ'.get? σ' = Γ.get? σ') →
      ([∗list] ℓ_p ∈ xs.map (·.ℓ_phys), dagOptPinTok S γt ℓ_p (f ℓ_p)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S γt Ω' F_loc F_anon' F_abs' complSyms'),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧ xs'.map (·.snap) = xs.map (·.snap) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs,
            e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
            e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
            e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
            (e.q_ret.isSome = true → e'.q_ret.isSome = true))⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [], _, _, _ => by
    iintro _ _
    iexists []
    isplitr; { ipureintro; exact ⟨rfl, rfl, fun _ h => (by cases h)⟩ }
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs, hsn, hsnB, hsnB_ext => by
    simp only [List.map_cons]
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    have hown_snap : ∀ v', e.ownSnapRel v' ⊢@{IProp GF}
        OwnValLoanFrac env L Γ' Γ_symB' S γt e.F_snap e.snap e.τ_snap v' := fun v' =>
      (e.ownSnapToFrac v').trans
        (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl)
          (fun σ hs => (hsn e (.head _) σ hs).symm)
          (fun σ hs => (hsnB e (.head _) σ hs).symm)
          (fun σ entry hs hget => ⟨fun _ _ => rfl,
            fun σ' hs' => (hsnB_ext e (.head _) σ entry hs ((hsnB e (.head _) σ hs).trans hget) σ' hs').symm,
            fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).1
    icases dag_ledger_deposit_list f hf_nn hcons hsh_pres hhost_pres xs
      (fun x hx => hsn x (.tail _ hx)) (fun x hx => hsnB x (.tail _ hx))
      (fun x hx => hsnB_ext x (.tail _ hx)) $$ Htoks_tl Htl with ⟨%xs', %⟨hmr, hms, hcov⟩, Hxs'⟩
    by_cases hpos : 0 < f e.ℓ_phys
    · let q_add : Qp := ⟨f e.ℓ_phys, hpos⟩
      have hpin_eq : dagOptPinTok S γt e.ℓ_phys (f e.ℓ_phys) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold dagOptPinTok; split
        · simp [e.hS]; rfl
        · contradiction
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S γt Ω' F_loc F_anon' F_abs' complSyms' :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.snap e.hosted, hL := e.hL, hS := e.hS
          hsum := by
            have hs := e.hsum
            have hc := hcons e.ℓ_phys ⟨e.ℓ_root, ⟨(hhost_pres e.ℓ_root e.snap e.hosted).choose, e.snap,
              (hhost_pres e.ℓ_root e.snap e.hosted).choose_spec⟩, e.hL⟩
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys ⟨(hhost_pres e.ℓ_root e.snap e.hosted).choose, e.snap,
            (hhost_pres e.ℓ_root e.snap e.hosted).choose_spec⟩ e.hL e.hshadow
          unshareWand := e.unshareWand
          ownSnapToFrac := hown_snap }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
        · obtain ⟨y, hy, h⟩ := hcov x htl'; exact ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]
        iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q =>
          dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hf0 : f e.ℓ_phys = 0 := dag_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_phys) hpos
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S γt Ω' F_loc F_anon' F_abs' complSyms' :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.snap e.hosted, hL := e.hL, hS := e.hS
          hsum := by
            have hs := e.hsum
            have hc := hcons e.ℓ_phys ⟨e.ℓ_root, ⟨(hhost_pres e.ℓ_root e.snap e.hosted).choose, e.snap,
              (hhost_pres e.ℓ_root e.snap e.hosted).choose_spec⟩, e.hL⟩
            rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys ⟨(hhost_pres e.ℓ_root e.snap e.hosted).choose, e.snap,
            (hhost_pres e.ℓ_root e.snap e.hosted).choose_spec⟩ e.hL e.hshadow
          unshareWand := e.unshareWand
          ownSnapToFrac := hown_snap }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
        · obtain ⟨y, hy, h⟩ := hcov x htl'; exact ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; { irevert He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He }
      iexact Hxs'
theorem dag_absLedger_deposit_list
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB Γ_symB' : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {complSyms complSyms' : List SymId} {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (f_sym : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f_sym ℓ_r)
    (hcanc : ∀ ℓ_r, AbsHostedLoanShr Ω' ℓ_r → cancelledSym' ℓ_r = cancelledSym ℓ_r) (hcons : ∀ ℓ_root,
      AbsHostedLoanShr Ω' ℓ_root →
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB' F_loc F_anon' F_abs' ℓ_root complSyms' +
        f_sym ℓ_root =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms)
    (hhost : ∀ e_aid ℓ_r, (∃ A ∈ Ω.abs, A.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A'.entries)
    (hqt : ∀ e_aid ℓ_r (q_tot : Qp),
      (∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs e_aid) ℓ_r = some q → q = q_tot) →
      ∀ A ∈ Ω'.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs' e_aid) ℓ_r = some q → q = q_tot) :
    ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
      ([∗list] ℓ_r ∈ xs.map (·.ℓ_root), dagOptPinTok S γt (L ℓ_r) (f_sym ℓ_r)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB' S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms' cancelledSym'),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs, e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [] => by
    iintro _ _
    iexists []
    isplitr; { ipureintro; exact ⟨rfl, fun _ h => (by cases h)⟩ }
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs => by
    simp only [List.map_cons]
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    icases dag_absLedger_deposit_list f_sym hf_nn hcanc hcons hhost hqt xs $$ Htoks_tl Htl with
      ⟨%xs', %⟨hmr, hcov⟩, Hxs'⟩
    by_cases hpos : 0 < f_sym e.ℓ_root
    · let q_add : Qp := ⟨f_sym e.ℓ_root, hpos⟩
      have hpin_eq : dagOptPinTok S γt (L e.ℓ_root) (f_sym e.ℓ_root) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold dagOptPinTok; split
        · simp [e.hL, e.hS]; rfl
        · contradiction
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB' S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
          q_tot := e.q_tot, hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot, hscaledQtot := e.hscaledQtot
          hsum := by
            have hs := e.hsum
            have hh := hhost e.aid e.ℓ_root e.hosted
            have hc := hcons e.ℓ_root ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2.2⟩
            rw [hcanc e.ℓ_root ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2.2⟩]
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩
        · obtain ⟨y, hy, h⟩ := hcov x htl'; exact ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]
        iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q =>
          dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hf0 : f_sym e.ℓ_root = 0 := dag_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_root) hpos
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB' S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := e.q_ret, q_tot := e.q_tot
          hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot, hscaledQtot := e.hscaledQtot
          hsum := by
            have hs := e.hsum
            have hh := hhost e.aid e.ℓ_root e.hosted
            have hc := hcons e.ℓ_root ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2.2⟩
            rw [hf0, Rat.add_zero] at hc; rw [hc, hcanc e.ℓ_root ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2.2⟩]; exact hs }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩
        · obtain ⟨y, hy, h⟩ := hcov x htl'; exact ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; { irevert He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He }
      iexact Hxs'
/-- 0-step ghost alpha-evacuation of all `σ ∈ σs` out of `wit.complSyms` by folding
    `CharonStateInterpBody_evacuateComplSym` (`[P1-EAD-3/4]`). -/
theorem dag_evacuate_complSyms_list
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (avoid : List SymId)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    ∀ (σs : List SymId) (wit : CharonStateWit sc γt Ω env_exec),
      (∀ s ∈ σs, s ∈ avoid) →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ∃ wit' : CharonStateWit sc γt Ω env_exec,
          ⌜(∀ σ ∈ σs, σ ∉ wit'.complSyms) ∧
            (∀ x ∈ avoid, x ∉ wit.complSyms → x ∉ wit'.complSyms) ∧
            wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.slotRes = wit.slotRes ∧ wit'.U = wit.U ∧
            wit'.edges = wit.edges ∧ wit'.ectx = wit.ectx ∧ wit'.F_abs = wit.F_abs ∧
            wit'.shrReqs = wit.shrReqs ∧ wit'.extShrRetired = wit.extShrRetired ∧
            wit'.extShrLoans = wit.extShrLoans⌝ ∗
          CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin
  | [], wit, _ => by
    iintro H; iexists wit
    isplitr; { ipureintro; exact ⟨fun _ h => (by cases h), fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
    iexact H
  | σ :: rest, wit, hsub => by
    iintro H
    icases CharonStateInterpBody_evacuateComplSym_uncond sc γt γf fr Ω env_exec wit σ extPin avoid $$ H with
      ⟨%wit₁, %h1, H₁⟩
    icases dag_evacuate_complSyms_list sc γt γf fr Ω env_exec avoid extPin rest wit₁
        (fun s hs => hsub s (.tail _ hs)) $$ H₁ with
      ⟨%wit₂, %h2, H₂⟩
    rcases h1 with ⟨hn1, hL1, _, _, hS1, _, _, hFa1, _, _, hec1, hed1, hU1, hsr1, hsh1, _, hex1, _, _, _, _, _, _, _, hel1, hka1⟩
    rcases h2 with ⟨hn2, hka2, hL2, hS2, hsr2, hU2, hed2, hec2, hFa2, hsh2, hex2, hel2⟩
    iexists wit₂; isplitr
    · ipureintro
      exact ⟨fun s hs => (List.mem_cons.mp hs).elim
          (fun heq => heq ▸ hka2 σ (hsub σ (.head _)) hn1) (hn2 s),
        fun x hx hnin => hka2 x hx (hka1 x hx hnin),
        hL2.trans hL1, hS2.trans hS1, hsr2.trans hsr1, hU2.trans hU1, hed2.trans hed1,
        hec2.trans hec1, hFa2.trans hFa1, hsh2.trans hsh1, hex2.trans hex1, hel2.trans hel1⟩
    · iexact H₂
theorem dag_interpAbsShrDagEager_removeAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hreq : shrReqs aid = []) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs aid) ∗
      InterpAbsShrDagEager env L Γ Γ_symB S γt (fun id => if id == aid then [] else shrReqs id) F_abs (Ω.removeAbs aid) := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == aid then [] else shrReqs id
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hpermΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hAid, hreq]
  have hto_ent := (OwnAbsShrEntryEager.to_OwnAbsShrEntry env L Γ Γ_symB S γt [] A (F_abs aid))
  rw [OwnAbsShrEntry_nil] at hto_ent
  iintro HA; ihave HA' := hto_ent $$ HA; isplitl [HA']; { iexact HA' }
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB he => by
    have hb := (List.mem_filter.mp hB).2; simp [he] at hb
  have hfm_eq : ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs' B.id) =
      (Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id := by
    suffices ∀ Bs : List RegionAbs, (∀ B ∈ Bs, B.id ≠ aid) →
        (Bs.flatMap fun B => shrReqs' B.id) = Bs.flatMap fun B => shrReqs B.id from
      this (Ω.removeAbs aid).abs hne_rem
    intro Bs; induction Bs with
    | nil => intro _; rfl
    | cons B Bs ih =>
      intro hne
      simp only [List.flatMap_cons, shrReqs', beq_false_of_ne (hne B (.head _)),
        Bool.false_eq_true, ↓reduceIte, ih (fun X hX => hne X (.tail _ hX))]
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · rw [hfm_eq]
      have hperm_fm : (Ω.abs.flatMap fun B => shrReqs B.id).Perm
          (shrReqs A.id ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
        have haux : ∀ {xs ys : List RegionAbs}, xs.Perm ys →
            (xs.flatMap fun B => shrReqs B.id).Perm (ys.flatMap fun B => shrReqs B.id) := fun {xs ys} hp => by
          induction hp with
          | nil => exact .nil
          | cons _ _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
          | swap _ _ _ => simp only [List.flatMap_cons, ← List.append_assoc]; exact .append_right _ List.perm_append_comm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        simpa only [List.flatMap_cons] using haux hpermΩ
      have hnd_all := (hperm_fm.map Prod.fst).nodup_iff.mp hnd_r
      simp only [List.map_append] at hnd_all
      exact (List.nodup_append.mp hnd_all).2.1
    · intro B hB p hp
      have hne := hne_rem B hB
      have hp' : p ∈ shrReqs B.id := by dsimp only [shrReqs'] at hp; simpa [beq_false_of_ne hne] using hp
      exact hmem_r B (List.mem_filter.mp hB).1 p hp'
    · intro bid hfb
      by_cases hba : bid = aid
      · simp [hba]
      · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
        exact hfr_r bid fun ⟨B, hB, hid⟩ => hfb ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr (hid ▸ hba)⟩, hid⟩
  · have hmono :
        ([∗list] x ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs x.id) x (F_abs x.id)) ⊢@{IProp GF}
        ([∗list] x ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs' x.id) x (F_abs x.id)) :=
      BigSepL.bigSepL_mono fun {_} {B} hm => by
        have hB := List.mem_of_getElem? hm
        simp only [shrReqs', beq_false_of_ne (hne_rem B hB), Bool.false_eq_true, ↓reduceIte]; exact .rfl
    iapply hmono; iexact Hrest
theorem dag_perm_filter {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := dag_perm_filter p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact .cons x ih
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm
private theorem dag_interpAbsShrDagEager_endAbs_step
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω_rem Ω_after : SymState} (hid_map : Ω_after.abs.map RegionAbs.id = Ω_rem.abs.map RegionAbs.id)
    (hlen_rem : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs B₀.id).length)
    (hlen_after : ∀ B ∈ Ω_after.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω_rem ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs' Ω_after := by
  have hmem_match : ∀ B ∈ Ω_after.abs, ∃ B₀ ∈ Ω_rem.abs, B.id = B₀.id := fun B hB => by
    have hm : B.id ∈ Ω_rem.abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm; rcases hm with ⟨B₀, hB₀, hid⟩; exact ⟨B₀, hB₀, hid.symm⟩
  have hstep_nl : ∀ (B B₀ : RegionAbs) (fs fs₀ : List AbsEntryFrac),
      (B.entries.zip fs).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip fs₀).filter (fun (e, _) => !e.isActiveLoan) →
      (∀ p ∈ B.entries.zip fs, p.1.isActiveLoan = true → p ∈ B₀.entries.zip fs₀ ∨ p.2 = .none) →
      ([∗list] p ∈ (B₀.entries.zip fs₀).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (B.entries.zip fs).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
    intro B B₀ fs fs₀ hnon hact
    have hperm_nl : ∀ xs : List (AbsProjEntry × AbsEntryFrac),
        (xs.filter (fun p => !p.1.isLoanShr)).Perm
          (xs.filter (fun p => !p.1.isActiveLoan) ++ xs.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr)) := by
      intro xs
      have h1 := dag_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => !p.1.isActiveLoan) (xs.filter fun p => !p.1.isLoanShr)
      have hf1 : (xs.filter (fun p => !p.1.isLoanShr)).filter (fun p => !p.1.isActiveLoan) =
          xs.filter (fun p => !p.1.isActiveLoan) := by
        rw [List.filter_filter]; refine List.filter_congr fun p _ => by
          cases p.1 <;> simp [AbsProjEntry.isLoanShr, AbsProjEntry.isActiveLoan]
      have hf2 : (xs.filter (fun p => !p.1.isLoanShr)).filter (fun p => !(!p.1.isActiveLoan)) =
          xs.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr) := by
        rw [List.filter_filter]; refine List.filter_congr fun p _ => by simp
      rwa [hf1, hf2] at h1
    have hnone_eq : ∀ {e : AbsProjEntry} {f : AbsEntryFrac},
        e.isActiveLoan = true → e.isLoanShr = false →
        (InterpAbsEntryF env L Γ Γ_symB S γt e f ⊣⊢@{IProp GF} ⌜f = .none⌝) := by
      intro e f ha hns
      cases e with
      | projBorrows _ _ _ | borrowMut _ _ | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at ha
      | loanShr _ _ => simp [AbsProjEntry.isLoanShr] at hns
      | projLoans _ _ _ | loanMut _ _ | symProj _ _ _ _ =>
        unfold InterpAbsEntryF InterpAbsEntry; dsimp only
        isplit
        · iintro ⟨%hf, _⟩; ipureintro; exact hf
        · iintro %hf; isplitr; { ipureintro; exact hf }; itrivial
    have hother_ext : ∀ ps : List (AbsProjEntry × AbsEntryFrac),
        (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false) →
        ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
          ⌜∀ p ∈ ps, p.2 = .none⌝ := by
      intro ps hall; induction ps with
      | nil => iintro _; ipureintro; intro _ h; cases h
      | cons p ps ih =>
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        ihave %hf := (hnone_eq (hall p (.head _)).1 (hall p (.head _)).2).1 $$ Hhd
        ihave %hfs := ih (fun q hq => hall q (.tail _ hq)) $$ Htl
        ipureintro; intro q hq; rcases List.mem_cons.mp hq with rfl | htl; exact hf; exact hfs q htl
    have hother_bld : ∀ ps : List (AbsProjEntry × AbsEntryFrac),
        (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false ∧ p.2 = .none) →
        iprop(emp) ⊢@{IProp GF} ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
      intro ps hall; induction ps with
      | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      | cons p ps ih =>
        refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        iintro _; isplitl []
        · iapply (hnone_eq (hall p (.head _)).1 (hall p (.head _)).2.1).2
          ipureintro; exact (hall p (.head _)).2.2
        · iapply (ih fun q hq => hall q (.tail _ hq)); itrivial
    iintro H0
    ihave Hp0 := (BigSepL.bigSepL_perm (PROP := IProp GF) (hperm_nl (B₀.entries.zip fs₀))).1 $$ H0
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hp0 with ⟨Hnon0, Hoth0⟩
    ihave %h0 := hother_ext ((B₀.entries.zip fs₀).filter fun p => p.1.isActiveLoan && !p.1.isLoanShr)
      (fun p hp => by
        have hm := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2
        exact ⟨hm.1, by simpa using hm.2⟩) $$ Hoth0
    ihave Hoth := hother_bld ((B.entries.zip fs).filter fun p => p.1.isActiveLoan && !p.1.isLoanShr)
      (fun p hp => by
        have hm := List.mem_filter.mp hp
        have hm2 := (Bool.and_eq_true _ _).mp hm.2
        refine ⟨hm2.1, by simpa using hm2.2, ?_⟩
        rcases hact p hm.1 hm2.1 with hp₀ | hp_n
        · exact h0 p (List.mem_filter.mpr ⟨hp₀, hm.2⟩)
        · exact hp_n) $$ []
    · itrivial
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (hperm_nl (B.entries.zip fs)).symm).1
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    have hnon' : (B.entries.zip fs).filter (fun p => !p.1.isActiveLoan) =
        (B₀.entries.zip fs₀).filter (fun p => !p.1.isActiveLoan) := by
      simpa only [show (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => !e.isActiveLoan) =
        (fun p => !p.1.isActiveLoan) from funext fun ⟨_, _⟩ => rfl] using hnon
    rw [hnon']; iframe Hnon0 Hoth
  have hlist_step :
      ∀ (xs ys : List RegionAbs),
        xs.map RegionAbs.id = ys.map RegionAbs.id →
        (∀ B ∈ xs, B ∈ Ω_after.abs) → (∀ B₀ ∈ ys, B₀ ∈ Ω_rem.abs) →
        ([∗list] B₀ ∈ ys, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B₀.id) B₀ (F_abs B₀.id)) ⊢@{IProp GF}
        ([∗list] B ∈ xs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs' B.id)) := by
    intro xs; induction xs with
    | nil => intro ys hmap _ _; cases ys; { exact .rfl }; simp at hmap
    | cons B Bs ih =>
      intro ys hmap hxs hys
      cases ys with | nil => simp at hmap | cons B₀ B₀s =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨hid, htl⟩
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
          (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        refine BI.sep_mono ?_ (ih B₀s htl (fun X hX => hxs X (.tail _ hX)) (fun X hX => hys X (.tail _ hX)))
        have hB := hxs B (.head _); have hB₀ := hys B₀ (.head _)
        have hnl_ent := hstep_nl B B₀ (F_abs' B.id) (F_abs B₀.id) (hzip_non B hB B₀ hB₀ hid) (hzip_act B hB B₀ hB₀ hid)
        have hshr_eq := hzip_shr B hB B₀ hB₀ hid
        unfold OwnAbsShrEntryEager
        cases hr : shrReqs B.id with
        | nil =>
          have hr₀ : shrReqs B₀.id = [] := hid ▸ hr
          rw [hr₀]; dsimp only
          iintro ⟨_, Hl, Hnl⟩; isplitr; { ipureintro; exact hlen_after B hB }
          isplitl [Hl]; { rw [hshr_eq]; iexact Hl }
          iapply hnl_ent; iexact Hnl
        | cons q reqs =>
          have hr₀ : shrReqs B₀.id = q :: reqs := hid ▸ hr
          rw [hr₀]; dsimp only
          iintro ⟨_, Hl, Hw⟩; isplitr; { ipureintro; exact hlen_after B hB }
          isplitl [Hl]; { rw [hshr_eq]; iexact Hl }
          iintro Hpool Hreqs; imod Hw $$ Hpool Hreqs with ⟨Hpool', H0⟩
          imodintro; isplitl [Hpool']; { iexact Hpool' }
          iapply hnl_ent; iexact H0
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · have hfm_eq : (Ω_after.abs.flatMap fun A => shrReqs A.id) = Ω_rem.abs.flatMap fun A => shrReqs A.id := by
        suffices aux : ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
            (xs.flatMap fun A => shrReqs A.id) = ys.flatMap fun A => shrReqs A.id from
          aux Ω_after.abs Ω_rem.abs hid_map
        intro xs; induction xs with
        | nil => intro ys hm; cases ys <;> simp at hm ⊢
        | cons x xs ih => intro ys hm; cases ys with | nil => simp at hm | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hm
          simp only [List.flatMap_cons, hm.1, ih ys hm.2]
      rw [hfm_eq]; exact hnd
    · intro B hB p hp
      obtain ⟨B₀, hB₀, hid⟩ := hmem_match B hB
      obtain ⟨snap, hsn⟩ := hmem B₀ hB₀ p (hid ▸ hp)
      have hzip_mem : ∃ f, (.loanShr p.1 snap, f) ∈ B₀.entries.zip (F_abs B₀.id) := by
        suffices aux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            es.length = fs.length → .loanShr p.1 snap ∈ es → ∃ f, (.loanShr p.1 snap, f) ∈ es.zip fs from
          aux B₀.entries (F_abs B₀.id) (hlen_rem B₀ hB₀) hsn
        intro es; induction es with
        | nil => intro _ _ h; cases h
        | cons e es ih => intro fs hl h; cases fs with | nil => simp at hl | cons f fs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rcases List.mem_cons.mp h with rfl | htl
          · exact ⟨f, by simp⟩
          · obtain ⟨y, hy⟩ := ih fs hl htl; exact ⟨y, by simp [hy]⟩
      obtain ⟨f, hf⟩ := hzip_mem
      have hfm : (.loanShr p.1 snap, f) ∈ (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr) :=
        List.mem_filter.mpr ⟨hf, rfl⟩
      rw [← hzip_shr B hB B₀ hB₀ hid] at hfm
      exact ⟨snap, (List.of_mem_zip (List.mem_filter.mp hfm).1).1⟩
    · intro aid haid
      apply hfr aid; intro ⟨B₀, hB₀, hid₀⟩
      have hm : aid ∈ Ω_after.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map.mpr ⟨B₀, hB₀, hid₀⟩
      rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hid⟩; exact haid ⟨B, hB, hid⟩
  · iapply (hlist_step Ω_after.abs Ω_rem.abs hid_map (fun _ h => h) (fun _ h => h)); iexact Hlist
private theorem dag_release_borrowShr_es :
    ∀ {allowNested : Bool} {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω' →
      ∀ ℓ ty, .borrowShr ℓ ty ∈ es → ∃ u, Ω'.getAnon? u = some (.borrowShr ℓ ty)
  | _, _, _, _, [], _, _, .nil _, _, _, hm => by cases hm
  | _, _, Ω₀, _, .borrowShr ℓ₀ ty₀ :: _, _, _, .borrowShr (u := u) _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl
    · cases hc; exact ⟨u, endAbsDag_release_anon_mono hrest (SymState.getAnon?_setAnon_self Ω₀ u _)⟩
    · exact dag_release_borrowShr_es hrest ℓ ty htl
  | _, _, _, _, .borrowMut _ _ :: _, _, _, .borrowMut _ _ _ _ _ _ _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl; cases hc; exact dag_release_borrowShr_es hrest ℓ ty htl
  | _, _, _, _, .projBorrows _ _ _ :: _, _, _, .projBorrows _ _ _ _ _ _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl; cases hc; exact dag_release_borrowShr_es hrest ℓ ty htl
  | _, _, _, _, .symProj _ _ _ false :: _, _, _, .symProjBorrow _ _ _ _ _ _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl; cases hc; exact dag_release_borrowShr_es hrest ℓ ty htl
private theorem dag_release_abs_borrowShr_aux {allowNested : Bool} :
    ∀ {aid : AbsId} {Ω₀ Ω_mid : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω_mid →
      ∀ B ∈ Ω_mid.abs, ∃ B₀ ∈ Ω₀.abs, B.id = B₀.id ∧
        ∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries ↔ .borrowShr ℓ ty ∈ B₀.entries
  | _, _, _, [], _, _, .nil _ => fun B hB => ⟨B, hB, rfl, fun _ _ => .rfl⟩
  | _, _, _, .borrowShr _ _ :: _, _, _, .borrowShr _ hrest => fun B hB =>
    dag_release_abs_borrowShr_aux hrest B hB
  | _, Ω₀, _, .borrowMut _ _ :: _, _, _, .borrowMut (ty := ty) (σ := σ) (u := u) _ _ _ _ _ _ _ hrest => fun B hB => by
    obtain ⟨B₁, hB₁, hid₁, hbs₁⟩ := dag_release_abs_borrowShr_aux hrest B hB
    by_cases htb : ty.hasBorrows = true
    · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB₁
      rcases hB₁ with ⟨B₀, hB₀, rfl⟩
      refine ⟨B₀, hB₀, hid₁.trans (dagEnd_depositOne_id _ σ ty B₀), fun ℓ₀ ty₀ => (hbs₁ ℓ₀ ty₀).trans ?_⟩
      dsimp only [dagEnd_depositOne]; split
      · split
        · exact .rfl
        · simp [List.mem_append]
      · exact .rfl
    · simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB₁
      exact ⟨B₁, hB₁, hid₁, hbs₁⟩
  | _, Ω₀, _, .projBorrows _ _ _ :: _, _, _,
      .projBorrows (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf) hanc huniq hentries _ _ _ hrest
  | _, Ω₀, _, .symProj _ _ _ false :: _, _, _,
      .symProjBorrow (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf) hanc huniq hentries _ _ _ hrest => fun B hB => by
    obtain ⟨B₁, hB₁, hid₁, hbs₁⟩ := dag_release_abs_borrowShr_aux hrest B hB
    simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
    rcases hB₁ with ⟨B₀, hB₀, rfl⟩
    by_cases heq : (B₀.id == ancId) = true
    · simp only [heq, ↓reduceIte] at hid₁ hbs₁
      have hB₀_eq : B₀ = A_anc := by
        have hb := beq_iff_eq.mp heq
        have hp := (cntPerm_cons_removeAbs_of_findAbs? hanc huniq).subset hB₀
        rcases List.mem_cons.mp hp with rfl | hrem; rfl
        exfalso; have hne := (List.mem_filter.mp hrem).2; rw [hb] at hne; simp at hne
      rw [hB₀_eq] at hid₁
      refine ⟨A_anc, dagEnd_findAbs?_mem hanc, hid₁, fun ℓ ty => ?_⟩
      rw [hbs₁, hentries]; simp [List.mem_append]
    · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hid₁ hbs₁
      exact ⟨B₀, hB₀, hid₁, hbs₁⟩
private theorem dag_release_abs_borrowShr_iff {aid : AbsId} {Ω₀ Ω_mid : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid Ω₀ es outSyms projLinks Ω_mid) :
    ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∃ B₀ ∈ Ω₀.abs, B.id = B₀.id ∧
      ∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries ↔ .borrowShr ℓ ty ∈ B₀.entries := by
  intro B hB
  simp only [SymState.removeParentAll, List.mem_map] at hB
  rcases hB with ⟨Bm, hBm, rfl⟩
  exact dag_release_abs_borrowShr_aux hrel Bm hBm
end DagLedgerAndShrHelpers
/-! ## Section 2: Flat + Nested `outSyms` Extraction & Anonymous Slot Allocation -/
section DagOutSymsAndAnons
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
theorem dag_extract_flat_outSyms_hi
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat) (Γ' : SymValEnv ctx) :
    ∀ (flatSyms : List (LLBC.Loan × SymId × SymTy)) (Γ_acc : SymValTypedEnv T GF Eff pc),
      (flatSyms.map (fun p => p.2.1)).Nodup →
      (∀ p ∈ flatSyms, Nonempty (ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget env p.2.2 = true)) →
      ([∗list] p ∈ flatSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) -∗
      ∃ (Γ_fin : SymValTypedEnv T GF Eff pc),
        ⌜(∀ σ, (∀ p ∈ flatSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ_acc.get? σ) ∧
         (∀ p ∈ flatSyms, ∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? p.2.2 = some H)
            (a_hi : H.HiTy) (a_l1 : ctx.carrier p.2.2),
            Γ_fin.Binds p.2.1 H a_hi ∧ Γ' p.2.1 p.2.2 = some a_l1 ∧
            bridge.rel p.2.2 H hres a_l1 a_hi ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1)⌝ ∗
        ([∗list] p ∈ flatSyms,
          ∃ (H : HiTyRel T GF Eff pc) (_hres : env.resolve? p.2.2 = some H)
            (a_hi : H.HiTy) (v_in : LLBCVal),
            ⌜Γ_fin.Binds p.2.1 H a_hi⌝ ∗
            H.ownRel γt a_hi v_in ∗
            ((∃ p_loc : MrPlace, (L p.1 ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ∨
             (∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
                (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
                ⌜(∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) ∧ U (L p.1) = some N⌝ ∗
                ((L p.1) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
                ⌜p_thin.ptr.metadata = none ∧
                  p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                  p_wide.aligned = p_thin.aligned ∧
                  (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                    arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
                H.semInterp.ownPlace γt p_wide v_in)))
  | [], Γ_acc, _, _ => by
    iintro _; iexists Γ_acc
    isplitr; { ipureintro; exact ⟨(fun _ _ => rfl), (fun _ h => by cases h)⟩ }
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, Γ_acc, hnd, hres_out => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnd_hd : ∀ p ∈ rest, p.2.1 ≠ σ := fun p hp heq => hnd.1 (by simpa [heq] using List.mem_map_of_mem (f := fun q => q.2.1) hp)
    iintro Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    icases Hhd with ⟨%a_l1, %⟨hΓ'0, hbr0⟩, Hpay⟩
    obtain ⟨⟨H, hres⟩, _⟩ := hres_out (ℓ, σ, ty) (.head _) ⟨a_l1⟩
    have hpay_eq :
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a_l1 =
          iprop(∃ a_hi : H.HiTy,
            ⌜bridge.rel ty H hres a_l1 a_hi⌝ ∗
            ((⌜(match ovsStripPatternsCore ty with | .slice _ => U (L ℓ) = none | _ => True)⌝ ∗
                hiLoanMutTok H γt (L ℓ) a_hi) ∨
              ∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
                (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
                ⌜(∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) ∧ U (L ℓ) = some N⌝ ∗
                ((L ℓ) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
                ⌜p_thin.ptr.metadata = none ∧
                  p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                  p_wide.aligned = p_thin.aligned ∧
                  (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                    arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
                hiLoanMutTok H γt ℓ_w a_hi)) := by
      unfold LoanMutSlotPayload; dsimp only; split <;> rename_i hres'
      · rw [hres] at hres'; cases hres'; rfl
      · rw [hres] at hres'; cases hres'
    irevert Hpay; rw [hpay_eq]; iintro ⟨%a_hi, %hrel, Hdisj⟩
    let Γ_mid := Γ_acc.insert σ H a_hi
    icases dag_extract_flat_outSyms_hi env ctx bridge L γt slotRes U Γ' rest Γ_mid hnd.2
      (fun p hp => hres_out p (.tail _ hp)) $$ Htl with ⟨%Γ_fin, %⟨hΓ_eq, hΓ_rest⟩, Htl'⟩
    have hbinds_hd : Γ_fin.Binds σ H a_hi := by
      have heq_s := hΓ_eq σ hnd_hd; change Γ_fin.get? σ = Γ_mid.get? σ at heq_s
      rw [SymValTypedEnv.get?_insert_self] at heq_s; exact ⟨⟨H, a_hi⟩, heq_s, rfl, rfl⟩
    iexists Γ_fin; isplitr
    · ipureintro; refine ⟨fun σ₀ hne => ?_, fun p hp => ?_⟩
      · have hne1 : σ ≠ σ₀ := hne (ℓ, σ, ty) (.head _)
        exact (hΓ_eq σ₀ fun p hp => hne p (.tail _ hp)).trans (SymValTypedEnv.get?_insert_ne Γ_acc hne1.symm H a_hi)
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨H, hres, a_hi, a_l1, hbinds_hd, hΓ'0, hrel, hbr0⟩
        · exact hΓ_rest p htl
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitr [Htl']
    · icases Hdisj with ⟨H1 | H2⟩
      · unfold hiLoanMutTok HiTyRel.ownHiPlace
        icases H1 with ⟨_, Htok⟩; icases Htok with ⟨%p_loc, %v_in, #Haddr, HownR, Hpl⟩
        iexists H, hres, a_hi, v_in; isplitr; { ipureintro; exact hbinds_hd }
        isplitl [HownR]; { iexact HownR }
        ileft; iexists p_loc; iframe Haddr Hpl
      · unfold hiLoanMutTok HiTyRel.ownHiPlace
        icases H2 with ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %hU, #Ht, #Hw, #Hpm, %hw_meta, Htok⟩
        icases Htok with ⟨%p_w, %v_in, #Haddr_w, HownR, Hpl⟩
        icases loanAddrTok_agree_wand $$ Hw Haddr_w with %hpw; subst p_w
        iexists H, hres, a_hi, v_in; isplitr; { ipureintro; exact hbinds_hd }
        isplitl [HownR]; { iexact HownR }
        iright; iexists ℓ_w, p_thin, p_wide, N, arrMiniTy, id, off
        isplitr; { ipureintro; exact hU }
        isplitr; { iexact Ht }
        isplitr; { iexact Hw }
        isplitr; { iexact Hpm }
        isplitr; { ipureintro; exact hw_meta }
        iexact Hpl
    · iexact Htl'
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem dag_nestedInnerAddrPins_sym_eq_emp (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (σ : SymId) (ty_s : SymTy) :
    ∀ τ : SymTy,
      NestedInnerAddrPins (GF := GF) krate L io placePin ℓ (fun _ => 0) (.sym σ ty_s) τ = iprop(emp) := by
  intro τ; unfold NestedInnerAddrPins
  induction τ with
  | pattern base _ ih => rw [NestedInnerAddrPinsStep.eq_def]; exact ih
  | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def]
  | _ => rw [NestedInnerAddrPinsStep.eq_def]
private theorem dag_anonValMutPayloads_borMut_sym
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env' : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (v_mut : LLBCVal)
    (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? ty = some H)
    (a_l1 : sc.ctx.carrier ty) (hget : env'.vals σ ty = some a_l1)
    (hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1) : (if isUnsizedTarget sc.env ty then iprop(emp)
     else ∃ (p_loc : MrPlace) (v_in : LLBCVal),
       ⌜v_mut = .borrowMut (L ℓ) v_in⌝ ∗ ((L ℓ) ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        Ω' env' placePin (.borrowMut ℓ (.sym σ ty)) (.ref .erased ty .Mut) v_mut := by
  rw [AnonValMutPayloads.eq_def]; dsimp only
  have hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals (.sym σ ty) ty a_l1 :=
    cast (by rfl) (EvalSymVal.sym hget (by simp [SymTy.eqUpToErasedRegions]) (rfl : sc.ctx.carrier ty = sc.ctx.carrier ty))
  have hpins := dag_nestedInnerAddrPins_sym_eq_emp (GF := GF) krate L env'.innerOrigin placePin ℓ σ ty ty
  cases hu : isUnsizedTarget sc.env ty with
  | true =>
    simp only [↓reduceIte]; iintro _
    iexists a_l1; isplitr; { ipureintro; exact ⟨hev, hbr⟩ }
    rw [hpins]; itrivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hres]
    iintro ⟨%p_loc, %v_in, %hv, #Haddr, Hpl⟩
    iexists a_l1, p_loc
    isplitr; { ipureintro; exact ⟨hev, hbr⟩ }
    isplitr; { iexact Haddr }
    subst hv; dsimp only
    isplitl [Hpl]; { iexact Hpl }
    rw [hpins]; itrivial
theorem dag_finalize_flat_outSyms_ownVal
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (Γ_fin : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env' : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace) :
    ∀ flatSyms : List (LLBC.Loan × SymId × SymTy),
      (∀ p ∈ flatSyms, p.2.2.hasBorrows = false) →
      (∀ p ∈ flatSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true)) →
      (∀ p ∈ flatSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
        env'.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1) →
      ([∗list] p ∈ flatSyms,
        ∃ (H : HiTyRel T GF Eff pc) (_hres : sc.env.resolve? p.2.2 = some H)
          (a_hi : H.HiTy) (v_in : LLBCVal),
          ⌜Γ_fin.Binds p.2.1 H a_hi⌝ ∗
          H.ownRel γt a_hi v_in ∗
          ((∃ p_loc : MrPlace, (L p.1 ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ∨
           (∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
              (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
              ⌜(∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) ∧ U (L p.1) = some N⌝ ∗
              ((L p.1) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                  arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
              H.semInterp.ownPlace γt p_wide v_in))) -∗
      ([∗list] p ∈ flatSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
          Ω' env' placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut)
  | [], _, _, _ => by
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, hflat, hres_out, hbr_flat => by
    iintro Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    icases dag_finalize_flat_outSyms_ownVal sc L Γ_fin Γ_symB S γt slotRes U Ω' env' placePin rest
      (fun p hp => hflat p (.tail _ hp)) (fun p hp => hres_out p (.tail _ hp))
      (fun p hp => hbr_flat p (.tail _ hp)) $$ Htl with Htl_res
    have hnb := hflat (ℓ, σ, ty) (.head _)
    have hmk : SymVal.mkSym σ ty = .sym σ ty := by simp [SymVal.mkSym, hnb]
    obtain ⟨a_l1, hget_l1, hbr_l1⟩ := hbr_flat (ℓ, σ, ty) (.head _)
    have hhd_step :
        (∃ (H : HiTyRel T GF Eff pc) (_hres : sc.env.resolve? ty = some H)
          (a_hi : H.HiTy) (v_in : LLBCVal),
          ⌜Γ_fin.Binds σ H a_hi⌝ ∗
          H.ownRel γt a_hi v_in ∗
          ((∃ p_loc : MrPlace, (L ℓ ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ∨
           (∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
              (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
              ⌜(∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) ∧ U (L ℓ) = some N⌝ ∗
              ((L ℓ) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                  arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
              H.semInterp.ownPlace γt p_wide v_in))) ⊢@{IProp GF}
        ∃ v_mut : LLBCVal,
          OwnValLoanFrac sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
            (.borrowMut ℓ (.mkSym σ ty)) (.ref .erased ty .Mut) v_mut ∗
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
            Ω' env' placePin (.borrowMut ℓ (.mkSym σ ty)) (.ref .erased ty .Mut) v_mut := by
      rw [hmk]; iintro ⟨%H, %hres, %a_hi, %v_in, %hb, HownR, Hdisj⟩
      ihave Hsym := (OwnValLoanFrac_sym_iff sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty.atInner σ ty ty v_in a_hi hres hb).2 $$ HownR
      have hsem : sc.env.resolveSem? ty = some H.semInterp := by simp [HiTypeEnv.resolveSem?, hres]
      icases Hdisj with ⟨Hd1 | Hd2⟩
      · icases Hd1 with ⟨%p_loc, #Haddr, Hpl⟩
        cases hsz : isUnsizedTarget sc.env ty with
        | false =>
          iexists (.borrowMut (L ℓ) v_in)
          isplitl [Hsym]
          · iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
              ℓ (.sym σ ty) .erased ty (.borrowMut (L ℓ) v_in) hsz).2
            iexists v_in; isplitr; { ipureintro; rfl }
            iexact Hsym
          · iapply (dag_anonValMutPayloads_borMut_sym sc L γt slotRes U Ω' env' placePin ℓ σ ty
              (.borrowMut (L ℓ) v_in) H hres a_l1 hget_l1 hbr_l1)
            simp only [hsz, Bool.false_eq_true, ↓reduceIte]
            iexists p_loc, v_in; isplitr; { ipureintro; rfl }
            iframe Haddr Hpl
        | true =>
          have hunsized : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
            simp [isUnsizedTarget, hsem] at hsz; exact hsz
          iexists (.borrowRes (L ℓ))
          isplitl [Hpl Hsym]
          · iapply (OwnValLoanFrac_borrowMut_unsized_of_native sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
              ℓ (.sym σ ty) .erased ty p_loc v_in hsem hunsized)
            iframe Haddr Hpl Hsym
          · iapply (dag_anonValMutPayloads_borMut_sym sc L γt slotRes U Ω' env' placePin ℓ σ ty
              (.borrowRes (L ℓ)) H hres a_l1 hget_l1 hbr_l1)
            simp only [hsz, ↓reduceIte]; itrivial
      · icases Hd2 with ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %h_sl_u, #Ht, #Hw, #Hpm, %hw_meta, Hpl⟩
        have huns_ty := (hres_out (ℓ, σ, ty) (.head _) ⟨a_l1⟩).2 h_sl_u.1
        have hunsized : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
          simp [isUnsizedTarget, hsem] at huns_ty; exact huns_ty
        iexists (.borrowRes ℓ_w)
        isplitl [Hpl Hsym]
        · iapply (OwnValLoanFrac_borrowMut_unsized_of_wide sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
            ℓ ℓ_w (.sym σ ty) .erased ty p_thin p_wide N arrMiniTy id off v_in hsem hunsized
            hw_meta.1 hw_meta.2.1 hw_meta.2.2.1 trivial hw_meta.2.2.2)
          iframe Hw Ht Hpm Hpl Hsym
        · iapply (dag_anonValMutPayloads_borMut_sym sc L γt slotRes U Ω' env' placePin ℓ σ ty
            (.borrowRes ℓ_w) H hres a_l1 hget_l1 hbr_l1)
          simp only [huns_ty, ↓reduceIte]; itrivial
    ihave Hhd_res := hhd_step $$ Hhd
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    iframe Hhd_res Htl_res
def EdAnonKind.app? (nestedApp? : LLBC.Loan → Option TyApp) : EdAnonKind → Option TyApp
  | .borShr _ _ => none
  | .borMut ℓ _ ty => if ty.hasBorrows then nestedApp? ℓ else none
noncomputable def dagNewAnonPayload (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω' : SymState) (env' : SymExecEnv ctx)
    (placePin : BackSlotKey → List MrPlace) (app? : Option TyApp) (v_sym : SymVal) (τ : SymTy)
    (v_llbc : LLBCVal) : IProp GF :=
  match app? with
  | none => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin v_sym τ v_llbc
  | some t_u => iprop(⌜SymTyAppCompat env τ t_u⌝ ∗ ownValNoAddrAppOpt env.hκ.toInstCtx γt t_u v_llbc)
theorem dag_newAnons_interp_and_sums_aux
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω' : SymState} {env' : SymExecEnv ctx} {placePin : BackSlotKey → List MrPlace}
    {nestedApp? : LLBC.Loan → Option TyApp} :
    ∀ (newAnons : List (LLBC.Unnamed × EdAnonKind))
      (shrPairs : List (AbsProjEntry × AbsEntryFrac))
      (outSyms : List (LLBC.Loan × SymId × SymTy)),
      (newAnons.map Prod.fst).Nodup →
      (∀ p ∈ shrPairs, ∃ ℓ ty, p.1 = .borrowShr ℓ ty) →
      (∀ p ∈ shrPairs, p.2 ≠ .parked) →
      (newAnons.filterMap (fun p => match p.2 with | .borMut ℓ σ ty => some (ℓ, σ, ty) | .borShr _ _ => none) = outSyms) →
      (newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
        shrPairs.filterMap (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none)) →
      ([∗list] p ∈ shrPairs, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) -∗
      ([∗list] p ∈ outSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac env L Γ Γ_symB S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
          Ω' env' placePin (if p.2.2.hasBorrows then nestedApp? p.1 else none)
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) -∗
      ∃ (F_na : LLBC.Unnamed → BorShrFracMap) (llbc_na : LLBC.Unnamed → LLBCVal),
        ⌜(∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          (newAnons.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
            (shrPairs.map (fun p => match p.1, p.2 with
              | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_phys then q.val else 0
              | _, _ => 0)).sum) ∧
         (∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          (newAnons.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys p.2.val).sum =
            (outSyms.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum ∧
          (newAnons.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum = 0)⌝ ∗
        ([∗list] p ∈ newAnons,
          OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1) ∗
          dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
            Ω' env' placePin (p.2.app? nestedApp?) p.2.val p.2.ty (llbc_na p.1))
  | [], shrPairs, outSyms, _, hsp, _, hfm, hfs => by
    iintro Hsp Hout
    cases outSyms with
    | cons _ _ => simp at hfm
    | nil =>
      cases shrPairs with
      | cons p _ => obtain ⟨ℓ, ty, h1⟩ := hsp p (.head _); simp only [List.filterMap_cons, h1] at hfs; simp at hfs
      | nil =>
        iexists (fun _ => BorShrFracMap.empty), (fun _ => .unit)
        isplitr; { ipureintro; exact ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩ }
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (u, kind) :: rest, shrPairs, outSyms, hnd, hsp, hnp, hfm, hfs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases kind with
    | borShr ℓ ty =>
      simp only [List.filterMap_cons] at hfm hfs
      cases shrPairs with
      | nil => simp at hfs
      | cons sp shrRest =>
        obtain ⟨ℓ₀, ty₀, hsp0⟩ := hsp sp (.head _)
        simp only [List.filterMap_cons, hsp0, List.cons.injEq, Prod.mk.injEq] at hfs
        rcases hfs with ⟨⟨rfl, rfl⟩, hfs'⟩
        iintro Hsp Hout
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hsp with ⟨Hsp_hd, Hsp_tl⟩
        icases dag_newAnons_interp_and_sums_aux rest shrRest outSyms hnd.2
          (fun p hp => hsp p (.tail _ hp)) (fun p hp => hnp p (.tail _ hp))
          hfm hfs' $$ Hsp_tl Hout with
          ⟨%F_tl, %ll_tl, %⟨hsum_tl, hzero_tl⟩, Hna_tl⟩
        irevert Hsp_hd; rw [hsp0]; unfold InterpAbsEntryF; dsimp only
        cases hp : S.get? (L ℓ) with
        | none => iintro %hf; cases hf
        | some pin =>
          cases hsp2 : sp.2 with
          | none | sub _ => iintro %hf; cases hf
          | parked => exact absurd hsp2 (hnp sp (.head _))
          | shr q =>
            iintro Htok
            let F_na : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then BorShrFracMap.singleton ℓ q else F_tl w
            let llbc_na : LLBC.Unnamed → LLBCVal := fun w => if w = u then .borrowShr (L ℓ) else ll_tl w
            have hF_tl : ∀ p ∈ rest, F_na p.1 = F_tl p.1 := fun p hp' => by
              have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
              simp [F_na, hne]
            have hll_tl : ∀ p ∈ rest, llbc_na p.1 = ll_tl p.1 := fun p hp' => by
              have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
              simp [llbc_na, hne]
            iexists F_na, llbc_na
            isplitr
            · ipureintro; refine ⟨fun owns₀ L₀ ℓ_phys => ?_, fun owns₀ L₀ ℓ_phys => ?_⟩
              · simp only [List.map_cons, List.sum_cons]
                rw [os_rat_sum_eq rest _ _ (fun p hp' => by rw [hF_tl p hp']), hsum_tl owns₀ L₀ ℓ_phys, hsp0, hsp2]
                have hhd : valShrFracSum owns₀ L₀ (F_na u) ℓ_phys (EdAnonKind.borShr ℓ ty).val =
                    if L₀ ℓ == ℓ_phys then q.val else 0 := by
                  dsimp only [EdAnonKind.val]; rw [valShrFracSum.eq_def]; simp [F_na]
                rw [hhd]
              · simp only [List.map_cons, List.sum_cons]
                have hm1 := (hzero_tl owns₀ L₀ ℓ_phys).1
                have hm2 : (rest.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
                    (rest.map fun p => valResFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val).sum :=
                  os_rat_sum_eq rest _ _ fun p hp' => by rw [hF_tl p hp']
                have hz1 : valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys (EdAnonKind.borShr ℓ ty).val = 0 := by
                  dsimp only [EdAnonKind.val]; rw [valSymBShrFracSum.eq_def]
                have hz2 : valResFracSum owns₀ L₀ (F_na u) ℓ_phys (EdAnonKind.borShr ℓ ty).val = 0 := by
                  dsimp only [EdAnonKind.val]; rw [valResFracSum.eq_def]
                simp [hm1, hm2, (hzero_tl owns₀ L₀ ℓ_phys).2, hz1, hz2, Rat.zero_add]
            · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
              isplitl [Htok]
              · simp only [EdAnonKind.val, EdAnonKind.ty, F_na, llbc_na, ↓reduceIte]
                isplitl [Htok]
                · iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S γt
                    (BorShrFracMap.singleton ℓ q) ℓ ty .erased ty
                    (BorShrFracMap.get?_singleton_self ℓ q) hp)
                  iexact Htok
                · rw [EdAnonKind.app?, dagNewAnonPayload, AnonValMutPayloads.eq_def]; itrivial
              · have hmono :
                    ([∗list] p ∈ rest,
                      OwnValLoanFrac env L Γ Γ_symB S γt (F_tl p.1) p.2.val p.2.ty (ll_tl p.1) ∗
                      dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
                        Ω' env' placePin (p.2.app? nestedApp?) p.2.val p.2.ty (ll_tl p.1)) ⊢@{IProp GF}
                    ([∗list] p ∈ rest,
                      OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1) ∗
                      dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
                        Ω' env' placePin (p.2.app? nestedApp?) p.2.val p.2.ty (llbc_na p.1)) := by
                  apply BigSepL.bigSepL_mono; intro _ p hm
                  have hm' := List.mem_of_getElem? hm; rw [hF_tl p hm', hll_tl p hm']
                iapply hmono; iexact Hna_tl
    | borMut ℓ σ ty =>
      simp only [List.filterMap_cons] at hfm hfs
      cases outSyms with
      | nil => simp at hfm
      | cons os outRest =>
        simp only [List.cons.injEq] at hfm; rcases hfm with ⟨rfl, hfm'⟩
        iintro Hsp Hout
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hout with ⟨Hout_hd, Hout_tl⟩
        icases dag_newAnons_interp_and_sums_aux rest shrPairs outRest hnd.2 hsp hnp hfm' hfs
          $$ Hsp Hout_tl with ⟨%F_tl, %ll_tl, %⟨hsum_tl, hzero_tl⟩, Hna_tl⟩
        icases Hout_hd with ⟨%v_mut, Hmut_tok, Hmut_pay⟩
        let F_na : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then BorShrFracMap.empty else F_tl w
        let llbc_na : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_mut else ll_tl w
        have hF_tl : ∀ p ∈ rest, F_na p.1 = F_tl p.1 := fun p hp' => by
          have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
          simp [F_na, hne]
        have hll_tl : ∀ p ∈ rest, llbc_na p.1 = ll_tl p.1 := fun p hp' => by
          have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
          simp [llbc_na, hne]
        iexists F_na, llbc_na
        isplitr
        · ipureintro; refine ⟨fun owns₀ L₀ ℓ_phys => ?_, fun owns₀ L₀ ℓ_phys => ?_⟩
          · simp only [List.map_cons, List.sum_cons]
            rw [os_rat_sum_eq rest _ _ (fun p hp' => by rw [hF_tl p hp']), hsum_tl owns₀ L₀ ℓ_phys]
            have hz : valShrFracSum owns₀ L₀ (F_na u) ℓ_phys (EdAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [EdAnonKind.val]; rw [valShrFracSum.eq_def]
              dsimp only [SymVal.mkSym]; split <;> rw [valShrFracSum.eq_def]
            rw [hz, Rat.zero_add]
          · simp only [List.map_cons, List.sum_cons]
            have hm1 := (hzero_tl owns₀ L₀ ℓ_phys).1
            have hm2 : (rest.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
                (rest.map fun p => valResFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val).sum :=
              os_rat_sum_eq rest _ _ fun p hp' => by rw [hF_tl p hp']
            have hz2 : valResFracSum owns₀ L₀ (F_na u) ℓ_phys (EdAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [EdAnonKind.val]; rw [valResFracSum.eq_def]
              dsimp only [SymVal.mkSym]; split <;> rw [valResFracSum.eq_def]
            refine ⟨by rw [hm1]; rfl, by rw [hm2, (hzero_tl owns₀ L₀ ℓ_phys).2, hz2, Rat.zero_add]⟩
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hmut_tok Hmut_pay]
          · simp only [EdAnonKind.val, EdAnonKind.ty, EdAnonKind.app?, F_na, llbc_na, ↓reduceIte]; iframe Hmut_tok Hmut_pay
          · have hmono :
                ([∗list] p ∈ rest,
                  OwnValLoanFrac env L Γ Γ_symB S γt (F_tl p.1) p.2.val p.2.ty (ll_tl p.1) ∗
                  dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
                    Ω' env' placePin (p.2.app? nestedApp?) p.2.val p.2.ty (ll_tl p.1)) ⊢@{IProp GF}
                ([∗list] p ∈ rest,
                  OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1) ∗
                  dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
                    Ω' env' placePin (p.2.app? nestedApp?) p.2.val p.2.ty (llbc_na p.1)) := by
              apply BigSepL.bigSepL_mono; intro _ p hm
              have hm' := List.mem_of_getElem? hm; rw [hF_tl p hm', hll_tl p hm']
            iapply hmono; iexact Hna_tl
theorem dag_alloc_newAnons_ownAnonSlots
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F_na : LLBC.Unnamed → BorShrFracMap) (llbc_na : LLBC.Unnamed → LLBCVal) :
    ∀ (newAnons : List (LLBC.Unnamed × EdAnonKind))
      (Ω_base Ω_target : SymState)
      (anonTy₀? : LLBC.Unnamed → Option SymTy)
      (F_anon₀ : LLBC.Unnamed → BorShrFracMap)
      (llbcAnon₀ : LLBC.Unnamed → LLBCVal),
      (newAnons.map Prod.fst).Nodup →
      (∀ p ∈ newAnons, Ω_base.getAnon? p.1 = none) →
      Ω_target.locals = Ω_base.locals →
      Ω_target.staticLoans = Ω_base.staticLoans →
      Ω_target.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω_base.anons.toList) →
      ([∗list] p ∈ newAnons,
        OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1)) -∗
      OwnAnonSlots env L Γ Γ_symB S γt anonTy₀? F_anon₀ llbcAnon₀ Ω_base -∗
      ∃ (anonTy'? : LLBC.Unnamed → Option SymTy)
        (F_anon' : LLBC.Unnamed → BorShrFracMap)
        (llbcAnon' : LLBC.Unnamed → LLBCVal),
        ⌜(∀ u, Ω_base.getAnon? u = none → (∀ p ∈ newAnons, p.1 ≠ u) →
            anonTy'? u = anonTy₀? u ∧ F_anon' u = F_anon₀ u ∧ llbcAnon' u = llbcAnon₀ u) ∧
         (∀ u v, Ω_base.getAnon? u = some v →
            anonTy'? u = anonTy₀? u ∧ F_anon' u = F_anon₀ u ∧ llbcAnon' u = llbcAnon₀ u) ∧
         (∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧ F_anon' p.1 = F_na p.1 ∧ llbcAnon' p.1 = llbc_na p.1)⌝ ∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy'? F_anon' llbcAnon' Ω_target
  | [], Ω_base, Ω_target, anonTy₀?, F_anon₀, llbcAnon₀, _, _, _, _, hperm => by
    iintro _ Han
    iexists anonTy₀?, F_anon₀, llbcAnon₀
    isplitr; { ipureintro; exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => (by cases h)⟩ }
    unfold OwnAnonSlots; simp only [List.map_nil, List.nil_append] at hperm
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm.symm).1; iexact Han
  | (u, kind) :: rest, Ω_base, Ω_target, anonTy₀?, F_anon₀, llbcAnon₀, hnd, hnone, hloc, hstat, hperm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnone_u : Ω_base.getAnon? u = none := hnone (u, kind) (.head _)
    let anonTy₁? : LLBC.Unnamed → Option SymTy := fun w => if w = u then some kind.ty else anonTy₀? w
    let F_anon₁ : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then F_na u else F_anon₀ w
    let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u then llbc_na u else llbcAnon₀ w
    let Ω₁ : SymState := Ω_base.setAnon u kind.val
    have hperm_set := ed_setAnon_anons_perm Ω_base u kind.val hnone_u
    have hperm' : Ω_target.anons.toList.Perm ((rest.map fun p => (p.1, p.2.val)) ++ Ω₁.anons.toList) := by
      refine hperm.trans ?_
      have hm := List.perm_middle (a := (u, kind.val)) (l₁ := rest.map fun p => (p.1, p.2.val)) (l₂ := Ω_base.anons.toList)
      exact hm.symm.trans (hperm_set.symm.append_left _)
    have hnone' : ∀ p ∈ rest, Ω₁.getAnon? p.1 = none := fun p hp => by
      have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp)
      rw [SymState.getAnon?_setAnon_ne _ _ hne.symm]; exact hnone p (.tail _ hp)
    iintro Hlist Han
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    ihave Han₁ := OwnAnonSlots_alloc_ext env L Γ Γ_symB S γt anonTy₀? F_anon₀ llbcAnon₀
      Ω_base kind.val kind.ty (F_na u) (llbc_na u) hnone_u $$ Hhd Han
    icases dag_alloc_newAnons_ownAnonSlots env L Γ Γ_symB S γt F_na llbc_na
      rest Ω₁ Ω_target anonTy₁? F_anon₁ llbcAnon₁
      hnd.2 hnone' hloc hstat hperm' $$ Htl Han₁ with ⟨%anonTy'?, %F_anon', %llbcAnon', %⟨heq1, heq2, heq3⟩, Hfin⟩
    iexists anonTy'?, F_anon', llbcAnon'
    isplitr
    · ipureintro; refine ⟨fun w hw hne => ?_, fun w v hw => ?_, fun p hp => ?_⟩
      · have hne_u : w ≠ u := (hne (u, kind) (.head _)).symm
        have hw1 : Ω₁.getAnon? w = none := by rw [SymState.getAnon?_setAnon_ne _ _ hne_u.symm]; exact hw
        obtain ⟨ha, hb, hc⟩ := heq1 w hw1 (fun p hp => hne p (.tail _ hp))
        simp only [anonTy₁?, F_anon₁, llbcAnon₁, hne_u, ↓reduceIte] at ha hb hc; exact ⟨ha, hb, hc⟩
      · have hne_u : w ≠ u := fun he => by subst he; rw [hnone_u] at hw; cases hw
        have hw1 : Ω₁.getAnon? w = some v := by rw [SymState.getAnon?_setAnon_ne _ _ hne_u.symm]; exact hw
        obtain ⟨ha, hb, hc⟩ := heq2 w v hw1
        simp only [anonTy₁?, F_anon₁, llbcAnon₁, hne_u, ↓reduceIte] at ha hb hc; exact ⟨ha, hb, hc⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · obtain ⟨ha, hb, hc⟩ := heq2 u kind.val (SymState.getAnon?_setAnon_self Ω_base u kind.val)
          simp only [anonTy₁?, F_anon₁, llbcAnon₁, ↓reduceIte] at ha hb hc; exact ⟨ha, hb, hc⟩
        · exact heq3 p htl
    · iexact Hfin
theorem dag_split_newAnonPayloads
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes slotRes' : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {newAnons : List (LLBC.Unnamed × EdAnonKind)} {Ω' : SymState} {env' : SymExecEnv ctx}
    (placePin : BackSlotKey → List MrPlace)
    {anonTy'? : LLBC.Unnamed → Option SymTy} {anonApp'? : LLBC.Unnamed → Option TyApp}
    {llbcAnon' llbc_na : LLBC.Unnamed → LLBCVal} {nestedApp? : LLBC.Loan → Option TyApp}
    (hsr_loan : ∀ ℓ τ a, slotRes (.loan ℓ) τ a = slotRes' (.loan ℓ) τ a)
    (ht_new : ∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧
      anonApp'? p.1 = p.2.app? nestedApp? ∧ llbcAnon' p.1 = llbc_na p.1) :
    ([∗list] p ∈ newAnons,
      dagNewAnonPayload env ctx bridge L γt slotRes U opaqueAdts sglobSig
        Ω' env' placePin (p.2.app? nestedApp?) p.2.val p.2.ty (llbc_na p.1)) ⊢@{IProp GF}
      ([∗list] p ∈ newAnons.map (fun p => (p.1, p.2.val)),
        OwnAnonPolySlot env γt anonTy'? anonApp'? llbcAnon' p.1 p.2) ∗
      ([∗list] p ∈ newAnons.map (fun p => (p.1, p.2.val)),
        AnonMutSlot env ctx bridge L γt slotRes' U opaqueAdts sglobSig
          anonTy'? placePin Ω' env' anonApp'? p.1 p.2 (llbcAnon' p.1)) := by
  induction newAnons with
  | nil =>
    simp only [List.map_nil]
    iintro _; isplitl []
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons p ps ih =>
    simp only [List.map_cons]
    iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
    icases (ih fun q hq => ht_new q (.tail _ hq)) $$ Htl with ⟨Hpoly_tl, Hmut_tl⟩
    obtain ⟨hτ, ht, hll⟩ := ht_new p (.head _)
    cases hca : p.2.app? nestedApp? with
    | none =>
      irevert Hhd; unfold dagNewAnonPayload; dsimp only; iintro Hhd
      isplitl [Hpoly_tl]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl []
        · rw [OwnAnonPolySlot_eq_emp_of_anonApp_none env γt llbcAnon' hτ (ht.trans hca) p.2.val]; itrivial
        · iexact Hpoly_tl
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hhd]
        · unfold AnonMutSlot; rw [hτ, ht, hca, hll]; dsimp only
          iapply (AnonValMutPayloads_congr_slotRes env ctx bridge L γt slotRes slotRes' U opaqueAdts sglobSig Ω' env' placePin
            (fun ℓ τ a => by rw [hsr_loan ℓ τ a]) p.2.val p.2.ty (llbc_na p.1))
          iexact Hhd
        · iexact Hmut_tl
    | some t_u =>
      irevert Hhd; unfold dagNewAnonPayload; dsimp only; iintro Hhd
      isplitl [Hhd Hpoly_tl]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hhd]
        · rw [OwnAnonPolySlot_eq env γt llbcAnon' hτ (ht.trans hca) p.2.val, hll]; iexact Hhd
        · iexact Hpoly_tl
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl []
        · unfold AnonMutSlot; rw [hτ, ht, hca]; itrivial
        · iexact Hmut_tl
theorem dag_alloc_newAnons_ownAnonPolyVals
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    {newAnons : List (LLBC.Unnamed × EdAnonKind)} {Ω_base Ω_target : SymState}
    {anonTy₀? anonTy'? : LLBC.Unnamed → Option SymTy} {anonApp₀? anonApp'? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₀ llbcAnon' : LLBC.Unnamed → LLBCVal}
    (hperm : Ω_target.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω_base.anons.toList))
    (ht_old : ∀ u v, Ω_base.getAnon? u = some v →
      anonTy'? u = anonTy₀? u ∧ anonApp'? u = anonApp₀? u ∧ llbcAnon' u = llbcAnon₀ u) :
    ([∗list] p ∈ newAnons.map (fun p => (p.1, p.2.val)),
      OwnAnonPolySlot env γt anonTy'? anonApp'? llbcAnon' p.1 p.2) -∗
    OwnAnonPolyVals env γt anonTy₀? anonApp₀? llbcAnon₀ Ω_base -∗
    OwnAnonPolyVals env γt anonTy'? anonApp'? llbcAnon' Ω_target := by
  iintro Hnew Hpoly
  ihave Hpoly' := (OwnAnonPolyVals_congr_ctx env γt Ω_base
    (fun u v hu => (ht_old u v hu).1.symm) (fun u v hu => (ht_old u v hu).2.1.symm)
    (fun u v hu => (ht_old u v hu).2.2.symm)).1 $$ Hpoly
  iunfold OwnAnonPolyVals at Hpoly'; unfold OwnAnonPolyVals
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  iframe Hnew Hpoly'
theorem dag_alloc_newAnons_anonMutPayloads
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes slotRes' : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {newAnons : List (LLBC.Unnamed × EdAnonKind)}
    {env_exec env' : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
    {anonTy₀? anonTy'? : LLBC.Unnamed → Option SymTy} {anonApp₀? anonApp'? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₀ llbcAnon' : LLBC.Unnamed → LLBCVal}
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hio : env'.innerOrigin = env_exec.innerOrigin)
    (hsr_loan : ∀ ℓ τ a, slotRes (.loan ℓ) τ a = slotRes' (.loan ℓ) τ a)
    (hvals : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → env'.vals σ τ = env_exec.vals σ τ)
    (hvals_stat : env'.vals.stat = env_exec.vals.stat)
    (hno_an : ∀ p ∈ outSyms, ¬ ∃ u v, Ω.getAnon? u = some v ∧ v.containsSym p.2.1 = true)
    (hperm : (Ω_mid.removeParentAll aid).anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (ht_old : ∀ u v, Ω.getAnon? u = some v →
      anonTy'? u = anonTy₀? u ∧ anonApp'? u = anonApp₀? u ∧ llbcAnon' u = llbcAnon₀ u) :
    ([∗list] p ∈ newAnons.map (fun p => (p.1, p.2.val)),
      AnonMutSlot env ctx bridge L γt slotRes' U opaqueAdts sglobSig
        anonTy'? placePin (Ω_mid.removeParentAll aid) env' anonApp'? p.1 p.2 (llbcAnon' p.1)) -∗
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
      anonTy₀? placePin Ω env_exec anonApp₀? llbcAnon₀ -∗
    AnonMutPayloads env ctx bridge L γt slotRes' U opaqueAdts sglobSig
      anonTy'? placePin (Ω_mid.removeParentAll aid) env' anonApp'? llbcAnon' := by
  let Ω' := Ω_mid.removeParentAll aid
  iintro Hnew' Hold
  ihave Hold' :
      ([∗list] p ∈ Ω.anons.toList,
        AnonMutSlot env ctx bridge L γt slotRes' U opaqueAdts sglobSig
          anonTy'? placePin Ω' env' anonApp'? p.1 p.2 (llbcAnon' p.1)) $$ [Hold]
  · unfold AnonMutPayloads; iapply BigSepL.bigSepL_mono $$ Hold
    intro _ ⟨u, v⟩ hmem
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
    obtain ⟨hτ, ht, hll⟩ := ht_old u v hu
    unfold AnonMutSlot; rw [hτ, ht, hll]
    cases anonTy₀? u <;> cases anonApp₀? u <;> try exact .rfl
    exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon₀ u)
      (fun _ _ => rfl) (fun ℓ τ a _ => by rw [hsr_loan ℓ τ a])
      (fun w τ_in a_in hs _ _ hev => ed_evalSymVal_release_mono hwf hwf' hA hcanEnd hrel
        (clean := fun σ => σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ)
        (fun _ h1 h2 => ⟨h1, h2⟩) (fun _ _ hc => hvals _ _ hc.2) hvals_stat hev fun σ hc =>
          ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hs σ hc⟩)),
           fun p hp heq => hno_an p hp ⟨u, v, hu, heq ▸ hs σ hc⟩⟩)
      (fun s τ₀ hs => hvals s τ₀ fun p hp heq => hno_an p hp ⟨u, v, hu, heq ▸ hs⟩)
      (fun σ₀ τ_b a_b hb hget =>
        (hvals σ₀ τ_b fun p hp heq => hno_an p hp ⟨u, v, hu, heq ▸ ed_containsSym_of_symValContainsSymBTy hb⟩).symm.trans hget)
      (fun _ _ _ _ _ => by rw [hio])
  unfold AnonMutPayloads
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  iframe Hnew' Hold'
end DagOutSymsAndAnons
/-! ## Section 3: Pure Remappers & `EndAbsDagFire` (`CharonStateInterp{Body,}_endAbsDag_fire*`) -/
section DagEndFireHelpers
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_containsSymTy_of_noSymB {s : SymId} :
    ∀ {v : SymVal}, v.hasNoSymB = true → v.containsSym s = true → ∃ τ₀, symValContainsSymTy s τ₀ v
  | .sym s' τ₀, _, h => by
    simp only [SymVal.containsSym, beq_iff_eq] at h; subst h; exact ⟨τ₀, .sym⟩
  | .symB _ _, hnb, _ => by simp [SymVal.hasNoSymB] at hnb
  | .box _, hnb, h =>
    let ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB (by simpa [SymVal.hasNoSymB] using hnb)
      (by simpa [SymVal.containsSym] using h)
    ⟨τ₀, .box hs⟩
  | .borrowMut _ _, hnb, h =>
    let ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB (by simpa [SymVal.hasNoSymB] using hnb)
      (by simpa [SymVal.containsSym] using h)
    ⟨τ₀, .borrowMut hs⟩
  | .loanShr _ _, hnb, h =>
    let ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB (by simpa [SymVal.hasNoSymB] using hnb)
      (by simpa [SymVal.containsSym] using h)
    ⟨τ₀, .loanShr hs⟩
  | .tuple fs, hnb, h => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    have hf_nb : f.hasNoSymB = true := (Bool.not_eq_false _).mp fun hfalse => by
      have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfalse] at this
    obtain ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB hf_nb hcf
    exact ⟨τ₀, .tuple hf hs⟩
  | .variant _ _ _ fs, hnb, h => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    have hf_nb : f.hasNoSymB = true := (Bool.not_eq_false _).mp fun hfalse => by
      have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfalse] at this
    obtain ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB hf_nb hcf
    exact ⟨τ₀, .variant hf hs⟩
  | .array _ fs, hnb, h => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    have hf_nb : f.hasNoSymB = true := (Bool.not_eq_false _).mp fun hfalse => by
      have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfalse] at this
    obtain ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB hf_nb hcf
    exact ⟨τ₀, .array hf hs⟩
  | .slice _ fs, hnb, h => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    have hf_nb : f.hasNoSymB = true := (Bool.not_eq_false _).mp fun hfalse => by
      have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfalse] at this
    obtain ⟨τ₀, hs⟩ := dag_containsSymTy_of_noSymB hf_nb hcf
    exact ⟨τ₀, .slice hf hs⟩
  | .bool _, _, h | .int _ _, _, h | .char _, _, h | .fnDef _, _, h | .boxDerefPtr _ _, _, h
  | .bot _, _, h | .loanMut _ _, _, h | .borrowShr _ _, _, h | .borrowRes _ _, _, h
  | .borrowFake _, _, h | .ignored _, _, h => by simp [SymVal.containsSym] at h
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_containsPlainSymTy_of_containsPlainSym {s : SymId} :
    ∀ {snap : SymBInnerSnap}, snap.containsPlainSym s = true → ∃ τ₀, snap.ContainsPlainSymTy s τ₀ := by
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro h; rw [SymBInnerSnap.containsPlainSym.eq_def] at h; cases h
  | shr v_in _ sub hns _ _ ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
    rcases h with hv | hs
    · obtain ⟨τ₀, ht⟩ := dag_containsSymTy_of_noSymB hns hv
      refine ⟨τ₀, ?_⟩; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inl ht
    · obtain ⟨τ₀, ht⟩ := ih hs
      refine ⟨τ₀, ?_⟩; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inr ht
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨τ₀, ht⟩ := ih f hf hcf
    refine ⟨τ₀, ?_⟩; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact ⟨f, hf, ht⟩
def dagSymsInInner : SymBInnerSnap → List SymId
  | .none => []
  | .shr v_in _ sub _ _ _ => symsInVal v_in ++ dagSymsInInner sub
  | .fields fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      dagSymsInInner f
termination_by s => sizeOf s
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_symsInInner_fields (fs : List SymBInnerSnap) :
    dagSymsInInner (.fields fs) = fs.flatMap dagSymsInInner := by
  rw [dagSymsInInner.eq_def]
  induction fs with | nil => rfl | cons f fs ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_mem_symsInInner_of_ContainsPlainSymTy {σ : SymId} {τ₀ : SymTy} :
    ∀ {s : SymBInnerSnap}, s.ContainsPlainSymTy σ τ₀ → σ ∈ dagSymsInInner s := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h; cases h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h
    rw [dagSymsInInner.eq_def]; rcases h with hv | hs
    · exact List.mem_append_left _ ((mem_symsInVal_iff σ v_in).mpr (ed_containsSym_of_symValContainsSymTy hv))
    · exact List.mem_append_right _ (ih hs)
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h
    rcases h with ⟨f, hf, hcf⟩; rw [dag_symsInInner_fields, List.mem_flatMap]; exact ⟨f, hf, ih f hf hcf⟩
private def dagNonActRank (es : List AbsProjEntry) (idx : Nat) : Nat :=
  ((es.take idx).filter fun e => !e.isActiveLoan).length
private def dagFindNthNonActIdx : List AbsProjEntry → Nat → Option Nat
  | [], _ => none
  | e :: es, k =>
    if !e.isActiveLoan then
      match k with
      | 0 => some 0
      | k' + 1 => (dagFindNthNonActIdx es k').map (· + 1)
    else (dagFindNthNonActIdx es k).map (· + 1)
private def dagMergeNonActFracs : List AbsProjEntry → List AbsEntryFrac → List AbsEntryFrac → List AbsEntryFrac
  | [], _, _ => []
  | e :: es, f :: fs, gs =>
    if !e.isActiveLoan then
      match gs with
      | g :: gs' => g :: dagMergeNonActFracs es fs gs'
      | [] => f :: dagMergeNonActFracs es fs []
    else f :: dagMergeNonActFracs es fs gs
  | _, [], _ => []
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_mergeNonActFracs_spec :
    ∀ (es : List AbsProjEntry) (fs gs : List AbsEntryFrac),
      es.length = fs.length →
      (es.filter fun e => !e.isActiveLoan).length = gs.length →
      let fs' := dagMergeNonActFracs es fs gs
      fs'.length = es.length ∧
      (es.zip fs').filter (fun p => !p.1.isActiveLoan) = (es.filter fun e => !e.isActiveLoan).zip gs ∧
      (es.zip fs').filter (fun p => p.1.isLoanShr) = (es.zip fs).filter (fun p => p.1.isLoanShr) ∧
      (∀ p ∈ es.zip fs', p.1.isActiveLoan = true → p ∈ es.zip fs)
  | [], [], [], _, _ => ⟨rfl, rfl, rfl, fun _ h _ => h⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h
  | e :: es, f :: fs, gs, hlen, hglen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    by_cases hna : (!e.isActiveLoan) = true
    · cases gs with
      | nil => simp [hna] at hglen
      | cons g gs' =>
        simp only [List.filter_cons, hna, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hglen
        obtain ⟨h1, h2, h3, h4⟩ := dag_mergeNonActFracs_spec es fs gs' hlen hglen
        have hns : e.isLoanShr = false := by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at hna ⊢
        have hact : e.isActiveLoan = false := by simpa using hna
        refine ⟨by simp [dagMergeNonActFracs, hna, h1], ?_, ?_, ?_⟩
        · simp [dagMergeNonActFracs, hna, h2]
        · simp [dagMergeNonActFracs, hna, hns, h3]
        · intro p hp hpa
          simp only [dagMergeNonActFracs, hna, ↓reduceIte, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | htl
          · simp [hact] at hpa
          · exact List.mem_cons_of_mem _ (h4 p htl hpa)
    · have hnaf : (!e.isActiveLoan) = false := Bool.eq_false_iff.mpr hna
      simp only [List.filter_cons, hnaf, Bool.false_eq_true, ↓reduceIte] at hglen
      obtain ⟨h1, h2, h3, h4⟩ := dag_mergeNonActFracs_spec es fs gs hlen hglen
      refine ⟨by simp [dagMergeNonActFracs, hnaf, h1], ?_, ?_, ?_⟩
      · simp [dagMergeNonActFracs, hnaf, h2]
      · simp only [dagMergeNonActFracs, hnaf, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.filter_cons]; split <;> simp [h3]
      · intro p hp hpa
        simp only [dagMergeNonActFracs, hnaf, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact .head _
        · exact List.mem_cons_of_mem _ (h4 p htl hpa)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_zip_filter_nonAct_eq {es : List AbsProjEntry} {fs : List AbsEntryFrac}
    (hlen : es.length = fs.length) : (es.zip fs).filter (fun p => !p.1.isActiveLoan) =
      (es.filter fun e => !e.isActiveLoan).zip (((es.zip fs).filter (fun p => !p.1.isActiveLoan)).map Prod.snd) := by
  induction es generalizing fs with
  | nil => cases fs <;> simp at hlen ⊢
  | cons e es ih =>
    cases fs with | nil => simp at hlen | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      by_cases hna : (!e.isActiveLoan) = true
      · simp only [List.zip_cons_cons, List.filter_cons, hna, ↓reduceIte, List.map_cons]
        exact congrArg ((e, f) :: ·) (ih hlen)
      · have hnaf : (!e.isActiveLoan) = false := Bool.eq_false_iff.mpr hna
        simp only [List.zip_cons_cons, List.filter_cons, hnaf, Bool.false_eq_true, ↓reduceIte]
        exact ih hlen
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_nonActRank_lookup :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) (idx : Nat) (e : AbsProjEntry),
      es.length = fs.length → es[idx]? = some e → (!e.isActiveLoan) = true →
      let k := dagNonActRank es idx
      (es.filter fun x => !x.isActiveLoan)[k]? = some e ∧
      (((es.zip fs).filter fun p => !p.1.isActiveLoan).map Prod.snd)[k]? = fs[idx]? ∧
      dagFindNthNonActIdx es k = some idx
  | [], _, _, _, _, h, _ => by simp at h
  | e₀ :: es, [], _, _, hlen, _, _ => by simp at hlen
  | e₀ :: es, f₀ :: fs, idx, e, hlen, hget, hna => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [dagNonActRank, hna, dagFindNthNonActIdx]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨h1, h2, h3⟩ := dag_nonActRank_lookup es fs idx' e hlen hget hna
      have hrk : dagNonActRank (e₀ :: es) (idx' + 1) =
          if (!e₀.isActiveLoan) then dagNonActRank es idx' + 1 else dagNonActRank es idx' := by
        by_cases h0 : (!e₀.isActiveLoan) = true
        · simp [dagNonActRank, List.take_succ_cons, h0]
        · have hf : (!e₀.isActiveLoan) = false := Bool.eq_false_iff.mpr h0
          simp [dagNonActRank, List.take_succ_cons, hf]
      dsimp only; rw [hrk]
      by_cases hna0 : (!e₀.isActiveLoan) = true
      · simp only [hna0, ↓reduceIte, List.filter_cons, List.zip_cons_cons, List.map_cons,
          List.getElem?_cons_succ, dagFindNthNonActIdx]
        exact ⟨h1, h2, by simp [h3]⟩
      · have hnaf : (!e₀.isActiveLoan) = false := Bool.eq_false_iff.mpr hna0
        simp only [hnaf, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.zip_cons_cons,
          List.getElem?_cons_succ, dagFindNthNonActIdx]
        exact ⟨h1, h2, by simp [h3]⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_findNthNonActIdx_spec :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) (k idx : Nat),
      es.length = fs.length → dagFindNthNonActIdx es k = some idx →
      ∃ e, es[idx]? = some e ∧ (!e.isActiveLoan) = true ∧ dagNonActRank es idx = k ∧
        (es.filter fun x => !x.isActiveLoan)[k]? = some e ∧
        (((es.zip fs).filter fun p => !p.1.isActiveLoan).map Prod.snd)[k]? = fs[idx]?
  | [], _, _, _, _, h => by simp [dagFindNthNonActIdx] at h
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | e₀ :: es, f₀ :: fs, k, idx, hlen, hfind => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    by_cases hna0 : (!e₀.isActiveLoan) = true
    · simp only [dagFindNthNonActIdx, hna0, ↓reduceIte] at hfind
      cases k with
      | zero =>
        simp only [Option.some.injEq] at hfind; subst hfind
        exact ⟨e₀, rfl, hna0, by simp [dagNonActRank], by simp [hna0], by simp [hna0]⟩
      | succ k' =>
        simp only [Option.map_eq_some_iff] at hfind; rcases hfind with ⟨idx', hfind', rfl⟩
        obtain ⟨e, he, hna, hrk, hf, hfs⟩ := dag_findNthNonActIdx_spec es fs k' idx' hlen hfind'
        exact ⟨e, by simpa, hna, by simp [dagNonActRank, List.take_succ_cons, hna0] at hrk ⊢; omega,
          by simp [hna0, hf], by simp [hna0, hfs]⟩
    · have hnaf : (!e₀.isActiveLoan) = false := Bool.eq_false_iff.mpr hna0
      simp only [dagFindNthNonActIdx, hnaf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfind
      rcases hfind with ⟨idx', hfind', rfl⟩
      obtain ⟨e, he, hna, hrk, hf, hfs⟩ := dag_findNthNonActIdx_spec es fs k idx' hlen hfind'
      exact ⟨e, by simpa, hna, by simp [dagNonActRank, List.take_succ_cons, hnaf] at hrk ⊢; omega,
        by simp [hnaf, hf], by simp [hnaf, hfs]⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_map_fst_zip_filter (q : AbsProjEntry → Bool) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es.length = fs.length → ((es.zip fs).filter (fun p => q p.1)).map Prod.fst = es.filter q
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | e :: es, f :: fs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    by_cases hq : q e = true
    · simp [List.zip_cons_cons, hq, dag_map_fst_zip_filter q es fs h]
    · have hqf : q e = false := Bool.eq_false_iff.mpr hq
      simp [List.zip_cons_cons, hqf, dag_map_fst_zip_filter q es fs h]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_mem_zip_active_eq :
    ∀ (es : List AbsProjEntry) (fs gs : List AbsEntryFrac),
      es.length = fs.length → es.length = gs.length →
      (∀ (idx : Nat) (e : AbsProjEntry), es[idx]? = some e → e.isActiveLoan = true → gs[idx]? = fs[idx]?) →
      ∀ p ∈ es.zip fs, p.1.isActiveLoan = true → p ∈ es.zip gs
  | [], [], [], _, _, _, _, h, _ => by cases h
  | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _
  | [], _, _ :: _, _, h, _, _, _, _ | _ :: _, _, [], _, h, _, _, _, _ => by simp at h
  | e :: es, f :: fs, g :: gs, h1, h2, heq, p, hp, hpa => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [List.zip_cons_cons, List.mem_cons] at hp ⊢
    rcases hp with rfl | htl
    · have hgf := heq 0 e rfl hpa; simp only [List.getElem?_cons_zero, Option.some.injEq] at hgf
      subst hgf; exact Or.inl rfl
    · exact Or.inr (dag_mem_zip_active_eq es fs gs h1 h2
        (fun idx e' hg => heq (idx + 1) e' (by simpa using hg)) p htl hpa)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_findAbs?_of_mem_nodup :
    ∀ {xs : List RegionAbs} {B : RegionAbs}, (xs.map RegionAbs.id).Nodup → B ∈ xs →
      xs.find? (fun X => X.id == B.id) = some B
  | [], _, _, h => by cases h
  | x :: xs, B, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd; rw [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : (x.id == B.id) = false := beq_false_of_ne fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      simp [hne, dag_findAbs?_of_mem_nodup hnd.2 htl]
private def dagRemapParked (Ω_rem Ω' : SymState) (p : CallParkedBorrow) : CallParkedBorrow :=
  if p.isCancelled then p else
  match Ω_rem.findAbs? p.aid, Ω'.findAbs? p.aid with
  | some B₀, some B => { p with idx := (dagFindNthNonActIdx B.entries (dagNonActRank B₀.entries p.idx)).getD p.idx }
  | _, _ => p
def dagFAbsFree' (Ω_rem Ω' : SymState) (F_abs' F_abs_free_u : AbsId → List AbsEntryFrac)
    (bid : AbsId) : List AbsEntryFrac :=
  match Ω_rem.findAbs? bid, Ω'.findAbs? bid with
  | some B₀, some B =>
    dagMergeNonActFracs B.entries (F_abs' bid)
      (((B₀.entries.zip (F_abs_free_u bid)).filter fun p => !p.1.isActiveLoan).map Prod.snd)
  | _, _ => F_abs' bid
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_mem_symsInInner_of_containsPlainSym {σ : SymId} {s : SymBInnerSnap}
    (h : s.containsPlainSym σ = true) : σ ∈ dagSymsInInner s :=
  let ⟨_, ht⟩ := dag_containsPlainSymTy_of_containsPlainSym h
  dag_mem_symsInInner_of_ContainsPlainSymTy ht
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_valResFracSum_eq_zero_of_noLoans (owns₀ : LLBC.Loan → Bool)
    (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal), v.hasLoans = false → v.hasBorrows = false → valResFracSum owns₀ L₀ F ℓ_v v = 0 := by
  have hlist : ∀ (k : Nat) (gs : List SymVal) (F : BorShrFracMap),
      (∀ g ∈ gs, ∀ F', g.hasLoans = false → g.hasBorrows = false → valResFracSum owns₀ L₀ F' ℓ_v g = 0) →
      (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasBorrows = false) → valResFracSumList owns₀ L₀ F ℓ_v k gs = 0 := by
    intro k gs; induction gs generalizing k with
    | nil => intro _ _ _ _; rw [valResFracSumList.eq_def]
    | cons g gs ih =>
      intro F hrec hnl hnb; rw [valResFracSumList.eq_def]; dsimp only
      rw [hrec g (.head _) (F.atIdx k) (hnl g (.head _)) (hnb g (.head _)),
        ih (k + 1) F (fun z hz => hrec z (.tail _ hz)) (fun z hz => hnl z (.tail _ hz)) (fun z hz => hnb z (.tail _ hz)), Rat.add_zero]
  intro F v; induction v using SymVal.ind generalizing F with
  | borrowRes _ _ | borrowMut _ _ _ => intro _ hnb; simp [SymVal.hasBorrows] at hnb
  | loanMut _ _ | loanShr _ _ _ => intro hnl _; simp [SymVal.hasLoans] at hnl
  | box _ ih =>
    intro hnl hnb; rw [valResFracSum.eq_def]
    exact ih F.atInner (by simpa [SymVal.hasLoans] using hnl) (by simpa [SymVal.hasBorrows] using hnb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hnl hnb; rw [valResFracSum.eq_def]; rw [SymVal.hasLoans, List.any_eq_false] at hnl; rw [SymVal.hasBorrows, List.any_eq_false] at hnb
    exact hlist 0 fs F ih (fun f hf => Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht)
      (fun f hf => Bool.eq_false_iff.mpr fun ht => hnb ⟨f, hf⟩ (List.mem_attach _ _) ht)
  | _ => intro _ _; rw [valResFracSum.eq_def]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_valShrFracSum_eq_zero_of_noBorrows_noLoans (owns₀ : LLBC.Loan → Bool)
    (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal), v.hasLoans = false → v.hasBorrows = false → valShrFracSum owns₀ L₀ F ℓ_v v = 0 := by
  have hlist : ∀ (k : Nat) (gs : List SymVal) (F : BorShrFracMap),
      (∀ g ∈ gs, ∀ F', g.hasLoans = false → g.hasBorrows = false → valShrFracSum owns₀ L₀ F' ℓ_v g = 0) →
      (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasBorrows = false) → valShrFracSumList owns₀ L₀ F ℓ_v k gs = 0 := by
    intro k gs; induction gs generalizing k with
    | nil => intro _ _ _ _; rw [valShrFracSumList.eq_def]
    | cons g gs ih =>
      intro F hrec hnl hnb; rw [valShrFracSumList.eq_def]; dsimp only
      rw [hrec g (.head _) (F.atIdx k) (hnl g (.head _)) (hnb g (.head _)),
        ih (k + 1) F (fun z hz => hrec z (.tail _ hz)) (fun z hz => hnl z (.tail _ hz)) (fun z hz => hnb z (.tail _ hz)), Rat.add_zero]
  intro F v; induction v using SymVal.ind generalizing F with
  | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ _ | symB _ _ => intro _ hnb; simp [SymVal.hasBorrows] at hnb
  | loanMut _ _ | loanShr _ _ _ => intro hnl _; simp [SymVal.hasLoans] at hnl
  | box _ ih => intro hnl hnb; rw [valShrFracSum.eq_def]; exact ih F.atInner (by simpa [SymVal.hasLoans] using hnl) (by simpa [SymVal.hasBorrows] using hnb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hnl hnb; rw [valShrFracSum.eq_def]; rw [SymVal.hasLoans, List.any_eq_false] at hnl; rw [SymVal.hasBorrows, List.any_eq_false] at hnb
    exact hlist 0 fs F ih (fun f hf => Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht)
      (fun f hf => Bool.eq_false_iff.mpr fun ht => hnb ⟨f, hf⟩ (List.mem_attach _ _) ht)
  | _ => intro _ _; rw [valShrFracSum.eq_def]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_release_clean_es {allowNested : Bool} {aid : AbsId} {Ω₀ Ω_mid : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω_mid) :
    ∀ ℓ v, .borrowMut ℓ v ∈ es → v.hasLoans = false ∧ v.hasBorrows = false := by
  intro ℓ v hm; induction hrel with
  | nil _ => cases hm
  | borrowShr _ _ ih => rcases List.mem_cons.mp hm with h | htl; cases h; exact ih htl
  | borrowMut _ hcl _ _ _ _ _ _ ih => rcases List.mem_cons.mp hm with h | htl; cases h; exact hcl; exact ih htl
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => rcases List.mem_cons.mp hm with h | htl; cases h; exact ih htl
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_fin_allLoans_sub {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs) (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) :
    ∀ ℓ ∈ (Ω_mid.removeParentAll aid).allLoans, ℓ ∈ Ω.allLoans := by
  intro ℓ hℓ
  have hℓ_mid : ℓ ∈ Ω_mid.allLoans := by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h | h | h | ⟨B, hB, hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · simp only [SymState.removeParentAll, List.mem_map] at hB; rcases hB with ⟨Bm, hBm, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨Bm, hBm, hc⟩))
  have hsub_rem : ∀ ℓ₀ ∈ (Ω.removeAbs aid).allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ h => by
    rw [mem_allLoans_iff_containsLoan] at h ⊢
    rcases h with a | a | a | ⟨B, hB, hc⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩))
  have hes_mem : ∀ e ∈ A.entries, ∀ ℓ₀, e.containsLoan ℓ₀ = true → ℓ₀ ∈ Ω.allLoans := fun e he ℓ₀ hce =>
    (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, he, hce⟩⟩)))
  exact dagEnd_allLoans_subset_release hrel hsub_rem hes_mem ℓ hℓ_mid
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_fin_allSyms_sub {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (_hA_mem : A ∈ Ω.abs) (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) :
    ∀ s ∈ (Ω_mid.removeParentAll aid).allSyms, s ∈ Ω.allSyms ∨ ∃ p ∈ outSyms, p.2.1 = s := by
  obtain ⟨_, _, han, hloc, _⟩ := ed_release_entries_rel hrel
  have habs_sub := ed_release_abs_entries_sub hrel
  intro s hs; rw [mem_allSyms_iff_containsSym] at hs
  rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
  · have hx0 : Ω.getLocal? x = some (.live v) := (hloc x (.live v)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
    exact Or.inl ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx0, hv⟩))
  · rcases han u v (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ, σ, ty, hos, rfl⟩
    · exact Or.inl ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩)))
    · simp [SymVal.containsSym] at hv
    · dsimp only [SymVal.mkSym] at hv; split at hv <;> simp only [SymVal.containsSym, beq_iff_eq] at hv <;> subst hv
      all_goals exact Or.inr ⟨(ℓ, _, ty), hos, rfl⟩
  · simp only [SymState.removeParentAll, List.mem_map] at hB; rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨B₀, hB₀, _, hsub⟩ := habs_sub Bm hBm; rw [RegionAbs.containsSym, List.any_eq_true] at hBc; rcases hBc with ⟨e, he, hce⟩
    rcases hsub e (by simpa [RegionAbs.removeParent] using he) with h_in | ⟨ℓ, σ, ty, _, hos, _, rfl⟩
    · exact Or.inl ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, List.any_eq_true.mpr ⟨e, h_in, hce⟩⟩)))
    · simp only [AbsProjEntry.containsSym, beq_iff_eq] at hce; exact Or.inr ⟨(ℓ, σ, ty), hos, hce.symm⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_abs_sums_eq_of_zip_filter (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Γ_symB : SymBValEnv)
    (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan) {B B₀ : RegionAbs} {fs' fs₀ : List AbsEntryFrac}
    (hlen' : B.entries.length = fs'.length) (hlen₀ : B₀.entries.length = fs₀.length)
    (hnon : (B.entries.zip fs').filter (fun (e, _) => !e.isActiveLoan) =
      (B₀.entries.zip fs₀).filter (fun (e, _) => !e.isActiveLoan))
    (hshr : (B.entries.zip fs').filter (fun (e, _) => e.isLoanShr) =
      (B₀.entries.zip fs₀).filter (fun (e, _) => e.isLoanShr)) :
    absEntriesShrFracSum ownsSnap L₀ B.entries fs' ℓ_v = absEntriesShrFracSum ownsSnap L₀ B₀.entries fs₀ ℓ_v ∧
    absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B.entries = absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B₀.entries ∧
    absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B.entries fs' ℓ_v = absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B₀.entries fs₀ ℓ_v ∧
    absEntriesResFracSum ownsSnap L₀ B.entries fs' ℓ_v = absEntriesResFracSum ownsSnap L₀ B₀.entries fs₀ ℓ_v := by
  have hsplit : ∀ (valOf : AbsProjEntry → AbsEntryFrac → Rat)
      (hact : ∀ e f, e.isActiveLoan = true → e.isLoanShr = false → valOf e f = 0)
      (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      ((es.zip fs).map fun p => valOf p.1 p.2).sum =
        (((es.zip fs).filter fun p => p.1.isLoanShr).map fun p => valOf p.1 p.2).sum +
        (((es.zip fs).filter fun p => !p.1.isActiveLoan).map fun p => valOf p.1 p.2).sum := by
    intro valOf hact es fs
    have hp := dag_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (es.zip fs)
    have hp2 := dag_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => !p.1.isActiveLoan)
      ((es.zip fs).filter fun p => !p.1.isLoanShr)
    have hf1 : ((es.zip fs).filter fun p => !p.1.isLoanShr).filter (fun p => !p.1.isActiveLoan) =
        (es.zip fs).filter fun p => !p.1.isActiveLoan := by
      rw [List.filter_filter]; exact List.filter_congr fun p _ => by cases p.1 <;> simp [AbsProjEntry.isLoanShr, AbsProjEntry.isActiveLoan]
    have hf2 : ((es.zip fs).filter fun p => !p.1.isLoanShr).filter (fun p => !(!p.1.isActiveLoan)) =
        (es.zip fs).filter fun p => p.1.isActiveLoan && !p.1.isLoanShr := by
      rw [List.filter_filter]; exact List.filter_congr fun p _ => by simp
    have hz : (((es.zip fs).filter fun p => p.1.isActiveLoan && !p.1.isLoanShr).map fun p => valOf p.1 p.2).sum = 0 := by
      refine os_rat_sum_eq_zero _ _ fun ⟨e, f⟩ hp => ?_
      have h := (List.mem_filter.mp hp).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact hact e f h.1 h.2
    rw [dag_perm_sum_eq _ hp, List.map_append, List.sum_append, dag_perm_sum_eq _ hp2, hf1, hf2, List.map_append, List.sum_append, hz, Rat.add_zero]
  have hpb : ∀ es : List AbsProjEntry, absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v es =
      absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v (es.filter fun e => !e.isActiveLoan) := by
    intro es; induction es with | nil => rfl | cons e es ih =>
      simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
      cases hact : e.isActiveLoan with
      | false => simp [ih]
      | true => cases e <;> simp [AbsProjEntry.isActiveLoan] at hact; all_goals simp [ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [absEntriesShrFracSum]
    rw [hsplit (absEntryFracVal ownsSnap L₀ ℓ_v) (fun e f ha hns => by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl),
        hsplit (absEntryFracVal ownsSnap L₀ ℓ_v) (fun e f ha hns => by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl),
        hshr, hnon]
  · rw [hpb B.entries, hpb B₀.entries, ← dag_map_fst_zip_filter _ B.entries fs' hlen', ← dag_map_fst_zip_filter _ B₀.entries fs₀ hlen₀, hnon]
  · dsimp only [absEntriesSymBShrFracSum]
    rw [hsplit (absEntrySymBShrFracVal ownsSnap Γ_symB L₀ ℓ_v) (fun e f ha hns => by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl),
        hsplit (absEntrySymBShrFracVal ownsSnap Γ_symB L₀ ℓ_v) (fun e f ha hns => by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl),
        hshr, hnon]
  · dsimp only [absEntriesResFracSum]
    rw [hsplit (absEntryResFracVal ownsSnap L₀ ℓ_v) (fun e f ha hns => by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl),
        hsplit (absEntryResFracVal ownsSnap L₀ ℓ_v) (fun e f ha hns => by cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl),
        hshr, hnon]
theorem dag_absEntries_sums_A_dag (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.isActiveLoan = false) →
      (∀ ℓ v, .borrowMut ℓ v ∈ es → v.hasLoans = false ∧ v.hasBorrows = false) →
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
        ⌜∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan),
          absEntriesSymBShrFracSum owns₀ Γ_symB L₀ es fs ℓ_v = 0 ∧
          absEntriesResFracSum owns₀ L₀ es fs ℓ_v = 0 ∧
          absEntriesShrFracSum owns₀ L₀ es fs ℓ_v =
            ((es.zip fs).map fun p => match p.1, p.2 with
              | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_v then q.val else 0
              | _, _ => 0).sum⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt es fs
  | [], _, _, _ => by
    iintro H; isplitr; { ipureintro; intro _ _ _; simp [absEntriesSymBShrFracSum, absEntriesResFracSum, absEntriesShrFracSum] }
    iexact H
  | e :: es, [], _, _ => by
    iintro H; icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (e :: es) [] $$ H with %hl; simp at hl
  | e :: es, f :: fs, hnl, hcl => by
    iintro H; icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1 $$ H with ⟨Hhd, Htl⟩
    icases dag_absEntries_sums_A_dag env L Γ Γ_symB S γt es fs (fun z hz => hnl z (.tail _ hz)) (fun ℓ v h => hcl ℓ v (.tail _ h)) $$ Htl with ⟨%htl, Htl'⟩
    have hhd_pure : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
        ⌜∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan),
          absEntrySymBShrFracVal owns₀ Γ_symB L₀ ℓ_v e f = 0 ∧
          absEntryResFracVal owns₀ L₀ ℓ_v e f = 0 ∧
          absEntryFracVal owns₀ L₀ ℓ_v e f = (match e, f with | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_v then q.val else 0 | _, _ => 0)⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt e f := by
      cases e with
      | loanShr _ _ => exact absurd (hnl _ (.head _)) (by simp [AbsProjEntry.isActiveLoan])
      | borrowShr ℓ ty =>
        cases f with
        | shr _ | parked =>
          iintro Hx; isplitr; { ipureintro; intro _ _ _; exact ⟨rfl, rfl, rfl⟩ }
          iexact Hx
        | none | sub _ =>
          unfold InterpAbsEntryF; dsimp only
          cases S.get? (L ℓ) <;> (iintro %hf; exact False.elim hf)
      | borrowMut ℓ v =>
        obtain ⟨hn_l, hn_b⟩ := hcl ℓ v (.head _)
        iintro Hx; isplitr
        · ipureintro; intro owns₀ L₀ ℓ_v
          cases f with
          | none | parked | shr _ => cases v <;> exact ⟨rfl, rfl, rfl⟩
          | sub F_in =>
            cases v with
            | ignored _ => exact ⟨rfl, rfl, rfl⟩
            | _ => exact ⟨ed_valSymBShrFracSum_zero_of_hasBorrows_false owns₀ Γ_symB L₀ ℓ_v _ hn_b,
                dag_valResFracSum_eq_zero_of_noLoans owns₀ L₀ ℓ_v F_in _ hn_l hn_b,
                dag_valShrFracSum_eq_zero_of_noBorrows_noLoans owns₀ L₀ ℓ_v F_in _ hn_l hn_b⟩
        · iexact Hx
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        iintro Hx; isplitr; { ipureintro; intro _ _ _; cases f <;> exact ⟨rfl, rfl, rfl⟩ }
        iexact Hx
    icases hhd_pure $$ Hhd with ⟨%hhd, Hhd'⟩
    isplitr
    · ipureintro; intro owns₀ L₀ ℓ_v; obtain ⟨a1, a2, a3⟩ := hhd owns₀ L₀ ℓ_v; obtain ⟨b1, b2, b3⟩ := htl owns₀ L₀ ℓ_v
      rw [absEntriesSymBShrFracSum_cons, absEntriesResFracSum_cons, absEntriesShrFracSum_cons, a1, a2, a3, b1, b2, b3]
      simp only [Rat.zero_add, List.zip_cons_cons, List.map_cons, List.sum_cons]; cases e <;> cases f <;> exact ⟨trivial, trivial, rfl⟩
    · iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).2; iframe Hhd' Htl'
theorem dag_interpAbsEntriesF_to_ownAbsShrEntryEager_nil
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs := by
  have hp := dag_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (A.entries.zip fs)
  unfold InterpAbsEntriesF OwnAbsShrEntryEager; iintro ⟨%hl, Hz⟩
  ihave Hz' := (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1 $$ Hz
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hz' with ⟨H1, H2⟩
  isplitr; { ipureintro; exact hl }
  iframe H1 H2
private theorem dag_fAbsFree'_spec {Ω_rem Ω' : SymState} {F_abs F_abs_free_u F_abs' : AbsId → List AbsEntryFrac}
    (hnd_rem : (Ω_rem.abs.map RegionAbs.id).Nodup) (hnd' : (Ω'.abs.map RegionAbs.id).Nodup)
    (hlen_rem_fa : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs B₀.id).length)
    (hlen_rem_u : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs_free_u B₀.id).length)
    (hlen' : ∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none)
    (hact_eq_u : ∀ B₀ ∈ Ω_rem.abs, ∀ (idx : Nat) (e : AbsProjEntry), B₀.entries[idx]? = some e → e.isActiveLoan = true →
      (F_abs_free_u B₀.id)[idx]? = (F_abs B₀.id)[idx]?)
    (hshr_eq_u : ∀ B₀ ∈ Ω_rem.abs,
      (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) :
    let F_abs_free' := dagFAbsFree' Ω_rem Ω' F_abs' F_abs_free_u
    ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (F_abs_free' B.id).length = B.entries.length ∧
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => !e.isActiveLoan) ∧
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => e.isLoanShr) ∧
      (∀ p ∈ B.entries.zip (F_abs_free' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs_free_u B₀.id) ∨ p.2 = .none) := by
  intro F_abs_free' B hB B₀ hB₀ hid
  have hfn_na : (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => !e.isActiveLoan) = (fun p => !p.1.isActiveLoan) :=
    funext fun ⟨_, _⟩ => rfl
  have hfn_ls : (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => e.isLoanShr) = (fun p => p.1.isLoanShr) :=
    funext fun ⟨_, _⟩ => rfl
  have hf₀ : Ω_rem.findAbs? B.id = some B₀ := hid ▸ dag_findAbs?_of_mem_nodup hnd_rem hB₀
  have hf' : Ω'.findAbs? B.id = some B := dag_findAbs?_of_mem_nodup hnd' hB
  have hnon_es : B.entries.filter (fun e => !e.isActiveLoan) = B₀.entries.filter (fun e => !e.isActiveLoan) := by
    have h1 := congrArg (List.map Prod.fst) (hzip_non B hB B₀ hB₀ hid)
    rw [hfn_na] at h1
    rwa [dag_map_fst_zip_filter (fun e => !e.isActiveLoan) B.entries (F_abs' B.id) (hlen' B hB),
         dag_map_fst_zip_filter (fun e => !e.isActiveLoan) B₀.entries (F_abs B₀.id) (hlen_rem_fa B₀ hB₀)] at h1
  have hlen_gs : (B.entries.filter fun e => !e.isActiveLoan).length =
      (((B₀.entries.zip (F_abs_free_u B₀.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd).length := by
    rw [hnon_es, List.length_map, ← dag_map_fst_zip_filter (fun e => !e.isActiveLoan) B₀.entries (F_abs_free_u B₀.id) (hlen_rem_u B₀ hB₀), List.length_map]
  obtain ⟨h1, h2, h3, h4⟩ := dag_mergeNonActFracs_spec B.entries (F_abs' B.id)
    (((B₀.entries.zip (F_abs_free_u B₀.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd) (hlen' B hB) hlen_gs
  have hff_eq : F_abs_free' B.id = dagMergeNonActFracs B.entries (F_abs' B.id)
      (((B₀.entries.zip (F_abs_free_u B₀.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd) := by
    dsimp only [F_abs_free', dagFAbsFree']; rw [hf₀, hf', hid]
  rw [hff_eq]; refine ⟨h1, ?_, ?_, fun p hp hpa => ?_⟩
  · rw [hfn_na, h2, hnon_es, ← dag_zip_filter_nonAct_eq (hlen_rem_u B₀ hB₀)]
  · rw [hfn_ls, h3, ← hfn_ls, hzip_shr B hB B₀ hB₀ hid, ← hshr_eq_u B₀ hB₀]
  · rcases hzip_act B hB B₀ hB₀ hid p (h4 p hp hpa) hpa with hp₀ | hpn
    · exact Or.inl (dag_mem_zip_active_eq B₀.entries (F_abs B₀.id) (F_abs_free_u B₀.id)
        (hlen_rem_fa B₀ hB₀) (hlen_rem_u B₀ hB₀) (hact_eq_u B₀ hB₀) p hp₀ hpa)
    · exact Or.inr hpn
private theorem dag_endAbs_rem_shrDagEager_step
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs F_abs_free_u F_abs' : AbsId → List AbsEntryFrac}
    {Ω_rem Ω' : SymState}
    (hnd_rem : (Ω_rem.abs.map RegionAbs.id).Nodup) (hnd' : (Ω'.abs.map RegionAbs.id).Nodup)
    (hid_map : Ω'.abs.map RegionAbs.id = Ω_rem.abs.map RegionAbs.id)
    (hlen_rem_fa : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs B₀.id).length)
    (hlen_rem_u : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs_free_u B₀.id).length)
    (hlen' : ∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none)
    (hact_eq_u : ∀ B₀ ∈ Ω_rem.abs, ∀ (idx : Nat) (e : AbsProjEntry), B₀.entries[idx]? = some e → e.isActiveLoan = true →
      (F_abs_free_u B₀.id)[idx]? = (F_abs B₀.id)[idx]?)
    (hshr_eq_u : ∀ B₀ ∈ Ω_rem.abs,
      (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) :
    let F_abs_free' := dagFAbsFree' Ω_rem Ω' F_abs' F_abs_free_u
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs_free_u Ω_rem ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs_free' Ω' := by
  have hspec := dag_fAbsFree'_spec hnd_rem hnd' hlen_rem_fa hlen_rem_u hlen' hzip_non hzip_shr hzip_act hact_eq_u hshr_eq_u
  refine dag_interpAbsShrDagEager_endAbs_step hid_map hlen_rem_u
    (fun B hB => by
      have hm : B.id ∈ Ω_rem.abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
      rcases List.mem_map.mp hm with ⟨B₀, hB₀, hid⟩
      exact (hspec B hB B₀ hB₀ hid.symm).1.symm)
    (fun B hB B₀ hB₀ hid => (hspec B hB B₀ hB₀ hid).2.1) (fun B hB B₀ hB₀ hid => (hspec B hB B₀ hB₀ hid).2.2.1)
    (fun B hB B₀ hB₀ hid => (hspec B hB B₀ hB₀ hid).2.2.2)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_findNthNonActIdx_complete :
    ∀ (es : List AbsProjEntry) (k : Nat) (e : AbsProjEntry),
      (es.filter fun x => !x.isActiveLoan)[k]? = some e →
      ∃ idx, dagFindNthNonActIdx es k = some idx ∧ es[idx]? = some e ∧ (!e.isActiveLoan) = true
  | [], _, _, h => by simp at h
  | e₀ :: es, k, e, h => by
    by_cases hna0 : (!e₀.isActiveLoan) = true
    · simp only [List.filter_cons, hna0, ↓reduceIte] at h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
        exact ⟨0, by simp [dagFindNthNonActIdx, hna0], rfl, hna0⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨idx, h1, h2, h3⟩ := dag_findNthNonActIdx_complete es k' e h
        exact ⟨idx + 1, by simp [dagFindNthNonActIdx, hna0, h1], by simpa using h2, h3⟩
    · have hnaf : (!e₀.isActiveLoan) = false := Bool.eq_false_iff.mpr hna0
      simp only [List.filter_cons, hnaf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨idx, h1, h2, h3⟩ := dag_findNthNonActIdx_complete es k e h
      exact ⟨idx + 1, by simp [dagFindNthNonActIdx, hnaf, h1], by simpa using h2, h3⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_absEntries_mem_zip_iff {es : List AbsProjEntry} {fs : List AbsEntryFrac}
    (hl : es.length = fs.length) (i : Nat) (e : AbsProjEntry) (f : AbsEntryFrac) :
    (es.zip fs)[i]? = some (e, f) ↔ es[i]? = some e ∧ fs[i]? = some f := by
  induction es generalizing fs i with
  | nil => cases fs with | nil => simp | cons _ _ => simp at hl
  | cons _ es ih => cases fs with | nil => simp at hl | cons _ fs =>
    simp only [List.length_cons, Nat.succ.injEq] at hl
    cases i with | zero => simp [Prod.ext_iff] | succ i' =>
      simp only [List.zip_cons_cons, List.getElem?_cons_succ]; exact ih hl i'
private def dagMapIdxForAbs (Ω_rem : SymState) (B : RegionAbs) (i₀ : Nat) : Nat :=
  match Ω_rem.findAbs? B.id with
  | some B₀ => (dagFindNthNonActIdx B.entries (dagNonActRank B₀.entries i₀)).getD i₀
  | none => i₀
def dagRemapBagList {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω_rem : SymState) : List RegionAbs → CallShrWandsBag T GF Eff pc S L γt → CallShrWandsBag T GF Eff pc S L γt
  | [], bag => bag
  | B :: Bs, bag => dagRemapBagList Ω_rem Bs (bag.remapAbsEntries B.id (dagMapIdxForAbs Ω_rem B))
private theorem dag_remapBagList_props {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω_rem : SymState) :
    ∀ (Bs : List RegionAbs), (Bs.map RegionAbs.id).Nodup →
    ∀ (bag : CallShrWandsBag T GF Eff pc S L γt),
      let bag' := dagRemapBagList Ω_rem Bs bag
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      bag'.subpins = bag.subpins ∧ bag'.relays = bag.relays ∧ bag'.addrPins = bag.addrPins ∧
      (∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r) ∧
      (∀ w ∈ bag'.wands, ∃ w₀ ∈ bag.wands, w.ownerAid = w₀.ownerAid ∧
        w.retLoans = w₀.retLoans ∧ w.retCollected = w₀.retCollected ∧
        w.parkedIn = w₀.parkedIn.map fun p =>
          if !p.isCancelled && (Bs.any fun B => B.id == p.aid) then
            match Bs.find? (fun B => B.id == p.aid) with
            | some B => { p with idx := dagMapIdxForAbs Ω_rem B p.idx }
            | none => p
          else p) := by
  intro Bs hnd; induction Bs with
  | nil =>
    intro bag
    exact ⟨.rfl, rfl, rfl, rfl, fun _ => rfl, fun w hw => ⟨w, hw, rfl, rfl, rfl, by simp⟩⟩
  | cons B Bs ih =>
    intro bag; rw [List.map_cons, List.nodup_cons] at hnd
    let bag₁ := bag.remapAbsEntries B.id (dagMapIdxForAbs Ω_rem B)
    obtain ⟨hinv, hsp, hrel, hadd, hcanc, hw_rev⟩ := ih hnd.2 bag₁
    have hmap_p : ∀ p : CallParkedBorrow,
        (if !p.isCancelled && ((B :: Bs).any fun X => X.id == p.aid) then
           match (B :: Bs).find? (fun X => X.id == p.aid) with
           | some X => { p with idx := dagMapIdxForAbs Ω_rem X p.idx }
           | none => p
         else p) =
        let p₁ := if !p.isCancelled && (p.aid == B.id) then { p with idx := dagMapIdxForAbs Ω_rem B p.idx } else p
        if !p₁.isCancelled && (Bs.any fun X => X.id == p₁.aid) then
          match Bs.find? (fun X => X.id == p₁.aid) with
          | some X => { p₁ with idx := dagMapIdxForAbs Ω_rem X p₁.idx }
          | none => p₁
        else p₁ := fun p => by
      by_cases hnc : p.isCancelled = true
      · simp [hnc]
      · have hcf : p.isCancelled = false := Bool.eq_false_iff.mpr hnc
        simp only [hcf, Bool.not_false, Bool.true_and, List.any_cons, List.find?_cons]
        by_cases hb : p.aid = B.id
        · have hb1 : (B.id == p.aid) = true := beq_iff_eq.mpr hb.symm
          have hb2 : (p.aid == B.id) = true := beq_iff_eq.mpr hb
          have hnin : (Bs.any fun X => X.id == p.aid) = false := List.any_eq_false.mpr fun X hX he =>
            hnd.1 (hb ▸ (beq_iff_eq.mp he) ▸ List.mem_map_of_mem hX)
          simp [hb1, hb2, hnin]
        · have hb1 : (B.id == p.aid) = false := beq_false_of_ne (Ne.symm hb)
          have hb2 : (p.aid == B.id) = false := beq_false_of_ne hb
          simp only [hb1, hb2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          by_cases hany : (Bs.any fun X => X.id == p.aid) = true
          · cases Bs.find? (fun X => X.id == p.aid) <;> simp [hcf, hany]
          · simp [hcf, Bool.eq_false_iff.mpr hany]
    refine ⟨(bag.remapAbsEntries_inv B.id (dagMapIdxForAbs Ω_rem B)).2.trans hinv,
      hsp, hrel, hadd, fun ℓ => (hcanc ℓ).trans (bag.remapAbsEntries_cancelledFracSym B.id _ ℓ), fun w hwm => ?_⟩
    obtain ⟨w₁, hw₁, ho1, hr1, hc1, hp1⟩ := hw_rev w hwm
    simp only [bag₁, CallShrWandsBag.remapAbsEntries, List.mem_map] at hw₁
    rcases hw₁ with ⟨w₀, hw₀, rfl⟩
    refine ⟨w₀, hw₀, ho1, hr1, hc1, ?_⟩
    rw [hp1, List.map_map]; apply List.map_congr_left; intro p _; exact (hmap_p p).symm
private theorem dag_forall₂_map_right_aux {α : Type _} (R : α → α → Prop) (f : α → α)
    (hf : ∀ x, R x (f x)) : ∀ xs : List α, List.Forall₂ R xs (xs.map f)
  | [] => .nil | x :: xs => .cons (hf x) (dag_forall₂_map_right_aux R f hf xs)
private theorem dag_remapBagList_forall₂ {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω_rem : SymState) :
    ∀ (Bs : List RegionAbs) (bag : CallShrWandsBag T GF Eff pc S L γt),
      List.Forall₂ (fun w w' =>
        w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
          (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)))
        bag.wands (dagRemapBagList Ω_rem Bs bag).wands
  | [], bag => by
    simpa only [List.map_id, dagRemapBagList] using dag_forall₂_map_right_aux _ id (fun _ => ⟨rfl, rfl, rfl, rfl⟩) bag.wands
  | B :: Bs, bag => by
    let bag₁ := bag.remapAbsEntries B.id (dagMapIdxForAbs Ω_rem B)
    have h1 : List.Forall₂ (fun w w' => w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) = (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in))) bag.wands bag₁.wands :=
      dag_forall₂_map_right_aux _ _ (fun w => ⟨rfl, rfl, rfl, by
        simp only [List.map_map]; exact List.map_congr_left fun p _ => by dsimp only [Function.comp_def]; split <;> rfl⟩) bag.wands
    exact List.Forall₂.trans (fun h12 h23 => ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1, h23.2.2.2.trans h12.2.2.2⟩)
      h1 (dag_remapBagList_forall₂ Ω_rem Bs bag₁)
private theorem dag_wandListWf_endAbs
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)) :
    ∀ {ws ws' : List (CallShrRegionWand T GF Eff pc S L γt)},
      CallShrWandsBag.WandListWf Ω ws relays →
      (∀ w ∈ ws, w.ownerAid ≠ aid) →
      List.Forall₂ (fun w w' =>
        w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
          (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in))) ws ws' →
      CallShrWandsBag.WandListWf (Ω_mid.removeParentAll aid) ws' relays
  | [], [], _, _, .nil => trivial
  | w :: ws, w' :: ws', hwf, hne, .cons ⟨ho, hr, hc, hpk⟩ htl => by
    have hfwd := (ed_release_entries_rel hrel).2.1
    have hmem_fwd : ∀ {p : CallParkedBorrow}, p ∈ w'.parkedIn →
        ∃ p₀ ∈ w.parkedIn, p.isCancelled = p₀.isCancelled ∧ p.aid = p₀.aid ∧ p.ℓ_in = p₀.ℓ_in := by
      intro p hp
      have hm := List.mem_map_of_mem (f := fun p : CallParkedBorrow => (p.isCancelled, p.aid, p.ℓ_in)) hp
      rw [hpk, List.mem_map] at hm; rcases hm with ⟨p₀, hp₀, heq⟩
      exact ⟨p₀, hp₀, congrArg Prod.fst heq.symm, congrArg (fun x => x.2.1) heq.symm, congrArg (fun x => x.2.2) heq.symm⟩
    have htl_mem : ∀ u' ∈ ws', ∃ u ∈ ws, u'.ownerAid = u.ownerAid ∧ u'.retLoans = u.retLoans ∧ u'.retCollected = u.retCollected ∧
        (u'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) = (u.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) := by
      have aux : ∀ {xs ys : List (CallShrRegionWand T GF Eff pc S L γt)},
          List.Forall₂ (fun w w' => w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
            (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) = (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in))) xs ys →
          ∀ y ∈ ys, ∃ x ∈ xs, y.ownerAid = x.ownerAid ∧ y.retLoans = x.retLoans ∧ y.retCollected = x.retCollected ∧
            (y.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) = (x.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) := by
        intro xs ys hfa; induction hfa with
        | nil => intro _ h; cases h
        | cons rh _ ih =>
          intro y hy; rcases List.mem_cons.mp hy with rfl | htl
          · exact ⟨_, .head _, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2⟩
          · obtain ⟨x, hx, h⟩ := ih y htl; exact ⟨x, .tail _ hx, h⟩
      exact aux htl
    refine ⟨hr ▸ hwf.1,
      (fun p hp u' hu' q hq => let ⟨u, hu, _, hur, _, _⟩ := htl_mem u' hu'; hwf.2.1 p (hr ▸ hp) u hu q (hur ▸ hq)),
      (fun p hp => ⟨fun q hq => let ⟨q₀, hq₀, _, _, hℓ⟩ := hmem_fwd hq; hℓ ▸ (hwf.2.2.1 p (hr ▸ hp)).1 q₀ hq₀,
        fun u' hu' q hq => by
          obtain ⟨u, hu, _, _, _, hupk⟩ := htl_mem u' hu'
          have hm := List.mem_map_of_mem (f := fun q : CallParkedBorrow => (q.isCancelled, q.aid, q.ℓ_in)) hq
          rw [hupk, List.mem_map] at hm; rcases hm with ⟨q₀, hq₀, heq⟩
          have hq_eq : q.ℓ_in = q₀.ℓ_in := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
          rw [hq_eq]; exact (hwf.2.2.1 p (hr ▸ hp)).2 u hu q₀ hq₀⟩),
      (fun p hp hnc => let ⟨p₀, hp₀, hc0, ha0, _⟩ := hmem_fwd hp; ha0 ▸ ho ▸ hwf.2.2.2.1 p₀ hp₀ (hc0 ▸ hnc)),
      (fun q hq hqc => ?_), hc ▸ hwf.2.2.2.2.2.1, hr ▸ hc ▸ hwf.2.2.2.2.2.2.1,
      (fun p hp hnc => ?_), dag_wandListWf_endAbs hrel relays hwf.2.2.2.2.2.2.2.2 (fun u hu => hne u (.tail _ hu)) htl⟩
    · obtain ⟨q₀, hq₀, hc0, _, hℓ⟩ := hmem_fwd hq
      obtain ⟨hsrc, hown⟩ := hwf.2.2.2.2.1 q₀ hq₀ (hc0 ▸ hqc)
      refine ⟨hsrc.elim (fun ⟨B₀, hB₀, hid0, sn, hsn⟩ => ?_) (fun ⟨r, hr_r, h1⟩ => Or.inr ⟨r, hr_r, hℓ ▸ h1⟩),
        fun u' hu' pr hpr hnc heq => ?_⟩
      · left; have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr (hid0 ▸ hne w (.head _))⟩
        obtain ⟨Bm, hBm, hidm, _, _, _, _, _, hls, _⟩ := hfwd B₀ hB₀_rem
        exact ⟨Bm.removeParent aid, List.mem_map_of_mem hBm, hidm.trans (hid0.trans ho.symm), sn, hls q.ℓ_in sn (hℓ ▸ hsn)⟩
      · obtain ⟨u, hu, huo, hur, huc, _⟩ := htl_mem u' hu'
        exact huo.trans ((hown u hu pr (hur ▸ hpr) (huc ▸ hnc) (heq.trans hℓ)).trans ho.symm)
    · rcases hwf.2.2.2.2.2.2.2.1 p (hr ▸ hp) (hc ▸ hnc) with ⟨B₀, hB₀, hid0, sn, hsn⟩ | hrel_r
      · left; have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr (hid0 ▸ hne w (.head _))⟩
        obtain ⟨Bm, hBm, hidm, _, _, _, _, _, hls, _⟩ := hfwd B₀ hB₀_rem
        exact ⟨Bm.removeParent aid, List.mem_map_of_mem hBm, hidm.trans (hid0.trans ho.symm), sn, hls p.1 sn hsn⟩
      · right; exact hrel_r
theorem dag_freeFracs_and_bag_pres
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    {F_abs F_abs' F_abs_free_u : AbsId → List AbsEntryFrac} {Γ_symB_pin : SymBValEnv} {snaps : List SymVal} {complSyms : List SymId}
    (bag_u : CallShrWandsBag T GF Eff pc S L γt)
    (hwf_Ω : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hid_map : (Ω_mid.removeParentAll aid).abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hF_len : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true → p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none)
    (hno_aid : ∀ w ∈ bag_u.wands, w.ownerAid ≠ aid)
    (hno_park_aid : ∀ w ∈ bag_u.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid ≠ aid)
    (hcoh_u : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free_u bag_u)
    (hpin_all : AllShrRefLoansPinned (Ω_mid.removeParentAll aid) Γ_symB_pin S L snaps complSyms) :
    let Ω' := Ω_mid.removeParentAll aid
    let F_abs_free' := dagFAbsFree' (Ω.removeAbs aid) Ω' F_abs' F_abs_free_u
    let bag_fin := dagRemapBagList (Ω.removeAbs aid) Ω'.abs bag_u
    InterpAbsShrDagEager env L Γ Γ_symB S γt (fun _ => []) F_abs_free_u (Ω.removeAbs aid) -∗
    bag_u.inv -∗
    ⌜bag_fin.subpins = bag_u.subpins ∧ bag_fin.relays = bag_u.relays ∧ bag_fin.addrPins = bag_u.addrPins ∧
      (∀ ℓ_r, bag_fin.cancelledFracSym ℓ_r = bag_u.cancelledFracSym ℓ_r) ∧
      (∀ w ∈ bag_fin.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) ∧
      (∀ w ∈ bag_fin.wands, ∃ w₀ ∈ bag_u.wands, w.retCollected = w₀.retCollected) ∧
      CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag_fin⌝ ∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt (fun _ => []) F_abs_free' Ω' ∗
    bag_fin.inv := by
  let Ω' := Ω_mid.removeParentAll aid
  let F_abs_free' := dagFAbsFree' (Ω.removeAbs aid) Ω' F_abs' F_abs_free_u
  let bag_fin := dagRemapBagList (Ω.removeAbs aid) Ω'.abs bag_u
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf_Ω.allUniqueAbs)).2
  have hnd_Ω' : (Ω'.abs.map RegionAbs.id).Nodup := hid_map ▸ hnd_rem
  have hmatch_rem : ∀ B ∈ Ω'.abs, ∃ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id := fun B hB => by
    have hm : B.id ∈ (Ω.removeAbs aid).abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm; rcases hm with ⟨B₀, hB₀, hid⟩; exact ⟨B₀, hB₀, hid.symm⟩
  obtain ⟨hpk_in, ⟨hnd_rel, hrel_prop⟩, hloop_u, hwl_u⟩ := hcoh_u
  have hact_eq_u : ∀ B₀ ∈ (Ω.removeAbs aid).abs, ∀ (idx : Nat) (e : AbsProjEntry), B₀.entries[idx]? = some e → e.isActiveLoan = true →
      (F_abs_free_u B₀.id)[idx]? = (F_abs B₀.id)[idx]? := fun B₀ hB₀ idx e he ha => by
    have h0 := (hloop_u B₀ (List.mem_filter.mp hB₀).1).2.2.2 idx e he
    cases e with | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at ha | _ => exact h0
  have hshr_eq_u : ∀ B₀ ∈ (Ω.removeAbs aid).abs,
      (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr) := fun B₀ hB₀ => by
    obtain ⟨_, hF₀, hFu₀, hBl⟩ := hloop_u B₀ (List.mem_filter.mp hB₀).1
    have hfn_ls : (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => e.isLoanShr) = (fun p => p.1.isLoanShr) :=
      funext fun ⟨_, _⟩ => rfl
    rw [hfn_ls]
    suffices aux : ∀ (es : List AbsProjEntry) (a b : List AbsEntryFrac), es.length = a.length → es.length = b.length →
        (∀ (i : Nat) (e : AbsProjEntry), es[i]? = some e → e.isLoanShr = true → a[i]? = b[i]?) →
        (es.zip a).filter (fun p => p.1.isLoanShr) = (es.zip b).filter (fun p => p.1.isLoanShr) from
      aux B₀.entries (F_abs_free_u B₀.id) (F_abs B₀.id) hFu₀.symm hF₀.symm fun i e he hls => by
        have h0 := hBl i e he; cases e with | borrowShr _ _ => simp [AbsProjEntry.isLoanShr] at hls | _ => exact h0
    intro es; induction es with
    | nil => intro a b ha hb _; cases a <;> cases b <;> simp at ha hb ⊢
    | cons e es ih =>
      intro a b ha hb he; cases a with | nil => simp at ha | cons x xs => cases b with | nil => simp at hb | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        have ih' := ih xs ys ha hb fun i e' h1 h2 => he (i + 1) e' (by simpa using h1) h2
        simp only [List.zip_cons_cons, List.filter_cons]
        by_cases hls : e.isLoanShr = true
        · have hxy := he 0 e rfl hls; simp only [List.getElem?_cons_zero, Option.some.injEq] at hxy; subst hxy; simp [hls, ih']
        · simp [hls, ih']
  have hB_aux := dag_fAbsFree'_spec hnd_rem hnd_Ω'
    (fun B₀ hB₀ => (hloop_u B₀ (List.mem_filter.mp hB₀).1).2.1.symm)
    (fun B₀ hB₀ => (hloop_u B₀ (List.mem_filter.mp hB₀).1).2.2.1.symm)
    hF_len hzip_non hzip_shr hzip_act hact_eq_u hshr_eq_u
  obtain ⟨hinv_rb, hsp_rb, hrel_rb, hadd_rb, hcanc_rb, hw_rev_rb⟩ :=
    dag_remapBagList_props (Ω.removeAbs aid) Ω'.abs hnd_Ω' bag_u
  have hzip_non' : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun p => !p.1.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun p => !p.1.isActiveLoan) :=
    fun B hB B₀ hB₀ hid => by
      simpa only [show (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => !e.isActiveLoan) =
        (fun p => !p.1.isActiveLoan) from funext fun ⟨_, _⟩ => rfl] using hzip_non B hB B₀ hB₀ hid
  have hwl' := dag_wandListWf_endAbs hrel bag_u.relays hwl_u hno_aid (dag_remapBagList_forall₂ (Ω.removeAbs aid) Ω'.abs bag_u)
  have hidx_bij : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ (i₀ : Nat) (e₀ : AbsProjEntry), B₀.entries[i₀]? = some e₀ → (!e₀.isActiveLoan) = true →
        let i := dagMapIdxForAbs (Ω.removeAbs aid) B i₀
        B.entries[i]? = some e₀ ∧ (F_abs' B.id)[i]? = (F_abs B₀.id)[i₀]? ∧
        (F_abs_free' B.id)[i]? = (F_abs_free_u B₀.id)[i₀]? ∧
        (∀ i₀' e₀', B₀.entries[i₀']? = some e₀' → (!e₀'.isActiveLoan) = true →
          dagMapIdxForAbs (Ω.removeAbs aid) B i₀' = i → i₀' = i₀) := by
    intro B hB B₀ hB₀ hid i₀ e₀ hget₀ hna₀
    obtain ⟨_, hF₀, hFu₀, _⟩ := hloop_u B₀ (List.mem_filter.mp hB₀).1
    have hFB := hF_len B hB; have ⟨hFu', hnon_free, _, _⟩ := hB_aux B hB B₀ hB₀ hid
    have hnon_free' : (B.entries.zip (F_abs_free' B.id)).filter (fun p => !p.1.isActiveLoan) =
        (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan) := by
      simpa only [show (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => !e.isActiveLoan) =
        (fun p => !p.1.isActiveLoan) from funext fun ⟨_, _⟩ => rfl] using hnon_free
    have hfind_rem := dag_findAbs?_of_mem_nodup hnd_rem hB₀
    have ⟨hc_k, hr_i0, _⟩ := dag_nonActRank_lookup B₀.entries (F_abs B₀.id) i₀ e₀ hF₀.symm hget₀ hna₀
    have hc_k' : (B.entries.filter fun x => !x.isActiveLoan)[dagNonActRank B₀.entries i₀]? = some e₀ := by
      have hm := congrArg (List.map Prod.fst) (hzip_non' B hB B₀ hB₀ hid)
      rw [dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hFB,
          dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hF₀.symm] at hm; rwa [hm]
    obtain ⟨i, hfind_i, _, _⟩ := dag_findNthNonActIdx_complete B.entries (dagNonActRank B₀.entries i₀) e₀ hc_k'
    have hmap_eq : dagMapIdxForAbs (Ω.removeAbs aid) B i₀ = i := by
      unfold dagMapIdxForAbs SymState.findAbs?; rw [hid, hfind_rem]; simp [hfind_i]
    obtain ⟨e_i, he_i, _, hrk_i, hf_i, hf_fs⟩ := dag_findNthNonActIdx_spec B.entries (F_abs' B.id) (dagNonActRank B₀.entries i₀) i hFB hfind_i
    rw [hf_i] at hc_k'; cases hc_k'
    have hzip_f_eq : (((B.entries.zip (F_abs' B.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd)[dagNonActRank B₀.entries i₀]? =
        (((B₀.entries.zip (F_abs B₀.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd)[dagNonActRank B₀.entries i₀]? := by
      rw [hzip_non' B hB B₀ hB₀ hid]
    have hF_eq : (F_abs' B.id)[i]? = (F_abs B₀.id)[i₀]? := by rw [← hf_fs, hzip_f_eq, hr_i0]
    have ⟨_, _, _, _, _, hf_free⟩ := dag_findNthNonActIdx_spec B.entries (F_abs_free' B.id) (dagNonActRank B₀.entries i₀) i hFu'.symm hfind_i
    have hzip_ff_eq : (((B.entries.zip (F_abs_free' B.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd)[dagNonActRank B₀.entries i₀]? =
        (((B₀.entries.zip (F_abs_free_u B₀.id)).filter fun p => !p.1.isActiveLoan).map Prod.snd)[dagNonActRank B₀.entries i₀]? := by
      rw [hnon_free']
    have ⟨_, hc_ku, _⟩ := dag_nonActRank_lookup B₀.entries (F_abs_free_u B₀.id) i₀ e₀ hFu₀.symm hget₀ hna₀
    have hFu_eq : (F_abs_free' B.id)[i]? = (F_abs_free_u B₀.id)[i₀]? := by rw [← hf_free, hzip_ff_eq, hc_ku]
    refine ⟨hmap_eq ▸ he_i, hmap_eq ▸ hF_eq, hmap_eq ▸ hFu_eq, fun i₀' e₀' hg₀' hna₀' heq_m => ?_⟩
    have hc_k'' : (B.entries.filter fun x => !x.isActiveLoan)[dagNonActRank B₀.entries i₀']? = some e₀' := by
      have hm := congrArg (List.map Prod.fst) (hzip_non' B hB B₀ hB₀ hid)
      rw [dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hFB,
          dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hF₀.symm] at hm
      rw [hm]; exact (dag_nonActRank_lookup B₀.entries (F_abs B₀.id) i₀' e₀' hF₀.symm hg₀' hna₀').1
    obtain ⟨i', hfind_i', _, _⟩ := dag_findNthNonActIdx_complete B.entries (dagNonActRank B₀.entries i₀') e₀' hc_k''
    have hmap_eq' : dagMapIdxForAbs (Ω.removeAbs aid) B i₀' = i' := by
      unfold dagMapIdxForAbs SymState.findAbs?; rw [hid, hfind_rem]; simp [hfind_i']
    have ⟨_, _, _, hrk_i', _, _⟩ := dag_findNthNonActIdx_spec B.entries (F_abs' B.id) (dagNonActRank B₀.entries i₀') i' hFB hfind_i'
    have ⟨_, _, hfind0'⟩ := dag_nonActRank_lookup B₀.entries (F_abs B₀.id) i₀' e₀' hF₀.symm hg₀' hna₀'
    have ⟨_, _, hfind0⟩ := dag_nonActRank_lookup B₀.entries (F_abs B₀.id) i₀ e₀ hF₀.symm hget₀ hna₀
    have hi_eq : i' = i := by rw [← hmap_eq', heq_m, hmap_eq]
    have hr_eq : dagNonActRank B₀.entries i₀' = dagNonActRank B₀.entries i₀ := by rw [← hrk_i', hi_eq, hrk_i]
    rw [hr_eq, hfind0] at hfind0'; cases hfind0'; rfl
  have hpk_in' : ∀ w ∈ bag_fin.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false →
      ∃ B ∈ Ω'.abs, B.id = p.aid ∧ ∃ ty, B.entries[p.idx]? = some (.borrowShr p.ℓ_in ty) := by
    intro w hw p hp hnc
    obtain ⟨w₀, hw₀, _, _, _, hpk_w⟩ := hw_rev_rb w hw
    rw [hpk_w, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
    have hnc0 : p₀.isCancelled = false := by
      by_cases hc : p₀.isCancelled = true; { simp [hc] at hnc }; exact Bool.eq_false_iff.mpr hc
    obtain ⟨B₀, hB₀, hid₀, ty, hget₀⟩ := hpk_in w₀ hw₀ p₀ hp₀ hnc0
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr (hid₀ ▸ hno_park_aid w₀ hw₀ p₀ hp₀ hnc0)⟩
    have hm : B₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem
    rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hidB⟩
    have hany : (Ω'.abs.any fun X => X.id == p₀.aid) = true := List.any_eq_true.mpr ⟨B, hB, beq_iff_eq.mpr (hidB.trans hid₀)⟩
    have hfind_B : Ω'.abs.find? (fun X => X.id == p₀.aid) = some B := by
      have := dag_findAbs?_of_mem_nodup hnd_Ω' hB; unfold SymState.findAbs? at this; rwa [hidB, hid₀] at this
    simp only [hnc0, Bool.not_false, hany, Bool.and_self, ↓reduceIte, hfind_B]
    exact ⟨B, hB, hidB.trans hid₀, ty, (hidx_bij B hB B₀ hB₀_rem hidB p₀.idx (.borrowShr p₀.ℓ_in ty) hget₀ rfl).1⟩
  have hcoh_fin : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag_fin := by
    refine ⟨hpk_in', ⟨hrel_rb ▸ hnd_rel, fun r hr => ?_⟩, fun B hB => ?_, hrel_rb.symm ▸ hwl'⟩
    · rw [hrel_rb] at hr; obtain ⟨hnl, hsum⟩ := hrel_prop r hr
      exact ⟨fun h => hnl ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp
        (dag_fin_allLoans_sub hA_mem hrel r.ℓ_root ((mem_allLoans_iff_containsLoan Ω' r.ℓ_root).mpr h))),
        by rwa [hcanc_rb r.ℓ_root]⟩
    · obtain ⟨B₀, hB₀, hid⟩ := hmatch_rem B hB
      have hB₀_Ω : B₀ ∈ Ω.abs := (List.mem_filter.mp hB₀).1
      obtain ⟨hnp₀, hF₀, hFu₀, hB₀_loop⟩ := hloop_u B₀ hB₀_Ω
      have ⟨hFu', hnon_free, _, _⟩ := hB_aux B hB B₀ hB₀ hid
      refine ⟨?_, (hF_len B hB).symm, hFu', fun idx e he => ?_⟩
      · intro f hf; obtain ⟨idx, hlt, heq_i⟩ := List.mem_iff_getElem.mp hf
        have hlt_B : idx < B.entries.length := (hF_len B hB).symm ▸ hlt
        let e₀ := B.entries[idx]; have he₀ : B.entries[idx]? = some e₀ := List.getElem?_eq_getElem hlt_B
        by_cases hact : e₀.isActiveLoan = true
        · have hm : (e₀, f) ∈ B.entries.zip (F_abs' B.id) := List.mem_of_getElem? ((dag_absEntries_mem_zip_iff (hF_len B hB) idx e₀ f).mpr ⟨he₀, by rw [List.getElem?_eq_getElem hlt, heq_i]⟩)
          rcases hzip_act B hB B₀ hB₀ hid (e₀, f) hm hact with hm₀ | rfl
          · exact hnp₀ f (List.of_mem_zip hm₀).2
          · intro h; cases h
        · have hm : (e₀, f) ∈ (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) :=
            List.mem_filter.mpr ⟨List.mem_of_getElem? ((dag_absEntries_mem_zip_iff (hF_len B hB) idx e₀ f).mpr ⟨he₀, by rw [List.getElem?_eq_getElem hlt, heq_i]⟩), by simp [hact]⟩
          rw [hzip_non B hB B₀ hB₀ hid, List.mem_filter] at hm; exact hnp₀ f (List.of_mem_zip hm.1).2
      · have hfind_B := dag_findAbs?_of_mem_nodup hnd_Ω' hB
        by_cases hbs : ∃ ℓ_in ty_in, e = .borrowShr ℓ_in ty_in
        · rcases hbs with ⟨ℓ_in, ty_in, rfl⟩
          dsimp only
          have hFB := hF_len B hB
          have hna : (!(AbsProjEntry.borrowShr ℓ_in ty_in).isActiveLoan) = true := rfl
          have hc_k₀ : (B₀.entries.filter fun x => !x.isActiveLoan)[dagNonActRank B.entries idx]? = some (.borrowShr ℓ_in ty_in) := by
            have hm := congrArg (List.map Prod.fst) (hzip_non' B hB B₀ hB₀ hid)
            rw [dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hFB,
                dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hF₀.symm] at hm
            rw [← hm]; exact (dag_nonActRank_lookup B.entries (F_abs' B.id) idx _ hFB he hna).1
          obtain ⟨idx₀, hfi₀, hget₀, _⟩ := dag_findNthNonActIdx_complete B₀.entries (dagNonActRank B.entries idx) _ hc_k₀
          have ⟨_, hF_eq, hFu_eq, hinj⟩ := hidx_bij B hB B₀ hB₀ hid idx₀ (.borrowShr ℓ_in ty_in) hget₀ rfl
          have hmap_idx : dagMapIdxForAbs (Ω.removeAbs aid) B idx₀ = idx := by
            have ⟨_, _, _, hrk₀, _, _⟩ := dag_findNthNonActIdx_spec B₀.entries (F_abs B₀.id) (dagNonActRank B.entries idx) idx₀ hF₀.symm hfi₀
            have ⟨_, _, hfi_b⟩ := dag_nonActRank_lookup B.entries (F_abs' B.id) idx _ hFB he hna
            unfold dagMapIdxForAbs SymState.findAbs?; rw [hid, dag_findAbs?_of_mem_nodup hnd_rem hB₀]; simp [hrk₀, hfi_b]
          have hpark_eq : bag_fin.parkedActiveFracAt B.id idx = bag_u.parkedActiveFracAt B₀.id idx₀ := by
            have aux_ne : ∀ {S₀ : ShrLoanPin T GF Eff pc} {L₀ : LLBC.Loan → LLBC.Loan} {γt₀ : LLBCThreadId}
                (b : CallShrWandsBag T GF Eff pc S₀ L₀ γt₀) (ax bx : AbsId) (mf : Nat → Nat) (ix : Nat),
                bx ≠ ax → (b.remapAbsEntries ax mf).parkedActiveFracAt bx ix = b.parkedActiveFracAt bx ix := by
              intro _ _ _ b ax bx mf ix hne; unfold CallShrWandsBag.parkedActiveFracAt CallShrWandsBag.remapAbsEntries
              congr 1; induction b.wands with | nil => rfl | cons w ws ih =>
                simp only [List.map_cons, List.flatMap_cons, ih]; congr 1; rw [List.map_map]; apply List.map_congr_left; intro p _
                dsimp only [Function.comp_def]; by_cases hc : p.isCancelled = true; { simp [hc] }
                have hcf : p.isCancelled = false := Bool.eq_false_iff.mpr hc
                by_cases ha : p.aid = ax; { simp [hcf, ha, beq_false_of_ne hne.symm] }; simp [hcf, ha]
            have aux_self : ∀ {S₀ : ShrLoanPin T GF Eff pc} {L₀ : LLBC.Loan → LLBC.Loan} {γt₀ : LLBCThreadId}
                (b : CallShrWandsBag T GF Eff pc S₀ L₀ γt₀) (ax : AbsId) (mf : Nat → Nat) (ix₀ : Nat),
                (∀ w ∈ b.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = ax → (mf p.idx == mf ix₀) = (p.idx == ix₀)) →
                (b.remapAbsEntries ax mf).parkedActiveFracAt ax (mf ix₀) = b.parkedActiveFracAt ax ix₀ := by
              intro S₀ L₀ γt₀ b ax mf ix₀ hm; unfold CallShrWandsBag.parkedActiveFracAt CallShrWandsBag.remapAbsEntries
              dsimp only; rw [List.flatMap_map]; dsimp only [Function.comp_def]; congr 1
              suffices ∀ (ws : List (CallShrRegionWand T GF Eff pc S₀ L₀ γt₀)),
                  (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = ax → (mf p.idx == mf ix₀) = (p.idx == ix₀)) →
                  (ws.flatMap fun w => (w.parkedIn.map fun p : CallParkedBorrow =>
                    if !p.isCancelled && p.aid == ax then { p with idx := mf p.idx } else p).map fun p =>
                    if !p.isCancelled && p.aid == ax && p.idx == mf ix₀ then p.q_in.val else 0) =
                  (ws.flatMap fun w => w.parkedIn.map fun p =>
                    if !p.isCancelled && p.aid == ax && p.idx == ix₀ then p.q_in.val else 0) from this b.wands hm
              intro ws; induction ws with | nil => intro _; rfl | cons w ws ih =>
                intro hmw; simp only [List.flatMap_cons, ih fun u hu => hmw u (.tail _ hu)]; congr 1
                rw [List.map_map]; apply List.map_congr_left; intro p hp; dsimp only [Function.comp_def]
                by_cases hc : p.isCancelled = true; { simp [hc] }
                have hcf : p.isCancelled = false := Bool.eq_false_iff.mpr hc
                by_cases ha : p.aid = ax; { simp [hcf, ha, hmw w (.head _) p hp hcf ha] }; simp [hcf, ha]
            have aux_list : ∀ (Bs : List RegionAbs), (Bs.map RegionAbs.id).Nodup → B ∈ Bs →
                ∀ (b : CallShrWandsBag T GF Eff pc S L γt),
                (∀ w ∈ b.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = B.id → (dagMapIdxForAbs (Ω.removeAbs aid) B p.idx == idx) = (p.idx == idx₀)) →
                (dagRemapBagList (Ω.removeAbs aid) Bs b).parkedActiveFracAt B.id idx = b.parkedActiveFracAt B.id idx₀ := by
              intro Bs hnb hBm; induction Bs with | nil => cases hBm | cons X Xs ihX =>
                intro b hb_inj; rw [List.map_cons, List.nodup_cons] at hnb; dsimp only [dagRemapBagList]
                rcases List.mem_cons.mp hBm with rfl | htl
                · have hne_r : ∀ (Ys : List RegionAbs) (b₀ : CallShrWandsBag T GF Eff pc S L γt), (∀ Y ∈ Ys, Y.id ≠ B.id) →
                      (dagRemapBagList (Ω.removeAbs aid) Ys b₀).parkedActiveFracAt B.id idx = b₀.parkedActiveFracAt B.id idx := fun Ys b₀ hyn => by
                    induction Ys generalizing b₀ with | nil => rfl | cons Y Ys ihY =>
                      exact (ihY _ fun z hz => hyn z (.tail _ hz)).trans (aux_ne b₀ Y.id B.id _ idx (hyn Y (.head _)).symm)
                  rw [hne_r Xs _ fun z hz he => hnb.1 (he ▸ List.mem_map_of_mem hz), ← hmap_idx]
                  exact aux_self b B.id (dagMapIdxForAbs (Ω.removeAbs aid) B) idx₀ fun w hw p hp hcf ha => by rw [hmap_idx]; exact hb_inj w hw p hp hcf ha
                · have hneX : B.id ≠ X.id := fun he => hnb.1 (he ▸ List.mem_map_of_mem htl)
                  refine (ihX hnb.2 htl _ fun w hw p hp hcf ha => ?_).trans (aux_ne b X.id B.id _ idx₀ hneX)
                  simp only [CallShrWandsBag.remapAbsEntries, List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
                  simp only [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
                  by_cases hcp : p₀.isCancelled = true
                  · simp [hcp] at hcf
                  · have hcf0 : p₀.isCancelled = false := Bool.eq_false_iff.mpr hcp
                    have hne_p : p₀.aid ≠ X.id := fun hpx => by simp [hcf0, hpx] at ha; exact hneX ha.symm
                    simp [hcf0, beq_false_of_ne hne_p] at ha ⊢; exact hb_inj w₀ hw₀ p₀ hp₀ hcf0 ha
            rw [← hid]; refine aux_list Ω'.abs hnd_Ω' hB bag_u fun w hw p hp hcf ha => ?_
            obtain ⟨B₁, hB₁, hid₁, ty₁, hget₁⟩ := hpk_in w hw p hp hcf
            have hB₁_rem : B₁ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₁, bne_iff_ne.mpr (hid₁ ▸ hno_park_aid w hw p hp hcf)⟩
            have hBeq := dagEnd_abs_eq_of_id_eq hnd_rem hB₁_rem hB₀ (hid₁.trans (ha.trans hid))
            subst hBeq
            rw [← hmap_idx]; by_cases hi : p.idx = idx₀
            · simp [hi]
            · have hne_m : dagMapIdxForAbs (Ω.removeAbs aid) B p.idx ≠ dagMapIdxForAbs (Ω.removeAbs aid) B idx₀ := fun h =>
                hi (hinj p.idx (.borrowShr p.ℓ_in ty₁) hget₁ rfl (hmap_idx ▸ h))
              simp [beq_false_of_ne hi, beq_false_of_ne hne_m]
          refine ⟨fun w hw p hp hnc he1 he2 => ?_, ?_⟩
          · obtain ⟨w₀, hw₀, _, _, _, hpk_w⟩ := hw_rev_rb w hw
            rw [hpk_w, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
            have hnc0 : p₀.isCancelled = false := by
              by_cases hc : p₀.isCancelled = true; { simp [hc] at hnc }; exact Bool.eq_false_iff.mpr hc
            obtain ⟨B₁, hB₁, hid₁, ty₁, hget₁⟩ := hpk_in w₀ hw₀ p₀ hp₀ hnc0
            have hB₁_rem : B₁ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₁, bne_iff_ne.mpr (hid₁ ▸ hno_park_aid w₀ hw₀ p₀ hp₀ hnc0)⟩
            have heq_aid : p₀.aid = B₀.id := by
              have h0 : p₀.aid = B.id := by
                by_cases hc : (Ω'.abs.any fun X => X.id == p₀.aid) = true
                · revert he1; cases Ω'.abs.find? (fun X => X.id == p₀.aid) <;> simp [hnc0, hc]
                · simp [hnc0, hc] at he1; exact he1
              exact h0.trans hid
            have hBeq := dagEnd_abs_eq_of_id_eq hnd_rem hB₁_rem hB₀ (hid₁.trans heq_aid)
            subst hBeq
            have hfd_B : Ω'.abs.find? (fun X => X.id == p₀.aid) = some B := by
              have := hfind_B; unfold SymState.findAbs? at this; rwa [heq_aid, ← hid]
            have hany : (Ω'.abs.any fun X => X.id == p₀.aid) = true :=
              List.any_eq_true.mpr ⟨B, hB, beq_iff_eq.mpr (hid.trans heq_aid.symm)⟩
            simp only [hnc0, Bool.not_false, hany, Bool.and_self, ↓reduceIte, hfd_B] at he2 ⊢
            exact (hB₀_loop idx₀ (.borrowShr ℓ_in ty_in) hget₀).1 w₀ hw₀ p₀ hp₀ hnc0 heq_aid
              (hinj p₀.idx (.borrowShr p₀.ℓ_in ty₁) hget₁ rfl (he2.trans hmap_idx.symm))
          · rw [hmap_idx] at hF_eq hFu_eq; rw [hpark_eq, hF_eq, hFu_eq]
            exact (hB₀_loop idx₀ (.borrowShr ℓ_in ty_in) hget₀).2
        · cases hact : e.isActiveLoan with
          | false =>
            have hna : (!e.isActiveLoan) = true := by simp [hact]
            have hFB := hF_len B hB
            have hc_k₀ : (B₀.entries.filter fun x => !x.isActiveLoan)[dagNonActRank B.entries idx]? = some e := by
              have hm := congrArg (List.map Prod.fst) (hzip_non' B hB B₀ hB₀ hid)
              rw [dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hFB,
                  dag_map_fst_zip_filter (fun x => !x.isActiveLoan) _ _ hF₀.symm] at hm
              rw [← hm]; exact (dag_nonActRank_lookup B.entries (F_abs' B.id) idx e hFB he hna).1
            obtain ⟨idx₀, hfi₀, hget₀, _⟩ := dag_findNthNonActIdx_complete B₀.entries (dagNonActRank B.entries idx) e hc_k₀
            have ⟨_, hF_eq, hFu_eq, _⟩ := hidx_bij B hB B₀ hB₀ hid idx₀ e hget₀ hna
            have hmap_idx : dagMapIdxForAbs (Ω.removeAbs aid) B idx₀ = idx := by
              have ⟨_, _, _, hrk₀, _, _⟩ := dag_findNthNonActIdx_spec B₀.entries (F_abs B₀.id) (dagNonActRank B.entries idx) idx₀ hF₀.symm hfi₀
              have ⟨_, _, hfi_b⟩ := dag_nonActRank_lookup B.entries (F_abs' B.id) idx e hFB he hna
              unfold dagMapIdxForAbs SymState.findAbs?; rw [hid, dag_findAbs?_of_mem_nodup hnd_rem hB₀]; simp [hrk₀, hfi_b]
            have h0 := hB₀_loop idx₀ e hget₀
            have heq_f : (F_abs_free' B.id)[idx]? = (F_abs' B.id)[idx]? := by
              rw [← hmap_idx, hFu_eq, hF_eq]
              cases e with | borrowShr ℓ' ty' => exact False.elim (hbs ⟨ℓ', ty', rfl⟩) | _ => exact h0
            cases e with | borrowShr ℓ' ty' => exact False.elim (hbs ⟨ℓ', ty', rfl⟩) | _ => exact heq_f
          | true =>
            have hFree_eq : F_abs_free' B.id = dagMergeNonActFracs B.entries (F_abs' B.id)
                (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd) := by
              dsimp only [F_abs_free', dagFAbsFree', SymState.findAbs?]; rw [hfind_B, hid, dag_findAbs?_of_mem_nodup hnd_rem hB₀]
            have aux_act : ∀ (es : List AbsProjEntry) (fs gs : List AbsEntryFrac) (i : Nat) (e₀ : AbsProjEntry) (f₀ : AbsEntryFrac),
                es[i]? = some e₀ → fs[i]? = some f₀ → e₀.isActiveLoan = true → (dagMergeNonActFracs es fs gs)[i]? = some f₀ := by
              intro es; induction es with | nil => intro _ _ _ _ _ h; cases h | cons e' es ih =>
                intro fs gs i e₀ f₀ he' hf hp; cases fs with | nil => simp at hf | cons f' fs =>
                  cases i with
                  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he' hf; subst he' hf; simp [dagMergeNonActFracs, hp]
                  | succ i' =>
                    simp only [List.getElem?_cons_succ] at he' hf; dsimp only [dagMergeNonActFracs]
                    by_cases hne' : (!e'.isActiveLoan) = true
                    · simp only [hne', ↓reduceIte]; cases gs with | nil => simp [ih _ _ i' e₀ f₀ he' hf hp] | cons _ gs' => simp [ih _ _ i' e₀ f₀ he' hf hp]
                    · simp only [Bool.eq_false_iff.mpr hne', Bool.false_eq_true, ↓reduceIte]; simp [ih _ _ i' e₀ f₀ he' hf hp]
            have hFB := hF_len B hB; have hlt_f : idx < (F_abs' B.id).length := hFB ▸ (List.getElem?_eq_some_iff.mp he).1
            have heq_fin : (F_abs_free' B.id)[idx]? = (F_abs' B.id)[idx]? := by
              rw [hFree_eq, aux_act B.entries (F_abs' B.id) _ idx e (F_abs' B.id)[idx] he (List.getElem?_eq_getElem hlt_f) hact, List.getElem?_eq_getElem hlt_f]
            cases e with | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at hact | _ => exact heq_fin
  have hpark_pin : ∀ w ∈ bag_fin.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true := fun w hw p hp => by
    by_cases hc : p.isCancelled = false
    · obtain ⟨B, hB, _, ty, hget⟩ := hpk_in' w hw p hp hc
      exact hpin_all.2.2.1 B hB (.borrowShr p.ℓ_in ty) (List.mem_of_getElem? hget) p.ℓ_in (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
    · have hct : p.isCancelled = true := (Bool.not_eq_false _).mp hc
      have aux_wl : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)), CallShrWandsBag.WandListWf Ω' ws bag_fin.relays →
          ∀ u ∈ ws, ∀ q ∈ u.parkedIn, q.isCancelled = true → (S.get? (L q.ℓ_in)).isSome = true := by
        intro ws hwl_s u hu q hq hqc; induction ws with | nil => cases hu | cons x xs ih =>
          rcases List.mem_cons.mp hu with rfl | htl
          · rcases (hwl_s.2.2.2.2.1 q hq hqc).1 with ⟨B, hB, _, sn, hsn⟩ | ⟨r, _, hr1⟩
            · exact hpin_all.2.2.1 B hB (.loanShr q.ℓ_in sn) hsn q.ℓ_in (Or.inl (by simp [AbsProjEntry.containsLoanShr]))
            · rw [← hr1, r.hL, r.hS]; rfl
          · exact ih hwl_s.2.2.2.2.2.2.2.2 htl
      exact aux_wl bag_fin.wands (hrel_rb.symm ▸ hwl') w hw p hp hct
  iintro HshrDag Hbag; isplitr
  · ipureintro; exact ⟨hsp_rb, hrel_rb, hadd_rb, hcanc_rb, hpark_pin, (fun w hw => let ⟨w₀, hw₀, _, _, hrc, _⟩ := hw_rev_rb w hw; ⟨w₀, hw₀, hrc⟩), hcoh_fin⟩
  isplitl [HshrDag]
  · iapply (dag_endAbs_rem_shrDagEager_step hnd_rem hnd_Ω' hid_map
      (fun B₀ hB₀ => (hloop_u B₀ (List.mem_filter.mp hB₀).1).2.1.symm)
      (fun B₀ hB₀ => (hloop_u B₀ (List.mem_filter.mp hB₀).1).2.2.1.symm)
      hF_len hzip_non hzip_shr hzip_act hact_eq_u hshr_eq_u)
    iexact HshrDag
  · iapply hinv_rb; iexact Hbag
private theorem dag_containsBorrowShr_pres {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A)
    (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    {ℓ_r : LLBC.Loan} : SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr (Ω_mid.removeParentAll aid) ℓ_r := by
  let Ω' := Ω_mid.removeParentAll aid
  have hloc := (ed_release_locals_staticLoans_eq hrel).1
  dsimp only [SymState.removeAbs] at hloc
  have hclean := dag_release_clean_es hrel
  have hfwd := (ed_release_entries_rel hrel).2.1
  have hval_nb : ∀ {v : SymVal}, v.hasBorrows = false → ¬ symValContainsBorrowShrLeaf ℓ_r v := fun {v} hnb hs => by
    induction hs with
    | borrowShr | borrowMut _ _ => simp [SymVal.hasBorrows] at hnb
    | box _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasBorrows] using hnb)
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      rw [SymVal.hasBorrows, List.any_eq_false] at hnb
      exact ih (Bool.eq_false_iff.mpr fun ht => hnb ⟨_, hf⟩ (List.mem_attach _ _) ht)
  rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B₀, hB₀, e, he, hce⟩)
  · exact Or.inl ⟨x, v, (by simpa [Ω', SymState.removeParentAll, SymState.getLocal?, hloc] using hx), hv⟩
  · exact Or.inr (Or.inl ⟨u, v, (by simpa [Ω', SymState.removeParentAll, SymState.getAnon?] using
      (endAbsDag_release_anon_mono hrel (by simpa [SymState.removeAbs, SymState.getAnon?] using hu))), hv⟩)
  · by_cases hB_eq : B₀.id = aid
    · have hBeq := hwf.abs_eq_of_findAbs? hA hB₀ hB_eq
      subst hBeq
      cases e with
      | borrowShr ℓ' ty' =>
        dsimp only at hce; subst hce
        obtain ⟨u, hu⟩ := dag_release_borrowShr_es hrel ℓ_r ty' he
        exact Or.inr (Or.inl ⟨u, .borrowShr ℓ_r ty', (by simpa [Ω', SymState.removeParentAll, SymState.getAnon?] using hu), .borrowShr⟩)
      | borrowMut ℓ' v' => exact False.elim (hval_nb (hclean ℓ' v' he).2 hce)
      | loanShr _ _ => exact absurd (hnl _ he) (by simp [AbsProjEntry.isActiveLoan])
      | _ => cases hce
    · obtain ⟨Bm, hBm, _, _, _, _, _, hbm, hls, hbs⟩ := hfwd B₀ (List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hB_eq⟩)
      refine Or.inr (Or.inr ⟨Bm.removeParent aid, List.mem_map_of_mem hBm, e, ?_, hce⟩)
      cases e with
      | borrowShr ℓ' ty' => exact hbs ℓ' ty' he
      | borrowMut ℓ' v' => exact hbm ℓ' v' he
      | loanShr ℓ' sn => exact hls ℓ' sn he
      | _ => cases hce
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_valSymBShrFracSum_mkSym (owns₀ : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (hnb : ty.hasBorrows = false) :
    valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_v (.borrowMut ℓ (.mkSym σ ty)) = 0 := by
  dsimp only [SymVal.mkSym]; simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  rw [valSymBShrFracSum.eq_def]; dsimp only; rw [valSymBShrFracSum.eq_def]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dag_valSymBShrFracSum_nested_eq (owns₀ : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan) :
    ∀ xs : List (LLBC.Loan × SymId × SymTy),
      (xs.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum =
        ((xs.filter (·.2.2.hasBorrows)).map fun p =>
          valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum
  | [] => rfl
  | (ℓ, σ, ty) :: xs => by
    by_cases htb : ty.hasBorrows = true
    · simp only [List.filter_cons, htb, ↓reduceIte, List.map_cons, List.sum_cons, dag_valSymBShrFracSum_nested_eq owns₀ Γ_symB L₀ ℓ_v xs]
    · have hbf : ty.hasBorrows = false := Bool.eq_false_iff.mpr htb
      simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        dag_valSymBShrFracSum_mkSym owns₀ Γ_symB L₀ ℓ_v ℓ σ ty hbf, Rat.zero_add,
        dag_valSymBShrFracSum_nested_eq owns₀ Γ_symB L₀ ℓ_v xs]
theorem dag_stateShrFracSum_endAbs
    (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Γ_symB Γ_symB' : SymBValEnv)
    (L₀ : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon F_anon' : LLBC.Unnamed → BorShrFracMap) (F_abs F_abs' : AbsId → List AbsEntryFrac)
    (complSyms complSyms' : List SymId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    {newAnons : List (LLBC.Unnamed × EdAnonKind)} {F_na : LLBC.Unnamed → BorShrFracMap}
    {shrPairs : List (AbsProjEntry × AbsEntryFrac)} (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hid_map : (Ω_mid.removeParentAll aid).abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (F_abs B₀.id).length)
    (hF'_len : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hnoSym_fin : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
      ovsAbsEntryContainsSymB e os.2.1 = false)
    (hΓ_symB_off : ∀ σ, (∀ p ∈ outSyms.filter (·.2.2.hasBorrows), p.2.1 ≠ σ) → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hperm_na : (Ω_mid.removeParentAll aid).anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (hF_anon_old : ∀ u v, Ω.getAnon? u = some v → F_anon' u = F_anon u)
    (hF_anon_new : ∀ p ∈ newAnons, F_anon' p.1 = F_na p.1) (hsum_na : ∀ ℓ_v,
      (newAnons.map fun p => valShrFracSum ownsSnap L₀ (F_na p.1) ℓ_v p.2.val).sum =
        (shrPairs.map (fun p => match p.1, p.2 with
          | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_v then q.val else 0
          | _, _ => 0)).sum)
    (hzero_na : ∀ ℓ_v,
      (newAnons.map fun p => valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v p.2.val).sum =
        (outSyms.map fun p => valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum ∧
      (newAnons.map fun p => valResFracSum ownsSnap L₀ (F_na p.1) ℓ_v p.2.val).sum = 0)
    (hsum_A : ∀ ℓ_v,
      absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ A.entries (F_abs A.id) ℓ_v = 0 ∧
      absEntriesResFracSum ownsSnap L₀ A.entries (F_abs A.id) ℓ_v = 0 ∧
      absEntriesShrFracSum ownsSnap L₀ A.entries (F_abs A.id) ℓ_v =
        (shrPairs.map (fun p => match p.1, p.2 with
          | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_v then q.val else 0
          | _, _ => 0)).sum) :
    let Ω' := Ω_mid.removeParentAll aid
    ∀ ℓ_v : LLBC.Loan,
      (stateShrFracSumPhys ownsSnap krate Ω' Γ_symB' L₀ F_loc F_anon' F_abs' ℓ_v complSyms' +
        absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v A.entries =
       stateShrFracSumPhys ownsSnap krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_v complSyms -
         complSymsShrFracSum krate Γ_symB L₀ ℓ_v complSyms +
         ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
           valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
         complSymsShrFracSum krate Γ_symB' L₀ ℓ_v complSyms') ∧
      stateResOnlyFracSum ownsSnap Ω' L₀ F_loc F_anon' F_abs' ℓ_v =
        stateResOnlyFracSum ownsSnap Ω L₀ F_loc F_anon F_abs ℓ_v := by
  intro Ω'
  have hloc := (ed_release_locals_staticLoans_eq hrel).1
  dsimp only [SymState.removeAbs] at hloc
  have hperm_abs := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hadd_sum : ∀ {α : Type _} (xs : List α) (f g : α → Rat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := fun xs f g => by
    induction xs with | nil => exact (Rat.add_zero 0).symm | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  have habs_list_eq : ∀ (f' f : RegionAbs → Rat),
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id → f' B = f B₀) →
      (Ω'.abs.map f').sum = ((Ω.removeAbs aid).abs.map f).sum := fun f' f hfg => by
    have aux : ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
        (∀ B ∈ xs, ∀ B₀ ∈ ys, B.id = B₀.id → f' B = f B₀) → (xs.map f').sum = (ys.map f).sum := by
      intro xs; induction xs with
      | nil => intro ys hm _; cases ys; { rfl }; simp at hm
      | cons B xs ih =>
        intro ys hm h; cases ys with | nil => simp at hm | cons B₀ ys =>
          simp only [List.map_cons, List.cons.injEq] at hm
          simp only [List.map_cons, List.sum_cons, h B (.head _) B₀ (.head _) hm.1,
            ih ys hm.2 fun X hX Y hY hid => h X (.tail _ hX) Y (.tail _ hY) hid]
    exact aux Ω'.abs (Ω.removeAbs aid).abs hid_map hfg
  intro ℓ_v
  have hloc_phys :
      (Ω'.locals.toList.map fun (x, s) =>
        match s with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L₀ (F_loc x) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v v).sum =
      (Ω.locals.toList.map fun (x, s) =>
        match s with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L₀ (F_loc x) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v v).sum := by
    have hle : Ω'.locals = Ω.locals := hloc
    rw [hle]; refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
    cases s with | dead _ => rfl | live v =>
      dsimp only; rw [os_valSymBShrFracSum_congr_symB ownsSnap L₀ ℓ_v v fun σ hσ =>
        hΓ_symB_off σ fun p hp heq => ed_release_outSyms_disj_local hrel
          (by simpa [SymState.removeAbs, SymState.getLocal?] using (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm)
          (os_val_containsSym_of_containsSymB v hσ) p (List.mem_filter.mp hp).1 heq]
  have han_phys :
      (Ω'.anons.toList.map fun (u, v) =>
        valShrFracSum ownsSnap L₀ (F_anon' u) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v v).sum =
      (newAnons.map fun p => valShrFracSum ownsSnap L₀ (F_na p.1) ℓ_v p.2.val).sum +
      ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
        valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
      (Ω.anons.toList.map fun (u, v) =>
        valShrFracSum ownsSnap L₀ (F_anon u) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v v).sum := by
    rw [dag_perm_sum_eq _ hperm_na, List.map_append, List.sum_append, List.map_map]; dsimp only [Function.comp_def]
    rw [hadd_sum, (hzero_na ℓ_v).1, dag_valSymBShrFracSum_nested_eq]
    congr 1
    · congr 1; exact os_rat_sum_eq newAnons _ _ fun p hp => by rw [hF_anon_new p hp]
    · exact os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
        dsimp only; have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        rw [hF_anon_old u v hu, os_valSymBShrFracSum_congr_symB ownsSnap L₀ ℓ_v v fun σ hσ =>
          hΓ_symB_off σ fun p hp heq => ed_release_outSyms_disj_anon hrel hu (os_val_containsSym_of_containsSymB v hσ) p (List.mem_filter.mp hp).1 heq]
  have han_res :
      (Ω'.anons.toList.map fun (u, v) => valResFracSum ownsSnap L₀ (F_anon' u) ℓ_v v).sum =
      (Ω.anons.toList.map fun (u, v) => valResFracSum ownsSnap L₀ (F_anon u) ℓ_v v).sum := by
    rw [dag_perm_sum_eq _ hperm_na, List.map_append, List.sum_append, List.map_map]
    have h0 : (newAnons.map ((fun (p : LLBC.Unnamed × SymVal) =>
        valResFracSum ownsSnap L₀ (F_anon' p.1) ℓ_v p.2) ∘ fun p => (p.1, p.2.val))).sum = 0 := by
      rw [← (hzero_na ℓ_v).2]; exact os_rat_sum_eq newAnons _ _ fun p hp => by dsimp only [Function.comp_def]; rw [hF_anon_new p hp]
    rw [h0, Rat.zero_add]; exact os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
      dsimp only; rw [hF_anon_old u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm)]
  have habs_phys :
      (Ω'.abs.map fun B =>
        absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_v +
        absProjBorrowsShrFracSum krate Γ_symB' L₀ ℓ_v B.entries +
        absEntriesSymBShrFracSum ownsSnap Γ_symB' L₀ B.entries (F_abs' B.id) ℓ_v).sum =
      ((Ω.removeAbs aid).abs.map fun B₀ =>
        absEntriesShrFracSum ownsSnap L₀ B₀.entries (F_abs B₀.id) ℓ_v +
        absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B₀.entries +
        absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B₀.entries (F_abs B₀.id) ℓ_v).sum :=
    habs_list_eq _ _ fun B hB B₀ hB₀ hid => by
      have hpb_eq := os_absProjBorrowsShrFracSum_congr_symB krate L₀ ℓ_v B.entries fun e he σ hc =>
        hΓ_symB_off σ fun p hp heq => by
          have h0 := hnoSym_fin B hB e he p (List.mem_filter.mp hp).1; rw [heq, hc] at h0; cases h0
      have he_sym := os_absEntriesSymBShrFracSum_congr_symB ownsSnap L₀ ℓ_v B.entries (F_abs' B.id) fun e he σ hc =>
        hΓ_symB_off σ fun p hp heq => by
          have h0 := hnoSym_fin B hB e he p (List.mem_filter.mp hp).1; rw [heq, hc] at h0; cases h0
      rw [hpb_eq, he_sym]
      have he := dag_abs_sums_eq_of_zip_filter ownsSnap krate Γ_symB L₀ ℓ_v
        (hF'_len B hB) (hF_rem B₀ hB₀) (hzip_non B hB B₀ hB₀ hid) (hzip_shr B hB B₀ hB₀ hid)
      rw [he.1, he.2.1, he.2.2.1]
  have habs_res :
      (Ω'.abs.map fun B => absEntriesResFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_v).sum =
      ((Ω.removeAbs aid).abs.map fun B₀ => absEntriesResFracSum ownsSnap L₀ B₀.entries (F_abs B₀.id) ℓ_v).sum :=
    habs_list_eq _ _ fun B hB B₀ hB₀ hid =>
      (dag_abs_sums_eq_of_zip_filter ownsSnap krate Γ_symB L₀ ℓ_v
        (hF'_len B hB) (hF_rem B₀ hB₀) (hzip_non B hB B₀ hB₀ hid) (hzip_shr B hB B₀ hB₀ hid)).2.2.2
  have hperm_abs_phys := dag_perm_sum_eq (fun B =>
      absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs B.id) ℓ_v +
      absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B.entries +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B.entries (F_abs B.id) ℓ_v) hperm_abs
  have hperm_abs_res := dag_perm_sum_eq (fun B => absEntriesResFracSum ownsSnap L₀ B.entries (F_abs B.id) ℓ_v) hperm_abs
  simp only [List.map_cons, List.sum_cons] at hperm_abs_phys hperm_abs_res
  refine ⟨?_, ?_⟩
  · have hlin : ∀ (a1 a2 a3 c1 p b1 b2 b3 c2 s m : Rat),
        a1 = b1 → a2 = s + m + b2 → a3 = b3 →
        (a1 + a2 + a3 + c1) + p = (b1 + b2 + (s + p + 0 + b3) + c2) - c2 + m + c1 := by intros; grind
    have hlhs : stateShrFracSumPhys ownsSnap krate Ω' Γ_symB' L₀ F_loc F_anon' F_abs' ℓ_v complSyms' =
        (Ω'.locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L₀ (F_loc x) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v v).sum +
        (Ω'.anons.toList.map fun (u, v) => valShrFracSum ownsSnap L₀ (F_anon' u) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB' L₀ ℓ_v v).sum +
        (Ω'.abs.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_v + absProjBorrowsShrFracSum krate Γ_symB' L₀ ℓ_v B.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB' L₀ B.entries (F_abs' B.id) ℓ_v).sum +
        complSymsShrFracSum krate Γ_symB' L₀ ℓ_v complSyms' := rfl
    have hrhs : stateShrFracSumPhys ownsSnap krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_v complSyms =
        (Ω.locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L₀ (F_loc x) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v v).sum +
        (Ω.anons.toList.map fun (u, v) => valShrFracSum ownsSnap L₀ (F_anon u) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v v).sum +
        ((absEntriesShrFracSum ownsSnap L₀ A.entries (F_abs A.id) ℓ_v + absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ A.entries (F_abs A.id) ℓ_v) +
         ((Ω.removeAbs aid).abs.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs B.id) ℓ_v + absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B.entries (F_abs B.id) ℓ_v).sum) +
        complSymsShrFracSum krate Γ_symB L₀ ℓ_v complSyms := by
      unfold stateShrFracSumPhys; rw [hperm_abs_phys]; rfl
    change stateShrFracSumPhys ownsSnap krate Ω' Γ_symB' L₀ F_loc F_anon' F_abs' ℓ_v complSyms' + _ = _
    rw [hlhs, hrhs, (hsum_A ℓ_v).2.2, (hsum_A ℓ_v).1]
    exact hlin _ _ _ _ _ _ _ _ _ _ _ hloc_phys (by rw [han_phys, hsum_na ℓ_v]) habs_phys
  · dsimp only [Ω'] at han_res habs_res ⊢
    unfold stateResOnlyFracSum
    have hloc' : (Ω_mid.removeParentAll aid).locals = Ω.locals := hloc
    rw [hloc', han_res, habs_res, hperm_abs_res, (hsum_A ℓ_v).2.1]; grind
theorem dag_rootShrShadowed_pres
    (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Γ_symB Γ_symB' : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon F_anon' : LLBC.Unnamed → BorShrFracMap) (F_abs F_abs' : AbsId → List AbsEntryFrac)
    (complSyms complSyms' : List SymId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (_hid_map : (Ω_mid.removeParentAll aid).abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (F_abs B₀.id).length)
    (hF'_len : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hnoSym_fin : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
      ovsAbsEntryContainsSymB e os.2.1 = false)
    (hΓ_symB_off : ∀ σ, (∀ p ∈ outSyms.filter (·.2.2.hasBorrows), p.2.1 ≠ σ) → Γ_symB'.get? σ = Γ_symB.get? σ)
    (newAnons : List (LLBC.Unnamed × EdAnonKind))
    (hmem_na : ∀ p ∈ newAnons, match p.2 with | .borMut ℓ σ ty => (ℓ, σ, ty) ∈ outSyms | _ => True)
    (hperm_na : (Ω_mid.removeParentAll aid).anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (hcomp_phys : ∀ ℓ_r, SymHoleHostedLoanShr (Ω_mid.removeParentAll aid) ℓ_r →
      ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
        valSymBShrFracSum ownsSnap Γ_symB' L (L ℓ_r) (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
        complSymsShrFracSum krate Γ_symB' L (L ℓ_r) complSyms' =
      complSymsShrFracSum krate Γ_symB L (L ℓ_r) complSyms)
    (hcomp_alias : ∀ ℓ_v, (∃ ℓ_r, SymHoleHostedLoanShr (Ω_mid.removeParentAll aid) ℓ_r ∧ ℓ_v ≠ ℓ_r ∧ L ℓ_v = L ℓ_r) →
      ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
        valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB' id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
        complSymsShrFracSum krate Γ_symB' id ℓ_v complSyms' =
      complSymsShrFracSum krate Γ_symB id ℓ_v complSyms)
    (hsym_eq : ∀ ℓ_v,
      (stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate (Ω_mid.removeParentAll aid) Γ_symB' F_loc F_anon' F_abs' ℓ_v complSyms' +
        absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries =
       stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms -
         complSymsShrFracSum krate Γ_symB id ℓ_v complSyms +
         ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
           valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB' id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
         complSymsShrFracSum krate Γ_symB' id ℓ_v complSyms') ∧
      stateResOnlyFracSum (fun ℓ => ownsSnap (L ℓ)) (Ω_mid.removeParentAll aid) id F_loc F_anon' F_abs' ℓ_v =
        stateResOnlyFracSum (fun ℓ => ownsSnap (L ℓ)) Ω id F_loc F_anon F_abs ℓ_v) :
    ∀ ℓ_r ℓ_p, SymHoleHostedLoanShr (Ω_mid.removeParentAll aid) ℓ_r → L ℓ_r = ℓ_p →
      RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed krate ownsSnap (Ω_mid.removeParentAll aid) Γ_symB' L F_loc F_anon' F_abs' ℓ_r ℓ_p complSyms' := by
  let Ω' := Ω_mid.removeParentAll aid
  have hloc := (ed_release_locals_staticLoans_eq hrel).1
  dsimp only [SymState.removeAbs] at hloc
  have hbwd := (ed_release_entries_rel hrel).1
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.allUniqueAbs)).2
  have hnd_mid : (Ω_mid.abs.map RegionAbs.id).Nodup := (dagEnd_releaseAbs_map_id hrel).1 ▸ hnd_rem
  have hcompl_nn : ∀ L₀ ℓ₀ Γs cs, 0 ≤ complSymsShrFracSum krate Γs L₀ ℓ₀ cs := fun L₀ ℓ₀ Γs cs => by
    unfold complSymsShrFracSum; refine os_rat_sum_nonneg cs _ fun σ _ => ?_
    cases Γs.get? σ with | none => exact Rat.le_refl | some _ =>
      exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L₀ [.erased] ℓ₀ _ _ _) (symBInnerFracSum_nonneg krate L₀ [.erased] ℓ₀ _)
  intro ℓ_r ℓ_p hhost_r hL_r ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
  have hshr_fwd : SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω' ℓ_r :=
    dag_containsBorrowShr_pres hwf hA hnl hrel
  have hc_phys := hcomp_phys ℓ_r hhost_r
  rw [hL_r] at hc_phys
  refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun B hB => ?_, ?_⟩, ⟨fun ℓ_v hne hLv => ?_, fun ℓ_v hne hLv => ?_⟩⟩
  · have hx0 : Ω.getLocal? x = some (.live v) := by simpa [Ω', SymState.removeParentAll, SymState.getLocal?, hloc] using hx
    refine (hl x v hx0).imp (fun h0 => ?_) hshr_fwd
    rwa [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_p v fun σ hσ =>
      hΓ_symB_off σ fun p hp heq => ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0)
        (os_val_containsSym_of_containsSymB v hσ) p (List.mem_filter.mp hp).1 heq]
  · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
    · rcases List.mem_map.mp hna with ⟨⟨u₀, k₀⟩, hk₀, heq⟩; cases heq
      cases k₀ with
      | borShr ℓ' ty' => left; dsimp only [EdAnonKind.val]; rw [valSymBShrFracSum.eq_def]
      | borMut ℓ' σ' ty' =>
        by_cases htb : ty'.hasBorrows = true
        · refine hcp.imp (fun h0 => ?_) hshr_fwd
          rw [h0] at hc_phys
          have hnn_c := hcompl_nn L ℓ_p Γ_symB' complSyms'
          have hnn_m : 0 ≤ ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
              valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum :=
            os_rat_sum_nonneg _ _ fun p _ => valSymBShrFracSum_nonneg ownsSnap Γ_symB' L ℓ_p _
          have hsum0 : ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
              valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum = 0 := by grind
          have hmem_f : (ℓ', σ', ty') ∈ outSyms.filter (·.2.2.hasBorrows) := List.mem_filter.mpr ⟨hmem_na _ hk₀, htb⟩
          have hle : valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (.borrowMut ℓ' (.mkSym σ' ty')) ≤
              ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
                valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum := by
            generalize (outSyms.filter (·.2.2.hasBorrows)) = xs at hmem_f
            induction xs with | nil => cases hmem_f | cons y ys ih =>
              simp only [List.map_cons, List.sum_cons]; rcases List.mem_cons.mp hmem_f with rfl | htl
              · have := os_rat_sum_nonneg ys (fun p => valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (.borrowMut p.1 (.mkSym p.2.1 p.2.2)))
                  fun _ _ => valSymBShrFracSum_nonneg ownsSnap Γ_symB' L ℓ_p _; grind
              · have := valSymBShrFracSum_nonneg ownsSnap Γ_symB' L ℓ_p (.borrowMut y.1 (.mkSym y.2.1 y.2.2)); have := ih htl; grind
          have hnn_self := valSymBShrFracSum_nonneg ownsSnap Γ_symB' L ℓ_p (.borrowMut ℓ' (.mkSym σ' ty'))
          dsimp only [EdAnonKind.val]; grind
        · left; exact dag_valSymBShrFracSum_mkSym ownsSnap Γ_symB' L ℓ_p ℓ' σ' ty' (Bool.eq_false_iff.mpr htb)
    · have hu0 := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold
      refine (ha u v hu0).imp (fun h0 => ?_) hshr_fwd
      rwa [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_p v fun σ hσ =>
        hΓ_symB_off σ fun p hp heq => ed_release_outSyms_disj_anon hrel hu0 (os_val_containsSym_of_containsSymB v hσ) p (List.mem_filter.mp hp).1 heq]
  · have hB_copy := hB; simp only [SymState.removeParentAll, List.mem_map] at hB; rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨B₀, hB₀, hid₀, _, _, _, _, _⟩ := hbwd Bm hBm
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := hB₀
    have heq_sums := dag_abs_sums_eq_of_zip_filter ownsSnap krate Γ_symB L ℓ_p (hF'_len _ hB_copy) (hF_rem B₀ hB₀_rem)
      (hzip_non _ hB_copy B₀ hB₀_rem hid₀.symm) (hzip_shr _ hB_copy B₀ hB₀_rem hid₀.symm)
    have hpb_eq := os_absProjBorrowsShrFracSum_congr_symB krate L ℓ_p (Bm.removeParent aid).entries fun e he σ hc =>
      hΓ_symB_off σ fun p hp heq => by
        have h0 := hnoSym_fin _ hB_copy e he p (List.mem_filter.mp hp).1; rw [heq, hc] at h0; cases h0
    have he_sym := os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_p (Bm.removeParent aid).entries (F_abs' (Bm.removeParent aid).id) fun e he σ hc =>
      hΓ_symB_off σ fun p hp heq => by
        have h0 := hnoSym_fin _ hB_copy e he p (List.mem_filter.mp hp).1; rw [heq, hc] at h0; cases h0
    refine (hab B₀ (List.mem_filter.mp hB₀_rem).1).imp (fun h0 => ?_) hshr_fwd
    rw [hpb_eq, he_sym, heq_sums.2.1, heq_sums.2.2.1]; exact h0
  · refine hcp.imp (fun h0 => ?_) hshr_fwd
    rw [h0] at hc_phys
    have hnn_c := hcompl_nn L ℓ_p Γ_symB' complSyms'
    have hnn_m : 0 ≤ ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
        valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum :=
      os_rat_sum_nonneg _ _ fun p _ => valSymBShrFracSum_nonneg ownsSnap Γ_symB' L ℓ_p _
    grind
  · have hca := hcomp_alias ℓ_v ⟨ℓ_r, hhost_r, hne, hLv.trans hL_r.symm⟩
    have hsym_v := (hsym_eq ℓ_v).1
    have hcomb : stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω' Γ_symB' F_loc F_anon' F_abs' ℓ_v complSyms' +
        absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries =
        stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms := by
      have _ := hca; have _ := hsym_v; grind
    refine (hs ℓ_v hne hLv).imp (fun h0 => ?_) hshr_fwd
    have hnn1 := stateShrFracSumSym_nonneg (fun ℓ => ownsSnap (L ℓ)) krate Ω' Γ_symB' F_loc F_anon' F_abs' ℓ_v complSyms'
    have hnn2 : 0 ≤ absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries := by
      unfold absProjBorrowsShrFracSum; refine os_rat_sum_nonneg _ _ fun e _ => ?_
      cases e with
      | projBorrows σ _ R =>
        dsimp only; cases Γ_symB.get? σ with
        | none => exact Rat.le_refl
        | some entry =>
          exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id R ℓ_v _ _ _)
            (symBInnerFracSum_nonneg krate id R ℓ_v entry)
      | _ => exact Rat.le_refl
    rw [h0] at hcomb; grind
  · rw [(hsym_eq ℓ_v).2]; exact hr ℓ_v hne hLv
theorem dag_symBLeafCoherent_pres
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    {Γ Γ_fin Γ_ext : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {vals_symB valsB_base valsB_ext : SymValEnv ctx} {env_exec env' : SymExecEnv ctx} (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hpres_vals : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → env'.vals σ τ = env_exec.vals σ τ)
    (hstat_Γ : env'.vals.stat = env_exec.vals.stat)
    (hvalsB_base_other : ∀ s, (∀ p ∈ outSyms, p.2.1 ≠ s) → ∀ τ, valsB_base s τ = vals_symB s τ)
    (hvalsB_base_out : ∀ p ∈ outSyms, ∀ τ, valsB_base p.2.1 τ = env'.vals p.2.1 τ)
    (hvalsB_ext_orig : ∀ s ∈ Ω.allSyms, ∀ τ, valsB_ext s τ = valsB_base s τ)
    (hvalsB_ext_out : ∀ p ∈ outSyms, ∀ τ, valsB_ext p.2.1 τ = valsB_base p.2.1 τ)
    (hvalsB_ext_leaf : ∀ σ e, Ω.containsSymB σ → Γ_symB.get? σ = some e →
      ∀ s τ, (e.valSym.containsSym s = true ∨ e.inner.containsPlainSym s = true) →
        valsB_ext s τ = valsB_base s τ ∧ Γ_ext.get? s = Γ_fin.get? s)
    (hvalsB_stat : valsB_ext.stat = vals_symB.stat)
    (hΓ_fin_other : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ.get? σ)
    (hΓ_symB_off : ∀ σ, (∀ p ∈ outSyms.filter (·.2.2.hasBorrows), p.2.1 ≠ σ) → Γ_symB'.get? σ = Γ_symB.get? σ)
    (_hnoSym_fin : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
      ovsAbsEntryContainsSymB e os.2.1 = false)
    (hfresh_retired_syms : ∀ p ∈ outSyms, ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hΓ_symB_nested : ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∃ e, Γ_symB'.get? os.2.1 = some e ∧
        ∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
          SymBindingCoherent env ctx bridge Γ_ext valsB_ext s τ₀)
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec) :
    SymBLeafCoherent env ctx bridge (Ω_mid.removeParentAll aid) Γ_ext Γ_symB' valsB_ext env' := by
  let Ω_fin := Ω_mid.removeParentAll aid
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  have ⟨hloc_eq, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
  dsimp only [SymState.removeAbs] at hloc_eq hst_eq
  have habs_sub := ed_release_abs_entries_sub hrel
  have hdisj_fin := ed_release_outSyms_disj_fin_abs hrel
  have hsymB_orig : ∀ σ, Ω_fin.containsSymB σ →
      (Ω.containsSymB σ ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) ∨
      ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ := fun σ hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by simpa [Ω_fin, SymState.removeParentAll, SymState.getLocal?, hloc_eq] using hx
      exact Or.inl ⟨Or.inl ⟨x, v, hx0, hv⟩, ed_release_outSyms_disj_local hrel
        (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0) (os_val_containsSym_of_containsSymB v hv)⟩
    · rcases han u v (by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu) with
        hu0 | ⟨_, _, _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩),
          ed_release_outSyms_disj_anon hrel hu0 (os_val_containsSym_of_containsSymB v hv)⟩
      · simp [SymVal.containsSymB] at hv
      · dsimp only [SymVal.mkSym] at hv; by_cases htb : ty₀.hasBorrows = true
        · simp only [htb, ↓reduceIte, SymVal.containsSymB, beq_iff_eq] at hv; exact Or.inr ⟨(ℓ₀, σ₀, ty₀), hos, htb, hv.symm⟩
        · simp [htb, SymVal.containsSymB] at hv
    · by_cases hex : ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ
      · exact Or.inr hex
      simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB; rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
      rw [RegionAbs.containsSymB, List.any_eq_true] at hBc; rcases hBc with ⟨e, hm, hce⟩
      have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hm
      have hce_sym : e.containsSym σ = true := by
        cases e <;> simp only [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] at hce ⊢
        all_goals first | exact hce | exact os_val_containsSym_of_containsSymB _ hce | cases hce | (split at hce <;> simp_all)
      rcases hsub_e e he' with h_in | ⟨ℓ₀, σ₀, ty, R_c, hos₀, htb, rfl⟩
      · refine Or.inl ⟨Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨e, h_in, hce⟩⟩), fun p hp heq => ?_⟩
        have hnb : p.2.2.hasBorrows = false := Bool.eq_false_iff.mpr fun htb => hex ⟨p, hp, htb, heq⟩
        have hf := (hdisj_fin Bm hBm e he' p hp).2.2 hnb
        rw [heq, hce_sym] at hf; cases hf
      · simp only [AbsProjEntry.containsSym, beq_iff_eq] at hce_sym
        exact False.elim (hex ⟨(ℓ₀, σ₀, ty), hos₀, htb, hce_sym.symm⟩)
  have hbind_lift : ∀ {s τ₀}, (Γ_ext.get? s = Γ.get? s) → (∀ τ_s, valsB_ext s τ_s = vals_symB s τ_s) →
      SymBindingCoherent env ctx bridge Γ vals_symB s τ₀ → SymBindingCoherent env ctx bridge Γ_ext valsB_ext s τ₀ := by
    intro s τ₀ hgf hvf hbc; rcases hbc with ⟨H, hres, a_hi, a_l1, ⟨b, hb, hH, hv⟩, hval, hrel_b⟩ |
        ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, ⟨b, hb, hH, hv⟩, h1, h2, hlen, hca, hrel_b⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, ⟨b, hgf.trans hb, hH, hv⟩, (hvf τ₀).trans hval, hrel_b⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, ⟨b, hgf.trans hb, hH, hv⟩,
        (hvf (.slice el)).trans h1, (hvf (.array el len)).trans h2, hlen, hca, hrel_b⟩
  refine ⟨fun s hs τ => ?_, fun ℓ ty hst => ?_, fun σ e hc hg => ?_⟩
  · by_cases hex : ∃ p ∈ outSyms, p.2.1 = s
    · obtain ⟨p, hp, rfl⟩ := hex; rw [hvalsB_ext_out p hp τ, hvalsB_base_out p hp τ]
    · have hne : ∀ p ∈ outSyms, p.2.1 ≠ s := fun p hp he => hex ⟨p, hp, he⟩
      have hs₀ : s ∈ Ω.allSyms := (dag_fin_allSyms_sub hA_mem hrel s hs).elim id fun ⟨p, hp, he⟩ => absurd he (hne p hp)
      rw [hvalsB_ext_orig s hs₀ τ, hvalsB_base_other s hne τ, hsb.1 s hs₀ τ, hpres_vals s τ hne]
  · rw [hvalsB_stat, hstat_Γ]; exact hsb.2.1 ℓ ty (by simpa only [SymState.getStaticLoan?, SymState.removeParentAll, hst_eq] using hst)
  · rcases hsymB_orig σ hc with ⟨hcsB, hne_b⟩ | ⟨os, hos, htb, rfl⟩
    · have hg₀ : Γ_symB.get? σ = some e := (hΓ_symB_off σ fun p hp => hne_b p (List.mem_filter.mp hp).1).symm.trans hg
      have hb₀ := hsb.2.2 σ e hcsB hg₀
      refine ⟨fun s τ₀ hty => ?_, fun s τ₀ hty => ?_⟩
      · have hcs := ed_containsSym_of_symValContainsSymTy hty
        have hne_s : ∀ p ∈ outSyms, p.2.1 ≠ s := fun p hp heq => by
          have := (hfresh_retired_syms p hp σ e hg₀).1; rw [heq, hcs] at this; cases this
        have hΓ_s := (hvalsB_ext_leaf σ e hcsB hg₀ s τ₀ (Or.inl hcs)).2.trans (hΓ_fin_other s hne_s)
        exact hbind_lift hΓ_s (fun τ_s => ((hvalsB_ext_leaf σ e hcsB hg₀ s τ_s (Or.inl hcs)).1).trans (hvalsB_base_other s hne_s τ_s)) (hb₀.1 s τ₀ hty)
      · have hcp := e.inner.containsPlainSym_of_ContainsPlainSymTy hty
        have hne_s : ∀ p ∈ outSyms, p.2.1 ≠ s := fun p hp heq => absurd (heq ▸ hty) ((hfresh_retired_syms p hp σ e hg₀).2 τ₀)
        have hΓ_s := (hvalsB_ext_leaf σ e hcsB hg₀ s τ₀ (Or.inr hcp)).2.trans (hΓ_fin_other s hne_s)
        exact hbind_lift hΓ_s (fun τ_s => ((hvalsB_ext_leaf σ e hcsB hg₀ s τ_s (Or.inr hcp)).1).trans (hvalsB_base_other s hne_s τ_s)) (hb₀.2 s τ₀ hty)
    · obtain ⟨e', hg', hbc⟩ := hΓ_symB_nested os hos htb; rw [hg] at hg'; cases hg'
      exact ⟨fun s τ₀ hty => hbc s τ₀ (Or.inl hty),
        fun s τ₀ hty => hbc s τ₀ (Or.inr (ed_symBInnerContainsSymTy_iff_containsPlainSymTy.mpr hty))⟩
theorem dag_ownLocalSlots_pres
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    {Γ Γ_ext : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv} (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hΓ_loc : ∀ s ∈ Ω.allSyms, (∀ p ∈ outSyms, p.2.1 ≠ s) → Γ_ext.get? s = Γ.get? s)
    (hΓ_symB_off : ∀ σ, (∀ p ∈ outSyms.filter (·.2.2.hasBorrows), p.2.1 ≠ σ) → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hΓ_leaf : ∀ σ e, Ω.containsSymB σ → Γ_symB.get? σ = some e →
      ∀ s, (e.valSym.containsSym s = true ∨ e.inner.containsPlainSym s = true) → Γ_ext.get? s = Γ.get? s) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots env L Γ_ext Γ_symB' S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc (Ω_mid.removeParentAll aid) := by
  have hloc := (ed_release_locals_staticLoans_eq hrel).1
  dsimp only [SymState.removeAbs] at hloc
  have hlocs_eq : OwnLocalSlots env L Γ_ext Γ_symB' S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc (Ω_mid.removeParentAll aid) =
      OwnLocalSlots env L Γ_ext Γ_symB' S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
    unfold OwnLocalSlots; simp only [SymState.removeParentAll, hloc]
  rw [hlocs_eq]
  refine (OwnLocalSlots_congr_ctx env γt γf fr localTy? localPty? argCount dropRoot? llbcLoc Ω
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun x s hx σ hs => ?_)
    (fun x v hx σ hs => (hΓ_symB_off σ fun p hp heq => ed_release_outSyms_disj_local hrel
      (by simpa [SymState.removeAbs, SymState.getLocal?] using hx) (os_val_containsSym_of_containsSymB v hs) p (List.mem_filter.mp hp).1 heq).symm)
    (fun x v hx σ e hs hgB => ?_) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
  · cases s with | dead _ => simp [LocalSlot.containsSym] at hs | live v =>
      exact (hΓ_loc σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, v, hx, hs⟩))
        (ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx) hs)).symm
  · refine ⟨fun _ _ => rfl, fun σ' hcs' => ?_, fun _ _ => rfl⟩
    exact (hΓ_leaf σ e (Or.inl ⟨x, v, hx, hs⟩) hgB σ' hcs').symm
end DagEndFireHelpers
end Aeneas.IrisWP
