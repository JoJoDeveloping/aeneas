import Proofs.Aeneas.Sym.StateWF.SymEvalStmtsWF
import Proofs.Aeneas.Sym.StateWF.FinalSymWF

/-!
# Top-Level `StateWF` Soundness Glue (`Aeneas.Sym.StateWF.NestedAndDagWF`)

Closes Wave-2A `M26` (Barrier `B2`) on top of `SymEvalStmtsWF` and `FinalSymWF`:

1. **Section 1 — Call-Destination Loan/Borrow-Freeness (`callDestNoLB_of_call`)**:
   - Introduces `ValBotReplaced` / `StateBotReplaced` monotone `.bot`-replacement relations.
   - Proves that `EvalPlaceExpr`, `EvalOperand`, `EvalOperands`, and `CallSiteAbsMatch`
     (`hpost_loc`, `hpost_anon`) preserve `StateBotReplaced`, and that `ResolvePlace` reads
     under `StateBotReplaced` preserve `hasNoLoansOrBorrows = true`, unconditionally
     discharging `SymEvalStepHyps.callDestNoLB` for every valid `SymEval.call` derivation.
2. **Section 2 — Discharge of `EvalRvalWFHyp` & `CallSiteAbsMatchWFHyp` Sub-Obligations**:
   - Discharges `.Ref _ .Shared` (`refSharedAlloc`/`refSharedReuse`/`refSharedStatic`),
     `.Ref _ .Mut`/`.UniqueImmutable`/`.TwoPhaseMut`, `.Ref _ .Shallow`/`.Fake`,
     `unaryScalar`, `boxDerefTransmute`, `binaryScalar`, `binaryChecked`, `discriminant*`,
     and `len*` unconditionally at `pending = []`.
   - Proves `CallArgsNoExtSharedUnfold` & `CallArgsSymBRegionMatch` lifting to full
     `CallSiteAbsMatchWFHyp`, discharging all non-`.sharedUnfold` `ext.shrLoans` checks
     via `StateWFWithPending.countingWF.shrBacked`.
3. **Section 3 — Residual `SymEvalStepResidualHyps` & `SymEval.stateWF_reaches_of_residual`**:
   - Full 29-constructor `SymEval` reachability and abort/loop-free exit `StateWF` theorems
     with `callDestNoLB` completely eliminated.
4. **Section 4 — Top-Level `BorrowChecksCharonGen` & `BorrowChecksDropGlue` `StateWF` Theorems**:
   - `BorrowChecksCharonGen.initStateWF`, `BorrowChecksCharonGen.exitStateWF_reaches`,
     `BorrowChecksCharonGen.exitStateWF`, `BorrowChecksDropGlue.initStateWF`,
     `BorrowChecksDropGlue.initStateWF_canonical`, `BorrowChecksDropGlue.exitStateWF`, and
     `BorrowChecksDropGlue.exitStateWF_canonical`.
5. **Section 5 — Kernel-Checked End-to-End Sanity Canaries (`0` banned tokens)**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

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

/-! ## Section 1: Call-Destination Loan/Borrow-Freeness (`callDestNoLB_of_call`) -/

section CallDestNoLB

/-- Pointwise relation `ValBotReplaced v_after v_before` capturing that `v_after` is obtained
    from `v_before` by replacing zero or more subvalues with `.bot _` placeholders. -/
inductive ValBotReplaced : SymVal → SymVal → Prop where
  | bot (ty : SymTy) (v : SymVal) : ValBotReplaced (.bot ty) v
  | refl (v : SymVal) : ValBotReplaced v v
  | box {w v : SymVal} (h : ValBotReplaced w v) : ValBotReplaced (.box w) (.box v)
  | borrowMut {ℓ : LLBC.Loan} {w v : SymVal} (h : ValBotReplaced w v) :
      ValBotReplaced (.borrowMut ℓ w) (.borrowMut ℓ v)
  | loanShr {ℓ : LLBC.Loan} {w v : SymVal} (h : ValBotReplaced w v) :
      ValBotReplaced (.loanShr ℓ w) (.loanShr ℓ v)
  | tuple {ws vs : List SymVal} (h : List.Forall₂ ValBotReplaced ws vs) :
      ValBotReplaced (.tuple ws) (.tuple vs)
  | variant {tid : TypeDeclId} {vid : VariantId} {disc : Int} {ws vs : List SymVal}
      (h : List.Forall₂ ValBotReplaced ws vs) :
      ValBotReplaced (.variant tid vid disc ws) (.variant tid vid disc vs)
  | array {elemTy : SymTy} {ws vs : List SymVal} (h : List.Forall₂ ValBotReplaced ws vs) :
      ValBotReplaced (.array elemTy ws) (.array elemTy vs)
  | slice {elemTy : SymTy} {ws vs : List SymVal} (h : List.Forall₂ ValBotReplaced ws vs) :
      ValBotReplaced (.slice elemTy ws) (.slice elemTy vs)

private theorem ValBotReplaced.trans :
    ∀ {v₃ v₂ v₁ : SymVal}, ValBotReplaced v₃ v₂ → ValBotReplaced v₂ v₁ → ValBotReplaced v₃ v₁
  | _, _, _, .bot ty _, _ => .bot ty _
  | _, _, _, .refl _, h => h
  | _, _, _, h, .refl _ => h
  | _, _, _, .box h₁, .box h₂ => .box (h₁.trans h₂)
  | _, _, _, .borrowMut h₁, .borrowMut h₂ => .borrowMut (h₁.trans h₂)
  | _, _, _, .loanShr h₁, .loanShr h₂ => .loanShr (h₁.trans h₂)
  | _, _, _, .tuple h₁, .tuple h₂ => .tuple (forall₂_trans h₁ h₂)
  | _, _, _, .variant h₁, .variant h₂ => .variant (forall₂_trans h₁ h₂)
  | _, _, _, .array h₁, .array h₂ => .array (forall₂_trans h₁ h₂)
  | _, _, _, .slice h₁, .slice h₂ => .slice (forall₂_trans h₁ h₂)
where
  forall₂_trans : ∀ {l₃ l₂ l₁ : List SymVal},
      List.Forall₂ ValBotReplaced l₃ l₂ → List.Forall₂ ValBotReplaced l₂ l₁ →
      List.Forall₂ ValBotReplaced l₃ l₁
    | [], [], [], .nil, .nil => .nil
    | _ :: _, _ :: _, _ :: _, .cons a₁ t₁, .cons a₂ t₂ =>
      .cons (ValBotReplaced.trans a₁ a₂) (forall₂_trans t₁ t₂)

mutual
  theorem ValBotReplaced.hasNoLoansOrBorrows :
      ∀ {w v : SymVal}, ValBotReplaced w v → v.hasNoLoansOrBorrows = true → w.hasNoLoansOrBorrows = true
    | .bot _, _, .bot _ _, _ => by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
    | _, _, .refl _, hv => hv
    | .box w, .box v, .box h, hv => by
      have hv' : v.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hv
      simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h.hasNoLoansOrBorrows hv'
    | .borrowMut _ _, .borrowMut _ _, .borrowMut _, hv => by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hv
    | .loanShr _ _, .loanShr _ _, .loanShr _, hv => by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hv
    | .tuple ws, .tuple vs, .tuple hlist, hv
    | .variant _ _ _ ws, .variant _ _ _ vs, .variant hlist, hv
    | .array _ ws, .array _ vs, .array hlist, hv
    | .slice _ ws, .slice _ vs, .slice hlist, hv => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
        Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hv ⊢
      have hmem := forall₂_hasNoLoansOrBorrows hlist (fun y hy => by
        simp [SymVal.hasNoLoansOrBorrows, hv.1 ⟨y, hy⟩, hv.2 ⟨y, hy⟩])
      refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩
      · have h0 := hmem w hw; simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at h0; exact Bool.ne_true_of_eq_false h0.1
      · have h0 := hmem w hw; simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at h0; exact Bool.ne_true_of_eq_false h0.2

  private theorem forall₂_hasNoLoansOrBorrows :
      ∀ {xs ys : List SymVal}, List.Forall₂ ValBotReplaced xs ys →
        (∀ y ∈ ys, y.hasNoLoansOrBorrows = true) → ∀ x ∈ xs, x.hasNoLoansOrBorrows = true
    | [], [], .nil, _, _, hx => by cases hx
    | _ :: _, _ :: _, .cons ha htl, hy, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha.hasNoLoansOrBorrows (hy _ (.head _))
      · exact forall₂_hasNoLoansOrBorrows htl (fun y hy' => hy y (.tail _ hy')) x hx'
end

private theorem valBotReplaced_list_refl : ∀ (xs : List SymVal), List.Forall₂ ValBotReplaced xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (valBotReplaced_list_refl xs)

private theorem ValBotReplaced.plug (C : SymValCtx) {w v : SymVal} (h : ValBotReplaced w v) :
    ValBotReplaced (C.plug w) (C.plug v) := by
  induction C with
  | hole => exact h
  | box _ ih => exact .box ih
  | borrowMut _ _ ih => exact .borrowMut ih
  | loanShr _ _ ih => exact .loanShr ih
  | tuple pre _ post ih =>
    exact .tuple (List.Forall₂.append (valBotReplaced_list_refl pre) (.cons ih (valBotReplaced_list_refl post)))
  | variant _ _ _ pre _ post ih =>
    exact .variant (List.Forall₂.append (valBotReplaced_list_refl pre) (.cons ih (valBotReplaced_list_refl post)))
  | array _ pre _ post ih =>
    exact .array (List.Forall₂.append (valBotReplaced_list_refl pre) (.cons ih (valBotReplaced_list_refl post)))
  | slice _ pre _ post ih =>
    exact .slice (List.Forall₂.append (valBotReplaced_list_refl pre) (.cons ih (valBotReplaced_list_refl post)))

/-- State-level `.bot`-replacement monotonicity across `locals` and `anons`. -/
def StateBotReplaced (Ω₂ Ω₁ : SymState) : Prop :=
  (∀ x v₁, Ω₁.getLocal? x = some (.live v₁) →
    ∃ v₂, Ω₂.getLocal? x = some (.live v₂) ∧ ValBotReplaced v₂ v₁) ∧
  (∀ u v₁, Ω₁.getAnon? u = some v₁ →
    ∃ v₂, Ω₂.getAnon? u = some v₂ ∧ ValBotReplaced v₂ v₁)

theorem StateBotReplaced.refl (Ω : SymState) : StateBotReplaced Ω Ω :=
  ⟨fun _ v hx => ⟨v, hx, .refl v⟩, fun _ v hu => ⟨v, hu, .refl v⟩⟩

theorem StateBotReplaced.trans {Ω₃ Ω₂ Ω₁ : SymState}
    (h₂ : StateBotReplaced Ω₃ Ω₂) (h₁ : StateBotReplaced Ω₂ Ω₁) : StateBotReplaced Ω₃ Ω₁ :=
  ⟨fun x v₁ hx₁ => let ⟨v₂, hx₂, hr₁⟩ := h₁.1 x v₁ hx₁; let ⟨v₃, hx₃, hr₂⟩ := h₂.1 x v₂ hx₂; ⟨v₃, hx₃, hr₂.trans hr₁⟩,
   fun u v₁ hu₁ => let ⟨v₂, hu₂, hr₁⟩ := h₁.2 u v₁ hu₁; let ⟨v₃, hu₃, hr₂⟩ := h₂.2 u v₂ hu₂; ⟨v₃, hu₃, hr₂.trans hr₁⟩⟩

theorem StateBotReplaced.of_write?_bot {Ω Ω' : SymState} {h : SymHole} {ty : SymTy}
    (hw : h.write? Ω (.bot ty) = some Ω') : StateBotReplaced Ω' Ω := by
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hw
    cases hg : Ω.getLocal? x <;> simp only [hg] at hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hw <;> try contradiction
    rename_i vx
    split at hw <;> try contradiction
    rename_i hex
    obtain ⟨v_old, hv_old⟩ := Option.isSome_iff_exists.mp hex
    have hplug := SymValCtx.extract?_eq_some_iff.mp hv_old; injection hw with hw_eq; subst hw_eq
    refine ⟨fun y v₁ hy => ?_, fun u v₁ hu => ⟨v₁, hu, .refl v₁⟩⟩
    by_cases hyx : y = x
    · subst hyx; rw [hg] at hy; injection hy with h1; injection h1 with hv1; subst hv1
      exact ⟨C.plug (.bot ty), SymState.getLocal?_setLocal_self Ω y _, by rw [hplug]; exact (ValBotReplaced.bot ty v_old).plug C⟩
    · exact ⟨v₁, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)], .refl v₁⟩
  | anonHole u C =>
    simp only [SymHole.write?] at hw
    cases hg : Ω.getAnon? u <;> simp only [hg] at hw <;> try contradiction
    rename_i vu
    split at hw <;> try contradiction
    rename_i hex
    obtain ⟨v_old, hv_old⟩ := Option.isSome_iff_exists.mp hex
    have hplug := SymValCtx.extract?_eq_some_iff.mp hv_old; injection hw with hw_eq; subst hw_eq
    refine ⟨fun y v₁ hy => ⟨v₁, hy, .refl v₁⟩, fun u' v₁ hu => ?_⟩
    by_cases huu : u' = u
    · subst huu; rw [hg] at hu; injection hu with hv1; subst hv1
      exact ⟨C.plug (.bot ty), SymState.getAnon?_setAnon_self Ω u' _, by rw [hplug]; exact (ValBotReplaced.bot ty v_old).plug C⟩
    · exact ⟨v₁, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)], .refl v₁⟩

private theorem stateBotReplaced_evalRangeAt {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it},
        EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it → StateBotReplaced Ω' Ω) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {op v τ it},
        EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it → StateBotReplaced Ω' Ω)
  | 0 => ⟨(fun h => by cases h), (fun {s₀ s₁ Ω Ω' op v τ it} h => by
      cases h with
      | copy _ hexpr => cases hexpr
      | copyStatic hexpr => cases hexpr
      | copyDynStatic hexpr => cases hexpr
      | move _ hexpr => cases hexpr
      | _ => exact StateBotReplaced.refl _)⟩
  | n + 1 =>
    have hPlace : ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it},
        EvalPlaceExprAtRange krate ctx sglob opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω' it → StateBotReplaced Ω' Ω := by
      intro s₀ s₁ Ω Ω' pl sp it hpl
      induction hpl with
      | «local» _ _ _ _ | global _ _ _ _ _ => exact StateBotReplaced.refl _
      | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
      | index _ hidx _ ih =>
        have h1 : StateBotReplaced _ _ := (@stateBotReplaced_evalRangeAt Eff krate opaqueAdts fd ctx sglob n).2 hidx
        exact h1.trans ih
      | subslice _ hfrom hto _ _ ih =>
        have h1 : StateBotReplaced _ _ := (@stateBotReplaced_evalRangeAt Eff krate opaqueAdts fd ctx sglob n).2 hfrom
        have h2 : StateBotReplaced _ _ := (@stateBotReplaced_evalRangeAt Eff krate opaqueAdts fd ctx sglob n).2 hto
        exact h2.trans (h1.trans ih)
    ⟨hPlace, (fun {s₀ s₁ Ω Ω' op v τ it} hop => by
      cases hop with
      | copy _ hexpr => exact hPlace hexpr
      | copyStatic hexpr => exact hPlace hexpr
      | copyDynStatic hexpr => exact hPlace hexpr
      | move _ hexpr _ _ _ _ _ _ _ _ _ _ _ hwrite _ =>
        exact (StateBotReplaced.of_write?_bot hwrite).trans (hPlace hexpr)
      | _ => exact StateBotReplaced.refl _)⟩

theorem EvalOperands.stateBotReplaced {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {ops vs τs it}
    (h : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it) :
    StateBotReplaced Ω' Ω := by
  rcases h with ⟨_, _, hle, hr⟩
  clear hle
  induction hr with
  | nil => exact StateBotReplaced.refl _
  | single hop =>
    obtain ⟨n, hn⟩ := hop
    exact (stateBotReplaced_evalRangeAt n).2 hn
  | cons hop _ _ _ ih =>
    obtain ⟨n, hn⟩ := hop
    exact ih.trans ((stateBotReplaced_evalRangeAt n).2 hn)

private theorem forall₂_getElem_of_eq_len {l₂ l₁ : List SymVal}
    (hfa : List.Forall₂ ValBotReplaced l₂ l₁) (pre₂ pre₁ post₂ post₁ : List SymVal)
    (f₂ f₁ : SymVal) (hl₂ : l₂ = pre₂ ++ f₂ :: post₂) (hl₁ : l₁ = pre₁ ++ f₁ :: post₁)
    (hlen : pre₂.length = pre₁.length) : ValBotReplaced f₂ f₁ := by
  subst hl₂ hl₁
  have aux : ∀ (p₂ p₁ s₂ s₁ : List SymVal), p₂.length = p₁.length →
      List.Forall₂ ValBotReplaced (p₂ ++ f₂ :: s₂) (p₁ ++ f₁ :: s₁) → ValBotReplaced f₂ f₁ := by
    intro p₂ p₁ s₂ s₁ hl h
    induction p₂ generalizing p₁ with
    | nil =>
      cases p₁ with
      | nil => cases h with | cons ha _ => exact ha
      | cons _ _ => simp at hl
    | cons a p₂' ih =>
      cases p₁ with
      | nil => simp at hl
      | cons b p₁' =>
        simp only [List.cons_append] at h
        cases h with | cons _ htl => exact ih p₁' (by simpa using hl) htl
  exact aux pre₂ pre₁ post₂ post₁ hlen hfa

private theorem symPlace_push_inj {p₁ p₂ : SymPlace} {e₁ e₂ : SymProjElem}
    (h : p₁.push e₁ = p₂.push e₂) : p₁ = p₂ ∧ e₁ = e₂ := by
  rcases p₁ with ⟨r₁, l₁⟩; rcases p₂ with ⟨r₂, l₂⟩
  simp only [SymPlace.push, SymPlace.mk.injEq] at h
  have hr : r₁ = r₂ := h.1
  have hl := List.append_inj' h.2 rfl
  subst hr; simp only [List.cons.injEq, and_true] at hl; exact ⟨congrArg (SymPlace.mk r₁) hl.1, hl.2⟩

private theorem ValBotReplaced.inv_tuple {pre₂ pre₁ post₂ post₁ : List SymVal} {f₂ f₁ : SymVal}
    (h : ValBotReplaced (.tuple (pre₂ ++ f₂ :: post₂)) (.tuple (pre₁ ++ f₁ :: post₁)))
    (hl : pre₂.length = pre₁.length) : ValBotReplaced f₂ f₁ := by
  have aux : ∀ {w v : SymVal}, ValBotReplaced w v → ∀ p₂ p₁ s₂ s₁,
      w = .tuple (p₂ ++ f₂ :: s₂) → v = .tuple (p₁ ++ f₁ :: s₁) → p₂.length = p₁.length → ValBotReplaced f₂ f₁ := by
    intro w v h; cases h with
    | refl _ => intro _ _ _ _ hw hv hl'; rw [hw] at hv; injection hv with e; injection (List.append_inj e hl').2 with hf; rw [hf]; exact .refl _
    | tuple hfa => intro _ _ _ _ hw hv hl'; cases hw; cases hv; exact forall₂_getElem_of_eq_len hfa _ _ _ _ _ _ rfl rfl hl'
    | _ => intro _ _ _ _ hw _; cases hw
  exact aux h pre₂ pre₁ post₂ post₁ rfl rfl hl

private theorem ValBotReplaced.inv_variant {tid₂ tid₁ : TypeDeclId} {vid₂ vid₁ : VariantId} {d₂ d₁ : Int}
    {pre₂ pre₁ post₂ post₁ : List SymVal} {f₂ f₁ : SymVal}
    (h : ValBotReplaced (.variant tid₂ vid₂ d₂ (pre₂ ++ f₂ :: post₂)) (.variant tid₁ vid₁ d₁ (pre₁ ++ f₁ :: post₁)))
    (hl : pre₂.length = pre₁.length) : ValBotReplaced f₂ f₁ := by
  have aux : ∀ {w v : SymVal}, ValBotReplaced w v → ∀ p₂ p₁ s₂ s₁,
      w = .variant tid₂ vid₂ d₂ (p₂ ++ f₂ :: s₂) → v = .variant tid₁ vid₁ d₁ (p₁ ++ f₁ :: s₁) →
      p₂.length = p₁.length → ValBotReplaced f₂ f₁ := by
    intro w v h; cases h with
    | refl _ => intro _ _ _ _ hw hv hl'; rw [hw] at hv; injection hv with _ _ _ e; injection (List.append_inj e hl').2 with hf; rw [hf]; exact .refl _
    | variant hfa => intro _ _ _ _ hw hv hl'; cases hw; cases hv; exact forall₂_getElem_of_eq_len hfa _ _ _ _ _ _ rfl rfl hl'
    | _ => intro _ _ _ _ hw _; cases hw
  exact aux h pre₂ pre₁ post₂ post₁ rfl rfl hl

private theorem ValBotReplaced.inv_array {ty₂ ty₁ : SymTy} {pre₂ pre₁ post₂ post₁ : List SymVal} {f₂ f₁ : SymVal}
    (h : ValBotReplaced (.array ty₂ (pre₂ ++ f₂ :: post₂)) (.array ty₁ (pre₁ ++ f₁ :: post₁)))
    (hl : pre₂.length = pre₁.length) : ValBotReplaced f₂ f₁ := by
  have aux : ∀ {w v : SymVal}, ValBotReplaced w v → ∀ p₂ p₁ s₂ s₁,
      w = .array ty₂ (p₂ ++ f₂ :: s₂) → v = .array ty₁ (p₁ ++ f₁ :: s₁) → p₂.length = p₁.length → ValBotReplaced f₂ f₁ := by
    intro w v h; cases h with
    | refl _ => intro _ _ _ _ hw hv hl'; rw [hw] at hv; injection hv with _ e; injection (List.append_inj e hl').2 with hf; rw [hf]; exact .refl _
    | array hfa => intro _ _ _ _ hw hv hl'; cases hw; cases hv; exact forall₂_getElem_of_eq_len hfa _ _ _ _ _ _ rfl rfl hl'
    | _ => intro _ _ _ _ hw _; cases hw
  exact aux h pre₂ pre₁ post₂ post₁ rfl rfl hl

private theorem ValBotReplaced.inv_slice {ty₂ ty₁ : SymTy} {pre₂ pre₁ post₂ post₁ : List SymVal} {f₂ f₁ : SymVal}
    (h : ValBotReplaced (.slice ty₂ (pre₂ ++ f₂ :: post₂)) (.slice ty₁ (pre₁ ++ f₁ :: post₁)))
    (hl : pre₂.length = pre₁.length) : ValBotReplaced f₂ f₁ := by
  have aux : ∀ {w v : SymVal}, ValBotReplaced w v → ∀ p₂ p₁ s₂ s₁,
      w = .slice ty₂ (p₂ ++ f₂ :: s₂) → v = .slice ty₁ (p₁ ++ f₁ :: s₁) → p₂.length = p₁.length → ValBotReplaced f₂ f₁ := by
    intro w v h; cases h with
    | refl _ => intro _ _ _ _ hw hv hl'; rw [hw] at hv; injection hv with _ e; injection (List.append_inj e hl').2 with hf; rw [hf]; exact .refl _
    | slice hfa => intro _ _ _ _ hw hv hl'; cases hw; cases hv; exact forall₂_getElem_of_eq_len hfa _ _ _ _ _ _ rfl rfl hl'
    | _ => intro _ _ _ _ hw _; cases hw
  exact aux h pre₂ pre₁ post₂ post₁ rfl rfl hl

private theorem ValBotReplaced.array_len_eq : ∀ {w v : SymVal}, ValBotReplaced w v →
    ∀ ty₂ ty₁ xs₂ xs₁, w = .array ty₂ xs₂ → v = .array ty₁ xs₁ → xs₂.length = xs₁.length
  | _, _, .refl _ => fun _ _ _ _ hw hv => by rw [hw] at hv; cases hv; rfl
  | _, _, .array hfa => fun _ _ _ _ hw hv => by cases hw; cases hv; exact hfa.length_eq
  | _, _, .bot _ _ | _, _, .box _ | _, _, .borrowMut _ | _, _, .loanShr _
  | _, _, .tuple _ | _, _, .variant _ | _, _, .slice _ => fun _ _ _ _ hw _ => by cases hw

private theorem ValBotReplaced.slice_len_eq : ∀ {w v : SymVal}, ValBotReplaced w v →
    ∀ ty₂ ty₁ xs₂ xs₁, w = .slice ty₂ xs₂ → v = .slice ty₁ xs₁ → xs₂.length = xs₁.length
  | _, _, .refl _ => fun _ _ _ _ hw hv => by rw [hw] at hv; cases hv; rfl
  | _, _, .slice hfa => fun _ _ _ _ hw hv => by cases hw; cases hv; exact hfa.length_eq
  | _, _, .bot _ _ | _, _, .box _ | _, _, .borrowMut _ | _, _, .loanShr _
  | _, _, .tuple _ | _, _, .variant _ | _, _, .array _ => fun _ _ _ _ hw _ => by cases hw

private theorem resolvePlace_read?_botReplaced_aux {Ω₁ Ω₂ : SymState}
    (hbot : StateBotReplaced Ω₂ Ω₁) :
    ∀ {sp₂ sp₁ : SymPlace} {h₂ h₁ : SymHole} {v₂ v₁ : SymVal},
      ResolvePlace Ω₂ sp₂ h₂ → sp₂ = sp₁ →
      ResolvePlace Ω₁ sp₁ h₁ →
      h₂.read? Ω₂ = some v₂ →
      h₁.read? Ω₁ = some v₁ →
      ValBotReplaced v₂ v₁ := by
  intro sp₂ sp₁ h₂ h₁ v₂ v₁ hr₂ hsp hr₁
  have hloc_absurd : ∀ {p : SymPlace} {e : SymProjElem} {x : LocalId},
      p.push e = SymPlace.ofLocal x → False := fun h => by
    have := congrArg SymPlace.proj h; simp [SymPlace.push, SymPlace.ofLocal] at this
  induction hr₂ generalizing sp₁ h₁ v₂ v₁ with
  | @loc x vₓ hl₂ =>
    cases hr₁ with
    | loc _ =>
      intro hread₂ hread₁; injection hsp with hx; injection hx with hx'; subst hx'
      dsimp only [SymHole.read?] at hread₂ hread₁; rw [hl₂] at hread₂
      cases hg₁ : Ω₁.getLocal? x with
      | none => simp [hg₁] at hread₁
      | some s₁ => cases s₁ with
        | dead _ => simp [hg₁] at hread₁
        | live v₁' =>
          simp only [hg₁, SymValCtx.extract?, Option.some.injEq] at hread₁ hread₂
          subst hread₂; subst hread₁
          obtain ⟨v₂', hl₂', hrepl⟩ := hbot.1 x v₁' hg₁; rw [hl₂] at hl₂'; cases hl₂'; exact hrepl
    | _ => exact False.elim (hloc_absurd hsp.symm)
  | @fieldTuple p h₂' fid pre₂ post₂ f₂ hp₂ hread₂' hfid₂ ih =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @fieldTuple p₁ h₁' fid₁ pre₁ post₁ f₁ hp₁ hread₁' hfid₁ =>
      intro hread₂ hread₁
      obtain ⟨rfl, he⟩ := symPlace_push_inj hsp; cases he
      have hf2 : v₂ = f₂ := by rw [SymHole.read?_comp, hread₂'] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = f₁ := by rw [SymHole.read?_comp, hread₁'] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      subst hf2 hf1; exact (ih rfl hp₁ hread₂' hread₁').inv_tuple (hfid₂.trans hfid₁.symm)
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)
  | @fieldVariant p h₂' tyId₂ vid₂ disc₂ fid₂ pre₂ post₂ f₂ hp₂ hread₂' hfid₂ ih =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @fieldVariant p₁ h₁' tyId₁ vid₁ disc₁ fid₁ pre₁ post₁ f₁ hp₁ hread₁' hfid₁ =>
      intro hread₂ hread₁
      obtain ⟨rfl, he⟩ := symPlace_push_inj hsp; cases he
      have hf2 : v₂ = f₂ := by rw [SymHole.read?_comp, hread₂'] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = f₁ := by rw [SymHole.read?_comp, hread₁'] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      subst hf2 hf1; exact (ih rfl hp₁ hread₂' hread₁').inv_variant (hfid₂.trans hfid₁.symm)
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)
  | @indexArray p h₂' elemTy₂ idx₂ fromEnd₂ pre₂ post₂ e₂ hp₂ hread₂' hidx₂ ih =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @indexArray p₁ h₁' elemTy₁ idx₁ fromEnd₁ pre₁ post₁ e₁ hp₁ hread₁' hidx₁ =>
      intro hread₂ hread₁; obtain ⟨rfl, he⟩ := symPlace_push_inj hsp; cases he
      have hmid := ih rfl hp₁ hread₂' hread₁'
      have hf2 : v₂ = e₂ := by rw [SymHole.read?_comp, hread₂'] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = e₁ := by rw [SymHole.read?_comp, hread₁'] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      have hlen : pre₂.length = pre₁.length := by
        have heq := hmid.array_len_eq _ _ _ _ rfl rfl
        simp only [List.length_append, List.length_cons] at heq
        rw [show pre₂.length + 1 + post₂.length = pre₁.length + 1 + post₁.length by omega, hidx₁, Option.some.injEq] at hidx₂
        exact hidx₂.symm
      subst hf2 hf1; exact hmid.inv_array hlen
    | @indexSlice p₁ h₁' _ _ _ _ _ _ hp₁ hread₁' _ =>
      intro _ _; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp; cases ih rfl hp₁ hread₂' hread₁'
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)
  | @indexSlice p h₂' elemTy₂ idx₂ fromEnd₂ pre₂ post₂ e₂ hp₂ hread₂' hidx₂ ih =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @indexSlice p₁ h₁' elemTy₁ idx₁ fromEnd₁ pre₁ post₁ e₁ hp₁ hread₁' hidx₁ =>
      intro hread₂ hread₁; obtain ⟨rfl, he⟩ := symPlace_push_inj hsp; cases he
      have hmid := ih rfl hp₁ hread₂' hread₁'
      have hf2 : v₂ = e₂ := by rw [SymHole.read?_comp, hread₂'] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = e₁ := by rw [SymHole.read?_comp, hread₁'] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      have hlen : pre₂.length = pre₁.length := by
        have heq := hmid.slice_len_eq _ _ _ _ rfl rfl
        simp only [List.length_append, List.length_cons] at heq
        rw [show pre₂.length + 1 + post₂.length = pre₁.length + 1 + post₁.length by omega, hidx₁, Option.some.injEq] at hidx₂
        exact hidx₂.symm
      subst hf2 hf1; exact hmid.inv_slice hlen
    | @indexArray p₁ h₁' _ _ _ _ _ _ hp₁ hread₁' _ =>
      intro _ _; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp; cases ih rfl hp₁ hread₂' hread₁'
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)
  | @derefMut p h₂' ℓ₂ inner₂ hp₂ hread₂' ih =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @derefMut p₁ h₁' ℓ₁ inner₁ hp₁ hread₁' =>
      intro hread₂ hread₁; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp
      have hmid := ih rfl hp₁ hread₂' hread₁'
      have hf2 : v₂ = inner₂ := by rw [SymHole.read?_comp, hread₂'] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = inner₁ := by rw [SymHole.read?_comp, hread₁'] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      cases hmid with | refl _ => subst hf2 hf1; exact .refl _ | borrowMut h => subst hf2 hf1; exact h
    | @derefBox p₁ h₁' _ hp₁ hread₁' | @derefBoxPtr p₁ _ h₁' _ _ _ hp₁ hread₁' _ _ =>
      intro _ _; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp; cases ih rfl hp₁ hread₂' hread₁'
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)
  | @derefBox p h₂' inner₂ hp₂ hread₂' ih =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @derefBox p₁ h₁' inner₁ hp₁ hread₁' =>
      intro hread₂ hread₁; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp
      have hmid := ih rfl hp₁ hread₂' hread₁'
      have hf2 : v₂ = inner₂ := by rw [SymHole.read?_comp, hread₂'] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = inner₁ := by rw [SymHole.read?_comp, hread₁'] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      cases hmid with | refl _ => subst hf2 hf1; exact .refl _ | box h => subst hf2 hf1; exact h
    | @derefMut p₁ h₁' _ _ hp₁ hread₁' | @derefBoxPtr p₁ _ h₁' _ _ _ hp₁ hread₁' _ _ =>
      intro _ _; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp; cases ih rfl hp₁ hread₂' hread₁'
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)
  | @derefBoxPtr p bp₂ h₂' h_box₂ ty₂ inner₂ hp₂ hread₂' hbox₂ hreadBox₂ ihp ihBox =>
    cases hr₁ with
    | loc => exact False.elim (hloc_absurd hsp)
    | @derefBoxPtr p₁ bp₁ h₁' h_box₁ ty₁ inner₁ hp₁ hread₁' hbox₁ hreadBox₁ =>
      intro hread₂ hread₁; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp
      have hbp : bp₂ = bp₁ := by cases ihp rfl hp₁ hread₂' hread₁'; rfl
      subst hbp
      have hmid_box := ihBox rfl hbox₁ hreadBox₂ hreadBox₁
      have hf2 : v₂ = inner₂ := by rw [SymHole.read?_comp, hreadBox₂] at hread₂; simpa [SymValCtx.extract?] using hread₂.symm
      have hf1 : v₁ = inner₁ := by rw [SymHole.read?_comp, hreadBox₁] at hread₁; simpa [SymValCtx.extract?] using hread₁.symm
      cases hmid_box with | refl _ => subst hf2 hf1; exact .refl _ | box h => subst hf2 hf1; exact h
    | @derefMut p₁ h₁' _ _ hp₁ hread₁' | @derefBox p₁ h₁' _ hp₁ hread₁' =>
      intro _ _; obtain ⟨rfl, _⟩ := symPlace_push_inj hsp; cases ihp rfl hp₁ hread₂' hread₁'
    | _ => exact absurd (symPlace_push_inj hsp).2 (by simp)

/-- Unconditional discharge of `callDestNoLB` for every `SymEval.call` derivation:
    overwriting `h_destPre` with `.bot τ_dest`, evaluating `c.args` via `EvalOperands`
    (which only performs `.bot` writes), and running `CallSiteAbsMatch` (`hpost_loc`, `hpost_anon`)
    guarantees `w.hasNoLoansOrBorrows = true` at `h_destPost.read? Ω_mid = some w`. -/
theorem callDestNoLB_of_call {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_dest Ω_preArgs Ω_args Ω_mid : SymState} {info : InferredSigSlots}
    {sp_dest : SymPlace} {h_destPre h_destPost : SymHole} {v_old w v_ret : SymVal}
    {τ_dest : SymTy} {args : List Operand} {argVals : List SymVal} {inputTys : List SymTy} {it_args}
    (hresPre : ResolvePlace Ω_dest sp_dest h_destPre)
    (hreadPre : h_destPre.read? Ω_dest = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hdeinit : h_destPre.write? Ω_dest (.bot τ_dest) = some Ω_preArgs)
    (hargs : EvalOperands krate opaqueAdts ctx sglob Ω_preArgs args argVals inputTys Ω_args it_args)
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals v_ret)
    (hresPost : ResolvePlace Ω_mid sp_dest h_destPost)
    (hreadPost : h_destPost.read? Ω_mid = some w) :
    w.hasNoLoansOrBorrows = true := by
  have h1 : StateBotReplaced Ω_preArgs Ω_dest := StateBotReplaced.of_write?_bot hdeinit
  have h2 : StateBotReplaced Ω_args Ω_preArgs := hargs.stateBotReplaced
  have h3 : StateBotReplaced Ω_mid Ω_args :=
    ⟨fun x v hx => ⟨v, by simpa [SymState.getLocal?, matchAbs.hpost_loc] using hx, .refl v⟩,
     fun u v hu => ⟨v, by simpa [SymState.getAnon?, matchAbs.hpost_anon] using hu, .refl v⟩⟩
  have hbot : StateBotReplaced Ω_mid Ω_dest := h3.trans (h2.trans h1)
  exact (resolvePlace_read?_botReplaced_aux hbot hresPost rfl hresPre hreadPost hreadPre).hasNoLoansOrBorrows hnoLB

end CallDestNoLB

/-! ## Section 2: Discharge of `EvalRvalWFHyp` & `CallSiteAbsMatchWFHyp` Sub-Obligations -/

section ResidualSubObligations

private theorem containsLoanShr_of_hole_read {Ω : SymState} {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hread : h.read? Ω = some (.loanShr ℓ snap)) : Ω.containsLoanShr ℓ := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i s; cases s <;> simp only at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread
    refine Or.inl ⟨x, _, hx, (mem_shrLoansInVal_iff ℓ _).mp ?_⟩
    rw [hread]; exact (mem_shrLoansInVal_plug C (.loanShr ℓ snap) ℓ).mpr (Or.inr (by simp))
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread
    refine Or.inr (Or.inl ⟨u, _, hu, (mem_shrLoansInVal_iff ℓ _).mp ?_⟩)
    rw [hread]; exact (mem_shrLoansInVal_plug C (.loanShr ℓ snap) ℓ).mpr (Or.inr (by simp))

private theorem containsLoanShr_of_readTarget_loanShr {Ω : SymState} {t : SymReadTarget}
    {ℓ : LLBC.Loan} {snap : SymVal} (ht : t.isHoleTarget = true) (hread : t.read? Ω = some (.loanShr ℓ snap)) :
    Ω.containsLoanShr ℓ := by
  cases t with
  | symHole h => exact containsLoanShr_of_hole_read hread
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hread
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hread <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hread <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hread
    rcases hread with ⟨v_root, hv, hex⟩
    rw [SymValCtx.extract?_eq_some_iff] at hex
    have hmem : ℓ ∈ shrLoansInVal (C.plug (.loanShr ℓ snap)) :=
      (mem_shrLoansInVal_plug C (.loanShr ℓ snap) ℓ).mpr (Or.inr (by simp))
    rw [← hex] at hmem
    refine Or.inr (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩))
    cases e with
    | borrowMut _ _ | loanShr _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] using (mem_shrLoansInVal_iff ℓ _).mp hmem
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem not_mem_extShr_of_loanFresh {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {ℓ : LLBC.Loan}
    (hwf : StateWF krate opaqueAdts ext Ω) (hfr : Ω.LoanFresh ℓ) : ℓ ∉ ext.shrLoans := fun hl => by
  obtain ⟨A, hA, _, hc⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ hl
  exact hfr (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hc⟩)))

/-- Unconditional discharge of `EvalRvalWFHyp` for `.Ref pl .Shared` at `pending = []`. -/
theorem EvalRvalWFHyp.of_refShared {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω_out : SymState} {pl : MiniRust.LLBC.Reg.Place} {v : SymVal} {τ : SymTy} {it}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hrv : EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl .Shared) v τ Ω_out it) :
    EvalRvalWFHyp krate opaqueAdts ctx sglob ext Ω Ω_out [] (.Ref pl .Shared) v := by
  rcases hrv with ⟨_, _, _, hrv⟩
  cases hrv with
  | @refSharedAlloc _ _ _ _ _ _ _ h v_in _ _ ℓ _ hexpr _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh hwrite _ =>
    have hwf₁ := StateWFWithPending.evalPlaceExprRange (pending := []) hwf hexpr
    exact ⟨fun _ _ hm => (by cases hm), fun _ _ _ _ =>
      ⟨containsLoanShr_of_hole_read (SymHole.read?_write?_same hwrite), not_mem_extShr_of_loanFresh hwf₁ hfresh⟩⟩
  | @refSharedReuse _ _ _ _ _ _ t ℓ _ _ _ _ hexpr _ _ ht hread _ _ _ =>
    have hwf₁ := StateWFWithPending.evalPlaceExprRange (pending := []) hwf hexpr
    have hcon := containsLoanShr_of_readTarget_loanShr ht hread
    exact ⟨fun _ _ hm => (by cases hm), fun _ _ _ _ => ⟨hcon, fun hl => hwf₁.countingWF.shrBacked.extShrDisjShr ℓ hl hcon⟩⟩
  | @refSharedStatic _ _ _ _ _ _ gid entry hexpr _ _ _ hstat =>
    have hwf₁ := StateWFWithPending.evalPlaceExprRange (pending := []) hwf hexpr
    have hcon : Ω_out.containsLoanShr entry.loanId := Or.inr (Or.inr (Or.inl (by simp [hstat])))
    exact ⟨fun _ _ hm => (by cases hm), fun _ _ _ _ => ⟨hcon, fun hl => hwf₁.countingWF.shrBacked.extShrDisjShr entry.loanId hl hcon⟩⟩
  | refMut _ hbk => rcases hbk with h | h <;> cases h
  | refFake _ hbk => rcases hbk with h | h <;> cases h

mutual
  /-- Strengthened `CallArgToAbs` bundling non-`ext.shrLoans` `.sharedUnfold` checks and exact
      `.symB` region alignment so eliminations stay strictly `Prop`-indexed. -/
  inductive CallArgToAbsChecked (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (Ω_in : SymState) (ext : ExtSigEnv) :
      SymTy → SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → Prop where
    | plain {τ : SymTy} {v : SymVal}
        (hnoBor : τ.hasBorrows = false) (hnoLB : v.hasNoLoansOrBorrows = true)
        (htym : valMatchesErasedTy krate opaqueAdts v τ = true) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext τ v (fun _ => []) (fun _ => [])
    | tuple {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
        (h : CallArgsToAbsChecked krate opaqueAdts Ω_in ext τs vs A P) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.tuple τs) (.tuple vs) A P
    | box {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        (hbor : τ.hasBorrows = true) (hinner : CallArgToAbsChecked krate opaqueAdts Ω_in ext τ v A P) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.box τ) (.box v) A P
    | pattern {τ : SymTy} {pat : TcbTypePattern} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        (hbor : τ.hasBorrows = true) (hinner : CallArgToAbsChecked krate opaqueAdts Ω_in ext τ v A P) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.pattern τ pat) v A P
    | sharedStatic {τ ty' : SymTy} {ℓ : LLBC.Loan}
        (hnoBor : τ.hasBorrows = false) (heq : τ.eqUpToRegions ty' = true) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.ref .erased τ .Shared) (.borrowShr ℓ ty')
          (fun _ => []) (fun _ => [])
    | shared {ρ : RegionVar} {τ ty' : SymTy} {ℓ : LLBC.Loan}
        (hne : ρ ≠ .erased) (hnoBor : τ.hasBorrows = false) (heq : τ.eqUpToRegions ty' = true) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.ref ρ τ .Shared) (.borrowShr ℓ ty')
          (fun ρ' => if ρ' == ρ then [.borrowShr ℓ τ] else []) (fun _ => [])
    | sharedUnfold {ρ : RegionVar} {τ ty' : SymTy} {ℓ : LLBC.Loan}
        {t_loan : SymReadTarget} {snap : SymVal} {A_inner P_inner : RegionVar → List AbsProjEntry}
        (hne : ρ ≠ .erased) (hbor : τ.hasBorrows = true) (hunf : τ.canUnfoldShared = true)
        (heq : τ.eqUpToRegions ty' = true) (hfind : findLoanShr? Ω_in ℓ = some t_loan)
        (ht : t_loan.isHoleTarget = true) (hread : t_loan.read? Ω_in = some (.loanShr ℓ snap))
        (hsnap : ∀ ℓ' ∈ ext.shrLoans, snap.containsBorrowShrRes ℓ' = false)
        (hloc : ℓ ∉ ext.shrLoans ∨ Ω_in.containsBorrowShrRes ℓ)
        (hinner : CallArgToAbsChecked krate opaqueAdts Ω_in ext τ snap A_inner P_inner) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.ref ρ τ .Shared) (.borrowShr ℓ ty')
          (fun ρ' => dagAppendDedupLoanShr (if ρ' == ρ then [.borrowShr ℓ τ] else []) (A_inner ρ')) P_inner
    | «mut» {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {v_in : SymVal}
        (hne : ρ ≠ .erased) (hnoBor : τ.hasBorrows = false)
        (hclean : v_in.hasLoans = false ∧ v_in.hasBorrows = false)
        (htym : valMatchesErasedTy krate opaqueAdts v_in τ = true) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.ref ρ τ .Mut) (.borrowMut ℓ v_in)
          (fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored τ)] else []) (fun _ => [])
    | refMutNestedSym {ρ' : RegionVar} {τ_in τ_sv : SymTy} {ℓ : LLBC.Loan} {σ : SymId}
        (hne : ρ' ≠ .erased) (hbor : τ_in.hasBorrows = true) (hshape : τ_in.nestedMutShapeOk = true)
        (hnoSelf : τ_in.containsRegion ρ' = false) (hnoSelfRec : τ_in.dagNoSelfNestedMut = true)
        (hnoRefInRef : τ_in.noRefInRef = true) (heq : τ_in.eqUpToRegions τ_sv = true)
        (hmatch : ∀ r : RegionVar, r ≠ .erased → τ_sv.containsRegion r = τ_in.containsRegion r) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext (.ref ρ' τ_in .Mut) (.borrowMut ℓ (.symB σ τ_sv))
          (fun ρ => (if ρ == ρ' then [.borrowMut ℓ (.ignored τ_in)] else []) ++
                    (if ρ != .erased && τ_in.containsRegion ρ then [.projBorrows σ τ_in [ρ]] else []))
          (fun _ => [])
    | symProj {τ τ_sv : SymTy} {σ : SymId}
        (hbor : τ.hasBorrows = true) (hflat : τ.flatMut = true)
        (hhead : τ.isSymProjHeadDag = true) (hnoRefInRef : τ.noRefInRef = true)
        (heq : τ.eqUpToRegions τ_sv = true)
        (hmatch : ∀ r : RegionVar, r ≠ .erased → τ_sv.containsRegion r = τ.containsRegion r) :
        CallArgToAbsChecked krate opaqueAdts Ω_in ext τ (.symB σ τ_sv)
          (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projBorrows σ τ [ρ]] else []) (fun _ => [])

  inductive CallArgsToAbsChecked (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (Ω_in : SymState) (ext : ExtSigEnv) :
      List SymTy → List SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → Prop where
    | nil : CallArgsToAbsChecked krate opaqueAdts Ω_in ext [] [] (fun _ => []) (fun _ => [])
    | cons {τ : SymTy} {τs : List SymTy} {v : SymVal} {vs : List SymVal}
        {Ah Ph At Pt : RegionVar → List AbsProjEntry}
        (hhd : CallArgToAbsChecked krate opaqueAdts Ω_in ext τ v Ah Ph)
        (htl : CallArgsToAbsChecked krate opaqueAdts Ω_in ext τs vs At Pt) :
        CallArgsToAbsChecked krate opaqueAdts Ω_in ext (τ :: τs) (v :: vs)
          (fun ρ => Ah ρ ++ At ρ) (fun ρ => Ph ρ ++ Pt ρ)
end

private theorem shrBorrowsInAbsEntry_mem_bsr {e : AbsProjEntry} {ℓ : LLBC.Loan} :
    e.containsBorrowShrRes ℓ = true →
    (∃ ℓ' ty', e = .borrowShr ℓ' ty' ∧ ℓ' = ℓ) ∨
    (∃ ℓ' v', e = .borrowMut ℓ' v' ∧ v'.containsBorrowShrRes ℓ = true) ∨
    (∃ ℓ' s', e = .loanShr ℓ' s' ∧ s'.containsBorrowShrRes ℓ = true) := by
  intro hc; cases e with
  | borrowShr ℓ' ty' => simp only [AbsProjEntry.containsBorrowShrRes, beq_iff_eq] at hc; exact .inl ⟨ℓ', ty', rfl, hc.symm⟩
  | borrowMut ℓ' v' => exact .inr (.inl ⟨ℓ', v', rfl, hc⟩)
  | loanShr ℓ' s' => exact .inr (.inr ⟨ℓ', s', rfl, hc⟩)
  | _ => simp [AbsProjEntry.containsBorrowShrRes] at hc

private theorem countSymBRegion_tuple_eq (vs : List SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.tuple vs).countSymBRegion σ ρ = (vs.map (SymVal.countSymBRegion σ ρ)).sum := by
  rw [SymVal.countSymBRegion.eq_def]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]; exact congrArg (_ + ·) ih

mutual
  private theorem callArg_noExt_of_checked {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_args : SymState} {ext : ExtSigEnv} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgToAbsChecked krate opaqueAdts Ω_args ext τ v A P →
        (∀ ℓ ∈ ext.shrLoans, v.containsBorrowShrRes ℓ = false) →
        ∀ r, ∀ e ∈ A r, ∀ ℓ ∈ ext.shrLoans, e.containsBorrowShrRes ℓ = false
    | _, _, _, _, .plain _ _ _, _, _, _, hm, _, _ => nomatch hm
    | _, _, _, _, .sharedStatic _ _, _, _, _, hm, _, _ => nomatch hm
    | _, _, _, _, .shared (ℓ := ℓ₀) _ _ _, hv, _, e, he, ℓ, hl => by
      dsimp only at he; split at he <;> simp at he; subst he
      cases hc : AbsProjEntry.containsBorrowShrRes ℓ (.borrowShr ℓ₀ _) with
      | false => rfl
      | true => simp only [AbsProjEntry.containsBorrowShrRes, beq_iff_eq] at hc; subst hc; have := hv ℓ hl; simp [SymVal.containsBorrowShrRes] at this
    | _, _, _, _, .sharedUnfold (ℓ := ℓ₀) _ _ _ _ _ _ _ hsnap _ hinner, hv, r, e, he, ℓ, hl => by
      dsimp only [dagAppendDedupLoanShr] at he; rcases List.mem_append.mp he with h1 | h2
      · split at h1 <;> simp at h1; subst h1
        cases hc : AbsProjEntry.containsBorrowShrRes ℓ (.borrowShr ℓ₀ _) with
        | false => rfl
        | true => simp only [AbsProjEntry.containsBorrowShrRes, beq_iff_eq] at hc; subst hc; have := hv ℓ hl; simp [SymVal.containsBorrowShrRes] at this
      · exact callArg_noExt_of_checked hinner hsnap r e (List.mem_filter.mp h2).1 ℓ hl
    | _, _, _, _, .«mut» .., _, _, e, he, _, _ => by
      dsimp only at he; split at he <;> simp at he; subst he; simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes]
    | _, _, _, _, .refMutNestedSym .., _, _, e, he, _, _ => by
      dsimp only at he; rcases List.mem_append.mp he with h1 | h2
      · split at h1 <;> simp at h1; subst h1; simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes]
      · split at h2 <;> simp at h2; subst h2; rfl
    | _, _, _, _, .symProj .., _, _, e, he, _, _ => by
      dsimp only at he; split at he <;> simp at he; subst he; rfl
    | _, _, _, _, .box _ hinner, hv, r, e, he, ℓ, hl =>
      callArg_noExt_of_checked hinner (fun ℓ' hl' => by simpa [SymVal.containsBorrowShrRes] using hv ℓ' hl') r e he ℓ hl
    | _, _, _, _, .pattern _ hinner, hv, r, e, he, ℓ, hl => callArg_noExt_of_checked hinner hv r e he ℓ hl
    | _, _, _, _, .tuple (vs := vs) hlist, hv, r, e, he, ℓ, hl =>
      callArgs_noExt_of_checked hlist (fun w hw ℓ' hl' => by
        have h0 := hv ℓ' hl'; cases hcw : w.containsBorrowShrRes ℓ' with
        | false => rfl
        | true =>
          have : (SymVal.tuple vs).containsBorrowShrRes ℓ' = true := by
            simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨w, hw, hcw⟩
          rw [this] at h0; cases h0) r e he ℓ hl

  private theorem callArgs_noExt_of_checked {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_args : SymState} {ext : ExtSigEnv} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgsToAbsChecked krate opaqueAdts Ω_args ext τs vs A P →
        (∀ w ∈ vs, ∀ ℓ ∈ ext.shrLoans, w.containsBorrowShrRes ℓ = false) →
        ∀ r, ∀ e ∈ A r, ∀ ℓ ∈ ext.shrLoans, e.containsBorrowShrRes ℓ = false
    | _, _, _, _, .nil, _, _, _, hm, _, _ => nomatch hm
    | _, _, _, _, .cons hhd htl, hvs, r, e, he, ℓ, hl =>
      (List.mem_append.mp he).elim
        (fun h1 => callArg_noExt_of_checked hhd (hvs _ (.head _)) r e h1 ℓ hl)
        (fun h2 => callArgs_noExt_of_checked htl (fun w hw => hvs w (.tail _ hw)) r e h2 ℓ hl)
end

private theorem sum_regs_match_one {regs : List RegionVar} (hnd : regs.Nodup) (r' : RegionVar) (b : Bool)
    (hcov : b = true → r' ∈ regs) :
    (regs.map fun r => if r == r' && b then 1 else 0).sum = if b then 1 else 0 := by
  by_cases hb : b = true
  · subst hb; simp only [Bool.and_true, ↓reduceIte]
    have hm := hcov rfl
    induction regs with
    | nil => cases hm
    | cons r rs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hm with hreq | htl
      · have hz : (rs.map fun x => if x == r' then 1 else 0).sum = 0 :=
          cntList_sum_eq_zero_of_all fun x hx => by
            have hne : x ≠ r' := fun he => hnd.1 (hreq ▸ he ▸ hx)
            simp [beq_false_of_ne hne]
        rw [← hreq]; simpa using hz
      · have hne : r ≠ r' := fun he => hnd.1 (he ▸ htl)
        cases hbeq : (r == r') with
        | true => exact absurd (beq_iff_eq.mp hbeq) hne
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih hnd.2 (fun _ => htl) htl
  · have hbf : b = false := Bool.eq_false_iff.mpr hb
    subst hbf; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact cntList_sum_eq_zero_of_all fun _ _ => rfl

mutual
  private theorem callArg_canUnfoldShared_noProjBorrow {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_args : SymState} {ext : ExtSigEnv} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.canUnfoldShared = true → CallArgToAbsChecked krate opaqueAdts Ω_args ext τ v A P →
        ∀ r, ∀ e ∈ A r, ∀ σ' r', e.countProjBorrowRegion σ' r' = 0
    | _, _, _, _, _, .plain _ _ _, _, _, hm, _, _ => nomatch hm
    | _, _, _, _, _, .sharedStatic _ _, _, _, hm, _, _ => nomatch hm
    | _, _, _, _, _, .shared _ _ _, _, e, he, _, _ => by
      dsimp only at he; split at he <;> simp at he; subst he; rfl
    | _, _, _, _, _, .sharedUnfold _ _ hunf' _ _ _ _ _ _ hinner, r, e, he, σ', r' => by
      dsimp only [dagAppendDedupLoanShr] at he; rcases List.mem_append.mp he with h1 | h2
      · split at h1 <;> simp at h1; subst h1; rfl
      · exact callArg_canUnfoldShared_noProjBorrow hunf' hinner r e (List.mem_filter.mp h2).1 σ' r'
    | _, _, _, _, hunf, .box _ hinner, r, e, he, σ', r' =>
      callArg_canUnfoldShared_noProjBorrow (by simpa [SymTy.canUnfoldShared] using hunf) hinner r e he σ' r'
    | _, _, _, _, hunf, .pattern _ hinner, r, e, he, σ', r' =>
      callArg_canUnfoldShared_noProjBorrow (by simpa [SymTy.canUnfoldShared] using hunf) hinner r e he σ' r'
    | .tuple τs, _, _, _, hunf, .tuple hlist, r, e, he, σ', r' =>
      callArgs_canUnfoldShared_noProjBorrow (fun t ht => by
        simp only [SymTy.canUnfoldShared, List.all_eq_true, List.mem_attach, true_implies] at hunf; exact hunf ⟨t, ht⟩) hlist r e he σ' r'
    | _, _, _, _, hunf, .«mut» .., _, _, _, _, _ => by simp [SymTy.canUnfoldShared] at hunf
    | _, _, _, _, hunf, .refMutNestedSym .., _, _, _, _, _ => by simp [SymTy.canUnfoldShared] at hunf
    | τ₀, _, _, _, hunf, .symProj _ _ hhead _ _ _, _, _, _, _, _ => by
      cases τ₀ <;> simp [SymTy.isSymProjHeadDag] at hhead <;> simp [SymTy.canUnfoldShared] at hunf

  private theorem callArgs_canUnfoldShared_noProjBorrow {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_args : SymState} {ext : ExtSigEnv} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.canUnfoldShared = true) → CallArgsToAbsChecked krate opaqueAdts Ω_args ext τs vs A P →
        ∀ r, ∀ e ∈ A r, ∀ σ' r', e.countProjBorrowRegion σ' r' = 0
    | _, _, _, _, _, .nil, _, _, hm, _, _ => nomatch hm
    | _, _, _, _, hts, .cons hhd htl, r, e, he, σ', r' =>
      (List.mem_append.mp he).elim
        (fun h1 => callArg_canUnfoldShared_noProjBorrow (hts _ (.head _)) hhd r e h1 σ' r')
        (fun h2 => callArgs_canUnfoldShared_noProjBorrow (fun t ht => hts t (.tail _ ht)) htl r e h2 σ' r')
end

mutual
  private theorem callArg_projBorrow_count_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_args : SymState} {ext : ExtSigEnv} (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgToAbsChecked krate opaqueAdts Ω_args ext τ v A P →
        (∀ r, P r = []) → (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
        ∀ σ r, r ≠ .erased → ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum = v.countSymBRegion σ r
    | _, _, _, _, .plain _ hnoLB _, _, _, σ, r, _ => by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB
      rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoLB.2]
      exact cntList_sum_eq_zero_of_all fun e he => by obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp he; cases hm
    | _, _, _, _, .sharedStatic _ _, _, _, σ, r, _ => by
      rw [symVal_countSymBRegion_leaf (.borrowShr _ _) trivial]
      exact cntList_sum_eq_zero_of_all fun e he => by obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp he; cases hm
    | _, _, _, _, .shared _ _ _, _, _, σ, r, _ => by
      rw [symVal_countSymBRegion_leaf (.borrowShr _ _) trivial]
      exact cntList_sum_eq_zero_of_all fun e he => by
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; split at hr' <;> simp at hr'; subst hr'; rfl
    | _, _, _, _, .sharedUnfold _ _ hunf _ _ _ _ _ _ hinner, _, _, σ, r, _ => by
      rw [symVal_countSymBRegion_leaf (.borrowShr _ _) trivial]
      exact cntList_sum_eq_zero_of_all fun e he => by
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; dsimp only [dagAppendDedupLoanShr] at hr'
        rcases List.mem_append.mp hr' with h1 | h2
        · split at h1 <;> simp at h1; subst h1; rfl
        · exact callArg_canUnfoldShared_noProjBorrow hunf hinner r' e (List.mem_filter.mp h2).1 σ r
    | _, _, _, _, .«mut» (v_in := v_in) _ _ hclean _, _, _, σ, r, _ => by
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hclean.2]
      exact cntList_sum_eq_zero_of_all fun e he => by
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; split at hr' <;> simp at hr'; subst hr'
        simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
    | _, _, _, _, .refMutNestedSym (ρ' := ρ') (τ_in := τ_in) (τ_sv := τ_sv) (ℓ := ℓ₀) (σ := σ₀)
        _ _ _ _ _ _ _ hmatch, _, hcov, σ, r, hne => by
      have hsum_single : ∀ r₀,
          ((((if r₀ == ρ' then [AbsProjEntry.borrowMut ℓ₀ (.ignored τ_in)] else []) ++
             (if r₀ != .erased && τ_in.containsRegion r₀ then [AbsProjEntry.projBorrows σ₀ τ_in [r₀]] else [])).map
            (AbsProjEntry.countProjBorrowRegion σ r)).sum) =
          if r₀ == r && (σ == σ₀ && τ_in.containsRegion r) then 1 else 0 := fun r₀ => by
        have hbm : (((if r₀ == ρ' then [AbsProjEntry.borrowMut ℓ₀ (.ignored τ_in)] else []).map
            (AbsProjEntry.countProjBorrowRegion σ r)).sum) = 0 := by
          split <;> simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
        rw [List.map_append, List.sum_append, hbm, Nat.zero_add]
        by_cases hcon : (r₀ != .erased && τ_in.containsRegion r₀) = true
        · simp only [hcon, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            AbsProjEntry.countProjBorrowRegion, List.contains_eq_mem, List.mem_singleton]
          by_cases hσ : σ = σ₀ <;> by_cases hr : r₀ = r <;> by_cases htr : τ_in.containsRegion r = true <;>
            simp [hσ, hr, htr, Ne.symm, hne] at hcon ⊢
        · have hcf := Bool.eq_false_iff.mpr hcon
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
          by_cases hr : r₀ = r <;> by_cases htr : τ_in.containsRegion r = true
          · subst hr; simp [bne_iff_ne.mpr hne, htr] at hcf
          · simp [htr]
          · simp [hr, Ne.symm]
          · simp [hr, Ne.symm]
      have hmap : ((regs.flatMap fun r₀ =>
          (if r₀ == ρ' then [AbsProjEntry.borrowMut ℓ₀ (.ignored τ_in)] else []) ++
          (if r₀ != .erased && τ_in.containsRegion r₀ then [AbsProjEntry.projBorrows σ₀ τ_in [r₀]] else [])).map
          (AbsProjEntry.countProjBorrowRegion σ r)).sum =
          (regs.map fun r₀ => if r₀ == r && (σ == σ₀ && τ_in.containsRegion r) then 1 else 0).sum := by
        clear hcov hmatch hnd; induction regs with
        | nil => simp
        | cons r₀ rs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, hsum_single r₀, ih, List.map_cons, List.sum_cons]
      rw [hmap, sum_regs_match_one hnd r (σ == σ₀ && τ_in.containsRegion r) (fun hc => by
        simp only [Bool.and_eq_true] at hc
        refine hcov r ?_ hne
        simp only [SymTy.allRegions]
        exact List.mem_cons_of_mem _ ((SymTy.containsRegion_iff_mem_allRegions r τ_in).mp hc.2))]
      rw [SymVal.countSymBRegion.eq_def]; dsimp only; rw [SymVal.countSymBRegion.eq_def]; dsimp only
      by_cases hσ : σ = σ₀
      · subst hσ; simp [bne_iff_ne.mpr hne, hmatch r hne]
      · simp [beq_false_of_ne hσ, beq_false_of_ne (Ne.symm hσ)]
    | _, _, _, _, .symProj (τ := τ) (τ_sv := τ_sv) (σ := σ₀) _ _ _ _ _ hmatch, _, hcov, σ, r, hne => by
      have hsum_single : ∀ r₀,
          (((if r₀ != .erased && τ.containsRegion r₀ then [AbsProjEntry.projBorrows σ₀ τ [r₀]] else []).map
            (AbsProjEntry.countProjBorrowRegion σ r)).sum) =
          if r₀ == r && (σ == σ₀ && τ.containsRegion r) then 1 else 0 := fun r₀ => by
        by_cases hcon : (r₀ != .erased && τ.containsRegion r₀) = true
        · simp only [hcon, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            AbsProjEntry.countProjBorrowRegion, List.contains_eq_mem, List.mem_singleton]
          by_cases hσ : σ = σ₀ <;> by_cases hr : r₀ = r <;> by_cases htr : τ.containsRegion r = true <;>
            simp [hσ, hr, htr, Ne.symm, hne] at hcon ⊢
        · have hcf := Bool.eq_false_iff.mpr hcon
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
          by_cases hr : r₀ = r <;> by_cases htr : τ.containsRegion r = true
          · subst hr; simp [bne_iff_ne.mpr hne, htr] at hcf
          · simp [htr]
          · simp [hr, Ne.symm]
          · simp [hr, Ne.symm]
      have hmap : ((regs.flatMap fun r₀ =>
          if r₀ != .erased && τ.containsRegion r₀ then [AbsProjEntry.projBorrows σ₀ τ [r₀]] else []).map
          (AbsProjEntry.countProjBorrowRegion σ r)).sum =
          (regs.map fun r₀ => if r₀ == r && (σ == σ₀ && τ.containsRegion r) then 1 else 0).sum := by
        clear hcov hmatch hnd; induction regs with
        | nil => simp
        | cons r₀ rs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hsum_single r₀]; omega
      rw [hmap, sum_regs_match_one hnd r (σ == σ₀ && τ.containsRegion r) (fun hc => by
        simp only [Bool.and_eq_true] at hc; exact hcov r ((SymTy.containsRegion_iff_mem_allRegions r τ).mp hc.2) hne)]
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      by_cases hσ : σ = σ₀
      · subst hσ; simp [bne_iff_ne.mpr hne, hmatch r hne]
      · simp [beq_false_of_ne hσ, beq_false_of_ne (Ne.symm hσ)]
    | _, _, _, _, .box _ hinner, hP, hcov, σ, r, hne => by
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      exact callArg_projBorrow_count_eq regs hnd hinner hP (fun r' hr' => hcov r' (by simpa [SymTy.allRegions] using hr')) σ r hne
    | _, _, _, _, .pattern _ hinner, hP, hcov, σ, r, hne =>
      callArg_projBorrow_count_eq regs hnd hinner hP (fun r' hr' => hcov r' (by simpa [SymTy.allRegions] using hr')) σ r hne
    | _, _, _, _, .tuple hlist, hP, hcov, σ, r, hne => by
      rw [countSymBRegion_tuple_eq]
      exact callArgs_projBorrow_count_eq regs hnd hlist hP (fun r' hr' => by
        simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hcov
        obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hr'; exact hcov r' ⟨t, ht, hrt⟩) σ r hne

  private theorem callArgs_projBorrow_count_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_args : SymState} {ext : ExtSigEnv} (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgsToAbsChecked krate opaqueAdts Ω_args ext τs vs A P →
        (∀ r, P r = []) → (∀ r ∈ τs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ regs) →
        ∀ σ r, r ≠ .erased → ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum = (vs.map (SymVal.countSymBRegion σ r)).sum
    | _, _, _, _, .nil, _, _, σ, r, _ => by
      simp only [List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun e he => by obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp he; cases hm
    | _, _, _, _, .cons (Ah := Ah) (At := At) (Ph := Ph) (Pt := Pt) hhd htl, hP, hcov, σ, r, hne => by
      have hPh : ∀ r', Ph r' = [] := fun r' => by have := hP r'; simp at this; exact this.1
      have hPt : ∀ r', Pt r' = [] := fun r' => by have := hP r'; simp at this; exact this.2
      have hfm : ((regs.flatMap fun r' => Ah r' ++ At r').map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
          ((regs.flatMap Ah).map (AbsProjEntry.countProjBorrowRegion σ r)).sum +
          ((regs.flatMap At).map (AbsProjEntry.countProjBorrowRegion σ r)).sum := by
        clear hhd htl hPh hPt hcov hnd
        induction regs with | nil => simp | cons r' rs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢; omega
      rw [hfm, List.map_cons, List.sum_cons,
        callArg_projBorrow_count_eq regs hnd hhd hPh (fun r' hr' => hcov r' (List.mem_append_left _ hr')) σ r hne,
        callArgs_projBorrow_count_eq regs hnd htl hPt (fun r' hr' => hcov r' (List.mem_append_right _ hr')) σ r hne]
end

/-- Construct full `CallSiteAbsMatchWFHyp ext m` from `StateWFWithPending` plus the irreducible
    signature-DAG, `P_in = []`, and `CallArgsToAbsChecked` conditions. -/
theorem CallSiteAbsMatchWFHyp.of_residual {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ext : ExtSigEnv} {Ω_args Ω_mid : SymState}
    {info : InferredSigSlots} {argVals : List SymVal} {retVal : SymVal}
    (m : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals retVal)
    (hwf : StateWFWithPending krate opaqueAdts ext Ω_args argVals)
    (hdag : isDagSig info.sig = true) (hord : info.outlivesDagOrder = outlivesDagOrder info.sig)
    (hnd : info.outlivesDagOrder.Nodup)
    (hcov : ∀ r ∈ info.sig.inputs.flatMap SymTy.allRegions ++ info.sig.output.allRegions, r ≠ .erased → r ∈ info.outlivesDagOrder)
    (hP_nil : ∀ r, m.P_in r = [])
    (hchecked : CallArgsToAbsChecked krate opaqueAdts Ω_args ext info.sig.inputs argVals m.A_in m.P_in) :
    CallSiteAbsMatchWFHyp ext m := by
  have hvs_noExt : ∀ w ∈ argVals, ∀ ℓ ∈ ext.shrLoans, w.containsBorrowShrRes ℓ = false := by
    intro w hw ℓ hl
    cases hc : w.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exfalso; obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff Ω_args argVals w).mpr (Or.inr hw)
      exact (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).2.1 ⟨u, w, hu, hc⟩
  refine ⟨hdag, hord, hnd, hcov, hP_nil, callArgs_noExt_of_checked hchecked hvs_noExt,
    callArgs_projBorrow_count_eq info.outlivesDagOrder hnd hchecked hP_nil (fun r hr => hcov r (List.mem_append_left _ hr))⟩

end ResidualSubObligations

/-! ## Section 3: Derivation-Indexed `SymEval.ResidualWF` & Residual `SymEval` Preservation -/

section MinimalResidualSymEval

/-- Derivation-indexed residual WF obligations for `EvalOperandsRange`: constrains ONLY the actual
    `EvalOperandRange` derivations inside `hops` (reduces to `True` for `.nil`, `.Move`, `.Const`). -/
inductive EvalOperandsRange.ResidualWF {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (ext : ExtSigEnv) :
    List SymVal → ∀ {s₀ s₁ : SymId} {Ω : SymState} {ops : List Operand} {vs : List SymVal}
      {τs : List SymTy} {Ω' : SymState}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))},
      EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it → Prop where
  | nil (pending : List SymVal) {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) (Ω : SymState) :
      EvalOperandsRange.ResidualWF ext pending (.nil hle Ω)
  | single {pending : List SymVal} {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : Operand} {v : SymVal}
      {τ' τ : SymTy} {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ')}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ' Ω₁ it)
      {heqR : τ'.eqUpToRegions τ = true} {heq : ctx.carrier τ' = ctx.carrier τ}
      (hhyp : EvalOperandWFHyp krate ext Ω₁ pending op v) :
      EvalOperandsRange.ResidualWF ext pending (.single hop heqR heq)
  | cons {pending : List SymVal} {s₀ s₁ s₂ : SymId} {Ω Ω₁ Ω₂ : SymState} {op₁ op₂ : Operand} {ops : List Operand}
      {v₁ v₂ : SymVal} {vs : List SymVal} {τ₁' τ₁ τ₂ : SymTy} {τs : List SymTy}
      {it₁ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ₁')}
      {it₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType ((τ₂ :: τs).map ctx.carrier))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op₁ v₁ τ₁' Ω₁ it₁)
      (hrest : EvalOperandsRange krate opaqueAdts ctx sglob s₁ s₂ Ω₁ (op₂ :: ops) (v₂ :: vs) (τ₂ :: τs) Ω₂ it₂)
      {heqR : τ₁'.eqUpToRegions τ₁ = true} {heq : ctx.carrier τ₁' = ctx.carrier τ₁}
      (hhd : EvalOperandWFHyp krate ext Ω₁ pending op₁ v₁)
      (htl : EvalOperandsRange.ResidualWF ext (pending ++ [v₁]) hrest) :
      EvalOperandsRange.ResidualWF ext pending (.cons hop hrest heqR heq)

theorem StateWFWithPending.evalOperandsRange_of_residual {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {pending : List SymVal} {s₀ s₁ : SymId} {Ω Ω' : SymState} {ops : List Operand} {vs : List SymVal}
    {τs : List SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    {hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hres : EvalOperandsRange.ResidualWF ext pending hops) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ vs) := by
  revert hwf
  induction hres with
  | nil => intro hwf; simpa using hwf
  | single hop hhyp => intro hwf; exact hwf.evalOperandRange hop hhyp
  | cons hop _ hhd _ ihRest =>
    intro hwf
    simpa [List.append_assoc] using ihRest (hwf.evalOperandRange hop hhd)

def EvalOperands.ResidualWF {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (ext : ExtSigEnv) (pending : List SymVal) {Ω : SymState} {ops : List Operand} {vs : List SymVal}
    {τs : List SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (_ : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it) : Prop :=
  ∃ (s₀ s₁ : SymId) (_ : Ω.freshSym ≤ s₀)
    (hr : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it),
    EvalOperandsRange.ResidualWF ext pending hr

theorem StateWFWithPending.evalOperands_of_residual {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {pending : List SymVal} {Ω Ω' : SymState} {ops : List Operand} {vs : List SymVal}
    {τs : List SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    {hops : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hres : EvalOperands.ResidualWF ext pending hops) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ vs) :=
  let ⟨_, _, _, _, hrr⟩ := hres; hwf.evalOperandsRange_of_residual hrr

/-- Rvalues whose WF side-conditions at `pending = []` are unconditionally discharged by `StateWF`. -/
def rvalNonResidual : Rvalue → Bool
  | .Use _ _ | .UnaryOp (.Cast (.Unsize _ _ _)) _ | .Aggregate _ _ | .Repeat _ _ _ | .ShallowInitBox _ _ => false
  | _ => true

/-- Derivation-indexed residual WF obligations for `EvalRvalRange` at `pending = []`. -/
inductive EvalRvalRange.ResidualWF {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (ext : ExtSigEnv) :
    ∀ {s₀ s₁ : SymId} {Ω : SymState} {rv : Rvalue} {v : SymVal} {τ : SymTy} {Ω' : SymState}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it → Prop where
  | use {s₀ s₁ : SymId} {Ω Ω' : SymState} {op : Operand} {wr : Bool} {v : SymVal} {τ : SymTy}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) (hhyp : EvalOperandWFHyp krate ext Ω' [] op v) :
      EvalRvalRange.ResidualWF ext (.use (wr := wr) hop)
  | unsizeArrayShr {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {target : Ty} {umeta : UnsizingMetadata} {path : List Nat} {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Shared))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op (.borrowShr ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Shared) Ω₁ it_op)
      {hnoBor : elemTy.hasBorrows = false} {hshrArr : Ω₁.hasLoanShrArray ℓ len = true}
      (hhyp : EvalOperandWFHyp krate ext Ω₁ [] op (.borrowShr ℓ (.array elemTy len))) :
      EvalRvalRange.ResidualWF ext (.unsizeArrayShr (target := target) (umeta := umeta) (path := path) hop hnoBor hshrArr)
  | unsizeArrayMut {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (target : Ty) (umeta : UnsizingMetadata) (path : List Nat) {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {es : List SymVal}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op (.borrowMut ℓ (.array elemTy es)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op)
      {hnoBor : elemTy.hasBorrows = false} {hloanArr : Ω₁.hasLoanMutArray ℓ len = true}
      (hhyp : EvalOperandWFHyp krate ext Ω₁ [] op (.borrowMut ℓ (.array elemTy es))) :
      EvalRvalRange.ResidualWF ext (.unsizeArrayMut (target := target) (umeta := umeta) (path := path) hop hnoBor hloanArr)
  | unsizeArrayRes {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (target : Ty) (umeta : UnsizingMetadata) (path : List Nat) {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op (.borrowRes ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op)
      {hnoBor : elemTy.hasBorrows = false} {hshrArr : Ω₁.hasLoanShrArray ℓ len = true}
      (hhyp : EvalOperandWFHyp krate ext Ω₁ [] op (.borrowRes ℓ (.array elemTy len))) :
      EvalRvalRange.ResidualWF ext (.unsizeArrayRes (target := target) (umeta := umeta) (path := path) hop hnoBor hshrArr)
  | aggregateTuple {s₀ s₁ : SymId} {Ω Ω' : SymState} {tref : TypeDeclRef} {ops : List Operand} {vs : List SymVal} {τs : List SymTy}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
      {htup : ∃ ar, tref.builtin = some (.Tuple ar)} (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it_ops)
      {heq : ctx.carrier (.tuple τs) = rightProdType (τs.map ctx.carrier)} (hres : EvalOperandsRange.ResidualWF ext [] hops) :
      EvalRvalRange.ResidualWF ext (.aggregateTuple htup hops heq)
  | aggregateStruct {s₀ s₁ : SymId} {Ω Ω' : SymState} {tref : TypeDeclRef} {ops : List Operand} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {fieldTys : List SymTy} {vs : List SymVal}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (fieldTys.map ctx.carrier))}
      {hbuiltin : tref.builtin = none} {hnotOp : opaqueAdts.contains tref.id = false}
      {hadtTy : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) = some (.adt tref.id rs ts cs trs)}
      {hfields : structAdtFields? krate opaqueAdts tref.id rs ts cs trs ctx.aliasFuel = some (none, fieldTys)}
      (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs fieldTys Ω' it_ops) (hres : EvalOperandsRange.ResidualWF ext [] hops) :
      EvalRvalRange.ResidualWF ext (.aggregateStruct hbuiltin hnotOp hadtTy hfields hops)
  | aggregateEnum {s₀ s₁ : SymId} {Ω Ω' : SymState} (tref : TypeDeclRef) (vid : VariantId) {ops : List Operand} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} (vd : VariantDecl) {fieldTys : List SymTy} (vs : List SymVal)
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (fieldTys.map ctx.carrier))}
      {hbuiltin : tref.builtin = none} {hnotOp : opaqueAdts.contains tref.id = false}
      {hadtTy : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) = some (.adt tref.id rs ts cs trs)}
      (hfields : enumAdtVariantFields? krate opaqueAdts tref.id rs ts cs trs vid none ctx.aliasFuel = some (vd, fieldTys))
      (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs fieldTys Ω' it_ops) (hres : EvalOperandsRange.ResidualWF ext [] hops) :
      EvalRvalRange.ResidualWF ext (.aggregateEnum hbuiltin hnotOp hadtTy hfields hops)
  | aggregateArray {s₀ s₁ : SymId} {Ω Ω' : SymState} {llbcElem : Ty} {lenConst : ConstExpr} {ops : List Operand} {vs : List SymVal} {elemTy : SymTy} {len : Nat}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType ((List.replicate len elemTy).map ctx.carrier))}
      {hlen : ops.length = len} (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs (List.replicate len elemTy) Ω' it_ops) (hres : EvalOperandsRange.ResidualWF ext [] hops) :
      EvalRvalRange.ResidualWF ext (.aggregateArray (llbcElem := llbcElem) (lenConst := lenConst) hlen hops)
  | repeatArray {s₀ s_op s₁ : SymId} {Ω Ω' : SymState} {op : Operand} {llbcElem : Ty} {cnt : ConstExpr} (v_op : SymVal) {elemTy : SymTy} {n : Nat} {vs : List SymVal} {upd : SymValEnv ctx → SymValEnv ctx}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier elemTy)} (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s_op Ω op v_op elemTy Ω' it_op) (hcnt : constNatVal? cnt = some n)
      (hcopy : (n = 1 ∧ vs = [v_op] ∧ upd = id ∧ s_op ≤ s₁) ∨ (elemTy.isCopyable krate opaqueAdts ctx = true ∧ op.isNonMoving = true ∧ ∃ newSyms, RefreshCopyValListRange krate ctx Ω' s_op s₁ (List.replicate n v_op) vs newSyms upd))
      (hopH : EvalOperandWFHyp krate ext Ω' [] op v_op)
      (hcopyH : (vs.length ≠ 1 ∨ elemTy.isCopyable krate opaqueAdts ctx = true) →
        v_op.hasLoans = false ∧ v_op.hasMutOrResBorrows = false ∧ (∀ σ ρ, v_op.countSymBRegion σ ρ = 0) ∧ (∀ ℓ ∈ shrBorrowsInVal v_op, ℓ ∉ ext.shrLoans)) :
      EvalRvalRange.ResidualWF ext (.repeatArray (llbcElem := llbcElem) hop hcnt hcopy)
  | nonOperand {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {v : SymVal} {τ : SymTy} {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
      (hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it) (hnon : rvalNonResidual rv = true) : EvalRvalRange.ResidualWF ext hrv

private theorem StateWFWithPending.evalRvalRange_of_residual {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    {hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hres : EvalRvalRange.ResidualWF ext hrv) :
    StateWFWithPending krate opaqueAdts ext Ω' [v] := by
  have hnil : StateWFWithPending krate opaqueAdts ext Ω [] := StateWFWithPending.nil_iff.mpr hwf
  have valsWF : ∀ {Ω₀ : SymState} {vs : List SymVal},
      StateWFWithPending krate opaqueAdts ext Ω₀ vs → ∀ w ∈ vs, ValWF krate false w := fun {Ω₀ vs} h1 w hw => by
    obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff Ω₀ vs w).mpr (Or.inr hw)
    exact h1.partialWF.anonsWF u w hu
  cases hres with
  | use hop hhyp => exact hnil.evalOperandRange hop hhyp
  | unsizeArrayShr hop hhyp =>
    have h1 := hnil.evalOperandRange hop hhyp
    exact h1.repack_tail (ValWF.borrowShr _ _)
      (fun _ => by rw [mutLoansInVal_leaf _ trivial, List.flatMap_singleton, mutLoansInVal_leaf _ trivial])
      (fun _ => by rw [mutBorrowsInVal_leaf _ trivial, List.flatMap_singleton, mutBorrowsInVal_leaf _ trivial])
      (fun _ => by rw [shrLoansInVal_leaf _ trivial, List.flatMap_singleton, shrLoansInVal_leaf _ trivial])
      (fun _ => by rw [shrBorrowsInVal_borrowShr, List.flatMap_singleton, shrBorrowsInVal_borrowShr])
      (fun _ => by rw [resBorrowsInVal_leaf _ trivial, List.flatMap_singleton, resBorrowsInVal_leaf _ trivial])
      (fun _ => by rw [symsInVal_leaf _ trivial, List.flatMap_singleton, symsInVal_leaf _ trivial])
      (fun _ _ => by
        simp only [List.map_singleton, List.sum_singleton]
        rw [symVal_countSymBRegion_leaf (.borrowShr _ (.slice _)) trivial,
          symVal_countSymBRegion_leaf (.borrowShr _ (.array _ _)) trivial])
  | unsizeArrayMut target umeta path hop hhyp =>
    exact hnil.evalRvalRange hs₀ (.unsizeArrayMut (target := target) (umeta := umeta) (path := path) hop ‹_› ‹_›) hhyp
  | unsizeArrayRes target umeta path hop hhyp =>
    exact hnil.evalRvalRange hs₀ (.unsizeArrayRes (target := target) (umeta := umeta) (path := path) hop ‹_› ‹_›)
      (fun _ => by cases ‹Operand› <;> simp_all [EvalOperandWFHyp, symsInVal, collectInVal, shrBorrowsInVal, ValWF.borrowRes_iff])
  | aggregateTuple hops hresOps | aggregateStruct hops hresOps =>
    have h1 := StateWFWithPending.evalOperandsRange_of_residual hnil hresOps
    exact h1.repack_tail ((ValWF.tuple_iff _).mpr (valsWF h1))
      (fun _ => by simp [mutLoansInVal, collectInVal_tuple]) (fun _ => by simp [mutBorrowsInVal, collectInVal_tuple])
      (fun _ => by simp [shrLoansInVal, collectInVal_tuple]) (fun _ => by simp [shrBorrowsInVal, collectInVal_tuple])
      (fun _ => by simp [resBorrowsInVal, collectInVal_tuple]) (fun _ => by simp [symsInVal, collectInVal_tuple])
      (fun σ ρ => symVal_countSymBRegion_tuple _ σ ρ)
  | aggregateEnum tref vid vd vs hfields hops hresOps =>
    have h1 := StateWFWithPending.evalOperandsRange_of_residual hnil hresOps
    have hshape : variantShapeOk krate tref.id vid vd.discriminant.value vs.length = true := by
      dsimp only [enumAdtVariantFields?] at hfields
      split at hfields; · cases hfields
      cases htd : (krate.typeDecls[tref.id]?).join with
      | none => simp [htd] at hfields
      | some td =>
        simp only [htd, Option.bind_some, bind] at hfields
        split at hfields; · cases hfields
        split at hfields; · cases hfields
        cases hkind : td.kind with
        | Enum variants =>
          rw [hkind] at hfields; dsimp only at hfields
          cases hvd : variants[vid]? with
          | none => simp [hvd] at hfields
          | some vd' =>
            simp only [hvd, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hfields
            rcases hfields with ⟨rawTys, hrawTys, hveq, rfl⟩; cases hveq
            have hlen1 := hops.length_eq.1; have hlen2 := symTy_ofLLBCTyList?_length hrawTys
            simp only [List.length_map] at hlen1 hlen2
            simp only [variantShapeOk, htd, hkind, hvd, beq_self_eq_true, Bool.true_and, beq_iff_eq]; omega
        | _ => (try rw [hkind] at hfields); simp at hfields
    exact h1.repack_tail ((ValWF.variant_iff _ _ _ _).mpr ⟨hshape, valsWF h1⟩)
      (fun _ => by simp [mutLoansInVal, collectInVal_variant]) (fun _ => by simp [mutBorrowsInVal, collectInVal_variant])
      (fun _ => by simp [shrLoansInVal, collectInVal_variant]) (fun _ => by simp [shrBorrowsInVal, collectInVal_variant])
      (fun _ => by simp [resBorrowsInVal, collectInVal_variant]) (fun _ => by simp [symsInVal, collectInVal_variant])
      (fun σ ρ => symVal_countSymBRegion_variant _ _ _ _ σ ρ)
  | aggregateArray hops hresOps =>
    have h1 := StateWFWithPending.evalOperandsRange_of_residual hnil hresOps
    exact h1.repack_tail ((ValWF.array_iff _ _).mpr (valsWF h1))
      (fun _ => by simp [mutLoansInVal, collectInVal_array]) (fun _ => by simp [mutBorrowsInVal, collectInVal_array])
      (fun _ => by simp [shrLoansInVal, collectInVal_array]) (fun _ => by simp [shrBorrowsInVal, collectInVal_array])
      (fun _ => by simp [resBorrowsInVal, collectInVal_array]) (fun _ => by simp [symsInVal, collectInVal_array])
      (fun σ ρ => symVal_countSymBRegion_array _ _ σ ρ)
  | repeatArray v_op hop hcnt hcopy hopH hcopyH =>
    have h1 := hnil.evalOperandRange hop hopH
    have hv_op : ValWF krate false v_op := valsWF h1 _ (.head _)
    rcases hcopy with ⟨hn1, hrep, rfl, _⟩ | ⟨hcp, _, newSyms, hrc⟩
    · subst hn1; subst hrep
      exact h1.repack_tail ((ValWF.array_iff _ _).mpr fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact hv_op)
        (fun _ => by simp [mutLoansInVal, collectInVal_array]) (fun _ => by simp [mutBorrowsInVal, collectInVal_array])
        (fun _ => by simp [shrLoansInVal, collectInVal_array]) (fun _ => by simp [shrBorrowsInVal, collectInVal_array])
        (fun _ => by simp [resBorrowsInVal, collectInVal_array]) (fun _ => by simp [symsInVal, collectInVal_array])
        (fun σ ρ => symVal_countSymBRegion_array _ _ σ ρ)
    · obtain ⟨hnl_v, hnm_v, hsb_v, hshr_not⟩ := hcopyH (Or.inr hcp)
      have hdrop := h1.drop_copyable hnl_v hnm_v hsb_v
      obtain ⟨hsy, hnd, hfr, hnl, hnm, hsb, hsh, hwfv⟩ := refreshCopyValListRange_props hrc
      have hrep_shr : ∀ ℓ ∈ (‹List SymVal›).flatMap shrBorrowsInVal, Ω'.containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans := by
        intro ℓ hm; rw [hsh] at hm
        obtain ⟨x, hx, hmx⟩ := List.mem_flatMap.mp hm; rw [List.eq_of_mem_replicate hx] at hmx
        have hnot : ℓ ∉ ext.shrLoans := hshr_not ℓ hmx
        have hpos : 1 ≤ (pushPendingAnons Ω' [v_op]).allShrResBorrows.count ℓ := by
          rw [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, count_allShrResBorrows_eq]
          have hfr_u := Ω'.freshAnon_isFresh; simp only [SymState.AnonFresh, SymState.getAnon?] at hfr_u
          have hins := count_flatMap_extTreeMap_insert Ω'.anons (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) Ω'.freshAnon v_op ℓ
          simp only [SymState.setAnon] at hins ⊢; rw [hfr_u] at hins; dsimp only at hins
          have := List.count_pos_iff.mpr (List.mem_append_left _ hmx : ℓ ∈ shrBorrowsInVal v_op ++ resBorrowsInVal v_op)
          omega
        have hback := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mp h1.countingWF.shrBacked.backed ℓ hpos
        simp only [List.nil_append] at hback
        have hc0 : ext.shrLoans.count ℓ = 0 := List.count_eq_zero.mpr hnot
        have hSL_eq : Ω'.allShrLoans.count ℓ = (pushPendingAnons Ω' [v_op]).allShrLoans.count ℓ := by
          rw [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, count_allShrLoans_eq, count_allShrLoans_eq]
          have hfr_u := Ω'.freshAnon_isFresh; simp only [SymState.AnonFresh, SymState.getAnon?] at hfr_u
          have hins := count_flatMap_extTreeMap_insert Ω'.anons shrLoansInVal Ω'.freshAnon v_op ℓ
          simp only [SymState.setAnon] at hins ⊢; rw [hfr_u, (SymVal.hasLoans_false_iff v_op).mp hnl_v |>.2] at hins
          dsimp only at hins; simp only [List.count_nil, Nat.add_zero] at hins; omega
        exact ⟨(mem_allShrLoans_iff_containsLoanShr _ ℓ).mp (List.count_pos_iff.mp (by omega)), hnot⟩
      refine hdrop.push_copy ((ValWF.array_iff _ _).mpr (hwfv fun x hx => (List.eq_of_mem_replicate hx) ▸ hv_op))
        (by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => hnl x hx)
        (by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => hnm x hx)
        (fun σ ρ => by rw [symVal_countSymBRegion_array]; exact hsb σ ρ)
        (by simp only [symsInVal, collectInVal_array]; rw [hsy]; exact hnd)
        (fun σ hm => by
          simp only [symsInVal, collectInVal_array, hsy] at hm
          rw [pushPendingAnons_nil]; exact fun hc => hfr σ hm (SymState.containsValSym_imp_containsSym hc))
        (fun ℓ hm => by
          simp only [shrBorrowsInVal, collectInVal_array] at hm
          simpa [pushPendingAnons_nil] using hrep_shr ℓ hm)
  | nonOperand hrv hnon =>
    have hrv0 := hrv
    cases hrv with
    | use | unsizeArrayShr | unsizeArrayMut | unsizeArrayRes | aggregateTuple | aggregateStruct | aggregateEnum
    | aggregateArray | repeatArray => simp [rvalNonResidual] at hnon
    | refSharedAlloc | refSharedReuse | refSharedStatic => exact hnil.evalRvalRange hs₀ hrv0 (EvalRvalWFHyp.of_refShared hwf (hrv0.to_evalRval hs₀))
    | refMut _ hbk => exact hnil.evalRvalRange hs₀ hrv0 (by rcases hbk with rfl | rfl <;> exact fun _ hm => by cases hm)
    | refTwoPhase => exact hnil.evalRvalRange hs₀ hrv0 (fun _ hm => by cases hm)
    | refFake _ hbk => exact hnil.evalRvalRange hs₀ hrv0 (by rcases hbk with rfl | rfl <;> trivial)
    | unaryScalar _ hunop => exact hnil.evalRvalRange hs₀ hrv0 (by rcases hunop with rfl | ⟨_, rfl⟩ | rfl <;> exact fun _ _ _ hm => by cases hm)
    | boxDerefTransmute _ hkind => exact hnil.evalRvalRange hs₀ hrv0 (by rcases hkind with rfl | ⟨_, rfl, _⟩ <;> exact fun _ _ _ hm => by cases hm)
    | binaryScalar | binaryChecked | discriminantConcrete | discriminantSym | lenArray | lenSlice =>
      exact hnil.evalRvalRange hs₀ hrv0 (fun _ _ _ hm => by cases hm)

/-- Derivation-indexed residual WF obligations for a concrete `SymEval` derivation (`[P1-2]`):
    drops `callDestNoLB` (discharged via `callDestNoLB_of_call`) and non-residual `EvalRval` /
    `CallSiteAbsMatchWFHyp` checks, keeping ONLY the irreducible obligations tied directly to the
    derivations inside `heval`. -/
inductive SymEval.ResidualWF {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} (ext : ExtSigEnv) :
    ∀ {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it → Prop where
  | assign {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {dest : MiniRust.LLBC.Reg.Place} {rv : Rvalue} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {v_new v_old : SymVal} {τ_new τ_dest : SymTy}
      {h_dest : SymHole} {it_rv : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_new)}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      {s₀ s₁ s₂ : SymId} (hs₀ : Ω.freshSym ≤ s₀)
      (hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
      {hbounds : PlaceBoundsOk Ω₂ sp} {hres : ResolvePlace Ω₂ sp h_dest}
      {hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true}
      {hnotInShr : h_dest.insideLoanShr = false} (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      {htyDest : placeSymTy? krate ctx.aliasFuel dest = some τ_dest} {htyEq : τ_new.eqUpToRegions τ_dest = true}
      (hwrite : h_dest.write? Ω₂ v_new = some Ω₃) (hpost : post.get .cont_normal = some Ω₄)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₃ Ω₄ xf_rel) (hhyp : EvalRvalRange.ResidualWF ext hrv) :
      SymEval.ResidualWF ext (.assign hs₀ hrv hexpr hbounds hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hpost hrel)
  | setDiscriminant {Ω Ω₁ Ω₂ Ω₃ : SymState} {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {h_dest : SymHole} {v_old : SymVal}
      {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp Ω₁ it_pl) (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_dest) (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₁ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (hdestTy : placeSymTy? krate ctx.aliasFuel dest = some (.adt tid rs ts cs trs)) (hnotOp : opaqueAdts.contains tid = false)
      (htd : (krate.typeDecls[tid]?).join = some td) (henum : td.kind = .Enum variants) (hvd : variants[vid]? = some vd)
      (hfieldless : vd.fields = []) (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
      (hpost : post.get .cont_normal = some Ω₃) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel) :
      SymEval.ResidualWF ext (.setDiscriminant hexpr hbounds hres hbox hnotInShr hread hnoLB hdestTy hnotOp htd henum hvd hfieldless hwrite hpost hrel)
  | storageLiveExtra {Ω Ω₁ : SymState} {loc : LocalId} {ty : SymTy} {post : SymPost} {xf_rel}
      (hgt : loc > argCount) (hdead : Ω.getLocal? loc = some (.dead ty) ∨ Ω.getLocal? loc = some (.live (.bot ty)))
      (hpost : post.get .cont_normal = some Ω₁) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob (Ω.storageLive loc ty) Ω₁ xf_rel) :
      SymEval.ResidualWF ext (.storageLiveExtra hgt hdead hpost hrel)
  | storageLiveParam {Ω : SymState} {loc : LocalId} {v : SymVal} {post : SymPost}
      (hle : loc ≤ argCount) (hlive : Ω.getLocal? loc = some (.live v)) (hpost : post.get .cont_normal = some Ω) :
      SymEval.ResidualWF ext (.storageLiveParam hle hlive hpost)
  | storageDead {Ω Ω₁ Ω₂ : SymState} {loc : LocalId} {ty : SymTy} {post : SymPost} {xf_rel}
      (hgt : loc > argCount) (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true) (hty : Ω.localSymTy? loc = some ty)
      (hdead : Ω.storageDead loc ty = some Ω₁) (hpost : post.get .cont_normal = some Ω₂) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ xf_rel) :
      SymEval.ResidualWF ext (.storageDead hgt hbox hty hdead hpost hrel)
  | storageDeadParam {Ω : SymState} {loc : LocalId} {post : SymPost}
      (hle : loc ≤ argCount) (hpost : post.get .cont_normal = some Ω) : SymEval.ResidualWF ext (.storageDeadParam hle hpost)
  | placeMention {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {it_pl} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl) (hbounds : PlaceBoundsOk Ω₁ sp)
      (hpost : post.get .cont_normal = some Ω₁) : SymEval.ResidualWF ext (.placeMention hexpr hbounds hpost)
  | dropConditionalBot {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : FnPtr} {uw : Block} {sp : SymPlace} {it_pl} {h_pl : SymHole} {ty : SymTy} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl) (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_pl) (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hbot : h_pl.read? Ω₁ = some (.bot ty))
      (hpost : post.get .cont_normal = some Ω₁) : SymEval.ResidualWF ext (.dropConditionalBot hexpr hbounds hres hbox hbot hpost)
  | dropActive {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : FnPtr} {kind : DropKind} {uw : Block} {sp : SymPlace} {it_pl}
      {h_pl : SymHole} {v : SymVal} {ty : SymTy} {post : SymPost} {xf_rel} (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl) (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false) (hread : h_pl.read? Ω₁ = some v)
      (hnoLB : v.hasNoLoansOrBorrows = true) (hnotBot : v.isBot = false) (hty : placeSymTy? krate ctx.aliasFuel pl = some ty)
      (hnonNoop : dropOracle.isNoopDrop fnPtr ty = false →
        v.srHasNoBot = true ∧ valMatchesErasedTy krate opaqueAdts v ty = true ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂) (hpost : post.get .cont_normal = some Ω₃) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel)
      (hval : ∀ env (a : ctx.carrier ty), valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      SymEval.ResidualWF ext (.dropActive valOf hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hnonNoop hwrite hpost hrel hval)
  | «assert» {Ω Ω₁ : SymState} {data : AssertData} {uw : Block} {v_c : SymVal} {it_c} {post : SymPost}
      (hcond : EvalOperand krate opaqueAdts ctx sglob Ω data.cond v_c (.scalar .Bool) Ω₁ it_c) (hpost : post.get .cont_normal = some Ω₁) :
      SymEval.ResidualWF ext (.assert hcond hpost)
  | call {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState} {c : Call} {dest : MiniRust.LLBC.Reg.Place} {uw : Block}
      {entry : CallSpecEntry Eff krate ctx} {sp_dest : SymPlace} {it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy} {argVals : List SymVal} {v_ret : SymVal}
      {it_args : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (entry.inputTys.map ctx.carrier))}
      {matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost} {hspec : callOracle c.func = some entry}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp_dest Ω_destPre it_dest) {hbounds : PlaceBoundsOk Ω_destPre sp_dest}
      (hresPre : ResolvePlace Ω_destPre sp_dest h_destPre) {hbox : noAliasedBoxDerefPtr Ω_destPre sp_dest = true} {hnotInShrPre : h_destPre.insideLoanShr = false}
      (hread : h_destPre.read? Ω_destPre = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true) {htyDest : placeSymTy? krate ctx.aliasFuel dest = some τ_dest}
      (hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs)
      (hargs : EvalOperands krate opaqueAdts ctx sglob Ω_preArgs c.args argVals entry.inputTys Ω_args it_args)
      (hresPost : ResolvePlace Ω_mid sp_dest h_destPost) {hnotInShrPost : h_destPost.insideLoanShr = false}
      {htyEq : entry.outputTy.eqUpToRegions τ_dest = true} (hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest)
      (hpost : post.get .cont_normal = some Ω_fin) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_dest Ω_fin xf_rel)
      (hargs_res : EvalOperands.ResidualWF ext [] hargs) (hdag : isDagSig entry.info.sig = true) (hord : entry.info.outlivesDagOrder = outlivesDagOrder entry.info.sig)
      (hnd : entry.info.outlivesDagOrder.Nodup) (hcov : ∀ r ∈ entry.info.sig.inputs.flatMap SymTy.allRegions ++ entry.info.sig.output.allRegions, r ≠ .erased → r ∈ entry.info.outlivesDagOrder)
      (hP_nil : ∀ r, matchAbs.P_in r = []) (hchecked : CallArgsToAbsChecked krate opaqueAdts Ω_args ext entry.info.sig.inputs argVals matchAbs.A_in matchAbs.P_in) :
      SymEval.ResidualWF ext (.call (uw := uw) (matchAbs := matchAbs) hspec hexpr hbounds hresPre hbox hnotInShrPre
        hread hnoLB htyDest hdeinit hargs hresPost hnotInShrPost htyEq hwrite hpost hrel)
  | panicStmt {Ω : SymState} {c : Call} {uw : Block} {post : SymPost} :
      SymEval.ResidualWF ext (.panicStmt (Ω := Ω) (c := c) (uw := uw) (post := post))
  | switchConcreteBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {v_s : SymVal} {b : Bool} (blk : Block) {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))} {it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s} {hbool : v_s = .bool b}
      {hget : branches[switchTargetIdx data.branches data.fallback (fun c => match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false)]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br}
      (hbr_res : SymEval.ResidualWF ext hbr) : SymEval.ResidualWF ext (.switchConcreteBool hscrut hbool hget hbr)
  | switchSymBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {σ : SymId} {blkT blkF : Block} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))} {it_T it_F : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee (.sym σ (.scalar .Bool)) (.scalar .Bool) Ω₁ it_s}
      {hgetT : branches[switchTargetIdx data.branches data.fallback (fun c => match constExprMatchInt? krate c with | some n => n == 1 | none => false)]? = some blkT}
      {hgetF : branches[switchTargetIdx data.branches data.fallback (fun c => match constExprMatchInt? krate c with | some n => n == 0 | none => false)]? = some blkF}
      {hbrT : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkT.statements) post it_T}
      {hbrF : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkF.statements) post it_F}
      (hbrT_res : SymEval.ResidualWF ext hbrT) (hbrF_res : SymEval.ResidualWF ext hbrF) : SymEval.ResidualWF ext (.switchSymBool hscrut hgetT hgetF hbrT hbrF)
  | intArmsNil {Ω₁ : SymState} {allBranches : List Block} {post : SymPost} :
      SymEval.ResidualWF ext (.intArmsNil (Ω₁ := Ω₁) (allBranches := allBranches) (post := post))
  | intArmsCons {Ω₁ : SymState} {c : ConstExpr} {brIdx : Nat} {rest : List (ConstExpr × Nat)} {allBranches : List Block} {k : Int} {blk : Block} {post : SymPost}
      {it_k it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))} {restArms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {hk : constExprMatchInt? krate c = some k} {hblk : allBranches[brIdx]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_k}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.intArms rest allBranches restArms) post it_rest}
      (hbr_res : SymEval.ResidualWF ext hbr) (hrest_res : SymEval.ResidualWF ext hrest) : SymEval.ResidualWF ext (.intArmsCons hk hblk hbr hrest)
  | switchInt {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {v_s : SymVal} {ity : IntegerTy} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_arms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))} {it_arms_ign it_def : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))} {blk_d : Block}
      {hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar (.Integer ity)) Ω₁ it_s}
      {harms : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.intArms data.branches branches it_arms) post it_arms_ign}
      {hget_d : branches[data.fallback]? = some blk_d} {hdef : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk_d.statements) post it_def}
      (harms_res : SymEval.ResidualWF ext harms) (hdef_res : SymEval.ResidualWF ext hdef) : SymEval.ResidualWF ext (.switchInt hscrut harms hget_d hdef)
  | switchEnumConcrete {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl t tyId vid disc fs adtTy} (blk : Block) {post : SymPost} {it_br}
      {hcopy : data.scrutinee = .Copy pl} {hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl}
      {hbounds : PlaceBoundsOk Ω₁ sp} {hres : ResolvePlaceRead Ω₁ sp t} {hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy}
      {hget : branches[switchTargetIdx data.branches data.fallback (fun c => match constExprMatchInt? krate c with | some n => n == disc | none => false)]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br}
      (hbr_res : SymEval.ResidualWF ext hbr) : SymEval.ResidualWF ext (.switchEnumConcrete hcopy hexpr hbounds hres hread hget hbr)
  | enumArmsNil {Ω : SymState} (dataBranches : List (ConstExpr × Nat)) (fallback : Nat) (allBranches : List Block) {post : SymPost} :
      SymEval.ResidualWF ext (.enumArmsNil (Ω := Ω) dataBranches fallback allBranches (post := post))
  | enumArmsCons {Ω : SymState} {br : ExpandEnumBranch} {rest : List ExpandEnumBranch} {dataBranches : List (ConstExpr × Nat)} {fallback : Nat} {allBranches : List Block} {blk : Block} {post : SymPost}
      {it_br it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {hblk : allBranches[switchTargetIdx dataBranches fallback (fun c => match constExprMatchInt? krate c with | some n => n == br.disc | none => false)]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount br.state (.stmts blk.statements) post it_br}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.enumArms rest dataBranches fallback allBranches restArms) post it_rest}
      (hbr_res : SymEval.ResidualWF ext hbr) (hrest_res : SymEval.ResidualWF ext hrest) : SymEval.ResidualWF ext (.enumArmsCons hblk hbr hrest)
  | switchEnumSym {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {h_scrut : SymHole} {tyId : TypeDeclId} {σ : SymId}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {enumBranches : List ExpandEnumBranch}
      {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))} {post : SymPost}
      {hcopy : data.scrutinee = .Copy pl} {hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl} {hbounds : PlaceBoundsOk Ω₁ sp} {hres : ResolvePlace Ω₁ sp h_scrut}
      {hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨ h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))}
      {hexp : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches}
      {harms : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.enumArms enumBranches data.branches data.fallback branches it_arms) post it_arms_ign}
      (halign : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) → ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches)
      (harms_res : SymEval.ResidualWF ext harms) : SymEval.ResidualWF ext (.switchEnumSym hcopy hexpr hbounds hres hread hexp harms)
  | loop {Ω Ω_inv : SymState} {body : Block} {post : SymPost} {xf_init : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it_body : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hinit : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω_inv xf_init}
      {hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body}
      (hbody_res : SymEval.ResidualWF ext hbody) : SymEval.ResidualWF ext (.loop hinit hbody)
  | «break» {Ω : SymState} (d : Nat) {post : SymPost} (hpost : post.get (.brk d) = some Ω) : SymEval.ResidualWF ext (.break d hpost)
  | «continue» {Ω : SymState} (d : Nat) {post : SymPost} (hpost : post.get (.cont_loop d) = some Ω) : SymEval.ResidualWF ext (.continue d hpost)
  | «return» {Ω : SymState} {v_ret : SymVal} {post : SymPost} (hlive : Ω.getLocal? 0 = some (.live v_ret))
      (howned : v_ret.isOwnedReturned = true) (hpost : post.get .ret = some Ω) : SymEval.ResidualWF ext (.return hlive howned hpost)
  | unwindTerminate {Ω : SymState} (fid : FunDeclId) {post : SymPost} : SymEval.ResidualWF ext (.unwindTerminate (Ω := Ω) fid (post := post))
  | unwindResume {Ω : SymState} {post : SymPost} : SymEval.ResidualWF ext (.unwindResume (Ω := Ω) (post := post))
  | undefinedBehavior {Ω : SymState} {post : SymPost} : SymEval.ResidualWF ext (.undefinedBehavior (Ω := Ω) (post := post))
  | nop {Ω : SymState} {post : SymPost} (hpost : post.get .cont_normal = some Ω) : SymEval.ResidualWF ext (.nop hpost)
  | unsupported {Ω : SymState} (tag : String) {post : SymPost} (hpost : post.normal? = none) : SymEval.ResidualWF ext (.unsupported (Ω := Ω) tag hpost)
  | nil {Ω : SymState} {post : SymPost} (hpost : post.get .cont_normal = some Ω) : SymEval.ResidualWF ext (.nil hpost)
  | cons {Ω Ω_mid : SymState} {s : Statement} {ss : List Statement} {post : SymPost}
      {it_s it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hs : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) (post.withNormal Ω_mid) it_s}
      {hss : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_mid (.stmts ss) post it_ss}
      (hs_res : SymEval.ResidualWF ext hs) (hss_res : SymEval.ResidualWF ext hss) : SymEval.ResidualWF ext (.cons hs hss)
  | consDiverge {Ω : SymState} {s : Statement} {ss : List Statement} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hs : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) { post with normal? := none } it_s}
      (hs_res : SymEval.ResidualWF ext hs) : SymEval.ResidualWF ext (.consDiverge (ss := ss) hs)
  | shallowBoxDrop {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState} {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : Call} {uw : Block} {rest : List Statement}
      {post : SymPost} {sp_b sp_dest : SymPlace} {tmpLoc : LocalId} {it_b it_tmp it_dest} {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal} {it_rest}
      (hdropCall : isShallowBoxDropCall krate c.func = true) (hargs : c.args = [.Move tmpPl])
      (hb_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω bPl sp_b Ω_b it_b) (hb_bounds : PlaceBoundsOk Ω_b sp_b) (hb_res : ResolvePlace Ω_b sp_b h_b)
      (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true) (hb_notInShr : h_b.insideLoanShr = false) (hb_ty : placeSymTy? krate ctx.aliasFuel bPl = some (.box innerTy))
      (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy))) (htmp_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
      (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc)) (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp) (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true)
      (htmp_notInShr : h_tmp.insideLoanShr = false) (htmp_ty : ∃ ρ, placeSymTy? krate ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
      (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old) (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
      (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁) (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
      (hdest_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest) (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest)
      (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest) (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true) (hdest_notInShr : h_dest.insideLoanShr = false)
      (hdest_ty : placeSymTy? krate ctx.aliasFuel destPl = some .unit) (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
      (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true) (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₃ (.stmts rest) post it_rest}
      (hrest_res : SymEval.ResidualWF ext hrest) :
      SymEval.ResidualWF ext (.shallowBoxDrop (uw := uw) hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
        htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB hw_b hw_tmp
        hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read hdest_noLB hw_dest hrest)
  | reorgPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost} {xf it} {hreorg : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' tgt post it} {htgt : tgt.isStmtOrStmts = true} (hrest_res : SymEval.ResidualWF ext hrest) : SymEval.ResidualWF ext (.reorgPre hreorg hrest htgt)
  | stateRelPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost} {xf it} {hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' tgt post it} {htgt : tgt.isStmtOrStmts = true} (hrest_res : SymEval.ResidualWF ext hrest) : SymEval.ResidualWF ext (.stateRelPre hrel hrest htgt)
  | postWeaken {Ω : SymState} {tgt : SymEvalTarget ctx} {post₁ post₂ : SymPost} {xf it} {hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post₁ it}
      {hweak : SymPostRefines krate opaqueAdts ctx sglob post₁ post₂ xf} {htgt : tgt.isStmtOrStmts = true} (hbody_res : SymEval.ResidualWF ext hbody) : SymEval.ResidualWF ext (.postWeaken hbody hweak htgt)

private theorem projOutDag_isLoanShr_false :
    ∀ {Ω₀ : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      ProjOutputDag Ω₀ τ v A P S → v.isLoanShr = false
  | _, _, _, _, _, _, .symbolic _ _ | _, _, _, _, _, _, .tuple _ | _, _, _, _, _, _, .box _ _
  | _, _, _, _, _, _, .sharedStatic _ _ | _, _, _, _, _, _, .shared _ _ _ _
  | _, _, _, _, _, _, .sharedUnfold _ _ _ _ _ _ | _, _, _, _, _, _, .«mut» _ _ _ _
  | _, _, _, _, _, _, .refMutNested _ _ _ _ _ _ _ _ | _, _, _, _, _, _, .symProj _ _ _ _ _ => rfl
  | _, _, _, _, _, _, .pattern _ h => projOutDag_isLoanShr_false h

private theorem blocksHaveNoAbortNoLoop_mem_dag {bs : List Block} {b : Block}
    (hall : blocksHaveNoAbortNoLoop bs = true) (hb : b ∈ bs) :
    stmtsHaveNoAbortNoLoop b.statements = true := by
  induction bs with
  | nil => cases hb
  | cons b' bs ih =>
    cases b' with | mk stmts =>
      simp only [blocksHaveNoAbortNoLoop, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hb with rfl | htl
      · exact hall.1
      · exact ih hall.2 htl

private def TargetNonEmptyCond {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (req : Bool) (tgt : SymEvalTarget ctx) : Prop :=
  if req then SymEvalHasNonEmptyBranch tgt else True

private def LiveNonEmptyCond {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (req : Bool) (live : SymOutcome → Prop) (tgt : SymEvalTarget ctx) : Prop :=
  if req then SymEvalLiveNonEmpty live tgt else True

private theorem symEval_reaches_residual_aux {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv} (req : Bool)
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {heval : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it}
    (hwf : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt)
    (hres : SymEval.ResidualWF ext heval)
    (hnoloop : TargetNonEmptyCond req tgt)
    (hnonemptyEnum : req = true →
      ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
        ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    ∃ live : SymOutcome → Prop,
      LiveNonEmptyCond req live tgt ∧
      ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' := by
  have mkSingle : ∀ {tgt' : SymEvalTarget ctx} {post' : SymPost} {Ω' : SymState} (o₀ : SymOutcome),
      (match tgt' with | .intArms _ _ _ | .enumArms [] _ _ _ _ => False | _ => True) →
      post'.get o₀ = some Ω' → StateWF krate opaqueAdts ext Ω' →
      ∃ live : SymOutcome → Prop, LiveNonEmptyCond req live tgt' ∧
        ∀ o, live o → ∃ Ω₁, post'.get o = some Ω₁ ∧ StateWF krate opaqueAdts ext Ω₁ := by
    intro tgt' post' Ω' o₀ htgt hget hwf'
    refine ⟨(· = o₀), ?_, fun _ ho => ho ▸ ⟨_, hget, hwf'⟩⟩
    cases req with
    | false => trivial
    | true =>
      cases tgt' with
      | intArms => exact False.elim htgt
      | enumArms rem => cases rem with | nil => exact False.elim htgt | cons => exact ⟨o₀, rfl⟩
      | _ => exact ⟨o₀, rfl⟩
  have mkEmpty : ∀ {s : Statement} {post' : SymPost}, req = false →
      ∃ live : SymOutcome → Prop, LiveNonEmptyCond (ctx := ctx) req live (.stmt s) ∧
        ∀ o, live o → ∃ Ω₁, post'.get o = some Ω₁ ∧ StateWF krate opaqueAdts ext Ω₁ :=
    fun hreq => ⟨fun _ => False, by simp [LiveNonEmptyCond, hreq], fun _ hf => False.elim hf⟩
  revert hwf hnoloop
  induction hres with
  | assign hs₀ hrv hexpr hread hnoLB hwrite hpost hrel hrv_res =>
    intro hwf _
    dsimp only [SymEvalTargetWF] at hwf
    have hwf_rv := StateWFWithPending.evalRvalRange_of_residual hs₀ hwf hrv_res
    exact mkSingle .cont_normal trivial hpost
      (((hwf_rv.evalPlaceExprRange hexpr).hole_write_in hread hnoLB hrv.isLoanShr_false hwrite).stateRelWithEnv hrel)
  | setDiscriminant hexpr _ _ _ _ hread hnoLB _ _ htd henum hvd hfieldless hwrite hpost hrel =>
    intro hwf _
    dsimp only [SymEvalTargetWF] at hwf
    have hstep := StateWF.symEval_setDiscriminant hwf hexpr hread hnoLB htd henum hvd hfieldless hwrite hrel
    exact mkSingle .cont_normal trivial hpost hstep.2
  | storageLiveExtra _ hdead hpost hrel =>
    intro hwf _
    dsimp only [SymEvalTargetWF] at hwf
    have hstep := StateWF.symEval_storageLiveExtra hwf hdead hrel
    exact mkSingle .cont_normal trivial hpost hstep.2
  | storageLiveParam _ _ hpost => intro hwf _; exact mkSingle .cont_normal trivial hpost hwf
  | storageDead _ _ _ hdead hpost hrel =>
    intro hwf _
    dsimp only [SymEvalTargetWF] at hwf
    have hstep := StateWF.symEval_storageDead hwf hdead hrel
    exact mkSingle .cont_normal trivial hpost hstep.2
  | storageDeadParam _ hpost => intro hwf _; exact mkSingle .cont_normal trivial hpost hwf
  | placeMention hexpr _ hpost =>
    intro hwf _; dsimp only [SymEvalTargetWF] at hwf
    exact mkSingle .cont_normal trivial hpost (hwf.evalPlaceExpr hexpr)
  | dropConditionalBot hexpr _ _ _ _ hpost =>
    intro hwf _; dsimp only [SymEvalTargetWF] at hwf
    exact mkSingle .cont_normal trivial hpost (hwf.evalPlaceExpr hexpr)
  | dropActive _ hexpr _ _ _ _ hread hnoLB _ _ _ hwrite hpost hrel _ =>
    intro hwf _
    dsimp only [SymEvalTargetWF] at hwf
    have hstep := StateWF.symEval_dropActive hwf hexpr hread hnoLB hwrite hrel
    exact mkSingle .cont_normal trivial hpost hstep.2
  | «assert» hcond hpost =>
    intro hwf _; dsimp only [SymEvalTargetWF] at hwf
    exact mkSingle .cont_normal trivial hpost (StateWF.symEval_assert hwf hcond)
  | call hexpr hresPre hread hnoLB hdeinit hargs hresPost hwrite hpost hrel
      hargs_res hdag hord hnd hcov hP_nil hchecked =>
    intro hwf _
    dsimp only [SymEvalTargetWF] at hwf
    have hwf_args := StateWFWithPending.evalOperands_of_residual
      (StateWFWithPending.nil_iff.mpr ((hwf.evalPlaceExpr hexpr).hole_write_bot hread hnoLB hdeinit)) hargs_res
    rw [List.nil_append] at hwf_args
    obtain ⟨v_mid, hreadPost⟩ := SymHole.read?_isSome_of_write? hwrite
    have hnoLBPost := callDestNoLB_of_call hresPre hread hnoLB hdeinit hargs ‹_› hresPost hreadPost
    have hcallWF := CallSiteAbsMatchWFHyp.of_residual ‹_› hwf_args hdag hord hnd hcov hP_nil hchecked
    exact mkSingle .cont_normal trivial hpost
      (((hwf_args.callSiteAbsMatch hargs.hasLoans_false ‹_› hcallWF).hole_write_in
        hreadPost hnoLBPost (projOutDag_isLoanShr_false ‹CallSiteAbsMatch _ _ _ _ _ _ _ _›.hret_proj) hwrite).stateRelWithEnv hrel)
  | panicStmt | unwindTerminate _ | unwindResume | undefinedBehavior | unsupported _ _ =>
    intro _ hno
    cases req with | false => exact mkEmpty rfl | true => simp [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hno
  | switchConcreteBool blk _ ih =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    have hno' : TargetNonEmptyCond (ctx := ctx) req (.stmts blk.statements) := by
      cases req with
      | false => trivial
      | true =>
        exact blocksHaveNoAbortNoLoop_mem_dag
          (by simpa [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] using hno)
          (List.mem_of_getElem? ‹_›)
    have hr' := ih (hwf.evalOperand_scalar ‹_›).1 hno'
    cases req <;> exact hr'
  | switchSymBool _ _ ihT ihF =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    have hwf₁ := (hwf.evalOperand_scalar ‹_›).1
    cases req with
    | false =>
      obtain ⟨liveT, _, hlT⟩ := ihT hwf₁ trivial
      obtain ⟨liveF, _, hlF⟩ := ihF hwf₁ trivial
      exact ⟨fun o => liveT o ∨ liveF o, trivial, fun o ho => ho.elim (hlT o) (hlF o)⟩
    | true =>
      simp only [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hno
      obtain ⟨liveT, ⟨oT, hoT⟩, hlT⟩ := ihT hwf₁ (blocksHaveNoAbortNoLoop_mem_dag hno (List.mem_of_getElem? ‹_›))
      obtain ⟨liveF, _, hlF⟩ := ihF hwf₁ (blocksHaveNoAbortNoLoop_mem_dag hno (List.mem_of_getElem? ‹_›))
      exact ⟨fun o => liveT o ∨ liveF o, ⟨oT, Or.inl hoT⟩, fun o ho => ho.elim (hlT o) (hlF o)⟩
  | intArmsNil =>
    intro _ _
    exact ⟨fun _ => False, by cases req <;> trivial, fun _ hf => False.elim hf⟩
  | intArmsCons _ _ ihBr ihRest =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    cases req with
    | false =>
      obtain ⟨liveBr, _, hlBr⟩ := ihBr hwf trivial
      obtain ⟨liveRest, _, hlRest⟩ := ihRest hwf trivial
      exact ⟨fun o => liveBr o ∨ liveRest o, trivial, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
    | true =>
      dsimp only [TargetNonEmptyCond, SymEvalHasNonEmptyBranch] at hno
      obtain ⟨liveBr, _, hlBr⟩ := ihBr hwf (blocksHaveNoAbortNoLoop_mem_dag hno.1 (List.mem_of_getElem? ‹_›))
      obtain ⟨liveRest, _, hlRest⟩ := ihRest hwf ⟨hno.1, fun p hp => hno.2 p (.tail _ hp)⟩
      exact ⟨fun o => liveBr o ∨ liveRest o, trivial, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
  | switchInt _ _ ihArms ihDef =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    have hwf₁ := (hwf.evalOperand_scalar ‹_›).1
    cases req with
    | false =>
      obtain ⟨liveA, _, hlA⟩ := ihArms hwf₁ trivial
      obtain ⟨liveD, _, hlD⟩ := ihDef hwf₁ trivial
      exact ⟨fun o => liveA o ∨ liveD o, trivial, fun o ho => ho.elim (hlA o) (hlD o)⟩
    | true =>
      exact ihDef hwf₁ (blocksHaveNoAbortNoLoop_mem_dag
        (by simpa [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] using hno)
        (List.mem_of_getElem? ‹_›))
  | switchEnumConcrete blk _ ihBr =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    have hno' : TargetNonEmptyCond (ctx := ctx) req (.stmts blk.statements) := by
      cases req with
      | false => trivial
      | true =>
        exact blocksHaveNoAbortNoLoop_mem_dag
          (by simpa [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] using hno)
          (List.mem_of_getElem? ‹_›)
    have hr' := ihBr (hwf.evalPlaceExpr ‹_›) hno'
    cases req <;> exact hr'
  | enumArmsNil _ _ _ =>
    intro _ _
    exact ⟨fun _ => False, by cases req <;> trivial, fun _ hf => False.elim hf⟩
  | enumArmsCons _ _ ihBr ihRest =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    cases req with
    | false =>
      obtain ⟨liveBr, _, hlBr⟩ := ihBr (hwf _ (.head _)) trivial
      obtain ⟨liveRest, _, hlRest⟩ := ihRest (fun b hb => hwf b (.tail _ hb)) trivial
      exact ⟨fun o => liveBr o ∨ liveRest o, trivial, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
    | true =>
      dsimp only [TargetNonEmptyCond, SymEvalHasNonEmptyBranch] at hno
      obtain ⟨liveBr, ⟨oBr, hoBr⟩, hlBr⟩ := ihBr (hwf _ (.head _)) (blocksHaveNoAbortNoLoop_mem_dag hno (List.mem_of_getElem? ‹_›))
      obtain ⟨liveRest, _, hlRest⟩ := ihRest (fun b hb => hwf b (.tail _ hb)) hno
      exact ⟨fun o => liveBr o ∨ liveRest o, ⟨oBr, Or.inl hoBr⟩, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
  | switchEnumSym halign _ ihArms =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    have hbrWF : ∀ (br : ExpandEnumBranch), br ∈ _ → StateWF krate opaqueAdts ext br.state :=
      StateWF.symEval_switchEnumSym_states hwf ‹_› ‹_› ‹_› halign
    cases req with
    | false => exact ihArms hbrWF trivial
    | true =>
      simp only [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hno
      obtain ⟨live, hne, hl⟩ := ihArms hbrWF hno
      obtain ⟨br0, rest, hrem⟩ := List.exists_cons_of_ne_nil (hnonemptyEnum rfl ‹_›)
      rw [hrem] at hne
      exact ⟨live, hne, hl⟩
  | loop _ ihBody =>
    intro hwf hno
    cases req with
    | false =>
      dsimp only [SymEvalTargetWF] at hwf
      obtain ⟨liveB, _, hlB⟩ := ihBody (hwf.stateRelWithEnv ‹_›) trivial
      let shift : SymOutcome → SymOutcome :=
        fun | .cont_normal => .brk 0 | .brk d => .brk (d + 1) | .cont_loop d => .cont_loop (d + 1) | .ret => .ret
      refine ⟨fun o => liveB (shift o), trivial, fun o ho => ?_⟩
      obtain ⟨Ω', hget', hwf'⟩ := hlB (shift o) ho
      cases o <;> exact ⟨Ω', by simpa [shift, SymPost.get, SymPost.enterLoop] using hget', hwf'⟩
    | true => simp [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hno
  | «break» d hpost => intro hwf _; exact mkSingle (.brk d) trivial hpost hwf
  | «continue» d hpost => intro hwf _; exact mkSingle (.cont_loop d) trivial hpost hwf
  | «return» _ _ hpost => intro hwf _; exact mkSingle .ret trivial hpost hwf
  | nop hpost =>
    intro hwf _
    exact ⟨(· = .cont_normal), by cases req <;> simp [LiveNonEmptyCond, SymEvalLiveNonEmpty],
      fun _ ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | nil hpost =>
    intro hwf _
    exact ⟨(· = .cont_normal), by cases req <;> simp [LiveNonEmptyCond, SymEvalLiveNonEmpty],
      fun _ ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | cons _ _ ihS ihSS =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    obtain ⟨liveS, hneS_cond, hlS⟩ := ihS hwf (by
      cases req with | false => trivial | true => simp [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop] at hno ⊢; exact hno.1)
    by_cases hcont : liveS .cont_normal
    · obtain ⟨Ω_m, hget_m, hwf_m⟩ := hlS .cont_normal hcont
      simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hget_m; subst hget_m
      obtain ⟨liveSS, hneSS_cond, hlSS⟩ := ihSS hwf_m (by
        cases req with | false => trivial | true => simp [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop] at hno ⊢; exact hno.2)
      refine ⟨fun o => (o ≠ .cont_normal ∧ liveS o) ∨ liveSS o, ?_, fun o ho => ?_⟩
      · cases req with | false => trivial | true => obtain ⟨oSS, hoSS⟩ := hneSS_cond; exact ⟨oSS, Or.inr hoSS⟩
      · rcases ho with ⟨hne, hs⟩ | hss
        · obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
          cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret => exact ⟨Ω', by simpa [SymPost.get, SymPost.withNormal] using hget', hwf'⟩
        · exact hlSS o hss
    · refine ⟨fun o => o ≠ .cont_normal ∧ liveS o, ?_, fun o ⟨hne', hs⟩ => ?_⟩
      · cases req with | false => trivial | true => obtain ⟨oS, hoS⟩ := hneS_cond; exact ⟨oS, fun hc => hcont (hc ▸ hoS), hoS⟩
      · obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
        cases o with | cont_normal => exact absurd rfl hne' | brk _ | cont_loop _ | ret => exact ⟨Ω', by simpa [SymPost.get, SymPost.withNormal] using hget', hwf'⟩
  | consDiverge _ ihS =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    obtain ⟨liveS, hneS_cond, hlS⟩ := ihS hwf (by
      cases req with | false => trivial | true => simp [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop] at hno ⊢; exact hno.1)
    refine ⟨fun o => o ≠ .cont_normal ∧ liveS o, ?_, fun o ⟨hne', hs⟩ => ?_⟩
    · cases req with | false => trivial | true => obtain ⟨oS, hoS⟩ := hneS_cond; exact ⟨oS, fun hc => by obtain ⟨_, hget', _⟩ := hlS .cont_normal (hc ▸ hoS); simp [SymPost.get] at hget', hoS⟩
    · obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
      cases o with | cont_normal => exact absurd rfl hne' | brk _ | cont_loop _ | ret => exact ⟨Ω', by simpa [SymPost.get] using hget', hwf'⟩
  | shallowBoxDrop _ _ hb_expr _ _ _ _ _ hb_read htmp_expr _ htmp_res _ _ _ htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr _ _ _ _ _ hdest_read hdest_noLB hw_dest _ ihRest =>
    intro hwf hno
    dsimp only [SymEvalTargetWF] at hwf
    have hdropWF := StateWF.symEval_shallowBoxDrop_step hwf hb_expr hb_read
      htmp_expr htmp_res htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_read hdest_noLB hw_dest
    have hr' := ihRest hdropWF.2.2 (by
      cases req with
      | false => trivial
      | true => simp only [TargetNonEmptyCond, SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop, stmtHasNoAbortNoLoop, Bool.and_eq_true] at hno ⊢
                exact hno.2.2)
    cases req <;> exact hr'
  | reorgPre _ ihRest =>
    intro hwf hno
    exact ihRest (by cases ‹SymEvalTarget ctx› <;> first | exact hwf | exact StateWF.reorgWithEnv hwf ‹_›) hno
  | stateRelPre _ ihRest =>
    intro hwf hno
    exact ihRest (by cases ‹SymEvalTarget ctx› <;> first | exact hwf | exact StateWF.stateRelWithEnv hwf ‹_›) hno
  | postWeaken _ ihBody =>
    intro hwf hno
    obtain ⟨live₁, hne, hl₁⟩ := ihBody hwf hno
    refine ⟨live₁, hne, fun o ho => ?_⟩
    obtain ⟨Ω₁, hget₁, hwf₁⟩ := hl₁ o ho
    obtain ⟨Ω₂, hget₂, hrel⟩ := ‹SymPostRefines _ _ _ _ _ _ _› o Ω₁ hget₁
    exact ⟨Ω₂, hget₂, hwf₁.stateRelWithEnv hrel⟩

/-- Full 29-constructor `SymEval` reachability preservation from `SymEval.ResidualWF`
    (`callDestNoLB` completely discharged internally via `callDestNoLB_of_call`). -/
theorem SymEval.stateWF_reaches_of_residual {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {dropOracle : DropSpecOracle Eff krate ctx}
    {callOracle : CallSpecOracle Eff krate ctx} {argCount : Nat} {ext : ExtSigEnv} {Ω : SymState} {tgt : SymEvalTarget ctx}
    {post : SymPost} {it} {heval : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it}
    (hwf : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt) (hres : SymEval.ResidualWF ext heval) :
    ∃ live : SymOutcome → Prop, ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' := by
  obtain ⟨live, _, hl⟩ := symEval_reaches_residual_aux false hwf hres trivial (fun h => by cases h)
  exact ⟨live, hl⟩

theorem SymEvalStmtsCharon.stateWF_reaches_of_residual {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {dropOracle : DropSpecOracle Eff krate ctx}
    {callOracle : CallSpecOracle Eff krate ctx} {argCount : Nat} {ext : ExtSigEnv} {Ω : SymState} {ss : List Statement}
    {post : SymPost} {it} {heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω ss post it}
    (hwf : StateWF krate opaqueAdts ext Ω) (hres : SymEval.ResidualWF ext heval) :
    ∃ live : SymOutcome → Prop, ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' :=
  SymEval.stateWF_reaches_of_residual (tgt := .stmts ss) hwf hres

private theorem symEval_reaches_nonempty_of_residual {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {dropOracle : DropSpecOracle Eff krate ctx}
    {callOracle : CallSpecOracle Eff krate ctx} {argCount : Nat} {ext : ExtSigEnv} {Ω : SymState} {tgt : SymEvalTarget ctx}
    {post : SymPost} {it} {heval : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it}
    (hwf : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt) (hres : SymEval.ResidualWF ext heval)
    (hnoloop : SymEvalHasNonEmptyBranch tgt)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    ∃ live : SymOutcome → Prop,
      SymEvalLiveNonEmpty live tgt ∧ ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' :=
  symEval_reaches_residual_aux true hwf hres hnoloop (fun _ => hnonemptyEnum)

/-- For abort/loop-free `SymPost.ofNormal Ω_fin` under `SymEval.ResidualWF`, `SymEvalStmtsCharon` preserves `StateWF`. -/
theorem StateWF.symEval_ofNormal_noAbortNoLoop_of_residual {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {dropOracle : DropSpecOracle Eff krate ctx}
    {callOracle : CallSpecOracle Eff krate ctx} {argCount : Nat} {ext : ExtSigEnv} {Ω Ω_fin : SymState} {ss : List Statement}
    {it} {heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω ss (SymPost.ofNormal Ω_fin) it}
    (hwf : StateWF krate opaqueAdts ext Ω) (hres : SymEval.ResidualWF ext heval) (hno : stmtsHaveNoAbortNoLoop ss = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    StateWF krate opaqueAdts ext Ω_fin := by
  obtain ⟨live, ⟨o, ho⟩, hl⟩ := symEval_reaches_nonempty_of_residual (tgt := .stmts ss) hwf hres hno hnonemptyEnum
  obtain ⟨Ω', hget', hwf'⟩ := hl o ho
  cases o <;> simp [SymPost.get, SymPost.ofNormal] at hget'
  subst hget'; exact hwf'

/-- For abort/loop-free `SymPost.ofRet Ω_ret` under `SymEval.ResidualWF`, `SymEvalStmtsCharon` preserves `StateWF`. -/
theorem StateWF.symEval_ofRet_noAbortNoLoop_of_residual {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {dropOracle : DropSpecOracle Eff krate ctx}
    {callOracle : CallSpecOracle Eff krate ctx} {argCount : Nat} {ext : ExtSigEnv} {Ω Ω_ret : SymState} {ss : List Statement}
    {it} {heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω ss (SymPost.ofRet Ω_ret) it}
    (hwf : StateWF krate opaqueAdts ext Ω) (hres : SymEval.ResidualWF ext heval) (hno : stmtsHaveNoAbortNoLoop ss = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    StateWF krate opaqueAdts ext Ω_ret := by
  obtain ⟨live, ⟨o, ho⟩, hl⟩ := symEval_reaches_nonempty_of_residual (tgt := .stmts ss) hwf hres hno hnonemptyEnum
  obtain ⟨Ω', hget', hwf'⟩ := hl o ho
  cases o <;> simp [SymPost.get, SymPost.ofRet] at hget'
  subst hget'; exact hwf'

/-- Syntactic check that an operand carries zero residual WF side-conditions (`.Move` or `.Const`). -/
def opResidualFree : Operand → Bool
  | .Move _ | .Const _ => true
  | .Copy _ => false

/-- Syntactic check that an rvalue carries zero residual WF side-conditions (excludes `.Copy`, `.Repeat`, raw ops). -/
def rvalResidualFree : Rvalue → Bool
  | .Use op _ => opResidualFree op
  | .Ref _ _ => true
  | .UnaryOp _ op => opResidualFree op
  | .BinaryOp _ _ _ | .Discriminant _ | .Len _ _ _ => true
  | .Aggregate _ ops => ops.all opResidualFree
  | _ => false

/-- Syntactic check that a statement carries zero residual WF side-conditions (straight-line, no `.Call`/`.Switch`/`.Loop`/`.Copy`). -/
def stmtResidualFree : Statement → Bool
  | .Assign _ rv => rvalResidualFree rv
  | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _ | .PlaceMention _
  | .Drop _ _ _ _ | .Assert _ _ | .Return | .Nop | .Panic _ _
  | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _
  | .Break _ | .Continue _ => true
  | .Call _ _ _ | .Switch _ _ | .Loop _ => false

/-- Syntactic check that all statements in a list carry zero residual WF side-conditions. -/
def stmtsResidualFree (ss : List Statement) : Bool := ss.all stmtResidualFree

/-- Target-level syntactic residual-freeness check. -/
def targetResidualFree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} : SymEvalTarget ctx → Bool
  | .stmt s => stmtResidualFree s
  | .stmts ss => stmtsResidualFree ss
  | .intArms _ _ _ | .enumArms _ _ _ _ _ => false

private theorem evalOperandRangeWFHyp_of_residualFree {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {pending : List SymVal} {s₀ s₁ : SymId} {Ω Ω' : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {it}
    (hfr : opResidualFree op = true)
    (_ : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) :
    EvalOperandWFHyp krate ext Ω' pending op v := by
  cases op <;> simp [opResidualFree] at hfr <;> exact trivial

theorem EvalOperandsRange.residualWF_of_free {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {pending : List SymVal} {s₀ s₁ : SymId} {Ω Ω' : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy} {it}
    (hfree : ops.all opResidualFree = true) (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it) :
    EvalOperandsRange.ResidualWF ext pending hops := by
  revert pending hfree
  induction hops with
  | nil hle => intro pending _; exact .nil pending hle _
  | single hop heqR _ =>
    intro pending hfree
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hfree
    exact .single hop (heqR := heqR) (evalOperandRangeWFHyp_of_residualFree hfree hop)
  | cons hop _ heqR _ ihRest =>
    intro pending hfree
    rw [List.all_cons, Bool.and_eq_true] at hfree
    exact .cons hop _ (heqR := heqR) (evalOperandRangeWFHyp_of_residualFree hfree.1 hop) (ihRest hfree.2)

theorem EvalRvalRange.residualWF_of_free {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {v : SymVal} {τ : SymTy} {it}
    (hfree : rvalResidualFree rv = true) (hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it) :
    EvalRvalRange.ResidualWF ext hrv := by
  have hrv0 := hrv
  cases hrv with
  | use hop => exact .use hop (evalOperandRangeWFHyp_of_residualFree hfree hop)
  | unsizeArrayShr hop hnoBor hshrArr =>
    exact .unsizeArrayShr hop (hnoBor := hnoBor) (hshrArr := hshrArr) (evalOperandRangeWFHyp_of_residualFree hfree hop)
  | unsizeArrayMut hop hnoBor hloanArr =>
    exact .unsizeArrayMut _ _ _ hop (hnoBor := hnoBor) (hloanArr := hloanArr) (evalOperandRangeWFHyp_of_residualFree hfree hop)
  | unsizeArrayRes hop hnoBor hshrArr =>
    exact .unsizeArrayRes _ _ _ hop (hnoBor := hnoBor) (hshrArr := hshrArr) (evalOperandRangeWFHyp_of_residualFree hfree hop)
  | aggregateTuple htup hops heq =>
    exact .aggregateTuple (htup := htup) (heq := heq) hops (EvalOperandsRange.residualWF_of_free hfree hops)
  | aggregateStruct hbuiltin hnotOp hadtTy hfields hops =>
    exact .aggregateStruct (hbuiltin := hbuiltin) (hnotOp := hnotOp) (hadtTy := hadtTy)
      (hfields := hfields) hops (EvalOperandsRange.residualWF_of_free hfree hops)
  | aggregateEnum hbuiltin hnotOp hadtTy hfields hops =>
    exact .aggregateEnum _ _ _ _ (hbuiltin := hbuiltin) (hnotOp := hnotOp) (hadtTy := hadtTy)
      hfields hops (EvalOperandsRange.residualWF_of_free hfree hops)
  | aggregateArray hlen hops => exact .aggregateArray (hlen := hlen) hops (EvalOperandsRange.residualWF_of_free hfree hops)
  | repeatArray => simp [rvalResidualFree] at hfree
  | unaryScalar _ hunop _ _ =>
    exact .nonOperand hrv0 (by
      rcases hunop with rfl | ⟨_, rfl⟩ | rfl <;> rfl)
  | boxDerefTransmute _ hkind _ _ _ _ _ =>
    exact .nonOperand hrv0 (by
      rcases hkind with rfl | ⟨_, rfl, _⟩ <;> rfl)
  | refSharedAlloc | refSharedReuse | refSharedStatic | refMut | refTwoPhase | refFake
  | binaryScalar | binaryChecked | discriminantConcrete | discriminantSym | lenArray | lenSlice =>
    exact .nonOperand hrv0 rfl

/-- Automatic discharge of `SymEval.ResidualWF` for any straight-line `Copy`/`Repeat`/`Call`/`Switch`/`Loop`-free target. -/
theorem SymEval.residualWF_of_trivial {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv}
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hfree : targetResidualFree tgt = true)
    (heval : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it) :
    SymEval.ResidualWF ext heval :=
  SymEval.rec
    (motive := fun _ tgt _ _ heval => targetResidualFree tgt = true → SymEval.ResidualWF ext heval)
    (fun {Ω Ω₁ Ω₂ Ω₃ Ω₄ dest rv sp it_pl v_new v_old τ_new τ_dest h_dest it_rv xf_rel post s₀ s₁ s₂}
        hs₀ hrv hexpr hbounds hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hpost hrel hfr =>
      .assign hs₀ hrv hexpr (hbounds := hbounds) (hres := hres) (hbox := hbox) (hnotInShr := hnotInShr)
        hread hnoLB (htyDest := htyDest) (htyEq := htyEq) hwrite hpost hrel (EvalRvalRange.residualWF_of_free hfr hrv))
    (fun hexpr hbounds hres hbox hnotInShr hread hnoLB hdestTy hnotOp htd henum hvd hfieldless hwrite hpost hrel _ =>
      .setDiscriminant hexpr hbounds hres hbox hnotInShr hread hnoLB hdestTy hnotOp htd henum hvd hfieldless hwrite hpost hrel)
    (fun hgt hdead hpost hrel _ => .storageLiveExtra hgt hdead hpost hrel)
    (fun hle hlive hpost _ => .storageLiveParam hle hlive hpost)
    (fun hgt hbox hty hdead hpost hrel _ => .storageDead hgt hbox hty hdead hpost hrel)
    (fun hle hpost _ => .storageDeadParam hle hpost)
    (fun hexpr hbounds hpost _ => .placeMention hexpr hbounds hpost)
    (fun {Ω Ω₁ pl fnPtr uw sp it_pl h_pl ty post} hexpr hbounds hres hbox hbot hpost _ =>
      .dropConditionalBot (fnPtr := fnPtr) (uw := uw) hexpr hbounds hres hbox hbot hpost)
    (fun {Ω Ω₁ Ω₂ Ω₃ pl fnPtr kind uw sp it_pl h_pl v ty post xf_rel}
        valOf hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hnonNoop hwrite hpost hrel hval _ =>
      .dropActive (kind := kind) (uw := uw) valOf hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hnonNoop hwrite hpost hrel hval)
    (fun {Ω Ω₁ data uw v_c it_c post} hcond hpost _ => .assert (uw := uw) hcond hpost)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (fun _ => .panicStmt)
    (fun _ _ _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (fun _ _ _ _ _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (fun hfr => by simp [targetResidualFree] at hfr)
    (fun _ _ _ _ _ _ hfr => by simp [targetResidualFree] at hfr)
    (fun _ _ _ _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (fun _ _ _ _ _ _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (by intros; simp [targetResidualFree] at *)
    (fun _ _ _ _ _ hfr => by simp [targetResidualFree] at hfr)
    (fun _ _ _ _ _ _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (fun _ _ _ hfr => by simp [targetResidualFree, stmtResidualFree] at hfr)
    (fun {Ω} d {post} hpost _ => .break d hpost)
    (fun {Ω} d {post} hpost _ => .continue d hpost)
    (fun {Ω v_ret post} hlive howned hpost _ => .return hlive howned hpost)
    (fun {Ω} fid {post} _ => .unwindTerminate fid)
    (fun {Ω post} _ => .unwindResume)
    (fun {Ω post} _ => .undefinedBehavior)
    (fun {Ω post} hpost _ => .nop hpost)
    (fun {Ω} tag {post} hpost _ => .unsupported tag hpost)
    (fun {Ω post} hpost _ => .nil hpost)
    (fun _ _ ihS ihSS hfr => by
      simp only [targetResidualFree, stmtsResidualFree, List.all_cons, Bool.and_eq_true] at hfr
      exact .cons (ihS hfr.1) (ihSS hfr.2))
    (fun _ ihS hfr => by
      simp only [targetResidualFree, stmtsResidualFree, List.all_cons, Bool.and_eq_true] at hfr
      exact .consDiverge (ihS hfr.1))
    (fun hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
        htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
        hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read hdest_noLB hw_dest _ ihRest hfr => by
      simp only [targetResidualFree, stmtsResidualFree, List.all_cons, Bool.and_eq_true] at hfr
      exact .shallowBoxDrop hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
        htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
        hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read hdest_noLB hw_dest
        (ihRest hfr.2.2))
    (fun hreorg hrest htgt ihRest hfr => .reorgPre (hreorg := hreorg) (hrest := hrest) (htgt := htgt) (ihRest hfr))
    (fun hrel hrest htgt ihRest hfr => .stateRelPre (hrel := hrel) (hrest := hrest) (htgt := htgt) (ihRest hfr))
    (fun hbody hweak htgt ihBody hfr => .postWeaken (hbody := hbody) (hweak := hweak) (htgt := htgt) (ihBody hfr))
    heval hfree

end MinimalResidualSymEval

/-! ## Section 4: Top-Level `BorrowChecksCharonGen` & `BorrowChecksDropGlue` `StateWF` Theorems -/

section CertificateStateWF

/-- Canonical external signature environment of a `BorrowChecksCharonGen` certificate. -/
def BorrowChecksCharonGen.extEnv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel} {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env) : ExtSigEnv :=
  ExtSigEnv.ofInitEntries cert.initRes.info cert.initRes.extEntries cert.initRes.extEntriesPipe

/-- Entry `StateWF` for any `BorrowChecksCharonGen` certificate (`InitSymDag.stateWF`). -/
theorem BorrowChecksCharonGen.initStateWF {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel} {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env) :
    StateWF krate opaqueAdts cert.extEnv cert.initRes.state := InitSymDag.stateWF cert.hinit

/-- Existential residual-WF certificate witness for `BorrowChecksCharonGen` (`[P1-A]`):
    packages a concrete `SymEvalStmtsCharon` derivation `heval` satisfying `SymEval.ResidualWF`,
    `FinalSymDag`, and `FinalRetExtract` (avoiding universal quantification over colliding `RefreshCopyVal` derivations). -/
def BorrowChecksCharonGen.HasResidualWF {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel} {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) : Prop :=
  let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
  let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
  let ctx : PolyTyCtx Eff krate fd := { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
  let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
  ∃ (Ω_end Ω_fin : SymState) (contract : FinalSymContract) (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
    (valOf : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output))
    (heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle cert.sb.argCount cert.initRes.state cert.sb.body.statements (SymPost.ofRet Ω_end) it),
    SymEval.ResidualWF cert.extEnv heval ∧ FinalSymDag krate cert.initRes Ω_end opaqueAdts Ω_fin contract ∧
    FinalRetExtract krate opaqueAdts fd ctx sglob Ω_end contract valOf

theorem BorrowChecksCharonGen.hasResidualWF_of_trivial {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel} {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (hfree : stmtsResidualFree cert.sb.body.statements = true) :
    cert.HasResidualWF tyCarriers constVals layouts dicts := by
  obtain ⟨_, Ω_end, Ω_fin, contract, it, valOf, heval, hfin, hret, _⟩ := cert.hcert tyCarriers constVals layouts dicts
  exact ⟨Ω_end, Ω_fin, contract, it, valOf, heval, SymEval.residualWF_of_trivial (tgt := .stmts cert.sb.body.statements) hfree heval, hfin, hret⟩

/-- End-to-end exit `StateWF` & `FinalSymDag.exitFacts` for `BorrowChecksCharonGen`
    (supporting loops and abort branches whenever the certificate reaches `.ret`). -/
theorem BorrowChecksCharonGen.exitStateWF_reaches {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel} {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (hres : cert.HasResidualWF tyCarriers constVals layouts dicts) :
    ∃ (Ω_end Ω_fin : SymState) (contract : FinalSymContract) (live : SymOutcome → Prop),
      FinalSymDag krate cert.initRes Ω_end opaqueAdts Ω_fin contract ∧
      (∀ o, live o → o = .ret ∧ StateWF krate opaqueAdts cert.extEnv Ω_end) ∧
      (live .ret → StateWF krate opaqueAdts cert.extEnv Ω_end ∧ StateWF krate opaqueAdts cert.extEnv Ω_fin ∧
        ValWF krate false contract.retVal false ∧ contract.retVal.isOwnedReturned = true ∧
        contract.retVal.hasLoans = false ∧ contract.retVal.hasOuterLoan = false ∧
        contract.retVal.hasResBorrow = false ∧ Ω_fin.getLocal? 0 = some (.live contract.retVal) ∧
        Ω_fin.anons = ∅ ∧ (∀ x s, x ≠ 0 → Ω_fin.getLocal? x = some s → ∃ ty, s = .live (.bot ty)) ∧
        (∀ A ∈ Ω_fin.abs, A.canEnd = false)) := by
  obtain ⟨Ω_end, Ω_fin, contract, it, _, heval, hres_ev, hfin, _⟩ := hres
  obtain ⟨live, hl⟩ := SymEvalStmtsCharon.stateWF_reaches_of_residual cert.initStateWF hres_ev
  refine ⟨Ω_end, Ω_fin, contract, live, hfin, fun o ho => ?_, fun hret => ?_⟩
  · obtain ⟨Ω', hget', hwf'⟩ := hl o ho; cases o <;> simp [SymPost.get, SymPost.ofRet] at hget'; subst hget'; exact ⟨rfl, hwf'⟩
  · obtain ⟨Ω', hget', hwf_end⟩ := hl .ret hret; simp [SymPost.get, SymPost.ofRet] at hget'; subst hget'
    exact ⟨hwf_end, FinalSymDag.stateWF hwf_end hfin, FinalSymDag.exitFacts hwf_end hfin⟩

/-- End-to-end `StateWF` + `FinalSymDag.exitFacts` for `BorrowChecksCharonGen` on
    abort- and loop-free bodies (`InitSymDag` → `SymEvalStmtsCharon` → `FinalSymDag`). -/
theorem BorrowChecksCharonGen.exitStateWF {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel} {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly_itree opaqueAdts calleeSpecs l1Env)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (hno : stmtsHaveNoAbortNoLoop cert.sb.body.statements = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ [])
    (hres : cert.HasResidualWF tyCarriers constVals layouts dicts) :
    ∃ (Ω_end Ω_fin : SymState) (contract : FinalSymContract),
      FinalSymDag krate cert.initRes Ω_end opaqueAdts Ω_fin contract ∧
      StateWF krate opaqueAdts cert.extEnv Ω_end ∧ StateWF krate opaqueAdts cert.extEnv Ω_fin ∧
      ValWF krate false contract.retVal false ∧ contract.retVal.isOwnedReturned = true ∧
      contract.retVal.hasLoans = false ∧ contract.retVal.hasOuterLoan = false ∧
      contract.retVal.hasResBorrow = false ∧ Ω_fin.getLocal? 0 = some (.live contract.retVal) ∧
      Ω_fin.anons = ∅ ∧ (∀ x s, x ≠ 0 → Ω_fin.getLocal? x = some s → ∃ ty, s = .live (.bot ty)) ∧
      (∀ A ∈ Ω_fin.abs, A.canEnd = false) := by
  obtain ⟨Ω_end, Ω_fin, contract, it, _, heval, hres_ev, hfin, _⟩ := hres
  have hwf_end := StateWF.symEval_ofRet_noAbortNoLoop_of_residual cert.initStateWF hres_ev hno hnonemptyEnum
  exact ⟨Ω_end, Ω_fin, contract, hfin, hwf_end, FinalSymDag.stateWF hwf_end hfin, FinalSymDag.exitFacts hwf_end hfin⟩

/-- Existential residual-WF certificate witness for `BorrowChecksDropGlue` (`[P1-A]`). -/
def BorrowChecksDropGlue.HasResidualWF {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) : Prop :=
  let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
  let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
  let ctx : PolyTyCtx Eff krate fd := { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
  let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
  ∃ (Ω_end : SymState) (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
    (heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle cert.sb.argCount cert.Ω₀ cert.sb.body.statements (SymPost.ofRet Ω_end) it),
    SymEval.ResidualWF { mutLoans := [ptrLoan] } heval ∧ FinalSymDropGlue ty ptrLoan v_init Ω_end

theorem BorrowChecksDropGlue.hasResidualWF_of_trivial {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (hfree : stmtsResidualFree cert.sb.body.statements = true) :
    cert.HasResidualWF tyCarriers constVals layouts dicts := by
  obtain ⟨_, Ω_end, it, heval, hfin, _⟩ := cert.hcert tyCarriers constVals layouts dicts
  exact ⟨Ω_end, it, heval, SymEval.residualWF_of_trivial (tgt := .stmts cert.sb.body.statements) hfree heval, hfin⟩

/-- Entry `StateWF` for `BorrowChecksDropGlue` with explicit clean entry invariants. -/
theorem BorrowChecksDropGlue.initStateWF {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env)
    (hanons : cert.Ω₀.anons = ∅) (hstat : cert.Ω₀.staticLoans = ∅) (habs : cert.Ω₀.abs = [])
    (hdead : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, cert.Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ)
    (hval : ValWF krate false v_init false) (hnoLB : v_init.hasLoans = false ∧ v_init.hasBorrows = false)
    (huniqSym : (symsInVal v_init).Nodup) : StateWF krate opaqueAdts { mutLoans := [ptrLoan] } cert.Ω₀ :=
  StateWF.of_initSymDropGlue cert.hinit hanons hstat habs hdead hval hnoLB huniqSym

/-- Entry `StateWF` for `BorrowChecksDropGlue` with canonical 2-local `Ω₀`. -/
theorem BorrowChecksDropGlue.initStateWF_canonical {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env)
    (hΩ₀ : cert.Ω₀ = (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut ptrLoan v_init)))
    (hval : ValWF krate false v_init false) (hnoLB : v_init.hasLoans = false ∧ v_init.hasBorrows = false) (huniqSym : (symsInVal v_init).Nodup) :
    StateWF krate opaqueAdts { mutLoans := [ptrLoan] } cert.Ω₀ := by
  rw [hΩ₀]; exact StateWF.initDropGlue (ty := ty) cert.hinit.initNonBot hval hnoLB huniqSym

/-- End-to-end exit `StateWF` & `FinalSymDropGlueFacts` for `BorrowChecksDropGlue` on
    abort- and loop-free destructor bodies (`InitSymDropGlue` → `SymEvalStmtsCharon` → `FinalSymDropGlue`). -/
theorem BorrowChecksDropGlue.exitStateWF {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env)
    (hwf_init : StateWF krate opaqueAdts { mutLoans := [ptrLoan] } cert.Ω₀) (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (hno : stmtsHaveNoAbortNoLoop cert.sb.body.statements = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ [])
    (hres : cert.HasResidualWF tyCarriers constVals layouts dicts) :
    ∃ Ω_end : SymState, FinalSymDropGlue ty ptrLoan v_init Ω_end ∧ StateWF krate opaqueAdts { mutLoans := [ptrLoan] } Ω_end ∧ FinalSymDropGlueFacts krate ty ptrLoan v_init Ω_end := by
  obtain ⟨Ω_end, it, heval, hres_ev, hfin⟩ := hres
  have hwf_end := StateWF.symEval_ofRet_noAbortNoLoop_of_residual hwf_init hres_ev hno hnonemptyEnum
  exact ⟨Ω_end, hfin, hwf_end, StateWF.finalSymDropGlue hwf_end hfin⟩

/-- Canonical specialization combining `BorrowChecksDropGlue.initStateWF_canonical` & `exitStateWF`. -/
theorem BorrowChecksDropGlue.exitStateWF_canonical {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (cert : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel dropModel opaqueAdts calleeSpecs l1Env)
    (hΩ₀ : cert.Ω₀ = (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut ptrLoan v_init)))
    (hval : ValWF krate false v_init false) (hnoLB : v_init.hasLoans = false ∧ v_init.hasBorrows = false)
    (huniqSym : (symsInVal v_init).Nodup) (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (hno : stmtsHaveNoAbortNoLoop cert.sb.body.statements = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ [])
    (hres : cert.HasResidualWF tyCarriers constVals layouts dicts) :
    ∃ Ω_end : SymState, FinalSymDropGlue ty ptrLoan v_init Ω_end ∧ StateWF krate opaqueAdts { mutLoans := [ptrLoan] } Ω_end ∧ FinalSymDropGlueFacts krate ty ptrLoan v_init Ω_end :=
  cert.exitStateWF (cert.initStateWF_canonical hΩ₀ hval hnoLB huniqSym) tyCarriers constVals layouts dicts hno hnonemptyEnum hres

end CertificateStateWF

/-! ## Section 5: Kernel-Checked End-to-End Sanity Canaries -/

section TopLevelCanaries

private abbrev dagCanCrate : Crate :=
  { crateName := "nested_dag_wf_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private abbrev dagCanU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev dagCanU64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev dagCanUnitLLBC : MiniRust.LLBC.Reg.Ty := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩

/-- Canary 1 (`callDestNoLB_of_call`): overwriting `h_destPre` with `.bot`, moving an independent
    argument via `EvalOperands`, and running `CallSiteAbsMatch` yields `w.hasNoLoansOrBorrows = true`. -/
private example {Eff : Effect.{0}} {fd : FunDecl} {ctx : PolyTyCtx Eff dagCanCrate fd} {sglob : StaticGlobalSig Eff dagCanCrate fd ctx}
    {Ω_dest Ω_preArgs Ω_args Ω_mid : SymState} {info : InferredSigSlots} {sp_dest : SymPlace} {h_destPre h_destPost : SymHole}
    {v_old w v_ret : SymVal} {args : List Operand} {argVals : List SymVal} {inputTys : List SymTy} {it_args}
    (hresPre : ResolvePlace Ω_dest sp_dest h_destPre) (hreadPre : h_destPre.read? Ω_dest = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hdeinit : h_destPre.write? Ω_dest (.bot dagCanU64Sym) = some Ω_preArgs)
    (hargs : EvalOperands dagCanCrate [] ctx sglob Ω_preArgs args argVals inputTys Ω_args it_args)
    (matchAbs : CallSiteAbsMatch dagCanCrate [] fd Ω_args Ω_mid info argVals v_ret)
    (hresPost : ResolvePlace Ω_mid sp_dest h_destPost) (hreadPost : h_destPost.read? Ω_mid = some w) : w.hasNoLoansOrBorrows = true :=
  callDestNoLB_of_call hresPre hreadPre hnoLB hdeinit hargs matchAbs hresPost hreadPost

private def dagCanUnitSb : StructuredBody :=
  { argCount := 0, locals := [{ index := 0, ty := dagCanUnitLLBC }],
    body := { statements := [.Assign { kind := .Local 0, ty := dagCanUnitLLBC } (.Use (.Const { kind := .Adt none [], ty := dagCanUnitLLBC }) false), .Return] } }
private def dagCanUnitFd : FunDecl :=
  { id := 0, itemMeta := { name := "ret_unit", shortName := "ret_unit" }, generics := {}, signature := { inputs := [], output := dagCanUnitLLBC }, body := some dagCanUnitSb }

private theorem dagCanUnitRetTyEq {tyCarriers : Fin dagCanUnitFd.generics.numTypes → Type} {constVals : Fin dagCanUnitFd.generics.numConsts → Int}
    {layouts : Fin dagCanUnitFd.generics.numTypes → RustLayout} (dicts : TraitDictTuple EmptyE dagCanCrate dagCanUnitFd tyCarriers constVals layouts) :
    ReturnAndBackTuple EmptyE dagCanCrate dagCanUnitFd tyCarriers constVals dicts (fun _ _ _ => none) 64 = Unit := by
  have h1 : (inferSigSlots? dagCanCrate 64 dagCanUnitFd).map (fun i => (i.sig.output, i.sig.hasNonStaticMutSignature)) = some (.unit, false) := by cbv
  cases h : inferSigSlots? dagCanCrate 64 dagCanUnitFd with
  | none => simp [h] at h1
  | some info =>
    rw [h] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    simp only [ReturnAndBackTuple, h, h1.2, Bool.false_eq_true, ↓reduceIte, h1.1]
    exact ({ tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 } : PolyTyCtx EmptyE dagCanCrate dagCanUnitFd).carrier_unit

private def dagCanUnitModel : PolyFnITreeModel EmptyE dagCanCrate dagCanUnitFd := fun _ _ _ dicts _ => pure (cast (dagCanUnitRetTyEq dicts).symm ())

private def dagCanUnitCertBool : Bool :=
  match mkInitSymResult? dagCanCrate dagCanUnitFd 64 with
  | some initRes =>
    let Ω_end := initRes.state.setLocal 0 (.live (.tuple []))
    (inferSigSlots? dagCanCrate 64 dagCanUnitFd == some initRes.info) && (initRes.info.sig.output == .unit) &&
    (initRes.info.sig.hasNonStaticMutSignature == false) && (initRes.state.getLocal? 0 == some (.live (.bot .unit))) &&
    initRes.state.allBoxDerefPtrPlaces.isEmpty && Ω_end.allBoxDerefPtrPlaces.isEmpty && (checkFinalSymDag? dagCanCrate initRes Ω_end []).isSome
  | none => false

private theorem dagCanUnitCertBool_eq : dagCanUnitCertBool = true := by cbv
private theorem dagCanUnitSb_noAbortNoLoop : stmtsHaveNoAbortNoLoop dagCanUnitSb.body.statements = true := by cbv
private theorem dagCanUnitSb_residualFree : stmtsResidualFree dagCanUnitSb.body.statements = true := rfl
private abbrev dagCanNoopDrop {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} : DropSpecOracle Eff krate ctx :=
  { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () }
private theorem dagCanNoExpand {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hexp : ExpandSymEnum dagCanCrate [] Ω₁ (.symHole h_scrut) tyId branches) : branches ≠ [] := by cases hexp <;> simp at *

private theorem dagCanUnit_cert_exists (initRes : InitSymResult) (Ω_fin : SymState) (contract : FinalSymContract)
    (hinf : inferSigSlots? dagCanCrate 64 dagCanUnitFd = some initRes.info) (hout : initRes.info.sig.output = .unit)
    (hnonmut : initRes.info.sig.hasNonStaticMutSignature = false) (hloc0 : initRes.state.getLocal? 0 = some (.live (.bot .unit)))
    (hbdp : initRes.state.allBoxDerefPtrPlaces = []) (hbdp_end : (initRes.state.setLocal 0 (.live (.tuple []))).allBoxDerefPtrPlaces = [])
    (hfinDag : FinalSymDag dagCanCrate initRes (initRes.state.setLocal 0 (.live (.tuple []))) [] Ω_fin contract)
    (hret_eq : contract.retVal = .tuple []) (hinfo_eq : contract.info = initRes.info) (hinit : mkInitSymResult? dagCanCrate dagCanUnitFd 64 = some initRes) :
    ∃ cert : BorrowChecksCharonGen dagCanCrate dagCanUnitFd (fun _ _ _ => none) 64 dagCanUnitModel,
      cert.sb = dagCanUnitSb ∧ cert.initRes = initRes := by
  let Ω_end : SymState := initRes.state.setLocal 0 (.live (.tuple []))
  let cert : BorrowChecksCharonGen dagCanCrate dagCanUnitFd (fun _ _ _ => none) 64 dagCanUnitModel :=
    { sb := dagCanUnitSb, hsb := rfl, initRes := initRes, hinit := mkInitSymResult?_sound hinit,
      hcert := fun tyCarriers constVals layouts dicts => by
        let ctx : PolyTyCtx EmptyE dagCanCrate dagCanUnitFd := { tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 }
        let sglob : StaticGlobalSig EmptyE dagCanCrate dagCanUnitFd ctx := StaticGlobalSig.empty ctx
        have hout_c : contract.info.sig.output = .unit := hinfo_eq ▸ hout
        have heval_unit : EvalOperandRange dagCanCrate [] ctx sglob initRes.state.freshSym initRes.state.freshSym
            initRes.state (.Const { kind := .Adt none [], ty := dagCanUnitLLBC })
            (.tuple []) .unit initRes.state (fun env => pure (env, cast ctx.carrier_unit.symm ())) :=
          ⟨0, EvalOperandWithRange.constUnit (Nat.le_refl _) dagCanUnitLLBC⟩
        have hres0 := ResolvePlace.loc hloc0
        have hassign : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 0 initRes.state
            (.Assign { kind := .Local 0, ty := dagCanUnitLLBC } (.Use (.Const { kind := .Adt none [], ty := dagCanUnitLLBC }) false))
            ((SymPost.ofRet Ω_end).withNormal Ω_end) _ :=
          SymEval.assign (Nat.le_refl _) (.use heval_unit)
            (EvalPlaceExprRange.local initRes.state.freshSym initRes.state 0 dagCanUnitLLBC)
            ⟨PlaceDerefPrefixInit.of_resolvePlace hres0, .nil _⟩ hres0
            ⟨noAliasedBoxDerefPtr_of_root_ne (fun _ hm => by rw [hbdp] at hm; cases hm), by cbv⟩ rfl (by rw [SymHole.read?, hloc0]; rfl)
            (by cbv) (by cbv) (by cbv) (by simp [SymHole.write?, hloc0, Ω_end]) rfl (.nil _ (SymState.boxDerefPtrsAlive_of_nil hbdp_end))
        have hret : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 0 Ω_end .Return { SymPost.ofRet Ω_end with normal? := none } _ :=
          SymEval.return (by dsimp only [Ω_end]; rw [SymState.getLocal?_setLocal_self]) (by cbv) rfl
        have heval := SymEval.cons hassign (SymEval.consDiverge (ss := []) hret)
        refine ⟨StaticGlobalSig.empty_valid ctx initRes.state, Ω_end, Ω_fin, contract, _,
          fun _ => some (cast ((congrArg ctx.carrier hout_c).trans ctx.carrier_unit).symm ()), heval, hfinDag, ?_, ?_⟩
        · refine { hinf := hinfo_eq ▸ hinf, hval := fun env a => ?_ }
          have hss : Subsingleton (ctx.carrier contract.info.sig.output) := by rw [hout_c, ctx.carrier_unit]; exact inferInstance
          have hunit_ev : ∀ (τ : SymTy) (hτ : τ = .unit) (x : ctx.carrier τ),
              EvalSymVal dagCanCrate [] ctx (StaticGlobalSig.empty ctx) Ω_end env.vals (.tuple []) τ x := fun τ hτ x => by
            subst hτ; have hss_u : Subsingleton (ctx.carrier .unit) := ctx.carrier_unit.symm ▸ inferInstance
            have hx : x = cast ctx.carrier_unit.symm () := Subsingleton.elim _ _
            rw [hx]; exact EvalSymVal.tuple (τs := []) EvalSymValTuple.nil ctx.carrier_unit rfl
          rw [hret_eq]; exact ⟨fun _ => hunit_ev _ hout_c a, fun _ => by simp only [Option.some.injEq]; exact Subsingleton.elim _ _⟩
        · intro _ _ _ _ _ _ _
          have hmut_f : contract.info.sig.hasNonStaticMutSignature = false := hinfo_eq ▸ hnonmut
          dsimp only [dagCanUnitModel, evalFinalRetAndBacks]; simp only [pure_bind, hmut_f, Bool.false_eq_true]
          have hss : Subsingleton (ReturnAndBackTuple EmptyE dagCanCrate dagCanUnitFd tyCarriers constVals dicts (fun _ _ _ => none) 64) := (dagCanUnitRetTyEq dicts).symm ▸ inferInstance
          congr 1; exact Subsingleton.elim _ _ }
  exact ⟨cert, rfl, rfl⟩

/-- Canary 2 (`BorrowChecksCharonGen.initStateWF` & `exitStateWF`, `0` external hyps): `ret_unit : () -> ()`. -/
private example :
    ∃ (cert : BorrowChecksCharonGen dagCanCrate dagCanUnitFd (fun _ _ _ => none) 64 dagCanUnitModel),
      StateWF dagCanCrate [] cert.extEnv cert.initRes.state ∧
      ∃ (Ω_end Ω_fin : SymState) (contract : FinalSymContract), StateWF dagCanCrate [] cert.extEnv Ω_end ∧ StateWF dagCanCrate [] cert.extEnv Ω_fin ∧
        ValWF dagCanCrate false contract.retVal false ∧ contract.retVal.isOwnedReturned = true := by
  have hcbv := dagCanUnitCertBool_eq; unfold dagCanUnitCertBool at hcbv
  obtain ⟨initRes, hinit⟩ : ∃ r, mkInitSymResult? dagCanCrate dagCanUnitFd 64 = some r := by
    cases h : mkInitSymResult? dagCanCrate dagCanUnitFd 64 with | none => simp [h] at hcbv | some r => exact ⟨r, rfl⟩
  rw [hinit] at hcbv; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hcbv
  rcases hcbv with ⟨⟨⟨⟨⟨⟨hinf, hout⟩, hnonmut⟩, hloc0⟩, hbdp⟩, hbdp_end⟩, hfin_some⟩
  obtain ⟨⟨Ω_fin, contract⟩, hchk⟩ := Option.isSome_iff_exists.mp hfin_some
  have hfinDag := checkFinalSymDag?_sound hchk; have hfinDag0 := hfinDag
  rcases hfinDag0 with @⟨v_ret_fin, _, _, _, _, _, _, _, _, _, _, hret_loc_fin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcontract_eq_fin⟩
  have hret_eq : contract.retVal = .tuple [] := by rw [SymState.getLocal?_setLocal_self] at hret_loc_fin; cases hret_loc_fin; rw [hcontract_eq_fin]; rfl
  have hinfo_eq : contract.info = initRes.info := by rw [hcontract_eq_fin]; rfl
  obtain ⟨cert, hcert_sb, _⟩ := dagCanUnit_cert_exists initRes Ω_fin contract hinf hout hnonmut hloc0 hbdp hbdp_end hfinDag hret_eq hinfo_eq hinit
  have ⟨Ω_end', Ω_fin', contract', _, hwf_end, hwf_fin, hvalWF, hown, _⟩ :=
    cert.exitStateWF default default default PUnit.unit (by rw [hcert_sb]; exact dagCanUnitSb_noAbortNoLoop) dagCanNoExpand
      (cert.hasResidualWF_of_trivial default default default PUnit.unit (by rw [hcert_sb]; exact dagCanUnitSb_residualFree))
  exact ⟨cert, cert.initStateWF, Ω_end', Ω_fin', contract', hwf_end, hwf_fin, hvalWF, hown⟩

private def dagCanDropFn : MiniRust.LLBC.Reg.FnPtr := { kind := .Fun 99, generics := ⟨[], [], [], []⟩ }
private abbrev dagCanDropPl : MiniRust.LLBC.Reg.Place := { kind := .Projection { kind := .Local 1, ty := .RawPtr dagCanU64LLBC .Mut } .Deref, ty := dagCanU64LLBC }
private def dagCanDropSb : StructuredBody :=
  { argCount := 1, locals := [{ index := 0, ty := dagCanUnitLLBC }, { index := 1, ty := .RawPtr dagCanU64LLBC .Mut }],
    body := { statements := [.Drop dagCanDropPl dagCanDropFn .Precise { statements := [] },
      .Assign { kind := .Local 0, ty := dagCanUnitLLBC } (.Use (.Const { kind := .Adt none [], ty := dagCanUnitLLBC }) false), .Return] } }
private def dagCanDropFd : FunDecl :=
  { id := 1, itemMeta := { name := "drop_u64", shortName := "drop_u64" }, generics := {},
    signature := { inputs := [.RawPtr dagCanU64LLBC .Mut], output := dagCanUnitLLBC }, body := some dagCanDropSb }
private def dagCanDropModel : ∀ (tyCarriers : Fin dagCanDropFd.generics.numTypes → Type) (constVals : Fin dagCanDropFd.generics.numConsts → Int)
    (layouts : Fin dagCanDropFd.generics.numTypes → RustLayout) (dicts : TraitDictTuple EmptyE dagCanCrate dagCanDropFd tyCarriers constVals layouts),
    evalHiCarrier dagCanCrate dagCanDropFd tyCarriers constVals dicts dagCanU64Sym (fun _ _ _ => none) → ITree (termE ⊕ₑ EmptyE) Unit :=
  fun _ _ _ _ _ => pure ()
private theorem dagCanDropSb_noAbortNoLoop : stmtsHaveNoAbortNoLoop dagCanDropSb.body.statements = true := by cbv
private theorem dagCanDropSb_residualFree : stmtsResidualFree dagCanDropSb.body.statements = true := rfl

private theorem dagCanDrop_cert_exists
    (hfin : FinalSymDropGlue dagCanU64Sym 1 (.sym 1 dagCanU64Sym)
      ((SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1 (.live (.borrowMut 1 (.bot dagCanU64Sym))))) :
    let v_init : SymVal := .sym 1 dagCanU64Sym
    ∃ cert : BorrowChecksDropGlue dagCanCrate dagCanDropFd dagCanU64Sym 1 v_init (fun _ _ _ => none) 64 dagCanDropModel,
      cert.sb = dagCanDropSb ∧ cert.Ω₀ = (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 v_init)) := by
  let v_init : SymVal := .sym 1 dagCanU64Sym
  let Ω₀ : SymState := (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 v_init))
  let Ω₁ : SymState := (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 (.bot dagCanU64Sym)))
  let Ω_end : SymState := (SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1 (.live (.borrowMut 1 (.bot dagCanU64Sym)))
  let cert : BorrowChecksDropGlue dagCanCrate dagCanDropFd dagCanU64Sym 1 v_init (fun _ _ _ => none) 64 dagCanDropModel :=
    { sb := dagCanDropSb, hsb := rfl, Ω₀ := Ω₀, hinit := ⟨by cbv, by cbv, by cbv⟩,
      hcert := fun tyCarriers constVals layouts dicts => by
        let ctx : PolyTyCtx EmptyE dagCanCrate dagCanDropFd := { tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 }
        let sglob : StaticGlobalSig EmptyE dagCanCrate dagCanDropFd ctx := StaticGlobalSig.empty ctx
        have hpl_drop : EvalPlaceExpr dagCanCrate [] ctx sglob Ω₀ dagCanDropPl ((SymPlace.ofLocal 1).push .deref) Ω₀ (fun env => pure env) :=
          ⟨Ω₀.freshSym, Ω₀.freshSym, Nat.le_refl _, 2,
            EvalPlaceExprWithRange.deref { kind := .Local 1, ty := .RawPtr dagCanU64LLBC .Mut } dagCanU64LLBC (.ofLocal 1)
              (fun env => pure env) (EvalPlaceExprWithRange.local (Nat.le_refl _) Ω₀ 1 (.RawPtr dagCanU64LLBC .Mut))⟩
        have hres_drop : ResolvePlace Ω₀ ((SymPlace.ofLocal 1).push .deref) (.localHole 1 (.borrowMut 1 .hole)) := ResolvePlace.derefMut (ResolvePlace.loc (by cbv)) (by cbv)
        have hdrop : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 Ω₀
            (.Drop dagCanDropPl dagCanDropFn .Precise { statements := [] }) ((SymPost.ofRet Ω_end).withNormal Ω₁) _ :=
          SymEval.dropActive (symValLookupFn ctx 1 dagCanU64Sym) hpl_drop
            (PlaceBoundsOk.of_no_index (PlaceDerefPrefixInit.of_resolvePlace hres_drop) (fun _ hm => by simp [SymPlace.push, SymPlace.ofLocal] at hm; subst hm; rfl))
            hres_drop (by cbv) rfl (by cbv) (by cbv) rfl (by cbv) (fun h => by cases h)
            (by dsimp only [Ω₀, Ω₁, SymHole.write?, SymValCtx.plug]; cbv) rfl (.nil Ω₁ (SymState.boxDerefPtrsAlive_of_nil (by cbv))) symValLookupFn_spec
        have heval_unit : EvalOperandRange dagCanCrate [] ctx sglob Ω₁.freshSym Ω₁.freshSym Ω₁
            (.Const { kind := .Adt none [], ty := dagCanUnitLLBC }) (.tuple []) .unit Ω₁
            (fun env => pure (env, cast ctx.carrier_unit.symm ())) :=
          ⟨0, EvalOperandWithRange.constUnit (Nat.le_refl _) dagCanUnitLLBC⟩
        have hres_assign : ResolvePlace Ω₁ (.ofLocal 0) (.localHole 0 .hole) := ResolvePlace.loc (by cbv)
        have hassign : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 Ω₁
            (.Assign { kind := .Local 0, ty := dagCanUnitLLBC } (.Use (.Const { kind := .Adt none [], ty := dagCanUnitLLBC }) false)) ((SymPost.ofRet Ω_end).withNormal Ω_end) _ :=
          SymEval.assign (Nat.le_refl _) (.use heval_unit) (EvalPlaceExprRange.local Ω₁.freshSym Ω₁ 0 dagCanUnitLLBC)
            ⟨PlaceDerefPrefixInit.of_resolvePlace hres_assign, .nil _⟩
            hres_assign ⟨by cbv, by cbv⟩ rfl (by cbv) (by cbv) (by cbv) (by cbv) (by dsimp only [Ω₁, Ω_end, SymHole.write?, SymValCtx.plug]; cbv) rfl (.nil Ω_end (SymState.boxDerefPtrsAlive_of_nil (by cbv)))
        have hret : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 Ω_end .Return { SymPost.ofRet Ω_end with normal? := none } _ := SymEval.return (by cbv) (by cbv) rfl
        have heval := SymEval.cons hdrop (SymEval.cons hassign (SymEval.consDiverge (ss := []) hret))
        exact ⟨StaticGlobalSig.empty_valid ctx Ω₀, Ω_end, _, heval, hfin, fun _ _ _ _ _ _ => by simp [dagCanDropModel, pure_bind]⟩ }
  exact ⟨cert, rfl, rfl⟩

/-- Canary 3 (`BorrowChecksDropGlue.initStateWF_canonical` & `exitStateWF_canonical`, `0` external hyps): `drop_u64 (*mut u64)`. -/
private example :
    let v_init : SymVal := .sym 1 dagCanU64Sym
    ∃ (cert : BorrowChecksDropGlue dagCanCrate dagCanDropFd dagCanU64Sym 1 v_init (fun _ _ _ => none) 64 dagCanDropModel),
      StateWF dagCanCrate [] { mutLoans := [1] } cert.Ω₀ ∧
      ∃ Ω_end : SymState, FinalSymDropGlue dagCanU64Sym 1 v_init Ω_end ∧
        StateWF dagCanCrate [] { mutLoans := [1] } Ω_end ∧ FinalSymDropGlueFacts dagCanCrate dagCanU64Sym 1 v_init Ω_end := by
  intro v_init
  let Ω_end : SymState := (SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1 (.live (.borrowMut 1 (.bot dagCanU64Sym)))
  have hfin : FinalSymDropGlue dagCanU64Sym 1 v_init Ω_end := checkFinalSymDropGlue?_sound (by dsimp only [v_init, Ω_end]; cbv)
  obtain ⟨cert, hcert_sb, hcert_Ω₀⟩ := dagCanDrop_cert_exists hfin
  have hnd_sym : (symsInVal v_init).Nodup := by have h : symsInVal v_init = [1] := (by cbv); rw [h]; simp
  have hwf_init := cert.initStateWF_canonical hcert_Ω₀ (ValWF.sym 1 dagCanU64Sym) ⟨by cbv, by cbv⟩ hnd_sym
  have ⟨Ω_end', hfin', hwf_end', hfacts'⟩ :=
    cert.exitStateWF_canonical hcert_Ω₀ (ValWF.sym 1 dagCanU64Sym) ⟨by cbv, by cbv⟩ hnd_sym
      default default default PUnit.unit (by rw [hcert_sb]; exact dagCanDropSb_noAbortNoLoop) dagCanNoExpand
      (cert.hasResidualWF_of_trivial default default default PUnit.unit (by rw [hcert_sb]; exact dagCanDropSb_residualFree))
  exact ⟨cert, hwf_init, Ω_end', hfin', hwf_end', hfacts'⟩

private abbrev dagCanPairU64Tref : TypeDeclRef := ⟨0, ⟨[dagCanU64LLBC, dagCanU64LLBC], [], [], []⟩, some (.Tuple 2)⟩
private abbrev dagCanPairU64LLBC : MiniRust.LLBC.Reg.Ty := .Adt dagCanPairU64Tref
private def dagCanDupSb : StructuredBody :=
  { argCount := 1, locals := [{ index := 0, ty := dagCanPairU64LLBC }, { index := 1, ty := dagCanU64LLBC }],
    body := { statements := [.Assign { kind := .Local 0, ty := dagCanPairU64LLBC }
      (.Aggregate (.Adt dagCanPairU64Tref none none) [.Copy { kind := .Local 1, ty := dagCanU64LLBC }, .Copy { kind := .Local 1, ty := dagCanU64LLBC }]), .Return] } }
private def dagCanDupFd : FunDecl :=
  { id := 2, itemMeta := { name := "dup_u64", shortName := "dup_u64" }, generics := {},
    signature := { inputs := [dagCanU64LLBC], output := dagCanPairU64LLBC }, body := some dagCanDupSb }

private theorem dagCanDupRetTyEq {tyCarriers : Fin dagCanDupFd.generics.numTypes → Type}
    {constVals : Fin dagCanDupFd.generics.numConsts → Int} {layouts : Fin dagCanDupFd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple EmptyE dagCanCrate dagCanDupFd tyCarriers constVals layouts) :
    ReturnAndBackTuple EmptyE dagCanCrate dagCanDupFd tyCarriers constVals dicts (fun _ _ _ => none) 64 = (U64 × U64) := by
  have h1 : (inferSigSlots? dagCanCrate 64 dagCanDupFd).map (fun i => (i.sig.output, i.sig.hasNonStaticMutSignature)) =
      some (.tuple [dagCanU64Sym, dagCanU64Sym], false) := by cbv
  cases h : inferSigSlots? dagCanCrate 64 dagCanDupFd with
  | none => simp [h] at h1
  | some info =>
    rw [h] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    simp only [ReturnAndBackTuple, h, h1.2, Bool.false_eq_true, ↓reduceIte, h1.1]
    let ctx : PolyTyCtx EmptyE dagCanCrate dagCanDupFd := { tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 }
    have hu64 : ctx.carrier dagCanU64Sym = U64 := ctx.carrier_uint .U64
    have hEq : evalHiCarrier dagCanCrate dagCanDupFd tyCarriers constVals dicts (.tuple [dagCanU64Sym, dagCanU64Sym]) = ctx.carrier (.tuple [dagCanU64Sym, dagCanU64Sym]) := rfl
    rw [hEq, ctx.carrier_tuple]; dsimp only [List.map, rightProdType]; rw [hu64]

private theorem dagCanDupArgTyEq {tyCarriers : Fin dagCanDupFd.generics.numTypes → Type}
    {constVals : Fin dagCanDupFd.generics.numConsts → Int} {layouts : Fin dagCanDupFd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple EmptyE dagCanCrate dagCanDupFd tyCarriers constVals layouts) :
    ParamTuple dagCanCrate dagCanDupFd tyCarriers constVals dicts (fun _ _ _ => none) 64 = U64 := by
  have h1 : (inferSigSlots? dagCanCrate 64 dagCanDupFd).map (fun i => i.sig.inputs) = some [dagCanU64Sym] := by cbv
  cases h : inferSigSlots? dagCanCrate 64 dagCanDupFd with
  | none => simp [h] at h1
  | some info =>
    rw [h] at h1; simp only [Option.map_some, Option.some.injEq] at h1
    simp only [ParamTuple, h, h1, List.map, rightProdType]
    exact PolyTyCtx.carrier_uint { tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 } .U64

private def dagCanDupModel : PolyFnITreeModel EmptyE dagCanCrate dagCanDupFd :=
  fun _ _ _ dicts args => let x : U64 := cast (dagCanDupArgTyEq dicts) args; pure (cast (dagCanDupRetTyEq dicts).symm (x, x))

private def dagCanDupCertBool : Bool :=
  match mkInitSymResult? dagCanCrate dagCanDupFd 64 with
  | some initRes =>
    let Ω_end := initRes.state.setLocal 0 (.live (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]))
    (inferSigSlots? dagCanCrate 64 dagCanDupFd == some initRes.info) && (initRes.info.sig.inputs == [dagCanU64Sym]) &&
    (initRes.info.sig.output == .tuple [dagCanU64Sym, dagCanU64Sym]) && (initRes.info.sig.hasNonStaticMutSignature == false) &&
    (initRes.paramVals == [.sym 1 dagCanU64Sym]) && (initRes.state.getLocal? 0 == some (.live (.bot (.tuple [dagCanU64Sym, dagCanU64Sym])))) &&
    (initRes.state.getLocal? 1 == some (.live (.sym 1 dagCanU64Sym))) && (!initRes.state.hasSym 2) && (!initRes.state.hasSym 3) &&
    initRes.state.allBoxDerefPtrPlaces.isEmpty && Ω_end.allBoxDerefPtrPlaces.isEmpty && (checkFinalSymDag? dagCanCrate initRes Ω_end []).isSome
  | none => false

private theorem dagCanDupCertBool_eq : dagCanDupCertBool = true := by cbv
private theorem dagCanDupSb_noAbortNoLoop : stmtsHaveNoAbortNoLoop dagCanDupSb.body.statements = true := by cbv

private theorem dagCanDup_cert_exists (initRes : InitSymResult) (Ω_fin : SymState) (contract : FinalSymContract)
    (hinf : inferSigSlots? dagCanCrate 64 dagCanDupFd = some initRes.info) (hin : initRes.info.sig.inputs = [dagCanU64Sym])
    (hout : initRes.info.sig.output = .tuple [dagCanU64Sym, dagCanU64Sym]) (hnonmut : initRes.info.sig.hasNonStaticMutSignature = false)
    (hpv : initRes.paramVals = [.sym 1 dagCanU64Sym]) (hloc0 : initRes.state.getLocal? 0 = some (.live (.bot (.tuple [dagCanU64Sym, dagCanU64Sym]))))
    (hloc1 : initRes.state.getLocal? 1 = some (.live (.sym 1 dagCanU64Sym))) (hfr2 : initRes.state.hasSym 2 = false) (hfr3 : initRes.state.hasSym 3 = false)
    (hbdp : initRes.state.allBoxDerefPtrPlaces = []) (hbdp_end : (initRes.state.setLocal 0 (.live (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]))).allBoxDerefPtrPlaces = [])
    (hfinDag : FinalSymDag dagCanCrate initRes (initRes.state.setLocal 0 (.live (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]))) [] Ω_fin contract)
    (hret_eq : contract.retVal = .tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]) (hinfo_eq : contract.info = initRes.info)
    (hinit : mkInitSymResult? dagCanCrate dagCanDupFd 64 = some initRes) :
    ∃ cert : BorrowChecksCharonGen dagCanCrate dagCanDupFd (fun _ _ _ => none) 64 dagCanDupModel,
      cert.sb = dagCanDupSb ∧ cert.HasResidualWF default default default PUnit.unit := by
  let Ω_end : SymState := initRes.state.setLocal 0 (.live (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]))
  let mkEval : ∀ {Eff : Effect.{0}} (ctx : PolyTyCtx Eff dagCanCrate dagCanDupFd) (sglob : StaticGlobalSig Eff dagCanCrate dagCanDupFd ctx), ctx.aliasFuel = 64 →
      Σ' it : (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))),
        ∃ heval : SymEvalStmtsCharon dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 initRes.state dagCanDupSb.body.statements (SymPost.ofRet Ω_end) it,
          (∀ {ext}, SymEval.ResidualWF ext heval) ∧
          (∀ env₀ (a : ctx.carrier dagCanU64Sym), env₀.vals 1 dagCanU64Sym = some a →
            it env₀ = pure (.ret (env₀.withVals fun Γ => (Γ.aliasSymTyped 1 dagCanU64Sym 2).aliasSymTyped 1 dagCanU64Sym 3))) := by
    intro Eff ctx sglob halias
    have hres1 : ResolvePlace initRes.state (.ofLocal 1) (.localHole 1 .hole) := ResolvePlace.loc hloc1
    have hread1 : (SymReadTarget.symHole (.localHole 1 .hole)).read? initRes.state = some (.sym 1 dagCanU64Sym) := by rw [SymReadTarget.read?, SymHole.read?, hloc1]; rfl
    have hfresh2 : initRes.state.SymFresh 2 := fun hc => by have h := (initRes.state.hasSym_iff_containsSym 2).mpr hc; rw [hfr2] at h; cases h
    have hfresh3 : initRes.state.SymFresh 3 := fun hc => by have h := (initRes.state.hasSym_iff_containsSym 3).mpr hc; rw [hfr3] at h; cases h
    let hop1 : EvalOperandRange dagCanCrate [] ctx sglob 2 3 initRes.state (.Copy { kind := .Local 1, ty := dagCanU64LLBC }) (.sym 2 dagCanU64Sym) dagCanU64Sym initRes.state _ :=
      ⟨1, EvalOperandWithRange.copy (symValLookupFn ctx 1 dagCanU64Sym) (EvalPlaceExprWithRange.local (Nat.le_refl _) initRes.state 1 dagCanU64LLBC)
        ⟨PlaceDerefPrefixInit.of_resolvePlace hres1, .nil _⟩ (ResolvePlaceRead.loc hloc1)
        (ReadTargetVal.hole rfl hread1 rfl (by cbv)) ⟨dagCanU64Sym, by rw [halias]; cbv, by cbv⟩
        (by cbv) (by cbv) (by cbv) (by simp [SymTy.isCopyable]) (RefreshCopyValRange.sym hfresh2 ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) symValLookupFn_spec⟩
    let hop2 : EvalOperandRange dagCanCrate [] ctx sglob 3 4 initRes.state (.Copy { kind := .Local 1, ty := dagCanU64LLBC }) (.sym 3 dagCanU64Sym) dagCanU64Sym initRes.state _ :=
      ⟨1, EvalOperandWithRange.copy (symValLookupFn ctx 1 dagCanU64Sym) (EvalPlaceExprWithRange.local (Nat.le_refl _) initRes.state 1 dagCanU64LLBC)
        ⟨PlaceDerefPrefixInit.of_resolvePlace hres1, .nil _⟩ (ResolvePlaceRead.loc hloc1)
        (ReadTargetVal.hole rfl hread1 rfl (by cbv)) ⟨dagCanU64Sym, by rw [halias]; cbv, by cbv⟩
        (by cbv) (by cbv) (by cbv) (by simp [SymTy.isCopyable]) (RefreshCopyValRange.sym hfresh3 ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) symValLookupFn_spec⟩
    let hops : EvalOperandsRange dagCanCrate [] ctx sglob 2 4 initRes.state
        [.Copy { kind := .Local 1, ty := dagCanU64LLBC }, .Copy { kind := .Local 1, ty := dagCanU64LLBC }]
        [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym] [dagCanU64Sym, dagCanU64Sym] initRes.state _ := EvalOperandsRange.cons hop1 (.single hop2)
    let hrv : EvalRvalRange dagCanCrate [] ctx sglob 2 4 initRes.state
        (.Aggregate (.Adt dagCanPairU64Tref none none) [.Copy { kind := .Local 1, ty := dagCanU64LLBC }, .Copy { kind := .Local 1, ty := dagCanU64LLBC }])
        (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]) (.tuple [dagCanU64Sym, dagCanU64Sym]) initRes.state _ :=
      EvalRvalRange.aggregateTuple ⟨2, rfl⟩ hops (ctx.carrier_tuple [dagCanU64Sym, dagCanU64Sym])
    have hres0 : ResolvePlace initRes.state (.ofLocal 0) (.localHole 0 .hole) := ResolvePlace.loc hloc0
    let hexpr0 := EvalPlaceExprRange.local (krate := dagCanCrate) (opaqueAdts := []) (ctx := ctx) (sglob := sglob) 4 initRes.state 0 dagCanPairU64LLBC
    let hbounds0 : PlaceBoundsOk initRes.state (.ofLocal 0) := ⟨PlaceDerefPrefixInit.of_resolvePlace hres0, .nil _⟩
    let hbox0 : noAliasedBoxDerefPtr initRes.state (.ofLocal 0) = true ∧
        noAliasedBoxDerefPtrInVal (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]) (.ofLocal 0) = true :=
      ⟨noAliasedBoxDerefPtr_of_root_ne (fun _ hm => by rw [hbdp] at hm; cases hm), by cbv⟩
    let hread0 : (SymHole.localHole 0 .hole).read? initRes.state = some (.bot (.tuple [dagCanU64Sym, dagCanU64Sym])) := by rw [SymHole.read?, hloc0]; rfl
    let hnoLB0 : (SymVal.bot (.tuple [dagCanU64Sym, dagCanU64Sym])).hasNoLoansOrBorrows = true := by cbv
    let htyDest0 : placeSymTy? dagCanCrate ctx.aliasFuel { kind := .Local 0, ty := dagCanPairU64LLBC } = some (.tuple [dagCanU64Sym, dagCanU64Sym]) := by rw [halias]; cbv
    let htyEq0 : (SymTy.tuple [dagCanU64Sym, dagCanU64Sym]).eqUpToRegions (.tuple [dagCanU64Sym, dagCanU64Sym]) = true := by cbv
    let hwrite0 : (SymHole.localHole 0 .hole).write? initRes.state (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]) = some Ω_end := by simp [SymHole.write?, hloc0, Ω_end]
    let hrel0 : StateRelWithEnv dagCanCrate [] ctx sglob Ω_end Ω_end (fun env => pure env) := .nil _ (SymState.boxDerefPtrsAlive_of_nil hbdp_end)
    have hf2 : initRes.state.freshSym = 2 := by
      have hc : (mkInitSymResult? dagCanCrate dagCanDupFd 64).map (fun r => r.state.freshSym) = some 2 := by cbv
      rw [hinit] at hc; simpa using hc
    let hs₀_2 : initRes.state.freshSym ≤ 2 := hf2 ▸ Nat.le_refl 2
    let hassign : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 initRes.state
        (.Assign { kind := .Local 0, ty := dagCanPairU64LLBC } (.Aggregate (.Adt dagCanPairU64Tref none none)
          [.Copy { kind := .Local 1, ty := dagCanU64LLBC }, .Copy { kind := .Local 1, ty := dagCanU64LLBC }]))
        ((SymPost.ofRet Ω_end).withNormal Ω_end) _ :=
      SymEval.assign hs₀_2 hrv hexpr0 hbounds0 hres0 hbox0 rfl hread0 hnoLB0 htyDest0 htyEq0 hwrite0 rfl hrel0
    let hliveRet : Ω_end.getLocal? 0 = some (.live (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym])) := by dsimp only [Ω_end]; rw [SymState.getLocal?_setLocal_self]
    let hownedRet : (SymVal.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]).isOwnedReturned = true := by cbv
    let hret : SymEvalStmt dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 Ω_end .Return { SymPost.ofRet Ω_end with normal? := none } _ :=
      SymEval.return hliveRet hownedRet rfl
    let hdiv : SymEval dagCanCrate [] ctx sglob dagCanNoopDrop (fun _ => none) 1 Ω_end (.stmts [.Return]) (SymPost.ofRet Ω_end) _ :=
      SymEval.consDiverge (ss := []) hret
    refine ⟨_, SymEval.cons hassign hdiv, ⟨fun {ext} => ?_, fun env₀ a ha => ?_⟩⟩
    · have hwf1 : EvalOperandWFHyp dagCanCrate ext initRes.state [] (.Copy { kind := .Local 1, ty := dagCanU64LLBC }) (.sym 2 dagCanU64Sym) := by
        simp only [EvalOperandWFHyp, symsInVal_sym, shrBorrowsInVal_leaf, List.mem_nil_iff, false_implies, implies_true, true_and]
        exact fun _ _ _ _ => ⟨ValWF.sym 2 dagCanU64Sym, trivial⟩
      have hwf2 : EvalOperandWFHyp dagCanCrate ext initRes.state [.sym 2 dagCanU64Sym] (.Copy { kind := .Local 1, ty := dagCanU64LLBC }) (.sym 3 dagCanU64Sym) := by
        simp only [EvalOperandWFHyp, symsInVal_sym, shrBorrowsInVal_leaf, List.mem_singleton, forall_eq, List.mem_nil_iff, false_implies, implies_true, and_true]
        exact ⟨by cbv, fun _ _ _ _ => ValWF.sym 3 dagCanU64Sym⟩
      exact SymEval.ResidualWF.cons (hs := hassign) (hss := hdiv)
        (SymEval.ResidualWF.assign (hbounds := hbounds0) (hres := hres0) (hbox := hbox0) (hnotInShr := rfl) (htyDest := htyDest0) (htyEq := htyEq0)
          hs₀_2 hrv hexpr0 hread0 hnoLB0 hwrite0 rfl hrel0
          (EvalRvalRange.ResidualWF.aggregateTuple (htup := ⟨2, rfl⟩) (heq := ctx.carrier_tuple [dagCanU64Sym, dagCanU64Sym])
            hops (EvalOperandsRange.ResidualWF.cons hop1 (.single hop2) (heqR := by cbv) hwf1 (.single hop2 (heqR := by cbv) hwf2))))
        (SymEval.ResidualWF.consDiverge (hs := hret) (SymEval.ResidualWF.return hliveRet hownedRet rfl))
    · dsimp only [symValLookupFn, SymExecEnv.withVals]
      simp [ha, pure_bind]
  let valOfFn : ∀ {Eff : Effect.{0}} (ctx : PolyTyCtx Eff dagCanCrate dagCanDupFd), SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output) :=
    fun ctx env => match env.vals 2 dagCanU64Sym, env.vals 3 dagCanU64Sym with
    | some a₁, some a₂ => some (cast ((congrArg ctx.carrier (hinfo_eq ▸ hout)).trans (ctx.carrier_tuple [dagCanU64Sym, dagCanU64Sym])).symm (a₁, a₂))
    | _, _ => none
  have mkRet : ∀ {Eff : Effect.{0}} (ctx : PolyTyCtx Eff dagCanCrate dagCanDupFd) (sglob : StaticGlobalSig Eff dagCanCrate dagCanDupFd ctx),
      ctx.aliasFuel = 64 → FinalRetExtract dagCanCrate [] dagCanDupFd ctx sglob Ω_end contract (valOfFn ctx) := fun ctx sglob halias =>
    { hinf := hinfo_eq ▸ (halias ▸ hinf)
      hval := fun env a => by
        have hout_c : contract.info.sig.output = .tuple [dagCanU64Sym, dagCanU64Sym] := hinfo_eq ▸ hout
        have eval_tup : ∀ {τ : SymTy} (hτ : τ = .tuple [dagCanU64Sym, dagCanU64Sym]) (a₁ a₂ : ctx.carrier dagCanU64Sym),
            EvalSymVal dagCanCrate [] ctx sglob Ω_end env.vals (.sym 2 dagCanU64Sym) dagCanU64Sym a₁ →
            EvalSymVal dagCanCrate [] ctx sglob Ω_end env.vals (.sym 3 dagCanU64Sym) dagCanU64Sym a₂ →
            EvalSymVal dagCanCrate [] ctx sglob Ω_end env.vals (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]) τ
              (cast ((congrArg ctx.carrier hτ).trans (ctx.carrier_tuple [dagCanU64Sym, dagCanU64Sym])).symm (a₁, a₂)) := by
          intro τ hτ a₁ a₂ hev2 hev3; subst hτ; exact .tuple (.cons hev2 (.single hev3)) (ctx.carrier_tuple [dagCanU64Sym, dagCanU64Sym]) rfl
        have eval_inv : ∀ {τ : SymTy} (hτ : τ = .tuple [dagCanU64Sym, dagCanU64Sym]) (a' : ctx.carrier τ),
            EvalSymVal dagCanCrate [] ctx sglob Ω_end env.vals (.tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym]) τ a' →
            ∃ a₁ a₂ : ctx.carrier dagCanU64Sym, EvalSymVal dagCanCrate [] ctx sglob Ω_end env.vals (.sym 2 dagCanU64Sym) dagCanU64Sym a₁ ∧
              EvalSymVal dagCanCrate [] ctx sglob Ω_end env.vals (.sym 3 dagCanU64Sym) dagCanU64Sym a₂ ∧
              a' = cast ((congrArg ctx.carrier hτ).trans (ctx.carrier_tuple [dagCanU64Sym, dagCanU64Sym])).symm (a₁, a₂) := by
          intro τ hτ a' hev'; subst hτ
          cases hev' with
          | tuple htup _ ha =>
            cases htup with
            | cons ha₁ htup2 => cases htup2 with | single ha₂ => exact ⟨_, _, ha₁, ha₂, by rw [ha]⟩
        constructor
        · intro h
          dsimp only [valOfFn] at h
          cases h2 : env.vals 2 dagCanU64Sym with
          | none => rw [h2] at h; cases h
          | some a₁ =>
            cases h3 : env.vals 3 dagCanU64Sym with
            | none => rw [h2, h3] at h; cases h
            | some a₂ =>
              rw [h2, h3] at h; cases h; rw [hret_eq]
              exact eval_tup hout_c a₁ a₂
                ((symValLookupFn_spec (krate := dagCanCrate) (opaqueAdts := []) (ctx := ctx) (sglob := sglob) (Ω := Ω_end) (σ := 2) (τ := dagCanU64Sym) trivial env a₁).mp h2)
                ((symValLookupFn_spec (krate := dagCanCrate) (opaqueAdts := []) (ctx := ctx) (sglob := sglob) (Ω := Ω_end) (σ := 3) (τ := dagCanU64Sym) trivial env a₂).mp h3)
        · intro hev; rw [hret_eq] at hev
          obtain ⟨a₁, a₂, ha₁, ha₂, ha_eq⟩ := eval_inv hout_c a hev
          have h2 := (symValLookupFn_spec (krate := dagCanCrate) (opaqueAdts := []) (ctx := ctx) (sglob := sglob) (Ω := Ω_end) (σ := 2) (τ := dagCanU64Sym) trivial env a₁).mpr ha₁
          have h3 := (symValLookupFn_spec (krate := dagCanCrate) (opaqueAdts := []) (ctx := ctx) (sglob := sglob) (Ω := Ω_end) (σ := 3) (τ := dagCanU64Sym) trivial env a₂).mpr ha₂
          dsimp only [symValLookupFn] at h2 h3
          dsimp only [valOfFn]; rw [h2, h3, ha_eq] }
  let cert : BorrowChecksCharonGen dagCanCrate dagCanDupFd (fun _ _ _ => none) 64 dagCanDupModel :=
    { sb := dagCanDupSb, hsb := rfl, initRes := initRes, hinit := mkInitSymResult?_sound hinit,
      hcert := fun tyCarriers constVals layouts dicts => by
        let ctx : PolyTyCtx EmptyE dagCanCrate dagCanDupFd := { tyCarriers, constVals, layouts, dicts, adtMap := fun _ _ _ => none, aliasFuel := 64 }
        let sglob : StaticGlobalSig EmptyE dagCanCrate dagCanDupFd ctx := StaticGlobalSig.empty ctx
        obtain ⟨it, heval, _, hit_eq⟩ := mkEval ctx sglob rfl
        refine ⟨StaticGlobalSig.empty_valid ctx initRes.state, Ω_end, Ω_fin, contract, it, valOfFn ctx, heval, hfinDag, mkRet ctx sglob rfl, ?_⟩
        intro args env₀ _ _ _ ⟨hinf', ⟨hmatch⟩⟩ _
        have aux_unp : ∀ (τs : List SymTy) (hτs : τs = [dagCanU64Sym]) (x : rightProdType (τs.map ctx.carrier)),
            ∃ y : ctx.carrier dagCanU64Sym, y ≍ x ∧ (unpackRightProd ctx τs x)[0]? = some ⟨dagCanU64Sym, y⟩ := by
          intro τs hτs x; subst hτs; exact ⟨x, HEq.rfl, rfl⟩
        obtain ⟨y_in, hy_heq, hunp⟩ := aux_unp initRes.info.sig.inputs hin (cast (by simp [ParamTuple, hinf']; rfl) args)
        have ⟨_, h_eval_in⟩ := hmatch 0 (.sym 1 dagCanU64Sym) dagCanU64Sym ⟨dagCanU64Sym, y_in⟩ (by simp [hpv]) (by simp [hin]) hunp
        have hv1 : env₀.vals 1 dagCanU64Sym = some y_in :=
          (symValLookupFn_spec (krate := dagCanCrate) (opaqueAdts := []) (ctx := ctx) (sglob := sglob) (Ω := initRes.state) (σ := 1) (τ := dagCanU64Sym) trivial env₀ _).mpr (by simpa using h_eval_in)
        have hmut_f : contract.info.sig.hasNonStaticMutSignature = false := hinfo_eq ▸ hnonmut
        have hu64 : ctx.carrier dagCanU64Sym = U64 := ctx.carrier_uint .U64
        have hv1_heq : y_in ≍ (cast (dagCanDupArgTyEq dicts) args) := hy_heq.trans ((cast_heq _ _).trans (cast_heq _ _).symm)
        have hpair_heq : ∀ {A B : Type} (hAB : A = B) {a : A} {b : B}, a ≍ b → (a, a) ≍ (b, b) := by
          intro A B hAB a b h; subst hAB; cases eq_of_heq h; rfl
        have hcast_eq : ∀ {A B C : Type} (hAC : A = C) (hBC : B = C) {a : A} {b : B}, a ≍ b → cast hAC a = cast hBC b := by
          intro A B C hAC hBC a b h; subst hAC hBC; exact eq_of_heq h
        rw [hit_eq env₀ y_in hv1]
        dsimp only [dagCanDupModel, evalFinalRetAndBacks, SymExecEnv.withVals]
        simp [pure_bind, valOfFn, hmut_f, hv1, SymValEnv.aliasSymTyped_sym, SymTy.eqUpToErasedRegions]
        congr 1; exact hcast_eq (dagCanDupRetTyEq dicts).symm _ (hpair_heq hu64.symm hv1_heq.symm) }
  let hctx0 : PolyTyCtx EmptyE dagCanCrate dagCanDupFd := { tyCarriers := default, constVals := default, layouts := default, dicts := PUnit.unit, adtMap := fun _ _ _ => none, aliasFuel := 64 }
  obtain ⟨it0, heval0, hres0, _⟩ := mkEval hctx0 (StaticGlobalSig.empty hctx0) rfl
  exact ⟨cert, rfl, Ω_end, Ω_fin, contract, it0, valOfFn hctx0, heval0, hres0, hfinDag, mkRet hctx0 (StaticGlobalSig.empty hctx0) rfl⟩

/-- Canary 4 (`BorrowChecksCharonGen.initStateWF` & `exitStateWF`, `0` external hyps):
    `dup_u64 (x : u64) -> (u64, u64)` (`[Copy _1, Copy _1]` non-trivial multi-`Copy` tuple body). -/
private example :
    ∃ (cert : BorrowChecksCharonGen dagCanCrate dagCanDupFd (fun _ _ _ => none) 64 dagCanDupModel),
      StateWF dagCanCrate [] cert.extEnv cert.initRes.state ∧
      ∃ (Ω_end Ω_fin : SymState) (contract : FinalSymContract), StateWF dagCanCrate [] cert.extEnv Ω_end ∧ StateWF dagCanCrate [] cert.extEnv Ω_fin ∧
        ValWF dagCanCrate false contract.retVal false ∧ contract.retVal.isOwnedReturned = true := by
  have hcbv := dagCanDupCertBool_eq; unfold dagCanDupCertBool at hcbv
  obtain ⟨initRes, hinit⟩ : ∃ r, mkInitSymResult? dagCanCrate dagCanDupFd 64 = some r := by
    cases h : mkInitSymResult? dagCanCrate dagCanDupFd 64 with | none => simp [h] at hcbv | some r => exact ⟨r, rfl⟩
  rw [hinit] at hcbv; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at hcbv
  rcases hcbv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hinf, hin⟩, hout⟩, hnonmut⟩, hpv⟩, hloc0⟩, hloc1⟩, hfr2⟩, hfr3⟩, hbdp⟩, hbdp_end⟩, hfin_some⟩
  obtain ⟨⟨Ω_fin, contract⟩, hchk⟩ := Option.isSome_iff_exists.mp hfin_some
  have hfinDag := checkFinalSymDag?_sound hchk; have hfinDag0 := hfinDag
  rcases hfinDag0 with @⟨v_ret_fin, _, _, _, _, _, _, _, _, _, _, hret_loc_fin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcontract_eq_fin⟩
  have hret_eq : contract.retVal = .tuple [.sym 2 dagCanU64Sym, .sym 3 dagCanU64Sym] := by
    rw [SymState.getLocal?_setLocal_self] at hret_loc_fin; cases hret_loc_fin; rw [hcontract_eq_fin]; rfl
  have hinfo_eq : contract.info = initRes.info := by rw [hcontract_eq_fin]; rfl
  obtain ⟨cert, hcert_sb, hres_cert⟩ := dagCanDup_cert_exists initRes Ω_fin contract hinf hin hout hnonmut hpv hloc0 hloc1 hfr2 hfr3 hbdp hbdp_end hfinDag hret_eq hinfo_eq hinit
  have ⟨Ω_end', Ω_fin', contract', _, hwf_end, hwf_fin, hvalWF, hown, _⟩ :=
    cert.exitStateWF default default default PUnit.unit (by rw [hcert_sb]; exact dagCanDupSb_noAbortNoLoop) dagCanNoExpand hres_cert
  exact ⟨cert, cert.initStateWF, Ω_end', Ω_fin', contract', hwf_end, hwf_fin, hvalWF, hown⟩

end TopLevelCanaries

end Aeneas.Sym
