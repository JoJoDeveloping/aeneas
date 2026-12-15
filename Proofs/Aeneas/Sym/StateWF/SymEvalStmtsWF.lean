import Proofs.Aeneas.Sym.StateWF.SymEvalWF

/-!
# Structured Statement & Control-Flow `SymEval` `StateWF` Preservation (`Aeneas.Sym.StateWF.SymEvalStmtsWF`)

Companion module to `Proofs.Aeneas.Sym.StateWF.SymEvalWF`, proving `StateWF krate opaqueAdts ext`
preservation across `SymEval` and `SymEvalStmtsCharon` (`SemanticsITreeStmts.lean`):

1. **Section 1 — Hole, Place, & Variant Structural Helpers**:
   - `EvalPlaceExpr.ofLocal_eq`, `ResolvePlace.ofLocal_eq`, `SymValCtx.hasNoLoansOrBorrows_plug_replace`,
     `ValWF.variant_fieldless`, and `StateWF.storageLive_dead_or_bot`.
2. **Section 2 — Per-Statement Direct `StateWF` Preservation Theorems**:
   - Unconditional/direct `StateWF` preservation for `assign`, `setDiscriminant`, `storageLiveExtra`,
     `storageDead`, `dropActive`, `assert`, `call`, `shallowBoxDrop`, and `switchEnumSym`.
3. **Section 3 — Unified `SymEvalStepHyps`, `StateWF.symEval_reaches`, & `NoAbortNoLoop` Exit `StateWF`**:
   - Full `SymEval.rec` theorem `StateWF.symEval_reaches` across all 29 constructors,
     plus `StateWF.symEvalStmts_reaches`, `StateWF.symEval_ofNormal_noAbortNoLoop`, and
     `StateWF.symEval_ofRet_noAbortNoLoop`.
4. **Section 4 — Kernel-Checked Statement & Control-Flow Sanity Canaries**.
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

/-! ## Section 1: Hole, Place, & Variant Structural Helpers -/

section StmtWFHelpers

theorem EvalPlaceExpr.ofLocal_eq {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {x : LocalId}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl (.ofLocal x) Ω' it) :
    Ω' = Ω := by
  rcases h with ⟨s₀, s₁, _, n, hn⟩
  cases n with
  | zero => exact False.elim hn
  | succ n' =>
    have aux : ∀ {evalOp : SymId → SymId → SymState → Operand → SymVal → (τ : SymTy) → SymState →
          (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop}
        {a b : SymId} {Ω₀ Ω₁ : SymState} {pl₀ : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
        {it₀ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
        EvalPlaceExprWithRange krate ctx evalOp a b Ω₀ pl₀ sp Ω₁ it₀ →
        sp = .ofLocal x → Ω₁ = Ω₀ := by
      intro evalOp a b Ω₀ Ω₁ pl₀ sp it₀ hpl heq
      cases hpl with
      | «local» | global => rfl
      | deref | field | index | subslice | ptrMetadata =>
        have hproj := congrArg SymPlace.proj heq
        simp [SymPlace.push, SymPlace.ofLocal] at hproj
    exact aux hn rfl

theorem ResolvePlace.ofLocal_eq {Ω : SymState} {x : LocalId} {h : SymHole}
    (hres : ResolvePlace Ω (.ofLocal x) h) :
    h = .localHole x .hole := by
  have aux : ∀ {sp : SymPlace} {h₀ : SymHole},
      ResolvePlace Ω sp h₀ → sp = .ofLocal x → h₀ = .localHole x .hole := by
    intro sp h₀ hr heq
    cases hr with
    | loc _ => injection heq with hroot _; injection hroot with hx; subst hx; rfl
    | derefBoxPtr | derefMut | derefBox | fieldTuple | fieldVariant
    | indexArray | indexSlice =>
      have hproj := congrArg SymPlace.proj heq
      simp [SymPlace.push, SymPlace.ofLocal] at hproj
  exact aux hres rfl

private theorem hasLoans_plug_replace (C : SymValCtx) :
    ∀ {v₁ v₂ : SymVal}, (C.plug v₁).hasLoans = false → v₂.hasLoans = false → (C.plug v₂).hasLoans = false := by
  induction C with
  | hole => intro _ _ _ hv₂; exact hv₂
  | box C ih =>
    intro v₁ v₂ h1 h2; simp only [SymValCtx.plug, SymVal.hasLoans] at h1 ⊢; exact ih h1 h2
  | borrowMut _ C ih =>
    intro v₁ v₂ h1 h2; simp only [SymValCtx.plug, SymVal.hasLoans] at h1 ⊢; exact ih h1 h2
  | loanShr _ _ =>
    intro v₁ _ h1 _; simp [SymValCtx.plug, SymVal.hasLoans] at h1
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    intro v₁ v₂ h1 h2
    simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies,
      Bool.not_eq_true] at h1 ⊢
    rintro ⟨x, hx⟩
    rw [List.mem_append, List.mem_cons] at hx
    rcases hx with hx1 | rfl | hx2
    · exact h1 ⟨x, by simp [hx1]⟩
    · exact ih (by simpa [Bool.not_eq_true] using h1 ⟨C.plug v₁, by simp⟩) h2
    · exact h1 ⟨x, by simp [hx2]⟩

private theorem hasBorrows_plug_replace (C : SymValCtx) :
    ∀ {v₁ v₂ : SymVal}, (C.plug v₁).hasBorrows = false → v₂.hasBorrows = false → (C.plug v₂).hasBorrows = false := by
  induction C with
  | hole => intro _ _ _ hv₂; exact hv₂
  | box C ih =>
    intro v₁ v₂ h1 h2; simp only [SymValCtx.plug, SymVal.hasBorrows] at h1 ⊢; exact ih h1 h2
  | borrowMut _ _ =>
    intro v₁ _ h1 _; simp [SymValCtx.plug, SymVal.hasBorrows] at h1
  | loanShr _ C ih =>
    intro v₁ v₂ h1 h2; simp only [SymValCtx.plug, SymVal.hasBorrows] at h1 ⊢; exact ih h1 h2
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    intro v₁ v₂ h1 h2
    simp only [SymValCtx.plug, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies,
      Bool.not_eq_true] at h1 ⊢
    rintro ⟨x, hx⟩
    rw [List.mem_append, List.mem_cons] at hx
    rcases hx with hx1 | rfl | hx2
    · exact h1 ⟨x, by simp [hx1]⟩
    · exact ih (by simpa [Bool.not_eq_true] using h1 ⟨C.plug v₁, by simp⟩) h2
    · exact h1 ⟨x, by simp [hx2]⟩

theorem SymValCtx.hasNoLoansOrBorrows_plug_replace (C : SymValCtx) {v₁ v₂ : SymVal}
    (h1 : (C.plug v₁).hasNoLoansOrBorrows = true) (h2 : v₂.hasNoLoansOrBorrows = true) :
    (C.plug v₂).hasNoLoansOrBorrows = true := by
  simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
  exact ⟨hasLoans_plug_replace C h1.1 h2.1, hasBorrows_plug_replace C h1.2 h2.2⟩

theorem ValWF.variant_fieldless {krate : Crate} {tid : TypeDeclId} {vid : VariantId}
    {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
    (htd : (krate.typeDecls[tid]?).join = some td)
    (henum : td.kind = .Enum variants)
    (hvd : variants[vid]? = some vd)
    (hfieldless : vd.fields = []) :
    ValWF krate false (.variant tid vid vd.discriminant.value []) :=
  (ValWF.variant_iff _ _ _ _).mpr
    ⟨by simp [variantShapeOk, htd, henum, hvd, hfieldless], fun _ hm => nomatch hm⟩

theorem StateWF.storageLive_dead_or_bot {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {loc : LocalId} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hdead : Ω.getLocal? loc = some (.dead ty) ∨ Ω.getLocal? loc = some (.live (.bot ty))) :
    StateWF krate opaqueAdts ext (Ω.storageLive loc ty) :=
  hwf.storageLive loc ty fun s₀ hx => by
    rcases hdead with hd | hb
    · rw [hd] at hx; injection hx with h; subst h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · rw [hb] at hx; injection hx with h; subst h
      simp [LocalSlot.syms, LocalSlot.mutLoans, LocalSlot.shrLoans, LocalSlot.mutBorrows,
        LocalSlot.shrBorrows, LocalSlot.resBorrows, LocalSlot.countSymBRegion,
        symsInVal_leaf (.bot ty) trivial, mutLoansInVal_leaf (.bot ty) trivial,
        shrLoansInVal_leaf (.bot ty) trivial, mutBorrowsInVal_leaf (.bot ty) trivial,
        shrBorrowsInVal_leaf (.bot ty) trivial, resBorrowsInVal_leaf (.bot ty) trivial,
        symVal_countSymBRegion_leaf (.bot ty) trivial]

private theorem stateWF_hole_write_copyable {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {h_dest : SymHole} {v_old v_new : SymVal}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hread : h_dest.read? Ω = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_dest.write? Ω v_new = some Ω')
    (hvWF : ValWF krate false v_new)
    (hnoLoans : v_new.hasLoans = false)
    (hnoMut : v_new.hasMutOrResBorrows = false)
    (hnoSymB : ∀ σ ρ, v_new.countSymBRegion σ ρ = 0)
    (hsymsNodup : (symsInVal v_new).Nodup)
    (hsymsFresh : ∀ σ ∈ symsInVal v_new, ¬ Ω.containsValSym σ)
    (hshrBacked : ∀ ℓ ∈ shrBorrowsInVal v_new, Ω.containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans)
    (hnotLS : v_new.isLoanShr = false) :
    StateWF krate opaqueAdts ext Ω' :=
  have h1 := StateWFWithPending.push_copy (StateWFWithPending.nil_iff.mpr hwf) hvWF
    hnoLoans hnoMut hnoSymB hsymsNodup hsymsFresh hshrBacked
  h1.hole_write_in hread hnoLB hnotLS hwrite

end StmtWFHelpers

/-! ## Section 2: Per-Statement Direct `StateWF` Preservation Theorems -/

section DirectStmtWF

theorem StateWF.symEval_assign {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {dest : MiniRust.LLBC.Reg.Place} {rv : Rvalue}
    {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {v_new v_old : SymVal} {τ_new : SymTy} {h_dest : SymHole}
    {it_rv : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_new)}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {s₀ s₁ s₂ : SymId}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
    (hhyp : EvalRvalWFHyp krate opaqueAdts ctx sglob ext Ω Ω₁ [] rv v_new)
    (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hread : h_dest.read? Ω₂ = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₃ Ω₄ xf_rel) :
    StateWF krate opaqueAdts ext Ω₃ ∧ StateWF krate opaqueAdts ext Ω₄ := by
  have hwf₁ : StateWFWithPending krate opaqueAdts ext Ω₁ [v_new] :=
    (StateWFWithPending.nil_iff.mpr hwf).evalRvalRange hs₀ hrv hhyp
  have hwf₂ : StateWFWithPending krate opaqueAdts ext Ω₂ [v_new] := hwf₁.evalPlaceExprRange hexpr
  have hwf₃ : StateWF krate opaqueAdts ext Ω₃ := hwf₂.hole_write_in hread hnoLB hrv.isLoanShr_false hwrite
  exact ⟨hwf₃, hwf₃.stateRelWithEnv hrel⟩

theorem StateWF.symEval_setDiscriminant {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ Ω₂ Ω₃ : SymState} {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId}
    {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h_dest : SymHole} {v_old : SymVal}
    {tid : TypeDeclId} {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp Ω₁ it_pl)
    (hread : h_dest.read? Ω₁ = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htd : (krate.typeDecls[tid]?).join = some td)
    (henum : td.kind = .Enum variants)
    (hvd : variants[vid]? = some vd)
    (hfieldless : vd.fields = [])
    (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel) :
    StateWF krate opaqueAdts ext Ω₂ ∧ StateWF krate opaqueAdts ext Ω₃ := by
  have hwf₁ := hwf.evalPlaceExpr hexpr
  have hwf₂ : StateWF krate opaqueAdts ext Ω₂ :=
    stateWF_hole_write_copyable hwf₁ hread hnoLB hwrite
      (ValWF.variant_fieldless htd henum hvd hfieldless)
      (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
      (fun σ ρ => by rw [symVal_countSymBRegion_variant]; rfl)
      (by simp [symsInVal, collectInVal_variant])
      (fun _ hm => by simp [symsInVal, collectInVal_variant] at hm)
      (fun _ hm => by simp [shrBorrowsInVal, collectInVal_variant] at hm)
      rfl
  exact ⟨hwf₂, hwf₂.stateRelWithEnv hrel⟩

theorem StateWF.symEval_storageLiveExtra {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ : SymState} {loc : LocalId} {ty : SymTy}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hdead : Ω.getLocal? loc = some (.dead ty) ∨ Ω.getLocal? loc = some (.live (.bot ty)))
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob (Ω.storageLive loc ty) Ω₁ xf_rel) :
    StateWF krate opaqueAdts ext (Ω.storageLive loc ty) ∧ StateWF krate opaqueAdts ext Ω₁ :=
  let hwf_live := hwf.storageLive_dead_or_bot hdead
  ⟨hwf_live, hwf_live.stateRelWithEnv hrel⟩

theorem StateWF.symEval_storageDead {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ Ω₂ : SymState} {loc : LocalId} {ty : SymTy}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hdead : Ω.storageDead loc ty = some Ω₁)
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ xf_rel) :
    StateWF krate opaqueAdts ext Ω₁ ∧ StateWF krate opaqueAdts ext Ω₂ :=
  let hwf₁ := hwf.storageDead hdead
  ⟨hwf₁, hwf₁.stateRelWithEnv hrel⟩

theorem StateWF.symEval_dropActive {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h_pl : SymHole} {v : SymVal} {ty : SymTy}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
    (hread : h_pl.read? Ω₁ = some v)
    (hnoLB : v.hasNoLoansOrBorrows = true)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel) :
    StateWF krate opaqueAdts ext Ω₂ ∧ StateWF krate opaqueAdts ext Ω₃ :=
  let hwf₁ := hwf.evalPlaceExpr hexpr
  let hwf₂ := hwf₁.hole_write_bot hread hnoLB hwrite
  ⟨hwf₂, hwf₂.stateRelWithEnv hrel⟩

theorem StateWF.symEval_assert {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ : SymState} {op : Operand} {v_c : SymVal}
    {it_c : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hcond : EvalOperand krate opaqueAdts ctx sglob Ω op v_c (.scalar .Bool) Ω₁ it_c) :
    StateWF krate opaqueAdts ext Ω₁ :=
  (hwf.evalOperand_scalar hcond).1

theorem StateWF.symEval_call {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState}
    {dest : MiniRust.LLBC.Reg.Place} {c : Call}
    {entry : CallSpecEntry Eff krate ctx}
    {sp_dest : SymPlace} {it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h_destPre h_destPost : SymHole} {v_old v_dest_mid : SymVal} {τ_dest : SymTy}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (entry.inputTys.map ctx.carrier))}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp_dest Ω_destPre it_dest)
    (hreadPre : h_destPre.read? Ω_destPre = some v_old)
    (hnoLBPre : v_old.hasNoLoansOrBorrows = true)
    (hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs)
    (hargs : EvalOperands krate opaqueAdts ctx sglob Ω_preArgs c.args argVals entry.inputTys Ω_args it_args)
    (hhypOps : EvalOperandsWFHyp krate opaqueAdts ctx sglob ext [] Ω_preArgs c.args argVals Ω_args)
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    (hhypAbs : CallSiteAbsMatchWFHyp ext matchAbs)
    (hreadPost : h_destPost.read? Ω_mid = some v_dest_mid)
    (hnoLBPost : v_dest_mid.hasNoLoansOrBorrows = true)
    (hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest)
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_dest Ω_fin xf_rel) :
    StateWF krate opaqueAdts ext Ω_dest ∧ StateWF krate opaqueAdts ext Ω_fin := by
  have hwf_destPre := hwf.evalPlaceExpr hexpr
  have hwf_preArgs := hwf_destPre.hole_write_bot hreadPre hnoLBPre hdeinit
  have hwf_args : StateWFWithPending krate opaqueAdts ext Ω_args argVals := by
    simpa using (StateWFWithPending.nil_iff.mpr hwf_preArgs).evalOperands hargs hhypOps
  have hwf_mid := hwf_args.callSiteAbsMatch hargs.hasLoans_false matchAbs hhypAbs
  have hret_notLS : v_ret.isLoanShr = false :=
    (projOutputDag_isLoanShr_false matchAbs.hret_proj)
  have hwf_dest := hwf_mid.hole_write_in hreadPost hnoLBPost hret_notLS hwrite
  exact ⟨hwf_dest, hwf_dest.stateRelWithEnv hrel⟩
where
  projOutputDag_isLoanShr_false :
      ∀ {Ω₀ : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)},
        ProjOutputDag Ω₀ τ v A P S → v.isLoanShr = false
    | _, _, _, _, _, _, .symbolic _ _ => rfl
    | _, _, _, _, _, _, .tuple _ => rfl
    | _, _, _, _, _, _, .box _ _ => rfl
    | _, _, _, _, _, _, .pattern _ h => projOutputDag_isLoanShr_false h
    | _, _, _, _, _, _, .sharedStatic _ _ => rfl
    | _, _, _, _, _, _, .shared _ _ _ _ => rfl
    | _, _, _, _, _, _, .sharedUnfold _ _ _ _ _ _ => rfl
    | _, _, _, _, _, _, .«mut» _ _ _ _ => rfl
    | _, _, _, _, _, _, .refMutNested _ _ _ _ _ _ _ _ => rfl
    | _, _, _, _, _, _, .symProj _ _ _ _ _ => rfl

theorem StateWF.symEval_shallowBoxDrop_step {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
    {it_b it_tmp it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hb_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω bPl sp_b Ω_b it_b)
    (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
    (htmp_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
    (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
    (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
    (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
    (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
    (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
    (hdest_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest)
    (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
    (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
    (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃) :
    StateWF krate opaqueAdts ext Ω₁ ∧ StateWF krate opaqueAdts ext Ω₂ ∧
      StateWF krate opaqueAdts ext Ω₃ := by
  have hwf_b := hwf.evalPlaceExpr hb_expr
  have htmp_eq := EvalPlaceExpr.ofLocal_eq htmp_expr
  subst htmp_eq
  have hh_tmp := ResolvePlace.ofLocal_eq htmp_res
  subst hh_tmp
  have hwf₁ : StateWF krate opaqueAdts ext Ω₁ :=
    hwf_b.hole_write_bot hb_read (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]) hw_b
  have ⟨v_tmp₁, htmp_read₁, htmp_noLB₁⟩ :
      ∃ v₁, (SymHole.localHole tmpLoc .hole).read? Ω₁ = some v₁ ∧ v₁.hasNoLoansOrBorrows = true := by
    cases h_b with
    | anonHole u C =>
      have hloc : Ω₁.locals = Ω_tmp.locals := by
        simp only [SymHole.write?] at hw_b
        cases hu : Ω_tmp.getAnon? u <;> simp only [hu] at hw_b <;> try contradiction
        split at hw_b <;> try contradiction
        injection hw_b with hw_eq; rw [← hw_eq]; rfl
      refine ⟨v_tmp_old, ?_, htmp_noLB⟩
      simpa [SymHole.read?, SymState.getLocal?, hloc] using htmp_read
    | localHole x C =>
      simp only [SymHole.read?] at hb_read htmp_read
      cases hx : Ω_tmp.getLocal? x <;> simp only [hx] at hb_read <;> try contradiction
      rename_i sx; cases sx with
      | dead _ => simp at hb_read
      | live vx =>
        simp only [SymHole.write?, hx] at hw_b
        have hce := SymValCtx.extract?_eq_some_iff.mp hb_read
        simp only [hce, SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hw_b
        subst hw_b
        by_cases hxeq : tmpLoc = x
        · subst hxeq
          rw [hx] at htmp_read; dsimp only [SymValCtx.extract?] at htmp_read
          injection htmp_read with hv_eq
          refine ⟨C.plug (.bot (.box innerTy)), by simp [SymHole.read?, SymState.getLocal?_setLocal_self], ?_⟩
          apply C.hasNoLoansOrBorrows_plug_replace (v₁ := .box (.bot innerTy))
          · rw [← hv_eq, hce] at htmp_noLB; exact htmp_noLB
          · simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        · refine ⟨v_tmp_old, ?_, htmp_noLB⟩
          rw [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxeq)]
          exact htmp_read
  have hwf₂ : StateWF krate opaqueAdts ext Ω₂ :=
    hwf₁.hole_write_bot htmp_read₁ htmp_noLB₁ hw_tmp
  have hwf_destPre := hwf₂.evalPlaceExpr hdest_expr
  have hwf₃ : StateWF krate opaqueAdts ext Ω₃ :=
    stateWF_hole_write_copyable hwf_destPre hdest_read hdest_noLB hw_dest
      ((ValWF.tuple_iff _).mpr fun _ hm => nomatch hm)
      (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
      (fun σ ρ => by rw [symVal_countSymBRegion_tuple]; rfl)
      (by simp [symsInVal, collectInVal_tuple])
      (fun _ hm => by simp [symsInVal, collectInVal_tuple] at hm)
      (fun _ hm => by simp [shrBorrowsInVal, collectInVal_tuple] at hm)
      rfl
  exact ⟨hwf₁, hwf₂, hwf₃⟩

theorem StateWF.symEval_switchEnumSym_states {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h_scrut : SymHole} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {enumBranches : List ExpandEnumBranch}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
    (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
      h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hexp : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (halign : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
      ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches) :
    ∀ br ∈ enumBranches, StateWF krate opaqueAdts ext br.state := by
  have hwf₁ := hwf.evalPlaceExpr hexpr
  rcases hread with hrSym | hrSymB
  · exact StateWF.expandSymEnum_sym (tyId := tyId) hwf₁ ⟨σ, rs, ts, cs, trs, by simpa [SymLoanTarget.read?] using hrSym⟩ hexp
  · exact hwf₁.expandSymEnum hexp (halign hrSymB)

end DirectStmtWF

/-! ## Section 3: Derivation-Indexed `SymEval.StepHyps`, `StateWF.symEval_reaches`, & `NoAbortNoLoop` Exit `StateWF` -/

section UnifiedSymEvalWF

/-- Derivation-indexed step-WF obligations for a specific `SymEval` derivation (`[P1-2]`):
    one constructor per `SymEval` constructor, constraining ONLY the actual `EvalRval`,
    `EvalOperands`, `CallSiteAbsMatch`, and `ExpandSymEnum` derivations inside `heval`. -/
inductive SymEval.StepHyps {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} (ext : ExtSigEnv) :
    ∀ {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it → Prop where
  | assign {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {dest : MiniRust.LLBC.Reg.Place} {rv : Rvalue}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {v_new v_old : SymVal} {τ_new τ_dest : SymTy} {h_dest : SymHole}
      {it_rv : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_new)}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      {s₀ s₁ s₂ : SymId} {hs₀ : Ω.freshSym ≤ s₀}
      {hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv}
      {hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₁ s₂ Ω₁ dest sp Ω₂ it_pl}
      {hbounds : PlaceBoundsOk Ω₂ sp} {hres : ResolvePlace Ω₂ sp h_dest}
      {hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true} {hnotInShr : h_dest.insideLoanShr = false}
      {hread : h_dest.read? Ω₂ = some v_old} {hnoLB : v_old.hasNoLoansOrBorrows = true}
      {htyDest : placeSymTy? krate ctx.aliasFuel dest = some τ_dest}
      {htyEq : τ_new.eqUpToRegions τ_dest = true} {hwrite : h_dest.write? Ω₂ v_new = some Ω₃}
      {hpost : post.get .cont_normal = some Ω₄}
      {hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₃ Ω₄ xf_rel}
      (hhyp : EvalRvalWFHyp krate opaqueAdts ctx sglob ext Ω Ω₁ [] rv v_new) :
      SymEval.StepHyps ext (.assign hs₀ hrv hexpr hbounds hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hpost hrel)
  | setDiscriminant {Ω Ω₁ Ω₂ Ω₃ : SymState} {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_dest : SymHole} {v_old : SymVal} {tid : TypeDeclId} {rs : List RegionVar}
      {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₁ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (hdestTy : placeSymTy? krate ctx.aliasFuel dest = some (.adt tid rs ts cs trs))
      (hnotOp : opaqueAdts.contains tid = false) (htd : (krate.typeDecls[tid]?).join = some td)
      (henum : td.kind = .Enum variants) (hvd : variants[vid]? = some vd) (hfieldless : vd.fields = [])
      (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
      (hpost : post.get .cont_normal = some Ω₃)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel) :
      SymEval.StepHyps ext (.setDiscriminant hexpr hbounds hres hbox hnotInShr hread hnoLB hdestTy hnotOp htd henum hvd hfieldless hwrite hpost hrel)
  | storageLiveExtra {Ω Ω₁ : SymState} {loc : LocalId} {ty : SymTy} {post : SymPost}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hgt : loc > argCount)
      (hdead : Ω.getLocal? loc = some (.dead ty) ∨ Ω.getLocal? loc = some (.live (.bot ty)))
      (hpost : post.get .cont_normal = some Ω₁)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob (Ω.storageLive loc ty) Ω₁ xf_rel) :
      SymEval.StepHyps ext (.storageLiveExtra hgt hdead hpost hrel)
  | storageLiveParam {Ω : SymState} {loc : LocalId} {v : SymVal} {post : SymPost}
      (hle : loc ≤ argCount) (hlive : Ω.getLocal? loc = some (.live v))
      (hpost : post.get .cont_normal = some Ω) :
      SymEval.StepHyps ext (.storageLiveParam hle hlive hpost)
  | storageDead {Ω Ω₁ Ω₂ : SymState} {loc : LocalId} {ty : SymTy} {post : SymPost}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hgt : loc > argCount) (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
      (hty : Ω.localSymTy? loc = some ty) (hdead : Ω.storageDead loc ty = some Ω₁)
      (hpost : post.get .cont_normal = some Ω₂)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ xf_rel) :
      SymEval.StepHyps ext (.storageDead hgt hbox hty hdead hpost hrel)
  | storageDeadParam {Ω : SymState} {loc : LocalId} {post : SymPost}
      (hle : loc ≤ argCount) (hpost : post.get .cont_normal = some Ω) :
      SymEval.StepHyps ext (.storageDeadParam hle hpost)
  | placeMention {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp) (hpost : post.get .cont_normal = some Ω₁) :
      SymEval.StepHyps ext (.placeMention hexpr hbounds hpost)
  | dropConditionalBot {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : FnPtr} {uw : Block}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_pl : SymHole} {ty : SymTy} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hbot : h_pl.read? Ω₁ = some (.bot ty))
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEval.StepHyps ext (.dropConditionalBot hexpr hbounds hres hbox hbot hpost)
  | dropActive {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : FnPtr} {kind : DropKind}
      {uw : Block} {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_pl : SymHole} {v : SymVal} {ty : SymTy} {post : SymPost}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
      (hread : h_pl.read? Ω₁ = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
      (hnotBot : v.isBot = false) (hty : placeSymTy? krate ctx.aliasFuel pl = some ty)
      (hnonNoop : dropOracle.isNoopDrop fnPtr ty = false →
        v.srHasNoBot = true ∧ valMatchesErasedTy krate opaqueAdts v ty = true ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂) (hpost : post.get .cont_normal = some Ω₃)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel)
      (hval : ∀ env (a : ctx.carrier ty), valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      SymEval.StepHyps ext (.dropActive valOf hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hnonNoop hwrite hpost hrel hval)
  | «assert» {Ω Ω₁ : SymState} {data : AssertData} {uw : Block} {v_c : SymVal}
      {it_c : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))} {post : SymPost}
      (hcond : EvalOperand krate opaqueAdts ctx sglob Ω data.cond v_c (.scalar .Bool) Ω₁ it_c)
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEval.StepHyps ext (.assert hcond hpost)
  | call {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState} {c : Call}
      {dest : MiniRust.LLBC.Reg.Place} {uw : Block} {entry : CallSpecEntry Eff krate ctx}
      {sp_dest : SymPlace} {it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
      {argVals : List SymVal} {v_ret : SymVal}
      {it_args : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (entry.inputTys.map ctx.carrier))}
      {matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      {hspec : callOracle c.func = some entry}
      {hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp_dest Ω_destPre it_dest}
      {hbounds : PlaceBoundsOk Ω_destPre sp_dest} {hresPre : ResolvePlace Ω_destPre sp_dest h_destPre}
      {hbox : noAliasedBoxDerefPtr Ω_destPre sp_dest = true} {hnotInShrPre : h_destPre.insideLoanShr = false}
      {hread : h_destPre.read? Ω_destPre = some v_old} {hnoLB : v_old.hasNoLoansOrBorrows = true}
      {htyDest : placeSymTy? krate ctx.aliasFuel dest = some τ_dest}
      {hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs}
      {hargs : EvalOperands krate opaqueAdts ctx sglob Ω_preArgs c.args argVals entry.inputTys Ω_args it_args}
      {hresPost : ResolvePlace Ω_mid sp_dest h_destPost} {hnotInShrPost : h_destPost.insideLoanShr = false}
      {htyEq : entry.outputTy.eqUpToRegions τ_dest = true} {hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest}
      {hpost : post.get .cont_normal = some Ω_fin}
      {hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_dest Ω_fin xf_rel}
      (hhypOps : EvalOperandsWFHyp krate opaqueAdts ctx sglob ext [] Ω_preArgs c.args argVals Ω_args)
      (hhypAbs : CallSiteAbsMatchWFHyp ext matchAbs)
      (hdestNoLB : ∀ w, h_destPost.read? Ω_mid = some w → w.hasNoLoansOrBorrows = true) :
      SymEval.StepHyps ext (.call (uw := uw) (matchAbs := matchAbs) hspec hexpr hbounds hresPre hbox hnotInShrPre hread hnoLB htyDest hdeinit hargs hresPost hnotInShrPost htyEq hwrite hpost hrel)
  | panicStmt {Ω : SymState} {c : Call} {uw : Block} {post : SymPost} :
      SymEval.StepHyps ext (.panicStmt (Ω := Ω) (c := c) (uw := uw) (post := post))
  | switchConcreteBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {v_s : SymVal} {b : Bool} {blk : Block} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s}
      {hbool : v_s = .bool b}
      {hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false)]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br}
      (hbr_wf : SymEval.StepHyps ext hbr) :
      SymEval.StepHyps ext (.switchConcreteBool hscrut hbool hget hbr)
  | switchSymBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {σ : SymId} {blkT blkF : Block} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_T it_F : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee (.sym σ (.scalar .Bool)) (.scalar .Bool) Ω₁ it_s}
      {hgetT : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == 1 | none => false)]? = some blkT}
      {hgetF : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == 0 | none => false)]? = some blkF}
      {hbrT : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkT.statements) post it_T}
      {hbrF : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkF.statements) post it_F}
      (hbrT_wf : SymEval.StepHyps ext hbrT) (hbrF_wf : SymEval.StepHyps ext hbrF) :
      SymEval.StepHyps ext (.switchSymBool hscrut hgetT hgetF hbrT hbrF)
  | intArmsNil {Ω₁ : SymState} {allBranches : List Block} {post : SymPost} :
      SymEval.StepHyps ext (.intArmsNil (Ω₁ := Ω₁) (allBranches := allBranches) (post := post))
  | intArmsCons {Ω₁ : SymState} {c : ConstExpr} {brIdx : Nat} {rest : List (ConstExpr × Nat)} {allBranches : List Block}
      {k : Int} {blk : Block} {post : SymPost}
      {it_k it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {hk : constExprMatchInt? krate c = some k} {hblk : allBranches[brIdx]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_k}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.intArms rest allBranches restArms) post it_rest}
      (hbr_wf : SymEval.StepHyps ext hbr) (hrest_wf : SymEval.StepHyps ext hrest) :
      SymEval.StepHyps ext (.intArmsCons hk hblk hbr hrest)
  | switchInt {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {v_s : SymVal} {ity : IntegerTy} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_arms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign it_def : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))} {blk_d : Block}
      {hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar (.Integer ity)) Ω₁ it_s}
      {harms : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.intArms data.branches branches it_arms) post it_arms_ign}
      {hget_d : branches[data.fallback]? = some blk_d}
      {hdef : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk_d.statements) post it_def}
      (harms_wf : SymEval.StepHyps ext harms) (hdef_wf : SymEval.StepHyps ext hdef) :
      SymEval.StepHyps ext (.switchInt hscrut harms hget_d hdef)
  | switchEnumConcrete {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal} {adtTy : SymTy} {blk : Block} {post : SymPost}
      {it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hcopy : data.scrutinee = .Copy pl} {hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl}
      {hbounds : PlaceBoundsOk Ω₁ sp} {hres : ResolvePlaceRead Ω₁ sp t}
      {hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy}
      {hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == disc | none => false)]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br}
      (hbr_wf : SymEval.StepHyps ext hbr) :
      SymEval.StepHyps ext (.switchEnumConcrete hcopy hexpr hbounds hres hread hget hbr)
  | enumArmsNil {Ω : SymState} (dataBranches : List (ConstExpr × Nat)) (fallback : Nat) (allBranches : List Block) {post : SymPost} :
      SymEval.StepHyps ext (.enumArmsNil (Ω := Ω) dataBranches fallback allBranches (post := post))
  | enumArmsCons {Ω : SymState} {br : ExpandEnumBranch} {rest : List ExpandEnumBranch}
      {dataBranches : List (ConstExpr × Nat)} {fallback : Nat} {allBranches : List Block} {blk : Block} {post : SymPost}
      {it_br it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {hblk : allBranches[switchTargetIdx dataBranches fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == br.disc | none => false)]? = some blk}
      {hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount br.state (.stmts blk.statements) post it_br}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.enumArms rest dataBranches fallback allBranches restArms) post it_rest}
      (hbr_wf : SymEval.StepHyps ext hbr) (hrest_wf : SymEval.StepHyps ext hrest) :
      SymEval.StepHyps ext (.enumArmsCons hblk hbr hrest)
  | switchEnumSym {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_scrut : SymHole} {tyId : TypeDeclId} {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {enumBranches : List ExpandEnumBranch}
      {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))} {post : SymPost}
      {hcopy : data.scrutinee = .Copy pl} {hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl}
      {hbounds : PlaceBoundsOk Ω₁ sp} {hres : ResolvePlace Ω₁ sp h_scrut}
      {hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
        h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))}
      {hexp : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches}
      {harms : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.enumArms enumBranches data.branches data.fallback branches it_arms) post it_arms_ign}
      (halign : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
        ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches)
      (harms_wf : SymEval.StepHyps ext harms) :
      SymEval.StepHyps ext (.switchEnumSym hcopy hexpr hbounds hres hread hexp harms)
  | loop {Ω Ω_inv : SymState} {body : Block} {post : SymPost}
      {xf_init : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it_body : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hinit : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω_inv xf_init}
      {hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body}
      (hbody_wf : SymEval.StepHyps ext hbody) :
      SymEval.StepHyps ext (.loop hinit hbody)
  | «break» {Ω : SymState} (d : Nat) {post : SymPost} (hpost : post.get (.brk d) = some Ω) :
      SymEval.StepHyps ext (.break d hpost)
  | «continue» {Ω : SymState} (d : Nat) {post : SymPost} (hpost : post.get (.cont_loop d) = some Ω) :
      SymEval.StepHyps ext (.continue d hpost)
  | «return» {Ω : SymState} {v_ret : SymVal} {post : SymPost} (hlive : Ω.getLocal? 0 = some (.live v_ret))
      (howned : v_ret.isOwnedReturned = true) (hpost : post.get .ret = some Ω) :
      SymEval.StepHyps ext (.return hlive howned hpost)
  | unwindTerminate {Ω : SymState} (fid : FunDeclId) {post : SymPost} :
      SymEval.StepHyps ext (.unwindTerminate (Ω := Ω) fid (post := post))
  | unwindResume {Ω : SymState} {post : SymPost} :
      SymEval.StepHyps ext (.unwindResume (Ω := Ω) (post := post))
  | undefinedBehavior {Ω : SymState} {post : SymPost} :
      SymEval.StepHyps ext (.undefinedBehavior (Ω := Ω) (post := post))
  | nop {Ω : SymState} {post : SymPost} (hpost : post.get .cont_normal = some Ω) :
      SymEval.StepHyps ext (.nop hpost)
  | unsupported {Ω : SymState} (tag : String) {post : SymPost} (hpost : post.normal? = none) :
      SymEval.StepHyps ext (.unsupported (Ω := Ω) tag hpost)
  | nil {Ω : SymState} {post : SymPost} (hpost : post.get .cont_normal = some Ω) :
      SymEval.StepHyps ext (.nil hpost)
  | cons {Ω Ω_mid : SymState} {s : Statement} {ss : List Statement} {post : SymPost}
      {it_s it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hs : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) (post.withNormal Ω_mid) it_s}
      {hss : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_mid (.stmts ss) post it_ss}
      (hs_wf : SymEval.StepHyps ext hs) (hss_wf : SymEval.StepHyps ext hss) :
      SymEval.StepHyps ext (.cons hs hss)
  | consDiverge {Ω : SymState} {s : Statement} {ss : List Statement} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hs : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) { post with normal? := none } it_s}
      (hs_wf : SymEval.StepHyps ext hs) :
      SymEval.StepHyps ext (.consDiverge (ss := ss) hs)
  | shallowBoxDrop {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : Call} {uw : Block} {rest : List Statement} {post : SymPost}
      {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
      {it_b it_tmp it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
      {it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hdropCall : isShallowBoxDropCall krate c.func = true) (hargs : c.args = [.Move tmpPl])
      (hb_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω bPl sp_b Ω_b it_b)
      (hb_bounds : PlaceBoundsOk Ω_b sp_b) (hb_res : ResolvePlace Ω_b sp_b h_b)
      (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true) (hb_notInShr : h_b.insideLoanShr = false)
      (hb_ty : placeSymTy? krate ctx.aliasFuel bPl = some (.box innerTy))
      (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
      (htmp_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
      (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc)) (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
      (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true) (htmp_notInShr : h_tmp.insideLoanShr = false)
      (htmp_ty : ∃ ρ, placeSymTy? krate ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
      (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old) (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
      (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
      (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
      (hdest_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest)
      (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest) (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest)
      (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true) (hdest_notInShr : h_dest.insideLoanShr = false)
      (hdest_ty : placeSymTy? krate ctx.aliasFuel destPl = some .unit)
      (hdest_read : h_dest.read? Ω_destPre = some v_dest_old) (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
      (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₃ (.stmts rest) post it_rest}
      (hrest_wf : SymEval.StepHyps ext hrest) :
      SymEval.StepHyps ext (.shallowBoxDrop (uw := uw) hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
        htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB hw_b hw_tmp
        hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read hdest_noLB hw_dest hrest)
  | reorgPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hreorg : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' tgt post it}
      {htgt : tgt.isStmtOrStmts = true}
      (hrest_wf : SymEval.StepHyps ext hrest) :
      SymEval.StepHyps ext (.reorgPre hreorg hrest htgt)
  | stateRelPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf}
      {hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' tgt post it}
      {htgt : tgt.isStmtOrStmts = true}
      (hrest_wf : SymEval.StepHyps ext hrest) :
      SymEval.StepHyps ext (.stateRelPre hrel hrest htgt)
  | postWeaken {Ω : SymState} {tgt : SymEvalTarget ctx} {post₁ post₂ : SymPost}
      {xf : SymOutcome → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post₁ it}
      {hweak : SymPostRefines krate opaqueAdts ctx sglob post₁ post₂ xf}
      {htgt : tgt.isStmtOrStmts = true}
      (hbody_wf : SymEval.StepHyps ext hbody) :
      SymEval.StepHyps ext (.postWeaken hbody hweak htgt)

/-- Target-indexed input `StateWF` invariant for `SymEval`:
    `StateWF Ω` for `.stmt`/`.stmts`/`.intArms`, and `∀ br ∈ rem, StateWF br.state` for `.enumArms`. -/
def SymEvalTargetWF {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (ext : ExtSigEnv)
    (Ω : SymState) : SymEvalTarget ctx → Prop
  | .enumArms rem _ _ _ _ => ∀ br ∈ rem, StateWF krate opaqueAdts ext br.state
  | _ => StateWF krate opaqueAdts ext Ω

private theorem SymEvalTargetWF.reorg {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {tgt : SymEvalTarget ctx}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt)
    (hr : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    SymEvalTargetWF krate opaqueAdts ctx ext Ω' tgt := by
  cases tgt <;> first | exact h | exact StateWF.reorgWithEnv h hr

private theorem SymEvalTargetWF.stateRel {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {tgt : SymEvalTarget ctx}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt)
    (hr : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    SymEvalTargetWF krate opaqueAdts ctx ext Ω' tgt := by
  cases tgt <;> first | exact h | exact StateWF.stateRelWithEnv h hr

/-- Full `SymEval` reachability preservation across all 29 constructors:
    every outcome `o` in the reached outcome set `live` maps `post.get o = some Ω'` with `StateWF Ω'`. -/
theorem SymEval.stateWF_reaches {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv}
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {heval : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it}
    (hwf : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt)
    (hsafe : SymEval.StepHyps ext heval) :
    ∃ live : SymOutcome → Prop,
      ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' := by
  revert hwf
  induction hsafe with
  | assign hhyp =>
    intro hwf
    have hassignWF := StateWF.symEval_assign hwf ‹_› ‹EvalRvalRange _ _ _ _ _ _ _ _ _ _ _ _› hhyp
      ‹EvalPlaceExprRange _ _ _ _ _ _ _ _ _ _ _› ‹SymHole.read? _ _ = some _›
      ‹SymVal.hasNoLoansOrBorrows _ = true› ‹SymHole.write? _ _ _ = some _›
      ‹StateRelWithEnv _ _ _ _ _ _ _›
    exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, ‹SymPost.get _ .cont_normal = some _›, hassignWF.2⟩⟩
  | setDiscriminant hexpr _ _ _ _ hread hnoLB _ _ htd henum hvd hfieldless hwrite hpost hrel =>
    intro hwf
    have ⟨_, hwf₃⟩ := StateWF.symEval_setDiscriminant hwf hexpr hread hnoLB htd henum hvd hfieldless hwrite hrel
    exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf₃⟩⟩
  | storageLiveExtra _ hdead hpost hrel =>
    intro hwf
    have ⟨_, hwf₁⟩ := StateWF.symEval_storageLiveExtra hwf hdead hrel
    exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf₁⟩⟩
  | storageLiveParam _ _ hpost => intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | storageDead _ _ _ hdead hpost hrel =>
    intro hwf
    have ⟨_, hwf₂⟩ := StateWF.symEval_storageDead hwf hdead hrel
    exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf₂⟩⟩
  | storageDeadParam _ hpost => intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | placeMention hexpr _ hpost => intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf.evalPlaceExpr hexpr⟩⟩
  | dropConditionalBot hexpr _ _ _ _ hpost =>
    intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf.evalPlaceExpr hexpr⟩⟩
  | dropActive _ hexpr _ _ _ _ hread hnoLB _ _ _ hwrite hpost hrel _ =>
    intro hwf
    have ⟨_, hwf₃⟩ := StateWF.symEval_dropActive hwf hexpr hread hnoLB hwrite hrel
    exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf₃⟩⟩
  | «assert» hcond hpost =>
    intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, StateWF.symEval_assert hwf hcond⟩⟩
  | call hhypOps hhypAbs hdestNoLB =>
    intro hwf
    obtain ⟨v_mid, hreadPost⟩ := SymHole.read?_isSome_of_write? ‹SymHole.write? _ _ _ = some _›
    have hnoLBPost := hdestNoLB v_mid hreadPost
    have hcallWF := StateWF.symEval_call hwf ‹EvalPlaceExpr _ _ _ _ _ _ _ _ _›
      ‹SymHole.read? _ _ = some _› ‹SymVal.hasNoLoansOrBorrows _ = true›
      ‹SymHole.write? _ _ (SymVal.bot _) = some _› ‹EvalOperands _ _ _ _ _ _ _ _ _ _›
      hhypOps ‹CallSiteAbsMatch _ _ _ _ _ _ _ _› hhypAbs hreadPost hnoLBPost
      ‹SymHole.write? _ _ _ = some _› ‹StateRelWithEnv _ _ _ _ _ _ _›
    exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, ‹SymPost.get _ .cont_normal = some _›, hcallWF.2⟩⟩
  | panicStmt | intArmsNil | enumArmsNil _ _ _ | unwindTerminate _ | unwindResume | undefinedBehavior =>
    intro _; exact ⟨fun _ => False, fun _ hf => False.elim hf⟩
  | switchConcreteBool _ ih => intro hwf; exact ih (hwf.evalOperand_scalar ‹_›).1
  | switchSymBool _ _ ihT ihF =>
    intro hwf
    have hwf₁ := (hwf.evalOperand_scalar ‹_›).1
    obtain ⟨liveT, hlT⟩ := ihT hwf₁
    obtain ⟨liveF, hlF⟩ := ihF hwf₁
    exact ⟨fun o => liveT o ∨ liveF o, fun o ho => ho.elim (hlT o) (hlF o)⟩
  | intArmsCons _ _ ihBr ihRest =>
    intro hwf
    obtain ⟨liveBr, hlBr⟩ := ihBr hwf
    obtain ⟨liveRest, hlRest⟩ := ihRest hwf
    exact ⟨fun o => liveBr o ∨ liveRest o, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
  | switchInt _ _ ihArms ihDef =>
    intro hwf
    have hwf₁ := (hwf.evalOperand_scalar ‹_›).1
    obtain ⟨liveA, hlA⟩ := ihArms hwf₁
    obtain ⟨liveD, hlD⟩ := ihDef hwf₁
    exact ⟨fun o => liveA o ∨ liveD o, fun o ho => ho.elim (hlA o) (hlD o)⟩
  | switchEnumConcrete _ ihBr => intro hwf; exact ihBr (hwf.evalPlaceExpr ‹_›)
  | enumArmsCons _ _ ihBr ihRest =>
    intro hwf
    obtain ⟨liveBr, hlBr⟩ := ihBr (hwf _ (.head _))
    obtain ⟨liveRest, hlRest⟩ := ihRest (fun b hb => hwf b (.tail _ hb))
    exact ⟨fun o => liveBr o ∨ liveRest o, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
  | switchEnumSym halign _ ihArms =>
    intro hwf
    exact ihArms (StateWF.symEval_switchEnumSym_states hwf ‹_› ‹_› ‹_› halign)
  | loop _ ihBody =>
    intro hwf
    obtain ⟨liveB, hlB⟩ := ihBody (hwf.stateRelWithEnv ‹_›)
    let shift : SymOutcome → SymOutcome := fun
      | .cont_normal => .brk 0 | .brk d => .brk (d + 1) | .cont_loop d => .cont_loop (d + 1) | .ret => .ret
    refine ⟨fun o => liveB (shift o), fun o ho => ?_⟩
    obtain ⟨Ω', hget', hwf'⟩ := hlB (shift o) ho
    cases o <;> exact ⟨Ω', by simpa [shift, SymPost.get, SymPost.enterLoop] using hget', hwf'⟩
  | «break» d hpost => intro hwf; exact ⟨(· = .brk d), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | «continue» d hpost => intro hwf; exact ⟨(· = .cont_loop d), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | «return» _ _ hpost => intro hwf; exact ⟨(· = .ret), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | nop hpost => intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | unsupported _ _ => intro _; exact ⟨fun _ => False, fun _ hf => False.elim hf⟩
  | nil hpost => intro hwf; exact ⟨(· = .cont_normal), fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | cons _ _ ihS ihSS =>
    intro hwf
    obtain ⟨liveS, hlS⟩ := ihS hwf
    by_cases hcont : liveS .cont_normal
    · obtain ⟨Ω_m, hget_m, hwf_m⟩ := hlS .cont_normal hcont
      simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hget_m; subst hget_m
      obtain ⟨liveSS, hlSS⟩ := ihSS hwf_m
      refine ⟨fun o => (o ≠ .cont_normal ∧ liveS o) ∨ liveSS o, fun o ho => ?_⟩
      rcases ho with ⟨hne, hs⟩ | hss
      · obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
        cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret =>
          exact ⟨Ω', by simpa [SymPost.get, SymPost.withNormal] using hget', hwf'⟩
      · exact hlSS o hss
    · refine ⟨fun o => o ≠ .cont_normal ∧ liveS o, fun o ⟨hne, hs⟩ => ?_⟩
      obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
      cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret =>
        exact ⟨Ω', by simpa [SymPost.get, SymPost.withNormal] using hget', hwf'⟩
  | consDiverge _ ihS =>
    intro hwf
    obtain ⟨liveS, hlS⟩ := ihS hwf
    refine ⟨fun o => o ≠ .cont_normal ∧ liveS o, fun o ⟨hne, hs⟩ => ?_⟩
    obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
    cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret =>
      exact ⟨Ω', by simpa [SymPost.get] using hget', hwf'⟩
  | shallowBoxDrop _ _ hb_expr _ _ _ _ _ hb_read htmp_expr _ htmp_res _ _ _ htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr _ _ _ _ _ hdest_read hdest_noLB hw_dest _ ihRest =>
    intro hwf
    have ⟨_, _, hwf₃⟩ := StateWF.symEval_shallowBoxDrop_step hwf hb_expr hb_read
      htmp_expr htmp_res htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_read hdest_noLB hw_dest
    exact ihRest hwf₃
  | reorgPre _ ihRest => intro hwf; exact ihRest (hwf.reorg ‹_›)
  | stateRelPre _ ihRest => intro hwf; exact ihRest (hwf.stateRel ‹_›)
  | postWeaken _ ihBody =>
    intro hwf
    obtain ⟨live₁, hl₁⟩ := ihBody hwf
    refine ⟨live₁, fun o ho => ?_⟩
    obtain ⟨Ω₁, hget₁, hwf₁⟩ := hl₁ o ho
    obtain ⟨Ω₂, hget₂, hrel⟩ := ‹SymPostRefines _ _ _ _ _ _ _› o Ω₁ hget₁
    exact ⟨Ω₂, hget₂, hwf₁.stateRelWithEnv hrel⟩

theorem SymEvalStmtsCharon.stateWF_reaches {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv}
    {Ω : SymState} {ss : List Statement} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω ss post it}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hsafe : SymEval.StepHyps ext heval) :
    ∃ live : SymOutcome → Prop,
      ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' :=
  SymEval.stateWF_reaches (heval := heval) hwf hsafe

mutual
  /-- Syntactic check that a statement contains no aborting (`Panic`/`Unwind`/`UB`/`Unsupported`)
      leaf and no `Loop` construct. -/
  def stmtHasNoAbortNoLoop : Statement → Bool
    | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ | .Loop _ => false
    | .Switch _ branches => blocksHaveNoAbortNoLoop branches
    | _ => true
  termination_by s => sizeOf s

  /-- Check `stmtHasNoAbortNoLoop` across all blocks in a `Switch`. -/
  def blocksHaveNoAbortNoLoop : List Block → Bool
    | [] => true
    | ⟨stmts⟩ :: bs => stmtsHaveNoAbortNoLoop stmts && blocksHaveNoAbortNoLoop bs
  termination_by bs => sizeOf bs

  /-- Check `stmtHasNoAbortNoLoop` across a statement list. -/
  def stmtsHaveNoAbortNoLoop : List Statement → Bool
    | [] => true
    | s :: ss => stmtHasNoAbortNoLoop s && stmtsHaveNoAbortNoLoop ss
  termination_by ss => sizeOf ss
end

private theorem blocksHaveNoAbortNoLoop_mem {bs : List Block} {b : Block}
    (hall : blocksHaveNoAbortNoLoop bs = true) (hb : b ∈ bs) :
    stmtsHaveNoAbortNoLoop b.statements = true := by
  induction bs with
  | nil => cases hb
  | cons b' bs ih =>
    cases b' with
    | mk stmts =>
      simp only [blocksHaveNoAbortNoLoop, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hb with rfl | htl
      · exact hall.1
      · exact ih hall.2 htl

/-- Predicate asserting non-empty `enumArms` inside `SymEvalTargetWF` / `stmtsHaveNoAbortNoLoop`. -/
def SymEvalHasNonEmptyBranch : ∀ {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}, SymEvalTarget ctx → Prop
  | _, _, _, _, .stmt s => stmtHasNoAbortNoLoop s = true
  | _, _, _, _, .stmts ss => stmtsHaveNoAbortNoLoop ss = true
  | _, _, _, _, .intArms rem allBranches _ =>
    blocksHaveNoAbortNoLoop allBranches = true ∧
      ∀ p ∈ rem, (allBranches[p.2]?).isSome = true
  | _, _, _, _, .enumArms _ _ _ allBranches _ =>
    blocksHaveNoAbortNoLoop allBranches = true

/-- Non-emptiness of `live` guaranteed for non-empty/non-aborting `SymEvalTarget`s. -/
def SymEvalLiveNonEmpty {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (live : SymOutcome → Prop) : SymEvalTarget ctx → Prop
  | .intArms _ _ _ | .enumArms [] _ _ _ _ => True
  | _ => ∃ o, live o

private theorem symEval_reaches_nonempty {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv}
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {heval : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it}
    (hwf : SymEvalTargetWF krate opaqueAdts ctx ext Ω tgt)
    (hsafe : SymEval.StepHyps ext heval)
    (hnoloop : SymEvalHasNonEmptyBranch tgt)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    ∃ live : SymOutcome → Prop,
      SymEvalLiveNonEmpty live tgt ∧
      ∀ o, live o → ∃ Ω', post.get o = some Ω' ∧ StateWF krate opaqueAdts ext Ω' := by
  revert hwf hnoloop
  induction hsafe with
  | assign hhyp =>
    intro hwf _
    have hassignWF := StateWF.symEval_assign hwf ‹_› ‹EvalRvalRange _ _ _ _ _ _ _ _ _ _ _ _› hhyp
      ‹EvalPlaceExprRange _ _ _ _ _ _ _ _ _ _ _› ‹SymHole.read? _ _ = some _›
      ‹SymVal.hasNoLoansOrBorrows _ = true› ‹SymHole.write? _ _ _ = some _›
      ‹StateRelWithEnv _ _ _ _ _ _ _›
    exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩,
      fun o ho => ho ▸ ⟨_, ‹SymPost.get _ .cont_normal = some _›, hassignWF.2⟩⟩
  | setDiscriminant hexpr _ _ _ _ hread hnoLB _ _ htd henum hvd hfieldless hwrite hpost hrel =>
    intro hwf _
    have ⟨_, hwf₃⟩ := StateWF.symEval_setDiscriminant hwf hexpr hread hnoLB htd henum hvd hfieldless hwrite hrel
    exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf₃⟩⟩
  | storageLiveExtra _ hdead hpost hrel =>
    intro hwf _
    have ⟨_, hwf₁⟩ := StateWF.symEval_storageLiveExtra hwf hdead hrel
    exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf₁⟩⟩
  | storageLiveParam _ _ hpost => intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | storageDead _ _ _ hdead hpost hrel =>
    intro hwf _
    have ⟨_, hwf₂⟩ := StateWF.symEval_storageDead hwf hdead hrel
    exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf₂⟩⟩
  | storageDeadParam _ hpost => intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | placeMention hexpr _ hpost => intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf.evalPlaceExpr hexpr⟩⟩
  | dropConditionalBot hexpr _ _ _ _ hpost =>
    intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf.evalPlaceExpr hexpr⟩⟩
  | dropActive _ hexpr _ _ _ _ hread hnoLB _ _ _ hwrite hpost hrel _ =>
    intro hwf _
    have ⟨_, hwf₃⟩ := StateWF.symEval_dropActive hwf hexpr hread hnoLB hwrite hrel
    exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf₃⟩⟩
  | «assert» hcond hpost =>
    intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, StateWF.symEval_assert hwf hcond⟩⟩
  | call hhypOps hhypAbs hdestNoLB =>
    intro hwf _
    obtain ⟨v_mid, hreadPost⟩ := SymHole.read?_isSome_of_write? ‹SymHole.write? _ _ _ = some _›
    have hnoLBPost := hdestNoLB v_mid hreadPost
    have hcallWF := StateWF.symEval_call hwf ‹EvalPlaceExpr _ _ _ _ _ _ _ _ _›
      ‹SymHole.read? _ _ = some _› ‹SymVal.hasNoLoansOrBorrows _ = true›
      ‹SymHole.write? _ _ (SymVal.bot _) = some _› ‹EvalOperands _ _ _ _ _ _ _ _ _ _›
      hhypOps ‹CallSiteAbsMatch _ _ _ _ _ _ _ _› hhypAbs hreadPost hnoLBPost
      ‹SymHole.write? _ _ _ = some _› ‹StateRelWithEnv _ _ _ _ _ _ _›
    exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩,
      fun o ho => ho ▸ ⟨_, ‹SymPost.get _ .cont_normal = some _›, hcallWF.2⟩⟩
  | panicStmt | loop _ | unwindTerminate _ | unwindResume | undefinedBehavior | unsupported _ _ =>
    intro _ hnoloop
    simp [SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hnoloop
  | switchConcreteBool _ ih =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hnoloop
    exact ih (hwf.evalOperand_scalar ‹_›).1 (blocksHaveNoAbortNoLoop_mem hnoloop (List.mem_of_getElem? ‹_›))
  | switchSymBool _ _ ihT ihF =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hnoloop
    have hwf₁ := (hwf.evalOperand_scalar ‹_›).1
    obtain ⟨liveT, ⟨oT, hoT⟩, hlT⟩ := ihT hwf₁ (blocksHaveNoAbortNoLoop_mem hnoloop (List.mem_of_getElem? ‹_›))
    obtain ⟨liveF, _, hlF⟩ := ihF hwf₁ (blocksHaveNoAbortNoLoop_mem hnoloop (List.mem_of_getElem? ‹_›))
    exact ⟨fun o => liveT o ∨ liveF o, ⟨oT, Or.inl hoT⟩, fun o ho => ho.elim (hlT o) (hlF o)⟩
  | intArmsNil => intro _ _; exact ⟨fun _ => False, trivial, fun _ hf => False.elim hf⟩
  | intArmsCons _ _ ihBr ihRest =>
    intro hwf hnoloop
    dsimp only [SymEvalHasNonEmptyBranch] at hnoloop
    obtain ⟨liveBr, _, hlBr⟩ := ihBr hwf (blocksHaveNoAbortNoLoop_mem hnoloop.1 (List.mem_of_getElem? ‹_›))
    obtain ⟨liveRest, _, hlRest⟩ := ihRest hwf ⟨hnoloop.1, fun p hp => hnoloop.2 p (.tail _ hp)⟩
    exact ⟨fun o => liveBr o ∨ liveRest o, trivial, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
  | switchInt _ _ ihArms ihDef =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hnoloop
    have hwf₁ := (hwf.evalOperand_scalar ‹_›).1
    exact ihDef hwf₁ (blocksHaveNoAbortNoLoop_mem hnoloop (List.mem_of_getElem? ‹_›))
  | switchEnumConcrete _ ihBr =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hnoloop
    exact ihBr (hwf.evalPlaceExpr ‹_›) (blocksHaveNoAbortNoLoop_mem hnoloop (List.mem_of_getElem? ‹_›))
  | enumArmsNil _ _ _ => intro _ _; exact ⟨fun _ => False, trivial, fun _ hf => False.elim hf⟩
  | enumArmsCons _ _ ihBr ihRest =>
    intro hwf hnoloop
    dsimp only [SymEvalHasNonEmptyBranch] at hnoloop
    obtain ⟨liveBr, ⟨oBr, hoBr⟩, hlBr⟩ := ihBr (hwf _ (.head _)) (blocksHaveNoAbortNoLoop_mem hnoloop (List.mem_of_getElem? ‹_›))
    obtain ⟨liveRest, _, hlRest⟩ := ihRest (fun b hb => hwf b (.tail _ hb)) hnoloop
    exact ⟨fun o => liveBr o ∨ liveRest o, ⟨oBr, Or.inl hoBr⟩, fun o ho => ho.elim (hlBr o) (hlRest o)⟩
  | switchEnumSym halign _ ihArms =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtHasNoAbortNoLoop] at hnoloop
    have hbrWF : ∀ (br : ExpandEnumBranch), br ∈ _ → StateWF krate opaqueAdts ext br.state :=
      StateWF.symEval_switchEnumSym_states hwf ‹_› ‹_› ‹_› halign
    obtain ⟨live, hne, hl⟩ := ihArms hbrWF hnoloop
    obtain ⟨br0, rest, hrem⟩ := List.exists_cons_of_ne_nil (hnonemptyEnum ‹_›)
    rw [hrem] at hne
    exact ⟨live, hne, hl⟩
  | «break» d hpost => intro hwf _; exact ⟨(· = .brk d), ⟨.brk d, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | «continue» d hpost => intro hwf _; exact ⟨(· = .cont_loop d), ⟨.cont_loop d, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | «return» _ _ hpost => intro hwf _; exact ⟨(· = .ret), ⟨.ret, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | nop hpost => intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | nil hpost => intro hwf _; exact ⟨(· = .cont_normal), ⟨.cont_normal, rfl⟩, fun o ho => ho ▸ ⟨_, hpost, hwf⟩⟩
  | cons _ _ ihS ihSS =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop, Bool.and_eq_true] at hnoloop
    obtain ⟨liveS, ⟨oS, hoS⟩, hlS⟩ := ihS hwf hnoloop.1
    by_cases hcont : liveS .cont_normal
    · obtain ⟨Ω_m, hget_m, hwf_m⟩ := hlS .cont_normal hcont
      simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hget_m; subst hget_m
      obtain ⟨liveSS, ⟨oSS, hoSS⟩, hlSS⟩ := ihSS hwf_m hnoloop.2
      refine ⟨fun o => (o ≠ .cont_normal ∧ liveS o) ∨ liveSS o, ⟨oSS, Or.inr hoSS⟩, fun o ho => ?_⟩
      rcases ho with ⟨hne, hs⟩ | hss
      · obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
        cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret =>
          exact ⟨Ω', by simpa [SymPost.get, SymPost.withNormal] using hget', hwf'⟩
      · exact hlSS o hss
    · have hneS : oS ≠ .cont_normal := fun hc => hcont (hc ▸ hoS)
      refine ⟨fun o => o ≠ .cont_normal ∧ liveS o, ⟨oS, hneS, hoS⟩, fun o ⟨hne, hs⟩ => ?_⟩
      obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
      cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret =>
        exact ⟨Ω', by simpa [SymPost.get, SymPost.withNormal] using hget', hwf'⟩
  | consDiverge _ ihS =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop, Bool.and_eq_true] at hnoloop
    obtain ⟨liveS, ⟨oS, hoS⟩, hlS⟩ := ihS hwf hnoloop.1
    have hneS : oS ≠ .cont_normal := fun hc => by
      obtain ⟨Ω', hget', _⟩ := hlS .cont_normal (hc ▸ hoS); simp [SymPost.get] at hget'
    refine ⟨fun o => o ≠ .cont_normal ∧ liveS o, ⟨oS, hneS, hoS⟩, fun o ⟨hne, hs⟩ => ?_⟩
    obtain ⟨Ω', hget', hwf'⟩ := hlS o hs
    cases o with | cont_normal => exact absurd rfl hne | brk _ | cont_loop _ | ret =>
      exact ⟨Ω', by simpa [SymPost.get] using hget', hwf'⟩
  | shallowBoxDrop _ _ hb_expr _ _ _ _ _ hb_read htmp_expr _ htmp_res _ _ _ htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr _ _ _ _ _ hdest_read hdest_noLB hw_dest _ ihRest =>
    intro hwf hnoloop
    simp only [SymEvalHasNonEmptyBranch, stmtsHaveNoAbortNoLoop, stmtHasNoAbortNoLoop, Bool.and_eq_true] at hnoloop
    have ⟨_, _, hwf₃⟩ := StateWF.symEval_shallowBoxDrop_step hwf hb_expr hb_read
      htmp_expr htmp_res htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_read hdest_noLB hw_dest
    exact ihRest hwf₃ hnoloop.2.2
  | reorgPre _ ihRest => intro hwf hnoloop; exact ihRest (hwf.reorg ‹_›) hnoloop
  | stateRelPre _ ihRest => intro hwf hnoloop; exact ihRest (hwf.stateRel ‹_›) hnoloop
  | postWeaken _ ihBody =>
    intro hwf hnoloop
    obtain ⟨live₁, hne, hl₁⟩ := ihBody hwf hnoloop
    refine ⟨live₁, hne, fun o ho => ?_⟩
    obtain ⟨Ω₁, hget₁, hwf₁⟩ := hl₁ o ho
    obtain ⟨Ω₂, hget₂, hrel⟩ := ‹SymPostRefines _ _ _ _ _ _ _› o Ω₁ hget₁
    exact ⟨Ω₂, hget₂, hwf₁.stateRelWithEnv hrel⟩

/-- For `SymPost.ofNormal Ω_fin` on an abort/loop-free block with inhabited enum switches,
    `SymEvalStmtsCharon` preserves `StateWF krate opaqueAdts ext Ω_fin`. -/
theorem StateWF.symEval_ofNormal_noAbortNoLoop {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv}
    {Ω Ω_fin : SymState} {ss : List Statement}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω ss (SymPost.ofNormal Ω_fin) it}
    (hsafe : SymEval.StepHyps ext heval)
    (hno : stmtsHaveNoAbortNoLoop ss = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    StateWF krate opaqueAdts ext Ω_fin := by
  obtain ⟨live, ⟨o, ho⟩, hl⟩ := symEval_reaches_nonempty (heval := heval) hwf hsafe hno hnonemptyEnum
  obtain ⟨Ω', hget', hwf'⟩ := hl o ho
  cases o <;> simp [SymPost.get, SymPost.ofNormal] at hget'
  subst hget'; exact hwf'

/-- For `SymPost.ofRet Ω_ret` on an abort/loop-free block with inhabited enum switches,
    `SymEvalStmtsCharon` preserves `StateWF krate opaqueAdts ext Ω_ret`. -/
theorem StateWF.symEval_ofRet_noAbortNoLoop {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {ext : ExtSigEnv}
    {Ω Ω_ret : SymState} {ss : List Statement}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {heval : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω ss (SymPost.ofRet Ω_ret) it}
    (hsafe : SymEval.StepHyps ext heval)
    (hno : stmtsHaveNoAbortNoLoop ss = true)
    (hnonemptyEnum : ∀ {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch},
      ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches → enumBranches ≠ []) :
    StateWF krate opaqueAdts ext Ω_ret := by
  obtain ⟨live, ⟨o, ho⟩, hl⟩ := symEval_reaches_nonempty (heval := heval) hwf hsafe hno hnonemptyEnum
  obtain ⟨Ω', hget', hwf'⟩ := hl o ho
  cases o <;> simp [SymPost.get, SymPost.ofRet] at hget'
  subst hget'; exact hwf'

end UnifiedSymEvalWF

/-! ## Section 4: Kernel-Checked Statement & Control-Flow Sanity Canaries -/

section StmtsWFCanaries

private abbrev stmtCanU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev stmtCanCrate : Crate :=
  { crateName := "sym_eval_stmts_wf_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: `StateWF.symEval_storageLiveExtra` & `StateWF.symEval_storageDead` on an extra local. -/
private example {Eff : Effect.{0}} {fd : FunDecl} {ctx : PolyTyCtx Eff stmtCanCrate fd}
    {sglob : StaticGlobalSig Eff stmtCanCrate fd ctx}
    {ext : ExtSigEnv} {Ω Ω₁ Ω₂ : SymState}
    {xf₁ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF stmtCanCrate [] ext Ω)
    (hdead : Ω.getLocal? 3 = some (.dead stmtCanU64))
    (hrel₁ : StateRelWithEnv stmtCanCrate [] ctx sglob (Ω.storageLive 3 stmtCanU64) Ω₁ xf₁)
    (hkill : Ω₁.storageDead 3 stmtCanU64 = some Ω₂) :
    StateWF stmtCanCrate [] ext (Ω.storageLive 3 stmtCanU64) ∧ StateWF stmtCanCrate [] ext Ω₁ ∧
      StateWF stmtCanCrate [] ext Ω₂ :=
  let ⟨hwfL, hwf₁⟩ := StateWF.symEval_storageLiveExtra hwf (.inl hdead) hrel₁
  ⟨hwfL, hwf₁, hwf₁.storageDead hkill⟩

/-- Canary 2: `StateWF.symEval_ofRet_noAbortNoLoop` on a closed straight-line bool body (`0` external hyps). -/
private example {Eff : Effect.{0}} {fd : FunDecl} {ctx : PolyTyCtx Eff stmtCanCrate fd}
    {sglob : StaticGlobalSig Eff stmtCanCrate fd ctx}
    {dropOracle : DropSpecOracle Eff stmtCanCrate ctx} {callOracle : CallSpecOracle Eff stmtCanCrate ctx}
    {ext : ExtSigEnv}
    (hwf : StateWF stmtCanCrate [] ext (SymState.empty.setLocal 0 (.live (.bot (.scalar .Bool))))) :
    let Ω₀ : SymState := SymState.empty.setLocal 0 (.live (.bot (.scalar .Bool)))
    let Ω_ret : SymState := SymState.empty.setLocal 0 (.live (.bool true))
    let pl0 : MiniRust.LLBC.Reg.Place := { kind := .Local 0, ty := .Scalar .Bool }
    let ss : List Statement := [.Assign pl0 (.Use (.Const { kind := .Bool true, ty := .Scalar .Bool }) false), .Return]
    ∃ it, SymEvalStmtsCharon stmtCanCrate [] ctx sglob dropOracle callOracle 1 Ω₀ ss (SymPost.ofRet Ω_ret) it ∧
      StateWF stmtCanCrate [] ext Ω_ret := by
  intro Ω₀ Ω_ret pl0 ss
  have hev : EvalOperandRange stmtCanCrate [] ctx sglob Ω₀.freshSym Ω₀.freshSym Ω₀
      (.Const { kind := .Bool true, ty := .Scalar .Bool }) (.bool true) (.scalar .Bool) Ω₀
      (fun env => pure (env, cast ctx.carrier_bool.symm true)) :=
    ⟨0, EvalOperandWithRange.constBool (Nat.le_refl _) true (.Scalar .Bool) rfl⟩
  have hres0 : ResolvePlace Ω₀ (.ofLocal 0) (.localHole 0 .hole) := ResolvePlace.loc (by cbv)
  let hassign : SymEvalStmt stmtCanCrate [] ctx sglob dropOracle callOracle 1 Ω₀
      (.Assign pl0 (.Use (.Const { kind := .Bool true, ty := .Scalar .Bool }) false))
      ((SymPost.ofRet Ω_ret).withNormal Ω_ret) _ :=
    SymEval.assign (Nat.le_refl _) (.use hev) (EvalPlaceExprRange.local Ω₀.freshSym Ω₀ 0 (.Scalar .Bool))
      ⟨PlaceDerefPrefixInit.of_resolvePlace hres0, .nil _⟩ hres0 ⟨by cbv, by cbv⟩ rfl (by cbv) (by cbv)
      (by cbv) (by cbv) (by dsimp only [Ω₀, Ω_ret, SymHole.write?, SymValCtx.plug]; cbv) rfl
      (.nil Ω_ret (SymState.boxDerefPtrsAlive_of_nil (by cbv)))
  let hret : SymEvalStmt stmtCanCrate [] ctx sglob dropOracle callOracle 1 Ω_ret .Return
      { SymPost.ofRet Ω_ret with normal? := none } _ :=
    SymEval.return (by cbv) (by cbv) rfl
  let heval : SymEvalStmtsCharon stmtCanCrate [] ctx sglob dropOracle callOracle 1 Ω₀ ss (SymPost.ofRet Ω_ret) _ :=
    SymEval.cons hassign (SymEval.consDiverge (ss := []) hret)
  have hsafe_assign : SymEval.StepHyps ext hassign :=
    SymEval.StepHyps.assign (dropOracle := dropOracle) (callOracle := callOracle) (argCount := 1)
      (hs₀ := Nat.le_refl _) (hrv := .use hev)
      (hexpr := EvalPlaceExprRange.local Ω₀.freshSym Ω₀ 0 (.Scalar .Bool))
      (hbounds := ⟨PlaceDerefPrefixInit.of_resolvePlace hres0, .nil _⟩) (hres := hres0)
      (hbox := ⟨by cbv, by cbv⟩) (hnotInShr := rfl) (hread := (by cbv)) (hnoLB := (by cbv))
      (htyDest := (by cbv)) (htyEq := (by cbv))
      (hwrite := (by dsimp only [Ω₀, Ω_ret, SymHole.write?, SymValCtx.plug]; cbv))
      (hpost := rfl) (hrel := .nil Ω_ret (SymState.boxDerefPtrsAlive_of_nil (by cbv)))
      (hhyp := trivial)
  have hsafe_ret : SymEval.StepHyps ext hret :=
    SymEval.StepHyps.return (dropOracle := dropOracle) (callOracle := callOracle) (argCount := 1)
      (hlive := (by cbv)) (howned := (by cbv)) (hpost := rfl)
  have hsafe : SymEval.StepHyps ext heval :=
    SymEval.StepHyps.cons (hs := hassign) (hss := SymEval.consDiverge (ss := []) hret)
      hsafe_assign (SymEval.StepHyps.consDiverge (hs := hret) hsafe_ret)
  exact ⟨_, heval, StateWF.symEval_ofRet_noAbortNoLoop hwf hsafe (by cbv)
    (fun hexp => by cases hexp <;> simp at *)⟩

/-- Canary 3: `StateWF.symEval_shallowBoxDrop_step` directly preserves `StateWF` across all 3 writes. -/
private example {Eff : Effect.{0}} {fd : FunDecl} {ctx : PolyTyCtx Eff stmtCanCrate fd}
    {sglob : StaticGlobalSig Eff stmtCanCrate fd ctx}
    {ext : ExtSigEnv} {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
    {it_b it_tmp it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h_b h_tmp h_dest : SymHole} {v_tmp_old v_dest_old : SymVal}
    (hwf : StateWF stmtCanCrate [] ext Ω)
    (hb_expr : EvalPlaceExpr stmtCanCrate [] ctx sglob Ω bPl sp_b Ω_b it_b)
    (hb_read : h_b.read? Ω_b = some (.box (.bot stmtCanU64)))
    (htmp_expr : EvalPlaceExpr stmtCanCrate [] ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
    (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
    (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
    (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
    (hw_b : h_b.write? Ω_tmp (.bot (.box stmtCanU64)) = some Ω₁)
    (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box stmtCanU64) .Mut)) = some Ω₂)
    (hdest_expr : EvalPlaceExpr stmtCanCrate [] ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest)
    (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
    (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
    (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃) :
    StateWF stmtCanCrate [] ext Ω₃ :=
  (StateWF.symEval_shallowBoxDrop_step hwf hb_expr hb_read htmp_expr htmp_res htmp_read htmp_noLB
    hw_b hw_tmp hdest_expr hdest_read hdest_noLB hw_dest).2.2

end StmtsWFCanaries

end Aeneas.Sym
