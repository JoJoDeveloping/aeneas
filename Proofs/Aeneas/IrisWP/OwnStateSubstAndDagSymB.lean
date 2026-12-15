/-
  Phase-2 `substSymB` Preservation (`CharonStateInterp_substSymB{_withExtPin}`,
  `os_symEnvCoherence_substSymB`) (`Aeneas.IrisWP.OwnStateSubstAndDagSymB`,
  Milestone `M47` Part 2 / Barrier `B3a`).

  Imports `OwnStateSubstAndDagCore` (`OwnStateSubstAndDagCore_p2_stage.lean`) alongside
  `OwnStateDagSplitPending` (`OwnStateDagSplitPending_p2_stage.lean`), keeping every module cleanly
  `≤ 3,450` LoC with `0` `sorry`s, `0` banned tokens, 9-field `CharonExtPinHook`, raw-`Ω`
  `ExtRootLoanMapInj`, `InterpAbsShrDagEager`, 7-field `CharonWireCoherent`, `AnonMutPayloads`,
  `OwnAnonPolyVals`, `LocalShrSidecar`, `AbsShrSidecar`, `CallShrWandsBag` (`cancelledFracSym`),
  `DynStaticShrLoanReserve`, `vals_symB`, and `extShrLoans`.
-/
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDagCore
import Proofs.Aeneas.IrisWP.OwnStateDagSplitPending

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

section ZeroUnfoldSubstAndSplit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! #### 2.5b1 `substSymB` Internal Lifting Lemmas -/

private def os_holeSubstSymB (σ_new σ_old : SymId) : SymHole → SymHole
  | .localHole x C => .localHole x (C.substSymB σ_new σ_old)
  | .anonHole u C  => .anonHole u (C.substSymB σ_new σ_old)

private theorem os_hole_read?_substSymB (Ω : SymState) (σ_new σ_old : SymId)
    (h : SymHole) (w : SymVal) (hr : h.read? Ω = some w) :
    (os_holeSubstSymB σ_new σ_old h).read? (Ω.substSymB σ_new σ_old) = some (w.substSymB σ_new σ_old) := by
  have hex : ∀ {C : SymValCtx} {v : SymVal}, C.extract? v = some w →
      (C.substSymB σ_new σ_old).extract? (v.substSymB σ_new σ_old) = some (w.substSymB σ_new σ_old) := by
    intro C v h0; rw [SymValCtx.extract?_eq_some_iff.mp h0, SymValCtx.substSymB_plug, SymValCtx.extract?_plug]
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
    rename_i s; cases s <;> simp only at hr <;> try contradiction
    simp [os_holeSubstSymB, SymHole.read?, SymState.substSymB_getLocal?, hx, LocalSlot.substSymB, hex hr]
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
    simp [os_holeSubstSymB, SymHole.read?, SymState.substSymB_getAnon?, hu, hex hr]

private theorem os_symValCtx_extract?_substSymB_rev_full (σ_new σ_old : SymId) :
    ∀ (C' : SymValCtx) (v w' : SymVal),
      C'.extract? (v.substSymB σ_new σ_old) = some w' →
      ∃ (C : SymValCtx) (w : SymVal),
        C.extract? v = some w ∧ C' = C.substSymB σ_new σ_old ∧ w' = w.substSymB σ_new σ_old := by
  have hmatch : ∀ {pre' post' : List SymVal} {fs : List SymVal} {mid' : SymVal},
      fs.map (SymVal.substSymB σ_new σ_old) = pre' ++ mid' :: post' →
      ∃ pre mid post, fs = pre ++ mid :: post ∧ pre' = pre.map (SymVal.substSymB σ_new σ_old) ∧
        mid' = mid.substSymB σ_new σ_old ∧ post' = post.map (SymVal.substSymB σ_new σ_old) := by
    intro pre' post' fs mid' hm
    have hlen : fs.length = pre'.length + 1 + post'.length := by have hc := congrArg List.length hm; simp at hc; omega
    obtain ⟨pre, mid, post, rfl, hpre, _⟩ := ovs_list_split_append hlen
    simp only [List.map_append, List.map_cons] at hm
    obtain ⟨hp, hmid, hpo⟩ := append_cons_inj_of_length_eq (by simp [hpre]) hm
    exact ⟨pre, mid, post, rfl, hp.symm, hmid.symm, hpo.symm⟩
  intro C'; induction C' with
  | hole => intro v w' h; simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; exact ⟨.hole, v, rfl, rfl, h.symm⟩
  | box C' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, SymValCtx.extract?] at h <;> try contradiction
    obtain ⟨C, w, hex, rfl, rfl⟩ := ih _ w' h; exact ⟨.box C, w, hex, rfl, rfl⟩
  | borrowMut ℓ' C' ih =>
    intro v w' h
    cases v with
    | borrowMut ℓ inner =>
      simp only [SymVal.substSymB, SymValCtx.extract?] at h
      split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        obtain ⟨C, w, hex, rfl, rfl⟩ := ih inner w' h
        exact ⟨.borrowMut ℓ' C, w, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
      · cases h
    | _ => simp [SymVal.substSymB, SymValCtx.extract?] at h
  | loanShr ℓ' C' ih =>
    intro v w' h
    cases v with
    | loanShr ℓ snap =>
      simp only [SymVal.substSymB, SymValCtx.extract?] at h
      split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        obtain ⟨C, w, hex, rfl, rfl⟩ := ih snap w' h
        exact ⟨.loanShr ℓ' C, w, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
      · cases h
    | _ => simp [SymVal.substSymB, SymValCtx.extract?] at h
  | tuple pre' C' post' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid', hm, hex'⟩; obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := hmatch hm
    obtain ⟨C, w, hex, rfl, rfl⟩ := ih mid w' hex'; exact ⟨.tuple pre C post, w, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
  | variant tyId vid disc pre' C' post' ih =>
    intro v w' h
    cases v with
    | variant tyId₀ vid₀ disc₀ fs =>
      simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?] at h
      split at h
      · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
        simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid', hm, hex'⟩
        obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := hmatch hm
        obtain ⟨C, w, hex, rfl, rfl⟩ := ih mid w' hex'
        exact ⟨.variant tyId vid disc pre C post, w, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
      · cases h
    | _ => simp [SymVal.substSymB, SymValCtx.extract?] at h
  | array et' pre' C' post' ih =>
    intro v w' h
    cases v with
    | array et₀ fs =>
      simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?] at h
      split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid', hm, hex'⟩
        obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := hmatch hm
        obtain ⟨C, w, hex, rfl, rfl⟩ := ih mid w' hex'
        exact ⟨.array et' pre C post, w, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
      · cases h
    | _ => simp [SymVal.substSymB, SymValCtx.extract?] at h
  | slice et' pre' C' post' ih =>
    intro v w' h
    cases v with
    | slice et₀ fs =>
      simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?] at h
      split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid', hm, hex'⟩
        obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := hmatch hm
        obtain ⟨C, w, hex, rfl, rfl⟩ := ih mid w' hex'
        exact ⟨.slice et' pre C post, w, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
      · cases h
    | _ => simp [SymVal.substSymB, SymValCtx.extract?] at h

private theorem os_hole_read?_substSymB_rev {Ω : SymState} {σ_new σ_old : SymId}
    {h' : SymHole} {w' : SymVal} (hr' : h'.read? (Ω.substSymB σ_new σ_old) = some w') :
    ∃ (h : SymHole) (w : SymVal), h.read? Ω = some w ∧
      h' = os_holeSubstSymB σ_new σ_old h ∧ w' = w.substSymB σ_new σ_old := by
  cases h' with
  | localHole x C' =>
    simp only [SymHole.read?, SymState.substSymB_getLocal?] at hr'
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr' <;> try contradiction
    rename_i s; cases s with
    | dead _ => cases hr'
    | live v =>
      obtain ⟨C, w, hex, rfl, rfl⟩ := os_symValCtx_extract?_substSymB_rev_full σ_new σ_old C' v w' hr'
      exact ⟨.localHole x C, w, by simp [SymHole.read?, hx, hex], rfl, rfl⟩
  | anonHole u C' =>
    simp only [SymHole.read?, SymState.substSymB_getAnon?] at hr'
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr' <;> try contradiction
    rename_i v; obtain ⟨C, w, hex, rfl, rfl⟩ := os_symValCtx_extract?_substSymB_rev_full σ_new σ_old C' v w' hr'
    exact ⟨.anonHole u C, w, by simp [SymHole.read?, hu, hex], rfl, rfl⟩

private theorem os_boxDerefPtrPlacesInVal_substSymB (σ_new σ_old : SymId) :
    ∀ v : SymVal, boxDerefPtrPlacesInVal (v.substSymB σ_new σ_old) = boxDerefPtrPlacesInVal v := by
  intro v; induction v using SymVal.ind with
  | boxDerefPtr _ _ => simp [SymVal.substSymB]
  | symB _ _ => simp only [SymVal.substSymB]; split <;> simp [boxDerefPtrPlacesInVal]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    simpa [SymVal.substSymB, boxDerefPtrPlacesInVal] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substSymB, os_map_attach_substSymB, boxDerefPtrPlacesInVal]
    have hflat : ∀ gs : List SymVal, (gs.attach.flatMap fun x => boxDerefPtrPlacesInVal x.val) = gs.flatMap boxDerefPtrPlacesInVal := by
      intro gs; induction gs with | nil => rfl | cons g gs ihg => simp [List.attach_cons, List.flatMap_map, ihg]
    rw [hflat, hflat, List.flatMap_map]; clear hflat
    induction fs with | nil => rfl | cons x xs ih_xs => simp only [List.flatMap_cons, ih x (.head _), ih_xs (fun y hy => ih y (.tail _ hy))]
  | _ => simp [SymVal.substSymB, boxDerefPtrPlacesInVal]

private theorem os_ctx_substSymB_comp (σ_new σ_old : SymId) (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).substSymB σ_new σ_old = (C₁.substSymB σ_new σ_old).comp (C₂.substSymB σ_new σ_old) := by
  induction C₁ with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymValCtx.comp, SymValCtx.substSymB, ih]

private theorem os_holeSubstSymB_comp (σ_new σ_old : SymId) (h : SymHole) (C : SymValCtx) :
    os_holeSubstSymB σ_new σ_old (h.comp C) = (os_holeSubstSymB σ_new σ_old h).comp (C.substSymB σ_new σ_old) := by
  cases h <;> simp [os_holeSubstSymB, SymHole.comp, os_ctx_substSymB_comp]

private theorem os_resolvePlace_substSymB {Ω : SymState} (σ_new σ_old : SymId) :
    ∀ {p : SymPlace} {h : SymHole}, ResolvePlace Ω p h →
      ResolvePlace (Ω.substSymB σ_new σ_old) p (os_holeSubstSymB σ_new σ_old h)
  | _, _, .loc (v := v) hx => .loc (v := v.substSymB σ_new σ_old) (by simp [SymState.substSymB_getLocal?, hx, LocalSlot.substSymB])
  | _, _, .fieldTuple (pre := pre) (post := post) (f := f) hp hread hfid => by
    have hr' := os_hole_read?_substSymB Ω σ_new σ_old _ (.tuple (pre ++ f :: post)) hread
    simp only [SymVal.substSymB, os_map_attach_substSymB, List.map_append, List.map_cons] at hr'
    rw [os_holeSubstSymB_comp]; exact .fieldTuple (os_resolvePlace_substSymB σ_new σ_old hp) hr' (by simp [hfid])
  | _, _, .fieldVariant (tyId := tyId) (vid := vid) (disc := disc) (pre := pre) (post := post) (f := f) hp hread hfid => by
    have hr' := os_hole_read?_substSymB Ω σ_new σ_old _ (.variant tyId vid disc (pre ++ f :: post)) hread
    simp only [SymVal.substSymB, os_map_attach_substSymB, List.map_append, List.map_cons] at hr'
    rw [os_holeSubstSymB_comp]; exact .fieldVariant (os_resolvePlace_substSymB σ_new σ_old hp) hr' (by simp [hfid])
  | _, _, .indexArray (elemTy := elemTy) (pre := pre) (post := post) (e := e) hp hread hidx => by
    have hr' := os_hole_read?_substSymB Ω σ_new σ_old _ (.array elemTy (pre ++ e :: post)) hread
    simp only [SymVal.substSymB, os_map_attach_substSymB, List.map_append, List.map_cons] at hr'
    rw [os_holeSubstSymB_comp]; exact .indexArray (os_resolvePlace_substSymB σ_new σ_old hp) hr' (by simpa using hidx)
  | _, _, .indexSlice (elemTy := elemTy) (pre := pre) (post := post) (e := e) hp hread hidx => by
    have hr' := os_hole_read?_substSymB Ω σ_new σ_old _ (.slice elemTy (pre ++ e :: post)) hread
    simp only [SymVal.substSymB, os_map_attach_substSymB, List.map_append, List.map_cons] at hr'
    rw [os_holeSubstSymB_comp]; exact .indexSlice (os_resolvePlace_substSymB σ_new σ_old hp) hr' (by simpa using hidx)
  | _, _, .derefMut (ℓ := ℓ) (inner := inner) hp hread => by
    have hr' := os_hole_read?_substSymB Ω σ_new σ_old _ (.borrowMut ℓ inner) hread; simp only [SymVal.substSymB] at hr'
    rw [os_holeSubstSymB_comp]; exact .derefMut (os_resolvePlace_substSymB σ_new σ_old hp) hr'
  | _, _, .derefBox (inner := inner) hp hread => by
    have hr' := os_hole_read?_substSymB Ω σ_new σ_old _ (.box inner) hread; simp only [SymVal.substSymB] at hr'
    rw [os_holeSubstSymB_comp]; exact .derefBox (os_resolvePlace_substSymB σ_new σ_old hp) hr'
  | _, _, .derefBoxPtr (boxPlace := bp) (innerTy := innerTy) (inner := inner) hp hread hbox hreadBox => by
    have hr1 := os_hole_read?_substSymB Ω σ_new σ_old _ (.boxDerefPtr bp innerTy) hread
    have hr2 := os_hole_read?_substSymB Ω σ_new σ_old _ (.box inner) hreadBox
    simp only [SymVal.substSymB] at hr1 hr2; rw [os_holeSubstSymB_comp]
    exact .derefBoxPtr (os_resolvePlace_substSymB σ_new σ_old hp) hr1 (os_resolvePlace_substSymB σ_new σ_old hbox) hr2

private theorem os_holeLLBCVal?_substSymB (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (σ_new σ_old : SymId) (h : SymHole) :
    holeLLBCVal? llbcLoc llbcAnon (os_holeSubstSymB σ_new σ_old h) = holeLLBCVal? llbcLoc llbcAnon h := by
  have hctx : ∀ (C : SymValCtx) (v : LLBCVal), symValCtxLLBC? (C.substSymB σ_new σ_old) v = symValCtxLLBC? C v := fun C => by
    induction C with
    | hole => intro _; rfl
    | tuple pre _ _ ih => intro v; cases v with | tuple vs => simp only [SymValCtx.substSymB, symValCtxLLBC?, List.length_map]; cases vs[pre.length]? <;> simp [ih] | _ => rfl
    | variant _ _ _ pre _ _ ih =>
      intro v; cases v with
      | variant _ vs =>
        simp only [SymValCtx.substSymB, symValCtxLLBC?, List.length_map]
        split
        · cases vs[pre.length]? <;> simp [ih]
        · rfl
      | _ => rfl
    | array _ pre _ _ ih => intro v; cases v with | array vs => simp only [SymValCtx.substSymB, symValCtxLLBC?, List.length_map]; cases vs[pre.length]? <;> simp [ih] | _ => rfl
    | slice _ pre _ _ ih => intro v; cases v with | slice vs => simp only [SymValCtx.substSymB, symValCtxLLBC?, List.length_map]; cases vs[pre.length]? <;> simp [ih] | _ => rfl
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => intro v; cases v <;> (simp only [SymValCtx.substSymB, symValCtxLLBC?]; try exact ih _)
  cases h <;> exact hctx _ _

private theorem os_perm_flatMap_substSymB {α β : Type} {xs ys : List α} (f : α → List β) (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons]; exact ih.append_left _
  | swap _ _ _ => simp [List.flatMap_cons, ← List.append_assoc]; exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem BoxDerefPtrCoherence_substSymB (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (σ_new σ_old : SymId) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon (Ω.substSymB σ_new σ_old) := by
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old)
  have hperm_all : (Ω.substSymB σ_new σ_old).allBoxDerefPtrPlaces.Perm Ω.allBoxDerefPtrPlaces := by
    unfold SymState.allBoxDerefPtrPlaces; refine List.Perm.append ?_ ?_
    · refine (os_perm_flatMap_substSymB _ hperm_loc).trans ?_; rw [List.flatMap_map]; apply List.Perm.of_eq; congr 1; funext ⟨_, s⟩; cases s with | dead _ => rfl | live _ => exact os_boxDerefPtrPlacesInVal_substSymB σ_new σ_old _
    · refine (os_perm_flatMap_substSymB _ hperm_an).trans ?_; rw [List.flatMap_map]; apply List.Perm.of_eq; congr 1; funext ⟨_, v⟩; exact os_boxDerefPtrPlacesInVal_substSymB σ_new σ_old v
  unfold BoxDerefPtrCoherence; iintro ⟨%halive, #Hlist⟩; isplitr
  · ipureintro; intro bp hmem; obtain ⟨hb, inner, hres, hread⟩ := halive bp (hperm_all.subset hmem)
    have hread' := os_hole_read?_substSymB Ω σ_new σ_old hb (.box inner) hread; simp only [SymVal.substSymB] at hread'
    exact ⟨os_holeSubstSymB σ_new σ_old hb, inner.substSymB σ_new σ_old, os_resolvePlace_substSymB σ_new σ_old hres, hread'⟩
  · iapply (BigSepL.bigSepL_perm hperm_all.symm).mp; iapply (BigSepL.bigSepL_mono ?_) $$ Hlist; intro _ bp _; unfold BoxDerefPtrTargetCoh
    iintro ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
    have hread' := os_hole_read?_substSymB Ω σ_new σ_old hb (.box inner) hread; simp only [SymVal.substSymB] at hread'
    iexists os_holeSubstSymB σ_new σ_old hb, inner.substSymB σ_new σ_old, p_heap, inner_v; isplitr
    · ipureintro; refine ⟨os_resolvePlace_substSymB σ_new σ_old hres, hread', by rw [os_holeLLBCVal?_substSymB]; exact hll_hb, fun h_src it hread_src => ?_⟩
      obtain ⟨h₀, w₀, hr₀, rfl, hw₀⟩ := os_hole_read?_substSymB_rev hread_src; cases w₀ <;> simp only [SymVal.substSymB] at hw₀ <;> try contradiction
      cases hw₀; rw [os_holeLLBCVal?_substSymB]; exact hraw h₀ it hr₀
    · cases hb with | localHole _ _ => dsimp only [boxTargetBak, os_holeSubstSymB]; iexact Hbak | anonHole u _ => dsimp only [boxTargetBak, os_holeSubstSymB, SymState.substSymB_getAnon?]; icases Hbak with %ha; ipureintro; cases hu : Ω.getAnon? u <;> simp_all

private theorem os_val_substSymB_containsBorrowMut_rev (σ_new σ_old ℓ : SymId) :
    ∀ v : SymVal, (v.substSymB σ_new σ_old).containsBorrowMut ℓ = true → v.containsBorrowMut ℓ = true := by
  intro v; induction v using SymVal.ind with
  | borrowMut ℓ₀ _ ih =>
    intro h; simp only [SymVal.substSymB, SymVal.containsBorrowMut, Bool.or_eq_true] at h ⊢
    exact h.imp id ih
  | box _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.substSymB, SymVal.containsBorrowMut] using ih (by simpa [SymVal.substSymB, SymVal.containsBorrowMut] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsBorrowMut,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩
    simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hc⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.substSymB, SymVal.containsBorrowMut] at h

theorem os_extRootLoanMapInj_substSymB {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hinj : ExtRootLoanMapInj ext Ω sglob L) (σ_new σ_old : SymId) :
    ExtRootLoanMapInj ext (Ω.substSymB σ_new σ_old) sglob L := by
  have hsymShr : ∀ ℓ, SymHoleHostedLoanShr (Ω.substSymB σ_new σ_old) ℓ → SymHoleHostedLoanShr Ω ℓ := fun _ ⟨_, _, hr'⟩ => by
    obtain ⟨h, v, hr, _, hw⟩ := os_hole_read?_substSymB_rev hr'; cases v <;> simp only [SymVal.substSymB] at hw <;> try contradiction
    rename_i ℓ₀ sn₀; injection hw with hℓ _; subst hℓ; exact ⟨h, sn₀, hr⟩
  have hsymMut : ∀ ℓ, SymHoleHostedLoanMut (Ω.substSymB σ_new σ_old) ℓ → SymHoleHostedLoanMut Ω ℓ := fun _ ⟨_, _, hr'⟩ => by
    obtain ⟨h, v, hr, _, hw⟩ := os_hole_read?_substSymB_rev hr'; cases v <;> simp only [SymVal.substSymB] at hw <;> try contradiction
    rename_i ℓ₀ ty₀; injection hw with hℓ _; subst hℓ; exact ⟨h, ty₀, hr⟩
  have hextMut : ∀ ℓ, ExtMutInState ext (Ω.substSymB σ_new σ_old) ℓ → ExtMutInState ext Ω ℓ := fun ℓ ⟨hm, hcb⟩ => ⟨hm, by
    rcases hcb with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | ⟨A', hA', hAc⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hs, os_val_substSymB_containsBorrowMut_rev σ_new σ_old ℓ v hc⟩
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, os_val_substSymB_containsBorrowMut_rev σ_new σ_old ℓ v hc⟩)
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.containsBorrowMut, RegionAbs.substSymB, List.mem_map, List.any_eq_true] at hAc; rcases hAc with ⟨e', ⟨e, he, rfl⟩, hce⟩
      refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
      cases e with
      | borrowMut _ v => simp only [AbsProjEntry.substSymB, AbsProjEntry.containsBorrowMut, Bool.or_eq_true] at hce ⊢; exact hce.imp id (os_val_substSymB_containsBorrowMut_rev σ_new σ_old ℓ v)
      | loanShr _ sn => simp only [AbsProjEntry.substSymB, AbsProjEntry.containsBorrowMut] at hce ⊢; exact os_val_substSymB_containsBorrowMut_rev σ_new σ_old ℓ sn hce
      | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsBorrowMut] at hce⟩
  have habsShr : ∀ ℓ, AbsHostedLoanShr (Ω.substSymB σ_new σ_old) ℓ → AbsHostedLoanShr Ω ℓ := fun _ ⟨_, hA', _, hs'⟩ => by
    simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.substSymB, List.mem_map] at hs'; rcases hs' with ⟨e, he, heq⟩
    cases e with | loanShr _ sn₀ => simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at heq; exact ⟨A, hA, sn₀, heq.1 ▸ he⟩ | _ => simp [AbsProjEntry.substSymB] at heq
  exact hinj.mono (fun _ _ _ h => h)
    (fun ℓ hr => hr.elim (fun h => Or.inl (hsymShr ℓ h)) (fun h => h.elim (Or.inr ∘ Or.inl) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl (hsymMut ℓ h)))) (fun h => Or.inr (Or.inr (Or.inr (hextMut ℓ h)))))))
    (fun ℓ hns => hns.elim (fun h => Or.inl (hsymShr ℓ h)) (fun h => h.elim (fun h => Or.inr (Or.inl (hsymMut ℓ h))) (fun h => Or.inr (Or.inr (hextMut ℓ h)))))
    hsymShr habsShr

private theorem os_fAbsFreeCoherent_substSymB {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt} (σ_new σ_old : SymId)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    CallShrWandsBag.fAbsFreeCoherent (Ω.substSymB σ_new σ_old) F_abs F_abs_free bag := by
  obtain ⟨hpk, ⟨hndr, hrrel⟩, hloop, hwl⟩ := hf
  have hcl_sb : ∀ (v : SymVal) (ℓ : LLBC.Loan), (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := fun v ℓ => by
    induction v using SymVal.ind with
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [SymVal.substSymB, SymVal.containsLoan]
    | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [SymVal.substSymB, SymVal.containsLoan, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      apply Bool.eq_iff_iff.mpr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, ih f hf ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, ih f hf ▸ hc⟩⟩
    | _ => simp [SymVal.substSymB, SymVal.containsLoan]
  have hwl' : CallShrWandsBag.WandListWf (Ω.substSymB σ_new σ_old) bag.wands bag.relays := by
    have hmap_shr : ∀ {A : RegionAbs} {ℓ : LLBC.Loan} {sn : SymVal},
        A ∈ Ω.abs → .loanShr ℓ sn ∈ A.entries →
        ∃ A' ∈ (Ω.substSymB σ_new σ_old).abs, A'.id = A.id ∧ ∃ sn', .loanShr ℓ sn' ∈ A'.entries :=
      fun {_ ℓ sn} hA hsn => ⟨_, List.mem_map_of_mem hA, rfl, sn.substSymB σ_new σ_old,
        List.mem_map.mpr ⟨.loanShr ℓ sn, hsn, rfl⟩⟩
    have haux : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
        CallShrWandsBag.WandListWf Ω ws bag.relays →
        CallShrWandsBag.WandListWf (Ω.substSymB σ_new σ_old) ws bag.relays := by
      intro ws; induction ws with | nil => intro _; trivial | cons w ws ih =>
        intro hw
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun p hp hqc => ?_,
          hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, fun p hp hnc => ?_, ih hw.2.2.2.2.2.2.2.2⟩
        · obtain ⟨hor, haid⟩ := hw.2.2.2.2.1 p hp hqc
          exact ⟨hor.elim (fun ⟨A, hA, hid, sn, hsn⟩ =>
            let ⟨A', hA', hid', sn', hsn'⟩ := hmap_shr hA hsn
            Or.inl ⟨A', hA', hid'.trans hid, sn', hsn'⟩) Or.inr, haid⟩
        · exact (hw.2.2.2.2.2.2.2.1 p hp hnc).elim
            (fun ⟨A, hA, hid, sn, hsn⟩ =>
              let ⟨A', hA', hid', sn', hsn'⟩ := hmap_shr hA hsn
              Or.inl ⟨A', hA', hid'.trans hid, sn', hsn'⟩) Or.inr
    exact haux bag.wands hwl
  refine ⟨fun w hw p hp hnc => let ⟨A, hA, hid, ty, he⟩ := hpk w hw p hp hnc; ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid, ty, by dsimp only [RegionAbs.substSymB]; rw [List.getElem?_map, he]; rfl⟩,
    ⟨hndr, fun r hr => let ⟨hnc, hsm⟩ := hrrel r hr; ⟨fun hc => hnc (by
      rcases hc with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | hst | ⟨A', hA', hc⟩
      · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hs, by rwa [← hcl_sb v r.ℓ_root]⟩
      · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, by rwa [← hcl_sb v r.ℓ_root]⟩)
      · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.substSymB_getStaticLoan?] using hst)))
      · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.containsLoan, RegionAbs.substSymB, List.mem_map, List.any_eq_true] at hc; rcases hc with ⟨e', ⟨e, he, rfl⟩, hce⟩
        refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)); cases e with
        | loanMut _ _ | borrowShr _ _ => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoan] using hce
        | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoan, hcl_sb v] using hce
        | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoan] at hce), hsm⟩⟩,
    fun A' hA' => by
      simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; obtain ⟨hnp, hl1, hl2, hAloop⟩ := hloop A hA
      refine ⟨hnp, by simpa [RegionAbs.substSymB] using hl1, by simpa [RegionAbs.substSymB] using hl2, fun idx e' he' => ?_⟩
      dsimp only [RegionAbs.substSymB] at he'
      rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at he'
      rcases he' with ⟨e, he, rfl⟩
      have h0 := hAloop idx e (Option.mem_def.mpr he)
      dsimp only [AbsProjEntry.substSymB, RegionAbs.substSymB] at h0 ⊢
      cases e <;> exact h0,
    hwl'⟩

private theorem os_containsSym_list_false_sb {σ : SymId} {xs : List SymVal}
    (h : (xs.attach.any fun ⟨f, _⟩ => f.containsSym σ) = false) : ∀ f ∈ xs, f.containsSym σ = false := fun f hf =>
  Bool.eq_false_iff.mpr fun ht => by rw [List.any_eq_false] at h; exact absurd ht (by simpa using h ⟨f, hf⟩ (List.mem_attach _ _))

private def os_readTargetSubstSymB (σ_new σ_old : SymId) : SymReadTarget → SymReadTarget
  | .symHole (.localHole x C) => .symHole (.localHole x (C.substSymB σ_new σ_old))
  | .symHole (.anonHole u C) => .symHole (.anonHole u (C.substSymB σ_new σ_old))
  | .absHole aid idx C => .absHole aid idx (C.substSymB σ_new σ_old)
  | t => t

mutual
  private theorem os_findLoanShrInVal?_substSymB (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (v : SymVal) :
      findLoanShrInVal? ℓ (v.substSymB σ_new σ_old) = (findLoanShrInVal? ℓ v).map (SymValCtx.substSymB σ_new σ_old) := by
    rw [findLoanShrInVal?.eq_def, SymVal.substSymB.eq_def]
    cases v with
    | loanShr ℓ' snap =>
      rw [findLoanShrInVal?.eq_def]; dsimp only
      by_cases h : (ℓ' == ℓ) = true
      · simp [h, SymValCtx.substSymB]
      · simp [Bool.eq_false_iff.mpr h, os_findLoanShrInVal?_substSymB σ_new σ_old ℓ snap, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | borrowMut _ inner | box inner =>
      rw [findLoanShrInVal?.eq_def]
      simp [os_findLoanShrInVal?_substSymB σ_new σ_old ℓ inner, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      rw [findLoanShrInVal?.eq_def]
      simp [os_findLoanShrInList?_substSymB σ_new σ_old ℓ fs, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | symB _ _ => rw [findLoanShrInVal?.eq_def]; rfl
    | _ => rw [findLoanShrInVal?.eq_def]; rfl
  termination_by sizeOf v

  private theorem os_findLoanShrInList?_substSymB (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (xs : List SymVal) :
      findLoanShrInList? ℓ (xs.map (SymVal.substSymB σ_new σ_old)) =
        (findLoanShrInList? ℓ xs).map fun (pre, C, post) =>
          (pre.map (SymVal.substSymB σ_new σ_old), C.substSymB σ_new σ_old, post.map (SymVal.substSymB σ_new σ_old)) := by
    rw [findLoanShrInList?.eq_def]
    cases xs with
    | nil => rw [findLoanShrInList?.eq_def]; rfl
    | cons x rest =>
      rw [findLoanShrInList?.eq_def]; simp only [List.map_cons, os_findLoanShrInVal?_substSymB σ_new σ_old ℓ x]
      cases findLoanShrInVal? ℓ x with
      | some _ => rfl
      | none => simp [os_findLoanShrInList?_substSymB σ_new σ_old ℓ rest, Option.map_map, Function.comp_def]
  termination_by sizeOf xs
end

private theorem os_findLoanShr?_substSymB (σ_new σ_old : SymId) (Ω : SymState) (ℓ : LLBC.Loan) :
    findLoanShr? (Ω.substSymB σ_new σ_old) ℓ = (findLoanShr? Ω ℓ).map (os_readTargetSubstSymB σ_new σ_old) := by
  have hfm : ∀ {α α' β β' : Type _} (xs : List α) (g : α → α') (f₁ : α → Option β) (f₂ : α' → Option β') (h : β → β'),
      (∀ x ∈ xs, f₂ (g x) = (f₁ x).map h) → (xs.map g).findSome? f₂ = (xs.findSome? f₁).map h := fun xs g f₁ f₂ h hfg => by
    induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.findSome?_cons]; rw [hfg x (.head _)]; cases f₁ x with | some _ => rfl | none => exact ih fun y hy => hfg y (.tail _ hy)
  have hmatch : ∀ {o₁ o₂ r₁ r₂ : Option SymReadTarget}, o₂ = o₁.map (os_readTargetSubstSymB σ_new σ_old) → r₂ = r₁.map (os_readTargetSubstSymB σ_new σ_old) →
      (match o₂ with | some t => some t | none => r₂) = (match o₁ with | some t => some t | none => r₁).map (os_readTargetSubstSymB σ_new σ_old) :=
    fun {o₁ _ _ _} ho hr => by subst ho hr; cases o₁ <;> rfl
  unfold findLoanShr?; refine hmatch ?_ (hmatch ?_ (hmatch ?_ ?_))
  · rw [show (Ω.substSymB σ_new σ_old).locals = Ω.locals.map (fun _ s => s.substSymB σ_new σ_old) from rfl, oss_extTreeMap_map_toList_eq Ω.locals (LocalSlot.substSymB σ_new σ_old)]
    apply hfm; intro ⟨x, _⟩ _; simp only [SymState.substSymB_getLocal?]
    cases Ω.getLocal? x with
    | none => rfl
    | some s => cases s with | dead _ => rfl | live _ => simp [LocalSlot.substSymB, os_findLoanShrInVal?_substSymB, Option.map_map, Function.comp_def, os_readTargetSubstSymB]
  · rw [show (Ω.substSymB σ_new σ_old).anons = Ω.anons.map (fun _ v => v.substSymB σ_new σ_old) from rfl, oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substSymB σ_new σ_old)]
    apply hfm; intro ⟨u, _⟩ _; simp only [SymState.substSymB_getAnon?]
    cases Ω.getAnon? u with
    | none => rfl
    | some _ => simp [os_findLoanShrInVal?_substSymB, Option.map_map, Function.comp_def, os_readTargetSubstSymB]
  · rw [show (Ω.substSymB σ_new σ_old).abs = Ω.abs.map (RegionAbs.substSymB σ_new σ_old) from rfl]; apply hfm; intro A _
    have hid : (A.substSymB σ_new σ_old).id = A.id := rfl
    rw [hid, SymState.findAbs?_substSymB]; cases Ω.findAbs? A.id with
    | none => rfl
    | some A' =>
      dsimp only [RegionAbs.substSymB, Option.map_some]; generalize A'.entries = es; generalize (0 : Nat) = idx
      induction es generalizing idx with
      | nil => rfl
      | cons e _ ih =>
        cases e with
        | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact ih (idx + 1)
        | borrowMut ℓ₀ v₀ =>
          rw [List.map_cons]
          conv => lhs; arg 2; whnf
          conv => rhs; arg 2; arg 2; whnf
          dsimp only [AbsProjEntry.substSymB, AbsProjEntry.val?, Option.bind]
          have h_eq := os_findLoanShrInVal?_substSymB σ_new σ_old ℓ (.borrowMut ℓ₀ v₀)
          rw [SymVal.substSymB.eq_def] at h_eq; rw [h_eq]
          cases findLoanShrInVal? ℓ (.borrowMut ℓ₀ v₀) with | none => exact ih (idx + 1) | some _ => rfl
        | loanShr ℓ₀ v₀ =>
          rw [List.map_cons]
          conv => lhs; arg 2; whnf
          conv => rhs; arg 2; arg 2; whnf
          dsimp only [AbsProjEntry.substSymB, AbsProjEntry.val?, Option.bind]
          have h_eq := os_findLoanShrInVal?_substSymB σ_new σ_old ℓ (.loanShr ℓ₀ v₀)
          rw [SymVal.substSymB.eq_def] at h_eq; rw [h_eq]
          cases findLoanShrInVal? ℓ (.loanShr ℓ₀ v₀) with | none => exact ih (idx + 1) | some _ => rfl
  · simp [SymState.substSymB_getStaticLoan?, Option.map_map, Function.comp_def, os_readTargetSubstSymB]

private theorem os_readTarget_read?_substSymB (σ_new σ_old : SymId) (Ω : SymState)
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) :
    (os_readTargetSubstSymB σ_new σ_old t).isHoleTarget = true ∧
      (os_readTargetSubstSymB σ_new σ_old t).read? (Ω.substSymB σ_new σ_old) = some (.loanShr ℓ (snap.substSymB σ_new σ_old)) := by
  have hex_step : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
      (C.substSymB σ_new σ_old).extract? (root.substSymB σ_new σ_old) = some (.loanShr ℓ (snap.substSymB σ_new σ_old)) := fun hc => by
    rw [SymValCtx.extract?_eq_some_iff.mp hc, SymValCtx.substSymB_plug, SymValCtx.extract?_plug, SymVal.substSymB.eq_def]
  cases t with
  | symHole sh => cases sh with
    | localHole x _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s with
      | dead _ => cases hr
      | live _ => exact ⟨rfl, by simp [os_readTargetSubstSymB, SymReadTarget.read?, SymHole.read?, SymState.substSymB_getLocal?, hx, LocalSlot.substSymB, hex_step hr]⟩
    | anonHole u _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact ⟨rfl, by simp [os_readTargetSubstSymB, SymReadTarget.read?, SymHole.read?, SymState.substSymB_getAnon?, hu, hex_step hr]⟩
  | absHole aid idx _ =>
    simp only [SymReadTarget.read?] at hr; cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hev : (e.substSymB σ_new σ_old).val? = some (v.substSymB σ_new σ_old) := by
      cases e with | borrowMut _ _ | loanShr _ _ => simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv; rw [SymVal.substSymB.eq_def]; rfl | _ => simp [AbsProjEntry.val?] at hv
    exact ⟨rfl, by simp [os_readTargetSubstSymB, SymReadTarget.read?, SymState.findAbs?_substSymB, hfa, RegionAbs.substSymB, he, hev, hex_step hex]⟩
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem os_readTarget_read?_symFresh {Ω : SymState} {σ_new : SymId}
    (hfresh : Ω.SymFresh σ_new) {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) : snap.containsSym σ_new = false := by
  have hex_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
      root.containsSym σ_new = false → snap.containsSym σ_new = false := fun hc hroot => by
    have hp := SymValCtx.extract?_eq_some_iff.mp hc; subst hp; clear hc
    induction ‹SymValCtx› with
    | hole => simpa [SymValCtx.plug, SymVal.containsSym] using hroot
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih (by simpa [SymValCtx.plug, SymVal.containsSym] using hroot)
    | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
      simp only [SymValCtx.plug] at hroot; rw [SymVal.containsSym] at hroot; exact ih (os_containsSym_list_false_sb hroot (C.plug (.loanShr ℓ snap)) (by simp))
  cases t with
  | symHole sh => cases sh with
    | localHole x _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s with
      | dead _ => cases hr
      | live _ => exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, _, hx, hc⟩))
    | anonHole u _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, _, hu, hc⟩)))
  | absHole aid idx _ =>
    simp only [SymReadTarget.read?] at hr; cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    refine hex_sub hex (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)))
    cases e with | borrowMut _ _ | loanShr _ _ => simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hc | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem os_readTarget_read?_symBTy_mem {Ω : SymState} {σ : SymId} {τ₀ : SymTy}
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) (hsb : symValContainsSymBTy σ τ₀ snap) :
    SymStateHasSymBTy Ω σ τ₀ := by
  have hplug_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) → symValContainsSymBTy σ τ₀ root := fun hc => by
    have hp := SymValCtx.extract?_eq_some_iff.mp hc; subst hp; clear hc
    have h0 : symValContainsSymBTy σ τ₀ (.loanShr ℓ snap) := .loanShr hsb
    induction ‹SymValCtx› with
    | hole => exact h0 | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih | loanShr _ _ ih => exact .loanShr ih
    | tuple _ _ _ ih => exact .tuple (by simp) ih | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
    | array _ _ _ _ ih => exact .array (by simp) ih | slice _ _ _ _ ih => exact .slice (by simp) ih
  cases t with
  | symHole sh => cases sh with
    | localHole x _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s with
      | dead _ => cases hr
      | live _ => exact Or.inl ⟨x, _, hx, hplug_sub hr⟩
    | anonHole u _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, hplug_sub hr⟩)
  | absHole aid idx _ =>
    simp only [SymReadTarget.read?] at hr; cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hA := List.mem_of_find?_eq_some hfa; have he_m := List.mem_of_getElem? he
    cases e with
    | borrowMut ℓ₀ v₀ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      cases hplug_sub hex with | borrowMut h => exact Or.inr (Or.inr ⟨A, hA, _, he_m, Or.inl ⟨ℓ₀, v₀, rfl, h⟩⟩)
    | loanShr ℓ₀ s₀ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      cases hplug_sub hex with | loanShr h => exact Or.inr (Or.inr ⟨A, hA, _, he_m, Or.inr ⟨ℓ₀, s₀, rfl, h⟩⟩)
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem os_symStateContainsEnvSymBTy_of_hasSymBTy {Ω : SymState} {σ : SymId} {τ : SymTy}
    (h : SymStateHasSymBTy Ω σ τ) : SymStateContainsEnvSymBTy Ω σ τ := by
  rcases h with h1 | h2 | ⟨A, hA, e, he, (⟨ℓ, v, rfl, hv⟩ | ⟨ℓ, s, rfl, hs⟩)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ, v, he, hv⟩⟩)
  · exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ, s, he, hs⟩⟩)

mutual
  private theorem os_evalSymVal_substSymB_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ' (a' : ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
        Γ₁ σ_old τ' = some a' → Γ₂ σ_new τ' = some a')
      (hvals_arr : ∀ elemTy' len (a' : ctx.carrier (.array elemTy' len)),
        SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
        Γ₁ σ_old (.array elemTy' len) = some a' → Γ₂ σ_new (.array elemTy' len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ)
      (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        v.containsSym σ_new = false →
        (∀ τ₀, symValContainsSymBTy σ_old τ₀ v → SymStateContainsEnvSymBTy Ω σ_old τ₀) →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (v.substSymB σ_new σ_old) τ a
    | _, _, _, .bool b, _, _ => by rw [SymVal.substSymB.eq_def]; exact .bool b
    | _, _, _, .uint uty n u hu, _, _ => by rw [SymVal.substSymB.eq_def]; exact .uint uty n u hu
    | _, _, _, .sint ity n i hi, _, _ => by rw [SymVal.substSymB.eq_def]; exact .sint ity n i hi
    | _, _, _, .char c, _, _ => by rw [SymVal.substSymB.eq_def]; exact .char c
    | _, _, _, .fnDef hfp heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .boxDerefPtr heqTy heq
    | _, _, _, .sym (σ := σ) hget heqTy heq, hfr, _ => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; exact .sym (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symB (σ := σ) (τ' := τ') hget heqTy heq, hfr, hmem => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]
      by_cases ho : σ = σ_old
      · subst ho; simp only [beq_self_eq_true, ↓reduceIte]
        exact .symB (hvals_new τ' _ (hmem τ' .symB) hget) heqTy heq
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
        exact .symB (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symSliceAsArray (σ := σ) hget heqTy heq, hfr, _ => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; exact .symSliceAsArray (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symBSliceAsArray (σ := σ) (elemTy' := el) (len := len) hget heqTy heq, hfr, hmem => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]
      by_cases ho : σ = σ_old
      · subst ho; simp only [beq_self_eq_true, ↓reduceIte]
        exact .symBSliceAsArray (hvals_arr el len _ (hmem (.slice el) .symB) hget) heqTy heq
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
        exact .symBSliceAsArray (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .box hinner, hfr, hmem => by rw [SymVal.substSymB.eq_def]; exact .box (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hinner (by simpa [SymVal.containsSym] using hfr) fun τ₀ hs => hmem τ₀ (.box hs))
    | _, _, _, .borrowMut hinner, hfr, hmem => by rw [SymVal.substSymB.eq_def]; exact .borrowMut (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hinner (by simpa [SymVal.containsSym] using hfr) fun τ₀ hs => hmem τ₀ (.borrowMut hs))
    | _, _, _, .borrowShrLocal hfind ht hread hsnap, _, _ => by
      rw [SymVal.substSymB.eq_def]; obtain ⟨ht', hread'⟩ := os_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      exact .borrowShrLocal (by rw [os_findLoanShr?_substSymB, hfind]; rfl) ht' hread' (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hsnap (os_readTarget_read?_symFresh hfresh ht hread) fun τ₀ hs => os_symStateContainsEnvSymBTy_of_hasSymBTy (os_readTarget_read?_symBTy_mem ht hread hs))
    | _, _, _, .borrowRes hfind ht hread hsnap, _, _ => by
      rw [SymVal.substSymB.eq_def]; obtain ⟨ht', hread'⟩ := os_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      exact .borrowRes (by rw [os_findLoanShr?_substSymB, hfind]; rfl) ht' hread' (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hsnap (os_readTarget_read?_symFresh hfresh ht hread) fun τ₀ hs => os_symStateContainsEnvSymBTy_of_hasSymBTy (os_readTarget_read?_symBTy_mem ht hread hs))
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hstat hnotGlob hget heqTy heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .borrowShrDynStatic (by rw [SymState.substSymB_getStaticLoan?]; exact hstat) hnotGlob (by rw [hstat_vals]; exact hget) heqTy heq
    | _, _, _, .loanShr hsnap, hfr, hmem => by rw [SymVal.substSymB.eq_def]; exact .loanShr (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hsnap (by simpa [SymVal.containsSym] using hfr) fun τ₀ hs => hmem τ₀ (.loanShr hs))
    | _, _, _, .array heqTy hlen helems, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .array heqTy (by simp [hlen]) (os_evalSymValList_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.array he hs))
    | _, _, _, .slice heqTy helems, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .slice heqTy (os_evalSymValList_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.slice he hs))
    | _, _, _, .arrayAsSlice heqTy helems, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .arrayAsSlice heqTy (os_evalSymValList_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.array he hs))
    | _, _, _, .sliceAsArray heqTy hlen helems, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .sliceAsArray heqTy (by simp [hlen]) (os_evalSymValList_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.slice he hs))
    | _, _, _, .tuple htup heq ha, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .tuple (os_evalSymValTuple_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htup (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.tuple he hs)) heq ha
    | _, _, _, .pattern hbase heq, hfr, hmem => .pattern (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hbase hfr hmem) heq
    | _, _, _, .structAdt hfields htup hpack, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .structAdt hfields (os_evalSymValTuple_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htup (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.tuple he hs)) hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr, hmem => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]; exact .enumAdt hfields (os_evalSymValTuple_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htup (os_containsSym_list_false_sb hfr) fun e he τ₀ hs => hmem τ₀ (.variant he hs)) hpack

  private theorem os_evalSymValList_substSymB_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ' (a' : ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
        Γ₁ σ_old τ' = some a' → Γ₂ σ_new τ' = some a')
      (hvals_arr : ∀ elemTy' len (a' : ctx.carrier (.array elemTy' len)),
        SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
        Γ₁ σ_old (.array elemTy' len) = some a' → Γ₂ σ_new (.array elemTy' len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ)
      (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ₁ es elemTy as' → (∀ e ∈ es, e.containsSym σ_new = false) →
        (∀ e ∈ es, ∀ τ₀, symValContainsSymBTy σ_old τ₀ e → SymStateContainsEnvSymBTy Ω σ_old τ₀) →
        EvalSymValList krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (es.map (SymVal.substSymB σ_new σ_old)) elemTy as'
    | _, _, _, .nil elemTy, _, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hfr, hmem =>
      .cons (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals
          hhd (hfr _ (.head _)) (hmem _ (.head _)))
        (os_evalSymValList_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals
          htl (fun g hg => hfr g (.tail _ hg)) (fun g hg => hmem g (.tail _ hg)))

  private theorem os_evalSymValTuple_substSymB_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ' (a' : ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
        Γ₁ σ_old τ' = some a' → Γ₂ σ_new τ' = some a')
      (hvals_arr : ∀ elemTy' len (a' : ctx.carrier (.array elemTy' len)),
        SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
        Γ₁ σ_old (.array elemTy' len) = some a' → Γ₂ σ_new (.array elemTy' len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ)
      (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₁ vs τs tup → (∀ v ∈ vs, v.containsSym σ_new = false) →
        (∀ v ∈ vs, ∀ τ₀, symValContainsSymBTy σ_old τ₀ v → SymStateContainsEnvSymBTy Ω σ_old τ₀) →
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (vs.map (SymVal.substSymB σ_new σ_old)) τs tup
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .single ha, hfr, hmem =>
      .single (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals
        ha (hfr _ (.head _)) (hmem _ (.head _)))
    | _, _, _, .cons hhd htl, hfr, hmem =>
      .cons (os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals
          hhd (hfr _ (.head _)) (hmem _ (.head _)))
        (os_evalSymValTuple_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals
          htl (fun g hg => hfr g (.tail _ hg)) (fun g hg => hmem g (.tail _ hg)))
end

private theorem os_interpAbsShrDagEager_substSymB
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB' S γt shrReqs F_abs (Ω.substSymB σ_new σ_old) := by
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → s ≠ σ_new := fun A hA e he s hs heq =>
    hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (heq ▸ os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))))
  have hnot_sb : ∀ A ∈ Ω.abs, ∀ s τ R, AbsProjEntry.projBorrows s τ R ∈ A.entries → s ≠ σ_new := fun A hA s τ R he =>
    hfr_abs A hA (.projBorrows s τ R) he s (by simp [ovsAbsEntryContainsSymB])
  unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩; isplitr
  · ipureintro; refine ⟨by simpa [SymState.substSymB, List.flatMap_map, RegionAbs.substSymB] using hnd, fun B hB p hp => ?_, fun aid haid => ?_⟩
    · simp only [SymState.substSymB, List.mem_map] at hB; rcases hB with ⟨A, hA, rfl⟩; obtain ⟨snap, hsn⟩ := hmem A hA p hp; exact ⟨snap.substSymB σ_new σ_old, List.mem_map.mpr ⟨.loanShr p.1 snap, hsn, rfl⟩⟩
    · exact hfr aid fun ⟨A, hA, hid⟩ => haid ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid⟩
  · simp only [SymState.substSymB]; rw [BigSepL.bigSepL_map]
    suffices hmono : ∀ {k : Nat} {A : RegionAbs}, Ω.abs[k]? = some A →
        OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsShrEntryEager env L Γ Γ_symB' S γt (shrReqs (A.substSymB σ_new σ_old).id)
            (A.substSymB σ_new σ_old) (F_abs (A.substSymB σ_new σ_old).id) by
      iapply (BigSepL.bigSepL_mono hmono) $$ Hlist
    intro _ A hm
    have hA := List.mem_of_getElem? hm
    have hent : ∀ (e : AbsProjEntry), e ∈ A.entries → ∀ (f : AbsEntryFrac), InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF} InterpAbsEntryF env L Γ Γ_symB' S γt (e.substSymB σ_new σ_old) f := fun e he f => by
      cases e with
      | borrowShr _ _ | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ => unfold InterpAbsEntryF; dsimp only [AbsProjEntry.substSymB]; exact .rfl
      | borrowMut ℓ val =>
        dsimp only [AbsProjEntry.substSymB]; by_cases hig : ∃ t, val = .ignored t
        · obtain ⟨t, rfl⟩ := hig; rw [os_substSymB_eq_self σ_new σ_old (.ignored t) (by simp [SymVal.containsSymB])]; exact .rfl
        · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
          have hne_sub : ∀ t, val.substSymB σ_new σ_old ≠ .ignored t := fun t heq => by
            cases val <;> simp only [SymVal.substSymB] at heq <;> try contradiction
            exact hne_ig t (by cases heq; rfl)
          have hrw (val' : SymVal) (hne' : ∀ t, val' ≠ .ignored t) (ΓB'' : SymBValEnv) (ℓ' : LLBC.Loan) :
              InterpAbsEntryF env L Γ ΓB'' S γt (.borrowMut ℓ' val') f =
                match f with | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal), OwnValLoanFrac env L Γ ΓB'' S γt F_in val' τ_v v_llbc) | _ => iprop(⌜False⌝) := by
            cases f <;> cases val' <;> try rfl
            all_goals exact absurd rfl (hne' _)
          rw [hrw (val.substSymB σ_new σ_old) hne_sub Γ_symB', hrw val hne_ig Γ_symB]
          have hfr_val : val.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc => hfr_abs A hA (.borrowMut ℓ val) he σ_new (by simpa [ovsAbsEntryContainsSymB] using hc) rfl
          cases f with | sub F_in => iintro ⟨%τ_v, %v_llbc, H⟩; iexists τ_v, v_llbc; iapply (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F_in val τ_v v_llbc hfr_val).mpr; iexact H | none | parked | shr _ => exact .rfl
      | loanShr ℓ snap =>
        dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF]
        have hfr_sn : snap.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc => hfr_abs A hA (.loanShr ℓ snap) he σ_new (by simpa [ovsAbsEntryContainsSymB] using hc) rfl
        cases S.get? (L ℓ) with
        | none => cases f with | sub F_in => iintro ⟨%τ_s, %u_s, H⟩; iexists τ_s, u_s; iapply (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F_in snap τ_s u_s hfr_sn).mpr; iexact H | none | parked | shr _ => exact .rfl
        | some pin =>
          cases hos : pin.ownsSnap
          · simp only [hos, Bool.false_eq_true, ↓reduceIte]
            cases f with | sub F_in => iintro ⟨%τ_s, H⟩; iexists τ_s; iapply (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F_in snap τ_s pin.valLlbc hfr_sn).mpr; iexact H | none | parked | shr _ => exact .rfl
          · simp only [hos, ↓reduceIte]; exact .rfl
      | projBorrows σ ty R =>
        dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF, InterpAbsEntry]
        rw [hΓ' σ (hnot_sb A hA σ ty R he)]
    have hfilter : ∀ (pred : AbsProjEntry → Bool) (_hpred : ∀ e : AbsProjEntry, pred (e.substSymB σ_new σ_old) = pred e),
        ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter (fun p => pred p.1), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
        ([∗list] p ∈ ((A.substSymB σ_new σ_old).entries.zip (F_abs (A.substSymB σ_new σ_old).id)).filter (fun p => pred p.1), InterpAbsEntryF env L Γ Γ_symB' S γt p.1 p.2) := fun pred hpred => by
      dsimp only [RegionAbs.substSymB]
      have hz : ((A.entries.map (AbsProjEntry.substSymB σ_new σ_old)).zip (F_abs A.id)).filter (fun p => pred p.1) =
          ((A.entries.zip (F_abs A.id)).filter (fun p => pred p.1)).map (fun p => (p.1.substSymB σ_new σ_old, p.2)) := by
        suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            ((es.map (AbsProjEntry.substSymB σ_new σ_old)).zip fs).filter (fun p => pred p.1) =
            ((es.zip fs).filter (fun p => pred p.1)).map (fun p => (p.1.substSymB σ_new σ_old, p.2)) from
          haux A.entries (F_abs A.id)
        intro es; induction es with
        | nil => intro _; simp
        | cons e es ih => intro fs; cases fs with | nil => simp | cons f fs => simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hpred e]; cases pred e <;> simp [ih]
      rw [hz, BigSepL.bigSepL_map]; apply BigSepL.bigSepL_mono; intro _ ⟨e, f⟩ hm'; exact hent e (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm')).1).1 f
    have hsub_is : ∀ e : AbsProjEntry, (e.substSymB σ_new σ_old).isLoanShr = e.isLoanShr := fun e => by cases e <;> rfl
    have hsub_not_is : ∀ e : AbsProjEntry, (!(e.substSymB σ_new σ_old).isLoanShr) = (!e.isLoanShr) := fun e => by cases e <;> rfl
    have hlen_eq : (A.substSymB σ_new σ_old).entries.length = A.entries.length := by simp [RegionAbs.substSymB]
    unfold OwnAbsShrEntryEager; cases hreq_id : shrReqs A.id with
    | nil =>
      rw [show shrReqs (A.substSymB σ_new σ_old).id = [] from hreq_id]; dsimp only
      iintro ⟨%hl, Hl, Hnl⟩; isplitr; · ipureintro; exact hlen_eq.trans hl
      isplitl [Hl]; · iapply (hfilter (fun e => e.isLoanShr) hsub_is); iexact Hl
      iapply (hfilter (fun e => !e.isLoanShr) hsub_not_is); iexact Hnl
    | cons p reqs =>
      rw [show shrReqs (A.substSymB σ_new σ_old).id = p :: reqs from hreq_id]; dsimp only
      iintro ⟨%hl, Hl, Hw⟩; isplitr; · ipureintro; exact hlen_eq.trans hl
      isplitl [Hl]; · iapply (hfilter (fun e => e.isLoanShr) hsub_is); iexact Hl
      iintro Hpool Hreqs; imod Hw $$ Hpool Hreqs with ⟨Hpool', Hents⟩; imodintro; isplitl [Hpool']; · iexact Hpool'
      iapply (hfilter (fun e => !e.isLoanShr) hsub_not_is); iexact Hents

mutual
  private theorem os_symBInnerCoherent_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals₁ vals₂ : SymValEnv ctx} (σ_new σ_old : SymId)
      (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ' (a' : ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
        vals₁ σ_old τ' = some a' → vals₂ σ_new τ' = some a')
      (hvals_arr : ∀ elemTy' len (a' : ctx.carrier (.array elemTy' len)),
        SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
        vals₁ σ_old (.array elemTy' len) = some a' → vals₂ σ_new (.array elemTy' len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → vals₂ σ = vals₁ σ)
      (hstat_vals : vals₂.stat = vals₁.stat) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω vals₁ snap v_sym τ →
        (∀ τ₀, ¬ snap.ContainsPlainSymTy σ_new τ₀) →
        snap.containsPlainSym σ_new = false →
        SymBInnerCoherent opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) vals₂ snap v_sym τ
    | .none, _, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in _ sub hns _ _, _, τ, hc, _, hpl => by
      rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff] at hpl
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      generalize ovsStripPatternsCore τ = τ_s at hc ⊢
      cases τ_s with
      | ref _ innerTy kd =>
        cases kd with
        | Mut => trivial
        | Shared =>
          dsimp only at hc ⊢
          refine ⟨?_, os_symBInnerCoherent_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals sub v_in innerTy hc.2 (fun _ h => by
            have hc0 := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy h; rw [hpl.2] at hc0; cases hc0) hpl.2⟩
          obtain ⟨a_in, hev⟩ := hc.1
          have heq_v : v_in.substSymB σ_new σ_old = v_in :=
            os_substSymB_eq_self σ_new σ_old v_in (os_containsSymB_false_of_hasNoSymB v_in hns σ_old)
          have hmem0 : ∀ τ₀, ¬ symValContainsSymBTy σ_old τ₀ v_in := fun τ₀ hs => by
            have hb := os_containsSymB_of_symValContains hs
            rw [os_containsSymB_false_of_hasNoSymB v_in hns σ_old] at hb; cases hb
          refine ⟨a_in, ?_⟩
          rw [← heq_v]
          exact os_evalSymVal_substSymB_gen σ_new σ_old hfresh hvals_new hvals_arr
            hvals_ne hstat_vals hev hpl.1 (fun τ₀ hs => absurd hs (hmem0 τ₀))
      | _ => trivial
    | .fields ss, v_sym, τ, hc, _, hpl => by
      rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false] at hpl
      have hpl_ss : ∀ s ∈ ss, s.containsPlainSym σ_new = false := fun s hs =>
        Bool.eq_false_iff.mpr fun ht => hpl ⟨s, hs⟩ (List.mem_attach _ _) ht
      have hct_ss : ∀ s ∈ ss, ∀ τ₀, ¬ s.ContainsPlainSymTy σ_new τ₀ := fun s hs τ₀ hc0 => by
        have hb := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hc0; rw [hpl_ss s hs] at hb; cases hb
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases v_sym with
      | tuple fs =>
        cases hs : ovsStripPatternsCore τ with
        | tuple τs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == fs.length && fs.length == τs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss fs τs hc hct_ss hpl_ss
        | adt id rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hst : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            rw [hst] at hc; dsimp only at hc ⊢
            cases hlen : (ss.length == fs.length && fs.length == fTys.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [hlen, ↓reduceIte] at hc ⊢
              exact os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss fs fTys hc hct_ss hpl_ss
        | _ => trivial
      | variant tyId vid disc fs =>
        cases hs : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hty : (tyId == tyId')
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hty, ↓reduceIte] at hc ⊢
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              rw [hen] at hc; dsimp only at hc ⊢
              cases hlen : (ss.length == fs.length && fs.length == vTys.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [hlen, ↓reduceIte] at hc ⊢
                exact os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss fs vTys hc hct_ss hpl_ss
        | _ => trivial
      | array _ es =>
        cases hs : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss es _ hc hct_ss hpl_ss
        | _ => trivial
      | slice _ es =>
        cases hs : ovsStripPatternsCore τ with
        | slice elemTy' =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss es _ hc hct_ss hpl_ss
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss es _ hc hct_ss hpl_ss
        | _ => trivial
      | box inner =>
        cases hs : ovsStripPatternsCore τ with
        | box innerTy =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases h1 : ss with
          | nil => trivial
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              rw [h1, h2] at hc; dsimp only at hc ⊢
              exact os_symBInnerCoherent_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals s inner innerTy hc
                (hct_ss s (by subst h2 h1; exact .head _)) (hpl_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => trivial
        | _ => trivial
      | borrowMut _ inner =>
        cases hs : ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          rw [hs] at hc
          cases k with
          | Shared => trivial
          | Mut =>
            dsimp only at hc ⊢
            cases h1 : ss with
            | nil => trivial
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                rw [h1, h2] at hc; dsimp only at hc ⊢
                exact os_symBInnerCoherent_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals s inner innerTy hc
                  (hct_ss s (by subst h2 h1; exact .head _)) (hpl_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => trivial
        | _ => trivial
      | _ => cases ovsStripPatternsCore τ <;> exact True.intro
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem os_symBInnerCoherentList_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals₁ vals₂ : SymValEnv ctx} (σ_new σ_old : SymId)
      (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ' (a' : ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
        vals₁ σ_old τ' = some a' → vals₂ σ_new τ' = some a')
      (hvals_arr : ∀ elemTy' len (a' : ctx.carrier (.array elemTy' len)),
        SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
        vals₁ σ_old (.array elemTy' len) = some a' → vals₂ σ_new (.array elemTy' len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → vals₂ σ = vals₁ σ)
      (hstat_vals : vals₂.stat = vals₁.stat) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω vals₁ ss fs τs →
        (∀ s ∈ ss, ∀ τ₀, ¬ s.ContainsPlainSymTy σ_new τ₀) →
        (∀ s ∈ ss, s.containsPlainSym σ_new = false) →
        SymBInnerCoherentList opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) vals₂ ss fs τs
    | [], [], [], _, _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hc, hct, hpl => by
      rw [SymBInnerCoherentList.eq_def] at hc ⊢
      exact ⟨os_symBInnerCoherent_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals s f t hc.1 (hct s (.head _)) (hpl s (.head _)),
        os_symBInnerCoherentList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ss fs ts hc.2
          (fun z hz => hct z (.tail _ hz)) (fun z hz => hpl z (.tail _ hz))⟩
    | [], _ :: _, _, _, _, _ | [], [], _ :: _, _, _, _
    | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem os_substSymB_val_symTy_rev (σ_new σ_old σ : SymId) (τ' : SymTy) :
    ∀ v : SymVal, symValContainsSymTy σ τ' (v.substSymB σ_new σ_old) → symValContainsSymTy σ τ' v := by
  intro v; induction v using SymVal.ind with
  | sym _ _ => intro h; simpa [SymVal.substSymB] using h
  | symB _ _ => intro h; simp only [SymVal.substSymB] at h; split at h <;> cases h
  | box _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
  | variant _ _ _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
  | array _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
  | slice _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
  | _ => intro h; simp only [SymVal.substSymB] at h; cases h

private theorem os_substSymB_val_symBTy_rev (σ_new σ_old σ : SymId) (τ' : SymTy) :
    ∀ v : SymVal, symValContainsSymBTy σ τ' (v.substSymB σ_new σ_old) → v.containsSymB σ_new = false →
      symValContainsSymBTy (if σ == σ_new then σ_old else σ) τ' v := by
  intro v h hfr; induction v using SymVal.ind with
  | symB s₀ _ =>
    simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr; simp only [SymVal.substSymB] at h; split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases h; simp; exact .symB
    · cases h; simp only [beq_false_of_ne hfr.symm, Bool.false_eq_true, ↓reduceIte]; exact .symB
  | box _ ih => simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h' (by simpa [SymVal.containsSymB] using hfr))
  | borrowMut _ _ ih => simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h' (by simpa [SymVal.containsSymB] using hfr))
  | loanShr _ _ ih => simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h' (by simpa [SymVal.containsSymB] using hfr))
  | tuple fs ih => rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hf h' => rcases List.mem_map.mp hf with ⟨f, hfm, rfl⟩; exact .tuple hfm (ih f hfm h' (hm f hfm))
  | variant _ _ _ fs ih => rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hf h' => rcases List.mem_map.mp hf with ⟨f, hfm, rfl⟩; exact .variant hfm (ih f hfm h' (hm f hfm))
  | array _ fs ih => rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hf h' => rcases List.mem_map.mp hf with ⟨f, hfm, rfl⟩; exact .array hfm (ih f hfm h' (hm f hfm))
  | slice _ fs ih => rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hf h' => rcases List.mem_map.mp hf with ⟨f, hfm, rfl⟩; exact .slice hfm (ih f hfm h' (hm f hfm))
  | _ => simp only [SymVal.substSymB] at h; cases h

private theorem os_substSymB_val_containsSymB_rev (σ_new σ_old σ : SymId) :
    ∀ v : SymVal, (v.substSymB σ_new σ_old).containsSymB σ = true → v.containsSymB σ_new = false →
      v.containsSymB (if σ == σ_new then σ_old else σ) = true := by
  intro v h hfr; induction v using SymVal.ind with
  | symB s₀ _ =>
    simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr; simp only [SymVal.substSymB] at h; split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; simp [SymVal.containsSymB]
    · simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; simp [beq_false_of_ne hfr.symm, SymVal.containsSymB]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.containsSymB] using ih (by simpa [SymVal.substSymB, SymVal.containsSymB] using h) (by simpa [SymVal.containsSymB] using hfr)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr
    simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hfm, rfl⟩, hc'⟩; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hfm, ih f hfm hc' (hm f hfm)⟩
  | _ => simp [SymVal.substSymB, SymVal.containsSymB] at h

private theorem os_substSymB_containsSymB_rev {Ω : SymState} {σ_new σ_old σ : SymId} (hfresh : Ω.SymFresh σ_new)
    (hc : (Ω.substSymB σ_new σ_old).containsSymB σ) : Ω.containsSymB (if σ == σ_new then σ_old else σ) := by
  rcases hc with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hc'⟩
  · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
    rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v =>
      simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
      exact Or.inl ⟨x, v, hsl, os_substSymB_val_containsSymB_rev σ_new σ_old σ v hs (Bool.eq_false_iff.mpr fun h => hfresh (Or.inl ⟨x, v, hsl, os_val_containsSym_of_containsSymB v h⟩))⟩
  · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩
    exact Or.inr (Or.inl ⟨u, v, hv, os_substSymB_val_containsSymB_rev σ_new σ_old σ v hs (Bool.eq_false_iff.mpr fun h => hfresh (Or.inr (Or.inl ⟨u, v, hv, os_val_containsSym_of_containsSymB v h⟩)))⟩)
  · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    simp only [RegionAbs.containsSymB, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc'; rcases hc' with ⟨e', ⟨e, he, rfl⟩, hce⟩
    refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e with
    | projLoans s₀ _ _ | projBorrows s₀ _ _ | symProj s₀ _ _ _ =>
      have hne_s : s₀ ≠ σ_new := fun h0 => hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym, h0]⟩⟩))
      simp only [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] at hce ⊢; split at hce
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp only [beq_iff_eq] at hce; subst hce; simp
      · simp only [beq_iff_eq] at hce; subst hce; simp [beq_false_of_ne hne_s]
    | borrowMut _ v | loanShr _ v =>
      have hfr_v : v.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun h => hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym, os_val_containsSym_of_containsSymB v h]⟩⟩))
      simpa [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] using os_substSymB_val_containsSymB_rev σ_new σ_old σ v hce hfr_v
    | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsSymB] at hce

private theorem os_substSymB_val_borrowShrTy_rev (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (ty_b : SymTy) :
    ∀ v : SymVal, symValContainsBorrowShrTy ℓ ty_b (v.substSymB σ_new σ_old) → symValContainsBorrowShrTy ℓ ty_b v := by
  intro v; induction v using SymVal.ind with
  | borrowShr _ _ => intro h; simpa [SymVal.substSymB] using h
  | symB _ _ => intro h; simp only [SymVal.substSymB] at h; split at h <;> cases h
  | box _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
  | variant _ _ _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
  | array _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
  | slice _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
  | _ => intro h; simp only [SymVal.substSymB] at h; cases h

private theorem os_substSymB_val_borrowResTy_rev (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (ty_b : SymTy) :
    ∀ v : SymVal, symValContainsBorrowResTy ℓ ty_b (v.substSymB σ_new σ_old) → symValContainsBorrowResTy ℓ ty_b v := by
  intro v; induction v using SymVal.ind with
  | borrowRes _ _ => intro h; simpa [SymVal.substSymB] using h
  | symB _ _ => intro h; simp only [SymVal.substSymB] at h; split at h <;> cases h
  | box _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => intro h; simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
  | variant _ _ _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
  | array _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
  | slice _ fs ih => intro h; simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
  | _ => intro h; simp only [SymVal.substSymB] at h; cases h

theorem os_containsSym_of_symValContains {σ : SymId} :
    ∀ {v : SymVal} {τ : SymTy}, symValContainsSymTy σ τ v → v.containsSym σ = true
  | _, _, .sym => by simp [SymVal.containsSym]
  | _, _, .box h | _, _, .borrowMut h | _, _, .loanShr h => by
    simpa [SymVal.containsSym] using os_containsSym_of_symValContains h
  | _, _, .tuple hm h | _, _, .variant hm h | _, _, .array hm h | _, _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, os_containsSym_of_symValContains h⟩

/-- Standard `SymEnvCoherence` transporter across `substSymB σ_new σ_old` using
    `(env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old`. -/
theorem os_symEnvCoherence_substSymB {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {σ_new σ_old : SymId}
    (hfresh : Ω.SymFresh σ_new)
    (hevac : ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false)
    (hvs_sync : ∀ τ' (a' : ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
      vals_symB σ_old τ' = some a' → env_exec.vals σ_old τ' = some a')
    (hvs_arr : ∀ elemTy' len (a' : ctx.carrier (.array elemTy' len)),
      SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
      vals_symB σ_old (.array elemTy' len) = some a' → env_exec.vals σ_old (.array elemTy' len) = some a') :
    let Γ_symB' := match Γ_symB.get? σ_old with
      | some e => Γ_symB.insert σ_new e | none => Γ_symB.erase σ_new
    let vals_symB' : SymValEnv ctx :=
      { vals_symB with sym := fun s τ => if s == σ_new then env_exec.vals σ_old τ else vals_symB s τ }
    let env' := (env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      (Ω.substSymB σ_new σ_old) Γ Γ_symB' S L env' vals_symB' extShrLoans := by
  intro Γ_symB' vals_symB' env'
  have hΓB_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old := by
    dsimp only [Γ_symB']; cases Γ_symB.get? σ_old with
    | none => exact os_symB_get?_erase_self _ _
    | some _ => exact SymBValEnv.get?_insert_self _ _ _
  have hΓB_ne : ∀ s, s ≠ σ_new → Γ_symB'.get? s = Γ_symB.get? s := fun s hne => by
    dsimp only [Γ_symB']; cases Γ_symB.get? σ_old with
    | none => exact os_symB_get?_erase_ne _ hne
    | some _ => exact SymBValEnv.get?_insert_ne _ hne _
  have henv_vals : env'.vals = env_exec.vals.copyKey σ_new σ_old := by
    dsimp only [env', SymExecEnv.renameSymBKey, SymExecEnv.copySymBindings, SymExecEnv.withVals]; split <;> rfl
  have henv_new : ∀ τ₀, env'.vals σ_new τ₀ = env_exec.vals σ_old τ₀ := fun τ₀ => by
    rw [henv_vals]; simp [SymValEnv.copyKey_sym]
  have hvs_new : ∀ τ₀, vals_symB' σ_new τ₀ = env_exec.vals σ_old τ₀ := fun τ₀ => by
    change (if σ_new == σ_new then env_exec.vals σ_old τ₀ else vals_symB σ_new τ₀) = env_exec.vals σ_old τ₀
    simp
  have hvs_ne : ∀ σ, σ ≠ σ_new → vals_symB' σ = vals_symB σ := fun σ hne => by
    funext τ₀
    change (if σ == σ_new then env_exec.vals σ_old τ₀ else vals_symB σ τ₀) = vals_symB σ τ₀
    simp [beq_false_of_ne hne]
  have henv_ne : ∀ σ, σ ≠ σ_new → env'.vals σ = env_exec.vals σ := fun σ hne => by
    rw [henv_vals]; funext τ₀; simp [SymValEnv.copyKey_sym, beq_false_of_ne hne]
  have hstat_vs : vals_symB'.stat = vals_symB.stat := rfl
  have hstat_env : env'.vals.stat = env_exec.vals.stat := by rw [henv_vals]; rfl
  have hfresh_gh : (Ω.withGhostStaticLoans extShrLoans).SymFresh σ_new := by
    simpa [SymState.SymFresh, SymState.withGhostStaticLoans_getLocal?, SymState.withGhostStaticLoans_getAnon?] using hfresh
  have hsym_rev : ∀ σ τ', SymStateContainsEnvSymTy (Ω.substSymB σ_new σ_old) σ τ' → SymStateContainsEnvSymTy Ω σ τ' := fun σ τ' hc => by
    rcases hc with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hsub⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, os_substSymB_val_symTy_rev σ_new σ_old σ τ' v hs⟩
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, os_substSymB_val_symTy_rev σ_new σ_old σ τ' v hs⟩)
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; refine Or.inr (Or.inr ⟨A, hA, ?_⟩)
      rcases hsub with ⟨ℓ, v', hbm, hs⟩ | ⟨ℓ, sn', hls, hs⟩
      · simp only [RegionAbs.substSymB, List.mem_map] at hbm; rcases hbm with ⟨e, he, heq⟩; cases e with | borrowMut _ v₀ => simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq; exact Or.inl ⟨ℓ, v₀, heq.1 ▸ he, os_substSymB_val_symTy_rev σ_new σ_old σ τ' v₀ (heq.2 ▸ hs)⟩ | _ => simp [AbsProjEntry.substSymB] at heq
      · simp only [RegionAbs.substSymB, List.mem_map] at hls; rcases hls with ⟨e, he, heq⟩; cases e with | loanShr _ sn₀ => simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at heq; exact Or.inr ⟨ℓ, sn₀, heq.1 ▸ he, os_substSymB_val_symTy_rev σ_new σ_old σ τ' sn₀ (heq.2 ▸ hs)⟩ | _ => simp [AbsProjEntry.substSymB] at heq
  have hsymB_rev : ∀ σ τ', SymStateContainsEnvSymBTy (Ω.substSymB σ_new σ_old) σ τ' → SymStateContainsEnvSymBTy Ω (if σ == σ_new then σ_old else σ) τ' := fun σ τ' hc => by
    rcases hc with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hsub⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨sl, hsl, heq⟩
      cases sl with
      | dead _ => cases heq
      | live v =>
        simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
        exact Or.inl ⟨x, v, hsl, os_substSymB_val_symBTy_rev σ_new σ_old σ τ' v hs (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hsl, os_val_containsSym_of_containsSymB v hc⟩))⟩
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩
      exact Or.inr (Or.inl ⟨u, v, hv, os_substSymB_val_symBTy_rev σ_new σ_old σ τ' v hs (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hv, os_val_containsSym_of_containsSymB v hc⟩)))⟩)
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; refine Or.inr (Or.inr ⟨A, hA, ?_⟩)
      rcases hsub with ⟨ℓ, v', hbm, hs⟩ | ⟨ℓ, sn', hls, hs⟩
      · simp only [RegionAbs.substSymB, List.mem_map] at hbm; rcases hbm with ⟨e, he, heq⟩
        cases e with
        | borrowMut _ v₀ =>
          simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq
          exact Or.inl ⟨ℓ, v₀, heq.1 ▸ he, os_substSymB_val_symBTy_rev σ_new σ_old σ τ' v₀ (heq.2 ▸ hs) (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym, os_val_containsSym_of_containsSymB v₀ hc]⟩⟩)))⟩
        | _ => simp [AbsProjEntry.substSymB] at heq
      · simp only [RegionAbs.substSymB, List.mem_map] at hls; rcases hls with ⟨e, he, heq⟩
        cases e with
        | loanShr _ sn₀ =>
          simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at heq
          exact Or.inr ⟨ℓ, sn₀, heq.1 ▸ he, os_substSymB_val_symBTy_rev σ_new σ_old σ τ' sn₀ (heq.2 ▸ hs) (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSym, os_val_containsSym_of_containsSymB sn₀ hc]⟩⟩)))⟩
        | _ => simp [AbsProjEntry.substSymB] at heq
  have hsb_rev : ∀ σ, (Ω.substSymB σ_new σ_old).containsSymB σ → Ω.containsSymB (if σ == σ_new then σ_old else σ) :=
    fun _ => os_substSymB_containsSymB_rev hfresh
  have htr_val : ∀ {e : SymBValEntry} {τ₀ : SymTy} {a₀ : ctx.carrier τ₀},
      e.valSym.containsSym σ_new = false →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB e.valSym τ₀ a₀ →
      EvalSymVal krate opaqueAdts ctx sglobSig ((Ω.substSymB σ_new σ_old).withGhostStaticLoans extShrLoans) vals_symB' e.valSym τ₀ a₀ := by
    intro e τ₀ a₀ hfr hev
    have heq_v : e.valSym.substSymB σ_new σ_old = e.valSym :=
      os_substSymB_eq_self σ_new σ_old e.valSym (os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ_old)
    have hmem0 : ∀ τ₁, ¬ symValContainsSymBTy σ_old τ₁ e.valSym := fun τ₁ hs => by
      have hb := os_containsSymB_of_symValContains hs
      rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ_old] at hb; cases hb
    rw [← heq_v]
    exact os_evalSymVal_substSymB_gen σ_new σ_old hfresh_gh
      (fun τ₁ a₁ hm hget => hvs_new τ₁ ▸ hvs_sync τ₁ a₁ hm hget)
      (fun el len a₁ hm hget => hvs_new (.array el len) ▸ hvs_arr el len a₁ hm hget)
      hvs_ne hstat_vs hev hfr (fun τ₁ hs => absurd hs (hmem0 τ₁))
  exact
  { staticSigValid := fun gid entry hsg => by
      simpa only [SymState.substSymB_getStaticLoan?] using coh.staticSigValid gid entry hsg
    staticLoansWf := coh.staticLoansWf
    symCoherent := fun σ τ' hc => by
      have hc0 := hsym_rev σ τ' hc
      have hne : σ ≠ σ_new := fun heq => hfresh (by
        subst heq; rcases hc0 with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ, v, hm, hs⟩ | ⟨ℓ, sn, hm, hs⟩⟩
        · exact Or.inl ⟨x, v, hx, os_containsSym_of_symValContains hs⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSym_of_symValContains hs⟩)
        · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hm, by simp [AbsProjEntry.containsSym, os_containsSym_of_symValContains hs]⟩⟩)
        · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hm, by simp [AbsProjEntry.containsSym, os_containsSym_of_symValContains hs]⟩⟩))
      rcases coh.symCoherent σ τ' hc0 with ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, by rw [congrFun (henv_ne σ hne)]; exact hg, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb,
          by rw [congrFun (henv_ne σ hne)]; exact h1, by rw [congrFun (henv_ne σ hne)]; exact h2, hlen, hca, hrel⟩
    symBCoherent := fun σ τ' hc => by
      have hc0 := hsymB_rev σ τ' hc
      by_cases hsn : σ = σ_new
      · subst hsn; simp only [beq_self_eq_true, ↓reduceIte] at hc0
        rcases coh.symBCoherent σ_old τ' hc0 with
          ⟨e, a_l1, heq, hget, rfl, hval, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hΓB_new.trans hget, rfl,
            by rw [henv_new]; exact hval,
            htr_val (hevac σ_old e hget).1 hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_orig, hΓB_new.trans hget,
            by rw [henv_new]; exact hsl,
            by rw [henv_new]; exact harr,
            hlen, hca, htr_val (hevac σ_old e hget).1 hev⟩
      · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte] at hc0
        rcases coh.symBCoherent σ τ' hc0 with
          ⟨e, a_l1, heq, hget, rfl, hval, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, (hΓB_ne σ hsn).trans hget, rfl,
            by rw [congrFun (henv_ne σ hsn)]; exact hval,
            htr_val (hevac σ e hget).1 hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_orig, (hΓB_ne σ hsn).trans hget,
            by rw [congrFun (henv_ne σ hsn)]; exact hsl,
            by rw [congrFun (henv_ne σ hsn)]; exact harr,
            hlen, hca, htr_val (hevac σ e hget).1 hev⟩
    symBPlainSymCoherent := fun σ_b e s τ₀ hΩ' hget' hcs => by
      have hΩ := hsb_rev σ_b hΩ'
      have hget : Γ_symB.get? (if σ_b == σ_new then σ_old else σ_b) = some e := by
        by_cases hsn : σ_b = σ_new
        · subst hsn; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new.symm.trans hget'
        · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte]; exact (hΓB_ne σ_b hsn).symm.trans hget'
      have hs_ne : s ≠ σ_new := fun heq => by
        subst heq; have he_fr := hevac _ e hget
        rcases hcs with hv | hi
        · have hc := os_containsSym_of_symValContains hv; rw [he_fr.1] at hc; cases hc
        · have hc := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hi; rw [he_fr.2] at hc; cases hc
      rcases coh.symBPlainSymCoherent _ e s τ₀ hΩ hget hcs with ⟨H, hres, a_hi, a_l1, hb, hvs, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hlen, hca, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, by rw [congrFun (hvs_ne s hs_ne)]; exact hvs, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, by rw [congrFun (hvs_ne s hs_ne)]; exact hsl, by rw [congrFun (hvs_ne s hs_ne)]; exact harr, hlen, hca, hrel⟩
    symBInnerCoherent := fun σ_b e hΩ' hget' => by
      have hΩ := hsb_rev σ_b hΩ'
      have hget : Γ_symB.get? (if σ_b == σ_new then σ_old else σ_b) = some e := by
        by_cases hsn : σ_b = σ_new
        · subst hsn; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new.symm.trans hget'
        · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte]; exact (hΓB_ne σ_b hsn).symm.trans hget'
      have he_fr := hevac _ e hget
      exact os_symBInnerCoherent_substSymB σ_new σ_old hfresh_gh
        (fun τ₁ a₁ hm hget₀ => hvs_new τ₁ ▸ hvs_sync τ₁ a₁ hm hget₀)
        (fun el len a₁ hm hget₀ => hvs_new (.array el len) ▸ hvs_arr el len a₁ hm hget₀)
        hvs_ne hstat_vs e.inner e.valSym e.origTy (coh.symBInnerCoherent _ e hΩ hget)
        (fun τ₀ hc => by have hb := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hc; rw [he_fr.2] at hb; cases hb) he_fr.2
    pinCoherent := fun ℓ_r sn H a_hi w u ⟨h', hr'⟩ hp => by
      obtain ⟨h₀, sn₀, hr₀, _, hw⟩ := os_hole_read?_substSymB_rev hr'; cases sn₀ <;> simp only [SymVal.substSymB] at hw <;> try contradiction
      rename_i ℓ₀ snap₀; injection hw with hℓ hsn; subst hsn; obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := coh.pinCoherent ℓ_r snap₀ H a_hi w u ⟨h₀, hℓ ▸ hr₀⟩ hp
      exact ⟨τ_s, hres, a_l1, hrel, os_evalSymVal_substSymB_gen σ_new σ_old hfresh
        (fun τ₁ _ _ hget => by rw [henv_new]; exact hget)
        (fun el len _ _ hget => by rw [henv_new]; exact hget)
        henv_ne hstat_env hev (os_readTarget_read?_symFresh hfresh (t := .symHole h₀) rfl (hℓ ▸ hr₀))
        (fun τ₁ hs => os_symStateContainsEnvSymBTy_of_hasSymBTy (os_readTarget_read?_symBTy_mem (t := .symHole h₀) rfl (hℓ ▸ hr₀) hs))⟩
    sglobCoherent := coh.sglobCoherent
    shrLoanSnapEval := fun ℓ ty_b τ hor heqTy hcar => by
      have hor₀ : ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
           (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
           (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
             (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
             (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) := by
        rcases hor with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hsub⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, os_substSymB_val_borrowShrTy_rev σ_new σ_old ℓ ty_b v hs⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, os_substSymB_val_borrowShrTy_rev σ_new σ_old ℓ ty_b v hs⟩)
        · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; refine Or.inr (Or.inr ⟨A, hA, ?_⟩)
          rcases hsub with hbs | ⟨ℓ', v', hls, hs⟩ | ⟨ℓ', v', hbm, hs⟩
          · simp only [RegionAbs.substSymB, List.mem_map] at hbs; rcases hbs with ⟨e, he, heq⟩; cases e <;> simp [AbsProjEntry.substSymB] at heq; exact Or.inl (heq.1 ▸ heq.2 ▸ he)
          · simp only [RegionAbs.substSymB, List.mem_map] at hls; rcases hls with ⟨e, he, heq⟩; cases e <;> simp [AbsProjEntry.substSymB] at heq; exact Or.inr (Or.inl ⟨ℓ', _, heq.1 ▸ he, os_substSymB_val_borrowShrTy_rev σ_new σ_old ℓ ty_b _ (heq.2 ▸ hs)⟩)
          · simp only [RegionAbs.substSymB, List.mem_map] at hbm; rcases hbm with ⟨e, he, heq⟩; cases e <;> simp [AbsProjEntry.substSymB] at heq; exact Or.inr (Or.inr ⟨ℓ', _, heq.1 ▸ he, os_substSymB_val_borrowShrTy_rev σ_new σ_old ℓ ty_b _ (heq.2 ▸ hs)⟩)
      rcases coh.shrLoanSnapEval ℓ ty_b τ hor₀ heqTy hcar with ⟨t_loan, snap, hfind, ht, hread, a_snap, heval⟩ | hsg | ⟨ty_s, a_st, hst, hng, hget, heqT, heqC⟩
      · obtain ⟨ht', hread'⟩ := os_readTarget_read?_substSymB σ_new σ_old Ω ht hread
        refine Or.inl ⟨os_readTargetSubstSymB σ_new σ_old t_loan, snap.substSymB σ_new σ_old, by rw [os_findLoanShr?_substSymB, hfind]; rfl, ht', hread', a_snap, ?_⟩
        exact os_evalSymVal_substSymB_gen σ_new σ_old hfresh
          (fun τ₁ _ _ hget => by rw [henv_new]; exact hget)
          (fun el len _ _ hget => by rw [henv_new]; exact hget)
          henv_ne hstat_env heval (os_readTarget_read?_symFresh hfresh ht hread) (fun τ₁ hs => os_symStateContainsEnvSymBTy_of_hasSymBTy (os_readTarget_read?_symBTy_mem ht hread hs))
      · exact Or.inr (Or.inl hsg)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.substSymB_getStaticLoan?] using hst, hng, by rw [hstat_env]; exact hget, heqT, heqC⟩)
    resLoanSnapEval := fun ℓ ty_b τ hor heqTy hcar => by
      have hor₀ : (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) := by
        rcases hor with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, os_substSymB_val_borrowResTy_rev σ_new σ_old ℓ ty_b v hs⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr ⟨u, v, hv, os_substSymB_val_borrowResTy_rev σ_new σ_old ℓ ty_b v hs⟩
      obtain ⟨t_loan, snap, hfind, ht, hread, a_snap, heval⟩ := coh.resLoanSnapEval ℓ ty_b τ hor₀ heqTy hcar
      obtain ⟨ht', hread'⟩ := os_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      refine ⟨os_readTargetSubstSymB σ_new σ_old t_loan, snap.substSymB σ_new σ_old, by rw [os_findLoanShr?_substSymB, hfind]; rfl, ht', hread', a_snap, ?_⟩
      exact os_evalSymVal_substSymB_gen σ_new σ_old hfresh
        (fun τ₁ _ _ hget => by rw [henv_new]; exact hget)
        (fun el len _ _ hget => by rw [henv_new]; exact hget)
        henv_ne hstat_env heval (os_readTarget_read?_symFresh hfresh ht hread) (fun τ₁ hs => os_symStateContainsEnvSymBTy_of_hasSymBTy (os_readTarget_read?_symBTy_mem ht hread hs)) }

private theorem os_containsPlainSym_iff_exists_ty (σ : SymId) :
    ∀ (v : SymVal), v.containsPlainSym σ = true ↔ ∃ τ₀, symValContainsSymTy σ τ₀ v := fun v => by
  constructor
  · induction v using SymVal.ind with
    | sym _ τ₀ => intro h; simp only [SymVal.containsPlainSym, beq_iff_eq] at h; subst h; exact ⟨τ₀, .sym⟩
    | box _ ih => intro h; obtain ⟨τ₀, h'⟩ := ih (by simpa [SymVal.containsPlainSym] using h); exact ⟨τ₀, .box h'⟩
    | borrowMut _ _ ih => intro h; obtain ⟨τ₀, h'⟩ := ih (by simpa [SymVal.containsPlainSym] using h); exact ⟨τ₀, .borrowMut h'⟩
    | loanShr _ _ ih => intro h; obtain ⟨τ₀, h'⟩ := ih (by simpa [SymVal.containsPlainSym] using h); exact ⟨τ₀, .loanShr h'⟩
    | tuple fs ih => intro h; simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ₀, h'⟩ := ih f hf hcf; exact ⟨τ₀, .tuple hf h'⟩
    | variant _ _ _ fs ih => intro h; simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ₀, h'⟩ := ih f hf hcf; exact ⟨τ₀, .variant hf h'⟩
    | array _ fs ih => intro h; simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ₀, h'⟩ := ih f hf hcf; exact ⟨τ₀, .array hf h'⟩
    | slice _ fs ih => intro h; simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ₀, h'⟩ := ih f hf hcf; exact ⟨τ₀, .slice hf h'⟩
    | _ => intro h; simp [SymVal.containsPlainSym] at h
  · rintro ⟨_, h⟩; induction h with
    | sym => simp [SymVal.containsPlainSym] | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsPlainSym] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih => simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩

private theorem os_containsPlainSym_of_containsSym (σ : SymId) :
    ∀ (v : SymVal), v.containsSym σ = true → v.containsSymB σ = false → v.containsPlainSym σ = true := by
  intro v; induction v using SymVal.ind with
  | sym _ _ => intro h _; simpa [SymVal.containsSym, SymVal.containsPlainSym] using h
  | symB _ _ => intro h hnb; simp only [SymVal.containsSym, SymVal.containsSymB] at h hnb; rw [h] at hnb; cases hnb
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h hnb; simpa [SymVal.containsPlainSym] using ih (by simpa [SymVal.containsSym] using h) (by simpa [SymVal.containsSymB] using hnb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h hnb; rw [SymVal.containsSymB] at hnb; have hm := os_containsSymB_list_false hnb
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hcf (hm f hf)⟩
  | _ => intro h _; simp [SymVal.containsSym] at h

private theorem os_symBInner_containsPlainSym_iff_exists_ty (σ : SymId) :
    ∀ (s : SymBInnerSnap), s.containsPlainSym σ = true ↔ ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := fun s => by
  constructor
  · induction s using SymBInnerSnap.ind with
    | none => intro h; simp at h
    | shr v_in _ _ hns _ _ ih =>
      intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h; rcases h with hv | hs
      · obtain ⟨τ₀, hty⟩ := (os_containsPlainSym_iff_exists_ty σ v_in).mp
          (os_containsPlainSym_of_containsSym σ v_in hv (os_containsSymB_false_of_hasNoSymB v_in hns σ))
        exact ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inl hty⟩
      · obtain ⟨τ₀, hty⟩ := ih hs
        exact ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inr hty⟩
    | fields _ ih =>
      intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
      rcases h with ⟨⟨f, hf⟩, _, hcf⟩; obtain ⟨τ₀, hty⟩ := ih f hf hcf
      exact ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact ⟨f, hf, hty⟩⟩
  · rintro ⟨_, h⟩; exact SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy h

theorem os_symStateContainsSymB_of_containsEnvSymBTy {Ω : SymState} {σ : SymId} {τ' : SymTy} (hc : SymStateContainsEnvSymBTy Ω σ τ') : Ω.containsSymB σ := by
  rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hm, hv⟩ | ⟨ℓ, sn, hm, hv⟩⟩
  · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hv⟩)
  · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hm, by simp [AbsProjEntry.containsSymB, os_containsSymB_of_symValContains hv]⟩⟩)
  · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hm, by simp [AbsProjEntry.containsSymB, os_containsSymB_of_symValContains hv]⟩⟩)

private theorem os_substSymB_containsLoanShr_res_iff (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (v : SymVal) :
    (v.substSymB σ_new σ_old).containsLoanShr ℓ = v.containsLoanShr ℓ ∧
    (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  constructor <;> apply Bool.eq_iff_iff.mpr <;> constructor
  · intro h; induction v using SymVal.ind with
    | loanShr _ _ ih => simp only [SymVal.substSymB, SymVal.containsLoanShr, Bool.or_eq_true] at h ⊢; exact h.imp id ih
    | box _ ih | borrowMut _ _ ih => simpa [SymVal.substSymB, SymVal.containsLoanShr] using ih (by simpa [SymVal.substSymB, SymVal.containsLoanShr] using h)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
      rcases h with ⟨_, ⟨f, hf, rfl⟩, hcf⟩; simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, ih f hf hcf⟩
    | _ => simp [SymVal.substSymB, SymVal.containsLoanShr] at h
  · exact (os_substSymB_containsLoanShr_res σ_new σ_old ℓ v).1
  · intro h; induction v using SymVal.ind with
    | borrowShr _ _ | borrowRes _ _ => simpa [SymVal.substSymB, SymVal.containsBorrowShrRes] using h
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.substSymB, SymVal.containsBorrowShrRes] using ih (by simpa [SymVal.substSymB, SymVal.containsBorrowShrRes] using h)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
      rcases h with ⟨_, ⟨f, hf, rfl⟩, hcf⟩; simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, ih f hf hcf⟩
    | _ => simp [SymVal.substSymB, SymVal.containsBorrowShrRes] at h
  · exact (os_substSymB_containsLoanShr_res σ_new σ_old ℓ v).2

private theorem os_stateShrFracSumPhys_substSymB (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Ω : SymState) (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) (complSyms : List SymId) (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new) (_hcomp_fr : σ_new ∉ complSyms)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s)
    (hΓ_comp : ∀ s ∈ complSyms, Γ_symB'.get? s = Γ_symB.get? s) :
    stateShrFracSumPhys ownsSnap krate (Ω.substSymB σ_new σ_old) Γ_symB' L F_loc F_anon F_abs ℓ_phys complSyms =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old)
  have hloc : ((Ω.substSymB σ_new σ_old).locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc x) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys v).sum =
      (Ω.locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc x) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum := by
    change ((Ω.locals.map fun _ s => s.substSymB σ_new σ_old).toList.map _).sum = _; rw [os_rat_perm_sum_eq (hperm_loc.map _), List.map_map]; congr 1
    refine List.map_congr_left fun ⟨x, s⟩ hm => ?_; have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr hm
    cases s with | dead _ => rfl | live v =>
      dsimp only [Function.comp_def, LocalSlot.substSymB]; rw [os_valShrFracSum_substSymB, os_valSymBShrFracSum_substSymB ownsSnap Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' v (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, os_val_containsSym_of_containsSymB v hc⟩))]
  have han : ((Ω.substSymB σ_new σ_old).anons.toList.map fun (u, v) => valShrFracSum ownsSnap L (F_anon u) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys v).sum =
      (Ω.anons.toList.map fun (u, v) => valShrFracSum ownsSnap L (F_anon u) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum := by
    change ((Ω.anons.map fun _ v => v.substSymB σ_new σ_old).toList.map _).sum = _; rw [os_rat_perm_sum_eq (hperm_an.map _), List.map_map]; congr 1
    refine List.map_congr_left fun ⟨u, v⟩ hm => ?_; have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
    dsimp only [Function.comp_def]; rw [os_valShrFracSum_substSymB, os_valSymBShrFracSum_substSymB ownsSnap Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' v (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, os_val_containsSym_of_containsSymB v hc⟩)))]
  have habs : ((Ω.substSymB σ_new σ_old).abs.map fun A => absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum krate Γ_symB' L ℓ_phys A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB' L A.entries (F_abs A.id) ℓ_phys).sum =
      (Ω.abs.map fun A => absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_phys).sum := by
    dsimp only [SymState.substSymB]; rw [List.map_map]; congr 1; refine List.map_congr_left fun A hA => ?_; dsimp only [Function.comp_def, RegionAbs.substSymB]
    have h4 := os_absEntries_substSymB ownsSnap krate Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' A.entries (F_abs A.id) (fun e he s hs heq => hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (heq ▸ os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))))
    rw [h4.1, h4.2.1, h4.2.2.1]
  have hcomp : complSymsShrFracSum krate Γ_symB' L ℓ_phys complSyms = complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
    unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro σ hσ; rw [hΓ_comp σ hσ]
  unfold stateShrFracSumPhys
  exact congr (congrArg (· + ·) (congr (congrArg (· + ·) (congr (congrArg (· + ·) hloc) han)) habs)) hcomp

private theorem os_stateResOnlyFracSum_substSymB (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new) :
    stateResOnlyFracSum ownsSnap (Ω.substSymB σ_new σ_old) L F_loc F_anon F_abs ℓ_phys =
      stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys := by
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old)
  have hloc : ((Ω.substSymB σ_new σ_old).locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc x) ℓ_phys v).sum =
      (Ω.locals.toList.map fun (x, s) => match s with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc x) ℓ_phys v).sum := by
    change ((Ω.locals.map fun _ s => s.substSymB σ_new σ_old).toList.map _).sum = _; rw [os_rat_perm_sum_eq (hperm_loc.map _), List.map_map]
    congr 1; refine List.map_congr_left fun ⟨x, s⟩ _ => ?_; cases s with | dead _ => rfl | live v => exact os_valResFracSum_substSymB ownsSnap L (F_loc x) ℓ_phys σ_new σ_old v
  have han : ((Ω.substSymB σ_new σ_old).anons.toList.map fun (u, v) => valResFracSum ownsSnap L (F_anon u) ℓ_phys v).sum =
      (Ω.anons.toList.map fun (u, v) => valResFracSum ownsSnap L (F_anon u) ℓ_phys v).sum := by
    change ((Ω.anons.map fun _ v => v.substSymB σ_new σ_old).toList.map _).sum = _; rw [os_rat_perm_sum_eq (hperm_an.map _), List.map_map]
    congr 1; refine List.map_congr_left fun ⟨u, v⟩ _ => os_valResFracSum_substSymB ownsSnap L (F_anon u) ℓ_phys σ_new σ_old v
  have habs : ((Ω.substSymB σ_new σ_old).abs.map fun A => absEntriesResFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys).sum =
      (Ω.abs.map fun A => absEntriesResFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys).sum := by
    dsimp only [SymState.substSymB]; rw [List.map_map]; congr 1; refine List.map_congr_left fun A hA => ?_; dsimp only [Function.comp_def, RegionAbs.substSymB]
    exact (os_absEntries_substSymB ownsSnap krate SymBValEnv.empty SymBValEnv.empty L ℓ_phys σ_new σ_old (fun _ _ => rfl) A.entries (F_abs A.id)
      (fun e he s hs heq => hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (heq ▸ os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))))).2.2.2
  unfold stateResOnlyFracSum; exact congr (congrArg (· + ·) (congr (congrArg (· + ·) hloc) han)) habs

private theorem os_symValContainsBorrowShrLeaf_substSymB_iff (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ v : SymVal, symValContainsBorrowShrLeaf ℓ (v.substSymB σ_new σ_old) ↔ symValContainsBorrowShrLeaf ℓ v := by
  intro v; constructor
  · intro h; induction v using SymVal.ind with
    | borrowShr _ _ => simpa [SymVal.substSymB] using h
    | symB _ _ => simp only [SymVal.substSymB] at h; split at h <;> cases h
    | box _ ih => simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
    | borrowMut _ _ ih => simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
    | loanShr _ _ ih => simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
    | tuple fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
    | variant _ _ _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
    | array _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
    | slice _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
    | _ => simp only [SymVal.substSymB] at h; cases h
  · intro h; induction h with
    | borrowShr => simp only [SymVal.substSymB]; exact .borrowShr
    | box _ ih => simp only [SymVal.substSymB]; exact .box ih
    | borrowMut _ ih => simp only [SymVal.substSymB]; exact .borrowMut ih
    | loanShr _ ih => simp only [SymVal.substSymB]; exact .loanShr ih
    | tuple hf _ ih => simp only [SymVal.substSymB, os_map_attach_substSymB]; exact .tuple (List.mem_map_of_mem hf) ih
    | variant hf _ ih => simp only [SymVal.substSymB, os_map_attach_substSymB]; exact .variant (List.mem_map_of_mem hf) ih
    | array hf _ ih => simp only [SymVal.substSymB, os_map_attach_substSymB]; exact .array (List.mem_map_of_mem hf) ih
    | slice hf _ ih => simp only [SymVal.substSymB, os_map_attach_substSymB]; exact .slice (List.mem_map_of_mem hf) ih

private theorem os_containsBorrowShr_substSymB_iff (Ω : SymState) (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    SymStateContainsBorrowShr (Ω.substSymB σ_new σ_old) ℓ ↔ SymStateContainsBorrowShr Ω ℓ := by
  have hv := os_symValContainsBorrowShrLeaf_substSymB_iff σ_new σ_old ℓ
  constructor <;> rintro (⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', e', he', hs⟩)
  · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, (hv v).mp hs⟩
  · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv', rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv', (hv v).mp hs⟩)
  · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
    refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
    cases e with
    | borrowShr _ _ => exact hs
    | borrowMut _ _ | loanShr _ _ => dsimp only [AbsProjEntry.substSymB] at hs ⊢; exact (hv _).mp hs
    | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact False.elim hs
  · exact Or.inl ⟨x, v'.substSymB σ_new σ_old, by simp [SymState.substSymB_getLocal?, hx, LocalSlot.substSymB], (hv v').mpr hs⟩
  · exact Or.inr (Or.inl ⟨u, v'.substSymB σ_new σ_old, by simp [SymState.substSymB_getAnon?, hu], (hv v').mpr hs⟩)
  · refine Or.inr (Or.inr ⟨A'.substSymB σ_new σ_old, List.mem_map_of_mem hA', e'.substSymB σ_new σ_old, List.mem_map_of_mem he', ?_⟩)
    cases e' with
    | borrowShr _ _ => exact hs
    | borrowMut _ _ | loanShr _ _ => dsimp only [AbsProjEntry.substSymB] at hs ⊢; exact (hv _).mpr hs
    | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact False.elim hs

private theorem os_absHeadShadows_substSymB (Ω : SymState) (σ_new σ_old : SymId)
    {head : AbsProjEntry → Prop} (hhd : ∀ e, head e → head (e.substSymB σ_new σ_old))
    {ℓ : LLBC.Loan} (h : AbsHeadShadowsBorrowShr Ω head ℓ) :
    AbsHeadShadowsBorrowShr (Ω.substSymB σ_new σ_old) head ℓ :=
  h.map_abs fun B hB =>
    ⟨B.substSymB σ_new σ_old, List.mem_map_of_mem hB,
      fun e he hh => ⟨e.substSymB σ_new σ_old, List.mem_map_of_mem he, hhd e hh⟩,
      fun ℓ_m sn hls => ⟨sn.substSymB σ_new σ_old, List.mem_map.mpr ⟨.loanShr ℓ_m sn, hls, rfl⟩⟩,
      fun ℓ₀ e he hm => ⟨e.substSymB σ_new σ_old, List.mem_map_of_mem he, by
        cases e with
        | borrowShr _ _ => exact hm
        | borrowMut _ v | loanShr _ v =>
          dsimp only [AbsProjEntry.substSymB] at hm ⊢
          exact (os_symValContainsBorrowShrLeaf_substSymB_iff σ_new σ_old ℓ₀ v).mpr hm
        | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact False.elim hm⟩⟩

private theorem os_substSymB_preserves_val_props (σ_new σ_old : SymId) :
    ∀ v : SymVal,
      (v.substSymB σ_new σ_old).hasLoans = v.hasLoans ∧
      (v.substSymB σ_new σ_old).hasBorrows = v.hasBorrows ∧
      (v.hasNoSymB = true → v.substSymB σ_new σ_old = v) := by
  intro v; induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.substSymB, SymVal.hasLoans, SymVal.hasBorrows, SymVal.hasNoSymB]
  | box inner ih | borrowMut _ inner ih | loanShr _ inner ih =>
    refine ⟨?_, ?_, fun h => ?_⟩
    · simp [SymVal.substSymB, SymVal.hasLoans, ih.1]
    · simp [SymVal.substSymB, SymVal.hasBorrows, ih.2.1]
    · simp [SymVal.substSymB, ih.2.2 (by simpa [SymVal.hasNoSymB] using h)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hmap := os_map_attach_substSymB σ_new σ_old fs
    refine ⟨?_, ?_, fun h => ?_⟩
    · simp only [SymVal.substSymB, hmap, SymVal.hasLoans]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).1 ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1.symm ▸ hc⟩⟩
    · simp only [SymVal.substSymB, hmap, SymVal.hasBorrows]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.1 ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.1.symm ▸ hc⟩⟩
    · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
      simp only [SymVal.substSymB, hmap]; congr 1
      apply List.ext_getElem (by simp); intro i hi1 hi2; simp only [List.getElem_map]
      refine (ih fs[i] (List.getElem_mem hi2)).2.2 ?_
      cases hb : fs[i].hasNoSymB with
      | true => rfl
      | false => exfalso; exact h ⟨fs[i], List.getElem_mem hi2⟩ (List.mem_attach _ _) (by simp [hb])
  | _ => simp [SymVal.substSymB, SymVal.hasLoans, SymVal.hasBorrows]

private theorem os_hole_read?_symB_ne_fresh {Ω : SymState} {σ_new s : SymId} {τ : SymTy}
    (hfresh : Ω.SymFresh σ_new) {h : SymHole} (hr : h.read? Ω = some (.symB s τ)) : s ≠ σ_new := by
  have hex_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.symB s τ) →
      root.containsSym σ_new = false → s ≠ σ_new := fun hc hroot heq => by
    subst heq; have hp := SymValCtx.extract?_eq_some_iff.mp hc; subst hp; clear hc
    induction ‹SymValCtx› with
    | hole => simp [SymValCtx.plug, SymVal.containsSym] at hroot
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih (by simpa [SymValCtx.plug, SymVal.containsSym] using hroot)
    | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
      simp only [SymValCtx.plug] at hroot; rw [SymVal.containsSym] at hroot
      exact ih (os_containsSym_list_false_sb hroot (C.plug (.symB s τ)) (by simp))
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
    rename_i sl; cases sl with | dead _ => cases hr | live v =>
      exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩))
  | anonHole u C =>
    simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
    exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, _, hu, hc⟩)))

private theorem os_rootShrShadowed_substSymB (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    (Ω : SymState) (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new) (hcomp_fr : σ_new ∉ complSyms)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s)
    (hΓ_comp : ∀ s ∈ complSyms, Γ_symB'.get? s = Γ_symB.get? s)
    (h : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap (Ω.substSymB σ_new σ_old) Γ_symB' L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms := by
  obtain ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ := h
  have hsh_proj : AbsProjShadowsBorrowShr Ω ℓ_root → AbsProjShadowsBorrowShr (Ω.substSymB σ_new σ_old) ℓ_root :=
    os_absHeadShadows_substSymB Ω σ_new σ_old (fun e hh => by cases e <;> exact hh)
  have hsh_ls : ∀ ℓ_v, AbsLoanShrShadowsBorrowShr Ω ℓ_v ℓ_root →
      AbsLoanShrShadowsBorrowShr (Ω.substSymB σ_new σ_old) ℓ_v ℓ_root :=
    fun _ => os_absHeadShadows_substSymB Ω σ_new σ_old (fun e hh => by cases e <;> exact hh)
  refine ⟨⟨fun x v' hx => ?_, fun u v' hu => ?_, fun A' hA' => ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
  · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
    rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v =>
      simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
      have hv_fr : v.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc =>
        hfresh (Or.inl ⟨x, v, hsl, os_val_containsSym_of_containsSymB v hc⟩)
      rw [os_valSymBShrFracSum_substSymB ownsSnap Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' v hv_fr]
      exact (hl x v hsl).imp id hsh_proj
  · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
    rcases hu with ⟨v, hv, rfl⟩
    have hv_fr : v.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc =>
      hfresh (Or.inr (Or.inl ⟨u, v, hv, os_val_containsSym_of_containsSymB v hc⟩))
    rw [os_valSymBShrFracSum_substSymB ownsSnap Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' v hv_fr]
    exact (ha u v hv).imp id hsh_proj
  · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    dsimp only [RegionAbs.substSymB]
    have hfr_abs : ∀ e ∈ A.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → s ≠ σ_new := fun e he s hs heq =>
      hfresh ((mem_allSyms_iff_containsSym Ω σ_new).mp (heq ▸ os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))))
    have h4 := os_absEntries_substSymB ownsSnap krate Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' A.entries (F_abs A.id) hfr_abs
    rw [h4.2.1, h4.2.2.1]
    exact (hab A hA).imp id hsh_proj
  · have hcomp_eq : complSymsShrFracSum krate Γ_symB' L ℓ_phys complSyms =
        complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
      unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro σ hσ; rw [hΓ_comp σ hσ]
    rw [hcomp_eq]; exact hcp.imp id hsh_proj
  · rw [show stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate (Ω.substSymB σ_new σ_old) Γ_symB' F_loc F_anon F_abs ℓ_v complSyms =
      stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms from
      os_stateShrFracSumPhys_substSymB (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB Γ_symB' id F_loc F_anon F_abs ℓ_v complSyms
        σ_new σ_old hfresh hcomp_fr hΓ' hΓ_comp]
    exact (hs ℓ_v hne hL).imp id (hsh_ls ℓ_v)
  · rw [os_stateResOnlyFracSum_substSymB krate _ Ω _ F_loc F_anon F_abs ℓ_v σ_new σ_old hfresh]; exact hr ℓ_v hne hL

private theorem os_localSlots_substSymB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB' S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc (Ω.substSymB σ_new σ_old) := by
  have hslot : ∀ x s, Ω.getLocal? x = some s →
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x s ⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB' S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x (s.substSymB σ_new σ_old) := by
    intro x s hx
    unfold OwnLocalSlot
    by_cases hdg : x = 1 ∧ dropRoot?.isSome
    · simp only [ite_eq_left hdg]
      cases hdr : dropRoot? with
      | none => simp [hdr] at hdg
      | some cfg =>
        refine BI.sep_mono .rfl ?_
        unfold DropGlueRootSlot; refine BI.sep_mono .rfl (BI.sep_mono .rfl ?_)
        cases s with
        | dead _ => exact .rfl
        | live v =>
          cases v with
          | borrowMut ℓ v_in =>
            simp only [LocalSlot.substSymB, SymVal.substSymB]
            refine BI.sep_mono .rfl (BI.exists_mono fun v_llbc => BI.sep_mono .rfl ?_)
            have hfr_v : v_in.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc =>
              hfresh (Or.inl ⟨x, .borrowMut ℓ v_in, hx, by simpa [SymVal.containsSym] using os_val_containsSym_of_containsSymB v_in hc⟩)
            exact (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' (F_loc 1).atInner v_in cfg.innerSymTy v_llbc hfr_v).2
          | _ => simp only [LocalSlot.substSymB, SymVal.substSymB]; exact .rfl
    · simp only [ite_eq_right hdg]
      cases localTy? x <;> try exact .rfl
      cases localPty? x <;> try exact .rfl
      cases s with
      | dead _ => exact .rfl
      | live v =>
        simp only [LocalSlot.substSymB]
        refine BI.exists_mono fun _ => BI.exists_mono fun _ => BI.exists_mono fun _ =>
          BI.exists_mono fun _ => BI.exists_mono fun _ =>
          BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl ?_))
        have hfr_v : v.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc =>
          hfresh (Or.inl ⟨x, v, hx, os_val_containsSym_of_containsSymB v hc⟩)
        exact (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' (F_loc x) v _ (llbcLoc x) hfr_v).2
  unfold OwnLocalSlots; simp only [SymState.substSymB]
  iintro H
  iapply (BigSepL.bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old))).mpr
  rw [BigSepL.bigSepL_map]
  iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ p} hm =>
    hslot p.1 p.2 ((Ω.getLocal?_eq_some_iff_mem_toList p.1 p.2).mpr (List.mem_of_getElem? hm))) $$ H

private theorem os_anonSlots_substSymB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB' S γt anonTy? F_anon llbcAnon (Ω.substSymB σ_new σ_old) := by
  unfold OwnAnonSlots; simp only [SymState.substSymB]
  iintro H
  iapply (BigSepL.bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old))).mpr
  rw [BigSepL.bigSepL_map]
  iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ p} hm => by
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr (List.mem_of_getElem? hm)
    have hfr_v : p.2.containsSymB σ_new = false := Bool.eq_false_iff.mpr fun hc =>
      hfresh (Or.inr (Or.inl ⟨p.1, p.2, hu, os_val_containsSym_of_containsSymB p.2 hc⟩))
    unfold OwnAnonSlot; cases anonTy? p.1 with
    | none => exact .rfl
    | some τ_a => exact (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' (F_anon p.1) p.2 τ_a (llbcAnon p.1) hfr_v).2) $$ H

omit [LLBCBaseGS GF] in
private theorem os_charonWireCoherent_substSymB {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hw : CharonWireCoherent Ω innerOrigin ectx) (σ_new σ_old : SymId) :
    CharonWireCoherent (Ω.substSymB σ_new σ_old) innerOrigin ectx where
  outerPipeIn_backed C hC x hx := by
    simp only [SymState.substSymB, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    obtain ⟨P, hP, hp1, hp2⟩ := hw.outerPipeIn_backed C₀ hC₀ x hx; exact ⟨P.substSymB σ_new σ_old, List.mem_map_of_mem hP, hp1, hp2⟩
  innerIn_backed C hC o r τ hx := by
    simp only [SymState.substSymB, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    obtain ⟨hr1, hr2, hdisj⟩ := hw.innerIn_backed C₀ hC₀ o r τ hx
    exact ⟨hr1, hr2, hdisj.elim (fun ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb, hio, hgb⟩ => Or.inl
      ⟨P.substSymB σ_new σ_old, List.mem_map_of_mem hP, hp1, ℓ₀, v₀.substSymB σ_new σ_old, ty₀,
        List.mem_map.mpr ⟨.borrowMut ℓ₀ v₀, he_p, rfl⟩, by rw [os_absBorrowMutPointeeTy?_substSymB]; exact hpt, htb, hio, hgb⟩)
      (fun ⟨M, hM, hm1, hm2⟩ => Or.inr ⟨M.substSymB σ_new σ_old, List.mem_map_of_mem hM, hm1, hm2⟩)⟩
  innerOut_backed P hP o r τ hx := by
    simp only [SymState.substSymB, List.mem_map] at hP; rcases hP with ⟨P₀, hP₀, rfl⟩
    obtain ⟨hr1, hr2, hdisj⟩ := hw.innerOut_backed P₀ hP₀ o r τ hx
    exact ⟨hr1, hr2, hdisj.elim (fun ⟨Al, hAl, hal1, ℓ₀, ty_in, hm_al, htb, hio, hgb⟩ => Or.inl
      ⟨Al.substSymB σ_new σ_old, List.mem_map_of_mem hAl, hal1, ℓ₀, ty_in, List.mem_map.mpr ⟨.loanMut ℓ₀ ty_in, hm_al, rfl⟩, htb, hio, hgb⟩)
      (fun ⟨M, hM, hm1, hm2⟩ => Or.inr ⟨M.substSymB σ_new σ_old, List.mem_map_of_mem hM, hm1, hm2⟩)⟩
  loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq r τ₁ τ₂ hg1 hg2 := by
    simp only [SymState.substSymB, List.mem_map] at hA₁ hA₂; rcases hA₁ with ⟨A₁₀, hA₁₀, rfl⟩; rcases hA₂ with ⟨A₂₀, hA₂₀, rfl⟩
    simp only [RegionAbs.substSymB, List.mem_map] at hm1 hm2; rcases hm1 with ⟨e₁, he₁, heq1⟩; rcases hm2 with ⟨e₂, he₂, heq2⟩
    cases e₁ <;> simp [AbsProjEntry.substSymB] at heq1; cases e₂ <;> simp [AbsProjEntry.substSymB] at heq2
    exact hw.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ (heq1.1 ▸ heq1.2 ▸ he₁) A₂₀ hA₂₀ ℓ₂ ty₂ (heq2.1 ▸ heq2.2 ▸ he₂) heq r τ₁ τ₂ hg1 hg2
  borrowMut_origin_inj A hA hcan ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne := by
    simp only [SymState.substSymB, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
    simp only [RegionAbs.substSymB, List.mem_map] at hm1 hm2; rcases hm1 with ⟨e₁, he₁, heq1⟩; rcases hm2 with ⟨e₂, he₂, heq2⟩
    cases e₁ with | borrowMut _ _ => _ | _ => simp [AbsProjEntry.substSymB] at heq1
    cases e₂ with | borrowMut _ _ => _ | _ => simp [AbsProjEntry.substSymB] at heq2
    simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq1 heq2; rcases heq1 with ⟨rfl, rfl⟩; rcases heq2 with ⟨rfl, rfl⟩
    rw [os_absBorrowMutPointeeTy?_substSymB] at hpt1 hpt2; exact hw.borrowMut_origin_inj A₀ hA₀ hcan _ _ ty₁ he₁ hpt1 htb1 _ _ ty₂ he₂ hpt2 htb2 hne
  innerOut_unsplit_complete_exact Ao hAo ℓ ty_in hm htb r τ hr hreg hgb hP := by
    simp only [SymState.substSymB, List.mem_map] at hAo; rcases hAo with ⟨Ao₀, hAo₀, rfl⟩
    simp only [RegionAbs.substSymB, List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩; cases e <;> simp [AbsProjEntry.substSymB] at heq
    rcases hP with ⟨P₀', hPo', hp, hr₀⟩; simp only [SymState.substSymB, List.mem_map] at hPo'; rcases hPo' with ⟨P₀, hPo, rfl⟩
    obtain ⟨Pt, hPt, hp1, hr1, hin1, hu1⟩ := hw.innerOut_unsplit_complete_exact Ao₀ hAo₀ ℓ ty_in (heq.1 ▸ heq.2 ▸ he) htb r τ hr hreg hgb ⟨P₀, hPo, hp, hr₀⟩
    exact ⟨Pt.substSymB σ_new σ_old, List.mem_map_of_mem hPt, hp1, hr1, hin1, hu1⟩
  innerIn_unreleased_complete_exact P hP hcan ℓ v₀ ty₀ hm hpt htb r τ hr hreg hgb hC := by
    simp only [SymState.substSymB, List.mem_map] at hP; rcases hP with ⟨P₀, hP₀, rfl⟩
    simp only [RegionAbs.substSymB, List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩
    cases e with | borrowMut _ _ => _ | _ => simp [AbsProjEntry.substSymB] at heq
    simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    rw [os_absBorrowMutPointeeTy?_substSymB] at hpt; rcases hC with ⟨C₀', hCo', hc, hr₀⟩
    simp only [SymState.substSymB, List.mem_map] at hCo'; rcases hCo' with ⟨C₀, hCo, rfl⟩
    obtain ⟨Ct, hCt, hc1, hr1, hin1, hu1⟩ := hw.innerIn_unreleased_complete_exact P₀ hP₀ hcan _ _ ty₀ he hpt htb r τ hr hreg hgb ⟨C₀, hCo, hc, hr₀⟩
    exact ⟨Ct.substSymB σ_new σ_old, List.mem_map_of_mem hCt, hc1, hr1, hin1, hu1⟩

private theorem os_val_hasLoanMutAt_substSymB_rev (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (ty : SymTy) :
    ∀ v : SymVal, SymValHasLoanMutAt ℓ ty (v.substSymB σ_new σ_old) → SymValHasLoanMutAt ℓ ty v := by
  intro v h; induction v using SymVal.ind with
  | loanMut _ _ => simpa [SymVal.substSymB] using h
  | box _ ih => simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih => simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
  | variant _ _ _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
  | array _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
  | slice _ fs ih => simp only [SymVal.substSymB, os_map_attach_substSymB] at h; cases h with | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
  | symB _ _ => simp only [SymVal.substSymB] at h; split at h <;> cases h
  | _ => simp only [SymVal.substSymB] at h; cases h

omit [LLBCBaseGS GF] in
private theorem os_unsizeReadyInv_substSymB {ctx : PolyTyCtx Eff krate fd}
    {slotRes slotRes' : SlotResMap ctx GF} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω : SymState} (σ_new σ_old : SymId) (hsr : ∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ))
    (h : UnsizeReadyInv ctx slotRes L U Ω) : UnsizeReadyInv ctx slotRes' L U (Ω.substSymB σ_new σ_old) := by
  have hall_sub : ∀ ℓ ∈ (Ω.substSymB σ_new σ_old).allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    have hcl : ∀ v : SymVal, (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := fun v => by
      induction v using SymVal.ind with
      | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [SymVal.substSymB, SymVal.containsLoan]
      | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [SymVal.substSymB, SymVal.containsLoan, ih]
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        apply Bool.eq_iff_iff.mpr; rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
        exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, ih f hf ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, ih f hf ▸ hc⟩⟩
      | symB _ _ => simp only [SymVal.substSymB, SymVal.containsLoan]
      | _ => simp [SymVal.substSymB, SymVal.containsLoan]
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | hst | ⟨A', hA', hc⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, (hcl v) ▸ hc⟩
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, (hcl v) ▸ hc⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.substSymB_getStaticLoan?] using hst)))
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.containsLoan, RegionAbs.substSymB, List.mem_map, List.any_eq_true] at hc; rcases hc with ⟨e', ⟨e, he, rfl⟩, hce⟩
      refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
      cases e with
      | loanMut _ _ | borrowShr _ _ | borrowMut _ _ | loanShr _ _ =>
        simpa [AbsProjEntry.substSymB, AbsProjEntry.containsLoan, hcl] using hce
      | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoan] at hce
  have hmut_sub : ∀ ℓ ty, hasLoanMutAt (Ω.substSymB σ_new σ_old) ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with ⟨x, v', hx, hv⟩ | ⟨u, v', hu, hv⟩ | ⟨A', hA', e', he', hsub⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, os_val_hasLoanMutAt_substSymB_rev σ_new σ_old ℓ ty v hv⟩
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv', rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv', os_val_hasLoanMutAt_substSymB_rev σ_new σ_old ℓ ty v hv⟩)
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩); cases e with
      | loanMut _ _ =>
        rcases hsub with heq | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
        · exact Or.inl heq
        · cases heq
        · cases heq
      | borrowMut _ v₀ =>
        rcases hsub with heq | ⟨_, _, heq, hs⟩ | ⟨_, _, heq, _⟩
        · cases heq
        · simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨_, v₀, rfl, os_val_hasLoanMutAt_substSymB_rev σ_new σ_old ℓ ty v₀ hs⟩)
        · cases heq
      | loanShr _ v₀ =>
        rcases hsub with heq | ⟨_, _, heq, _⟩ | ⟨_, _, heq, hs⟩
        · cases heq
        · cases heq
        · simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr ⟨_, v₀, rfl, os_val_hasLoanMutAt_substSymB_rev σ_new σ_old ℓ ty v₀ hs⟩)
      | _ => rcases hsub with heq | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;> cases heq
  refine ⟨fun ℓ e₁ e₂ len ⟨ha, ℓ_a, e_a, l_a, hma, heqL⟩ => ?_, fun ℓ_a e_a l_a hma hU A' hA' => ?_,
    fun ℓ e_a l_a n hma hU => h.2.2.1 ℓ e_a l_a n (hmut_sub _ _ hma) hU, fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 heq => h.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_sub _ _ h1) (hmut_sub _ _ h2) heq⟩
  · rw [hsr ℓ]; exact h.1 ℓ e₁ e₂ len ⟨hall_sub ℓ ha, ℓ_a, e_a, l_a, hmut_sub _ _ hma, heqL⟩
  · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    refine ⟨fun ℓ' ty' e_sl hm hsl => ?_, fun ℓ' v' τ e_sl hm hpt hsl => ?_⟩
    · simp only [RegionAbs.substSymB, List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩; cases e <;> simp [AbsProjEntry.substSymB] at heq
      exact (h.2.1 ℓ_a e_a l_a (hmut_sub _ _ hma) hU A hA).1 ℓ' ty' e_sl (heq.1 ▸ heq.2 ▸ he) hsl
    · simp only [RegionAbs.substSymB, List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩
      cases e with | borrowMut _ _ => _ | _ => simp [AbsProjEntry.substSymB] at heq
      simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rw [os_absBorrowMutPointeeTy?_substSymB] at hpt; exact (h.2.1 ℓ_a e_a l_a (hmut_sub _ _ hma) hU A hA).2 _ _ τ e_sl he hpt hsl

private theorem os_localLedger_substSymB_full
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω₁ Ω₂ : SymState}
    {F_loc₁ F_loc₂ : LocalId → BorShrFracMap} {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac} {cs₁ cs₂ : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L₁ Γ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁)
    (σ_new σ_old : SymId)
    (tr : ∀ e ∈ l.entries, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂)
    (hroot : ∀ e he, (tr e he).ℓ_root = e.ℓ_root)
    (hret : ∀ e he, (tr e he).retTok = e.retTok)
    (hcov : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → SymHoleHostedLoanShr Ω₁ ℓ_r)
    (hsnap : ∀ e he, (tr e he).snap = e.snap.substSymB σ_new σ_old) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L₂ Γ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂,
      (l.inv ⊢@{IProp GF} l'.inv) ∧
      l'.entries.map (·.snap) = l.entries.map (fun e => e.snap.substSymB σ_new σ_old) ∧
      (∀ e' ∈ l'.entries, ∃ e, ∃ he : e ∈ l.entries, e' = tr e he) := by
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) := by
    apply List.ext_getElem (by simp [entries']); intro i h1 h2; simp [entries', hroot]
  have hmap_sn : entries'.map (·.snap) = l.entries.map (fun e => e.snap.substSymB σ_new σ_old) := by
    apply List.ext_getElem (by simp [entries']); intro i h1 h2; simp [entries', hsnap]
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
      isplitl [He]; { rw [hr e (.head _)]; iexact He }
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx))); iexact Hes
  have hcov' : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → ∃ e ∈ entries', e.ℓ_root = ℓ_r := fun ℓ_r hr => by
    obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov ℓ_r hr)
    exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, hroot e he⟩
  refine ⟨{ entries := entries', nodupRoot := hmap ▸ l.nodupRoot, covers := hcov' }, hinv, hmap_sn, fun e' he' => ?_⟩
  simp only [entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
  rcases he' with ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩

/-- Full-state `substSymB` preservation over Phase-2 `CharonStateInterpBody` (preserving 9-field
    `{extPin}` and all 20 conjuncts). -/
theorem CharonStateInterpBody_substSymB_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {σ_new σ_old : SymId}
    (hfresh : Ω.SymFresh σ_new)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old))
    (hcomp_fr : σ_new ∉ wit.complSyms)
    (hevac : ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false)
    (hfr_absSide : ∀ s ∈ wit.absShrSide.entries, s.snap.containsSymB σ_new = false)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin (Ω.substSymB σ_new σ_old) wit.L wit.S (wit.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
        wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let Γ_symB' := match wit.Γ_symB.get? σ_old with
      | some e => wit.Γ_symB.insert σ_new e | none => wit.Γ_symB.erase σ_new
    let Γ_symB_free' := match wit.Γ_symB_free.get? σ_old with
      | some e => wit.Γ_symB_free.insert σ_new e | none => wit.Γ_symB_free.erase σ_new
    let vals_symB' : SymValEnv sc.ctx :=
      { wit.vals_symB with sym := fun s τ => if s == σ_new then env_exec.vals σ_old τ else wit.vals_symB s τ }
    let env' := (env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substSymB σ_new σ_old) env',
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = Γ_symB' ∧
          wit'.vals_symB = vals_symB' ∧
          wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.F_abs = wit.F_abs ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.Γ_symB_free = Γ_symB_free' ∧
          wit'.slotRes = wit.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old) ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.complSyms = wit.complSyms ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.extShrLoans = wit.extShrLoans ∧
          wit'.callShrBag.wands.map (fun w => (w.retLoans, w.retCollected, w.parkedIn)) =
            wit.callShrBag.wands.map (fun w => (w.retLoans, w.retCollected, w.parkedIn)) ∧
          (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
            wit.slotResWit = some w →
            ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes,
              wit'.slotResWit = some w' ∧ w'.loanOrig? = w.loanOrig? ∧
              (∀ o r, w'.placePin (.loanInner o r) = w.placePin (.loanInner o r)) ∧
              (∀ σ r, w'.placePin (.proj σ r) = w.placePin ((BackSlotKey.proj σ r).swapSym σ_new σ_old)) ∧
              w'.loanResKind = w.loanResKind)⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substSymB σ_new σ_old) env' wit' extPin := by
  intro Γ_symB' Γ_symB_free' vals_symB' env'
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  let slotRes' := wit.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)
  have hΓB_new : Γ_symB'.get? σ_new = wit.Γ_symB.get? σ_old := by
    dsimp only [Γ_symB']; cases wit.Γ_symB.get? σ_old with
    | none => exact os_symB_get?_erase_self _ _
    | some _ => exact SymBValEnv.get?_insert_self _ _ _
  have hΓB_ne : ∀ s, s ≠ σ_new → Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hne => by
    dsimp only [Γ_symB']; cases wit.Γ_symB.get? σ_old with
    | none => exact os_symB_get?_erase_ne _ hne
    | some _ => exact SymBValEnv.get?_insert_ne _ hne _
  have hΓB' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = wit.Γ_symB.get? s := fun s hne => by
    by_cases hso : s = σ_old
    · subst hso; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new
    · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte]; exact hΓB_ne s hne
  have hΓB_comp : ∀ s ∈ wit.complSyms, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
    hΓB_ne s (fun heq => hcomp_fr (heq ▸ hs))
  have hΓBf' : ∀ s, s ≠ σ_new → Γ_symB_free'.get? (if s == σ_old then σ_new else s) = wit.Γ_symB_free.get? s := fun s hne => by
    by_cases hso : s = σ_old
    · subst s; simp only [beq_self_eq_true, ↓reduceIte]; dsimp only [Γ_symB_free']
      cases wit.Γ_symB_free.get? σ_old with
      | none => exact os_symB_get?_erase_self _ _
      | some _ => exact SymBValEnv.get?_insert_self _ _ _
    · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte]; dsimp only [Γ_symB_free']
      cases wit.Γ_symB_free.get? σ_old with
      | none => exact os_symB_get?_erase_ne _ hne
      | some _ => exact SymBValEnv.get?_insert_ne _ hne _
  have hmem_old : ∀ {τ'}, SymStateContainsEnvSymBTy Ω σ_old τ' → σ_old ∈ Ω.allSyms := fun hm =>
    os_containsSymB_implies_mem_allSyms <| match hm with
      | Or.inl ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hv⟩
      | Or.inr (Or.inl ⟨u, v, hu, hv⟩) => Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hv⟩)
      | Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ, v, hm, hv⟩⟩) =>
        Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ v, hm, os_containsSymB_of_symValContains hv⟩)
      | Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ, sn, hm, hv⟩⟩) =>
        Or.inr (Or.inr ⟨A, hA, .loanShr ℓ sn, hm, os_containsSymB_of_symValContains hv⟩)
  have hvs_sync : ∀ τ' (a' : sc.ctx.carrier τ'), SymStateContainsEnvSymBTy Ω σ_old τ' →
      wit.vals_symB σ_old τ' = some a' → env_exec.vals σ_old τ' = some a' := fun τ' a' hm hget => by
    rw [← hsbLeaf.1 σ_old (hmem_old hm) τ']; exact hget
  have hvs_arr : ∀ elemTy' len (a' : sc.ctx.carrier (.array elemTy' len)),
      SymStateContainsEnvSymBTy Ω σ_old (.slice elemTy') →
      wit.vals_symB σ_old (.array elemTy' len) = some a' → env_exec.vals σ_old (.array elemTy' len) = some a' := fun el len a' hm hget => by
    rw [← hsbLeaf.1 σ_old (hmem_old hm) (.array el len)]; exact hget
  have hcoh' := os_symEnvCoherence_substSymB hcoh hfresh hevac hvs_sync hvs_arr
  have hinj' : ExtRootLoanMapInj sc.ext (Ω.substSymB σ_new σ_old) sc.sglob wit.L :=
    os_extRootLoanMapInj_substSymB hinj σ_new σ_old
  have henv_vals : env'.vals = env_exec.vals.copyKey σ_new σ_old := by
    dsimp only [env', SymExecEnv.renameSymBKey, SymExecEnv.copySymBindings, SymExecEnv.withVals]; split <;> rfl
  have henv_new : ∀ τ₀, env'.vals σ_new τ₀ = env_exec.vals σ_old τ₀ := fun τ₀ => by
    rw [henv_vals]; simp [SymValEnv.copyKey_sym]
  have henv_ne : ∀ σ, σ ≠ σ_new → env'.vals σ = env_exec.vals σ := fun σ hne => by
    rw [henv_vals]; funext τ₀; simp [SymValEnv.copyKey_sym, beq_false_of_ne hne]
  have hstat_env : env'.vals.stat = env_exec.vals.stat := by rw [henv_vals]; rfl
  have hio_env : env'.innerOrigin = env_exec.innerOrigin := by
    dsimp only [env', SymExecEnv.renameSymBKey, SymExecEnv.copySymBindings, SymExecEnv.withVals]; split <;> rfl
  have hvs_new : ∀ τ₀, vals_symB' σ_new τ₀ = env'.vals σ_new τ₀ := fun τ₀ => by
    rw [henv_new]
    change (if σ_new == σ_new then env_exec.vals σ_old τ₀ else wit.vals_symB σ_new τ₀) = env_exec.vals σ_old τ₀
    simp
  have hvs_ne : ∀ σ, σ ≠ σ_new → vals_symB' σ = wit.vals_symB σ := fun σ hne => by
    funext τ₀
    change (if σ == σ_new then env_exec.vals σ_old τ₀ else wit.vals_symB σ τ₀) = wit.vals_symB σ τ₀
    simp [beq_false_of_ne hne]
  have hfr_led : ∀ e ∈ wit.ledger.entries, e.snap.containsSymB σ_new = false := fun e _ => by
    obtain ⟨h, hr⟩ := e.hosted
    have hfr := os_readTarget_read?_symFresh hfresh (t := .symHole h) rfl hr
    exact Bool.eq_false_iff.mpr fun hc => by
      have hc' := os_val_containsSym_of_containsSymB e.snap hc
      rw [hfr] at hc'; cases hc'
  have hsum_eq := fun ℓ_p => os_stateShrFracSumPhys_substSymB wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB Γ_symB' wit.L
    wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms σ_new σ_old hfresh hcomp_fr hΓB' hΓB_comp
  have hsym_eq := fun ℓ_r => os_stateShrFracSumPhys_substSymB (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB Γ_symB' id
    wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms σ_new σ_old hfresh hcomp_fr hΓB' hΓB_comp
  obtain ⟨ledger', hLed, hsn_led, hled_entries⟩ := os_localLedger_substSymB_full wit.ledger σ_new σ_old
    (fun e he =>
      { ℓ_root := e.ℓ_root, snap := e.snap.substSymB σ_new σ_old, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := let ⟨h, hr⟩ := e.hosted; ⟨os_holeSubstSymB σ_new σ_old h, by
          simpa [SymVal.substSymB] using os_hole_read?_substSymB Ω σ_new σ_old h (.loanShr e.ℓ_root e.snap) hr⟩
        hL := e.hL, hS := e.hS
        hsnap_noLoans := (os_substSymB_preserves_val_props σ_new σ_old e.snap).1.trans e.hsnap_noLoans
        hsnap_noBdp := (os_boxDerefPtrPlacesInVal_substSymB σ_new σ_old e.snap).trans e.hsnap_noBdp
        howns_noBor := fun hown => (os_substSymB_preserves_val_props σ_new σ_old e.snap).2.1.trans (e.howns_noBor hown)
        hsum := by rw [hsum_eq e.ℓ_phys]; exact e.hsum
        hshadow := os_rootShrShadowed_substSymB sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB Γ_symB' wit.L
          wit.F_loc wit.F_anon wit.F_abs e.ℓ_root e.ℓ_phys wit.complSyms σ_new σ_old hfresh hcomp_fr hΓB' hΓB_comp e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' =>
          (e.ownSnapToFrac v').trans (os_ownValLoanFrac_substSymB sc.env wit.L wit.Γ wit.Γ_symB Γ_symB'
            wit.S γt σ_new σ_old hΓB' e.F_snap e.snap e.τ_snap v' (hfr_led e he)).2 })
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ ⟨h', sn', hr'⟩ => by
      obtain ⟨h, v, hr, _, hw⟩ := os_hole_read?_substSymB_rev hr'
      cases v <;> simp only [SymVal.substSymB] at hw <;> try contradiction
      rename_i ℓ₀ sn₀; injection hw with hℓ _; subst hℓ; exact ⟨h, sn₀, hr⟩)
    (fun _ _ => rfl)
  obtain ⟨absLedger', hAbsLed, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := Γ_symB') (S₂ := wit.S) (Ω₂ := Ω.substSymB σ_new σ_old)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A', hA', sn', hs'⟩ => by
      simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at hs'; rcases hs' with ⟨e, he, heq⟩
      cases e <;> simp [AbsProjEntry.substSymB] at heq
      exact ⟨A, hA, _, heq.1 ▸ he⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A, hA, hid, sn, hs⟩ := e.hosted
      ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, hid, sn.substSymB σ_new σ_old, List.mem_map.mpr ⟨.loanShr e.ℓ_root sn, hs, rfl⟩⟩)
    (fun e _ A' hA' hid hc q hlk => by
      simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      exact e.hq_tot A hA hid hc q hlk)
    (fun e _ => congrArg (· + _) (hsym_eq e.ℓ_root))
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω.substSymB σ_new σ_old).crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by
        rw [crateStaticView_substSymB, SymState.substSymB_getStaticLoan?]
        exact wit.statRes.inView x hx
      covers := fun ℓ τ hs => wit.statRes.covers ℓ τ (by simpa [crateStaticView_substSymB, SymState.substSymB_getStaticLoan?] using hs) }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω.substSymB σ_new σ_old)
    (fun ℓ symTy hs _ => by simpa [SymState.substSymB_getStaticLoan?] using hs)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => by rw [hstat_env]; exact e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂ (by rwa [hstat_env] at h1) (by rwa [hstat_env] at h2))
  have hsb_rev : ∀ σ, (Ω.substSymB σ_new σ_old).containsSymB σ → Ω.containsSymB (if σ == σ_new then σ_old else σ) :=
    fun _ => os_substSymB_containsSymB_rev hfresh
  have hpin_all' : AllShrRefLoansPinned (Ω.substSymB σ_new σ_old) Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v' hx ℓ hlr => ?_, fun u v' hu ℓ hlr => ?_, fun A' hA' e' he' ℓ hlr => ?_, fun σ e hc hg => ?_, fun sn' hsn' ℓ hlr => ?_⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; rw [(os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ v).1, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ v).2] at hlr; exact hpin_all.1 x v hsl ℓ hlr
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩
      rw [(os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ v).1, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ v).2] at hlr; exact hpin_all.2.1 u v hv ℓ hlr
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      cases e with
      | loanShr ℓ₀ sn => simp only [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ sn).1, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ sn).2] at hlr; exact hpin_all.2.2.1 A hA (.loanShr ℓ₀ sn) he ℓ hlr
      | borrowMut ℓ₀ v => simp only [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ v).1, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ v).2] at hlr; exact hpin_all.2.2.1 A hA (.borrowMut ℓ₀ v) he ℓ hlr
      | borrowShr ℓ₀ ty₀ => exact hpin_all.2.2.1 A hA (.borrowShr ℓ₀ ty₀) he ℓ hlr
      | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at hlr
    · rcases hc with hcΩ | hcc
      · have h0 := hsb_rev σ hcΩ; by_cases hsn : σ = σ_new
        · subst hsn; simp only [beq_self_eq_true, ↓reduceIte] at h0; exact hpin_all.2.2.2.1 σ_old e (Or.inl h0) (hΓB_new.symm.trans hg)
        · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte] at h0; exact hpin_all.2.2.2.1 σ e (Or.inl h0) ((hΓB_ne σ hsn).symm.trans hg)
      · exact hpin_all.2.2.2.1 σ e (Or.inr hcc) ((hΓB_comp σ hcc).symm.trans hg)
    · rw [hsn_led, List.mem_map] at hsn'; rcases hsn' with ⟨e_led, he_led, rfl⟩
      rw [(os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ e_led.snap).1, (os_substSymB_containsLoanShr_res_iff σ_new σ_old ℓ e_led.snap).2] at hlr; exact hpin_all.2.2.2.2 e_led.snap (List.mem_map_of_mem he_led) ℓ hlr
  have hsym_val_rev : ∀ (s : SymId) (v : SymVal), (v.substSymB σ_new σ_old).containsSym s = true → s = σ_new ∨ v.containsSym s = true := fun s v h => by
    induction v using SymVal.ind with
    | sym _ _ => right; simpa [SymVal.substSymB, SymVal.containsSym] using h
    | symB _ _ =>
      simp only [SymVal.substSymB, SymVal.containsSym, beq_iff_eq] at h
      split at h
      · exact Or.inl h
      · right; simp [SymVal.containsSym, h]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.containsSym] using ih (by simpa [SymVal.substSymB, SymVal.containsSym] using h)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
      rcases h with ⟨_, ⟨f, hf, rfl⟩, hc'⟩; exact (ih f hf hc').imp id fun h' => by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h'⟩
    | _ => simp [SymVal.substSymB, SymVal.containsSym] at h
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω.substSymB σ_new σ_old) wit.Γ Γ_symB' vals_symB' env' := by
    have hall_sub : ∀ s ∈ (Ω.substSymB σ_new σ_old).allSyms, s = σ_new ∨ s ∈ Ω.allSyms := fun s hs => by
      by_cases hsn : s = σ_new
      · exact Or.inl hsn
      · right; rw [mem_allSyms_iff_containsSym] at hs ⊢; rcases hs with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | ⟨A', hA', hAc⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx; rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v => simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq; exact Or.inl ⟨x, v, hsl, (hsym_val_rev s v hc).resolve_left hsn⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu; rcases hu with ⟨v, hv, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv, (hsym_val_rev s v hc).resolve_left hsn⟩)
        · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; simp only [RegionAbs.containsSym, RegionAbs.substSymB, List.mem_map, List.any_eq_true] at hAc; rcases hAc with ⟨e', ⟨e, he, rfl⟩, hce⟩
          refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩); cases e with
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp only [AbsProjEntry.substSymB, AbsProjEntry.containsSym] at hce ⊢
            split at hce
            · simp only [beq_iff_eq] at hce; exact absurd hce hsn
            · exact hce
          | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.substSymB, AbsProjEntry.containsSym] using (hsym_val_rev s v hce).resolve_left hsn
          | _ => simp [AbsProjEntry.substSymB, AbsProjEntry.containsSym] at hce
    have hbind_ne : ∀ {s : SymId} {τ₀ : SymTy}, s ≠ σ_new → SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB s τ₀ → SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ vals_symB' s τ₀ := fun {s τ₀} hne hbc => by
      rcases hbc with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, by rw [congrFun (hvs_ne s hne)]; exact hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, by rw [congrFun (hvs_ne s hne)]; exact hsl, by rw [congrFun (hvs_ne s hne)]; exact harr, hl, hc, hrel⟩
    refine ⟨fun s hs τ₀ => ?_, fun ℓ ty₀ hst => by rw [SymState.substSymB_getStaticLoan?] at hst; rw [hstat_env]; exact hsbLeaf.2.1 ℓ ty₀ hst, fun σ e hc' hg' => ?_⟩
    · rcases hall_sub s hs with rfl | hsΩ
      · exact hvs_new τ₀
      · have hne : s ≠ σ_new := fun heq => hfresh (heq ▸ (mem_allSyms_iff_containsSym Ω s).mp hsΩ); rw [congrFun (hvs_ne s hne), congrFun (henv_ne s hne)]; exact hsbLeaf.1 s hsΩ τ₀
    · have hΩ := hsb_rev σ hc'
      have hg : wit.Γ_symB.get? (if σ == σ_new then σ_old else σ) = some e := by
        by_cases hsn : σ = σ_new
        · subst hsn; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new.symm.trans hg'
        · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte]; exact (hΓB_ne σ hsn).symm.trans hg'
      have hb0 := hsbLeaf.2.2 _ e hΩ hg; have he_fr := hevac _ e hg
      exact ⟨fun s τ₀ hs => hbind_ne (fun heq => by subst heq; have hc := os_containsSym_of_symValContains hs; rw [he_fr.1] at hc; cases hc) (hb0.1 s τ₀ hs),
        fun s τ₀ hs => hbind_ne (fun heq => by subst heq; have hc := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hs; rw [he_fr.2] at hc; cases hc) (hb0.2 s τ₀ hs)⟩
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret e he
  let localShrSide' := wit.localShrSide.substSymB σ_new σ_old
  have hlocSide' : localShrSide'.Covers ledger' (some wit.callShrBag.addrPins) := LocalShrSidecar.Covers.substSymB hlocSide σ_new σ_old fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'
    exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  let Γ_sb_tr : ∀ s ∈ wit.absShrSide.entries, SymBValEnv := fun s _ => match s.Γ_symB₀.get? σ_old with | some e => s.Γ_symB₀.insert σ_new e | none => s.Γ_symB₀.erase σ_new
  have hΓ_sb' : ∀ s (hs : s ∈ wit.absShrSide.entries) σ, σ ≠ σ_new → (Γ_sb_tr s hs).get? (if σ == σ_old then σ_new else σ) = s.Γ_symB₀.get? σ := fun s hs σ hne => by
    dsimp only [Γ_sb_tr]; by_cases hso : σ = σ_old
    · subst σ; simp only [beq_self_eq_true, ↓reduceIte]
      cases s.Γ_symB₀.get? σ_old with
      | none => exact os_symB_get?_erase_self _ _
      | some _ => exact SymBValEnv.get?_insert_self _ _ _
    · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte]
      cases s.Γ_symB₀.get? σ_old with
      | none => exact os_symB_get?_erase_ne _ hne
      | some _ => exact SymBValEnv.get?_insert_ne _ hne _
  let absShrSide' := wit.absShrSide.substSymB σ_new σ_old Γ_sb_tr hΓ_sb' hfr_absSide
  have habsSide' : absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) := by
    have hcov0 := AbsShrSidecar.Covers.substSymB habsSide σ_new σ_old Γ_sb_tr hΓ_sb' hfr_absSide
    refine ⟨fun p' hp' => ?_, hcov0.2⟩
    simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
    obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
    obtain ⟨s, hs, a1, a2, a3, a4⟩ := hcov0.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
    exact ⟨s, hs, a1.trans h1.symm, a2.trans h2.symm, a3.trans h3.symm, a4.trans h4.symm⟩
  have hsymBFree' : CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB_free' wit.callShrBag := by
    have heq_sb : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ => (hsymBFree.2.2 σ).1 fun s hs => False.elim (by rw [hsymBFree.1] at hs; cases hs)
    refine ⟨hsymBFree.1, hsymBFree.2.1, fun σ => ⟨fun _ => ?_, fun s hs => False.elim (by rw [hsymBFree.1] at hs; cases hs)⟩⟩
    dsimp only [Γ_symB_free', Γ_symB']; rw [heq_sb σ_old]
    cases wit.Γ_symB.get? σ_old with
    | none =>
      by_cases hsn : σ = σ_new
      · subst hsn; rw [os_symB_get?_erase_self, os_symB_get?_erase_self]
      · rw [os_symB_get?_erase_ne _ hsn, os_symB_get?_erase_ne _ hsn, heq_sb σ]
    | some _ =>
      by_cases hsn : σ = σ_new
      · subst hsn; rw [SymBValEnv.get?_insert_self, SymBValEnv.get?_insert_self]
      · rw [SymBValEnv.get?_insert_ne _ hsn, SymBValEnv.get?_insert_ne _ hsn, heq_sb σ]
  have hfAbsFree' := os_fAbsFreeCoherent_substSymB σ_new σ_old hfAbsFree
  have hwire' := os_charonWireCoherent_substSymB hwire σ_new σ_old
  have huns' := os_unsizeReadyInv_substSymB σ_new σ_old (fun _ => rfl) huns
  have Hdag_ins :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω (env_exec.copySymBindings σ_new σ_old) := by
    unfold InterpAbsDag OwnAbsDagEntry InterpAbsDagWand; exact .rfl
  have hdag_step :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω (env_exec.copySymBindings σ_new σ_old) ⊢@{IProp GF}
      ∃ slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes'),
        ⌜∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
          wit.slotResWit = some w →
          ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes',
            slotResWit' = some w' ∧ w'.loanOrig? = w.loanOrig? ∧
            (∀ o r, w'.placePin (.loanInner o r) = w.placePin (.loanInner o r)) ∧
            (∀ σ r, w'.placePin (.proj σ r) = w.placePin ((BackSlotKey.proj σ r).swapSym σ_new σ_old)) ∧
            w'.loanResKind = w.loanResKind⌝ ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          slotRes' wit.U wit.ectx wit.edges wit.F_abs (Ω.substSymB σ_new σ_old) env' := by
    cases hw : wit.slotResWit with
    | none =>
      refine (InterpAbsDag_renameSymBKey σ_new σ_old hfresh).trans ?_
      iintro Hdag'; iexists none; isplitr; { ipureintro; intro _ h; cases h }; iexact Hdag'
    | some w =>
      refine (InterpAbsDag_renameSymBKey_wit w σ_new σ_old hfresh).trans ?_
      iintro ⟨%⟨w', hw'_post⟩, Hdag'⟩; iexists (some w'); isplitr
      · ipureintro; intro _ hw₀; cases hw₀; exact ⟨w', rfl, hw'_post⟩
      · iexact Hdag'
  icases (Hdag_ins.trans hdag_step) $$ Hdag with ⟨%slotResWit', %hsrw_pres, Hdag'⟩
  have hdag_extract_sr :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        slotRes' wit.U wit.ectx wit.edges wit.F_abs (Ω.substSymB σ_new σ_old) env' ⊢@{IProp GF}
      ⌜SlotResEraseCoherent sc.ctx slotRes' wit.L wit.U (· ∈ (Ω.substSymB σ_new σ_old).allLoans)⌝ ∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        slotRes' wit.U wit.ectx wit.edges wit.F_abs (Ω.substSymB σ_new σ_old) env' := by
    unfold InterpAbsDag
    iintro ⟨#%⟨hwc', hwe', hEnv', hcoh_d', hmut_d', hsr_d', hfr_d', hio_d', hwu_d', hru_d'⟩, Hl⟩
    isplitr; · ipureintro; exact hsr_d'
    isplitr; · ipureintro; exact ⟨hwc', hwe', hEnv', hcoh_d', hmut_d', hsr_d', hfr_d', hio_d', hwu_d', hru_d'⟩
    iexact Hl
  icases hdag_extract_sr $$ Hdag' with ⟨%hsr_d', Hdag0''⟩
  ihave Hdag_fin := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hsr_d' $$ Hdag0''
  let opaqueSymBBag' := wit.opaqueSymBBag.map (OpaqueSymBEntry.renameSymB σ_new σ_old)
  let wit' : CharonStateWit sc γt (Ω.substSymB σ_new σ_old) env' :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := Γ_symB', vals_symB := vals_symB', S := wit.S, anonTy? := wit.anonTy?, anonApp? := wit.anonApp?,
      F_loc := wit.F_loc, F_anon := wit.F_anon, F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon,
      slotRes := slotRes', U := wit.U, ectx := wit.ectx, edges := wit.edges, shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil,
      loanTy? := wit.loanTy?, ledger := ledger', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned,
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned,
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes', extShrRetired := wit.extShrRetired,
      localShrSide := localShrSide', absShrSide := absShrSide', placePin := wit.placePin, slotResWit := slotResWit',
      Γ_symB_free := Γ_symB_free', F_abs_free := wit.F_abs_free, extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub,
      opaqueSymBBag := opaqueSymBBag' }
  have hp6' : CharonPass6Coh sc γt (Ω.substSymB σ_new σ_old) env' wit' :=
    { slotResWitSome := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hp6.slotResWitSome
        obtain ⟨w', hsw', _⟩ := hsrw_pres w hw; simp [wit', hsw']
      ledgerPolyCompat := fun e' he' => by
        obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun A' hA' ℓ' snap' hsn' s' hs' hsr' => by
        simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substSymB, List.mem_map] at hsn'; rcases hsn' with ⟨e_a, he_a, heq_a⟩
        cases e_a <;> simp only [AbsProjEntry.substSymB] at heq_a <;> try contradiction
        rename_i ℓ₀ snap₀; obtain ⟨rfl, rfl⟩ := AbsProjEntry.loanShr.inj heq_a
        dsimp only [wit', absShrSide', AbsShrSidecar.substSymB] at hs'
        rw [List.mem_map] at hs'; rcases hs' with ⟨⟨s₀, hs₀⟩, _, rfl⟩
        dsimp only [AbsShrSidecarEntry.substSymB] at hsr' ⊢
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ₀ snap₀ he_a s₀ hs₀ hsr'
        have hid_sn : snap₀.substSymB σ_new σ_old = snap₀ := (os_substSymB_preserves_val_props σ_new σ_old snap₀).2.2 hno_sb
        rw [hid_sn]; refine ⟨(congrArg (SymVal.substSymB σ_new σ_old) h1).trans hid_sn, hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := htop ht
        refine ⟨c1, c2, c3, c4, c5, fun σ hσ => ?_, c7⟩
        exfalso
        have hno_c : ∀ v : SymVal, v.hasNoSymB = true → v.containsSymB σ = false := by
          intro v; induction v using SymVal.ind with
          | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
          | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => intro h; exact ih (by simpa [SymVal.hasNoSymB] using h)
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
            rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
            exact Bool.not_eq_true _ ▸ ih f hf (by cases hb : f.hasNoSymB with | true => rfl | false => exfalso; exact h ⟨f, hf⟩ (List.mem_attach _ _) (by simp [hb]))
          | _ => intro _; simp [SymVal.containsSymB]
        rw [hno_c snap₀ hno_sb] at hσ; cases hσ
      endableFlatMut := fun A' hA' hce ℓ' v' ty' hm' hpt' hnb' hcar' => by
        simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substSymB, List.mem_map] at hm'; rcases hm' with ⟨e_a, he_a, heq_a⟩
        cases e_a <;> simp only [AbsProjEntry.substSymB] at heq_a <;> try contradiction
        rename_i ℓ₀ v₀; obtain ⟨rfl, rfl⟩ := AbsProjEntry.borrowMut.inj heq_a
        rw [os_absBorrowMutPointeeTy?_substSymB] at hpt'
        exact hp6.endableFlatMut A hA hce ℓ₀ v₀ ty' he_a hpt' hnb' hcar'
      opaqueBagCoh := by
        have hne_bag : ∀ e ∈ wit.opaqueSymBBag, e.σ ≠ σ_new := fun e he => by
          obtain ⟨_, ⟨h, hr⟩, _⟩ := hp6.opaqueBagCoh.2 e he
          exact os_hole_read?_symB_ne_fresh hfresh hr
        refine ⟨?_, fun e' he' => ?_⟩
        · dsimp only [wit', opaqueSymBBag']; rw [List.map_map]
          have hnd₀ := hp6.opaqueBagCoh.1
          suffices haux : ∀ (xs : List (OpaqueSymBEntry T sc.ctx GF)),
              (xs.map (·.σ)).Nodup → (∀ e ∈ xs, e.σ ≠ σ_new) →
              (xs.map (fun e => (OpaqueSymBEntry.renameSymB σ_new σ_old e).σ)).Nodup from
            haux wit.opaqueSymBBag hnd₀ hne_bag
          intro xs; induction xs with
          | nil => intro _ _; exact .nil
          | cons x xs ih =>
            intro hnd hne; rw [List.map_cons, List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun y hy => hne y (.tail _ hy))⟩
            rw [List.mem_map] at hm; rcases hm with ⟨y, hy, heq⟩
            dsimp only [OpaqueSymBEntry.renameSymB] at heq
            have hx_ne := hne x (.head _); have hy_ne := hne y (.tail _ hy)
            have hxy : y.σ = x.σ := by
              by_cases cy : y.σ = σ_old <;> by_cases cx : x.σ = σ_old
              · exact cy.trans cx.symm
              · simp [cy, cx] at heq; exact absurd heq.symm hx_ne
              · simp [cy, cx] at heq; exact absurd heq hy_ne
              · simpa [cy, cx] using heq
            exact hnd.1 (hxy ▸ List.mem_map_of_mem hy)
        · dsimp only [wit', opaqueSymBBag'] at he'; rw [List.mem_map] at he'
          rcases he' with ⟨e, he, rfl⟩
          obtain ⟨hid, ⟨h, hr⟩, huniq⟩ := hp6.opaqueBagCoh.2 e he
          have he_ne := hne_bag e he
          refine ⟨hid, ⟨os_holeSubstSymB σ_new σ_old h, by
            simpa [SymVal.substSymB, OpaqueSymBEntry.renameSymB] using
              os_hole_read?_substSymB Ω σ_new σ_old h (.symB e.σ (.adt e.id e.rs e.ts e.cs e.trs)) hr⟩,
            fun h' τ' hr' => ?_⟩
          obtain ⟨h₀, w₀, hr₀, rfl, hw₀⟩ := os_hole_read?_substSymB_rev hr'
          cases w₀ <;> simp only [SymVal.substSymB] at hw₀ <;> try contradiction
          rename_i s₀ τ₀; obtain ⟨hs_eq, rfl⟩ := SymVal.symB.inj hw₀
          have hs₀_ne := os_hole_read?_symB_ne_fresh hfresh hr₀
          dsimp only [OpaqueSymBEntry.renameSymB] at hs_eq
          have hs_same : s₀ = e.σ := by
            by_cases c1 : e.σ = σ_old <;> by_cases c2 : s₀ = σ_old
            · exact c2.trans c1.symm
            · simp [c1, c2] at hs_eq; exact absurd hs_eq.symm hs₀_ne
            · simp [c1, c2] at hs_eq; exact absurd hs_eq he_ne
            · simpa [c1, c2] using hs_eq.symm
          subst hs_same; rw [os_holeLLBCVal?_substSymB]; exact huniq h₀ τ' hr₀ }
  iexists wit'
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsrw_pres⟩
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨by rw [hio_env]; exact hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBFree', hfAbsFree', hp6', hExtPin hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iapply (os_localSlots_substSymB sc.env wit.L wit.Γ wit.Γ_symB Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω σ_new σ_old hfresh hΓB'); iexact Hloc
  isplitl [Han]; · iapply (os_anonSlots_substSymB sc.env wit.L wit.Γ wit.Γ_symB Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω σ_new σ_old hfresh hΓB'); iexact Han
  isplitl [Hpoly]; · iapply (OwnAnonPolyVals_substSymB sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω σ_new σ_old).mpr; iexact Hpoly
  isplitl [HanonMut]
  · iapply (AnonMutPayloads_substSymB sc.env sc.ctx sc.bridge wit.L γt (slotRes := wit.slotRes) (slotRes' := slotRes')
      wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? (placePin := wit.placePin) (placePin' := wit.placePin)
      (Ω := Ω) (env_exec := env_exec) (env_exec' := env') σ_new σ_old hfresh (fun _ _ _ => .rfl)
      (fun τ' _ => henv_new τ')
      (fun el len a' _ ha => by rw [henv_new]; exact ha)
      henv_ne hio_env (fun _ _ => rfl) wit.anonApp? wit.llbcAnon hstat_env)
    iexact HanonMut
  isplitr; · iapply BoxDerefPtrCoherence_substSymB; iexact Hbdp
  isplitl [Hdag_fin]; · dsimp only [wit']; irevert Hdag_fin; unfold InterpAbsDag; iintro ⟨%hp_d, Hl_d⟩; isplitr; { ipureintro; exact hp_d }; iexact Hl_d
  isplitl [HshrDag]; · iapply (os_interpAbsShrDagEager_substSymB σ_new σ_old hfresh hΓBf'); iexact HshrDag
  isplitl [Hbag]; · dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · dsimp only [wit']; iapply hLed; iexact Hled
  isplitl [HabsLed]; · dsimp only [wit']; iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · dsimp only [wit', statRes']; irevert Hstat; unfold StaticShrLoanReserve.inv; iintro Hstat; dsimp only; iexact Hstat
  isplitl [Hdyn]; · dsimp only [wit']; iapply hDyn; iexact Hdyn
  isplitl [Hcomp]; · iapply (ComplSymsTokBag_congr_env sc.env.krate γt wit.complSyms (fun s hs => (hΓB_comp s hs).symm) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)).1; iexact Hcomp
  isplitr; · iexact Hlb
  dsimp only [wit', opaqueSymBBag']
  iapply (CharonExtRetInv_congr (fun r hr _ => ⟨r, hr, rfl, rfl, rfl⟩) .rfl
    (by rw [BigSepL.bigSepL_map]; exact .rfl))
  iexact Hret

theorem CharonStateInterpBody_substSymB
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {σ_new σ_old : SymId}
    (hfresh : Ω.SymFresh σ_new)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old))
    (hcomp_fr : σ_new ∉ wit.complSyms)
    (hevac : ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false)
    (hfr_absSide : ∀ s ∈ wit.absShrSide.entries, s.snap.containsSymB σ_new = false) :
    let Γ_symB' := match wit.Γ_symB.get? σ_old with
      | some e => wit.Γ_symB.insert σ_new e | none => wit.Γ_symB.erase σ_new
    let Γ_symB_free' := match wit.Γ_symB_free.get? σ_old with
      | some e => wit.Γ_symB_free.insert σ_new e | none => wit.Γ_symB_free.erase σ_new
    let vals_symB' : SymValEnv sc.ctx :=
      { wit.vals_symB with sym := fun s τ => if s == σ_new then env_exec.vals σ_old τ else wit.vals_symB s τ }
    let env' := (env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substSymB σ_new σ_old) env',
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = Γ_symB' ∧
          wit'.vals_symB = vals_symB' ∧
          wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.F_abs = wit.F_abs ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.Γ_symB_free = Γ_symB_free' ∧
          wit'.slotRes = wit.slotRes.precomp (BackSlotKey.swapSym σ_new σ_old) ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.complSyms = wit.complSyms ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.extShrLoans = wit.extShrLoans ∧
          wit'.callShrBag.wands.map (fun w => (w.retLoans, w.retCollected, w.parkedIn)) =
            wit.callShrBag.wands.map (fun w => (w.retLoans, w.retCollected, w.parkedIn)) ∧
          (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
            wit.slotResWit = some w →
            ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes,
              wit'.slotResWit = some w' ∧ w'.loanOrig? = w.loanOrig? ∧
              (∀ o r, w'.placePin (.loanInner o r) = w.placePin (.loanInner o r)) ∧
              (∀ σ r, w'.placePin (.proj σ r) = w.placePin ((BackSlotKey.proj σ r).swapSym σ_new σ_old)) ∧
              w'.loanResKind = w.loanResKind)⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substSymB σ_new σ_old) env' wit' :=
  CharonStateInterpBody_substSymB_withExtPin sc γt γf fr Ω env_exec wit hfresh hwf'
    hcomp_fr hevac hfr_absSide (fun _ _ _ _ _ _ _ _ _ _ => True) (fun h => h)

/-- Zero-premise sealed `substSymB` over `CharonStateInterp` with 9-field `{extPin}`
    (internally composes `evacuateComplSym`, `evacuateFreshSyms`, and `evacuateAbsShrSideSym_withExtPin`
    so callers supply ZERO `wit`-internal freshness premises). -/
theorem CharonStateInterp_substSymB_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ_new σ_old : SymId}
    (hfresh : Ω.SymFresh σ_new)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
        (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
        (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
        (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
        (extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin (Ω.substSymB σ_new σ_old) L S (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
        U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old)
        ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old) extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_evacuateComplSym sc γt γf fr Ω env_exec wit hfresh extPin).trans ?_
  iintro ⟨%wit₁, %⟨hcomp1, _⟩, Hb1⟩
  icases (CharonStateInterpBody_evacuateFreshSyms sc γt γf fr Ω env_exec wit₁ (σs := [σ_new])
    (fun s hs => by simp only [List.mem_singleton] at hs; exact hs ▸ hfresh) extPin) $$ Hb1 with
    ⟨%wit₂, %⟨hevac2, _, _, _, _, _, _, _, _, _, hcomp_eq2, _⟩, Hb2⟩
  icases (CharonStateInterpBody_evacuateAbsShrSideSym_withExtPin sc γt γf fr Ω env_exec wit₂ σ_new extPin) $$ Hb2 with
    ⟨%wit₃, %⟨habs3, _, _, hΓB3, _, _, _, _, _, _, _, _, _, _, hcomp_eq3, _⟩, Hb3⟩
  have hcomp3 : σ_new ∉ wit₃.complSyms := by rw [hcomp_eq3, hcomp_eq2]; exact hcomp1
  have hevac3 : ∀ σ₀ e, wit₃.Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false := by
    intro σ₀ e hg; rw [hΓB3] at hg
    have h0 := hevac2 σ₀ e hg σ_new (by simp)
    exact ⟨h0.1, Bool.eq_false_iff.mpr fun hc => by
      obtain ⟨τ₀, hc'⟩ := (os_symBInner_containsPlainSym_iff_exists_ty σ_new e.inner).mp hc
      exact h0.2 τ₀ hc'⟩
  icases (CharonStateInterpBody_substSymB_withExtPin sc γt γf fr Ω env_exec wit₃ hfresh hwf'
    hcomp3 hevac3 habs3 extPin
    (hExtPin wit₃.L wit₃.S wit₃.slotRes wit₃.U wit₃.edges wit₃.ectx wit₃.F_abs wit₃.shrReqs wit₃.extShrRetired)) $$ Hb3 with
    ⟨%wit', %_, Hb'⟩
  iapply (CharonStateInterp_intro wit'); iexact Hb'

theorem CharonStateInterp_substSymB
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ_new σ_old : SymId}
    (hfresh : Ω.SymFresh σ_new)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old)) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old)
        ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old) :=
  CharonStateInterp_substSymB_withExtPin sc γt γf fr Ω env_exec hfresh hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ h => h)

end ZeroUnfoldSubstAndSplit

end Aeneas.IrisWP
