/-
  Wave-3C Flat Function Call Stage-7 Push Core (`Aeneas.IrisWP.StmtSoundCallFlatPush`,
  Milestone `M62` Part 2c / Phase 2).

  Bridges Stage 6 (`StmtSoundCallFlatRet`) and Stage 7–8 (`StmtSoundCallFlat`), keeping every
  Phase-2 `StmtSoundCallFlat*` module cleanly `≤ 3,350` LoC (`0` `sorry`s, `0` banned tokens):
  - Pure `pushAbsList`, `Rat` fraction-sum congruence, & `call_ectxPushFlat_wf` helpers,
  - `CharonStateInterpBody_pushCallDag` (Phase-2 multi-abstraction push into
    `CharonStateCoreBody`, `LocalShrLoanLedger`, `AbsShrLoanLedger`, `InterpAbsShrDagEager`,
    `CallShrWandsBag`, & `AbsShrSidecar`),
  - Stage 7 slot-repacking & return-continuation helpers (`call_ownMutPlace_of_hiLoanMut`,
    `call_inTokBag_of_wireSlotBag`, `call_ownMutBindSlotsExact_of_inTokBag`,
    `call_writeSlotKeysRightProd_matches`, `call_projOutputDag_directSlotTys_match`,
    `call_callArgsToAbs_directSlotTys_match`, `call_rat_sum_map_eq_zero_of_sum_zero`, etc.).
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatRet
import Proofs.Aeneas.IrisWP.StmtSoundCallDag

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 3d: Stage 7 Pure Helpers (`pushAbsList`, `call_ectxPushFlat`, Fraction Congruences) -/

section Stage7PushCallDagCore

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem callPush_perm_sub_nodup {α : Type _} [DecidableEq α] :
    ∀ (ys xs : List α), ys.Nodup → (∀ y ∈ ys, y ∈ xs) → ∃ rest : List α, xs.Perm (ys ++ rest)
  | [], xs, _, _ => ⟨xs, .refl xs⟩
  | y :: ys, xs, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub y (.head _))
    have hsub' : ∀ z ∈ ys, z ∈ pre ++ post := fun z hz => by
      have hm := List.mem_append.mp (hsub z (.tail _ hz))
      rcases hm with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | htl
        · exact absurd hz hnd.1
        · exact List.mem_append_right _ htl
    obtain ⟨rest, hr⟩ := callPush_perm_sub_nodup ys (pre ++ post) hnd.2 hsub'
    exact ⟨rest, List.perm_middle.trans (hr.cons y)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_split_nodup {α : Type _} [DecidableEq α] {Φ : α → IProp GF}
    {xs ys : List α} (hnd : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ xs) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] y ∈ ys, Φ y) ∗ True := by
  obtain ⟨rest, hp⟩ := callPush_perm_sub_nodup ys xs hnd hsub
  refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1.trans ?_
  refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans ?_
  exact BI.sep_mono .rfl BI.true_intro

theorem call_findLoanShr?_pushAbsList {Ω : SymState} {As : List RegionAbs}
    {ℓ : LLBC.Loan} {t : SymReadTarget} (ht : t.isHoleTarget = true) (hf : findLoanShr? Ω ℓ = some t) :
    findLoanShr? (Ω.pushAbsList As) ℓ = some t ∧ t.read? (Ω.pushAbsList As) = t.read? Ω := by
  have hl : (Ω.pushAbsList As).locals = Ω.locals := rfl
  have ha : (Ω.pushAbsList As).anons = Ω.anons := rfl
  have hgl : ∀ x, (Ω.pushAbsList As).getLocal? x = Ω.getLocal? x := fun _ => rfl
  have hga : ∀ u, (Ω.pushAbsList As).getAnon? u = Ω.getAnon? u := fun _ => rfl
  cases t with
  | staticLoan _ _ _ | global _ _ => cases ht
  | symHole h =>
    have hf1 : findLoanShr? (Ω.pushAbsList As) ℓ = some (.symHole h) := by
      unfold findLoanShr? at hf ⊢; rw [hl, ha]; simp only [hgl, hga]
      split at hf
      · split <;> simp_all
      · split
        · simp_all
        · split at hf
          · split <;> simp_all
          · split
            · simp_all
            · split at hf
              · cases hf; rename_i hab
                have hmem : ∀ {α β : Type} {xs : List α} {f : α → Option β} {b : β},
                    xs.findSome? f = some b → ∃ a ∈ xs, f a = some b := by
                  intro α β xs f b hxs; induction xs with
                  | nil => simp at hxs
                  | cons a bs ih =>
                    simp only [List.findSome?_cons] at hxs
                    cases hfa : f a with
                    | some y => simp only [hfa, Option.some.injEq] at hxs; subst hxs; exact ⟨a, .head _, hfa⟩
                    | none => simp only [hfa] at hxs; obtain ⟨a', ha', hfa'⟩ := ih hxs; exact ⟨a', .tail _ ha', hfa'⟩
                obtain ⟨A, _, hfA⟩ := hmem hab
                cases hfa : Ω.findAbs? A.id <;> simp only [hfa] at hfA <;> try contradiction
                simp only [Option.map_eq_some_iff] at hfA
                rcases hfA with ⟨_, _, hcon⟩; cases hcon
              · simp only [Option.map_eq_some_iff] at hf
                rcases hf with ⟨_, _, hcon⟩; cases hcon
    exact ⟨hf1, by cases h <;> rfl⟩
  | absHole aid idx C =>
    have hfa : ∀ A ∈ Ω.abs, (Ω.pushAbsList As).findAbs? A.id = Ω.findAbs? A.id := fun A hA => by
      simp only [SymState.findAbs?, SymState.pushAbsList, List.find?_append]
      cases hf0 : Ω.abs.find? (·.id == A.id) with
      | some X => rfl
      | none => exact absurd (List.find?_eq_none.mp hf0 A hA) (by simp)
    have hf1 : findLoanShr? (Ω.pushAbsList As) ℓ = some (.absHole aid idx C) := by
      unfold findLoanShr? at hf ⊢; rw [hl, ha]; simp only [hgl, hga]
      split at hf
      · split <;> simp_all
      · split
        · simp_all
        · split at hf
          · split <;> simp_all
          · split
            · simp_all
            · split at hf
              · rename_i _ t₃ hab
                have hcong : ∀ (g : RegionAbs → RegionAbs → Option SymReadTarget) (xs : List RegionAbs),
                    (∀ A ∈ xs, ({ locals := Ω.locals, anons := Ω.anons, staticLoans := Ω.staticLoans, abs := Ω.abs ++ As } : SymState).findAbs? A.id = Ω.findAbs? A.id) →
                    xs.findSome? (fun A => match ({ locals := Ω.locals, anons := Ω.anons, staticLoans := Ω.staticLoans, abs := Ω.abs ++ As } : SymState).findAbs? A.id with
                      | some A' => g A A' | none => none) =
                    xs.findSome? (fun A => match Ω.findAbs? A.id with
                      | some A' => g A A' | none => none) := by
                  intro g xs hfa'; induction xs with
                  | nil => rfl
                  | cons B Bs ih =>
                    simp only [List.findSome?_cons, hfa' B (.head _)]
                    cases Ω.findAbs? B.id
                    · exact ih (fun X hX => hfa' X (.tail _ hX))
                    · rename_i A'; cases hga' : g B A' <;> simp only [hga']
                      exact ih (fun X hX => hfa' X (.tail _ hX))
                have h_main : ∀ (g : RegionAbs → RegionAbs → Option SymReadTarget) (tail st : Option SymReadTarget),
                    Ω.abs.findSome? (fun A => match Ω.findAbs? A.id with | some A' => g A A' | none => none) = some (.absHole aid idx C) →
                    (match (Ω.abs.findSome? (fun A => match ({ locals := Ω.locals, anons := Ω.anons, staticLoans := Ω.staticLoans, abs := Ω.abs ++ As } : SymState).findAbs? A.id with | some A' => g A A' | none => none)).or tail with
                    | some t => some t | none => st) = some (.absHole aid idx C) := by
                  intro g tail st h_om
                  rw [hcong g Ω.abs hfa, h_om]; rfl
                rw [SymState.pushAbsList, List.findSome?_append]
                exact h_main _ _ _ (hab.trans hf)
              · simp only [Option.map_eq_some_iff] at hf
                rcases hf with ⟨_, _, hcon⟩; cases hcon
    have hr : (SymReadTarget.absHole aid idx C).read? (Ω.pushAbsList As) = (SymReadTarget.absHole aid idx C).read? Ω := by
      dsimp only [SymReadTarget.read?]
      cases hf0 : Ω.findAbs? aid with
      | none =>
        exfalso
        rcases findLoanShr?_sound hf with ⟨_, snap, hread⟩ | ⟨_, _, hcon⟩
        · simp [SymReadTarget.read?, hf0] at hread
        · cases hcon
      | some A =>
        have hid := os_findAbs?_id hf0
        rw [← hid, hfa A (List.mem_of_find?_eq_some hf0), hid, hf0]
    exact ⟨hf1, hr⟩

mutual
  theorem call_evalSymVal_pushAbsList {ctx : PolyTyCtx Eff krate fd} {opaqueAdts : List TypeDeclId}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {As : List RegionAbs}
      (Γ : SymValEnv ctx) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ v τ a →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.pushAbsList As) Γ v τ a
    | _, _, _, .bool b => .bool b
    | _, _, _, .uint u n u' hu => .uint u n u' hu
    | _, _, _, .sint i n i' hi => .sint i n i' hi
    | _, _, _, .char c => .char c
    | _, _, _, .fnDef hfp heq => .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq => .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq => .sym hget heqTy heq
    | _, _, _, .symB hget heqTy heq => .symB hget heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq => .symSliceAsArray hget heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq => .symBSliceAsArray hget heqTy heq
    | _, _, _, .box hi => .box (call_evalSymVal_pushAbsList Γ hi)
    | _, _, _, .borrowMut hi => .borrowMut (call_evalSymVal_pushAbsList Γ hi)
    | _, _, _, .borrowShrLocal hfind ht hread hsnap =>
      let h1 := call_findLoanShr?_pushAbsList (As := As) ht hfind
      .borrowShrLocal h1.1 ht (h1.2.trans hread) (call_evalSymVal_pushAbsList Γ hsnap)
    | _, _, _, .borrowRes hfind ht hread hsnap =>
      let h1 := call_findLoanShr?_pushAbsList (As := As) ht hfind
      .borrowRes h1.1 ht (h1.2.trans hread) (call_evalSymVal_pushAbsList Γ hsnap)
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq => .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic (ρ := ρ) (ty_b := ty_b) hst hn hget heqTy heq =>
      .borrowShrDynStatic (opaqueAdts := opaqueAdts) (ρ := ρ) (ty_b := ty_b)
        (show (Ω.pushAbsList As).getStaticLoan? _ = some _ from hst) hn hget heqTy heq
    | _, _, _, .loanShr hsnap => .loanShr (call_evalSymVal_pushAbsList Γ hsnap)
    | _, _, _, .array heqTy hlen helems => .array heqTy hlen (call_evalSymValList_pushAbsList Γ helems)
    | _, _, _, .slice heqTy helems => .slice heqTy (call_evalSymValList_pushAbsList Γ helems)
    | _, _, _, .arrayAsSlice heqTy helems => .arrayAsSlice heqTy (call_evalSymValList_pushAbsList Γ helems)
    | _, _, _, .sliceAsArray heqTy hlen helems => .sliceAsArray heqTy hlen (call_evalSymValList_pushAbsList Γ helems)
    | _, _, _, .tuple htup heq ha => .tuple (call_evalSymValTuple_pushAbsList Γ htup) heq ha
    | _, _, _, .pattern hb heq => .pattern (call_evalSymVal_pushAbsList Γ hb) heq
    | _, _, _, .structAdt hf htup hp => .structAdt hf (call_evalSymValTuple_pushAbsList Γ htup) hp
    | _, _, _, .enumAdt hf htup hp => .enumAdt hf (call_evalSymValTuple_pushAbsList Γ htup) hp
  private theorem call_evalSymValList_pushAbsList {ctx : PolyTyCtx Eff krate fd} {opaqueAdts : List TypeDeclId}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {As : List RegionAbs} (Γ : SymValEnv ctx) :
      ∀ {vs : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ vs elemTy as' →
        EvalSymValList krate opaqueAdts ctx sglob (Ω.pushAbsList As) Γ vs elemTy as'
    | _, _, _, .nil elemTy => .nil elemTy
    | _, _, _, .cons hhd htl => .cons (call_evalSymVal_pushAbsList Γ hhd) (call_evalSymValList_pushAbsList Γ htl)
  private theorem call_evalSymValTuple_pushAbsList {ctx : PolyTyCtx Eff krate fd} {opaqueAdts : List TypeDeclId}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {As : List RegionAbs} (Γ : SymValEnv ctx) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs τs tup →
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.pushAbsList As) Γ vs τs tup
    | _, _, _, .nil => .nil
    | _, _, _, .single ha => .single (call_evalSymVal_pushAbsList Γ ha)
    | _, _, _, .cons hhd htl => .cons (call_evalSymVal_pushAbsList Γ hhd) (call_evalSymValTuple_pushAbsList Γ htl)
end

mutual
  theorem call_symBInnerCoherent_pushAbsList {ctx : PolyTyCtx Eff krate fd} {opaqueAdts : List TypeDeclId}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {As : List RegionAbs}
      (Γ : SymValEnv ctx) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω Γ snap v_sym τ →
        SymBInnerCoherent opaqueAdts ctx sglob (Ω.pushAbsList As) Γ snap v_sym τ
    | .none, _, _, h => by rw [SymBInnerCoherent.eq_def] at h ⊢; exact h
    | .shr v_in _ sub _ _ _, _, τ, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
      cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢
      · rename_i _ innerTy rk
        cases rk with
        | Mut => exact h
        | Shared =>
          exact ⟨let ⟨a, ha⟩ := h.1; ⟨a, call_evalSymVal_pushAbsList Γ ha⟩,
            call_symBInnerCoherent_pushAbsList Γ sub v_in innerTy h.2⟩
    | .fields ss, v_sym, τ, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
      cases v_sym with
      | box inner =>
        cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢ <;> try exact h
        rename_i innerTy; try dsimp only at h ⊢
        cases hss : ss with
        | nil => simp only [hss] at h ⊢
        | cons s ss' => cases hss' : ss' with
          | nil =>
            simp only [hss, hss'] at h ⊢
            have h_sz : sizeOf s < sizeOf ss := by simp only [hss, hss', List.cons.sizeOf_spec]; omega
            exact call_symBInnerCoherent_pushAbsList Γ s inner innerTy h
          | cons _ _ => simp only [hss, hss'] at h ⊢
      | borrowMut _ inner =>
        cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢ <;> try exact h
        rename_i _ innerTy rk; try dsimp only at h ⊢
        cases rk with
        | Shared => exact h
        | Mut =>
          cases hss : ss with
          | nil => simp only [hss] at h ⊢
          | cons s ss' => cases hss' : ss' with
            | nil =>
              simp only [hss, hss'] at h ⊢
              have h_sz : sizeOf s < sizeOf ss := by simp only [hss, hss', List.cons.sizeOf_spec]; omega
              exact call_symBInnerCoherent_pushAbsList Γ s inner innerTy h
            | cons _ _ => simp only [hss, hss'] at h ⊢
      | tuple fs =>
        cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢ <;> try dsimp only at h ⊢ <;> try exact h
        · rename_i τs
          by_cases hs : (ss.length == fs.length && fs.length == τs.length) = true
          · simp only [hs, ↓reduceIte] at h ⊢
            exact call_symBInnerCoherentList_pushAbsList Γ ss fs τs h
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
        · rename_i id rs ts cs trs
          cases hsf : structFieldSymTys? krate id rs ts cs trs with
          | none => simp only [hsf] at h ⊢
          | some fTys =>
            simp only [hsf] at h ⊢; try dsimp only at h ⊢
            by_cases hs : (ss.length == fs.length && fs.length == fTys.length) = true
            · simp only [hs, ↓reduceIte] at h ⊢
              exact call_symBInnerCoherentList_pushAbsList Γ ss fs fTys h
            · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
      | variant tyId vid disc fs =>
        cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢ <;> try dsimp only at h ⊢ <;> try exact h
        rename_i tyId' rs ts cs trs
        by_cases hty : (tyId == tyId') = true
        · simp only [hty, ↓reduceIte] at h ⊢
          cases hev : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => simp only [hev] at h ⊢
          | some vTys =>
            simp only [hev] at h ⊢; try dsimp only at h ⊢
            by_cases hs : (ss.length == fs.length && fs.length == vTys.length) = true
            · simp only [hs, ↓reduceIte] at h ⊢
              exact call_symBInnerCoherentList_pushAbsList Γ ss fs vTys h
            · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
        · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
      | array _ es =>
        cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢ <;> try dsimp only at h ⊢ <;> try exact h
        rename_i elemTy' _
        by_cases hs : (ss.length == es.length) = true
        · simp only [hs, ↓reduceIte] at h ⊢
          exact call_symBInnerCoherentList_pushAbsList Γ ss es _ h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
      | slice _ es =>
        cases hsp : ovsStripPatternsCore τ <;> simp only [hsp] at h ⊢ <;> try dsimp only at h ⊢ <;> try exact h
        · rename_i elemTy' _
          by_cases hs : (ss.length == es.length) = true
          · simp only [hs, ↓reduceIte] at h ⊢
            exact call_symBInnerCoherentList_pushAbsList Γ ss es _ h
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
        · rename_i elemTy'
          by_cases hs : (ss.length == es.length) = true
          · simp only [hs, ↓reduceIte] at h ⊢
            exact call_symBInnerCoherentList_pushAbsList Γ ss es _ h
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; try exact h
      | _ => cases ovsStripPatternsCore τ <;> try dsimp only <;> exact h
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem call_symBInnerCoherentList_pushAbsList {ctx : PolyTyCtx Eff krate fd} {opaqueAdts : List TypeDeclId}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {As : List RegionAbs}
      (Γ : SymValEnv ctx) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω Γ ss fs τs →
        SymBInnerCoherentList opaqueAdts ctx sglob (Ω.pushAbsList As) Γ ss fs τs
    | [], [], [], h => by rw [SymBInnerCoherentList.eq_def] at h ⊢; exact h
    | s :: ss, f :: fs, t :: ts, h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢
      exact ⟨call_symBInnerCoherent_pushAbsList Γ s f t h.1,
        call_symBInnerCoherentList_pushAbsList Γ ss fs ts h.2⟩
    | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢; exact h
  termination_by ss _ _ => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- `EdgeResCtx` update for flat `As_call` (`parents ⊆ As_call`, zero pipe/edge wires). -/
def call_ectxPushFlat {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (As : List RegionAbs) : EdgeResCtx ctx GF :=
  { ectx with
    consumers := fun aid =>
      if As.any (·.id == aid) then ((As.filter (·.parents.contains aid)).map RegionAbs.id).eraseDups
      else ectx.consumers aid
    innerIn := fun aid => if As.any (·.id == aid) then [] else ectx.innerIn aid
    innerOut := fun aid => if As.any (·.id == aid) then [] else ectx.innerOut aid
    outerPipeIn := fun aid => if As.any (·.id == aid) then [] else ectx.outerPipeIn aid
    outerPipeOut := fun aid => if As.any (·.id == aid) then [] else ectx.outerPipeOut aid
    retiredWires := fun aid => if As.any (·.id == aid) then [] else ectx.retiredWires aid
    edgeRes := fun pid cid m =>
      if As.any (·.id == pid) || As.any (·.id == cid) then iprop(emp) else ectx.edgeRes pid cid m }

omit [LLBCBaseGS GF] in
theorem call_ectxPushFlat_wf {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (hwf : EdgeResCtxWF Ω ectx)
    {As : List RegionAbs} (hnd : (As.map RegionAbs.id).Nodup)
    (hfr : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hno_ext_par : ∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p)
    (hno_old_par : ∀ C ∈ Ω.abs, ∀ A ∈ As, A.id ∉ C.parents) :
    EdgeResCtxWF (Ω.pushAbsList As) (call_ectxPushFlat ectx As) := by
  have hnd_all : ((Ω.pushAbsList As).abs.map RegionAbs.id).Nodup := by
    simp only [SymState.pushAbsList, List.map_append]
    refine List.nodup_append.mpr ⟨hwf.1, hnd, fun aid h1 b h2 heq_ab => ?_⟩
    subst heq_ab
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨B, hB, rfl⟩; rcases h2 with ⟨A, hA, heq⟩
    exact hfr A hA ⟨B, hB, heq.symm⟩
  have hscoped : EdgeResScoped (call_ectxPushFlat ectx As) := by
    intro pid cid m₁ m₂ heq
    dsimp only [call_ectxPushFlat]
    split
    · exact .rfl
    · exact hwf.2.1 pid cid m₁ m₂ heq
  have hnot_old : ∀ P ∈ Ω.abs, (As.any (·.id == P.id)) = false := fun P hP =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨A, hA, heq⟩ := List.any_eq_true.mp h
      exact hfr A hA ⟨P, hP, (beq_iff_eq.mp heq).symm⟩
  have hyes_new : ∀ P ∈ As, (As.any (·.id == P.id)) = true := fun P hP =>
    List.any_eq_true.mpr ⟨P, hP, by simp⟩
  have hfm_in : ((Ω.pushAbsList As).abs.flatMap fun A => (call_ectxPushFlat ectx As).inWiresOf A.id) =
      Ω.abs.flatMap fun A => ectx.inWiresOf A.id := by
    simp only [SymState.pushAbsList, List.flatMap_append]
    have h1 : (Ω.abs.flatMap fun A => (call_ectxPushFlat ectx As).inWiresOf A.id) =
        Ω.abs.flatMap fun A => ectx.inWiresOf A.id := by
      suffices haux : ∀ xs : List RegionAbs, (∀ A ∈ xs, (As.any (·.id == A.id)) = false) →
          (xs.flatMap fun A => (call_ectxPushFlat ectx As).inWiresOf A.id) =
          xs.flatMap fun A => ectx.inWiresOf A.id from haux Ω.abs hnot_old
      intro xs hxs; induction xs with
      | nil => rfl
      | cons A xs ih =>
        simp only [List.flatMap_cons, EdgeResCtx.inWiresOf, call_ectxPushFlat,
          hxs A (.head _), Bool.false_eq_true, ↓reduceIte]
        exact congrArg (_ ++ ·) (ih fun B hB => hxs B (.tail _ hB))
    have h2 : (As.flatMap fun A => (call_ectxPushFlat ectx As).inWiresOf A.id) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hA
      simp only [EdgeResCtx.inWiresOf, call_ectxPushFlat, hyes_new A hA, ↓reduceIte, List.map_nil, List.append_nil]
    rw [h1, h2, List.append_nil]
  have hfm_out : ((Ω.pushAbsList As).abs.flatMap fun A => (call_ectxPushFlat ectx As).outWiresOf A.id) =
      Ω.abs.flatMap fun A => ectx.outWiresOf A.id := by
    simp only [SymState.pushAbsList, List.flatMap_append]
    have h1 : (Ω.abs.flatMap fun A => (call_ectxPushFlat ectx As).outWiresOf A.id) =
        Ω.abs.flatMap fun A => ectx.outWiresOf A.id := by
      suffices haux : ∀ xs : List RegionAbs, (∀ A ∈ xs, (As.any (·.id == A.id)) = false) →
          (xs.flatMap fun A => (call_ectxPushFlat ectx As).outWiresOf A.id) =
          xs.flatMap fun A => ectx.outWiresOf A.id from haux Ω.abs hnot_old
      intro xs hxs; induction xs with
      | nil => rfl
      | cons A xs ih =>
        simp only [List.flatMap_cons, EdgeResCtx.outWiresOf, call_ectxPushFlat,
          hxs A (.head _), Bool.false_eq_true, ↓reduceIte]
        exact congrArg (_ ++ ·) (ih fun B hB => hxs B (.tail _ hB))
    have h2 : (As.flatMap fun A => (call_ectxPushFlat ectx As).outWiresOf A.id) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hA
      simp only [EdgeResCtx.outWiresOf, call_ectxPushFlat, hyes_new A hA, ↓reduceIte, List.map_nil, List.append_nil]
    rw [h1, h2, List.append_nil]
  refine ⟨hnd_all, hscoped, fun P hP => ?_, fun P hP k hk => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.pushAbsList, List.mem_append] at hP
    rcases hP with hP | hP
    · have hnot := hnot_old P hP
      refine ⟨by simpa only [call_ectxPushFlat, hnot, Bool.false_eq_true, ↓reduceIte] using (hwf.2.2.1 P hP).1,
        fun cid => ?_⟩
      simp only [call_ectxPushFlat, hnot, Bool.false_eq_true, ↓reduceIte]
      rw [(hwf.2.2.1 P hP).2 cid]
      constructor
      · rintro ⟨C, hC, rfl, hpar⟩; exact ⟨C, by simp [SymState.pushAbsList, hC], rfl, hpar⟩
      · rintro ⟨C, hC, rfl, hpar⟩
        simp only [SymState.pushAbsList, List.mem_append] at hC
        rcases hC with hC | hC
        · exact ⟨C, hC, rfl, hpar⟩
        · obtain ⟨B, hB, hBid⟩ := hno_ext_par C hC P.id hpar
          exact absurd ⟨P, hP, hBid.symm⟩ (hfr B hB)
    · have hyes := hyes_new P hP
      simp only [call_ectxPushFlat, hyes, ↓reduceIte]
      refine ⟨nodup_eraseDups_local _, fun cid => ?_⟩
      simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, SymState.pushAbsList, List.mem_append]
      constructor
      · rintro ⟨C, ⟨hC, hpar⟩, rfl⟩; exact ⟨C, Or.inr hC, rfl, by simpa using hpar⟩
      · rintro ⟨C, hC | hC, rfl, hpar⟩
        · exact absurd hpar (hno_old_par C hC P hP)
        · exact ⟨C, ⟨hC, by simpa using hpar⟩, rfl⟩
  · simp only [SymState.pushAbsList, List.mem_append] at hP
    rcases hP with hP | hP
    · simp only [call_ectxPushFlat, hnot_old P hP, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨hk1, hk2, hk3⟩ := hwf.2.2.2.1 P hP k hk
      refine ⟨hk1, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · simp only [SymState.pushAbsList, List.mem_append] at hB
        rcases hB with hB | hB
        · simp only [EdgeResCtx.inWiresOf, call_ectxPushFlat, hnot_old B hB, Bool.false_eq_true, ↓reduceIte] at hp
          exact hk2 B hB p hp
        · simp only [EdgeResCtx.inWiresOf, call_ectxPushFlat, hyes_new B hB, ↓reduceIte,
            List.map_nil, List.append_nil, List.not_mem_nil] at hp
      · simp only [SymState.pushAbsList, List.mem_append] at hB
        rcases hB with hB | hB
        · simp only [EdgeResCtx.outWiresOf, call_ectxPushFlat, hnot_old B hB, Bool.false_eq_true, ↓reduceIte] at hp
          exact hk3 B hB p hp
        · simp only [EdgeResCtx.outWiresOf, call_ectxPushFlat, hyes_new B hB, ↓reduceIte,
            List.map_nil, List.append_nil, List.not_mem_nil] at hp
    · simp only [call_ectxPushFlat, hyes_new P hP, ↓reduceIte, List.not_mem_nil] at hk
  · rw [hfm_in]; exact hwf.2.2.2.2.1
  · rw [hfm_out]; exact hwf.2.2.2.2.2.1
  · intro A hA B hB p₁ hp₁ p₂ hp₂ heq
    simp only [SymState.pushAbsList, List.mem_append] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · simp only [EdgeResCtx.inWiresOf, EdgeResCtx.outWiresOf, call_ectxPushFlat, hnot_old A hA, hnot_old B hB,
        Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂
      exact hwf.2.2.2.2.2.2.1 A hA B hB p₁ hp₁ p₂ hp₂ heq
    · simp only [EdgeResCtx.outWiresOf, call_ectxPushFlat, hyes_new B hB, ↓reduceIte,
        List.map_nil, List.append_nil, List.not_mem_nil] at hp₂
    · simp only [EdgeResCtx.inWiresOf, call_ectxPushFlat, hyes_new A hA, ↓reduceIte,
        List.map_nil, List.append_nil, List.not_mem_nil] at hp₁
    · simp only [EdgeResCtx.inWiresOf, call_ectxPushFlat, hyes_new A hA, ↓reduceIte,
        List.map_nil, List.append_nil, List.not_mem_nil] at hp₁
  · intro aid haid
    have haid_old : Ω.AbsIdFresh aid := fun ⟨B, hB, hBid⟩ => haid ⟨B, by simp [SymState.pushAbsList, hB], hBid⟩
    have hnot : (As.any (·.id == aid)) = false := Bool.eq_false_iff.mpr fun h => by
      obtain ⟨A, hA, heq⟩ := List.any_eq_true.mp h
      exact haid ⟨A, by simp [SymState.pushAbsList, hA], (beq_iff_eq.mp heq)⟩
    have hcl := hwf.2.2.2.2.2.2.2 aid haid_old
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [call_ectxPushFlat, hnot, Bool.false_eq_true, ↓reduceIte,
        hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1, hcl.2.2.2.2.2]

theorem call_valShrFracSum_congr (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ ℓ, (v.containsBorrowShrRes ℓ = true) → L₁ ℓ = L₂ ℓ) →
      valShrFracSum o₁ L₁ F ℓ_phys v = valShrFracSum o₂ L₂ F ℓ_phys v
  | F, .borrowShr ℓ _, _, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [hL ℓ (by simp [SymVal.containsBorrowShrRes])]
  | F, .borrowRes ℓ _, _, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [hL ℓ (by simp [SymVal.containsBorrowShrRes])]
  | F, .loanShr ℓ snap, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]; split; · rfl
    · exact call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F.atInner snap
        (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
        (fun ℓ' h => hL ℓ' (by simp [SymVal.containsBorrowShrRes, h]))
  | F, .box inner, ho, hL | F, .borrowMut _ inner, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F.atInner inner
      (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
      (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsBorrowShrRes] using h))
  | F, .tuple fs, ho, hL | F, .variant _ _ _ fs, ho, hL
  | F, .array _ fs, ho, hL | F, .slice _ fs, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valShrFracSum o₁ L₁ F' ℓ_phys g = valShrFracSum o₂ L₂ F' ℓ_phys g) →
        valShrFracSumList o₁ L₁ F ℓ_phys k gs = valShrFracSumList o₂ L₂ F ℓ_phys k gs from
      this 0 fs fun g hg F' => call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F' g
        (fun ℓ' h => ho ℓ' (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
        (fun ℓ' h => hL ℓ' (by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ih => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _, .bot _, _, _ | _, .loanMut _ _, _, _ | _, .ignored _, _, _ | _, .sym _ _, _, _ | _, .symB _ _, _, _
  | _, .bool _, _, _ | _, .int _ _, _, _ | _, .char _, _, _ | _, .fnDef _, _, _
  | _, .boxDerefPtr _ _, _, _ | _, .borrowFake _, _, _ => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

theorem call_valResFracSum_congr (o₁ o₂ : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L ℓ) = o₂ (L ℓ)) →
      valResFracSum o₁ L F ℓ_phys v = valResFracSum o₂ L F ℓ_phys v
  | F, .loanShr ℓ snap, ho => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]; split; · rfl
    · exact call_valResFracSum_congr o₁ o₂ L ℓ_phys F.atInner snap (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
  | F, .box inner, ho | F, .borrowMut _ inner, ho => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    exact call_valResFracSum_congr o₁ o₂ L ℓ_phys F.atInner inner (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
  | F, .tuple fs, ho | F, .variant _ _ _ fs, ho | F, .array _ fs, ho | F, .slice _ fs, ho => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valResFracSum o₁ L F' ℓ_phys g = valResFracSum o₂ L F' ℓ_phys g) →
        valResFracSumList o₁ L F ℓ_phys k gs = valResFracSumList o₂ L F ℓ_phys k gs from
      this 0 fs fun g hg F' => call_valResFracSum_congr o₁ o₂ L ℓ_phys F' g
        (fun ℓ' h => ho ℓ' (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]
    | cons g gs ih => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _, .borrowRes _ _, _ | _, .borrowShr _ _, _ | _, .bot _, _ | _, .loanMut _ _, _ | _, .ignored _, _
  | _, .sym _ _, _ | _, .symB _ _, _ | _, .bool _, _ | _, .int _ _, _ | _, .char _, _
  | _, .fnDef _, _ | _, .boxDerefPtr _ _, _ | _, .borrowFake _, _ => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

theorem call_valShrFracSum_zero_of_all_ne (o : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal), (∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) →
      valShrFracSum o L F ℓ_phys v = 0
  | F, .borrowShr ℓ _, h => by rw [valShrFracSum.eq_def]; simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | F, .borrowRes ℓ _, h => by rw [valShrFracSum.eq_def]; simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | F, .loanShr ℓ snap, h => by
    rw [valShrFracSum.eq_def]; dsimp only; split; · rfl
    · exact call_valShrFracSum_zero_of_all_ne o L ℓ_phys F.atInner snap (fun ℓ' h' => h ℓ' (by simp [SymVal.containsLoan, h']))
  | F, .box inner, h | F, .borrowMut _ inner, h => by
    rw [valShrFracSum.eq_def]
    exact call_valShrFracSum_zero_of_all_ne o L ℓ_phys F.atInner inner (fun ℓ' h' => h ℓ' (by simp [SymVal.containsLoan, h']))
  | F, .tuple fs, h | F, .variant _ _ _ fs, h | F, .array _ fs, h | F, .slice _ fs, h => by
    rw [valShrFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valShrFracSum o L F' ℓ_phys g = 0) →
        valShrFracSumList o L F ℓ_phys k gs = 0 from
      this 0 fs fun g hg F' => call_valShrFracSum_zero_of_all_ne o L ℓ_phys F' g
        (fun ℓ' h' => h ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def]
    | cons g gs ih => rw [valShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz)), Rat.add_zero]
  | _, .bot _, _ | _, .loanMut _ _, _ | _, .ignored _, _ | _, .sym _ _, _ | _, .symB _ _, _
  | _, .bool _, _ | _, .int _ _, _ | _, .char _, _ | _, .fnDef _, _
  | _, .boxDerefPtr _ _, _ | _, .borrowFake _, _ => by rw [valShrFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

theorem call_valResFracSum_zero_of_all_ne (o : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal), (∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) →
      valResFracSum o L F ℓ_phys v = 0
  | F, .borrowRes ℓ _, h => by rw [valResFracSum.eq_def]; simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | F, .loanShr ℓ snap, h => by
    rw [valResFracSum.eq_def]; dsimp only; split; · rfl
    · exact call_valResFracSum_zero_of_all_ne o L ℓ_phys F.atInner snap (fun ℓ' h' => h ℓ' (by simp [SymVal.containsLoan, h']))
  | F, .box inner, h | F, .borrowMut _ inner, h => by
    rw [valResFracSum.eq_def]
    exact call_valResFracSum_zero_of_all_ne o L ℓ_phys F.atInner inner (fun ℓ' h' => h ℓ' (by simp [SymVal.containsLoan, h']))
  | F, .tuple fs, h | F, .variant _ _ _ fs, h | F, .array _ fs, h | F, .slice _ fs, h => by
    rw [valResFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valResFracSum o L F' ℓ_phys g = 0) →
        valResFracSumList o L F ℓ_phys k gs = 0 from
      this 0 fs fun g hg F' => call_valResFracSum_zero_of_all_ne o L ℓ_phys F' g
        (fun ℓ' h' => h ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valResFracSumList.eq_def]
    | cons g gs ih => rw [valResFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz)), Rat.add_zero]
  | _, .borrowShr _ _, _ | _, .bot _, _ | _, .loanMut _ _, _ | _, .ignored _, _ | _, .sym _ _, _
  | _, .symB _ _, _ | _, .bool _, _ | _, .int _ _, _ | _, .char _, _ | _, .fnDef _, _
  | _, .boxDerefPtr _ _, _ | _, .borrowFake _, _ => by rw [valResFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

theorem call_typedValShrFracSum_congr_or_zero (krate : Crate) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (R : List RegionVar) (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      ((∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        typedValShrFracSum krate L₁ R F ℓ_phys v τ = typedValShrFracSum krate L₂ R F ℓ_phys v τ) ∧
      ((∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) → typedValShrFracSum krate L₁ R F ℓ_phys v τ = 0)
  | R, F, .borrowShr ℓ _, τ => by
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      rename_i ρ _ rk; cases rk <;> try rfl
      simp [h ℓ (by simp [SymVal.containsLoan])]
    · intro h; rw [typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      rename_i ρ _ rk; cases rk <;> try rfl
      simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | R, F, .box inner, τ => by
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      exact (call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F.atInner inner _).1
        (fun ℓ h' => h ℓ (by simpa [SymVal.containsLoan] using h'))
    · intro h; rw [typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      exact (call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F.atInner inner _).2
        (fun ℓ h' => h ℓ (by simpa [SymVal.containsLoan] using h'))
  | R, F, .tuple fs, τ => by
    have ih := fun k τs => call_typedValShrFracSumList_congr_or_zero krate L₁ L₂ ℓ_phys R F k fs τs
    have hm_eq : (∀ ℓ, (SymVal.tuple fs).containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    have hm_ne : (∀ ℓ, (SymVal.tuple fs).containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      · exact (ih 0 _).1 (hm_eq h)
      · cases structFieldSymTys? krate _ _ _ _ _ <;> try rfl
        dsimp only; exact (ih 0 _).1 (hm_eq h)
    · intro h; rw [typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      · exact (ih 0 _).2 (hm_ne h)
      · cases structFieldSymTys? krate _ _ _ _ _ <;> try rfl
        dsimp only; exact (ih 0 _).2 (hm_ne h)
  | R, F, .variant tyId vid disc fs, τ => by
    have ih := fun k τs => call_typedValShrFracSumList_congr_or_zero krate L₁ L₂ ℓ_phys R F k fs τs
    have hm_eq : (∀ ℓ, (SymVal.variant tyId vid disc fs).containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    have hm_ne : (∀ ℓ, (SymVal.variant tyId vid disc fs).containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      rename_i tyId' rs ts cs trs
      by_cases hty : (tyId == tyId') = true
      · simp only [hty, ↓reduceIte]
        cases enumVariantFieldSymTys? krate _ _ _ rs ts cs trs <;> try rfl
        dsimp only; exact (ih 0 _).1 (hm_eq h)
      · simp only [hty, Bool.false_eq_true, ↓reduceIte]
    · intro h; rw [typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      rename_i tyId' rs ts cs trs
      by_cases hty : (tyId == tyId') = true
      · simp only [hty, ↓reduceIte]
        cases enumVariantFieldSymTys? krate _ _ _ rs ts cs trs <;> try rfl
        dsimp only; exact (ih 0 _).2 (hm_ne h)
      · simp only [hty, Bool.false_eq_true, ↓reduceIte]
  | R, F, .array elemTy fs, τ => by
    have ih := fun k τs => call_typedValShrFracSumList_congr_or_zero krate L₁ L₂ ℓ_phys R F k fs τs
    have hm_eq : (∀ ℓ, (SymVal.array elemTy fs).containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    have hm_ne : (∀ ℓ, (SymVal.array elemTy fs).containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      exact (ih 0 _).1 (hm_eq h)
    · intro h; rw [typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      exact (ih 0 _).2 (hm_ne h)
  | R, F, .slice elemTy fs, τ => by
    have ih := fun k τs => call_typedValShrFracSumList_congr_or_zero krate L₁ L₂ ℓ_phys R F k fs τs
    have hm_eq : (∀ ℓ, (SymVal.slice elemTy fs).containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    have hm_ne : (∀ ℓ, (SymVal.slice elemTy fs).containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
        ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys := fun h g hg ℓ h' =>
      h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      · exact (ih 0 _).1 (hm_eq h)
      · exact (ih 0 _).1 (hm_eq h)
    · intro h; rw [typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
      · exact (ih 0 _).2 (hm_ne h)
      · exact (ih 0 _).2 (hm_ne h)
  | _, _, .bot _, _ | _, _, .loanMut _ _, _ | _, _, .ignored _, _ | _, _, .sym _ _, _ | _, _, .symB _ _, _
  | _, _, .bool _, _ | _, _, .int _ _, _ | _, _, .char _, _ | _, _, .fnDef _, _ | _, _, .boxDerefPtr _ _, _
  | _, _, .borrowMut _ _, _ | _, _, .borrowRes _ _, _ | _, _, .borrowFake _, _ | _, _, .loanShr _ _, _ =>
    ⟨fun _ => by rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def], fun _ => by rw [typedValShrFracSum.eq_def]⟩
termination_by _ _ v _ => (sizeOf v, 0)
where
  call_typedValShrFracSumList_congr_or_zero (krate : Crate) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) (R : List RegionVar) (F : BorShrFracMap) :
      ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        ((∀ g ∈ gs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
          typedValShrFracSumList krate L₁ R F ℓ_phys k gs τs = typedValShrFracSumList krate L₂ R F ℓ_phys k gs τs) ∧
        ((∀ g ∈ gs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
          typedValShrFracSumList krate L₁ R F ℓ_phys k gs τs = 0)
    | _, [], τs => by cases τs <;> exact ⟨fun _ => by simp [typedValShrFracSumList.eq_def], fun _ => by simp [typedValShrFracSumList.eq_def]⟩
    | _, _ :: _, [] => ⟨fun _ => by simp [typedValShrFracSumList.eq_def], fun _ => by simp [typedValShrFracSumList.eq_def]⟩
    | k, g :: gs, t :: ts => by
      have ih1 := call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R (F.atIdx k) g t
      have ih2 := call_typedValShrFracSumList_congr_or_zero krate L₁ L₂ ℓ_phys R F (k + 1) gs ts
      exact ⟨fun h => by rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only; rw [ih1.1 (h g (.head _)), ih2.1 (fun z hz => h z (.tail _ hz))],
             fun h => by rw [typedValShrFracSumList.eq_def]; dsimp only; rw [ih1.2 (h g (.head _)), ih2.2 (fun z hz => h z (.tail _ hz)), Rat.add_zero]⟩
  termination_by _ gs _ => (sizeOf gs, 1)

theorem call_symBInnerFracSum_congr_or_zero (krate : Crate) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (e : SymBValEntry) :
    ((∀ ℓ, e.inner.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
      symBInnerFracSum krate L₁ R ℓ_phys e = symBInnerFracSum krate L₂ R ℓ_phys e) ∧
    ((∀ ℓ, e.inner.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
      symBInnerFracSum krate L₁ R ℓ_phys e = 0) := by
  have aux : ∀ (snap : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      ((∀ ℓ, snap.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        symBInnerFracSumCore krate L₁ R ℓ_phys snap v τ = symBInnerFracSumCore krate L₂ R ℓ_phys snap v τ) ∧
      ((∀ ℓ, snap.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
        symBInnerFracSumCore krate L₁ R ℓ_phys snap v τ = 0) := by
    intro snap; induction snap using SymBInnerSnap.ind with
    | none => intro _ _; exact ⟨fun _ => by rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def], fun _ => by rw [symBInnerFracSumCore.eq_def]⟩
    | shr v_in F_in sub _ _ _ ih =>
      intro v τ
      constructor
      · intro h; rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
        cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
        rename_i _ innerTy rk; cases rk <;> try dsimp only <;> try rfl
        rw [(call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F_in v_in innerTy).1
            (fun ℓ hl => h ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inl hl)),
          (ih v_in innerTy).1
            (fun ℓ hl => h ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inr hl))]
      · intro h; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
        rename_i _ innerTy rk; cases rk <;> try dsimp only <;> try rfl
        rw [(call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F_in v_in innerTy).2
              (fun ℓ hl => h ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inl hl)),
            (ih v_in innerTy).2
              (fun ℓ hl => h ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inr hl)),
            Rat.add_zero]
    | fields ss ih =>
      intro v τ
      have hlist : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
          (∀ x ∈ xs, ∀ v' τ',
            ((∀ ℓ, x.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
              symBInnerFracSumCore krate L₁ R ℓ_phys x v' τ' = symBInnerFracSumCore krate L₂ R ℓ_phys x v' τ') ∧
            ((∀ ℓ, x.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
              symBInnerFracSumCore krate L₁ R ℓ_phys x v' τ' = 0)) →
          ((∀ x ∈ xs, ∀ ℓ, x.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
            symBInnerFracSumListCore krate L₁ R ℓ_phys xs fs τs =
              symBInnerFracSumListCore krate L₂ R ℓ_phys xs fs τs) ∧
          ((∀ x ∈ xs, ∀ ℓ, x.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
            symBInnerFracSumListCore krate L₁ R ℓ_phys xs fs τs = 0) := by
        intro xs; induction xs with
        | nil => intro fs τs _; cases fs <;> cases τs <;> simp [symBInnerFracSumListCore.eq_def]
        | cons x xs ihx =>
          intro fs τs hih; cases fs with
          | nil => cases τs <;> simp [symBInnerFracSumListCore.eq_def]
          | cons f fs => cases τs with
            | nil => simp [symBInnerFracSumListCore.eq_def]
            | cons t ts =>
              have ih1 := hih x (.head _) f t
              have ih2 := ihx fs ts (fun z hz => hih z (.tail _ hz))
              exact ⟨fun h => by rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only; rw [ih1.1 (h x (.head _)), ih2.1 (fun z hz => h z (.tail _ hz))],
                     fun h => by rw [symBInnerFracSumListCore.eq_def]; dsimp only; rw [ih1.2 (h x (.head _)), ih2.2 (fun z hz => h z (.tail _ hz)), Rat.add_zero]⟩
      have hss_eq : ∀ h : ∀ ℓ, (SymBInnerSnap.fields ss).containsLoan ℓ = true → L₁ ℓ = L₂ ℓ,
          ∀ x ∈ ss, ∀ ℓ, x.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ := fun h x hx ℓ hl =>
        h ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [List.any_eq_true]; exact ⟨⟨x, hx⟩, List.mem_attach _ _, hl⟩)
      have hss_ne : ∀ h : ∀ ℓ, (SymBInnerSnap.fields ss).containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys,
          ∀ x ∈ ss, ∀ ℓ, x.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys := fun h x hx ℓ hl =>
        h ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [List.any_eq_true]; exact ⟨⟨x, hx⟩, List.mem_attach _ _, hl⟩)
      constructor
      · intro h; rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
        cases v with
        | box _ =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact (ih s (.head _) _ _).1 (hss_eq h s (.head _)) | cons _ _ => rfl
        | borrowMut _ _ =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          rename_i _ _ k; cases k with | Shared => rfl | Mut => cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact (ih s (.head _) _ _).1 (hss_eq h s (.head _)) | cons _ _ => rfl
        | tuple fs =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          · rename_i τs; by_cases hs : (ss.length == fs.length && fs.length == τs.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).1 (hss_eq h)
          · rename_i id rs ts cs trs; cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys =>
            try dsimp only; by_cases hs : (ss.length == fs.length && fs.length == fTys.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).1 (hss_eq h)
        | variant tyId vid disc fs =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          rename_i tyId' rs ts cs trs; by_cases hty : (tyId == tyId') = true <;> simp only [hty, Bool.false_eq_true, ↓reduceIte]
          cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with | none => rfl | some vTys =>
          try dsimp only; by_cases hs : (ss.length == fs.length && fs.length == vTys.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (hlist ss _ _ ih).1 (hss_eq h)
        | array _ es =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          by_cases hs : (ss.length == es.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (hlist ss _ _ ih).1 (hss_eq h)
        | slice _ es =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          · by_cases hs : (ss.length == es.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).1 (hss_eq h)
          · by_cases hs : (ss.length == es.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).1 (hss_eq h)
        | _ => cases ovsStripPatterns τ <;> try dsimp only <;> rfl
      · intro h; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases v with
        | box _ =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact (ih s (.head _) _ _).2 (hss_ne h s (.head _)) | cons _ _ => rfl
        | borrowMut _ _ =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          rename_i _ _ k; cases k with | Shared => rfl | Mut => cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact (ih s (.head _) _ _).2 (hss_ne h s (.head _)) | cons _ _ => rfl
        | tuple fs =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          · rename_i τs; by_cases hs : (ss.length == fs.length && fs.length == τs.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).2 (hss_ne h)
          · rename_i id rs ts cs trs; cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys =>
            try dsimp only; by_cases hs : (ss.length == fs.length && fs.length == fTys.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).2 (hss_ne h)
        | variant tyId vid disc fs =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          rename_i tyId' rs ts cs trs; by_cases hty : (tyId == tyId') = true <;> simp only [hty, Bool.false_eq_true, ↓reduceIte]
          cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with | none => rfl | some vTys =>
          try dsimp only; by_cases hs : (ss.length == fs.length && fs.length == vTys.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (hlist ss _ _ ih).2 (hss_ne h)
        | array _ es =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          by_cases hs : (ss.length == es.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (hlist ss _ _ ih).2 (hss_ne h)
        | slice _ es =>
          cases ovsStripPatterns τ <;> try dsimp only <;> try rfl
          · by_cases hs : (ss.length == es.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).2 (hss_ne h)
          · by_cases hs : (ss.length == es.length) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact (hlist ss _ _ ih).2 (hss_ne h)
        | _ => cases ovsStripPatterns τ <;> try dsimp only <;> rfl
  exact aux e.inner e.valSym e.origTy

theorem callPush_containsSym_of_containsSymB {σ : SymId} :
    ∀ {v : SymVal}, v.containsSymB σ = true → v.containsSym σ = true
  | .symB _ _, h => by simp [SymVal.containsSymB, SymVal.containsSym] at h ⊢; exact h
  | .box _, h | .borrowMut _ _, h | .loanShr _ _, h => by
    simpa [SymVal.containsSym] using callPush_containsSym_of_containsSymB (by simpa [SymVal.containsSymB] using h)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨f, hf, callPush_containsSym_of_containsSymB hcf⟩
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h | .bot _, h
  | .loanMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .sym _ _, h
  | .ignored _, h => by simp [SymVal.containsSymB] at h

theorem call_valResFracSum_congr_L (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ ℓ, v.containsBorrowRes ℓ = true → L₁ ℓ = L₂ ℓ) →
      valResFracSum o₁ L₁ F ℓ_phys v = valResFracSum o₂ L₂ F ℓ_phys v
  | F, .borrowRes ℓ _, _, hL => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    rw [hL ℓ (by simp [SymVal.containsBorrowRes])]
  | F, .loanShr ℓ snap, ho, hL => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]; split; · rfl
    · exact call_valResFracSum_congr_L o₁ o₂ L₁ L₂ ℓ_phys F.atInner snap
        (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
        (fun ℓ' h => hL ℓ' (by simp [SymVal.containsBorrowRes, h]))
  | F, .box inner, ho, hL | F, .borrowMut _ inner, ho, hL => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    exact call_valResFracSum_congr_L o₁ o₂ L₁ L₂ ℓ_phys F.atInner inner
      (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
      (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsBorrowRes] using h))
  | F, .tuple fs, ho, hL | F, .variant _ _ _ fs, ho, hL
  | F, .array _ fs, ho, hL | F, .slice _ fs, ho, hL => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valResFracSum o₁ L₁ F' ℓ_phys g = valResFracSum o₂ L₂ F' ℓ_phys g) →
        valResFracSumList o₁ L₁ F ℓ_phys k gs = valResFracSumList o₂ L₂ F ℓ_phys k gs from
      this 0 fs fun g hg F' => call_valResFracSum_congr_L o₁ o₂ L₁ L₂ ℓ_phys F' g
        (fun ℓ' h => ho ℓ' (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
        (fun ℓ' h => hL ℓ' (by simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]
    | cons g gs ih => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _, .borrowShr _ _, _, _ | _, .bot _, _, _ | _, .loanMut _ _, _, _ | _, .ignored _, _, _
  | _, .sym _ _, _, _ | _, .symB _ _, _, _ | _, .bool _, _, _ | _, .int _ _, _, _ | _, .char _, _, _
  | _, .fnDef _, _, _ | _, .boxDerefPtr _ _, _, _ | _, .borrowFake _, _, _ => by
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

theorem call_valSymBShrFracSum_congr (o₁ o₂ : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L₁ L₂ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal),
      (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ σ entry, v.containsSymB σ = true → Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
        (∀ ℓ, entry.valSym.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) ∧
        (∀ ℓ, entry.inner.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
        (∀ ℓ, entry.inner.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ)) →
      valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys v = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys v
  | .symB σ _, _, hsb => by
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    cases hg : Γ_symB.get? σ with
    | none => rfl
    | some entry =>
      dsimp only
      have hp := hsb σ entry (by simp [SymVal.containsSymB]) hg
      have hin : entry.inner.shrFracSum o₁ L₁ ℓ_phys = entry.inner.shrFracSum o₂ L₂ ℓ_phys := by
        suffices aux : ∀ (inner : SymBInnerSnap),
            (∀ ℓ, inner.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
            (∀ ℓ, inner.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
            inner.shrFracSum o₁ L₁ ℓ_phys = inner.shrFracSum o₂ L₂ ℓ_phys from
          aux entry.inner hp.2.2.1 hp.2.2.2
        clear hg hsb hp
        intro inner; induction inner using SymBInnerSnap.ind with
        | none => intro _ _; rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]
        | shr v_in F_in sub _ _ _ ih =>
          intro ho_in hb_in
          rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
          rw [call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F_in v_in
              (fun ℓ h => ho_in ℓ (by rw [SymBInnerSnap.containsLoanShr.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inl h))
              (fun ℓ h => hb_in ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inl h)),
            ih (fun ℓ h => ho_in ℓ (by rw [SymBInnerSnap.containsLoanShr.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inr h))
               (fun ℓ h => hb_in ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inr h))]
        | fields ss ih =>
          intro ho_in hb_in
          rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
          suffices ∀ xs : List SymBInnerSnap,
              (∀ x ∈ xs, (∀ ℓ, x.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
                (∀ ℓ, x.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
                x.shrFracSum o₁ L₁ ℓ_phys = x.shrFracSum o₂ L₂ ℓ_phys) →
              (∀ x ∈ xs, (∀ ℓ, x.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
                (∀ ℓ, x.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ)) →
              SymBInnerSnap.shrFracSumList o₁ L₁ ℓ_phys xs = SymBInnerSnap.shrFracSumList o₂ L₂ ℓ_phys xs from
            this ss ih fun x hx =>
              ⟨fun ℓ h => ho_in ℓ (by rw [SymBInnerSnap.containsLoanShr.eq_def]; dsimp only; rw [List.any_eq_true]; exact ⟨⟨x, hx⟩, List.mem_attach _ _, h⟩),
               fun ℓ h => hb_in ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only; rw [List.any_eq_true]; exact ⟨⟨x, hx⟩, List.mem_attach _ _, h⟩)⟩
          intro xs hih hxs; induction xs with
          | nil => rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]
          | cons x xs ihx =>
            rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
            rw [hih x (.head _) (hxs x (.head _)).1 (hxs x (.head _)).2,
              ihx (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz))]
      rw [call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys entry.fracMap entry.valSym hp.1 hp.2.1, hin]
  | .loanShr ℓ snap, ho, hsb => by
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]; split; · rfl
    · exact call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_phys snap
        (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
        (fun σ entry h => hsb σ entry (by simp [SymVal.containsSymB, h]))
  | .box inner, ho, hsb | .borrowMut _ inner, ho, hsb => by
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    exact call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_phys inner
      (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
      (fun σ entry h => hsb σ entry (by simpa [SymVal.containsSymB] using h))
  | .tuple fs, ho, hsb | .variant _ _ _ fs, ho, hsb | .array _ fs, ho, hsb | .slice _ fs, ho, hsb => by
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    suffices ∀ gs, (∀ g ∈ gs, valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys g = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys g) →
        valSymBShrFracSumList o₁ Γ_symB L₁ ℓ_phys gs = valSymBShrFracSumList o₂ Γ_symB L₂ ℓ_phys gs from
      this fs fun g hg => call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_phys g
        (fun ℓ' h => ho ℓ' (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
        (fun σ entry h => hsb σ entry (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
    intro gs hih; induction gs with
    | nil => rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
    | cons g gs ih => rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _), ih (fun z hz => hih z (.tail _ hz))]
  | .bot _, _, _ | .loanMut _ _, _, _ | .ignored _, _, _ | .sym _ _, _, _
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .borrowFake _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ => by
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
termination_by v _ _ => (sizeOf v, 0)

theorem call_valSymBShrFracSum_zero_of_all_ne (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal),
      (∀ σ entry, v.containsSymB σ = true → Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) ∧
        (∀ ℓ, entry.inner.containsLoan ℓ = true → L ℓ ≠ ℓ_phys)) →
      valSymBShrFracSum o Γ_symB L ℓ_phys v = 0
  | .symB σ _, hsb => by
    rw [valSymBShrFracSum.eq_def]; dsimp only
    cases hg : Γ_symB.get? σ with
    | none => rfl
    | some entry =>
      dsimp only
      have hp := hsb σ entry (by simp [SymVal.containsSymB]) hg
      have hin : entry.inner.shrFracSum o L ℓ_phys = 0 := by
        suffices aux : ∀ (inner : SymBInnerSnap),
            (∀ ℓ, inner.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) →
            inner.shrFracSum o L ℓ_phys = 0 from
          aux entry.inner hp.2
        clear hg hsb hp
        intro inner; induction inner using SymBInnerSnap.ind with
        | none => intro _; rw [SymBInnerSnap.shrFracSum.eq_def]
        | shr v_in F_in sub _ _ _ ih =>
          intro hl_in
          rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only
          rw [call_valShrFracSum_zero_of_all_ne o L ℓ_phys F_in v_in
              (fun ℓ h => hl_in ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inl h)),
            ih (fun ℓ h => hl_in ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [Bool.or_eq_true]; exact Or.inr h)),
            Rat.add_zero]
        | fields ss ih =>
          intro hl_in
          rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only
          suffices ∀ xs : List SymBInnerSnap,
              (∀ x ∈ xs, (∀ ℓ, x.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) → x.shrFracSum o L ℓ_phys = 0) →
              (∀ x ∈ xs, ∀ ℓ, x.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) →
              SymBInnerSnap.shrFracSumList o L ℓ_phys xs = 0 from
            this ss ih fun x hx ℓ h =>
              hl_in ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; dsimp only; rw [List.any_eq_true]; exact ⟨⟨x, hx⟩, List.mem_attach _ _, h⟩)
          intro xs hih hxs; induction xs with
          | nil => rw [SymBInnerSnap.shrFracSumList.eq_def]
          | cons x xs ihx =>
            rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
            rw [hih x (.head _) (hxs x (.head _)),
              ihx (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz)), Rat.add_zero]
      rw [call_valShrFracSum_zero_of_all_ne o L ℓ_phys entry.fracMap entry.valSym hp.1, hin, Rat.add_zero]
  | .loanShr ℓ snap, hsb => by
    rw [valSymBShrFracSum.eq_def]; dsimp only; split; · rfl
    · exact call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys snap
        (fun σ entry h => hsb σ entry (by simp [SymVal.containsSymB, h]))
  | .box inner, hsb | .borrowMut _ inner, hsb => by
    rw [valSymBShrFracSum.eq_def]
    exact call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys inner
      (fun σ entry h => hsb σ entry (by simpa [SymVal.containsSymB] using h))
  | .tuple fs, hsb | .variant _ _ _ fs, hsb | .array _ fs, hsb | .slice _ fs, hsb => by
    rw [valSymBShrFracSum.eq_def]
    suffices ∀ gs, (∀ g ∈ gs, valSymBShrFracSum o Γ_symB L ℓ_phys g = 0) →
        valSymBShrFracSumList o Γ_symB L ℓ_phys gs = 0 from
      this fs fun g hg => call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys g
        (fun σ entry h => hsb σ entry (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
    intro gs hih; induction gs with
    | nil => rw [valSymBShrFracSumList.eq_def]
    | cons g gs ih => rw [valSymBShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _), ih (fun z hz => hih z (.tail _ hz)), Rat.add_zero]
  | .bot _, _ | .loanMut _ _, _ | .ignored _, _ | .sym _ _, _
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _
  | .boxDerefPtr _ _, _ | .borrowFake _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ => by
    rw [valSymBShrFracSum.eq_def]
termination_by v _ => (sizeOf v, 0)

theorem call_absEntries_congr_LS {krate : Crate} (o₁ o₂ : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, ∀ ℓ, e.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ e ∈ es, ∀ ℓ, e.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
      (∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true → Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
        (∀ ℓ, entry.inner.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)) →
      (∀ e ∈ es, ∀ σ entry, e.containsSymB σ = true → Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
        (∀ ℓ, entry.valSym.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) ∧
        (∀ ℓ, entry.inner.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
        (∀ ℓ, entry.inner.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ)) →
      absEntriesShrFracSum o₁ L₁ es fs ℓ_phys = absEntriesShrFracSum o₂ L₂ es fs ℓ_phys ∧
      absProjBorrowsShrFracSum krate Γ_symB L₁ ℓ_phys es = absProjBorrowsShrFracSum krate Γ_symB L₂ ℓ_phys es ∧
      absEntriesSymBShrFracSum o₁ Γ_symB L₁ es fs ℓ_phys = absEntriesSymBShrFracSum o₂ Γ_symB L₂ es fs ℓ_phys ∧
      absEntriesResFracSum o₁ L₁ es fs ℓ_phys = absEntriesResFracSum o₂ L₂ es fs ℓ_phys
  | [], _, _, _, _, _ => by
    simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
  | e :: es, [], ho, hb, hpb, hsb => by
    have ih := call_absEntries_congr_LS (krate := krate) o₁ o₂ Γ_symB L₁ L₂ ℓ_phys es []
      (fun g hg => ho g (.tail _ hg)) (fun g hg => hb g (.tail _ hg))
      (fun g hg => hpb g (.tail _ hg)) (fun g hg => hsb g (.tail _ hg))
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.2.1]; congr 1
    cases e with
    | projBorrows σ _ R =>
      dsimp only; cases hg : Γ_symB.get? σ with
      | none => rfl
      | some entry =>
        dsimp only
        have hp := hpb _ (.head _) σ entry (by simp [ovsAbsEntryContainsSymB]) hg
        rw [(call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R entry.fracMap entry.valSym entry.origTy).1 hp.1,
            (call_symBInnerFracSum_congr_or_zero krate L₁ L₂ R ℓ_phys entry).1 hp.2]
    | _ => rfl
  | e :: es, f :: fs, ho, hb, hpb, hsb => by
    have ih := call_absEntries_congr_LS (krate := krate) o₁ o₂ Γ_symB L₁ L₂ ℓ_phys es fs
      (fun g hg => ho g (.tail _ hg)) (fun g hg => hb g (.tail _ hg))
      (fun g hg => hpb g (.tail _ hg)) (fun g hg => hsb g (.tail _ hg))
    have hoe := ho e (.head _); have hbe := hb e (.head _)
    have hpbe := hpb e (.head _); have hsbe := hsb e (.head _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_cons, ih.1]; congr 1
      cases e with
      | borrowShr ℓ _ => cases f with
        | shr q => dsimp only [absEntryFracVal]; rw [hbe _ (by simp [AbsProjEntry.containsBorrowShrRes])]
        | _ => rfl
      | borrowMut ℓ v => cases f with
        | sub F_in =>
          dsimp only [absEntryFracVal]; cases v with
          | ignored _ => rfl
          | _ =>
            exact call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F_in _
              (fun ℓ h => hoe ℓ (by simpa [AbsProjEntry.containsLoanShr] using h))
              (fun ℓ h => hbe ℓ (by simpa [AbsProjEntry.containsBorrowShrRes] using h))
        | _ => rfl
      | loanShr ℓ snap => cases f with
        | sub F_in =>
          dsimp only [absEntryFracVal]; rw [hoe _ (by simp [AbsProjEntry.containsLoanShr])]; split; · rfl
          · exact call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F_in snap
              (fun ℓ h => hoe ℓ (by simp [AbsProjEntry.containsLoanShr, h]))
              (fun ℓ h => hbe ℓ (by simp [AbsProjEntry.containsBorrowShrRes, h]))
        | _ => rfl
      | _ => cases f <;> rfl
    · simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih.2.1]; congr 1
      cases e with
      | projBorrows σ _ R =>
        dsimp only; cases hg : Γ_symB.get? σ with
        | none => rfl
        | some entry =>
          dsimp only
          have hp := hpbe σ entry (by simp [ovsAbsEntryContainsSymB]) hg
          rw [(call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R entry.fracMap entry.valSym entry.origTy).1 hp.1,
              (call_symBInnerFracSum_congr_or_zero krate L₁ L₂ R ℓ_phys entry).1 hp.2]
      | _ => rfl
    · rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons, ih.2.2.1]; congr 1
      cases e with
      | borrowMut ℓ v => cases f with
        | sub _ =>
          dsimp only [absEntrySymBShrFracVal]; cases v with
          | ignored _ => rfl
          | _ =>
            exact call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_phys _
              (fun ℓ h => hoe ℓ (by simpa [AbsProjEntry.containsLoanShr] using h))
              (fun σ entry h => hsbe σ entry (by simpa [AbsProjEntry.containsSymB] using h))
        | _ => rfl
      | loanShr ℓ snap => cases f with
        | sub _ =>
          dsimp only [absEntrySymBShrFracVal]; rw [hoe _ (by simp [AbsProjEntry.containsLoanShr])]; split; · rfl
          · exact call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_phys snap
              (fun ℓ h => hoe ℓ (by simp [AbsProjEntry.containsLoanShr, h]))
              (fun σ entry h => hsbe σ entry (by simp [AbsProjEntry.containsSymB, h]))
        | _ => rfl
      | _ => cases f <;> rfl
    · rw [absEntriesResFracSum_cons, absEntriesResFracSum_cons, ih.2.2.2]; congr 1
      cases e with
      | borrowMut ℓ v => cases f with
        | sub F_in =>
          dsimp only [absEntryResFracVal]; cases v with
          | ignored _ => rfl
          | _ =>
            exact call_valResFracSum_congr_L o₁ o₂ L₁ L₂ ℓ_phys F_in _
              (fun ℓ h => hoe ℓ (by simpa [AbsProjEntry.containsLoanShr] using h))
              (fun ℓ h => hbe ℓ (by simpa [AbsProjEntry.containsBorrowShrRes] using
                SymVal.containsBorrowShrRes_of_containsBorrowRes h))
        | _ => rfl
      | loanShr ℓ snap => cases f with
        | sub F_in =>
          dsimp only [absEntryResFracVal]; rw [hoe _ (by simp [AbsProjEntry.containsLoanShr])]; split; · rfl
          · exact call_valResFracSum_congr_L o₁ o₂ L₁ L₂ ℓ_phys F_in snap
              (fun ℓ h => hoe ℓ (by simp [AbsProjEntry.containsLoanShr, h]))
              (fun ℓ h => hbe ℓ (by simp [AbsProjEntry.containsBorrowShrRes,
                SymVal.containsBorrowShrRes_of_containsBorrowRes h]))
        | _ => rfl
      | _ => cases f <;> rfl

theorem call_absEntries_zero_of_all_ne {krate : Crate} (o : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, ∀ ℓ, e.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) →
      (∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true → Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) ∧
        (∀ ℓ, entry.inner.containsLoan ℓ = true → L ℓ ≠ ℓ_phys)) →
      (∀ e ∈ es, ∀ σ entry, e.containsSymB σ = true → Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) ∧
        (∀ ℓ, entry.inner.containsLoan ℓ = true → L ℓ ≠ ℓ_phys)) →
      absEntriesShrFracSum o L es fs ℓ_phys = 0 ∧
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es = 0 ∧
      absEntriesSymBShrFracSum o Γ_symB L es fs ℓ_phys = 0 ∧
      absEntriesResFracSum o L es fs ℓ_phys = 0
  | [], _, _, _, _ => by
    simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
  | e :: es, [], hl, hpb, hsb => by
    have ih := call_absEntries_zero_of_all_ne (krate := krate) o Γ_symB L ℓ_phys es []
      (fun g hg => hl g (.tail _ hg)) (fun g hg => hpb g (.tail _ hg)) (fun g hg => hsb g (.tail _ hg))
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.2.1, Rat.add_zero]
    cases e with
    | projBorrows σ _ R =>
      dsimp only; cases hg : Γ_symB.get? σ with
      | none => rfl
      | some entry =>
        dsimp only
        have hp := hpb _ (.head _) σ entry (by simp [ovsAbsEntryContainsSymB]) hg
        rw [(call_typedValShrFracSum_congr_or_zero krate L L ℓ_phys R entry.fracMap entry.valSym entry.origTy).2 hp.1,
            (call_symBInnerFracSum_congr_or_zero krate L L R ℓ_phys entry).2 hp.2, Rat.add_zero]
    | _ => rfl
  | e :: es, f :: fs, hl, hpb, hsb => by
    have ih := call_absEntries_zero_of_all_ne (krate := krate) o Γ_symB L ℓ_phys es fs
      (fun g hg => hl g (.tail _ hg)) (fun g hg => hpb g (.tail _ hg)) (fun g hg => hsb g (.tail _ hg))
    have hle := hl e (.head _)
    have hpbe := hpb e (.head _); have hsbe := hsb e (.head _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [absEntriesShrFracSum_cons, ih.1, Rat.add_zero]
      cases e with
      | borrowShr ℓ _ => cases f with
        | shr q =>
          dsimp only [absEntryFracVal]
          simp only [beq_false_of_ne (hle ℓ (by simp [AbsProjEntry.containsLoan])), Bool.false_eq_true, ↓reduceIte]
        | _ => rfl
      | borrowMut ℓ v => cases f with
        | sub F_in =>
          dsimp only [absEntryFracVal]; cases v with
          | ignored _ => rfl
          | _ => exact call_valShrFracSum_zero_of_all_ne o L ℓ_phys F_in _ (fun ℓ h => hle ℓ (by simp [AbsProjEntry.containsLoan, h]))
        | _ => rfl
      | loanShr ℓ snap => cases f with
        | sub F_in =>
          dsimp only [absEntryFracVal]; split; · rfl
          · exact call_valShrFracSum_zero_of_all_ne o L ℓ_phys F_in snap (fun ℓ h => hle ℓ (by simp [AbsProjEntry.containsLoan, h]))
        | _ => rfl
      | _ => cases f <;> rfl
    · simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih.2.1, Rat.add_zero]
      cases e with
      | projBorrows σ _ R =>
        dsimp only; cases hg : Γ_symB.get? σ with
        | none => rfl
        | some entry =>
          dsimp only
          have hp := hpbe σ entry (by simp [ovsAbsEntryContainsSymB]) hg
          rw [(call_typedValShrFracSum_congr_or_zero krate L L ℓ_phys R entry.fracMap entry.valSym entry.origTy).2 hp.1,
              (call_symBInnerFracSum_congr_or_zero krate L L R ℓ_phys entry).2 hp.2, Rat.add_zero]
      | _ => rfl
    · rw [absEntriesSymBShrFracSum_cons, ih.2.2.1, Rat.add_zero]
      cases e with
      | borrowMut ℓ v => cases f with
        | sub _ =>
          dsimp only [absEntrySymBShrFracVal]; cases v with
          | ignored _ => rfl
          | _ =>
            exact call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys _
              (fun σ entry h => hsbe σ entry (by simp [AbsProjEntry.containsSymB, h]))
        | _ => rfl
      | loanShr ℓ snap => cases f with
        | sub _ =>
          dsimp only [absEntrySymBShrFracVal]; split; · rfl
          · exact call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys snap
              (fun σ entry h => hsbe σ entry (by simp [AbsProjEntry.containsSymB, h]))
        | _ => rfl
      | _ => cases f <;> rfl
    · rw [absEntriesResFracSum_cons, ih.2.2.2, Rat.add_zero]
      cases e with
      | borrowMut ℓ v => cases f with
        | sub F_in =>
          dsimp only [absEntryResFracVal]; cases v with
          | ignored _ => rfl
          | _ =>
            exact call_valResFracSum_zero_of_all_ne o L ℓ_phys F_in _ (fun ℓ h => hle ℓ (by simp [AbsProjEntry.containsLoan, h]))
        | _ => rfl
      | loanShr ℓ snap => cases f with
        | sub F_in =>
          dsimp only [absEntryResFracVal]; split; · rfl
          · exact call_valResFracSum_zero_of_all_ne o L ℓ_phys F_in snap (fun ℓ h => hle ℓ (by simp [AbsProjEntry.containsLoan, h]))
        | _ => rfl
      | _ => cases f <;> rfl

theorem call_containsSym_of_ovsAbsEntryContainsSymB {e : AbsProjEntry} {σ : SymId}
    (h : ovsAbsEntryContainsSymB e σ = true) : e.containsSym σ = true := by
  cases e with
  | projBorrows σ' _ _ => simpa [ovsAbsEntryContainsSymB, AbsProjEntry.containsSym] using h
  | borrowMut _ v =>
    simp only [ovsAbsEntryContainsSymB] at h
    simp only [AbsProjEntry.containsSym]
    exact callPush_containsSym_of_containsSymB h
  | loanShr _ sn =>
    simp only [ovsAbsEntryContainsSymB] at h
    simp only [AbsProjEntry.containsSym]
    exact callPush_containsSym_of_containsSymB h
  | _ => simp [ovsAbsEntryContainsSymB] at h

theorem call_ownsSnapFn_congr {S₁ S₂ : ShrLoanPin T GF Eff pc} {ℓ : LLBC.Loan}
    (h : S₁.get? ℓ = S₂.get? ℓ) : S₁.ownsSnapFn ℓ = S₂.ownsSnapFn ℓ := by
  unfold ShrLoanPin.ownsSnapFn; rw [h]

theorem call_rat_sum_map_eq_zero_of_sum_zero {α : Type _} :
    ∀ (xs : List α) (f : α → Rat), (∀ x ∈ xs, 0 ≤ f x) → (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, _, _, hx => by cases hx
  | x :: xs, f, hnn, hsum, y, hy => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have h1 := hnn x (.head _)
    have h2 : 0 ≤ (xs.map f).sum := by
      clear hsum h1 hy y
      suffices ∀ ys : List α, (∀ w ∈ ys, 0 ≤ f w) → 0 ≤ (ys.map f).sum from
        this xs (fun w hw => hnn w (.tail _ hw))
      intro ys hys; induction ys with
      | nil => exact Rat.le_refl
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Rat.add_nonneg (hys z (.head _)) (ih fun w hw => hys w (.tail _ hw))
    have hz1 : f x = 0 := by grind
    have hz2 : (xs.map f).sum = 0 := by grind
    rcases List.mem_cons.mp hy with rfl | htl
    · exact hz1
    · exact call_rat_sum_map_eq_zero_of_sum_zero xs f (fun w hw => hnn w (.tail _ hw)) hz2 y htl

theorem call_lookupDagAbsId?_some_of_mem_map_fst {pairs : List (RegionVar × AbsId)}
    {ρ : RegionVar} (hmem : ρ ∈ pairs.map Prod.fst) :
    (lookupDagAbsId? pairs ρ).isSome = true := by
  induction pairs with
  | nil => simp at hmem
  | cons p ps ih =>
    rcases p with ⟨r, id⟩
    simp only [lookupDagAbsId?, List.findSome?_cons]
    by_cases h : r = ρ
    · subst h; simp
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      exact ih (by simp only [List.map_cons, List.mem_cons] at hmem; rcases hmem with rfl | ht; exact absurd rfl h; exact ht)

theorem call_lookupDagAbsId?_inj_of_nodup {pairs : List (RegionVar × AbsId)}
    (hnd : (pairs.map Prod.snd).Nodup) {ρ₁ ρ₂ : RegionVar}
    (h1 : (lookupDagAbsId? pairs ρ₁).isSome = true) (h2 : (lookupDagAbsId? pairs ρ₂).isSome = true)
    (heq : (lookupDagAbsId? pairs ρ₁).getD 0 = (lookupDagAbsId? pairs ρ₂).getD 0) :
    ρ₁ = ρ₂ := by
  obtain ⟨id1, hlk1⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨id2, hlk2⟩ := Option.isSome_iff_exists.mp h2
  rw [hlk1, hlk2] at heq; dsimp only [Option.getD] at heq; subst heq
  exact lookupDagAbsId?_inj hnd hlk1 hlk2

end Stage7PushCallDagCore

section Stage7FlatCallHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem call_eraseSlotTy_ne_ref :
    ∀ (τ : SymTy) (ρ inner kd), τ.eraseSlotTy ≠ .ref ρ inner kd
  | .ref _ inner _, ρ', i', k', h =>
    call_eraseSlotTy_ne_ref inner ρ' i' k' (by simpa [SymTy.eraseSlotTy] using h)
  | .scalar _, _, _, _, h | .rawPtr _ _, _, _, _, h | .fnDef _ _, _, _, _, h | .fnPtr _ _, _, _, _, h
  | .typeVar _, _, _, _, h | .traitType _ _, _, _, _, h | .never, _, _, _, h | .pattern _ _, _, _, _, h
  | .tuple _, _, _, _, h | .array _ _, _, _, _, h | .slice _, _, _, _, h | .adt _ _ _ _ _, _, _, _, h
  | .box _, _, _, _, h => by simp [SymTy.eraseSlotTy] at h

private theorem call_getTyped?_match1_not_arr {τ' : SymTy}
    {motive : SymTy → (τ : SymTy) → ¬τ' = τ → ¬τ'.eraseSlotTy = τ.eraseSlotTy → Sort _}
    (x τ : SymTy) (h : ¬τ' = τ) (he : ¬τ'.eraseSlotTy = τ.eraseSlotTy)
    (hnotArr : ∀ e₂ len, τ ≠ .array e₂ len)
    (arm1 : ∀ (e₁' e₂ : SymTy) (len : Nat) (h : ¬τ' = .array e₂ len)
      (he : ¬τ'.eraseSlotTy = (SymTy.array e₂ len).eraseSlotTy),
      x = .slice e₁' → motive (.slice e₁') (.array e₂ len) h he)
    (arm2 : ∀ (x₁ x₂ : SymTy) (h : ¬τ' = x₂) (he : ¬τ'.eraseSlotTy = x₂.eraseSlotTy),
      x = x₁ → motive x₁ x₂ h he) :
    SlotValMap.getTyped?.match_1 τ' motive x τ h he arm1 arm2 = arm2 x τ h he rfl := by
  cases x <;> cases τ <;> try rfl
  exact absurd rfl (hnotArr _ _)

private theorem call_getTyped?_match1_not_slice {τ' : SymTy}
    {motive : SymTy → (τ : SymTy) → ¬τ' = τ → ¬τ'.eraseSlotTy = τ.eraseSlotTy → Sort _}
    (x τ : SymTy) (h : ¬τ' = τ) (he : ¬τ'.eraseSlotTy = τ.eraseSlotTy)
    (hnotSlice : ∀ e₁', x ≠ .slice e₁')
    (arm1 : ∀ (e₁' e₂ : SymTy) (len : Nat) (h : ¬τ' = .array e₂ len)
      (he : ¬τ'.eraseSlotTy = (SymTy.array e₂ len).eraseSlotTy),
      x = .slice e₁' → motive (.slice e₁') (.array e₂ len) h he)
    (arm2 : ∀ (x₁ x₂ : SymTy) (h : ¬τ' = x₂) (he : ¬τ'.eraseSlotTy = x₂.eraseSlotTy),
      x = x₁ → motive x₁ x₂ h he) :
    SlotValMap.getTyped?.match_1 τ' motive x τ h he arm1 arm2 = arm2 x τ h he rfl := by
  cases x <;> cases τ <;> try rfl
  exact absurd rfl (hnotSlice _)

private theorem call_getTyped?_match1_of_eq_slice_const {τ' : SymTy} {α : SymTy → Type _}
    {x e₁' e₂ : SymTy} {len : Nat}
    (h : ¬τ' = .array e₂ len) (he : ¬τ'.eraseSlotTy = (SymTy.array e₂ len).eraseSlotTy)
    (hx : x = .slice e₁')
    (arm1 : ∀ (e₁'' e₂' : SymTy) (len' : Nat) (_h : ¬τ' = .array e₂' len')
      (_he : ¬τ'.eraseSlotTy = (SymTy.array e₂' len').eraseSlotTy),
      x = .slice e₁'' → α (.array e₂' len'))
    (arm2 : ∀ (x₁ x₂ : SymTy) (_h : ¬τ' = x₂) (_he : ¬τ'.eraseSlotTy = x₂.eraseSlotTy),
      x = x₁ → α x₂) :
    SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => α x₂) x (.array e₂ len) h he arm1 arm2 =
      arm1 e₁' e₂ len h he hx := by
  subst hx; rfl

theorem call_slotValMap_getTyped?_of_eraseSlotTy_eq {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {k : BackSlotKey} {τ₁ τ₂ : SymTy} {a : ctx.carrier τ₁}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (hno : (∃ a₀, m k = some ⟨τ₁, a₀⟩) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (hg : m.getTyped? k τ₁ = some a) :
    m.getTyped? k τ₂ = some (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a) := by
  unfold SlotValMap.getTyped? at hg ⊢
  cases hm : m k with
  | none => simp [hm] at hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    simp only [hm] at hg ⊢
    by_cases h1 : τ' = τ₁
    · subst h1; simp only [↓reduceDIte, Option.some.injEq] at hg; subst hg
      by_cases h2 : τ' = τ₂
      · subst h2; simp
      · simp [h2, her]
    · simp only [h1, ↓reduceDIte] at hg
      by_cases h2 : τ'.eraseSlotTy = τ₁.eraseSlotTy
      · simp only [h2, ↓reduceDIte, Option.some.injEq] at hg; subst hg
        by_cases h3 : τ' = τ₂
        · subst h3; simp [cast_cast]
        · have he2 : τ'.eraseSlotTy = τ₂.eraseSlotTy := h2.trans her
          simp [h3, he2, cast_cast]
      · simp only [h2, ↓reduceDIte] at hg
        rcases hno with ⟨a₀, hm₀⟩ | hnoRef
        · rw [hm] at hm₀; cases hm₀; exact absurd rfl h1
        · cases τ₁ with
          | array e₂ len =>
            cases τ₂ with
            | array e₃ len' =>
              simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her
              obtain ⟨he23, rfl⟩ := her
              have hne_s : τ' ≠ SymTy.array e₃ len := by
                intro hc; subst hc; exact h2 (by simp [SymTy.eraseSlotTy, he23])
              have hne_er : τ'.eraseSlotTy ≠ (SymTy.array e₃ len).eraseSlotTy := by
                intro hc; apply h2; rw [hc, SymTy.eraseSlotTy, SymTy.eraseSlotTy, he23]
              simp only [hne_s, ↓reduceDIte, hne_er]
              change SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => Option (ctx.carrier x₂))
                τ'.eraseSlotTy (SymTy.array e₂ len) h1 h2 _ _ = some a at hg
              change SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => Option (ctx.carrier x₂))
                τ'.eraseSlotTy (SymTy.array e₃ len) hne_s hne_er _ _ = _
              by_cases hsl : ∃ e₁', τ'.eraseSlotTy = .slice e₁'
              · obtain ⟨e₁', h_er1⟩ := hsl
                rw [call_getTyped?_match1_of_eq_slice_const h1 h2 h_er1] at hg
                rw [call_getTyped?_match1_of_eq_slice_const hne_s hne_er h_er1]
                split at hg
                · rename_i he₂; split at hg
                  · rename_i hlen
                    simp only [Option.some.injEq] at hg; subst hg
                    have he₃ : e₁' = e₃.eraseSlotTy := he₂.trans he23
                    simp only [he₃, ↓reduceDIte]
                    have h_c : ctx.carrier τ' = List (ctx.carrier e₁') :=
                      (ctx.carrier_eq_of_eraseSlotTy_eq (by rw [h_er1, he₂]; simp [SymTy.eraseSlotTy, oss_eraseSlotTy_idem])).trans
                        (ctx.carrier_slice e₁')
                    have hlen' : ((cast h_c a') : List (ctx.carrier e₁')).length = len := by
                      simpa using beq_iff_eq.mp hlen
                    have hb : (((cast h_c a') : List (ctx.carrier e₁')).length == len) = true := beq_iff_eq.mpr hlen'
                    simp only [hb, ↓reduceIte, Option.some.injEq]
                    apply eq_of_heq
                    refine HEq.trans (b := a') ?_ (HEq.symm ?_)
                    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ a'))
                    · exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ a')))
                  · cases hg
                · cases hg
              · rw [call_getTyped?_match1_not_slice _ _ h1 h2 (fun e hc => hsl ⟨e, hc⟩)] at hg
                cases hg
            | ref ρ inner kd => exact absurd rfl (hnoRef ρ inner kd)
            | _ => simp [SymTy.eraseSlotTy] at her
          | _ =>
            change SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => Option (ctx.carrier x₂))
              τ'.eraseSlotTy _ h1 h2 _ _ = some a at hg
            rw [call_getTyped?_match1_not_arr _ _ h1 h2 (fun _ _ hc => by cases hc)] at hg
            cases hg

theorem call_readSlotKeysRightProd?_repack {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (ps : List (Σ τ : SymTy, ctx.carrier τ)),
      ks.length = τs.length → ps.map Sigma.fst = τs →
      (∀ (i : Nat) (hi : i < ks.length),
        ∃ p_i, ps[i]? = some p_i ∧ m.getTyped? ks[i] p_i.1 = some p_i.2) →
      ∃ a_in : rightProdType (τs.map ctx.carrier),
        readSlotKeysRightProd? ctx m ks τs = some a_in ∧ unpackRightProd ctx τs a_in = ps
  | [], [], [], _, _, _ => ⟨(), rfl, rfl⟩
  | [k], [τ], [⟨τ', a⟩], _, hmap, hall => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨rfl, _⟩ := hmap
    obtain ⟨p₀, hp₀, hg₀⟩ := hall 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp₀
    subst hp₀
    simp only [List.getElem_cons_zero] at hg₀
    exact ⟨a, by simp only [readSlotKeysRightProd?]; exact hg₀, rfl⟩
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, ⟨τ₁', a₁⟩ :: p₂ :: ps, hlen, hmap, hall => by
    simp only [List.map_cons] at hmap
    injection hmap with h1 hmap_tl; subst h1
    obtain ⟨p₀, hp₀, hg₀⟩ := hall 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp₀
    subst hp₀
    simp only [List.getElem_cons_zero] at hg₀
    have htl := call_readSlotKeysRightProd?_repack (k₂ :: ks) (τ₂ :: τs) (p₂ :: ps)
      (Nat.succ.inj hlen) hmap_tl (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
    obtain ⟨tl, hr_tl, hu_tl⟩ := htl
    refine ⟨(a₁, tl), ?_, ?_⟩
    · simp only [readSlotKeysRightProd?, bind, Option.bind]; rw [hg₀, hr_tl]; rfl
    · simp only [unpackRightProd]; exact congrArg (⟨τ₁', a₁⟩ :: ·) hu_tl
  | [], _ :: _, _, hlen, _, _ | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | [_], [_], [], _, hmap, _ | [_], [_], _ :: _ :: _, _, hmap, _ => by simp at hmap
  | _ :: _ :: _, _ :: _ :: _, [], _, hmap, _ | _ :: _ :: _, _ :: _ :: _, [_], _, hmap, _ => by simp at hmap

theorem call_ownMutPlace_congr_eraseSlotTy
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {γt : LLBCThreadId} {b : MutPlaceBind T GF Eff pc} {τ₁ τ₂ : SymTy}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF} :
    OwnMutBindPlace env ctx bridge γt b τ₁ a₁ shrPool mutNestedTicket OpaqueBorrowAdtSpec.empty ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)
        shrPool mutNestedTicket OpaqueBorrowAdtSpec.empty := by
  unfold OwnMutBindPlace
  split <;> dsimp only
  · by_cases he : τ₁.eraseSlotTy = b.innerTy.eraseSlotTy
    · have he2 : τ₂.eraseSlotTy = b.innerTy.eraseSlotTy := her.symm.trans he
      simp only [he, he2, ↓reduceDIte, cast_cast]; exact .rfl
    · have he2 : τ₂.eraseSlotTy ≠ b.innerTy.eraseSlotTy := fun h => he (her.trans h)
      simp only [he, he2, ↓reduceDIte]; exact .rfl
  · by_cases he : τ₁.eraseSlotTy = b.innerTy.eraseSlotTy
    · have he2 : τ₂.eraseSlotTy = b.innerTy.eraseSlotTy := her.symm.trans he
      simp only [he, he2, ↓reduceDIte, cast_cast]; exact .rfl
    · have he2 : τ₂.eraseSlotTy ≠ b.innerTy.eraseSlotTy := fun h => he (her.trans h)
      simp only [he, he2, ↓reduceDIte]; exact .rfl

theorem call_ownMutPlace_eq_of_flat {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {γt : LLBCThreadId} {b : MutPlaceBind T GF Eff pc}
    {slotTy : SymTy} (a_slot : ctx.carrier slotTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mt₁ mt₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (op₁ op₂ : OpaqueBorrowAdtSpec T GF Eff pc)
    (hflat : b.innerTy.hasBorrows = false ∨ (env.resolve? b.innerTy).isSome = true) :
    OwnMutBindPlace env ctx bridge γt b slotTy a_slot shrPool mt₁ op₁ =
      OwnMutBindPlace env ctx bridge γt b slotTy a_slot shrPool mt₂ op₂ := by
  unfold OwnMutBindPlace
  split
  · rfl
  · rename_i hres_none
    rcases hflat with hnb | hsome
    · split
      · simp [ownNestedMutTargetValCore.eq_def, hnb]
      · rfl
    · rw [hres_none] at hsome; cases hsome

theorem call_ownMutBindSlotsExact_eq_of_flat {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {γt : LLBCThreadId} :
    ∀ {bs : List (MutPlaceBind T GF Eff pc)} {slots : List (Σ τ : SymTy, ctx.carrier τ)}
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (mt₁ mt₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (op₁ op₂ : OpaqueBorrowAdtSpec T GF Eff pc),
      (∀ b ∈ bs, b.innerTy.hasBorrows = false ∨ (env.resolve? b.innerTy).isSome = true) →
      OwnMutBindSlotsExact env ctx bridge γt bs slots shrPool mt₁ op₁ =
        OwnMutBindSlotsExact env ctx bridge γt bs slots shrPool mt₂ op₂
  | [], [], _, _, _, _, _, _ => rfl
  | b :: bs, ⟨τ, a⟩ :: rest, shrPool, mt₁, mt₂, op₁, op₂, hfl => by
    simp only [OwnMutBindSlotsExact]
    rw [call_ownMutPlace_eq_of_flat a shrPool mt₁ mt₂ op₁ op₂ (hfl b (.head _)),
      call_ownMutBindSlotsExact_eq_of_flat shrPool mt₁ mt₂ op₁ op₂ (fun b' hb' => hfl b' (.tail _ hb'))]
  | [], _ :: _, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _ => rfl

theorem call_ownMutPlace_of_hiLoanMut
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} (hEnv : HiEnvEraseCoherent env ctx bridge)
    {p : BackSlotKey × SymTy} {b : MutPlaceBind T GF Eff pc}
    (hm : CallRetMutMatch env L p b) (heq_reg : b.innerTy.eqUpToRegions p.2 = true)
    {τ_slot : SymTy} (her_slot : τ_slot.eraseSlotTy = p.2.eraseSlotTy) (a_slot : ctx.carrier τ_slot) :
    (b.loan ↦addr b.place) -∗ PlaceInboundsFor b.H_in b.place -∗
    LoanMutSlotPayload env ctx bridge L γt slotRes U p.1 p.2
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq her_slot) a_slot) -∗
    OwnMutBindPlace env ctx bridge γt b τ_slot a_slot := by
  rcases hm with ⟨ℓ, hpk, hLℓ, her_bp, hnb_b, hnb_p, hal, huns_p, hnsl, hres_p⟩
  have hres_eq := hEnv heq_reg her_bp
  have hres_b : env.resolve? b.innerTy = some b.H_in := hres_eq.1.trans hres_p
  iintro #Haddr #Hinb Hpay
  irevert Hpay; rw [hpk]; unfold LoanMutSlotPayload; dsimp only
  split <;> rename_i hres' <;> (rw [hres_p] at hres'; cases hres')
  iintro Hpay
  icases Hpay with ⟨%a_hi, %hrel_p, Hbr | Hbr⟩
  · icases Hbr with ⟨%_, Htok⟩
    irevert Htok; rw [hLℓ]; iintro Htok
    icases hiLoanMutTok_addr_agree b.H_in γt b.loan b.place a_hi $$ Haddr Htok with ⟨%v_in, _, Hown⟩
    unfold OwnMutBindPlace; dsimp only
    split <;> rename_i hres_U' <;> (rw [hres_b] at hres_U'; cases hres_U')
    have he_sb : τ_slot.eraseSlotTy = b.innerTy.eraseSlotTy := her_slot.trans her_bp.symm
    simp only [he_sb, ↓reduceDIte]
    iexists v_in, a_hi; isplitr
    · ipureintro
      exact ⟨hal, (hres_eq.2 b.H_in hres_b hres_p _ a_hi).mpr (by simpa [cast_cast] using hrel_p)⟩
    · iframe Haddr Hown Hinb
  · icases Hbr with ⟨%_, %_, %_, %_, %_, %_, %_, %⟨⟨e_sl, hsl⟩, _⟩, _⟩
    exact False.elim (hnsl e_sl hsl)

theorem call_inTokBag_of_wireSlotBag
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} :
    ∀ {ks : List (BackSlotKey × SymTy)} {inSlots : List SymTy} {m : SlotValMap ctx},
      (∀ p ∈ ks, ∃ ℓ, p.1 = .loan ℓ) →
      List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy) ks inSlots →
      WireSlotBag env ctx bridge L γt slotRes U ks m -∗
      ∃ a_in : rightProdType (inSlots.map ctx.carrier),
        ⌜readSlotKeysRightProd? ctx m (ks.map Prod.fst) inSlots = some a_in⌝ ∗
        [∗list] q ∈ ks.zip (unpackRightProd ctx inSlots a_in),
          ∃ her : q.2.1.eraseSlotTy = q.1.2.eraseSlotTy,
            LoanMutSlotPayload env ctx bridge L γt slotRes U q.1.1 q.1.2
              (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) q.2.2) := by
  intro ks inSlots m hloan hτs
  suffices hps :
      WireSlotBag env ctx bridge L γt slotRes U ks m -∗
      ∃ ps : List (Σ τ : SymTy, ctx.carrier τ),
        ⌜ps.map Sigma.fst = inSlots ∧
         ∀ (i : Nat) (hi : i < (ks.map Prod.fst).length),
           ∃ p_i, ps[i]? = some p_i ∧ m.getTyped? (ks.map Prod.fst)[i] p_i.1 = some p_i.2⌝ ∗
        [∗list] q ∈ ks.zip ps,
          ∃ her : q.2.1.eraseSlotTy = q.1.2.eraseSlotTy,
            LoanMutSlotPayload env ctx bridge L γt slotRes U q.1.1 q.1.2
              (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) q.2.2) by
    iintro Hbag
    icases hps $$ Hbag with ⟨%ps, %⟨hmap, hall⟩, Htoks⟩
    obtain ⟨a_in, hr_eq, hu_eq⟩ := call_readSlotKeysRightProd?_repack (ks.map Prod.fst) inSlots ps
      (by simp [hτs.length_eq]) hmap hall
    iexists a_in; isplitr; · ipureintro; exact hr_eq
    rw [hu_eq]; iexact Htoks
  induction ks generalizing inSlots with
  | nil =>
    cases hτs; iintro _; iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun i hi => by simp at hi⟩
    simp only [List.zip_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons p ks' ih =>
    cases hτs with
    | cons hτ_hd hτ_tl =>
      rename_i τ_slot inSlots'
      obtain ⟨ℓ, hpk⟩ := hloan p (.head _)
      have her_slot : τ_slot.eraseSlotTy = p.2.eraseSlotTy := by rw [hτ_hd]; exact oss_eraseSlotTy_idem p.2
      iintro Hbag
      icases (WireSlotBag_cons env ctx bridge L γt slotRes p ks' m).1 $$ Hbag with ⟨Hent_hd, Hbag_tl⟩
      irevert Hent_hd; unfold SlotResEntry
      iintro ⟨%a_p, %⟨hg_p, _⟩, Hpay⟩
      let a_slot : ctx.carrier τ_slot := cast (ctx.carrier_eq_of_eraseSlotTy_eq her_slot.symm) a_p
      have ha_rw : cast (ctx.carrier_eq_of_eraseSlotTy_eq her_slot) a_slot = a_p := by simp [a_slot, cast_cast]
      icases ih (fun q hq => hloan q (.tail _ hq)) hτ_tl $$ Hbag_tl with ⟨%ps', %⟨hmap', hall'⟩, Htoks_tl⟩
      iexists (⟨τ_slot, a_slot⟩ :: ps')
      isplitr
      · ipureintro; refine ⟨by simp [hmap'], fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨⟨τ_slot, a_slot⟩, rfl, ?_⟩
          have hno_rp : ∀ ρ inner kd, τ_slot ≠ .ref ρ inner kd := by
            rw [hτ_hd]; exact call_eraseSlotTy_ne_ref p.2
          exact call_slotValMap_getTyped?_of_eraseSlotTy_eq her_slot.symm (Or.inr hno_rp) hg_p
        | succ i' => exact hall' i' (Nat.lt_of_succ_lt_succ hi)
      · simp only [List.zip_cons_cons]
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitr [Htoks_tl]
        · iexists her_slot; rw [ha_rw]; iexact Hpay
        · iexact Htoks_tl

theorem call_ownMutBindSlotsExact_of_inTokBag
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} (hEnv : HiEnvEraseCoherent env ctx bridge) :
    ∀ {ks : List (BackSlotKey × SymTy)} {bs : List (MutPlaceBind T GF Eff pc)}
      {ps : List (Σ τ : SymTy, ctx.carrier τ)},
      List.Forall₂ (CallRetMutMatch env L) ks bs → ks.length = ps.length →
      (∀ b ∈ bs, ∀ p_t, p_t.hasBorrows = false → b.innerTy.eraseSlotTy = p_t.eraseSlotTy →
        b.innerTy.eqUpToRegions p_t = true) →
      ([∗list] b ∈ bs, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) -∗
      ([∗list] q ∈ ks.zip ps,
        ∃ her : q.2.1.eraseSlotTy = q.1.2.eraseSlotTy,
          LoanMutSlotPayload env ctx bridge L γt slotRes U q.1.1 q.1.2
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) q.2.2)) -∗
      OwnMutBindSlotsExact env ctx bridge γt bs ps := by
  intro ks bs ps hmat hlen heq_r
  induction hmat generalizing ps with
  | nil => cases ps with | cons _ _ => simp at hlen | nil => iintro _ _; unfold OwnMutBindSlotsExact; itrivial
  | @cons p b ks' bs' hpb htl ih =>
    cases ps with
    | nil => simp at hlen
    | cons hd ps' =>
      rcases hd with ⟨τ_slot, a_slot⟩
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases hpb with ⟨ℓ, hpk, hLℓ, her_bp, hnb_b, hnb_p, hal, huns_p, hnsl, hres_p⟩
      have hm_pb : CallRetMutMatch env L p b := ⟨ℓ, hpk, hLℓ, her_bp, hnb_b, hnb_p, hal, huns_p, hnsl, hres_p⟩
      iintro Hmuts Htoks
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hmuts with ⟨⟨#Haddr_hd, #Hinb_hd⟩, Hmuts_tl⟩
      irevert Htoks; simp only [List.zip_cons_cons]; iintro Htoks
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Htoks with ⟨⟨%her_slot, Hpay⟩, Htoks_tl⟩
      ihave Hown_hd := call_ownMutPlace_of_hiLoanMut hEnv hm_pb (heq_r b (.head _) p.2 hnb_p her_bp)
        her_slot a_slot $$ Haddr_hd Hinb_hd Hpay
      ihave Hown_tl := ih hlen (fun b' hb' => heq_r b' (.tail _ hb')) $$ Hmuts_tl Htoks_tl
      iapply (show iprop(OwnMutBindPlace env ctx bridge γt b τ_slot a_slot ∗
          OwnMutBindSlotsExact env ctx bridge γt bs' ps') ⊢@{IProp GF}
          OwnMutBindSlotsExact env ctx bridge γt (b :: bs') (⟨τ_slot, a_slot⟩ :: ps')
        from BI.entails_refl (PROP := IProp GF))
      isplitl [Hown_hd]; · iexact Hown_hd
      · iexact Hown_tl

theorem call_writeSlotKeysRightProd_matches {ctx : PolyTyCtx Eff krate fd}
    {env : HiTypeEnv T GF Eff pc} {bridge : HiCarrierBridge env ctx} {γt : LLBCThreadId} :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (origTys : List (BackSlotKey × SymTy))
      (m m' : SlotValMap ctx) (a : rightProdType (τs.map ctx.carrier))
      (bs : List (MutPlaceBind T GF Eff pc)) (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF},
      ks.Nodup → ks.length = τs.length → origTys.map Prod.fst = ks →
      List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy) origTys τs →
      writeSlotKeysRightProd ctx m ks τs a = some m' →
      ∃ a_slots : List (Σ t : SymTy, ctx.carrier t),
        CallArgsSlotMatchesMap ctx m' origTys a_slots ∧
        (OwnMutBindSlotsExact env ctx bridge γt bs (unpackRightProd ctx τs a)
            shrPool mutNestedTicket OpaqueBorrowAdtSpec.empty ⊢@{IProp GF}
          OwnMutBindSlotsExact env ctx bridge γt bs a_slots
            shrPool mutNestedTicket OpaqueBorrowAdtSpec.empty)
  | [], [], [], _, _, _, bs, shrPool, _, _, _, _, _, _ =>
    ⟨[], trivial, by cases bs <;> exact BI.entails_refl (PROP := IProp GF)⟩
  | [k], [τ], [p], m, m', a, bs, shrPool, mutNestedTicket, _, _, hmap, hτs, hw => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨rfl, _⟩ := hmap
    cases hτs with | cons hτ_hd _ =>
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    have her : τ.eraseSlotTy = p.2.eraseSlotTy := by rw [hτ_hd, oss_eraseSlotTy_idem]
    let a_p : ctx.carrier p.2 := cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a
    refine ⟨[⟨p.2, a_p⟩], ⟨rfl, ?_, trivial⟩, ?_⟩
    · exact call_slotValMap_getTyped?_of_eraseSlotTy_eq her
        (Or.inl ⟨a, by simp [SlotValMap.insert]⟩) (SlotValMap.getTyped?_insert_self m p.1 τ a)
    · cases bs with
      | nil => exact BI.entails_refl (PROP := IProp GF)
      | cons b bs' =>
        cases bs' with
        | cons _ _ =>
          simp only [unpackRightProd, OwnMutBindSlotsExact]
          exact BI.sep_mono (call_ownMutPlace_congr_eraseSlotTy her a shrPool) (BI.entails_refl (PROP := IProp GF))
        | nil =>
          simp only [unpackRightProd, OwnMutBindSlotsExact]
          exact BI.sep_mono (call_ownMutPlace_congr_eraseSlotTy her a shrPool) (BI.entails_refl (PROP := IProp GF))
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, p₁ :: p₂ :: origs, m, m', (a₁, tl), bs, shrPool, mutNestedTicket, hnd, hlen, hmap, hτs, hw => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons] at hmap
    injection hmap with h1 hmap_tl; subst h1
    cases hτs with | cons hτ_hd hτ_tl =>
    rw [writeSlotKeysRightProd] at hw
    have her : τ₁.eraseSlotTy = p₁.2.eraseSlotTy := by rw [hτ_hd, oss_eraseSlotTy_idem]
    let a_p : ctx.carrier p₁.2 := cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁
    have hg1 : m'.getTyped? p₁.1 p₁.2 = some a_p := by
      have heq := writeSlotKeysRightProd_eq_of_not_mem (k₂ :: ks) (τ₂ :: τs) (m.insert p₁.1 τ₁ a₁) m' tl p₁.1 hnd.1 hw
      rw [SlotValMap.getTyped?_congr heq]
      exact call_slotValMap_getTyped?_of_eraseSlotTy_eq her
        (Or.inl ⟨a₁, by simp [SlotValMap.insert]⟩) (SlotValMap.getTyped?_insert_self m p₁.1 τ₁ a₁)
    cases bs with
    | nil =>
      obtain ⟨slots_tl, hm_tl, _⟩ := call_writeSlotKeysRightProd_matches (env := env) (bridge := bridge) (γt := γt)
        (k₂ :: ks) (τ₂ :: τs) (p₂ :: origs) (m.insert p₁.1 τ₁ a₁) m' tl [] shrPool
        (mutNestedTicket := mutNestedTicket) hnd.2 (Nat.succ.inj hlen) hmap_tl hτ_tl hw
      exact ⟨⟨p₁.2, a_p⟩ :: slots_tl, ⟨rfl, hg1, hm_tl⟩, by simp [OwnMutBindSlotsExact]; exact BI.entails_refl (PROP := IProp GF)⟩
    | cons b bs' =>
      obtain ⟨slots_tl, hm_tl, hown_tl⟩ := call_writeSlotKeysRightProd_matches (env := env) (bridge := bridge) (γt := γt)
        (k₂ :: ks) (τ₂ :: τs) (p₂ :: origs) (m.insert p₁.1 τ₁ a₁) m' tl bs' shrPool
        (mutNestedTicket := mutNestedTicket) hnd.2 (Nat.succ.inj hlen) hmap_tl hτ_tl hw
      refine ⟨⟨p₁.2, a_p⟩ :: slots_tl, ⟨rfl, hg1, hm_tl⟩, ?_⟩
      have hu_step : unpackRightProd ctx (τ₁ :: τ₂ :: τs) (a₁, tl) =
          ⟨τ₁, a₁⟩ :: unpackRightProd ctx (τ₂ :: τs) tl := rfl
      rw [hu_step]; simp only [OwnMutBindSlotsExact]
      exact BI.sep_mono (call_ownMutPlace_congr_eraseSlotTy her a₁ shrPool) hown_tl
  | [], _ :: _, _, _, _, _, _, _, _, _, hlen, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, hlen, _, _, _
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, _, hlen, _, _, _ | _ :: _ :: _, [_], _, _, _, _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | [], [], _ :: _, _, _, _, _, _, _, _, _, hmap, _, _ | [_], [_], [], _, _, _, _, _, _, _, _, hmap, _, _
  | [_], [_], _ :: _ :: _, _, _, _, _, _, _, _, _, hmap, _, _ | _ :: _ :: _, _ :: _ :: _, [], _, _, _, _, _, _, _, _, hmap, _, _
  | _ :: _ :: _, _ :: _ :: _, [_], _, _, _, _, _, _, _, _, hmap, _, _ => by simp at hmap

private theorem call_directMutSlotTysAt_eq_empty_of_hasBorrows_false (ρ : RegionVar) :
    ∀ (τ : SymTy), τ.hasBorrows = false → τ.directMutSlotTysAt ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _
  | .typeVar _, _ | .traitType _ _, _ | .never, _ | .ref _ _ .Shared, _
  | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.directMutSlotTysAt]
  | .ref _ _ .Mut, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.directMutSlotTysAt.eq_def]
    exact call_directMutSlotTysAt_eq_empty_of_hasBorrows_false ρ inner (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    rw [SymTy.hasBorrows, List.any_eq_false] at h
    rw [SymTy.directMutSlotTysAt.eq_def]
    rw [List.flatMap_eq_nil_iff]; rintro ⟨e, he⟩ _
    have h_lt : sizeOf e < 1 + sizeOf elems := SymTy.tuple.sizeOf_spec elems ▸ SymTy.mem_tuple_sizeOf_lt he
    exact call_directMutSlotTysAt_eq_empty_of_hasBorrows_false ρ e
      (Bool.eq_false_iff.mpr fun ht => h ⟨e, he⟩ (List.mem_attach _ _) ht)
termination_by τ => sizeOf τ
decreasing_by all_goals simp_wf; all_goals omega

mutual
  theorem call_projOutputDag_directSlotTys_match {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        hook.allowed τ →
        ProjOutputDag Ω τ v A P S → S = [] →
        ∀ ρ, List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy)
          ((A ρ).flatMap absInKeysOfEntry) (τ.directMutSlotTysAt ρ)
    | _, _, _, _, _, _, .symbolic hnb _, _, ρ => by
      simp [call_directMutSlotTysAt_eq_empty_of_hasBorrows_false ρ _ hnb]
    | _, _, _, _, _, _, .sharedStatic _ _, hS, _ => by cases hS
    | .ref ρ₀ _ .Shared, _, _, _, _, _, .shared _ _ _ _, _, ρ => by
      by_cases h : ρ = ρ₀ <;> simp [h, SymTy.directMutSlotTysAt, absInKeysOfEntry]
    | .ref ρ₀ _ .Mut, _, _, _, _, _, .«mut» _ _ _ _, _, ρ => by
      by_cases h : ρ₀ = ρ
      · subst h; simp [SymTy.directMutSlotTysAt, absInKeysOfEntry]
      · simp [h, Ne.symm h, SymTy.directMutSlotTysAt]
    | _, _, _, _, _, ha, .box _ hi, hS, ρ => by
      simpa [SymTy.directMutSlotTysAt] using call_projOutputDag_directSlotTys_match hook (hook.allowed_box ha) hi hS ρ
    | _, _, _, _, _, ha, .pattern _ hi, hS, ρ => by
      simpa [SymTy.directMutSlotTysAt] using call_projOutputDag_directSlotTys_match hook (hook.allowed_pattern ha) hi hS ρ
    | _, _, _, _, _, ha, .tuple hl, hS, ρ => by
      simpa [SymTy.directMutSlotTysAt] using call_projOutputDagList_directSlotTys_match hook (hook.allowed_tuple ha) hl hS ρ
    | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _, _ => False.elim (hook.onSharedUnfold hne hbor ha)
    | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _, _ => False.elim (hook.onRefMutNested hne hbor ha)
    | _, _, _, _, _, ha, .symProj hbor hflat _ hhead _, _, _ => False.elim (hook.onSymProj hbor hflat hhead ha)
  termination_by τ _ _ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_projOutputDagList_directSlotTys_match {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) →
        ProjOutputDagList Ω τs vs A P S → S = [] →
        ∀ ρ, List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy)
          ((A ρ).flatMap absInKeysOfEntry)
          (τs.attach.flatMap fun ⟨e, _⟩ => e.directMutSlotTysAt ρ)
    | _, _, _, _, _, _, .nil, _, _ => .nil
    | t :: τs, _, _, _, _, ha, .cons hhd htl _ _, hS, ρ => by
      have hsp := List.append_eq_nil_iff.mp hS
      simp only [List.flatMap_append, List.attach_cons, List.flatMap_cons]
      have hfm : ∀ (L l : List SymTy) (hsub : ∀ x ∈ l, x ∈ L),
          (l.attach.map fun x => (⟨x.1, hsub x.1 x.2⟩ : { x // x ∈ L })).flatMap
            (fun x => x.1.directMutSlotTysAt ρ) = l.flatMap (SymTy.directMutSlotTysAt ρ) := by
        intro L l hsub; induction l with
        | nil => rfl
        | cons u us ih =>
          simp only [List.attach_cons, List.map_cons, List.flatMap_cons, List.map_map, Function.comp_def]
          exact congrArg (_ ++ ·) (ih fun y hy => hsub y (.tail _ hy))
      have hfm2 : ∀ l : List SymTy,
          (l.attach.flatMap fun x => x.1.directMutSlotTysAt ρ) = l.flatMap (SymTy.directMutSlotTysAt ρ)
        | [] => rfl
        | u :: us => by
          simp only [List.attach_cons, List.flatMap_cons]
          exact congrArg (_ ++ ·) (hfm (u :: us) us (fun y hy => List.mem_cons_of_mem u hy))
      rw [hfm (t :: τs) τs (fun y hy => List.mem_cons_of_mem t hy)]
      exact (call_projOutputDag_directSlotTys_match hook (ha _ (.head _)) hhd hsp.1 ρ).append
        (by rw [← hfm2 τs]; exact call_projOutputDagList_directSlotTys_match hook (fun t' ht => ha t' (.tail _ ht)) htl hsp.2 ρ)
  termination_by τs _ _ _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

mutual
  theorem call_callArgToAbs_directSlotTys_match {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.isFlatArgTy = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        ∀ ρ, List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy)
          ((A ρ).flatMap absOutKeysOfEntry) (τ.directMutSlotTysAt ρ)
    | _, _, _, _, _, .plain hnb _ _, ρ => by
      simp [call_directMutSlotTysAt_eq_empty_of_hasBorrows_false ρ _ hnb]
    | _, _, _, _, _, .sharedStatic _ _, ρ => by simp [SymTy.directMutSlotTysAt]
    | .ref ρ₀ _ .Shared, _, _, _, _, .shared _ _ _, ρ => by
      by_cases h : ρ = ρ₀ <;> simp [h, SymTy.directMutSlotTysAt, absOutKeysOfEntry]
    | .ref ρ₀ _ .Mut, _, _, _, _, .«mut» _ _ _ _, ρ => by
      by_cases h : ρ₀ = ρ
      · subst h; simp [SymTy.directMutSlotTysAt, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
      · simp [h, Ne.symm h, SymTy.directMutSlotTysAt]
    | _, _, _, _, hfl, .box _ hi, ρ => by
      simpa [SymTy.directMutSlotTysAt] using call_callArgToAbs_directSlotTys_match (SymTy.isFlatArgTy_box hfl) hi ρ
    | _, _, _, _, hfl, .pattern _ hi, ρ => by
      simpa [SymTy.directMutSlotTysAt] using call_callArgToAbs_directSlotTys_match (SymTy.isFlatArgTy_pattern hfl) hi ρ
    | _, _, _, _, hfl, .tuple hl, ρ => by
      have h1 := call_callArgsToAbs_directSlotTys_match (SymTy.isFlatArgTy_tuple hfl) hl ρ
      simpa [SymTy.directMutSlotTysAt] using h1
    | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .symProj hbor _ hhead _ _, _ => by
      cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]
  termination_by τ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_callArgsToAbs_directSlotTys_match {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.isFlatArgTy = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        ∀ ρ, List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy)
          ((A ρ).flatMap absOutKeysOfEntry) (τs.flatMap (SymTy.directMutSlotTysAt ρ))
    | _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, hfl, .cons hhd htl, ρ => by
      simp only [List.flatMap_append, List.flatMap_cons]
      exact (call_callArgToAbs_directSlotTys_match (hfl _ (.head _)) hhd ρ).append
        (call_callArgsToAbs_directSlotTys_match (fun t ht => hfl t (.tail _ ht)) htl ρ)
  termination_by τs _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

theorem call_unpackRightProd_length {ctx : PolyTyCtx Eff krate fd} :
    ∀ (τs : List SymTy) (a : rightProdType (τs.map ctx.carrier)),
      (unpackRightProd ctx τs a).length = τs.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: t :: ts, (_, tl) => congrArg Nat.succ (call_unpackRightProd_length (t :: ts) tl)

theorem call_forall₂_mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons hxy htl, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ⟨_, .head _, hxy⟩
    · obtain ⟨y, hy, hr⟩ := call_forall₂_mem_left htl z hm; exact ⟨y, .tail _ hy, hr⟩

theorem call_ovsStripPatternsCore_array_of_eraseSlotTy {e_arr : SymTy} {len_arr : Nat} :
    ∀ {τ : SymTy}, τ.hasBorrows = false → (SymTy.array e_arr len_arr).eraseSlotTy = τ.eraseSlotTy →
      ∃ e_in, ovsStripPatternsCore τ = .array e_in len_arr
  | .pattern b _, hnb, h => by
    dsimp only [ovsStripPatternsCore]
    exact call_ovsStripPatternsCore_array_of_eraseSlotTy (e_arr := e_arr)
      (by simp [SymTy.hasBorrows] at hnb; exact hnb)
      (by simp [SymTy.eraseSlotTy] at h)
  | .array e l, _, h => by
    simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at h
    exact ⟨e, by simp [ovsStripPatternsCore, h.2]⟩
  | .ref _ _ _, hnb, _ => by simp [SymTy.hasBorrows] at hnb
  | .scalar _, _, h | .tuple _, _, h | .slice _, _, h | .adt _ _ _ _ _, _, h | .box _, _, h
  | .rawPtr _ _, _, h | .fnDef _ _, _, h | .fnPtr _ _, _, h
  | .typeVar _, _, h | .traitType _ _, _, h | .never, _, h => by
    simp [SymTy.eraseSlotTy] at h

theorem call_mem_loansInAbsEntry_containsLoan {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ loansInAbsEntry e) : e.containsLoan ℓ = true := by
  have hm : ℓ ∈ loansInAbs { id := 0, regions := [], parents := [], entries := [e] } := by
    simpa [loansInAbs] using h
  have hc := (mem_loansInAbs_iff ℓ { id := 0, regions := [], parents := [], entries := [e] }).mp hm
  simpa [RegionAbs.containsLoan] using hc

theorem call_eq_of_mem_nodup_map_ℓ_root {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} :
    ∀ {xs : List (PendingRetAbsShr T GF Eff pc L S γt)}, (xs.map (·.ℓ_root)).Nodup →
      ∀ {x₁ x₂}, x₁ ∈ xs → x₂ ∈ xs → x₂.ℓ_root = x₁.ℓ_root → x₂ = x₁
  | [], _, _, _, h1, _, _ => by cases h1
  | _ :: _, hnd, _, _, h1, h2, hxe => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (hxe ▸ List.mem_map_of_mem h2') hnd.1
    · exact absurd (hxe.symm ▸ List.mem_map_of_mem h1') hnd.1
    · exact call_eq_of_mem_nodup_map_ℓ_root hnd.2 h1' h2' hxe

theorem call_nodup_flatMap_filter_ℓ_root {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} (xs : List (PendingRetAbsShr T GF Eff pc L S γt))
    (hnd_x : (xs.map (·.ℓ_root)).Nodup) :
    ∀ (regs : List RegionVar), regs.Nodup →
      (regs.flatMap fun ρ => (xs.filter (·.ρ == ρ)).map (·.ℓ_root)).Nodup
  | [], _ => .nil
  | ρ :: rs, hnd_r => by
    rw [List.nodup_cons] at hnd_r
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, call_nodup_flatMap_filter_ℓ_root xs hnd_x rs hnd_r.2, fun ℓ₁ h1 ℓ₂ h2 heq => ?_⟩
    · suffices haux : ∀ (ys : List (PendingRetAbsShr T GF Eff pc L S γt)),
          (ys.map (·.ℓ_root)).Nodup → ((ys.filter (·.ρ == ρ)).map (·.ℓ_root)).Nodup from
        haux xs hnd_x
      intro ys hnd_y; induction ys with
      | nil => simp
      | cons x xs' ih =>
        rw [List.map_cons, List.nodup_cons] at hnd_y
        simp only [List.filter_cons]; split
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => hnd_y.1 (by rcases List.mem_map.mp hm with ⟨y, hy, hyr⟩; exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyr⟩),
            ih hnd_y.2⟩
        · exact ih hnd_y.2
    · subst heq
      rw [List.mem_map] at h1; rcases h1 with ⟨x₁, hx1, rfl⟩
      rw [List.mem_flatMap] at h2; rcases h2 with ⟨r₂, hr2, h2'⟩
      rw [List.mem_map] at h2'; rcases h2' with ⟨x₂, hx2, hxe⟩
      have hx_eq := call_eq_of_mem_nodup_map_ℓ_root hnd_x (List.mem_filter.mp hx1).1 (List.mem_filter.mp hx2).1 hxe
      have hr_eq : r₂ = ρ := by
        have h1ρ := beq_iff_eq.mp (List.mem_filter.mp hx1).2
        have h2ρ := beq_iff_eq.mp (List.mem_filter.mp hx2).2
        rw [← h2ρ, hx_eq, h1ρ]
      exact hnd_r.1 (hr_eq ▸ hr2)

theorem call_absEntries_append {krate : Crate} (o : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac),
      es₁.length = fs₁.length →
      absEntriesShrFracSum o L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_p =
        absEntriesShrFracSum o L es₁ fs₁ ℓ_p + absEntriesShrFracSum o L es₂ fs₂ ℓ_p ∧
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p (es₁ ++ es₂) =
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es₁ + absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es₂ ∧
      absEntriesSymBShrFracSum o Γ_symB L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_p =
        absEntriesSymBShrFracSum o Γ_symB L es₁ fs₁ ℓ_p + absEntriesSymBShrFracSum o Γ_symB L es₂ fs₂ ℓ_p ∧
      absEntriesResFracSum o L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_p =
        absEntriesResFracSum o L es₁ fs₁ ℓ_p + absEntriesResFracSum o L es₂ fs₂ ℓ_p
  | [], _, [], _, _ => by
    simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum, Rat.zero_add]
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by simp at h
  | e :: es₁, es₂, f :: fs₁, fs₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := call_absEntries_append (krate := krate) o Γ_symB L ℓ_p es₁ es₂ fs₁ fs₂ hlen
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.cons_append, absEntriesShrFracSum_cons, ih.1, Rat.add_assoc]
    · simp only [absProjBorrowsShrFracSum, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih.2.1, Rat.add_assoc]
    · simp only [List.cons_append, absEntriesSymBShrFracSum_cons, ih.2.2.1, Rat.add_assoc]
    · simp only [List.cons_append, absEntriesResFracSum_cons, ih.2.2.2, Rat.add_assoc]

theorem call_absEntries_zero_of_out {krate : Crate} (o : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∃ ℓ ty, e = .loanMut ℓ ty) ∨ (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ))) →
      absEntriesShrFracSum o L es fs ℓ_p = 0 ∧
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es = 0 ∧
      absEntriesSymBShrFracSum o Γ_symB L es fs ℓ_p = 0 ∧
      absEntriesResFracSum o L es fs ℓ_p = 0
  | [], _, _ => by simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
  | e :: es, [], he => by
    have ih := call_absEntries_zero_of_out (krate := krate) o Γ_symB L ℓ_p es [] (fun g hg => he g (.tail _ hg))
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    rcases he e (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [ih.2.1]
  | e :: es, f :: fs, he => by
    have ih := call_absEntries_zero_of_out (krate := krate) o Γ_symB L ℓ_p es fs (fun g hg => he g (.tail _ hg))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [absEntriesShrFracSum_cons, ih.1, Rat.add_zero]
      rcases he e (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases f <;> rfl
      · cases f <;> try rfl
        dsimp only [absEntryFracVal]; split <;> try rfl
        rw [valShrFracSum.eq_def]
    · simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
      rcases he e (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [ih.2.1]
    · rw [absEntriesSymBShrFracSum_cons, ih.2.2.1, Rat.add_zero]
      rcases he e (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases f <;> rfl
      · cases f <;> try rfl
        dsimp only [absEntrySymBShrFracVal]; split <;> try rfl
        rw [valSymBShrFracSum.eq_def]
    · rw [absEntriesResFracSum_cons, ih.2.2.2, Rat.add_zero]
      rcases he e (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases f <;> rfl
      · cases f <;> try rfl
        dsimp only [absEntryResFracVal]; split <;> try rfl
        rw [valResFracSum.eq_def]

theorem call_symBShrReachableShadowed_of_phys_zero (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    (Ω : SymState) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_root ℓ_p : LLBC.Loan) (complSyms : List SymId)
    (hz : stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms = 0) :
    SymBShrReachableShadowed krate ownsSnap Ω Γ_symB L F_abs ℓ_root ℓ_p complSyms := by
  have h1_nn : 0 ≤ (Ω.locals.toList.map fun p => match p.2 with
      | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_p v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v).sum :=
    call_rat_sum_map_nonneg _ _ fun ⟨_, s⟩ _ => by
      cases s with | dead _ => exact Rat.le_refl | live v =>
      exact Rat.add_nonneg (valShrFracSum_nonneg _ _ _ _ _) (valSymBShrFracSum_nonneg _ _ _ _ _)
  have h2_nn : 0 ≤ (Ω.anons.toList.map fun p =>
      valShrFracSum ownsSnap L (F_anon p.1) ℓ_p p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_p p.2).sum :=
    call_rat_sum_map_nonneg _ _ fun ⟨_, _⟩ _ => Rat.add_nonneg (valShrFracSum_nonneg _ _ _ _ _) (valSymBShrFracSum_nonneg _ _ _ _ _)
  have h3_nn : 0 ≤ (Ω.abs.map fun A =>
      absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_p +
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p A.entries +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_p).sum :=
    call_rat_sum_map_nonneg _ _ fun A _ => Rat.add_nonneg
      (Rat.add_nonneg (absEntriesShrFracSum_nonneg _ _ _ _ _) (call_absProjBorrows_nonneg krate Γ_symB L ℓ_p A.entries))
      (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p _ _)
  have h4_nn : 0 ≤ complSymsShrFracSum krate Γ_symB L ℓ_p complSyms := by
    unfold complSymsShrFracSum; refine call_rat_sum_map_nonneg _ _ fun σ _ => ?_
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg _ _ _ _ _ _ _) (symBInnerFracSum_nonneg _ _ _ _ _)
  unfold stateShrFracSumPhys at hz
  have hs1 : (Ω.locals.toList.map fun p => match p.2 with
      | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_p v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v).sum = 0 := by grind
  have hs2 : (Ω.anons.toList.map fun p =>
      valShrFracSum ownsSnap L (F_anon p.1) ℓ_p p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_p p.2).sum = 0 := by grind
  have hs3 : (Ω.abs.map fun A =>
      absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_p +
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p A.entries +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_p).sum = 0 := by grind
  have hs4 : complSymsShrFracSum krate Γ_symB L ℓ_p complSyms = 0 := by grind
  refine ⟨fun x v hx => Or.inl ?_, fun u v hu => Or.inl ?_, fun A hA => Or.inl ?_, Or.inl hs4⟩
  · have hm := call_rat_sum_map_eq_zero_of_sum_zero _ _ (fun ⟨_, s⟩ _ => by
        cases s with | dead _ => exact Rat.le_refl | live w =>
        exact Rat.add_nonneg (valShrFracSum_nonneg _ _ _ _ _) (valSymBShrFracSum_nonneg _ _ _ _ _))
      hs1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    have hvn := valShrFracSum_nonneg ownsSnap L ℓ_p (F_loc x) v
    have hsn := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p v
    grind
  · have hm := call_rat_sum_map_eq_zero_of_sum_zero _ _ (fun ⟨_, _⟩ _ =>
        Rat.add_nonneg (valShrFracSum_nonneg _ _ _ _ _) (valSymBShrFracSum_nonneg _ _ _ _ _))
      hs2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    have hvn := valShrFracSum_nonneg ownsSnap L ℓ_p (F_anon u) v
    have hsn := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p v
    grind
  · have hm := call_rat_sum_map_eq_zero_of_sum_zero _ _ (fun B _ => Rat.add_nonneg
        (Rat.add_nonneg (absEntriesShrFracSum_nonneg _ _ _ _ _) (call_absProjBorrows_nonneg krate Γ_symB L ℓ_p B.entries))
        (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p _ _)) hs3 A hA
    have ha1 := absEntriesShrFracSum_nonneg ownsSnap L ℓ_p A.entries (F_abs A.id)
    have ha2 := call_absProjBorrows_nonneg krate Γ_symB L ℓ_p A.entries
    have ha3 := absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p A.entries (F_abs A.id)
    grind
where
  call_rat_sum_map_nonneg {α : Type _} (xs : List α) (f : α → Rat) (hf : ∀ x ∈ xs, 0 ≤ f x) :
      0 ≤ (xs.map f).sum := by
    induction xs with
    | nil => exact Rat.le_refl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))
  call_absProjBorrows_nonneg (krate : Crate) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_p : LLBC.Loan) (es : List AbsProjEntry) : 0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es := by
    unfold absProjBorrowsShrFracSum; refine call_rat_sum_map_nonneg _ _ fun e _ => ?_
    cases e with
    | projBorrows σ _ R =>
      dsimp only; cases Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg _ _ _ _ _ _ _) (symBInnerFracSum_nonneg _ _ _ _ _)
    | _ => exact Rat.le_refl

omit [Target T] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_fupd_pool {α : Type} {P : IProp GF} {Φ : α → IProp GF} :
    ∀ xs : List α, P -∗ ([∗list] x ∈ xs, P -∗ |={⊤}=> P ∗ Φ x) -∗ |={⊤}=> P ∗ ([∗list] x ∈ xs, Φ x)
  | [] => by
    iintro Hp Hnil
    ihave Hemp := (BigSepL.bigSepL_nil (PROP := IProp GF)).1 $$ Hnil
    imodintro; isplitl [Hp]; · iexact Hp
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iexact Hemp
  | _ :: xs => by
    iintro Hp H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
    imod Hhd $$ Hp with ⟨Hp1, Hx⟩
    imod (call_bigSepL_fupd_pool xs) $$ Hp1 Htl with ⟨Hp2, Hxs⟩
    imodintro; isplitl [Hp2]; · iexact Hp2
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hx Hxs

theorem call_callArgValListRes_cast_in {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (U : LLBC.Loan → Option Nat)
    (F_args : Nat → BorShrFracMap) (argVals : List SymVal) {τs₁ τs₂ : List SymTy}
    (heq : τs₁ = τs₂) (a : rightProdType (τs₂.map ctx.carrier)) (mrs : List (MrValue × _root_.MiniRust.Ty)) :
    CallArgValListRes env ctx bridge L Γ Γ_symB S γt loanTy? U F_args 0 argVals τs₂
        (unpackRightProd ctx τs₂ a) mrs ⊢@{IProp GF}
      CallArgValListRes env ctx bridge L Γ Γ_symB S γt loanTy? U F_args 0 argVals τs₁
        (unpackRightProd ctx τs₁ (cast (congrArg (fun ts => rightProdType (ts.map ctx.carrier)) heq.symm) a)) mrs := by
  subst heq; exact .rfl

theorem call_postCall_cast_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals : List SymVal) (v_ret : SymVal)
    (env₁_mint : SymExecEnv ctx) (xf_rel : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
    {outputTy : SymTy} (hsigOut : info.sig.output = outputTy)
    (callRes : CallSpecResult Eff krate ctx info outputTy) :
    (let res' : (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) := cast (by simp [CallSpecResult, hsigOut]) callRes
     let env_call' : SymExecEnv ctx :=
       if hmut : info.sig.hasNonStaticMutSignature then
         let resPair : ctx.carrier info.sig.output ×
             BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
           cast (by simp [hmut]) res'
         let env₁' := env₁_mint.withVals (bindProjOutput ctx mainPairs A_out info.sig.output v_ret resPair.1)
         registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out resPair.2 env₁' (some argVals) (some v_ret)
       else
         let a_ret : ctx.carrier info.sig.output := cast (by simp [hmut]) res'
         env₁_mint.withVals (bindProjOutput ctx mainPairs A_out info.sig.output v_ret a_ret)
     do let env₂ ← xf_rel env_call'; pure (SymExitVal.normal env₂)) =
    (let env_call : SymExecEnv ctx :=
       if hmut : info.sig.hasNonStaticMutSignature then
         let resPair : ctx.carrier outputTy ×
             BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
           cast (by simp [CallSpecResult, hmut]) callRes
         let env₁' := env₁_mint.withVals (bindProjOutput ctx mainPairs A_out outputTy v_ret resPair.1)
         registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out resPair.2 env₁' (some argVals) (some v_ret)
       else
         let a_ret : ctx.carrier outputTy := cast (by simp [hmut]) callRes
         env₁_mint.withVals (bindProjOutput ctx mainPairs A_out outputTy v_ret a_ret)
     do let env₂ ← xf_rel env_call; pure (SymExitVal.normal env₂)) := by
  subst hsigOut; rfl

end Stage7FlatCallHelpers

/-! ## Section 4c: Phase-2 `CallShrWandsBag` Parking Helpers (`callFlatParkedIn`, `callFlatParkFrac`) -/

section Stage7CallShrBagFlatHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Park `.shr q` fractions on `.borrowShr` slots (`A_in ρ`) into `.parked`, preserving other fractions. -/
def callFlatParkFrac : AbsProjEntry × AbsEntryFrac → AbsEntryFrac
  | (.borrowShr _ _, .shr _) => .parked
  | (_, f) => f

/-- Collect `CallParkedBorrow` records for all `.borrowShr ℓ_in _` entries (`isCancelled := false`)
    starting at index `idx` along `(es.zip fs)`. -/
def callFlatParkedIn (aid : AbsId) (idx : Nat) :
    List (AbsProjEntry × AbsEntryFrac) → List CallParkedBorrow
  | [] => []
  | (.borrowShr ℓ_in _, .shr q_in) :: rest =>
    { aid := aid, idx := idx, ℓ_in := ℓ_in, q_in := q_in, isCancelled := false } ::
      callFlatParkedIn aid (idx + 1) rest
  | _ :: rest => callFlatParkedIn aid (idx + 1) rest

theorem callFlatParkedIn_props (aid : AbsId) :
    ∀ (k : Nat) (ps : List (AbsProjEntry × AbsEntryFrac)) {p : CallParkedBorrow},
      p ∈ callFlatParkedIn aid k ps →
      p.isCancelled = false ∧ p.aid = aid ∧ k ≤ p.idx ∧
      ∃ ty, ps[p.idx - k]? = some (.borrowShr p.ℓ_in ty, .shr p.q_in)
  | _, [], _, hp => by cases hp
  | k, (e, f) :: rest, p, hp => by
    cases e with
    | borrowShr ℓ_in ty =>
      cases f with
      | shr q_in =>
        simp only [callFlatParkedIn, List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact ⟨rfl, rfl, Nat.le_refl _, ty, by simp⟩
        · obtain ⟨h1, h2, hle, ty', hget⟩ := callFlatParkedIn_props aid (k + 1) rest htl
          refine ⟨h1, h2, Nat.le_trans (Nat.le_succ k) hle, ty', ?_⟩
          have hsub : p.idx - k = (p.idx - (k + 1)) + 1 := by omega
          simpa [hsub] using hget
      | none | parked | sub _ =>
        obtain ⟨h1, h2, hle, ty', hget⟩ := callFlatParkedIn_props aid (k + 1) rest hp
        refine ⟨h1, h2, Nat.le_trans (Nat.le_succ k) hle, ty', ?_⟩
        have hsub : p.idx - k = (p.idx - (k + 1)) + 1 := by omega
        simpa [hsub] using hget
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      obtain ⟨h1, h2, hle, ty', hget⟩ := callFlatParkedIn_props aid (k + 1) rest hp
      refine ⟨h1, h2, Nat.le_trans (Nat.le_succ k) hle, ty', ?_⟩
      have hsub : p.idx - k = (p.idx - (k + 1)) + 1 := by omega
      simpa [hsub] using hget

theorem callFlatParkedIn_sum_at (aid aid' : AbsId) (idx : Nat) :
    ∀ (k : Nat) (ps : List (AbsProjEntry × AbsEntryFrac)),
      ((callFlatParkedIn aid k ps).map fun p =>
        if !p.isCancelled && (p.aid == aid') && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum =
      if (aid' == aid) && decide (k ≤ idx) then
        match ps[idx - k]? with
        | some (.borrowShr _ _, .shr q_in) => q_in.val
        | _ => (0 : Rat)
      else (0 : Rat)
  | k, [] => by simp [callFlatParkedIn]
  | k, (e, f) :: rest => by
    have htl_zero : idx < k + 1 →
        ((callFlatParkedIn aid (k + 1) rest).map fun p =>
          if !p.isCancelled && (p.aid == aid') && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum = 0 := fun hlt => by
      have hm : ∀ p ∈ callFlatParkedIn aid (k + 1) rest,
          (if !p.isCancelled && (p.aid == aid') && (p.idx == idx) then p.q_in.val else (0 : Rat)) = 0 := fun p hp => by
        have hle := (callFlatParkedIn_props aid (k + 1) rest hp).2.2.1
        have hne : p.idx ≠ idx := by omega
        simp [beq_false_of_ne hne]
      exact call_rat_sum_map_zero _ _ hm
    have ih := callFlatParkedIn_sum_at aid aid' idx (k + 1) rest
    cases e with
    | borrowShr ℓ_in ty =>
      cases f with
      | shr q_in =>
        simp only [callFlatParkedIn, List.map_cons, List.sum_cons, Bool.not_false, Bool.true_and, ih]
        by_cases haid : aid' = aid
        · subst haid; simp only [beq_self_eq_true, Bool.true_and]
          by_cases heq : idx = k
          · subst heq; simp [Nat.not_succ_le_self]
          · by_cases hle : k ≤ idx
            · have h1 : k + 1 ≤ idx := by omega
              have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
              simp [hle, h1, hsub, beq_false_of_ne (Ne.symm heq), Rat.zero_add]
            · have hk1_n : ¬ k + 1 ≤ idx := by omega
              simp [hle, hk1_n, beq_false_of_ne (Ne.symm heq)]
        · simp [beq_false_of_ne haid, beq_false_of_ne (Ne.symm haid)]
      | none | parked | sub _ =>
        dsimp only [callFlatParkedIn]; rw [ih]
        by_cases haid : aid' = aid
        · subst haid; simp only [beq_self_eq_true, Bool.true_and]
          by_cases heq : idx = k
          · subst heq; simp [Nat.not_succ_le_self]
          · by_cases hle : k ≤ idx
            · have h1 : k + 1 ≤ idx := by omega
              have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
              simp [hle, h1, hsub]
            · have hk1_n : ¬ k + 1 ≤ idx := by omega
              simp [hle, hk1_n]
        · simp [beq_false_of_ne haid]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      dsimp only [callFlatParkedIn]; rw [ih]
      by_cases haid : aid' = aid
      · subst haid; simp only [beq_self_eq_true, Bool.true_and]
        by_cases heq : idx = k
        · subst heq; simp [Nat.not_succ_le_self]
        · by_cases hle : k ≤ idx
          · have h1 : k + 1 ≤ idx := by omega
            have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
            simp [hle, h1, hsub]
          · have hk1_n : ¬ k + 1 ≤ idx := by omega
            simp [hle, hk1_n]
      · simp [beq_false_of_ne haid]

theorem callFlat_interpAbsEntriesF_to_loanShrIn
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (aid : AbsId) :
    ∀ (k : Nat) (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty))) →
      (∀ p ∈ es.zip fs, ∀ ℓ ty, p.1 = .borrowShr ℓ ty → ∃ q, p.2 = .shr q) →
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
        InterpAbsLoanShrIn S L γt ((callFlatParkedIn aid k (es.zip fs)).map fun p => (p.ℓ_in, p.q_in))
  | k, [], _, _, _ => by
    simp only [List.zip_nil_left, callFlatParkedIn, List.map_nil, InterpAbsLoanShrIn_nil]
    iintro _; itrivial
  | k, e :: es, [], _, _ => by
    iintro H; ihave %hl := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (e :: es) [] $$ H; simp at hl
  | k, e :: es, f :: fs, hflat, hshr => by
    refine (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1.trans ?_
    have ih := callFlat_interpAbsEntriesF_to_loanShrIn env L Γ Γ_symB S γt aid (k + 1) es fs
      (fun g hg => hflat g (.tail _ hg)) (fun p hp => hshr p (List.mem_cons_of_mem _ hp))
    rcases hflat e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩
    · obtain ⟨q, rfl⟩ := hshr (.borrowShr ℓ ty, f) (by simp) ℓ ty rfl
      simp only [List.zip_cons_cons, callFlatParkedIn, List.map_cons]
      iintro ⟨Hhd, Htl⟩
      iapply (InterpAbsLoanShrIn_cons S L γt (ℓ, q) _).2
      isplitl [Hhd]
      · irevert Hhd; unfold InterpAbsEntryF; dsimp only
        cases S.get? (L ℓ) with
        | none => iintro Hhd; iexfalso; iexact Hhd
        | some pin => iintro Hhd; iexact Hhd
      · iapply ih; iexact Htl
    · simp only [List.zip_cons_cons, callFlatParkedIn]
      iintro ⟨_, Htl⟩; iapply ih; iexact Htl

theorem callFlat_interpAbsEntriesF_parked_emp
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es.length = fs.length →
      (∀ e ∈ es,
        ((∃ ℓ ty, e = .borrowShr ℓ ty) ∧ ∀ ℓ ty, e = .borrowShr ℓ ty → (S.get? (L ℓ)).isSome = true) ∨
        (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
        (∃ ℓ ty, e = .loanMut ℓ ty) ∨
        (∃ ℓ sn, e = .loanShr ℓ sn ∧ ∃ pin, S.get? (L ℓ) = some pin ∧ pin.ownsSnap = true)) →
      (∀ p ∈ es.zip fs,
        (∀ ℓ ty, p.1 = .borrowShr ℓ ty → p.2 = .parked) ∧
        ((∀ ℓ ty, p.1 = .borrowShr ℓ ty → False) → p.2 = .none)) →
      ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt es fs
  | [], [], _, _, _ => (InterpAbsEntriesF_nil ..).2
  | [], _ :: _, hlen, _, _ | _ :: _, [], hlen, _, _ => by simp at hlen
  | e :: es, f :: fs, hlen, hsh, hfr => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).2
    isplitr
    · rcases hsh e (.head _) with ⟨⟨ℓ, ty, rfl⟩, hpin⟩ | ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨ℓ, sn, rfl, pin, hpin, hos⟩
      · have hf_pk := (hfr (.borrowShr ℓ ty, f) (by simp)).1 ℓ ty rfl
        subst hf_pk
        obtain ⟨pin, hsp⟩ := Option.isSome_iff_exists.mp (hpin ℓ ty rfl)
        unfold InterpAbsEntryF; dsimp only; rw [hsp]; itrivial
      · have hf_n := (hfr (.borrowMut ℓ (.ignored ty), f) (by simp)).2 (fun _ _ h => by cases h)
        subst hf_n; unfold InterpAbsEntryF; dsimp only; ipureintro; rfl
      · have hf_n := (hfr (.loanMut ℓ ty, f) (by simp)).2 (fun _ _ h => by cases h)
        subst hf_n; unfold InterpAbsEntryF InterpAbsEntry; dsimp only
        itrivial
      · have hf_n := (hfr (.loanShr ℓ sn, f) (by simp)).2 (fun _ _ h => by cases h)
        subst hf_n; unfold InterpAbsEntryF; dsimp only; rw [hpin]; simp only [hos, ↓reduceIte]
        itrivial
    · exact callFlat_interpAbsEntriesF_parked_emp env L Γ Γ_symB S γt es fs hlen
        (fun g hg => hsh g (.tail _ hg)) (fun p hp => hfr p (List.mem_cons_of_mem _ hp))

theorem call_absOutKeys_nodup_of_stateWF
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω_mid : SymState} {v_ret : SymVal}
    (hwf_mid : StateWFWithPending krate opaqueAdts ext Ω_mid [v_ret])
    {A : RegionAbs} (hA : A ∈ Ω_mid.abs)
    (hflat : ∀ e ∈ A.entries, (∃ ℓ τ, e = .borrowShr ℓ τ) ∨ (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ)) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ) ∨ (∃ ℓ s, e = .loanShr ℓ s ∧ mutBorrowsInVal s = []))
    {es_in : List AbsProjEntry} (hes : es_in ⊆ A.entries) (hsub_entries : List.Sublist es_in A.entries) :
    ((es_in.flatMap absOutKeysOfEntry).map Prod.fst).Nodup := by
  have hcnt_le : ∀ ℓ : LLBC.Loan, (A.entries.flatMap mutBorrowsInAbsEntry).count ℓ ≤ 1 := fun ℓ => by
    have hmem_abs : A ∈ (pushPendingAnons Ω_mid [v_ret]).abs := hA
    have hle1 : (A.entries.flatMap mutBorrowsInAbsEntry).count ℓ ≤
        (pushPendingAnons Ω_mid [v_ret]).allMutBorrows.count ℓ := by
      have hfm : (A.entries.flatMap mutBorrowsInAbsEntry).count ℓ ≤
          ((pushPendingAnons Ω_mid [v_ret]).abs.flatMap mutBorrowsInAbs).count ℓ := by
        obtain ⟨pre, post, hAp⟩ := List.append_of_mem hmem_abs
        rw [hAp]; simp only [List.flatMap_append, List.flatMap_cons, mutBorrowsInAbs, List.count_append]; omega
      have hall : (pushPendingAnons Ω_mid [v_ret]).allMutBorrows =
          (pushPendingAnons Ω_mid [v_ret]).locals.toList.flatMap (fun (_, s) => s.mutBorrows) ++
          (pushPendingAnons Ω_mid [v_ret]).anons.toList.flatMap (fun (_, v) => mutBorrowsInVal v) ++
          (pushPendingAnons Ω_mid [v_ret]).abs.flatMap mutBorrowsInAbs := by
        unfold SymState.allMutBorrows; rfl
      rw [hall]; simp only [List.count_append]; omega
    have hmc := hwf_mid.countingWF.mutCons.countEq ℓ
    have hml := hwf_mid.countingWF.mutCons.loanCountLe ℓ
    dsimp only [mutBorrowCount, mutLoanCount] at hmc hml
    omega
  have hsub_mb : (es_in.flatMap mutBorrowsInAbsEntry).Sublist (A.entries.flatMap mutBorrowsInAbsEntry) := by
    suffices haux : ∀ {l₁ l₂ : List AbsProjEntry}, l₁.Sublist l₂ →
        (l₁.flatMap mutBorrowsInAbsEntry).Sublist (l₂.flatMap mutBorrowsInAbsEntry) from
      haux hsub_entries
    intro l₁ l₂ hs; induction hs with
    | slnil => exact .slnil
    | cons _ _ ih => exact ih.trans (List.sublist_append_right _ _)
    | cons_cons _ _ ih => exact List.Sublist.append (.refl _) ih
  have hmb_nd : (es_in.flatMap mutBorrowsInAbsEntry).Nodup := by
    suffices ∀ xs : List LLBC.Loan, (∀ ℓ, xs.count ℓ ≤ 1) → xs.Nodup from
      this _ fun ℓ => Nat.le_trans (hsub_mb.count_le ℓ) (hcnt_le ℓ)
    intro xs hcx; induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun ℓ => ?_⟩
      · have := hcx x; simp only [List.count_cons_self] at this
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr hm
        omega
      · have := hcx ℓ; simp only [List.count_cons] at this; split at this <;> omega
  have heq_keys : ((es_in.flatMap absOutKeysOfEntry).map Prod.fst) =
      (es_in.flatMap mutBorrowsInAbsEntry).map BackSlotKey.loan := by
    suffices haux : ∀ (es : List AbsProjEntry), es ⊆ A.entries →
        ((es.flatMap absOutKeysOfEntry).map Prod.fst) =
        (es.flatMap mutBorrowsInAbsEntry).map BackSlotKey.loan from
      haux es_in hes
    intro es hes'; induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.map_append]
      rw [ih (fun x hx => hes' (.tail _ hx))]; congr 1
      rcases hflat e (hes' (.head _)) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, hmb⟩
      · simp [absOutKeysOfEntry, mutBorrowsInAbsEntry]
      · rw [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal.eq_def]
        simp [absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
      · simp [absOutKeysOfEntry, mutBorrowsInAbsEntry]
      · simp [absOutKeysOfEntry, mutBorrowsInAbsEntry, hmb]
  have hmap_nd : ∀ l : List LLBC.Loan, l.Nodup → (l.map BackSlotKey.loan).Nodup := by
    intro l hl; induction l with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => hl.1 (by rcases List.mem_map.mp hm with ⟨y, hy, he⟩; exact BackSlotKey.loan.inj he ▸ hy), ih hl.2⟩
  rw [heq_keys]; exact hmap_nd _ hmb_nd

theorem call_ownAbsDagEntry_flat_of_mainBack
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {TermPost : TerminationInfo → IProp GF} {info : InferredSigSlots}
    {binds : AeneasCallBinds T GF Eff pc ctx info} {retCur : CallBindCursor T GF Eff pc}
    {wirePreds : DagWirePreds T GF Eff pc ctx}
    (hEnv : HiEnvEraseCoherent env ctx bridge)
    (A : RegionAbs) (fs : List AbsEntryFrac) (A_in A_out : List AbsProjEntry)
    {fs_in fs_out : List AbsEntryFrac}
    (ρ : RegionVar) (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap)
    (inKeys outKeys : List BackSlotKey)
    (hlen : A.entries.length = fs.length)
    (hni : info.sig.nestedInnerRegions.contains ρ = false)
    (hproj_in_nil : info.sig.output.projMutSlotTysAt ρ = [])
    (hproj_out_nil : info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ) = [])
    (houtl_in_nil : outlInSlotTysAt info ρ = [])
    (houtl_out_nil : outerChildSlotTysAt info ρ = [])
    (hret_rest_nil : retCur.nestedMutBinds ρ = [] ∧ retCur.projMutBinds ρ = [] ∧ retCur.nestedProjMutBinds ρ = [])
    (_hbinds_rest_nil : binds.nestedMutBinds ρ = [] ∧ binds.projMutBinds ρ = [] ∧ binds.nestedProjMutBinds ρ = [])
    (hA_ent : A.entries = A_in ++ A_out)
    (hfs_ent : fs = fs_in ++ fs_out)
    (hlen_in : A_in.length = fs_in.length) (_hlen_out : A_out.length = fs_out.length)
    (_hAin_emp : ∀ m_in, ⊢@{IProp GF} InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_in)
    (hAout_emp : ∀ m_out, ⊢@{IProp GF} InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A_out fs_out)
    (hAout_in_eq : inKeys = (A_out.flatMap absInKeysOfEntry).map Prod.fst)
    (hAin_out_eq : outKeys = (A_in.flatMap absOutKeysOfEntry).map Prod.fst)
    (hAin_nd : outKeys.Nodup)
    (hmat_in : List.Forall₂ (CallRetMutMatch env L) (A_out.flatMap absInKeysOfEntry) (retCur.mutBinds ρ))
    (hτ_in : List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy) (A_out.flatMap absInKeysOfEntry) (info.sig.output.directMutSlotTysAt ρ))
    (hτ_out : List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy) (A_in.flatMap absOutKeysOfEntry) (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)))
    (hret_mut_eq : ∀ b ∈ retCur.mutBinds ρ, ∀ p_t, p_t.hasBorrows = false →
      b.innerTy.eraseSlotTy = p_t.eraseSlotTy → b.innerTy.eqUpToRegions p_t = true)
    (hbinds_mut_flat : ∀ b ∈ binds.mutBinds ρ, b.innerTy.hasBorrows = false ∨ (env.resolve? b.innerTy).isSome = true)
    (hectx_wires : ectx.inWiresOf A.id = [] ∧ ectx.outWiresOf A.id = [])
    (hedges_nil : edgesExtraIn edges A.id = [] ∧ edgesExtraOut edges A.id = [])
    (hectx_emp : (∀ pid ∈ A.parents, ∀ m, ⊢@{IProp GF} ectx.edgeRes pid A.id m) ∧
      (∀ cid ∈ ectx.consumers A.id, ∀ m, ⊢@{IProp GF} ectx.edgeRes A.id cid m))
    (hback : env_exec.backs A.id = makeCallBack ctx inKeys outKeys (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl) :
    MainBackClosureSpec env ctx bridge OpaqueBorrowAdtSpec.empty MSpecs TermPost binds retCur wirePreds γt ρ cl -∗
    ([∗list] b ∈ retCur.mutBinds ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) -∗
    (∀ (m_out : SlotValMap ctx) (a_slots : List (Σ t : SymTy, ctx.carrier t)) (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
      ⌜CallArgsSlotMatchesMap ctx m_out (A_in.flatMap absOutKeysOfEntry) a_slots⌝ -∗
      OwnMutBindSlotsExact env ctx bridge γt (binds.mutBinds ρ) a_slots
        shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
      WireSlotBag env ctx bridge L γt slotRes U (A_in.flatMap absOutKeysOfEntry) m_out) -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  have hmain_in_eq : mainInSlotTysAt info ρ = info.sig.output.directMutSlotTysAt ρ := by
    simp only [mainInSlotTysAt, SymTy.mutBorrowSlotTysAt, hproj_in_nil, hni, Bool.false_eq_true, ↓reduceIte,
      houtl_in_nil, List.append_nil]
  have hmain_out_eq : mainOutSlotTysAt info ρ = info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ) := by
    simp only [mainOutSlotTysAt, SymFunSig.backOutSlotTysAt, hproj_out_nil, hni, Bool.false_eq_true, ↓reduceIte,
      houtl_out_nil, List.append_nil]
  have hlen_out_eq : outKeys.length = (mainOutSlotTysAt info ρ).length := by
    rw [hAin_out_eq, List.length_map, hmain_out_eq]; exact hτ_out.length_eq
  have hsub_out : ∀ k, (∀ p c i, k ≠ .edge p c i) → k ∈ outKeys → k ∈ (absOutKeys A ++ ectx.outWiresOf A.id).map Prod.fst := by
    intro k _ hk
    rw [hAin_out_eq, List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
    refine List.mem_map_of_mem (List.mem_append_left _ ?_)
    rw [absOutKeys, hA_ent, List.flatMap_append]; exact List.mem_append_left _ hp
  have hedge_out : ∀ p c i, .edge p c i ∈ outKeys → p = A.id := fun p c i hm => by
    rw [hAin_out_eq, List.mem_map] at hm; rcases hm with ⟨⟨k₀, τ₀⟩, hp, hkeq⟩
    simp only [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
    cases e with
    | borrowMut ℓ v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
      rcases hpe with ⟨_, _, hpeq⟩; rw [← hpeq] at hkeq; cases hkeq
    | projBorrows σ τ rs =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hkeq; cases hkeq
    | symProj σ τ rs isLoan =>
      cases isLoan
      · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hkeq; cases hkeq
      · simp [absOutKeysOfEntry] at hpe
    | _ => simp [absOutKeysOfEntry] at hpe
  let InTuple : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier) → IProp GF := fun a_in =>
    OwnMainSlotTuple env ctx bridge OpaqueBorrowAdtSpec.empty γt ρ
      (info.sig.output.directMutSlotTysAt ρ).length (info.sig.output.projMutSlotTysAt ρ).length
      (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
      (info.sig.output.projMutOrigAdtTysAt ρ)
      (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else [])
      (retCur.mutBinds ρ) (retCur.projMutBinds ρ) (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
      (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in)
  let OutTuple : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) → IProp GF := fun a_out =>
    OwnMainSlotTuple env ctx bridge OpaqueBorrowAdtSpec.empty γt ρ
      (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
      (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
      (info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
      (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
      (binds.mutBinds ρ) (binds.projMutBinds ρ) (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
      (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
      (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket
  let held_in_mut : IProp GF :=
    iprop(∀ (m_out : SlotValMap ctx) (a_slots : List (Σ t : SymTy, ctx.carrier t)) (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
      ⌜CallArgsSlotMatchesMap ctx m_out (A_in.flatMap absOutKeysOfEntry) a_slots⌝ -∗
      OwnMutBindSlotsExact env ctx bridge γt (binds.mutBinds ρ) a_slots
        shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
      WireSlotBag env ctx bridge L γt slotRes U (A_in.flatMap absOutKeysOfEntry) m_out)
  iintro Hback Hret_mut Hout_builder
  let InTokBag : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier) → IProp GF := fun a_in =>
    [∗list] q ∈ (A_out.flatMap absInKeysOfEntry).zip (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in),
      ∃ her : q.2.1.eraseSlotTy = q.1.2.eraseSlotTy,
        LoanMutSlotPayload env ctx bridge L γt slotRes U q.1.1 q.1.2
          (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) q.2.2)
  have hloan_in : ∀ p ∈ A_out.flatMap absInKeysOfEntry, ∃ ℓ, p.1 = .loan ℓ := fun p hp => by
    obtain ⟨b, _, hpb⟩ := call_forall₂_mem_left hmat_in p hp; exact ⟨hpb.choose, hpb.choose_spec.1⟩
  have hτ_in' : List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy)
      (A_out.flatMap absInKeysOfEntry) (mainInSlotTysAt info ρ) := by rw [hmain_in_eq]; exact hτ_in
  have hτ_out' : List.Forall₂ (fun p τ_s => τ_s = p.2.eraseSlotTy)
      (A_in.flatMap absOutKeysOfEntry) (mainOutSlotTysAt info ρ) := by rw [hmain_out_eq]; exact hτ_out
  have hin_pack : ∀ m_in, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
      ∃ a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier),
        ⌜readSlotKeysRightProd? ctx m_in inKeys (mainInSlotTysAt info ρ) = some a_in⌝ ∗ InTokBag a_in := by
    iintro %m_in Hin _ _ _
    ihave Hbag_all := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_in A.entries).1 $$ Hin
    irevert Hbag_all; rw [hA_ent, List.flatMap_append]; iintro Hbag_all
    icases (WireSlotBag_append env ctx bridge L γt slotRes (U := U)
        (A_in.flatMap absInKeysOfEntry) (A_out.flatMap absInKeysOfEntry) m_in).1 $$ Hbag_all with ⟨_, Hbag⟩
    icases call_inTokBag_of_wireSlotBag (env := env) (ctx := ctx) (bridge := bridge) (L := L) (γt := γt)
        (slotRes := slotRes) (U := U) hloan_in hτ_in' $$ Hbag with ⟨%a_in, %hr_eq, Htoks⟩
    iexists a_in; isplitr; · ipureintro; rw [hAout_in_eq]; exact hr_eq
    iexact Htoks
  have hout_unpack : ∀ a_out m_out,
      ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys (mainOutSlotTysAt info ρ) a_out = some m_out⌝ -∗
      held_in_mut -∗ NaPool γt (↑unsyncN) -∗ OutTuple a_out -∗
      |={⊤}=>
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) := by
    iintro %a_out %m_out %hw Hout_held Hpool HoutTup
    let shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun r => binds.shrBinds r ++ retCur.shrBinds r
    obtain ⟨a_slots, hmat_out, hown_tr⟩ := call_writeSlotKeysRightProd_matches outKeys (mainOutSlotTysAt info ρ)
      (A_in.flatMap absOutKeysOfEntry) (SlotValMap.empty ctx) m_out a_out (binds.mutBinds ρ)
      shrPool hAin_nd hlen_out_eq hAin_out_eq.symm hτ_out' hw
    have hdi_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length =
        (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out).length := by
      rw [call_unpackRightProd_length, hmain_out_eq]
    irevert HoutTup; unfold OutTuple OwnMainSlotTuple; rw [hdi_out, List.take_length]; iintro ⟨Hmut_out, _⟩
    ihave Hmut_slots := hown_tr $$ Hmut_out
    irevert Hmut_slots
    rw [call_ownMutBindSlotsExact_eq_of_flat shrPool wirePreds.nestedInTicket (fun _ _ _ _ => iprop(emp))
      OpaqueBorrowAdtSpec.empty OpaqueBorrowAdtSpec.empty hbinds_mut_flat]
    iintro Hmut_slots
    ihave Hw_in := Hout_held $$ %m_out %a_slots %shrPool %hmat_out Hmut_slots
    ihave Hw_bag := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A_in fs_in hlen_in).2 $$ Hw_in
    imodintro; iframe Hpool
    isplitl [Hw_bag]
    · rw [hA_ent, hfs_ent]
      iapply (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m_out A_in A_out fs_in fs_out hlen_in).mpr
      isplitl [Hw_bag]; · iexact Hw_bag
      · iapply (hAout_emp m_out)
    isplitr; · rw [hectx_wires.2]; simp; exact .rfl
    isplitr
    · iapply (call_bigSepL_of_mem fun cid hcid => hectx_emp.2 cid hcid m_out)
    · rw [hedges_nil.2]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hcl : ∀ (TermPost' : TerminationInfo → IProp GF) (a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier))
      (Ψ_cl : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
      iprop(MainBackClosureSpec env ctx bridge OpaqueBorrowAdtSpec.empty MSpecs TermPost binds retCur wirePreds γt ρ cl ∗
        ([∗list] b ∈ retCur.mutBinds ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) ∗
        held_in_mut) -∗
      NaPool γt (↑unsyncN) -∗ InTokBag a_in -∗ _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (cl a_in) Ψ_cl -∗
      |={⊤}=> ∃ a_out : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier),
        NaPool γt (↑unsyncN) ∗ held_in_mut ∗ OutTuple a_out ∗ Ψ_cl a_out := by
    iintro %TermPost' %a_in %Ψ_cl ⟨Hback', Hmut', Hout_h⟩ Hpool Htoks Hwp
    have hlen_in_unp : (A_out.flatMap absInKeysOfEntry).length =
        (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in).length := by
      rw [call_unpackRightProd_length, hmain_in_eq, hτ_in.length_eq]
    ihave Hmut_slots := call_ownMutBindSlotsExact_of_inTokBag hEnv hmat_in hlen_in_unp
      hret_mut_eq $$ Hmut' Htoks
    have hown_in_eq :
        OwnMutBindSlotsExact env ctx bridge γt (retCur.mutBinds ρ)
          (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in) ⊢@{IProp GF} InTuple a_in := by
      unfold InTuple OwnMainSlotTuple
      have hdi : (info.sig.output.directMutSlotTysAt ρ).length =
          (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in).length := by
        rw [call_unpackRightProd_length, hmain_in_eq]
      have hpr : (info.sig.output.projMutSlotTysAt ρ).length = 0 := by rw [hproj_in_nil]; rfl
      have hpo : info.sig.output.projMutOrigAdtTysAt ρ = [] :=
        List.eq_nil_of_length_eq_zero ((SymTy.projMutOrigAdtTysAt_length ρ info.sig.output).trans (by rw [hproj_in_nil]; rfl))
      iintro Hmut_s
      dsimp only
      simp only [hdi, List.take_length, List.drop_length, hpr, List.take_zero, List.drop_zero,
        hni, Bool.false_eq_true, ↓reduceIte, List.length_nil, hpo,
        hret_rest_nil.1, hret_rest_nil.2.1, hret_rest_nil.2.2]
      isplitl [Hmut_s]; · iexact Hmut_s
      isplitr; · unfold OwnProjAdtSlotsExact; itrivial
      isplitr; · unfold OwnNestedMutSlotsExact; itrivial
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    ihave Hin_tup := hown_in_eq $$ Hmut_slots
    irevert Hin_tup; dsimp only [InTuple]; iintro Hin_tup
    irevert Hback'; unfold MainBackClosureSpec; iintro Hback'
    ihave Hback_wp := Hback' $$ %TermPost' %a_in %Ψ_cl Hpool Hin_tup Hwp
    imod Hback_wp with ⟨%a_out, Hpool', Hout_tup, Hψ⟩
    imodintro; iexists a_out; iframe Hpool' Hout_h Hout_tup Hψ
  iapply (OwnAbsDagEntry_of_makeCallBack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes (U := U)
      ectx env_exec edges A fs inKeys outKeys (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl
      InTokBag OutTuple
      (iprop(MainBackClosureSpec env ctx bridge OpaqueBorrowAdtSpec.empty MSpecs TermPost binds retCur wirePreds γt ρ cl ∗
        ([∗list] b ∈ retCur.mutBinds ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) ∗
        held_in_mut))
      held_in_mut hlen hlen_out_eq hsub_out hedge_out hback hin_pack hout_unpack hcl)
  iframe Hback Hret_mut Hout_builder

end Stage7CallShrBagFlatHelpers

end Aeneas.IrisWP
