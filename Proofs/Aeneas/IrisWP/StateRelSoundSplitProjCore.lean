/-
  Core Helpers & Shared Projection Transport for `StateRelStepWithEnv` Split/Projector/Reborrow/Shared
  Soundness (`Aeneas.IrisWP.StateRelSoundSplitProjCore`, Milestone `M55`, Phase 2).

  Imports ONLY `Proofs.Aeneas.IrisWP.OwnStateLedger`:
  - **Section 1 (`SplitProjHelpers`)**: Pure key/fraction/slot-sum/context-plug/`SymHole`-read-write
      helpers, `SymBInnerSnap.shrFracSum` / `symBInnerFracSum` helpers, `CallShrWandsBag.spliceEntries`,
      `OwnAbsShrEntryEager` replacement (`sp_ownAbsShrEntryEager_replace_none`),
      `findLoanShr?` / `EvalSymVal` preservation (all 24 constructors), and `SymHole.write?` transport.
  - **Section 2 (`SplitProjTransport`)**: Shared 20-conjunct `CharonStateInterpBody` transport across
      projector-entry replacement (`sp_updateAbsEntries_proj_body_transport_withExtPin`,
      `sp_proj_dag_upd_of_perm`, `sp_proj_coh_upd`, `sp_proj_pure_wrap_withExtPin`)
      for `splitProj{Tuple,Regions,Adt}` with 9-field `CharonExtPinHook`.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedgerCore
import Proofs.Aeneas.IrisWP.OwnStateDagStateRel
import Proofs.Aeneas.IrisWP.OwnStateDagPrePack
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole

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

/-! ## Section 1: Pure, Fraction-Sum, `StaticShrLoanReserve`, `CallShrWandsBag`, & `SymValCtx` Helpers -/

section SplitProjHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_rat_perm_sum_eq : ∀ {xs ys : List Rat}, xs.Perm ys → xs.sum = ys.sum
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [sp_rat_perm_sum_eq h]
  | x :: y :: _, _ :: _ :: _, .swap _ _ _ => by
    dsimp only [List.sum_cons]
    rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm x y]
  | _, _, .trans h1 h2 => (sp_rat_perm_sum_eq h1).trans (sp_rat_perm_sum_eq h2)

theorem sp_uniqueAbs_eq {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hB : B ∈ Ω.abs) (hid : B.id = aid) :
    B = A := by
  have hAid : A.id = aid := os_findAbs?_id hA
  obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hA)
  have hcu : Ω.UniqueAbsAt aid := huniq; dsimp only [SymState.UniqueAbsAt] at hcu
  by_cases he : B = A; { exact he }
  · exfalso; rw [hsp] at hB hcu; rcases List.mem_append.mp hB with hb1 | hb2
    · have h1 := (List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid)).mpr ⟨B, hb1, beq_iff_eq.mpr hid⟩
      simp only [List.countP_append, List.countP_cons, hAid, beq_self_eq_true, ↓reduceIte] at hcu; omega
    · rcases List.mem_cons.mp hb2 with rfl | hb3
      · exact he rfl
      · have h1 := (List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid)).mpr ⟨B, hb3, beq_iff_eq.mpr hid⟩
        simp only [List.countP_append, List.countP_cons, hAid, beq_self_eq_true, ↓reduceIte] at hcu; omega

theorem sp_giveBackSlotTy?_none (ty : SymTy) (r : RegionVar) (_hr : r ≠ .erased) :
    (ty.hasBorrows = false → ty.giveBackSlotTy? [r] = none) ∧
    (ty.containsRegion r = false → ty.giveBackSlotTy? [r] = none) :=
  ⟨dagPre_giveBackSlotTy?_none_of_hasBorrows_false r ty, fun hc =>
    Option.eq_none_iff_forall_not_mem.mpr fun τ hτ => by
      have hi := (dagPre_giveBackSlotTy?_imp_containsRegion r ty (Option.isSome_iff_exists.mpr ⟨τ, hτ⟩)).1
      rw [hc] at hi; cases hi⟩

theorem sp_tuple_giveBackSlotTy?_eq_unique {elems : List SymTy} {r : RegionVar}
    (hr_ne : r ≠ .erased)
    (hcp : elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1) :
    ∃ (ty_f : SymTy), ty_f ∈ elems ∧ ty_f.hasBorrows = true ∧ ty_f.containsRegion r = true ∧
      (∀ ty' ∈ elems, ty'.hasBorrows = true → ty'.containsRegion r = true → ty' = ty_f) ∧
      (SymTy.tuple elems).giveBackSlotTy? [r] = ty_f.giveBackSlotTy? [r] := by
  have haux : ∀ (xs : List SymTy), xs.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1 →
      ∃ ty_f xs₁ xs₂, xs = xs₁ ++ ty_f :: xs₂ ∧ ty_f.hasBorrows = true ∧ ty_f.containsRegion r = true ∧
        (∀ t ∈ xs₁ ++ xs₂, (t.hasBorrows && t.containsRegion r) = false) := by
    intro xs; induction xs with | nil => simp | cons x xs ih =>
      intro hcnt; simp only [List.countP_cons] at hcnt
      by_cases hx : (x.hasBorrows && x.containsRegion r) = true
      · simp only [hx, ↓reduceIte] at hcnt
        have hc0 : xs.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 0 := by omega
        exact ⟨x, [], xs, rfl, (Bool.and_eq_true_iff.mp hx).1, (Bool.and_eq_true_iff.mp hx).2,
          fun y hy => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hc0 y hy)⟩
      · have hxf := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
        obtain ⟨ty_f, xs₁, xs₂, rfl, hb, hc, hall⟩ := ih hcnt
        exact ⟨ty_f, x :: xs₁, xs₂, rfl, hb, hc, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy1; exact hxf; exact hall y hy1⟩
  obtain ⟨ty_f, xs₁, xs₂, rfl, hb, hc, hall⟩ := haux elems hcp
  refine ⟨ty_f, by simp, hb, hc, fun ty' hm hb' hc' => ?_, ?_⟩
  · rcases (by simpa only [List.mem_append, List.mem_cons] using hm : ty' ∈ xs₁ ∨ ty' = ty_f ∨ ty' ∈ xs₂) with h | rfl | h
    · have := hall ty' (List.mem_append_left _ h); simp [hb', hc'] at this
    · rfl
    · have := hall ty' (List.mem_append_right _ h); simp [hb', hc'] at this
  · have hnone : ∀ ty' ∈ xs₁ ++ xs₂, ty'.giveBackSlotTy? [r] = none := fun ty' hm => by
      rcases Bool.and_eq_false_iff.mp (hall ty' hm) with hfb | hfc
      · exact (sp_giveBackSlotTy?_none ty' r hr_ne).1 hfb
      · exact (sp_giveBackSlotTy?_none ty' r hr_ne).2 hfc
    have hflat : ∀ (zs : List SymTy),
        (zs.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = zs.filterMap (·.giveBackSlotTy? [r]) := by
      intro zs; induction zs with | nil => rfl | cons z zs _ => simp [List.attach_cons, List.filterMap_cons]
    have hfm : ∀ zs : List SymTy, (∀ z ∈ zs, z.giveBackSlotTy? [r] = none) → zs.filterMap (·.giveBackSlotTy? [r]) = [] :=
      fun zs hz => List.filterMap_eq_nil_iff.mpr hz
    have hmap : ((xs₁ ++ ty_f :: xs₂).attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = (ty_f.giveBackSlotTy? [r]).toList := by
      rw [hflat, List.filterMap_append, List.filterMap_cons, hfm xs₁ (fun z hz => hnone z (List.mem_append_left _ hz)),
        hfm xs₂ (fun z hz => hnone z (List.mem_append_right _ hz))]
      cases ty_f.giveBackSlotTy? [r] <;> simp
    rw [SymTy.giveBackSlotTy?, hmap]; cases ty_f.giveBackSlotTy? [r] <;> rfl

theorem sp_splitProjTuple_keys_perm (σ : SymId) (elems : List SymTy)
    (rs : List RegionVar) (hrs_nd : rs.Nodup) (hrs_noEr : .erased ∉ rs)
    (hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true) :
    ((splitProjEntriesForTys true σ rs elems).flatMap absInKeysOfEntry).Perm
      (absInKeysOfEntry (.projLoans σ (.tuple elems) rs)) ∧
    ((splitProjEntriesForTys false σ rs elems).flatMap absOutKeysOfEntry).Perm
      (absOutKeysOfEntry (.projBorrows σ (.tuple elems) rs)) := by
  have hof_map : ∀ {α β : Type _} (f : α → β) {l : List α}, (l.map f).Nodup → l.Nodup := by
    intro α β f l; induction l with
    | nil => intro _; exact .nil
    | cons a tl ihl =>
      intro h; rw [List.map_cons, List.nodup_cons] at h
      exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), ihl h.2⟩
  have hcore : ∀ (isLoan : Bool),
      ((splitProjEntriesForTys isLoan σ rs elems).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)).Perm
      (rs.filterMap fun r => ((SymTy.tuple elems).giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ r, τ_s)) := by
    intro isLoan
    have hsub_keys : ∀ (ty : SymTy) (zs : List RegionVar), zs.Nodup →
        ((zs.filterMap (fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ r, τ_s))).map Prod.fst).Nodup := by
      intro ty zs hnd
      have hs : ((zs.filterMap (fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ r, τ_s))).map Prod.fst).Sublist
          (zs.map (BackSlotKey.proj σ)) := by
        clear hcp hrs_noEr hrs_nd hnd; induction zs with
        | nil => simp
        | cons z zs ih =>
          simp only [List.filterMap_cons]
          cases ty.giveBackSlotTy? [z] with
          | none => simpa only [Option.map_none, List.map_cons] using ih.trans (List.sublist_cons_self _ _)
          | some _ => simpa only [List.map_cons, Option.map_some] using List.Sublist.cons_cons (BackSlotKey.proj σ z) ih
      have hnd_map : (zs.map (BackSlotKey.proj σ)).Nodup := by
        clear hs; induction zs with
        | nil => exact .nil
        | cons z zs ihz =>
          rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ihz hnd.2⟩
          rcases List.mem_map.mp hm with ⟨z', hz', heq⟩
          injection heq with _ hz_eq; exact hnd.1 (hz_eq ▸ hz')
      exact hs.nodup hnd_map
    have hnd_rhs := hsub_keys (.tuple elems) rs hrs_nd
    let keyFn : AbsProjEntry → List (BackSlotKey × SymTy) := if isLoan then absInKeysOfEntry else absOutKeysOfEntry
    have hkey_def : ∀ ty zs, keyFn (if isLoan then .projLoans σ ty zs else .projBorrows σ ty zs) =
        (zs.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ r, τ_s)) := fun ty zs => by
      cases isLoan <;> rfl
    change (((splitProjEntriesForTys isLoan σ rs elems).flatMap keyFn).Perm _)
    have hnd_app : ∀ {α : Type} {a b : List α}, a.Nodup → b.Nodup → (∀ x ∈ a, x ∉ b) → (a ++ b).Nodup := by
      intro α a b ha hb hd; induction a with
      | nil => exact hb
      | cons x xs ih =>
        rw [List.nodup_cons] at ha; rw [List.cons_append, List.nodup_cons]
        exact ⟨fun hm => (List.mem_append.mp hm).elim ha.1 (hd x (.head _)),
          ih ha.2 (fun y hy => hd y (.tail _ hy))⟩
    have hnd_disj : ∀ (xs : List SymTy),
        (∀ r ∈ rs, xs.countP (fun ty => ty.hasBorrows && ty.containsRegion r) ≤ 1) →
        (((splitProjEntriesForTys isLoan σ rs xs).flatMap keyFn).map Prod.fst).Nodup := by
      intro xs hxs; dsimp only [splitProjEntriesForTys]
      induction xs with
      | nil => simp
      | cons ty xs ih =>
        have hxs' : ∀ r ∈ rs, xs.countP (fun t => t.hasBorrows && t.containsRegion r) ≤ 1 := fun r hr => by
          have := hxs r hr; simp only [List.countP_cons] at this; omega
        rw [List.filterMap_cons]
        by_cases hcond : (ty.hasBorrows && !(rs.filter (ty.containsRegion ·)).isEmpty) = true
        · simp only [hcond, ↓reduceIte, List.flatMap_cons, List.map_append]
          refine hnd_app ?_ (ih hxs') fun k hk1 hk2 => ?_
          · rw [hkey_def]; exact hsub_keys ty _ (hrs_nd.filter _)
          · rw [hkey_def] at hk1; simp only [List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at hk1
            rcases hk1 with ⟨⟨k', τ'⟩, ⟨r, hr_f, _, _, heq⟩, rfl⟩
            have hr_k : k' = .proj σ r := by cases heq; rfl
            rw [List.mem_filter] at hr_f
            simp only [List.mem_map, List.mem_flatMap, List.mem_filterMap] at hk2
            rcases hk2 with ⟨⟨p', τp'⟩, ⟨e', ⟨ty', hty', he'⟩, hp'⟩, hpk'⟩
            by_cases hcond' : (ty'.hasBorrows && !(rs.filter (ty'.containsRegion ·)).isEmpty) = true
            · simp only [hcond', ↓reduceIte, Option.some.injEq] at he'; subst e'
              rw [hkey_def] at hp'; simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp'
              rcases hp' with ⟨r', hr'_f, _, _, heq'⟩
              have hr'_k : p' = .proj σ r' := by cases heq'; rfl
              rw [List.mem_filter] at hr'_f
              have heq_r : r = r' := by have h := hr_k.symm.trans (hpk'.symm.trans hr'_k); injection h
              subst heq_r; have hc := hxs r hr_f.1
              simp only [List.countP_cons] at hc
              have h1 : (ty.hasBorrows && ty.containsRegion r) = true := by simp [(Bool.and_eq_true_iff.mp hcond).1, hr_f.2]
              have h2 := (List.countP_pos_iff (p := fun t : SymTy => t.hasBorrows && t.containsRegion r)).mpr
                ⟨ty', hty', Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hcond').1, hr'_f.2⟩⟩
              simp only [h1, ↓reduceIte] at hc; omega
            · simp only [Bool.not_eq_true] at hcond'; simp [hcond'] at he'
        · simp only [Bool.not_eq_true] at hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ih hxs'
    have hnd_lhs := hof_map Prod.fst (hnd_disj elems fun r hr => by have := beq_iff_eq.mp (List.all_eq_true.mp hcp r hr); omega)
    refine (List.perm_ext_iff_of_nodup hnd_lhs (hof_map Prod.fst hnd_rhs)).mpr fun p => ?_
    simp only [List.mem_flatMap, List.mem_filterMap, splitProjEntriesForTys]; constructor
    · rintro ⟨e, ⟨ty, hty, he⟩, hp⟩
      by_cases hcond : (ty.hasBorrows && !(rs.filter (ty.containsRegion ·)).isEmpty) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at he; subst e
        rw [hkey_def] at hp; simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
        rcases hp with ⟨r, hrf, τ_s, hgb, heq_p⟩
        rw [List.mem_filter] at hrf; subst heq_p
        obtain ⟨ty_f, _, _, _, huniq, hgb_tup⟩ := sp_tuple_giveBackSlotTy?_eq_unique (fun h => hrs_noEr (h ▸ hrf.1)) (beq_iff_eq.mp (List.all_eq_true.mp hcp r hrf.1))
        have hty_eq := huniq ty hty (Bool.and_eq_true_iff.mp hcond).1 hrf.2; subst hty_eq
        exact ⟨r, hrf.1, by simp [hgb_tup, hgb]⟩
      · simp only [Bool.not_eq_true] at hcond; simp [hcond] at he
    · rintro ⟨r, hr, hp⟩; rcases Option.map_eq_some_iff.mp hp with ⟨τ_s, hgb_tup, rfl⟩
      obtain ⟨ty_f, hty_f, hb_f, hc_f, _, hgb_eq⟩ := sp_tuple_giveBackSlotTy?_eq_unique (fun h => hrs_noEr (h ▸ hr)) (beq_iff_eq.mp (List.all_eq_true.mp hcp r hr))
      have hrf : r ∈ rs.filter (ty_f.containsRegion ·) := List.mem_filter.mpr ⟨hr, hc_f⟩
      have hne_f : (rs.filter (ty_f.containsRegion ·)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr fun hn => by rw [hn] at hrf; cases hrf
      refine ⟨if isLoan then .projLoans σ ty_f (rs.filter (ty_f.containsRegion ·)) else .projBorrows σ ty_f (rs.filter (ty_f.containsRegion ·)),
        ⟨ty_f, hty_f, by simp [hb_f, hne_f]⟩, ?_⟩
      rw [hkey_def]
      exact List.mem_filterMap.mpr ⟨r, hrf, by rw [← hgb_eq, hgb_tup]; rfl⟩
  exact ⟨hcore true, hcore false⟩

theorem sp_wireSlotBag_perm {ctx : PolyTyCtx Eff krate fd}
    (env : HiTypeEnv T GF Eff pc) (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    {ks₁ ks₂ : List (BackSlotKey × SymTy)} (hp : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m := by
  unfold WireSlotBag; exact (BigSepL.bigSepL_perm hp).1

theorem sp_interpAbsEntriesF_replace_none_explicit
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry) (fs : List AbsEntryFrac)
    (he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e ≠ .loanShr ℓ snap))
    (hrepl_none : ∀ e' ∈ repl, (∀ ℓ ty, e' ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e' ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e' ≠ .loanShr ℓ snap))
    (hiff : InterpAbsEntry env L Γ Γ_symB S γt e ⊢@{IProp GF} InterpAbsEntries env L Γ Γ_symB S γt repl) :
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ⌜∀ ℓ_phys : LLBC.Loan,
        absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ repl ++ suf) fs' ℓ_phys⌝ ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ repl ++ suf) fs' := by
  intro fs'; iintro HF
  irevert HF; rw [List.append_assoc pre [e] suf]; iintro HF
  icases (InterpAbsEntriesF_append_split env L Γ Γ_symB S γt pre ([e] ++ suf) fs) $$ HF with ⟨%fsp, %fs_rs, %⟨hfs1, hlen_p, _⟩, Hpre, Hrs⟩
  icases (InterpAbsEntriesF_append_split env L Γ Γ_symB S γt [e] suf fs_rs) $$ Hrs with ⟨%fs_1, %fss, %⟨hfs2, hlen_1, _⟩, H1, Hsuf⟩
  rcases fs_1 with _ | ⟨f, _ | _⟩ <;> try (simp at hlen_1; done)
  have hfs_eq : fs = fsp ++ [f] ++ fss := by rw [hfs1, hfs2]; simp [List.append_assoc]
  have hfsp_eq : fsp = fs.take pre.length := by
    rw [hfs_eq, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hfss_eq : fss = fs.drop (pre.length + 1) := by
    rw [hfs_eq, show pre.length + 1 = (fsp ++ [f]).length by simp [hlen_p], List.drop_left]
  icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e [] f []).1 $$ H1 with ⟨HeF, _⟩
  have hfn : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF} ⌜f = .none⌝ ∗ InterpAbsEntry env L Γ Γ_symB S γt e := by
    cases e with
    | borrowShr ℓ t => exact absurd rfl (he_none.1 ℓ t)
    | borrowMut ℓ v => exact absurd rfl (he_none.2.1 ℓ v)
    | loanShr ℓ s => exact absurd rfl (he_none.2.2 ℓ s)
    | _ => unfold InterpAbsEntryF; exact .rfl
  icases hfn $$ HeF with ⟨%hf_none, He⟩; subst hf_none; ihave Hrepl := hiff $$ He
  have htoF : ∀ es : List AbsProjEntry, (∀ x ∈ es, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, x ≠ .loanShr ℓ snap)) →
      InterpAbsEntries env L Γ Γ_symB S γt es ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt es (List.replicate es.length .none) := by
    intro es hes_n; induction es with
    | nil => exact (InterpAbsEntries_nil ..).1.trans (InterpAbsEntriesF_nil ..).2
    | cons x xs ihx =>
      refine (InterpAbsEntries_cons ..).1.trans ?_; iintro ⟨Hx, Hxs⟩
      simp only [List.length_cons, List.replicate_succ]
      iapply (InterpAbsEntriesF_cons ..).mpr; isplitl [Hx]
      · have hxn := hes_n x (.head _)
        cases x with
        | borrowShr ℓ t => exact absurd rfl (hxn.1 ℓ t)
        | borrowMut ℓ v => exact absurd rfl (hxn.2.1 ℓ v)
        | loanShr ℓ s => exact absurd rfl (hxn.2.2 ℓ s)
        | _ => unfold InterpAbsEntryF; isplitr; { ipureintro; rfl }; iexact Hx
      · iapply ihx (fun y hy => hes_n y (.tail _ hy)); iexact Hxs
  ihave HreplF := htoF repl hrepl_none $$ Hrepl
  have hfs'_eq : fs' = fsp ++ List.replicate repl.length AbsEntryFrac.none ++ fss := by
    dsimp only [fs']; rw [← hfsp_eq, ← hfss_eq]
  isplitr
  · ipureintro; intro ℓ_phys
    have hz : absEntryFracVal S.ownsSnapFn L ℓ_phys e .none = 0 := by
      cases e with
      | borrowShr ℓ t => exact absurd rfl (he_none.1 ℓ t)
      | borrowMut ℓ v => exact absurd rfl (he_none.2.1 ℓ v)
      | loanShr ℓ s => exact absurd rfl (he_none.2.2 ℓ s)
      | _ => rfl
    rw [hfs_eq, hfs'_eq, List.append_assoc fsp [.none] fss]
    dsimp only [List.singleton_append]
    rw [absEntriesShrFracSum_append S.ownsSnapFn L pre (e :: suf) fsp (AbsEntryFrac.none :: fss) ℓ_phys hlen_p,
      absEntriesShrFracSum_cons, hz, Rat.zero_add,
      absEntriesShrFracSum_append S.ownsSnapFn L (pre ++ repl) suf (fsp ++ List.replicate repl.length AbsEntryFrac.none) fss ℓ_phys (by simp [hlen_p]),
      absEntriesShrFracSum_append S.ownsSnapFn L pre repl fsp (List.replicate repl.length AbsEntryFrac.none) ℓ_phys hlen_p,
      absEntriesShrFracSum_replicate_none S.ownsSnapFn L repl ℓ_phys, Rat.add_zero]
  · rw [hfs'_eq]
    iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (pre ++ repl) suf (fsp ++ List.replicate repl.length AbsEntryFrac.none) fss (by simp [hlen_p])).mpr
    isplitl [Hpre HreplF]
    · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre repl fsp (List.replicate repl.length AbsEntryFrac.none) hlen_p).mpr
      iframe Hpre HreplF
    · iexact Hsuf

/-- Replace non-`.loanShr`/non-`.borrowShr`/non-`.borrowMut` entry `e` with `.none`-fractional `repl`
    directly inside eager `OwnAbsShrEntryEager` (without needing to unpack `shrReqs`!). -/
theorem sp_ownAbsShrEntryEager_replace_none
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hes : A.entries = pre ++ [e] ++ suf)
    (he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e ≠ .loanShr ℓ snap))
    (hrepl_none : ∀ e' ∈ repl, (∀ ℓ ty, e' ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e' ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e' ≠ .loanShr ℓ snap))
    (hiff : InterpAbsEntry env L Γ Γ_symB S γt e ⊢@{IProp GF} InterpAbsEntries env L Γ Γ_symB S γt repl) :
    let A' := { A with entries := pre ++ repl ++ suf }
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A' fs' := by
  intro A' fs'
  have hnon_nl : ∀ (es : List AbsProjEntry) (fs₀ : List AbsEntryFrac),
      (∀ x ∈ es, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, x ≠ .loanShr ℓ snap)) →
      fs₀ = List.replicate es.length .none →
      InterpAbsEntries env L Γ Γ_symB S γt es ⊢@{IProp GF}
        [∗list] p ∈ (es.zip fs₀).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2 := by
    intro es fs₀ hes_n hfs0; subst hfs0; induction es with
    | nil => simp only [List.length_nil, List.replicate_zero, List.zip_nil_left, List.filter_nil]; exact (InterpAbsEntries_nil ..).1
    | cons x xs ihx =>
      have hxn := hes_n x (.head _)
      have hxls : x.isLoanShr = false := by cases x with | loanShr ℓ s => exact absurd rfl (hxn.2.2 ℓ s) | _ => rfl
      refine (InterpAbsEntries_cons ..).1.trans ?_; iintro ⟨Hx, Hxs⟩
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.filter_cons, hxls, Bool.not_false, ↓reduceIte]
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hx]
      · cases x with
        | borrowShr ℓ t => exact absurd rfl (hxn.1 ℓ t)
        | borrowMut ℓ v => exact absurd rfl (hxn.2.1 ℓ v)
        | loanShr ℓ s => exact absurd rfl (hxn.2.2 ℓ s)
        | _ => unfold InterpAbsEntryF; isplitr; { ipureintro; rfl }; iexact Hx
      · iapply ihx (fun y hy => hes_n y (.tail _ hy)); iexact Hxs
  have he_ls : e.isLoanShr = false := by
    cases e with
    | loanShr ℓ s => exact absurd rfl (he_none.2.2 ℓ s)
    | _ => rfl
  have hrepl_ls : ∀ x ∈ repl, x.isLoanShr = false := fun x hx => by
    have hxn := hrepl_none x hx
    cases x with
    | loanShr ℓ s => exact absurd rfl (hxn.2.2 ℓ s)
    | _ => rfl
  have hrepl_ls_f : (repl.zip (List.replicate repl.length AbsEntryFrac.none)).filter (fun p => p.1.isLoanShr) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [hrepl_ls p.1 (List.of_mem_zip hp).1]
  unfold OwnAbsShrEntryEager; iintro ⟨%hl, Hl, Hnl⟩
  have hn_lt : pre.length < fs.length := by rw [← hl, hes]; simp
  let fsp := fs.take pre.length; let f := fs[pre.length]; let fss := fs.drop (pre.length + 1)
  have hlen_p : fsp.length = pre.length := by simp [fsp]; omega
  have hfs_eq : fs = fsp ++ [f] ++ fss := by
    have h1 := (List.take_append_drop pre.length fs).symm; have h2 := List.drop_eq_getElem_cons hn_lt
    rw [h1, h2]; simp [fsp, f, fss]
  have hlen_s : fss.length = suf.length := by
    have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes; rw [← hl] at h1; simp at h1 h2; omega
  have hfs'_eq : fs' = fsp ++ List.replicate repl.length .none ++ fss := rfl
  have hl' : A'.entries.length = fs'.length := by
    dsimp only [A']; rw [hfs'_eq]; simp [List.length_append, hlen_p, hlen_s]
  have hzip_old : A.entries.zip fs = pre.zip fsp ++ (e, f) :: suf.zip fss := by
    rw [hes, hfs_eq, List.append_assoc, List.append_assoc, List.zip_append hlen_p.symm]
    dsimp only [List.singleton_append]; rw [List.zip_cons_cons]
  have hzip_new : A'.entries.zip fs' = pre.zip fsp ++ repl.zip (List.replicate repl.length .none) ++ suf.zip fss := by
    dsimp only [A']; rw [hfs'_eq, List.append_assoc, List.append_assoc, List.zip_append hlen_p.symm,
      List.zip_append (by simp : repl.length = (List.replicate repl.length AbsEntryFrac.none).length), List.append_assoc]
  have hl_eq : (A'.entries.zip fs').filter (fun p => p.1.isLoanShr) = (A.entries.zip fs).filter (fun p => p.1.isLoanShr) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_append, List.filter_cons,
      he_ls, hrepl_ls_f]; simp
  have hnl_step :
      ([∗list] p ∈ (A.entries.zip fs).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A'.entries.zip fs').filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_append, List.filter_cons, he_ls]
    simp only [Bool.not_false, ↓reduceIte]
    iintro H
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H with ⟨Hp, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨HeF, Hs⟩
    have hfn : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF} InterpAbsEntry env L Γ Γ_symB S γt e := by
      cases e with
      | borrowShr ℓ t => exact absurd rfl (he_none.1 ℓ t)
      | borrowMut ℓ v => exact absurd rfl (he_none.2.1 ℓ v)
      | loanShr ℓ s => exact absurd rfl (he_none.2.2 ℓ s)
      | _ => unfold InterpAbsEntryF; iintro ⟨_, He⟩; iexact He
    ihave He := hfn $$ HeF
    ihave Hrepl0 := hiff $$ He
    ihave Hrepl := hnon_nl repl (List.replicate repl.length .none) hrepl_none rfl $$ Hrepl0
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hp Hrepl]; { iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hp Hrepl }
    { iexact Hs }
  isplitr; { ipureintro; exact hl' }
  isplitl [Hl]; { rw [hl_eq]; iexact Hl }
  cases shrReqs with
  | nil => iapply hnl_step; iexact Hnl
  | cons req reqs =>
    iintro Hpool Hreqs; imod Hnl $$ Hpool Hreqs with ⟨Hpool', Hn'⟩
    imodintro; isplitl [Hpool']; { iexact Hpool' }
    iapply hnl_step; iexact Hn'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srsp_perm_flatMap {α β : Type _} (f : α → List β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y zs =>
    simpa only [List.flatMap_cons, ← List.append_assoc] using
      (List.perm_append_comm (l₁ := f y) (l₂ := f x)).append_right (zs.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Focus & update `A.entries` and `F_abs` at `aid` directly inside `InterpAbsShrDagEager`. -/
theorem sp_interpAbsShrDagEager_focus_abs_update_F
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs aid) A (F_abs aid) ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac),
        ⌜A'.id = aid ∧ ∀ p ∈ shrReqs aid, ∃ snap, .loanShr p.1 snap ∈ A'.entries⌝ -∗
        OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs aid) A' fs' -∗
        InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs
          (fun id => if id == aid then fs' else F_abs id) (Ω.updateAbs aid (fun _ => A'))) := by
  have hAid : A.id = aid := os_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hpermΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hAid]; iintro HA
  isplitl [HA]; { iexact HA }
  iintro %A' %fs' %⟨hid', hmem'⟩ HA'
  have hperm' : (Ω.updateAbs aid (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs aid).abs) := by
    dsimp only [SymState.updateAbs, SymState.removeAbs, SymState.findAbs?, SymState.UniqueAbsAt] at hA huniq ⊢
    generalize Ω.abs = xs at hA huniq
    induction xs with
    | nil => simp at hA
    | cons B Bs ih =>
      simp only [List.find?_cons] at hA; simp only [List.countP_cons] at huniq
      simp only [List.map_cons, List.filter_cons]
      cases hb : B.id == aid
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hA huniq ⊢
        simp only [show (B.id != aid) = true by simp [bne, hb], ↓reduceIte]
        exact (List.Perm.cons B (ih hA huniq)).trans (List.Perm.swap A' B _)
      · simp only [hb, Option.some.injEq, ↓reduceIte] at hA huniq; subst hA
        simp only [show (B.id != aid) = false by simp [bne, hb], Bool.false_eq_true, ↓reduceIte]
        have hall : ∀ X ∈ Bs, (X.id == aid) = false := fun X hX => by
          cases hc : X.id == aid
          · rfl
          · have hpos : 0 < Bs.countP (fun Y => Y.id == aid) := List.countP_pos_iff.mpr ⟨X, hX, hc⟩
            omega
        have hmap_Bs : Bs.map (fun A => if A.id == aid then A' else A) = Bs := by
          conv => rhs; rw [← List.map_id Bs]
          exact List.map_congr_left fun X hX => by simp [hall X hX]
        rw [hmap_Bs, List.filter_eq_self.mpr (fun X hX => by simp [bne, hall X hX])]
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB => by
    have hb := (List.mem_filter.mp hB).2; simpa using hb
  have hperm_orig_reqs : (Ω.abs.flatMap fun B => shrReqs B.id).Perm
      (shrReqs A.id ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
    have h1 := srsp_perm_flatMap (fun B => shrReqs B.id) hpermΩ
    simpa only [List.flatMap_cons] using h1
  have hperm_new_reqs : ((Ω.updateAbs aid (fun _ => A')).abs.flatMap fun B => shrReqs B.id).Perm
      (shrReqs A'.id ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
    have h1 := srsp_perm_flatMap (fun B => shrReqs B.id) hperm'
    simpa only [List.flatMap_cons] using h1
  have hperm_reqs : ((Ω.updateAbs aid (fun _ => A')).abs.flatMap fun B => shrReqs B.id).Perm
      (Ω.abs.flatMap fun B => shrReqs B.id) := by
    rw [hid'] at hperm_new_reqs; rw [hAid] at hperm_orig_reqs
    exact hperm_new_reqs.trans hperm_orig_reqs.symm
  isplitr
  · ipureintro
    refine ⟨((hperm_reqs.map Prod.fst).nodup_iff).mpr hnd_r, fun B hB p hp => ?_, fun bid hfb => ?_⟩
    · rcases List.mem_cons.mp (hperm'.subset hB) with rfl | hrem
      · exact hmem' p (by simpa [hid'] using hp)
      · exact hmem_r B (hpermΩ.symm.subset (.tail _ hrem)) p hp
    · have hne_bid : bid ≠ aid := by rintro rfl; exact hfb ⟨A', hperm'.symm.subset (.head _), hid'⟩
      apply hfr_r bid; rintro ⟨Q, hQ, hqid⟩
      rcases List.mem_cons.mp (hpermΩ.subset hQ) with rfl | hrem
      · exact hfb ⟨A', hperm'.symm.subset (.head _), hid'.trans (hAid.symm.trans hqid)⟩
      · exact hfb ⟨Q, hperm'.symm.subset (.tail _ hrem), hqid⟩
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm').2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HA']; { simp only [hid', beq_self_eq_true, ↓reduceIte]; iexact HA' }
    iapply (BigSepL.bigSepL_mono fun {_} {B} hB => by
      have hne : B.id ≠ aid := hne_rem B (List.mem_of_getElem? hB)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
    iexact Hrest

private theorem sp_absEntries_sum_append (g : AbsProjEntry → AbsEntryFrac → Rat) :
    ∀ (es1 es2 : List AbsProjEntry) (fs1 fs2 : List AbsEntryFrac), es1.length = fs1.length →
      (((es1 ++ es2).zip (fs1 ++ fs2)).map (fun p => g p.1 p.2)).sum =
        ((es1.zip fs1).map (fun p => g p.1 p.2)).sum + ((es2.zip fs2).map (fun p => g p.1 p.2)).sum
  | [], _, [], _, _ => by simp
  | x :: xs, es2, f :: fs, fs2, hl => by
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [sp_absEntries_sum_append g xs es2 fs fs2 (by simpa using hl), Rat.add_assoc]
  | _ :: _, _, [], _, hl | [], _, _ :: _, _, hl => by simp at hl

theorem sp_absEntries_replace_none_sums (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (fs : List AbsEntryFrac) (hlen : pre.length + 1 + suf.length = fs.length)
    (he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e ≠ .loanShr ℓ snap))
    (hrepl_none : ∀ e' ∈ repl, (∀ ℓ ty, e' ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e' ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e' ≠ .loanShr ℓ snap)) :
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    absEntriesShrFracSum ownsSnap L (pre ++ repl ++ suf) fs' ℓ_phys = absEntriesShrFracSum ownsSnap L (pre ++ [e] ++ suf) fs ℓ_phys ∧
    absEntriesSymBShrFracSum ownsSnap Γ_symB L (pre ++ repl ++ suf) fs' ℓ_phys = absEntriesSymBShrFracSum ownsSnap Γ_symB L (pre ++ [e] ++ suf) fs ℓ_phys ∧
    absEntriesResFracSum ownsSnap L (pre ++ repl ++ suf) fs' ℓ_phys = absEntriesResFracSum ownsSnap L (pre ++ [e] ++ suf) fs ℓ_phys := by
  intro fs'; let fsp := fs.take pre.length; let fss := fs.drop (pre.length + 1)
  have hlen_p : fsp.length = pre.length := List.length_take_of_le (by omega)
  obtain ⟨f, hfs⟩ : ∃ f, fs = fsp ++ [f] ++ fss := ⟨fs[pre.length]'(by omega), by simp [fsp, fss, List.take_append_getElem]⟩
  have hz_of : ∀ (g : AbsProjEntry → AbsEntryFrac → Rat),
      (∀ (x : AbsProjEntry) (f₀ : AbsEntryFrac),
        (∀ ℓ t, x ≠ .borrowShr ℓ t) → (∀ ℓ v, x ≠ .borrowMut ℓ v) → (∀ ℓ s, x ≠ .loanShr ℓ s) → g x f₀ = 0) →
      (((pre ++ repl ++ suf).zip fs').map (fun p => g p.1 p.2)).sum =
        (((pre ++ [e] ++ suf).zip fs).map (fun p => g p.1 p.2)).sum := by
    intro g hg
    have hr0 : ((repl.zip (List.replicate repl.length .none)).map (fun p => g p.1 p.2)).sum = 0 := by
      induction repl with | nil => simp | cons x xs ih =>
        have hx := hrepl_none x (.head _)
        simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
          hg x .none hx.1 hx.2.1 hx.2.2, ih (fun y hy => hrepl_none y (.tail _ hy)), Rat.zero_add]
    rw [hfs, show fs' = fsp ++ List.replicate repl.length .none ++ fss from rfl,
      List.append_assoc pre repl suf, List.append_assoc fsp _ fss,
      List.append_assoc pre [e] suf, List.append_assoc fsp [f] fss,
      sp_absEntries_sum_append g pre (repl ++ suf) fsp _ hlen_p.symm,
      sp_absEntries_sum_append g repl suf _ fss (by simp), hr0, Rat.zero_add]
    dsimp only [List.singleton_append]
    rw [sp_absEntries_sum_append g pre (e :: suf) fsp (f :: fss) hlen_p.symm]
    simp [hg e f he_none.1 he_none.2.1 he_none.2.2]
  refine ⟨hz_of (fun a b => absEntryFracVal ownsSnap L ℓ_phys a b) (fun x f₀ h1 h2 h3 => by cases x with | borrowShr ℓ t => exact absurd rfl (h1 ℓ t) | borrowMut ℓ v => exact absurd rfl (h2 ℓ v) | loanShr ℓ s => exact absurd rfl (h3 ℓ s) | _ => cases f₀ <;> rfl),
    hz_of (absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys) (fun x f₀ h1 h2 h3 => by cases x with | borrowShr ℓ t => exact absurd rfl (h1 ℓ t) | borrowMut ℓ v => exact absurd rfl (h2 ℓ v) | loanShr ℓ s => exact absurd rfl (h3 ℓ s) | _ => cases f₀ <;> rfl),
    hz_of (absEntryResFracVal ownsSnap L ℓ_phys) (fun x f₀ h1 h2 h3 => by cases x with | borrowShr ℓ t => exact absurd rfl (h1 ℓ t) | borrowMut ℓ v => exact absurd rfl (h2 ℓ v) | loanShr ℓ s => exact absurd rfl (h3 ℓ s) | _ => cases f₀ <;> rfl)⟩

/-- Shift active parked-borrow indices in `CallShrWandsBag` when splicing `[e]` at `idx`
    of `aid` with `repl` of length `replLen` (`j > idx ↦ j + replLen - 1`). -/
def CallShrWandsBag.spliceEntries {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx replLen : Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then
            { p with idx := p.idx + replLen - 1 }
          else p
        hinTokens := by
          have hmap : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then
                { p with idx := p.idx + replLen - 1 }
              else p).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split <;> rfl
          rw [hmap]; exact w.hinTokens } }

theorem CallShrWandsBag.spliceEntries_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx replLen : Nat) :
    (bag.spliceEntries aid idx replLen).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold CallShrWandsBag.inv CallShrWandsBag.spliceEntries; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩

theorem CallShrWandsBag.spliceEntries_cancelledFracSym {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx replLen : Nat) (ℓ_root : LLBC.Loan) :
    (bag.spliceEntries aid idx replLen).cancelledFracSym ℓ_root = bag.cancelledFracSym ℓ_root := by
  unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs CallShrWandsBag.spliceEntries; dsimp only
  congr 1; induction bag.wands with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp_def]; split <;> rfl

theorem CallShrWandsBag.spliceEntries_parkedActiveFracAt {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (idx replLen : Nat)
    (hno_at_idx : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn,
      p.isCancelled = false → p.aid = aid → p.idx ≠ idx) :
    ∀ bid j, (bag.spliceEntries aid idx replLen).parkedActiveFracAt bid j =
      if bid = aid then
        if j < idx then bag.parkedActiveFracAt aid j
        else if j < idx + replLen then 0
        else bag.parkedActiveFracAt aid (j + 1 - replLen)
      else bag.parkedActiveFracAt bid j := by
  intro bid j
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then { p with idx := p.idx + replLen - 1 } else p
  have htrP_tok : ∀ w : CallShrRegionWand T GF Eff pc S L γt,
      (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := fun w => by
    rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [trP, Function.comp_def]; split <;> rfl
  have hsum_flat : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)) (f' f : CallParkedBorrow → Rat),
      (∀ w ∈ ws, ∀ p ∈ w.parkedIn, f' (trP p) = f p) →
      ((ws.map fun w => { w with parkedIn := w.parkedIn.map trP, hinTokens := (htrP_tok w).symm ▸ w.hinTokens }).flatMap fun w => w.parkedIn.map f').sum =
      (ws.flatMap fun w => w.parkedIn.map f).sum := by
    intro ws f' f hf; congr 1
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_map, Function.comp_def]
      congr 1
      · exact List.map_congr_left fun p hp => hf w (.head _) p hp
      · exact ih fun w' hw' => hf w' (.tail _ hw')
  have hzero_flat : ∀ f : CallParkedBorrow → Rat,
      (∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, f (trP p) = 0) →
      ((bag.spliceEntries aid idx replLen).wands.flatMap fun w => w.parkedIn.map f).sum = 0 := by
    intro f hf
    have hz : ((bag.spliceEntries aid idx replLen).wands.flatMap fun w => w.parkedIn.map f).sum =
        (bag.wands.flatMap fun w => w.parkedIn.map (fun _ => (0 : Rat))).sum := hsum_flat bag.wands f (fun _ => 0) hf
    rw [hz]; induction bag.wands with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, List.sum_append, ih, Rat.add_zero]
      induction w.parkedIn with | nil => rfl | cons _ _ ihp => simp [ihp]
  by_cases hbid : bid = aid
  · subst bid; simp only [↓reduceIte]
    by_cases hj1 : j < idx
    · simp only [hj1, ↓reduceIte]
      unfold CallShrWandsBag.parkedActiveFracAt
      exact hsum_flat bag.wands _ _ fun w _ p _ => by
        dsimp only [trP]
        by_cases hnc : p.isCancelled = false <;> by_cases hpa : p.aid = aid
        · by_cases hlt : idx < p.idx
          · have h1 : ¬ p.idx + replLen - 1 = j := by omega
            have h2 : ¬ p.idx = j := by omega
            simp [hnc, hpa, hlt, h1, h2]
          · simp [hnc, hpa, hlt]
        · simp [hnc, hpa]
        · simp [hnc]
        · simp [hnc]
    · simp only [hj1, ↓reduceIte]
      by_cases hj2 : j < idx + replLen
      · simp only [hj2, ↓reduceIte]; unfold CallShrWandsBag.parkedActiveFracAt
        exact hzero_flat _ fun w hw p hp => by
          dsimp only [trP]
          by_cases hnc : p.isCancelled = false <;> by_cases hpa : p.aid = aid
          · have hne := hno_at_idx w hw p hp hnc hpa
            by_cases hlt : idx < p.idx
            · have h1 : ¬ p.idx + replLen - 1 = j := by omega
              simp [hnc, hpa, hlt, h1]
            · have h1 : ¬ p.idx = j := by omega
              simp [hnc, hpa, hlt, h1]
          · simp [hnc, hpa]
          · simp [hnc]
          · simp [hnc]
      · simp only [hj2, ↓reduceIte]
        unfold CallShrWandsBag.parkedActiveFracAt
        exact hsum_flat bag.wands _ _ fun w hw p hp => by
          dsimp only [trP]
          by_cases hnc : p.isCancelled = false <;> by_cases hpa : p.aid = aid
          · have hne := hno_at_idx w hw p hp hnc hpa
            by_cases hlt : idx < p.idx
            · have hiff : (p.idx + replLen - 1 == j) = (p.idx == j + 1 - replLen) := by
                apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
              simp [hnc, hpa, hlt, hiff]
            · have h1 : ¬ p.idx = j := by omega
              have h2 : ¬ p.idx = j + 1 - replLen := by omega
              simp [hnc, hpa, hlt, h1, h2]
          · simp [hnc, hpa]
          · simp [hnc]
          · simp [hnc]
  · simp only [hbid, ↓reduceIte]
    unfold CallShrWandsBag.parkedActiveFracAt
    exact hsum_flat bag.wands _ _ fun w _ p _ => by
      dsimp only [trP]
      by_cases hpa : p.aid = bid
      · have hne : p.aid ≠ aid := hpa ▸ hbid
        simp [beq_false_of_ne hne]
      · split; { simp [hpa] }; rfl

private theorem sp_wandListWf_map_splice {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    (aid : AbsId) (idx replLen : Nat)
    (hshr_abs : ∀ aid₀ ℓ sn,
      (∃ A ∈ Ω.abs, A.id = aid₀ ∧ AbsProjEntry.loanShr ℓ sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = aid₀ ∧ AbsProjEntry.loanShr ℓ sn ∈ A'.entries) :
    ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
      CallShrWandsBag.WandListWf Ω ws relays →
      CallShrWandsBag.WandListWf Ω' (ws.map fun w =>
        { w with
          parkedIn := w.parkedIn.map fun p =>
            if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then
              { p with idx := p.idx + replLen - 1 }
            else p
          hinTokens := by
            have hmap : (w.parkedIn.map fun p =>
                if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then
                  { p with idx := p.idx + replLen - 1 }
                else p).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
              rw [List.map_map]; apply List.map_congr_left; intro p _
              dsimp only [Function.comp_def]; split <;> rfl
            rw [hmap]; exact w.hinTokens }) relays
  | [], _ => trivial
  | w :: ws', hwf => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwf
    have hℓ_p : ∀ p : CallParkedBorrow,
        (if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then { p with idx := p.idx + replLen - 1 } else p).ℓ_in = p.ℓ_in := by
      intro p; split <;> rfl
    have hc_p : ∀ p : CallParkedBorrow,
        (if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then { p with idx := p.idx + replLen - 1 } else p).isCancelled = p.isCancelled := by
      intro p; split <;> rfl
    have ha_p : ∀ p : CallParkedBorrow,
        (if !p.isCancelled && (p.aid == aid) && (idx < p.idx) then { p with idx := p.idx + replLen - 1 } else p).aid = p.aid := by
      intro p; split <;> rfl
    refine ⟨h1, fun p hp w' hw' p' hp' => ?_, fun p hp => ?_, fun q hq hnc => ?_, fun q hq hc => ?_,
      h6, h7, fun p hp hnc => ?_, sp_wandListWf_map_splice aid idx replLen hshr_abs ws' h9⟩
    · rcases List.mem_map.mp hw' with ⟨w₀, hw₀, rfl⟩
      exact h2 p hp w₀ hw₀ p' hp'
    · refine ⟨fun q hq => ?_, fun u' hu' q' hq' => ?_⟩
      · rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
        rw [hℓ_p]; exact (h3 p hp).1 q₀ hq₀
      · rcases List.mem_map.mp hu' with ⟨w', hw', rfl⟩
        rcases List.mem_map.mp hq' with ⟨q₀, hq₀, rfl⟩
        rw [hℓ_p]; exact (h3 p hp).2 w' hw' q₀ hq₀
    · rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      rw [hc_p] at hnc; rw [ha_p]; exact h4 q₀ hq₀ hnc
    · rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      rw [hc_p] at hc; rw [hℓ_p]; dsimp only
      have h5₀ := h5 q₀ hq₀ hc
      refine ⟨h5₀.1.imp (fun ⟨A, hA, hid, sn, hsn⟩ =>
          let ⟨A', hA', hid', hsn'⟩ := hshr_abs w.ownerAid q₀.ℓ_in sn ⟨A, hA, hid, hsn⟩
          ⟨A', hA', hid', sn, hsn'⟩) id,
        fun u' hu' pr hpr hnc he => ?_⟩
      rcases List.mem_map.mp hu' with ⟨w', hw', rfl⟩
      exact h5₀.2 w' hw' pr hpr hnc he
    · dsimp only
      rcases h8 p hp hnc with ⟨A, hA, hid, sn, hsn⟩ | hrel
      · obtain ⟨A', hA', hid', hsn'⟩ := hshr_abs w.ownerAid p.1 sn ⟨A, hA, hid, hsn⟩
        exact Or.inl ⟨A', hA', hid', sn, hsn'⟩
      · exact Or.inr hrel

theorem CallShrWandsBag.spliceEntries_fAbsFreeCoherent
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (he_nb : ∀ ℓ ty, e ≠ .borrowShr ℓ ty)
    (he_nls : ∀ ℓ sn, e ≠ .loanShr ℓ sn)
    (hrepl_nb : ∀ x ∈ repl, ∀ ℓ ty, x ≠ .borrowShr ℓ ty)
    (hallLoans_sub : ∀ ℓ ∈ (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)).allLoans, ℓ ∈ Ω.allLoans)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
    let fs_free' := (F_abs_free A.id).take idx ++ List.replicate repl.length .none ++ (F_abs_free A.id).drop (idx + 1)
    let F_abs' := fun id => if id == A.id then fs' else F_abs id
    let F_abs_free' := fun id => if id == A.id then fs_free' else F_abs_free id
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' (bag.spliceEntries A.id idx repl.length) := by
  intro Ω' fs' fs_free' F_abs' F_abs_free'
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
  have hupd_eq : Ω'.abs = Ω.abs.map fun B => if B.id == A.id then A' else B := by
    dsimp only [Ω', SymState.updateAbsEntries]; refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = A.id
    · have hBA := sp_uniqueAbs_eq hA huniq hB hid; subst B
      simp only [beq_self_eq_true, ↓reduceIte]; rfl
    · simp [beq_false_of_ne hid]
  have hno_at_idx : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = A.id → p.idx ≠ idx := by
    intro w hw p hp hnc ha heq
    obtain ⟨B, hB, hBid, ty, hget⟩ := hf.1 w hw p hp hnc
    have hBA := sp_uniqueAbs_eq hA huniq hB (hBid.trans ha)
    subst B heq
    rw [hes, ← hlen, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
    dsimp only [List.singleton_append] at hget
    rw [List.getElem?_cons_zero] at hget
    cases hget; exact absurd rfl (he_nb p.ℓ_in ty)
  have hlenA1 : (F_abs A.id).length = A.entries.length := (hf.2.2.1 A hA_mem).2.1
  have hlenA2 : (F_abs_free A.id).length = A.entries.length := (hf.2.2.1 A hA_mem).2.2.1
  have hlen_e : A.entries.length = idx + 1 + suf.length := by rw [hes]; simp [hlen]; omega
  have hpark := bag.spliceEntries_parkedActiveFracAt A.id idx repl.length hno_at_idx
  refine ⟨?_, ⟨hf.2.1.1, fun r hr => ?_⟩, fun B hB' => ?_, ?_⟩
  · intro w' hw' p' hp' hnc'
    simp only [CallShrWandsBag.spliceEntries, List.mem_map] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
    have hnc : p.isCancelled = false := by revert hnc'; split <;> exact id
    obtain ⟨B, hB, hBid, ty, hget⟩ := hf.1 w hw p hp hnc
    have ha' : (if !p.isCancelled && (p.aid == A.id) && (idx < p.idx) then { p with idx := p.idx + repl.length - 1 } else p).aid = p.aid := by
      split <;> rfl
    have hl' : (if !p.isCancelled && (p.aid == A.id) && (idx < p.idx) then { p with idx := p.idx + repl.length - 1 } else p).ℓ_in = p.ℓ_in := by
      split <;> rfl
    by_cases hBa : B.id = A.id
    · have hBA := sp_uniqueAbs_eq hA huniq hB hBa; subst B
      refine ⟨A', by rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp⟩, hBid.trans ha'.symm, ty, ?_⟩
      have hne := hno_at_idx w hw p hp hnc hBid.symm
      dsimp only [A']; rw [hl']
      by_cases hlt : idx < p.idx
      · simp only [hnc, ← hBid, decide_eq_true hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen]
        rw [hes, List.append_assoc, List.getElem?_append_right (by omega), hlen] at hget
        dsimp only [List.singleton_append] at hget
        rw [show p.idx - idx = (p.idx - idx - 1) + 1 by omega, List.getElem?_cons_succ] at hget
        rw [List.getElem?_append_right (by omega)]
        simpa [show p.idx + repl.length - 1 - idx - repl.length = p.idx - idx - 1 by omega] using hget
      · simp only [hnc, ← hBid, decide_eq_false hlt, Bool.not_false, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hlt2 : p.idx < idx := by omega
        rw [List.append_assoc, List.getElem?_append_left (by omega)]
        rw [hes, List.append_assoc, List.getElem?_append_left (by omega)] at hget
        exact hget
    · have hpa : p.aid ≠ A.id := fun h => hBa (hBid.trans h)
      simp only [hnc, beq_false_of_ne hpa, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨B, by rw [hupd_eq]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBa]⟩, hBid, ty, hget⟩
  · obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
    exact ⟨fun hc => hno ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp (hallLoans_sub r.ℓ_root ((mem_allLoans_iff_containsLoan Ω' r.ℓ_root).mpr hc))),
      by simpa [CallShrWandsBag.spliceEntries_cancelledFracSym] using hsum⟩
  · rw [hupd_eq, List.mem_map] at hB'; rcases hB' with ⟨C, hC, rfl⟩
    by_cases hCa : C.id = A.id
    · have hCA := sp_uniqueAbs_eq hA huniq hC hCa; subst C
      simp only [F_abs', F_abs_free', show A'.id = A.id from rfl, beq_self_eq_true, ↓reduceIte]
      have hnp_old := (hf.2.2.1 A hA_mem).1
      have hidx_old := (hf.2.2.1 A hA_mem).2.2.2
      refine ⟨fun f hf_m => ?_,
        by dsimp only [A', fs']; simp [List.length_take, List.length_drop, hlenA1, hlen_e, hlen]; omega,
        by dsimp only [A', fs_free']; simp [List.length_take, List.length_drop, hlenA2, hlen_e, hlen]; omega,
        fun j e' hj => ?_⟩
      · dsimp only [fs'] at hf_m; rw [List.mem_append, List.mem_append] at hf_m
        rcases hf_m with (h1 | hm_rep) | h2
        · exact hnp_old f (List.mem_of_mem_take h1)
        · rw [List.eq_of_mem_replicate hm_rep]; simp
        · exact hnp_old f (List.mem_of_mem_drop h2)
      · by_cases hj1 : j < idx
        · have hjA : A.entries[j]? = some e' := by
            dsimp only [A'] at hj
            rw [List.append_assoc, List.getElem?_append_left (by omega)] at hj
            rw [hes, List.append_assoc, List.getElem?_append_left (by omega)]
            exact hj
          have hf1 : fs'[j]? = (F_abs A.id)[j]? := by
            dsimp only [fs']; rw [List.append_assoc, List.getElem?_append_left (by simp [hlenA1, hlen_e]; omega),
              List.getElem?_take_of_lt hj1]
          have hf2 : fs_free'[j]? = (F_abs_free A.id)[j]? := by
            dsimp only [fs_free']; rw [List.append_assoc, List.getElem?_append_left (by simp [hlenA2, hlen_e]; omega),
              List.getElem?_take_of_lt hj1]
          have h0 := hidx_old j e' hjA
          cases e' with
          | borrowShr ℓ_in _ =>
            rw [hpark A.id j]; simp only [hj1, ↓reduceIte, hf1, hf2]
            refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
            simp only [CallShrWandsBag.spliceEntries, List.mem_map] at hw'
            rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
            have hnc : p.isCancelled = false := by revert hnc'; split <;> exact id
            have hpa : p.aid = A.id := by revert hid'; split <;> exact id
            have hidx_p : p.idx = j := by
              revert hidx'; simp only [hnc, hpa, Bool.not_false, beq_self_eq_true, Bool.true_and]
              split
              · rename_i hdec; dsimp only; have := of_decide_eq_true hdec; intro h; exfalso; omega
              · exact id
            have hℓp : (if !p.isCancelled && (p.aid == A.id) && (idx < p.idx) then { p with idx := p.idx + repl.length - 1 } else p).ℓ_in = p.ℓ_in := by
              split <;> rfl
            rw [hℓp]; exact h0.1 w hw p hp hnc hpa hidx_p
          | _ => rw [hf2, hf1]; exact h0
        · by_cases hj2 : j < idx + repl.length
          · dsimp only [A'] at hj
            rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
              List.getElem?_append_left (by omega)] at hj
            have hmem := List.mem_of_getElem? hj
            have hlt_take1 : ((F_abs A.id).take idx).length = idx := List.length_take_of_le (by rw [hlenA1, hlen_e]; omega)
            have hlt_take2 : ((F_abs_free A.id).take idx).length = idx := List.length_take_of_le (by rw [hlenA2, hlen_e]; omega)
            have hf1 : fs'[j]? = (List.replicate repl.length AbsEntryFrac.none)[j - idx]? := by
              dsimp only [fs']; rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_take1,
                List.getElem?_append_left (by simp; omega)]
            have hf2 : fs_free'[j]? = (List.replicate repl.length AbsEntryFrac.none)[j - idx]? := by
              dsimp only [fs_free']; rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_take2,
                List.getElem?_append_left (by simp; omega)]
            cases e' with
            | borrowShr ℓ ty => exact absurd rfl (hrepl_nb _ hmem ℓ ty)
            | _ => rw [hf2, hf1]
          · have hj_ge : idx + repl.length ≤ j := by omega
            let j₀ := j + 1 - repl.length
            have hj₀_gt : idx < j₀ := by omega
            have hjA : A.entries[j₀]? = some e' := by
              dsimp only [A'] at hj
              rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
                List.getElem?_append_right (by omega)] at hj
              rw [hes, List.append_assoc, List.getElem?_append_right (by omega), hlen]
              dsimp only [List.singleton_append]
              rw [show j₀ - idx = (j₀ - idx - 1) + 1 by omega, List.getElem?_cons_succ]
              simpa [j₀, show j₀ - idx - 1 = j - idx - repl.length by omega] using hj
            have hlt_take1 : ((F_abs A.id).take idx).length = idx := List.length_take_of_le (by rw [hlenA1, hlen_e]; omega)
            have hlt_take2 : ((F_abs_free A.id).take idx).length = idx := List.length_take_of_le (by rw [hlenA2, hlen_e]; omega)
            have hf1 : fs'[j]? = (F_abs A.id)[j₀]? := by
              dsimp only [fs']; rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_take1,
                List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_drop]
              congr 1; omega
            have hf2 : fs_free'[j]? = (F_abs_free A.id)[j₀]? := by
              dsimp only [fs_free']; rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_take2,
                List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_drop]
              congr 1; omega
            have h0 := hidx_old j₀ e' hjA
            cases e' with
            | borrowShr ℓ_in _ =>
              rw [hpark A.id j]; simp only [show ¬ j < idx by omega, show ¬ j < idx + repl.length by omega, ↓reduceIte, hf1, hf2]
              change _ ∧ _
              refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, by simpa [j₀] using h0.2⟩
              simp only [CallShrWandsBag.spliceEntries, List.mem_map] at hw'
              rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              have hnc : p.isCancelled = false := by revert hnc'; split <;> exact id
              have hpa : p.aid = A.id := by revert hid'; split <;> exact id
              have hne_p : p.idx ≠ idx := hno_at_idx w hw p hp hnc hpa
              have hidx_p : p.idx = j₀ := by
                revert hidx'; simp only [hnc, hpa, Bool.not_false, beq_self_eq_true, Bool.true_and]
                split
                · rename_i hdec; dsimp only; have := of_decide_eq_true hdec; intro h; dsimp only [j₀]; omega
                · rename_i hdec; simp only [decide_eq_true_eq] at hdec; intro h; exfalso; omega
              have hℓp : (if !p.isCancelled && (p.aid == A.id) && (idx < p.idx) then { p with idx := p.idx + repl.length - 1 } else p).ℓ_in = p.ℓ_in := by
                split <;> rfl
              rw [hℓp]; exact h0.1 w hw p hp hnc hpa hidx_p
            | _ => rw [hf2, hf1]; exact h0
    · simp only [beq_false_of_ne hCa, Bool.false_eq_true, ↓reduceIte, F_abs', F_abs_free']
      obtain ⟨hnp_b, hl1_b, hl2_b, hloop⟩ := hf.2.2.1 C hC
      refine ⟨hnp_b, hl1_b, hl2_b, fun j e' hj => ?_⟩
      have h0 := hloop j e' hj
      cases e' with
      | borrowShr ℓ_in _ =>
        rw [hpark C.id j]; simp only [hCa, ↓reduceIte]
        refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
        simp only [CallShrWandsBag.spliceEntries, List.mem_map] at hw'
        rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
        have hnc : p.isCancelled = false := by revert hnc'; split <;> exact id
        have hpa : p.aid = C.id := by revert hid'; split <;> exact id
        have hpa_ne : p.aid ≠ A.id := hpa ▸ hCa
        have htr : (if !p.isCancelled && (p.aid == A.id) && (idx < p.idx) then { p with idx := p.idx + repl.length - 1 } else p) = p := by
          simp [hnc, beq_false_of_ne hpa_ne]
        rw [htr] at hid' hidx' ⊢; exact h0.1 w hw p hp hnc hid' hidx'
      | _ => exact h0
  · refine sp_wandListWf_map_splice A.id idx repl.length (fun aid₀ ℓ sn ⟨B, hB, hid, hsn⟩ => ?_) bag.wands hf.2.2.2
    by_cases hBa : B.id = A.id
    · have hBA := sp_uniqueAbs_eq hA huniq hB hBa; subst B
      refine ⟨A', by rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp⟩, hid, ?_⟩
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      rcases hsn with (h1 | rfl) | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact absurd rfl (he_nls ℓ sn)
      · exact List.mem_append_right _ h2
    · exact ⟨B, by rw [hupd_eq]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBa]⟩, hid, hsn⟩

end SplitProjHelpers

section SplitProjMoreHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_abs_update_perm {Ω : SymState} {aid : AbsId} {A A' : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    (Ω.updateAbsEntries aid A'.entries).abs.Perm ((Ω.updateAbs aid (fun _ => { A with entries := A'.entries })).abs) := by
  rw [show (Ω.updateAbsEntries aid A'.entries).abs = (Ω.updateAbs aid (fun _ => { A with entries := A'.entries })).abs from by
    dsimp only [SymState.updateAbsEntries, SymState.updateAbs]; refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = aid
    · simp only [beq_iff_eq.mpr hid, ↓reduceIte]; rw [sp_uniqueAbs_eq hA huniq hB hid]
    · simp [beq_false_of_ne hid]]

theorem sp_fr_list_of_ctx {pre post : List SymVal} {C : SymValCtx} {ℓ_new : LLBC.Loan}
    (hpre : ∀ ℓ, ℓ ∈ loansInCtx (.tuple pre C post) → ℓ ≠ ℓ_new) :
    (∀ x ∈ pre, x.containsLoan ℓ_new = false) ∧ (∀ x ∈ post, x.containsLoan ℓ_new = false) ∧
    (∀ ℓ, ℓ ∈ loansInCtx C → ℓ ≠ ℓ_new) :=
  ⟨fun x hx => Bool.eq_false_iff.mpr fun hc => hpre ℓ_new (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨x, hx, (mem_loansInVal_iff ℓ_new x).mpr hc⟩) rfl,
   fun x hx => Bool.eq_false_iff.mpr fun hc => hpre ℓ_new (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨x, hx, (mem_loansInVal_iff ℓ_new x).mpr hc⟩)) rfl,
   fun ℓ hl => hpre ℓ (by simp [loansInCtx, collectInCtx, hl])⟩

end SplitProjMoreHelpers

section SplitProjSumsAndWriteHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_valShrResFracSum_congr_L_o (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (F : BorShrFracMap),
      (∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      valShrFracSum o₁ L₁ F ℓ_phys v = valShrFracSum o₂ L₂ F ℓ_phys v ∧
      valResFracSum o₁ L₁ F ℓ_phys v = valResFracSum o₂ L₂ F ℓ_phys v := by
  intro v F hL; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    have hc := (hL ℓ (by simp [SymVal.containsLoan])).1
    simp [valShrFracSum.eq_def, valResFracSum.eq_def, hc]
  | loanShr ℓ snap ih =>
    have hc := hL ℓ (by simp [SymVal.containsLoan])
    have ih' := ih F.atInner (fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h]))
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    rw [hc.2]; exact ⟨by split; { rfl }; exact ih'.1, by split; { rfl }; exact ih'.2⟩
  | box inner ih =>
    have ih' := ih F.atInner (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsLoan] using h))
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]
    exact ⟨ih'.1, ih'.2⟩
  | borrowMut ℓ inner ih =>
    have ih' := ih F.atInner (fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h]))
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]
    exact ⟨ih'.1, ih'.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hm : ∀ f ∈ fs, ∀ F', valShrFracSum o₁ L₁ F' ℓ_phys f = valShrFracSum o₂ L₂ F' ℓ_phys f ∧
        valResFracSum o₁ L₁ F' ℓ_phys f = valResFracSum o₂ L₂ F' ℓ_phys f := fun f hf F' =>
      ih f hf F' (fun ℓ' h => hL ℓ' (by
        simp only [SymVal.containsLoan]
        exact List.any_eq_true.mpr ⟨(⟨f, hf⟩ : { x // x ∈ fs }), List.mem_attach _ _, h⟩))
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]
    have hL1 : ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valShrFracSum o₁ L₁ F' ℓ_phys g = valShrFracSum o₂ L₂ F' ℓ_phys g) →
        valShrFracSumList o₁ L₁ F ℓ_phys k gs = valShrFracSumList o₂ L₂ F ℓ_phys k gs := fun k gs hg => by
      induction gs generalizing k with | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def] | cons g gs ihg =>
        rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hg g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hg z (.tail _ hz))]
    have hL2 : ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valResFracSum o₁ L₁ F' ℓ_phys g = valResFracSum o₂ L₂ F' ℓ_phys g) →
        valResFracSumList o₁ L₁ F ℓ_phys k gs = valResFracSumList o₂ L₂ F ℓ_phys k gs := fun k gs hg => by
      induction gs generalizing k with | nil => rw [valResFracSumList.eq_def, valResFracSumList.eq_def] | cons g gs ihg =>
        rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hg g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hg z (.tail _ hz))]
    exact ⟨hL1 0 fs fun g hg F' => (hm g hg F').1, hL2 0 fs fun g hg F' => (hm g hg F').2⟩
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]; exact ⟨rfl, rfl⟩

theorem sp_symBInnerSnap_shrFracSum_congr_L_o (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ s : SymBInnerSnap,
      (∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      s.shrFracSum o₁ L₁ ℓ_phys = s.shrFracSum o₂ L₂ ℓ_phys := by
  intro s hs; induction s using SymBInnerSnap.ind with
  | none => simp
  | shr v_in F_in sub _ _ _ ih =>
    have hv := (sp_valShrResFracSum_congr_L_o o₁ o₂ L₁ L₂ ℓ_phys v_in F_in
      (fun ℓ hl => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [hl]))).1
    have hsub := ih (fun ℓ hl => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [hl]))
    conv => lhs; rw [SymBInnerSnap.shrFracSum.eq_def]
    conv => rhs; rw [SymBInnerSnap.shrFracSum.eq_def]
    dsimp only; rw [hv, hsub]
  | fields ss ih =>
    have hm : ∀ s ∈ ss, s.shrFracSum o₁ L₁ ℓ_phys = s.shrFracSum o₂ L₂ ℓ_phys := fun s hsm =>
      ih s hsm fun ℓ hl => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; exact List.any_eq_true.mpr ⟨(⟨s, hsm⟩ : { x // x ∈ ss }), List.mem_attach _ _, hl⟩)
    conv => lhs; rw [SymBInnerSnap.shrFracSum.eq_def]
    conv => rhs; rw [SymBInnerSnap.shrFracSum.eq_def]
    dsimp only; clear hs ih; induction ss with
    | nil =>
      conv => lhs; rw [SymBInnerSnap.shrFracSumList.eq_def]
      conv => rhs; rw [SymBInnerSnap.shrFracSumList.eq_def]
    | cons x xs ixs =>
      conv => lhs; rw [SymBInnerSnap.shrFracSumList.eq_def]
      conv => rhs; rw [SymBInnerSnap.shrFracSumList.eq_def]
      dsimp only; rw [hm x (.head _), ixs (fun z hz => hm z (.tail _ hz))]

theorem sp_valFracSums_congr_L_o (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (F : BorShrFracMap),
      (∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) →
          L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      valShrFracSum o₁ L₁ F ℓ_phys v = valShrFracSum o₂ L₂ F ℓ_phys v ∧
      valResFracSum o₁ L₁ F ℓ_phys v = valResFracSum o₂ L₂ F ℓ_phys v ∧
      valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys v = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys v := by
  intro v F hL hsb
  refine ⟨(sp_valShrResFracSum_congr_L_o o₁ o₂ L₁ L₂ ℓ_phys v F hL).1,
    (sp_valShrResFracSum_congr_L_o o₁ o₂ L₁ L₂ ℓ_phys v F hL).2, ?_⟩
  induction v using SymVal.ind with
  | loanShr ℓ snap ih =>
    have hc := hL ℓ (by simp [SymVal.containsLoan])
    have ih' := ih (fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h]))
      (fun σ e h => hsb σ e (by simpa [SymVal.containsSymB] using h))
    conv => lhs; rw [valSymBShrFracSum.eq_def]
    conv => rhs; rw [valSymBShrFracSum.eq_def]
    dsimp only; rw [hc.2]; split; { rfl }; exact ih'
  | box _ ih =>
    conv => lhs; rw [valSymBShrFracSum.eq_def]
    conv => rhs; rw [valSymBShrFracSum.eq_def]
    exact ih (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsLoan] using h))
      (fun σ e h => hsb σ e (by simpa [SymVal.containsSymB] using h))
  | borrowMut _ _ ih =>
    conv => lhs; rw [valSymBShrFracSum.eq_def]
    conv => rhs; rw [valSymBShrFracSum.eq_def]
    exact ih (fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h]))
      (fun σ e h => hsb σ e (by simpa [SymVal.containsSymB] using h))
  | symB σ _ =>
    conv => lhs; rw [valSymBShrFracSum.eq_def]
    conv => rhs; rw [valSymBShrFracSum.eq_def]
    dsimp only
    cases hg : Γ_symB.get? σ with
    | none => rfl
    | some e =>
      dsimp only
      have hv := (sp_valShrResFracSum_congr_L_o o₁ o₂ L₁ L₂ ℓ_phys e.valSym e.fracMap
        (fun ℓ hl => hsb σ e (by simp [SymVal.containsSymB]) hg ℓ (Or.inl hl))).1
      have hi := sp_symBInnerSnap_shrFracSum_congr_L_o o₁ o₂ L₁ L₂ ℓ_phys e.inner
        (fun ℓ hl => hsb σ e (by simp [SymVal.containsSymB]) hg ℓ (Or.inr hl))
      rw [hv, hi]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hm : ∀ f ∈ fs, valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys f = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys f := fun f hf =>
      ih f hf
        (fun ℓ' h => hL ℓ' (by simp only [SymVal.containsLoan]; exact List.any_eq_true.mpr ⟨(⟨f, hf⟩ : { x // x ∈ fs }), List.mem_attach _ _, h⟩))
        (fun σ e h => hsb σ e (by simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨(⟨f, hf⟩ : { x // x ∈ fs }), List.mem_attach _ _, h⟩))
    conv => lhs; rw [valSymBShrFracSum.eq_def]
    conv => rhs; rw [valSymBShrFracSum.eq_def]
    dsimp only; clear hL hsb ih; induction fs with
    | nil =>
      conv => lhs; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; rw [valSymBShrFracSumList.eq_def]
    | cons g gs ihg =>
      conv => lhs; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; rw [valSymBShrFracSumList.eq_def]
      dsimp only; rw [hm g (.head _), ihg (fun z hz => hm z (.tail _ hz))]
  | _ =>
    conv => lhs; rw [valSymBShrFracSum.eq_def]
    conv => rhs; rw [valSymBShrFracSum.eq_def]

theorem sp_valFracSums_plug_eq (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (ℓ_new ℓ_phys : LLBC.Loan) (P_loan : LLBC.Loan → Prop) (P_sb : SymId → Prop)
    (hLo : ∀ ℓ, P_loan ℓ → ℓ ≠ ℓ_new → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ))
    (hsb : ∀ σ e, P_sb σ → Γ_symB.get? σ = some e →
      ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) →
        L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (w₁ w₂ : SymVal),
      C.insideLoanShr = false → (∀ ℓ ∈ loansInCtx C, ℓ ≠ ℓ_new) → (∀ ℓ ∈ loansInCtx C, P_loan ℓ) →
      (∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ) →
      (valShrFracSum o₁ L₁ (F.atCtx C) ℓ_phys w₁ = valShrFracSum o₂ L₂ (F.atCtx C) ℓ_phys w₂ ∧
       valResFracSum o₁ L₁ (F.atCtx C) ℓ_phys w₁ = valResFracSum o₂ L₂ (F.atCtx C) ℓ_phys w₂ ∧
       valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys w₁ = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys w₂) →
      valShrFracSum o₁ L₁ F ℓ_phys (C.plug w₁) = valShrFracSum o₂ L₂ F ℓ_phys (C.plug w₂) ∧
      valResFracSum o₁ L₁ F ℓ_phys (C.plug w₁) = valResFracSum o₂ L₂ F ℓ_phys (C.plug w₂) ∧
      valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys (C.plug w₁) = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys (C.plug w₂) := by
  have hlist_f : ∀ (g₁ g₂ : BorShrFracMap → SymVal → Rat) (L1 L2 : Nat → BorShrFracMap → List SymVal → Rat),
      (∀ k F, L1 k F [] = 0) → (∀ k F x xs, L1 k F (x :: xs) = g₁ (F.atIdx k) x + L1 (k + 1) F xs) →
      (∀ k F, L2 k F [] = 0) → (∀ k F x xs, L2 k F (x :: xs) = g₂ (F.atIdx k) x + L2 (k + 1) F xs) →
      ∀ (F : BorShrFracMap) (p q : List SymVal) (m₁ m₂ : SymVal), g₁ (F.atIdx p.length) m₁ = g₂ (F.atIdx p.length) m₂ →
      (∀ x ∈ p, ∀ Fx, g₁ Fx x = g₂ Fx x) → (∀ x ∈ q, ∀ Fx, g₁ Fx x = g₂ Fx x) → L1 0 F (p ++ m₁ :: q) = L2 0 F (p ++ m₂ :: q) := by
    intro g₁ g₂ L1 L2 hn1 hc1 hn2 hc2 F p q m₁ m₂ hm hp hq
    suffices h : ∀ k ps, k + ps.length = p.length → (∀ x ∈ ps, ∀ Fx, g₁ Fx x = g₂ Fx x) → L1 k F (ps ++ m₁ :: q) = L2 k F (ps ++ m₂ :: q) from h 0 p (Nat.zero_add p.length) hp
    intro k ps hk hps; induction ps generalizing k with
    | nil =>
      simp only [List.length_nil, Nat.add_zero] at hk; subst hk; simp only [List.nil_append, hc1, hc2, hm]; congr 1
      suffices hq_aux : ∀ (n : Nat) (qs : List SymVal), (∀ x ∈ qs, ∀ Fx, g₁ Fx x = g₂ Fx x) → L1 n F qs = L2 n F qs from
        hq_aux (p.length + 1) q hq
      intro n qs hqs; induction qs generalizing n with
      | nil => rw [hn1, hn2]
      | cons y ys ihy => rw [hc1, hc2, hqs y (.head _) (F.atIdx n), ihy (n + 1) (fun z hz => hqs z (.tail _ hz))]
    | cons x xs ihx => rw [List.cons_append, List.cons_append, hc1, hc2, hps x (.head _) (F.atIdx k), ihx (k + 1) (by simp at hk; omega) (fun z hz => hps z (.tail _ hz))]
  intro C; induction C with
  | hole => intro F w₁ w₂ _ _ _ _ hw; simpa [SymValCtx.plug, BorShrFracMap.atCtx_hole] using hw
  | loanShr _ _ _ => intro _ _ _ hns; simp [SymValCtx.insideLoanShr] at hns
  | box C ih =>
    intro F w₁ w₂ hns hfr hpl hpsb hw
    have ih' := ih F.atInner w₁ w₂ hns hfr hpl (fun σ hs => hpsb σ (by simpa [SymValCtx.plug, SymVal.containsSymB] using hs)) (by simpa [BorShrFracMap.atCtx_box] using hw)
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih'
  | borrowMut _ C ih =>
    intro F w₁ w₂ hns hfr hpl hpsb hw
    have ih' := ih F.atInner w₁ w₂ hns (fun ℓ h => hfr ℓ (List.mem_cons_of_mem _ h)) (fun ℓ h => hpl ℓ (List.mem_cons_of_mem _ h)) (fun σ hs => hpsb σ (by simpa [SymValCtx.plug, SymVal.containsSymB] using hs)) (by simpa [BorShrFracMap.atCtx_borrowMut] using hw)
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih'
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    intro F w₁ w₂ hns hfr hpl hpsb hw
    obtain ⟨hfr_pre, hfr_post, hfr_C⟩ := sp_fr_list_of_ctx (pre := pre) (post := post) (C := C) (by simpa [loansInCtx, collectInCtx] using hfr)
    have hpl_ctx : (∀ x ∈ pre, ∀ ℓ, x.containsLoan ℓ = true → P_loan ℓ) ∧ (∀ x ∈ post, ∀ ℓ, x.containsLoan ℓ = true → P_loan ℓ) ∧ (∀ ℓ ∈ loansInCtx C, P_loan ℓ) :=
      ⟨fun x hx ℓ hc => hpl ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨x, hx, (mem_loansInVal_iff ℓ x).mpr hc⟩),
       fun x hx ℓ hc => hpl ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨x, hx, (mem_loansInVal_iff ℓ x).mpr hc⟩)),
       fun ℓ hl => hpl ℓ (by simp [loansInCtx, collectInCtx, hl])⟩
    have hpsb' : (∀ x ∈ pre, ∀ σ, x.containsSymB σ = true → P_sb σ) ∧ (∀ x ∈ post, ∀ σ, x.containsSymB σ = true → P_sb σ) ∧ (∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ) :=
      ⟨fun x hx σ hs => hpsb σ (by simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨x, by simp [hx], hs⟩),
       fun x hx σ hs => hpsb σ (by simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨x, by simp [hx], hs⟩),
       fun σ hs => hpsb σ (by simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨C.plug (.bool false), by simp, hs⟩)⟩
    have ih' := ih (F.atIdx pre.length) w₁ w₂ hns hfr_C hpl_ctx.2.2 hpsb'.2.2
      (by simpa [BorShrFracMap.atCtx_tuple, BorShrFracMap.atCtx_variant, BorShrFracMap.atCtx_array, BorShrFracMap.atCtx_slice] using hw)
    have hl : ∀ (xs : List SymVal), (∀ x ∈ xs, x.containsLoan ℓ_new = false) → (∀ x ∈ xs, ∀ ℓ, x.containsLoan ℓ = true → P_loan ℓ) →
        (∀ x ∈ xs, ∀ σ, x.containsSymB σ = true → P_sb σ) → ∀ x ∈ xs, ∀ Fx,
        valShrFracSum o₁ L₁ Fx ℓ_phys x = valShrFracSum o₂ L₂ Fx ℓ_phys x ∧ valResFracSum o₁ L₁ Fx ℓ_phys x = valResFracSum o₂ L₂ Fx ℓ_phys x ∧
        valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys x = valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys x := fun xs hxs hpx hsb_x x hx Fx =>
      sp_valFracSums_congr_L_o o₁ o₂ L₁ L₂ Γ_symB ℓ_phys x Fx (fun ℓ hc => hLo ℓ (hpx x hx ℓ hc) (fun he => by subst he; rw [hxs x hx] at hc; cases hc)) (fun σ e hcb hg ℓ hc => hsb σ e (hsb_x x hx σ hcb) hg ℓ hc)
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def, valResFracSum.eq_def, valResFracSum.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    exact ⟨hlist_f (valShrFracSum o₁ L₁ · ℓ_phys) (valShrFracSum o₂ L₂ · ℓ_phys) (fun k F gs => valShrFracSumList o₁ L₁ F ℓ_phys k gs) (fun k F gs => valShrFracSumList o₂ L₂ F ℓ_phys k gs) (fun _ _ => by rw [valShrFracSumList.eq_def]) (fun _ _ _ _ => by rw [valShrFracSumList.eq_def])
        (fun _ _ => by rw [valShrFracSumList.eq_def]) (fun _ _ _ _ => by rw [valShrFracSumList.eq_def]) F pre post (C.plug w₁) (C.plug w₂) ih'.1 (fun x hx Fx => (hl pre hfr_pre hpl_ctx.1 hpsb'.1 x hx Fx).1) (fun x hx Fx => (hl post hfr_post hpl_ctx.2.1 hpsb'.2.1 x hx Fx).1),
      hlist_f (valResFracSum o₁ L₁ · ℓ_phys) (valResFracSum o₂ L₂ · ℓ_phys) (fun k F gs => valResFracSumList o₁ L₁ F ℓ_phys k gs) (fun k F gs => valResFracSumList o₂ L₂ F ℓ_phys k gs) (fun _ _ => by rw [valResFracSumList.eq_def]) (fun _ _ _ _ => by rw [valResFracSumList.eq_def])
        (fun _ _ => by rw [valResFracSumList.eq_def]) (fun _ _ _ _ => by rw [valResFracSumList.eq_def]) F pre post (C.plug w₁) (C.plug w₂) ih'.2.1 (fun x hx Fx => (hl pre hfr_pre hpl_ctx.1 hpsb'.1 x hx Fx).2.1) (fun x hx Fx => (hl post hfr_post hpl_ctx.2.1 hpsb'.2.1 x hx Fx).2.1),
      hlist_f (fun _ => valSymBShrFracSum o₁ Γ_symB L₁ ℓ_phys) (fun _ => valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys) (fun _ _ gs => valSymBShrFracSumList o₁ Γ_symB L₁ ℓ_phys gs) (fun _ _ gs => valSymBShrFracSumList o₂ Γ_symB L₂ ℓ_phys gs) (fun _ _ => by rw [valSymBShrFracSumList.eq_def]) (fun _ _ _ _ => by rw [valSymBShrFracSumList.eq_def])
        (fun _ _ => by rw [valSymBShrFracSumList.eq_def]) (fun _ _ _ _ => by rw [valSymBShrFracSumList.eq_def]) F pre post (C.plug w₁) (C.plug w₂) ih'.2.2 (fun x hx _ => (hl pre hfr_pre hpl_ctx.1 hpsb'.1 x hx F).2.2) (fun x hx _ => (hl post hfr_post hpl_ctx.2.1 hpsb'.2.1 x hx F).2.2)⟩

theorem sp_typedValShrFracSum_congr_L (krate : Crate) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (ℓ_new : LLBC.Loan) (hL : ∀ ℓ, ℓ ≠ ℓ_new → L₁ ℓ = L₂ ℓ) :
    ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy), v.containsLoan ℓ_new = false →
      typedValShrFracSum krate L₁ R F ℓ_phys v τ = typedValShrFracSum krate L₂ R F ℓ_phys v τ := by
  have hl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
      (∀ g ∈ gs, ∀ Fg τg, typedValShrFracSum krate L₁ R Fg ℓ_phys g τg = typedValShrFracSum krate L₂ R Fg ℓ_phys g τg) →
      typedValShrFracSumList krate L₁ R F ℓ_phys k gs τs = typedValShrFracSumList krate L₂ R F ℓ_phys k gs τs := by
    intro k gs τs F hg; induction gs generalizing k τs with
    | nil => cases τs <;> rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
    | cons g gs ihg => cases τs with
      | nil => rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
      | cons t ts => rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
                     rw [hg g (.head _) (F.atIdx k) t, ihg (k + 1) ts (fun z hz => hg z (.tail _ hz))]
  intro v F τ hv; induction v using SymVal.ind generalizing F τ with
  | borrowShr ℓ _ =>
    rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with | ref ρ _ k => cases k; { rfl }; dsimp only; simp [hL ℓ (fun he => by subst he; simp [SymVal.containsLoan] at hv)] | _ => rfl
  | box _ ih =>
    rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with | box innerTy => exact ih F.atInner innerTy (by simpa [SymVal.containsLoan] using hv) | _ => rfl
  | tuple fs ih =>
    have hm : ∀ f ∈ fs, f.containsLoan ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun ht => by
      rw [SymVal.containsLoan, List.any_eq_false] at hv; exact hv ⟨f, hf⟩ (List.mem_attach _ _) ht
    rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; cases ovsStripPatterns τ with
    | tuple τs => exact hl 0 fs τs F fun g hg Fg τg => ih g hg Fg τg (hm g hg)
    | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys => exact hl 0 fs fTys F fun g hg Fg τg => ih g hg Fg τg (hm g hg)
    | _ => rfl
  | variant tyId vid disc fs ih =>
    have hm : ∀ f ∈ fs, f.containsLoan ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun ht => by
      rw [SymVal.containsLoan, List.any_eq_false] at hv; exact hv ⟨f, hf⟩ (List.mem_attach _ _) ht
    rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; cases ovsStripPatterns τ with
    | adt _ rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with | none => rfl | some vTys => exact hl 0 fs vTys F fun g hg Fg τg => ih g hg Fg τg (hm g hg) }; rfl
    | _ => rfl
  | array _ fs ih =>
    have hm : ∀ f ∈ fs, f.containsLoan ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun ht => by
      rw [SymVal.containsLoan, List.any_eq_false] at hv; exact hv ⟨f, hf⟩ (List.mem_attach _ _) ht
    rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; cases ovsStripPatterns τ with
    | array et' _ => exact hl 0 fs _ F fun g hg Fg τg => ih g hg Fg τg (hm g hg)
    | _ => rfl
  | slice _ fs ih =>
    have hm : ∀ f ∈ fs, f.containsLoan ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun ht => by
      rw [SymVal.containsLoan, List.any_eq_false] at hv; exact hv ⟨f, hf⟩ (List.mem_attach _ _) ht
    rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; cases ovsStripPatterns τ with
    | slice et' => exact hl 0 fs _ F fun g hg Fg τg => ih g hg Fg τg (hm g hg)
    | array et' _ => exact hl 0 fs _ F fun g hg Fg τg => ih g hg Fg τg (hm g hg)
    | _ => rfl
  | _ => rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]

theorem sp_symBInnerFracSumCore_congr_L (krate : Crate) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys ℓ_new : LLBC.Loan) (hL : ∀ ℓ, ℓ ≠ ℓ_new → L₁ ℓ = L₂ ℓ) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      snap.containsLoan ℓ_new = false →
      symBInnerFracSumCore krate L₁ R ℓ_phys snap v_sym τ =
        symBInnerFracSumCore krate L₂ R ℓ_phys snap v_sym τ := by
  intro snap v_sym τ hs
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none =>
    conv => lhs; rw [symBInnerFracSumCore.eq_def]
    conv => rhs; rw [symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hs
    conv => lhs; rw [symBInnerFracSumCore.eq_def]
    conv => rhs; rw [symBInnerFracSumCore.eq_def]
    dsimp only
    cases ovsStripPatterns τ with
    | ref _ innerTy kd =>
      cases kd with
      | Mut => rfl
      | Shared =>
        dsimp only
        rw [sp_typedValShrFracSum_congr_L krate L₁ L₂ R ℓ_phys ℓ_new hL v_in F_in innerTy hs.1,
          ih v_in innerTy hs.2]
    | _ => rfl
  | fields ss ih =>
    have hm : ∀ s ∈ ss, ∀ vs t, symBInnerFracSumCore krate L₁ R ℓ_phys s vs t =
        symBInnerFracSumCore krate L₂ R ℓ_phys s vs t := fun s hsm vs t =>
      ih s hsm vs t (Bool.eq_false_iff.mpr fun ht => by
        rw [SymBInnerSnap.containsLoan.eq_def, List.any_eq_false] at hs
        exact hs (⟨s, hsm⟩ : { x // x ∈ ss }) (List.mem_attach _ _) ht)
    have hl : ∀ ss' fs' τs', (∀ s ∈ ss', ∀ vs t, symBInnerFracSumCore krate L₁ R ℓ_phys s vs t =
          symBInnerFracSumCore krate L₂ R ℓ_phys s vs t) →
        symBInnerFracSumListCore krate L₁ R ℓ_phys ss' fs' τs' =
          symBInnerFracSumListCore krate L₂ R ℓ_phys ss' fs' τs' := fun ss' fs' τs' hmm => by
      induction ss' generalizing fs' τs' with
      | nil =>
        cases fs' <;> cases τs' <;>
          (conv => lhs; rw [symBInnerFracSumListCore.eq_def]) <;>
          (conv => rhs; rw [symBInnerFracSumListCore.eq_def])
      | cons s ss' ixs =>
        cases fs' with
        | nil =>
          (conv => lhs; rw [symBInnerFracSumListCore.eq_def])
          (conv => rhs; rw [symBInnerFracSumListCore.eq_def])
        | cons f fs' =>
          cases τs' with
          | nil =>
            (conv => lhs; rw [symBInnerFracSumListCore.eq_def])
            (conv => rhs; rw [symBInnerFracSumListCore.eq_def])
          | cons t τs' =>
            (conv => lhs; rw [symBInnerFracSumListCore.eq_def])
            (conv => rhs; rw [symBInnerFracSumListCore.eq_def])
            dsimp only
            rw [hmm s (.head _) f t, ixs fs' τs' fun z hz => hmm z (.tail _ hz)]
    conv => lhs; rw [symBInnerFracSumCore.eq_def]
    conv => rhs; rw [symBInnerFracSumCore.eq_def]
    dsimp only
    cases v_sym with
    | box inner =>
      cases ovsStripPatterns τ with
      | box innerTy =>
        cases ss with
        | nil => rfl
        | cons s ss' => cases ss' with | nil => exact hm s (.head _) inner innerTy | cons _ _ => rfl
      | _ => rfl
    | borrowMut _ inner =>
      cases ovsStripPatterns τ with
      | ref _ innerTy kd =>
        cases kd with
        | Shared => rfl
        | Mut =>
          cases ss with
          | nil => rfl
          | cons s ss' => cases ss' with | nil => exact hm s (.head _) inner innerTy | cons _ _ => rfl
      | _ => rfl
    | tuple fs =>
      cases ovsStripPatterns τ with
      | tuple τs => dsimp only; split; { exact hl ss fs τs hm }; rfl
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys => dsimp only; split; { exact hl ss fs fTys hm }; rfl
      | _ => rfl
    | variant tyId vid disc fs =>
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some vTys => dsimp only; split; { exact hl ss fs vTys hm }; rfl
        · rfl
      | _ => rfl
    | array _ es =>
      cases ovsStripPatterns τ with
      | array elemTy' _ => dsimp only; split; { exact hl ss es _ hm }; rfl
      | _ => rfl
    | slice _ es =>
      cases ovsStripPatterns τ with
      | slice elemTy' => dsimp only; split; { exact hl ss es _ hm }; rfl
      | array elemTy' _ => dsimp only; split; { exact hl ss es _ hm }; rfl
      | _ => rfl
    | _ => rfl

private theorem sp_count_shrLoansInVal_extract?_pos {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan} {snap : SymVal}
    (h : C.extract? v = some (.loanShr ℓ snap)) : 1 ≤ (shrLoansInVal v).count ℓ := by
  rw [SymValCtx.extract?_eq_some_iff] at h; subst h; rw [count_shrLoansInVal_plug]
  have h1 : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 + (shrLoansInVal snap).count ℓ := by
    simp [shrLoansInVal, collectInVal_loanShr]; omega
  omega

private theorem sp_sum_list_append_cons_ge {α : Type _} (f : α → Nat)
    (pre₁ pre₂ post₁ post₂ : List α) (m₁ m₂ : α)
    (heq : pre₁ ++ m₁ :: post₁ = pre₂ ++ m₂ :: post₂) (hlt : pre₁.length < pre₂.length) :
    f m₁ + f m₂ ≤ ((pre₂ ++ m₂ :: post₂).map f).sum := by
  have hget := congrArg (·[pre₁.length]?) heq
  simp only [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hget.symm)
  simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

private theorem sp_extract?_list_unique {ℓ : LLBC.Loan} {fs : List SymVal}
    (hc : (shrLoansInVal (.tuple fs)).count ℓ ≤ 1)
    {pre₁ pre₂ post₁ post₂ : List SymVal} {mid₁ mid₂ snap₁ snap₂ : SymVal} {C₁ C₂ : SymValCtx}
    (heq : pre₁ ++ mid₁ :: post₁ = pre₂ ++ mid₂ :: post₂) (hfs : fs = pre₁ ++ mid₁ :: post₁)
    (h1 : C₁.extract? mid₁ = some (.loanShr ℓ snap₁)) (h2 : C₂.extract? mid₂ = some (.loanShr ℓ snap₂)) :
    mid₁ = mid₂ ∧ (shrLoansInVal mid₁).count ℓ ≤ 1 := by
  subst hfs
  have hsum : ((pre₁ ++ mid₁ :: post₁).map fun f => (shrLoansInVal f).count ℓ).sum ≤ 1 := by
    simpa [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map] using hc
  have hm1 := sp_count_shrLoansInVal_extract?_pos h1; have hm2 := sp_count_shrLoansInVal_extract?_pos h2
  have hlen : pre₁.length = pre₂.length := by
    by_cases hlt : pre₁.length < pre₂.length
    · have := sp_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₁ pre₂ post₁ post₂ mid₁ mid₂ heq hlt; rw [← heq] at this; omega
    · by_cases hgt : pre₂.length < pre₁.length
      · have := sp_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₂ pre₁ post₂ post₁ mid₂ mid₁ heq.symm hgt; omega
      · omega
  obtain ⟨_, rfl, _⟩ := append_cons_inj_of_length_eq hlen heq
  exact ⟨rfl, by simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum; omega⟩

theorem sp_extract?_loanShr_unique_core {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v snap₁ snap₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 → C₁.extract? v = some (.loanShr ℓ snap₁) →
      C₂.extract? v = some (.loanShr ℓ snap₂) → snap₁ = snap₂
  | .hole, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h1; subst h1
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact h2.2
    | loanShr _ _ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      have hp := sp_count_shrLoansInVal_extract?_pos h2
      have hcnt : (shrLoansInVal (.loanShr ℓ snap₁)).count ℓ = 1 + (shrLoansInVal snap₁).count ℓ := by simp [shrLoansInVal, collectInVal_loanShr]; omega
      omega
    | _ => simp [SymValCtx.extract?] at h2
  | .box C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    cases C₂ with | box C₂' => exact sp_extract?_loanShr_unique_core C₁' C₂' _ snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_box] using hc) h1 h2 | _ => simp [SymValCtx.extract?] at h2
  | .borrowMut _ C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    (split at h1 <;> try cases h1)
    cases C₂ with
    | borrowMut _ C₂' =>
      simp only [SymValCtx.extract?] at h2
      (split at h2 <;> try cases h2)
      exact sp_extract?_loanShr_unique_core C₁' C₂' _ snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_borrowMut] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .loanShr ℓ₁ C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ snap
    (split at h1 <;> try cases h1)
    rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq
    have hp := sp_count_shrLoansInVal_extract?_pos h1
    have hcnt : (shrLoansInVal (.loanShr ℓ₁ snap)).count ℓ = (if ℓ₁ = ℓ then 1 else 0) + (shrLoansInVal snap).count ℓ := by
      have hplug := count_shrLoansInVal_plug (.loanShr ℓ₁ .hole) snap ℓ
      have hctx : (shrLoansInCtx (.loanShr ℓ₁ .hole)).count ℓ = if ℓ₁ = ℓ then 1 else 0 := by
        change ([ℓ₁]).count ℓ = _; simp only [List.count_cons, List.count_nil, beq_iff_eq]; split <;> omega
      rw [SymValCtx.plug, SymValCtx.plug_hole] at hplug; omega
    have hne : ℓ₁ ≠ ℓ := fun h0 => by subst h0; simp only [↓reduceIte] at hcnt; omega
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact absurd h2.1 hne
    | loanShr _ C₂' =>
      simp only [SymValCtx.extract?] at h2
      (split at h2 <;> try cases h2)
      exact sp_extract?_loanShr_unique_core C₁' C₂' snap snap₁ snap₂ (by omega) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .tuple pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1 <;> try contradiction
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | tuple _ C₂' _ =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := sp_extract?_list_unique hc heq rfl h1' h2'; subst hm; exact sp_extract?_loanShr_unique_core C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .variant _ _ _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    (split at h1 <;> try cases h1)
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | variant _ _ _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2
      (split at h2 <;> try cases h2)
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        rw [shrLoansInVal, collectInVal_tuple]; rw [shrLoansInVal, collectInVal_variant] at hc; exact hc
      obtain ⟨hm, hc'⟩ := sp_extract?_list_unique hc_tup heq rfl h1' h2'; subst hm; exact sp_extract?_loanShr_unique_core C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .array _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    (split at h1 <;> try cases h1)
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | array _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2
      (split at h2 <;> try cases h2)
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        rw [shrLoansInVal, collectInVal_tuple]; rw [shrLoansInVal, collectInVal_array] at hc; exact hc
      obtain ⟨hm, hc'⟩ := sp_extract?_list_unique hc_tup heq rfl h1' h2'; subst hm; exact sp_extract?_loanShr_unique_core C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .slice _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    (split at h1 <;> try cases h1)
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | slice _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2
      (split at h2 <;> try cases h2)
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        rw [shrLoansInVal, collectInVal_tuple]; rw [shrLoansInVal, collectInVal_slice] at hc; exact hc
      obtain ⟨hm, hc'⟩ := sp_extract?_list_unique hc_tup heq rfl h1' h2'; subst hm; exact sp_extract?_loanShr_unique_core C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2

private theorem sp_absHole_unique_snap {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {aid₁ aid₂ idx₁ idx₂ C₁ C₂ snap₁ snap₂}
    (hr₁ : (SymReadTarget.absHole aid₁ idx₁ C₁).read? Ω = some (.loanShr ℓ snap₁))
    (hr₂ : (SymReadTarget.absHole aid₂ idx₂ C₂).read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have h1 := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at h1; simp only [count_flatMap_eq_sum] at h1
  have habs_val : ∀ (e : AbsProjEntry) (v : SymVal), e.val? = some v → (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun e v hv => by
    cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
  have habs_idx : ∀ (es : List AbsProjEntry) (idx : Nat) (e : AbsProjEntry), es[idx]? = some e →
      (shrLoansInAbsEntry e).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := fun es idx e he => by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_getElem? he); rw [hsp, List.flatMap_append, List.flatMap_cons]; simp [List.count_append]; omega
  simp only [SymReadTarget.read?] at hr₁ hr₂
  cases hfa₁ : Ω.findAbs? aid₁ <;> simp only [hfa₁] at hr₁ <;> try contradiction
  rename_i A₁; cases he₁ : A₁.entries[idx₁]? <;> simp only [he₁] at hr₁ <;> try contradiction
  rename_i e₁; simp only [Option.bind_eq_some_iff] at hr₁; rcases hr₁ with ⟨v₁, hv₁, hr₁'⟩
  cases hfa₂ : Ω.findAbs? aid₂ <;> simp only [hfa₂] at hr₂ <;> try contradiction
  rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
  rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
  have he₁_pos := Nat.le_trans (sp_count_shrLoansInVal_extract?_pos hr₁') (habs_val e₁ v₁ hv₁)
  have he₂_pos := Nat.le_trans (sp_count_shrLoansInVal_extract?_pos hr₂') (habs_val e₂ v₂ hv₂)
  have hp₁ := Nat.le_trans he₁_pos (habs_idx A₁.entries idx₁ e₁ he₁)
  have hp₂ := Nat.le_trans he₂_pos (habs_idx A₂.entries idx₂ e₂ he₂)
  have habs_le : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ (Ω.abs.map fun A => (A.entries.flatMap shrLoansInAbsEntry).count ℓ).sum := by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁); rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  dsimp only [shrLoansInAbs] at h1
  by_cases haid : aid₁ = aid₂
  · subst haid; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
    have hc_abs : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ 1 := by omega
    by_cases hidx : idx₁ = idx₂
    · subst hidx; rw [he₁] at he₂; injection he₂ with heq; subst heq; rw [hv₁] at hv₂; injection hv₂ with hv; subst hv
      exact sp_extract?_loanShr_unique_core C₁ C₂ v₁ snap₁ snap₂ (Nat.le_trans (Nat.le_trans (habs_val e₁ v₁ hv₁) (habs_idx A₁.entries idx₁ e₁ he₁)) hc_abs) hr₁' hr₂'
    · have aux : ∀ (es : List AbsProjEntry) (i j : Nat) (x y : AbsProjEntry), i < j →
          es[i]? = some x → es[j]? = some y → (shrLoansInAbsEntry x).count ℓ + (shrLoansInAbsEntry y).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
        intro es i j x y hlt hxi hxj; induction es generalizing i j with | nil => simp at hxi | cons e es ih =>
          cases i with
          | zero => cases j with | zero => omega | succ j' =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hxi; subst hxi
            have := habs_idx es j' y hxj; simp only [List.flatMap_cons, List.count_append]; omega
          | succ i' => cases j with | zero => omega | succ j' =>
            have := ih i' j' (by omega) hxi hxj; simp only [List.flatMap_cons, List.count_append]; omega
      by_cases hlt : idx₁ < idx₂
      · have := aux A₁.entries idx₁ idx₂ e₁ e₂ hlt he₁ he₂; omega
      · have := aux A₁.entries idx₂ idx₁ e₂ e₁ (by omega) he₂ he₁; omega
  · obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
    have hmem₂ := List.mem_of_find?_eq_some hfa₂
    have hid₁ := (List.find?_eq_some_iff_append.mp hfa₁).1; have hid₂ := (List.find?_eq_some_iff_append.mp hfa₂).1
    have hneA : A₁ ≠ A₂ := fun heq => by subst heq; simp only [beq_iff_eq] at hid₁ hid₂; exact haid (hid₁.symm.trans hid₂)
    rw [hsp, List.mem_append, List.mem_cons] at hmem₂
    rcases hmem₂ with hp | heq | hq
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hp; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
    · exact absurd heq.symm hneA
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega

private theorem sp_findLoanShrInList?_isSome :
    ∀ (pre post : List SymVal) (mid : SymVal) (ℓ : LLBC.Loan),
      (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true
  | [], _, mid, ℓ, hm => by rw [findLoanShrInList?.eq_def]; cases h : findLoanShrInVal? ℓ mid <;> simp [h] at hm ⊢
  | x :: xs, post, mid, ℓ, hm => by
    rw [findLoanShrInList?.eq_def]; dsimp only; cases h : findLoanShrInVal? ℓ x <;> simp [h]
    have h2 := sp_findLoanShrInList?_isSome xs post mid ℓ hm
    cases hf : findLoanShrInList? ℓ (xs ++ mid :: post) <;> simp [hf] at h2 ⊢

private theorem sp_extract?_loanShr_findLoanShrInVal? :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ snap) → (findLoanShrInVal? ℓ v).isSome = true
  | .hole, v, ℓ, _, h => by simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h; rw [findLoanShrInVal?.eq_def]; simp
  | .box C, v, ℓ, _, h => by
    cases v with
    | box inner =>
      simp only [SymValCtx.extract?] at h
      rw [findLoanShrInVal?.eq_def]; dsimp only
      have ih := sp_extract?_loanShr_findLoanShrInVal? C inner h
      cases hf : findLoanShrInVal? ℓ inner <;> simp [hf] at ih ⊢
    | _ => simp [SymValCtx.extract?] at h
  | .borrowMut _ C, v, ℓ, _, h => by
    cases v with
    | borrowMut _ inner =>
      simp only [SymValCtx.extract?] at h; split at h <;> try contradiction
      rw [findLoanShrInVal?.eq_def]; dsimp only
      have ih := sp_extract?_loanShr_findLoanShrInVal? C inner h
      cases hf : findLoanShrInVal? ℓ inner <;> simp [hf] at ih ⊢
    | _ => simp [SymValCtx.extract?] at h
  | .loanShr _ C, v, ℓ, _, h => by
    cases v with
    | loanShr ℓ₀ inner =>
      simp only [SymValCtx.extract?] at h; split at h <;> try contradiction
      rw [findLoanShrInVal?.eq_def]; dsimp only
      by_cases hb : (ℓ₀ == ℓ) = true
      · simp [hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have ih := sp_extract?_loanShr_findLoanShrInVal? C inner h
        cases hf : findLoanShrInVal? ℓ inner <;> simp [hf] at ih ⊢
    | _ => simp [SymValCtx.extract?] at h
  | .tuple pre C post, v, ℓ, _, h => by
    cases v with
    | tuple fs =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
      rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]; dsimp only
      have h2 := sp_findLoanShrInList?_isSome pre post mid ℓ (sp_extract?_loanShr_findLoanShrInVal? C mid hm)
      cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
    | _ => simp [SymValCtx.extract?] at h
  | .variant _ _ _ pre C post, v, ℓ, _, h => by
    cases v with
    | variant _ _ _ fs =>
      simp only [SymValCtx.extract?] at h; split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
      rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]; dsimp only
      have h2 := sp_findLoanShrInList?_isSome pre post mid ℓ (sp_extract?_loanShr_findLoanShrInVal? C mid hm)
      cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
    | _ => simp [SymValCtx.extract?] at h
  | .array _ pre C post, v, ℓ, _, h => by
    cases v with
    | array _ fs =>
      simp only [SymValCtx.extract?] at h; split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
      rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]; dsimp only
      have h2 := sp_findLoanShrInList?_isSome pre post mid ℓ (sp_extract?_loanShr_findLoanShrInVal? C mid hm)
      cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
    | _ => simp [SymValCtx.extract?] at h
  | .slice _ pre C post, v, ℓ, _, h => by
    cases v with
    | slice _ fs =>
      simp only [SymValCtx.extract?] at h; split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
      rcases h with ⟨mid, rfl, hm⟩; rw [findLoanShrInVal?.eq_def]; dsimp only
      have h2 := sp_findLoanShrInList?_isSome pre post mid ℓ (sp_extract?_loanShr_findLoanShrInVal? C mid hm)
      cases hf : findLoanShrInList? ℓ (pre ++ mid :: post) <;> simp [hf] at h2 ⊢
    | _ => simp [SymValCtx.extract?] at h

theorem sp_findLoanShr?_abs_preserve {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hua₂ : Ω₂.AllUniqueAbs) (huniq₂ : Ω₂.UniqueLoanDefs)
    {ℓ : LLBC.Loan} {aid : AbsId} {idx : Nat} {C : SymValCtx} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some (.absHole aid idx C))
    (hex₂ : ∃ A₂ ∈ Ω₂.abs, ∃ (idx₂ : Nat) (C₂ : SymValCtx),
      (A₂.entries[idx₂]?.bind (fun (e : AbsProjEntry) => e.val?.bind C₂.extract?)) = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with | nil => simp at h | cons x xs ih =>
      simp only [List.findSome?_cons] at h; cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  have hfindAbs_self : ∀ {Ω : SymState}, Ω.AllUniqueAbs → ∀ {A : RegionAbs}, A ∈ Ω.abs → Ω.findAbs? A.id = some A := by
    intro Ω hua A hA
    have his : (Ω.findAbs? A.id).isSome = true := by dsimp only [SymState.findAbs?]; rw [List.find?_isSome]; exact ⟨A, hA, by simp⟩
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp his; exact hua.eq_of_findAbs? hB hA rfl ▸ hB
  obtain ⟨A₂, hA₂, idx₂, C₂, hread₂⟩ := hex₂; have hfa₂_self := hfindAbs_self hua₂ hA₂
  have hr_orig₂ : (SymReadTarget.absHole A₂.id idx₂ C₂).read? Ω₂ = some (.loanShr ℓ snap) := by
    simp only [SymReadTarget.read?, hfa₂_self]; cases h : A₂.entries[idx₂]? <;> simp_all
  dsimp only [findLoanShr?] at hf ⊢; simp only [hloc, hanon] at hf ⊢
  have hgetL : ∀ x, Ω₁.getLocal? x = Ω₂.getLocal? x := fun x => by simp [SymState.getLocal?, hloc]
  have hgetA : ∀ u, Ω₁.getAnon? u = Ω₂.getAnon? u := fun u => by simp [SymState.getAnon?, hanon]
  simp only [hgetL, hgetA] at hf
  split at hf
  · rename_i t₁ hL; obtain ⟨⟨x, _⟩, _, hfx⟩ := hmem_findSome hL
    cases hgx : Ω₂.getLocal? x <;> rw [hgx] at hfx <;> try contradiction
    rename_i s; cases s <;> dsimp only at hfx <;> try contradiction
    simp only [Option.map_eq_some_iff] at hfx; rcases hfx with ⟨_, _, rfl⟩; cases hf
  · split at hf
    · rename_i t₂ hAn; obtain ⟨⟨u, _⟩, _, hfu⟩ := hmem_findSome hAn
      cases hgu : Ω₂.getAnon? u <;> rw [hgu] at hfu <;> try contradiction
      simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨_, _, rfl⟩; cases hf
    · rename_i _ hL_n _ hAn_n; try rw [hL_n, hAn_n]
      split
      · rename_i t₃ hAb₂; obtain ⟨B', _, hB'_eq⟩ := hmem_findSome hAb₂
        have ht₃_hole : t₃.isHoleTarget = true := by
          cases hfa' : Ω₂.findAbs? B'.id with
          | none => simp [hfa'] at hB'_eq
          | some _ => simp only [hfa', Option.map_eq_some_iff] at hB'_eq; rcases hB'_eq with ⟨⟨_, _⟩, _, rfl⟩; rfl
        have hfin₂ : findLoanShr? Ω₂ ℓ = some t₃ := by dsimp only [findLoanShr?]; simp only [hL_n, hAn_n, hAb₂]
        obtain ⟨snap', hr'⟩ : ∃ snap', t₃.read? Ω₂ = some (.loanShr ℓ snap') := by
          rcases findLoanShr?_sound hfin₂ with ⟨_, s, hrs⟩ | ⟨_, _, heq⟩
          · exact ⟨s, hrs⟩
          · rw [heq] at ht₃_hole; cases ht₃_hole
        cases t₃ with
        | absHole aid' idx' C' => exact ⟨.absHole aid' idx' C', rfl, rfl, (sp_absHole_unique_snap huniq₂ hr' hr_orig₂) ▸ hr'⟩
        | symHole _ | staticLoan _ _ _ | global _ _ =>
          cases hfa' : Ω₂.findAbs? B'.id with
          | none => simp [hfa'] at hB'_eq
          | some _ => simp only [hfa', Option.map_eq_some_iff] at hB'_eq; rcases hB'_eq with ⟨⟨_, _⟩, _, hmk⟩; cases hmk
      · rename_i heq₃; exfalso
        have hnone_sub := List.findSome?_eq_none_iff.mp heq₃ A₂ hA₂; rw [hfa₂_self] at hnone_sub
        simp only [Option.map_eq_none_iff] at hnone_sub; clear hr_orig₂
        generalize A₂.entries = es at hnone_sub hread₂; generalize (0 : Nat) = k₀ at hnone_sub
        induction es generalizing k₀ idx₂ with
        | nil => cases idx₂ <;> simp at hread₂
        | cons e es ih =>
          cases idx₂ with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some, Option.bind_eq_some_iff] at hread₂; rcases hread₂ with ⟨v, hv, hex⟩
            have his := sp_extract?_loanShr_findLoanShrInVal? C₂ v hex; conv at hnone_sub => lhs; whnf
            rw [hv, Option.bind_some] at hnone_sub; cases hfv : findLoanShrInVal? ℓ v <;> simp [hfv] at his hnone_sub
          | succ j =>
            simp only [List.getElem?_cons_succ] at hread₂; conv at hnone_sub => lhs; whnf
            cases hv : e.val? with
            | none => rw [hv, Option.bind_none] at hnone_sub; exact ih (k₀ := k₀ + 1) (idx₂ := j) hread₂ hnone_sub
            | some v =>
              rw [hv, Option.bind_some] at hnone_sub
              cases hfv : findLoanShrInVal? ℓ v; { exact ih (k₀ := k₀ + 1) (idx₂ := j) hread₂ (by simpa [hfv] using hnone_sub) }; { simp [hfv] at hnone_sub }

theorem sp_findLoanShr?_hole_congr_gen {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some t) (ht : t.isHoleTarget = true)
    (hr : t.read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  cases t with
  | symHole h =>
    have hhole_congr : findLoanShr? Ω₂ ℓ = some (.symHole h) := by
      have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
          xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
        intro α β xs f y h0; induction xs with | nil => simp at h0 | cons x xs ih =>
          simp only [List.findSome?_cons] at h0; cases fx : f x with
          | some z => simp [fx] at h0; subst h0; exact ⟨x, .head _, fx⟩
          | none => simp [fx] at h0; obtain ⟨a, ha, hfa⟩ := ih h0; exact ⟨a, .tail _ ha, hfa⟩
      simp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hf ⊢
      split at hf
      · exact hf
      · split at hf
        · exact hf
        · exfalso; split at hf
          · simp only [Option.some.injEq] at hf; rename_i t3 h3
            obtain ⟨A, _, hfa'⟩ := hmem_findSome h3
            cases hfa'' : Ω₁.findAbs? A.id with
            | none => simp [hfa''] at hfa'
            | some _ => simp only [hfa'', Option.map_eq_some_iff] at hfa'; rcases hfa' with ⟨⟨_, _⟩, _, heq⟩; rw [← heq] at hf; cases hf
          · simp only [Option.map_eq_some_iff] at hf; rcases hf with ⟨_, _, hmk⟩; cases hmk
    refine ⟨.symHole h, hhole_congr, rfl, ?_⟩
    cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← han] using hr
  | absHole aid idx C => exact habs_shr ℓ aid idx C snap hf hr
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

theorem sp_evalSymVal_congr_loc_an_stat_abs {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (_hloc : Ω₁.locals = Ω₂.locals) (_hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hvals : Γ₁ = Γ₂)
    (hfind : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  subst hvals; intro v τ a hev
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₁ v τ a)
    (motive_2 := fun vs el as' _ => EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₁ vs el as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₁ vs τs tup)
    (fun b => .bool b) (fun uty n u hu => .uint uty n u hu) (fun ity n i hi => .sint ity n i hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym hg hty heq) (fun hg hty heq => .symB hg hty heq)
    (fun hg hty heq => .symSliceAsArray hg hty heq) (fun hg hty heq => .symBSliceAsArray hg hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr _ ih => let ⟨_, hf', ht', hr'⟩ := hfind _ _ _ hf ht hr; .borrowShrLocal hf' ht' hr' ih)
    (fun hf ht hr _ ih => let ⟨_, hf', ht', hr'⟩ := hfind _ _ _ hf ht hr; .borrowRes hf' ht' hr' ih)
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, ← hstat] using hs) hnot hget hty heq)
    (fun _ ih => .loanShr ih) (fun hty hlen _ ih => .array hty hlen ih) (fun hty _ ih => .slice hty ih)
    (fun hty _ ih => .arrayAsSlice hty ih) (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) hev

theorem sp_symBInnerCoherent_congr_loc_an_stat_abs {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hfind : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ Γ snap v_sym τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ Γ snap v_sym τ := by
  intro snap v_sym τ hc
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => rw [SymBInnerCoherent.eq_def]; trivial
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
    cases hst : ovsStripPatternsCore τ with
    | ref _ innerTy kd =>
      rw [hst] at hc
      cases kd with
      | Mut => trivial
      | Shared =>
        dsimp only at hc ⊢
        exact ⟨let ⟨a_in, hev⟩ := hc.1; ⟨a_in, sp_evalSymVal_congr_loc_an_stat_abs hloc hanon hstat rfl hfind hev⟩,
          ih v_in innerTy hc.2⟩
    | _ => trivial
  | fields ss ih =>
    have hl : ∀ ss' fs' τs', (∀ s ∈ ss', ∀ vs t, SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ Γ s vs t →
          SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ Γ s vs t) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₁ Γ ss' fs' τs' →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₂ Γ ss' fs' τs' := fun ss' fs' τs' hm hc' => by
      induction ss' generalizing fs' τs' with
      | nil => rw [SymBInnerCoherentList.eq_def]; cases fs' <;> cases τs' <;> trivial
      | cons s ss' ixs =>
        rw [SymBInnerCoherentList.eq_def] at hc' ⊢
        cases fs' with
        | nil => cases τs' <;> trivial
        | cons f fs' =>
          cases τs' with
          | nil => trivial
          | cons t τs' =>
            dsimp only at hc' ⊢
            exact ⟨hm s (.head _) f t hc'.1, ixs fs' τs' (fun z hz => hm z (.tail _ hz)) hc'.2⟩
    rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
    cases v_sym with
    | box inner =>
      cases hst : ovsStripPatternsCore τ with
      | box innerTy =>
        rw [hst] at hc
        cases ss with
        | nil => trivial
        | cons s ss' => cases ss' with | nil => exact ih s (.head _) inner innerTy hc | cons _ _ => trivial
      | _ => trivial
    | borrowMut _ inner =>
      cases hst : ovsStripPatternsCore τ with
      | ref _ innerTy kd =>
        rw [hst] at hc
        cases kd with
        | Shared => trivial
        | Mut =>
          cases ss with
          | nil => trivial
          | cons s ss' => cases ss' with | nil => exact ih s (.head _) inner innerTy hc | cons _ _ => trivial
      | _ => trivial
    | tuple fs =>
      cases hst : ovsStripPatternsCore τ with
      | tuple τs =>
        rw [hst] at hc; dsimp only at hc ⊢; split <;> rename_i hcond
        · simp only [hcond, ↓reduceIte] at hc; exact hl ss fs τs ih hc
        · trivial
      | adt id rs ts cs trs =>
        rw [hst] at hc; dsimp only at hc ⊢
        cases hfl : structFieldSymTys? krate id rs ts cs trs with
        | none => trivial
        | some fTys =>
          rw [hfl] at hc; dsimp only at hc ⊢; split <;> rename_i hcond
          · simp only [hcond, ↓reduceIte] at hc; exact hl ss fs fTys ih hc
          · trivial
      | _ => trivial
    | variant tyId vid disc fs =>
      cases hst : ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs =>
        rw [hst] at hc; dsimp only at hc ⊢
        split <;> rename_i hty
        · simp only [hty, ↓reduceIte] at hc
          cases hfl : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => trivial
          | some vTys =>
            rw [hfl] at hc; dsimp only at hc ⊢; split <;> rename_i hcond
            · simp only [hcond, ↓reduceIte] at hc; exact hl ss fs vTys ih hc
            · trivial
        · trivial
      | _ => trivial
    | array _ es =>
      cases hst : ovsStripPatternsCore τ with
      | array elemTy' _ =>
        rw [hst] at hc; dsimp only at hc ⊢; split <;> rename_i hcond
        · simp only [hcond, ↓reduceIte] at hc; exact hl ss es _ ih hc
        · trivial
      | _ => trivial
    | slice _ es =>
      cases hst : ovsStripPatternsCore τ with
      | slice elemTy' =>
        rw [hst] at hc; dsimp only at hc ⊢; split <;> rename_i hcond
        · simp only [hcond, ↓reduceIte] at hc; exact hl ss es _ ih hc
        · trivial
      | array elemTy' _ =>
        rw [hst] at hc; dsimp only at hc ⊢; split <;> rename_i hcond
        · simp only [hcond, ↓reduceIte] at hc; exact hl ss es _ ih hc
        · trivial
      | _ => trivial
    | _ => trivial

theorem sp_symBLeafCoherent_abs_upd
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env₁ env₂ : SymExecEnv ctx}
    (hsym_sub : ∀ s ∈ Ω₂.allSyms, s ∈ Ω₁.allSyms)
    (hsb_sub : ∀ σ_b, Ω₂.containsSymB σ_b → Ω₁.containsSymB σ_b)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hvals : env₁.vals = env₂.vals)
    (hsb : SymBLeafCoherent env ctx bridge Ω₁ Γ Γ_symB vals_symB env₁) :
    SymBLeafCoherent env ctx bridge Ω₂ Γ Γ_symB vals_symB env₂ :=
  ⟨fun s hs τ => (hsb.1 s (hsym_sub s hs) τ).trans (congrFun (congrFun (congrArg SymValEnv.sym hvals) s) τ),
   fun ℓ ty hst => (hsb.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat] using hst)).trans
     (congrFun (congrFun (congrArg SymValEnv.stat hvals) ℓ) ty),
   fun σ e hσ hg => hsb.2.2 σ e (hsb_sub σ hσ) hg⟩

theorem sp_anonMutPayloads_abs_upd
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals) (hio : env₁.innerOrigin = env₂.innerOrigin)
    (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₁ env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₂ env₂ anonApp? llbcAnon :=
  AnonMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig anonTy?
    (fun _ _ => rfl) (fun _ _ _ => .rfl)
    (fun _ _ _ hev => sp_evalSymVal_congr_loc_an_stat_abs hloc han hstat hvals
      (fun _ _ _ hf ht hr => sp_findLoanShr?_hole_congr_gen hloc han habs_shr hf ht hr) hev)
    (fun _ _ _ => by rw [← hvals])
    (fun _ _ _ _ hb => by rwa [← hvals] at hb)
    (fun _ _ _ _ => by rw [hio])
    han.symm anonApp? llbcAnon

end SplitProjSumsAndWriteHelpers

/-! ## Section 2: Shared Projector-Replacement `CharonStateInterpBody` Transport -/

section SplitProjTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_perm_updateAbs_cons {Ω : SymState} {aid : AbsId} {A A' : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    (Ω.updateAbs aid (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs aid).abs) := by
  dsimp only [SymState.updateAbs, SymState.removeAbs, SymState.findAbs?, SymState.UniqueAbsAt] at hA huniq ⊢
  generalize Ω.abs = xs at hA huniq; induction xs with | nil => simp at hA | cons B Bs ih =>
    simp only [List.find?_cons] at hA; simp only [List.countP_cons] at huniq
    simp only [List.map_cons, List.filter_cons]
    cases hb : B.id == aid
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hA huniq
      simp only [show (B.id != aid) = true by simp [bne, hb], ↓reduceIte]
      exact (List.Perm.cons B (ih hA huniq)).trans (List.Perm.swap A' B _)
    · simp only [hb, Option.some.injEq, ↓reduceIte] at hA huniq; subst hA
      simp only [show (B.id != aid) = false by simp [bne, hb], Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ X ∈ Bs, (X.id == aid) = false := fun X hX => by
        cases hc : X.id == aid
        · rfl
        · have hpos : 0 < Bs.countP (fun Y => Y.id == aid) := List.countP_pos_iff.mpr ⟨X, hX, hc⟩
          omega
      have hmap_Bs : Bs.map (fun A => if A.id == aid then A' else A) = Bs := by
        conv => rhs; rw [← List.map_id Bs]
        exact List.map_congr_left fun X hX => by simp [hall X hX]
      rw [hmap_Bs, List.filter_eq_self.mpr (fun X hX => by simp [bne, hall X hX])]

private theorem sp_resolvePlace_congr_loc_an {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) {bp : SymPlace} {hb : SymHole}
    (h : ResolvePlace Ω₁ bp hb) : ResolvePlace Ω₂ bp hb := by
  have hread : ∀ (h₀ : SymHole) (w : SymVal), h₀.read? Ω₁ = some w → h₀.read? Ω₂ = some w := fun h₀ w hr => by
    cases h₀ <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
  induction h with
  | loc hx => exact .loc (by simpa [SymState.getLocal?, ← hloc] using hx)
  | fieldTuple _ hr hf ih => exact .fieldTuple ih (hread _ _ hr) hf
  | fieldVariant _ hr hf ih => exact .fieldVariant ih (hread _ _ hr) hf
  | indexArray _ hr hi ih => exact .indexArray ih (hread _ _ hr) hi
  | indexSlice _ hr hi ih => exact .indexSlice ih (hread _ _ hr) hi
  | derefMut _ hr ih => exact .derefMut ih (hread _ _ hr)
  | derefBox _ hr ih => exact .derefBox ih (hread _ _ hr)
  | derefBoxPtr _ hr1 _ hr2 ih1 ih2 => exact .derefBoxPtr ih1 (hread _ _ hr1) ih2 (hread _ _ hr2)

theorem sp_boxDerefPtrCoherence_congr_loc_an (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω₁ Ω₂ : SymState} (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₂ := by
  have hall : Ω₂.allBoxDerefPtrPlaces = Ω₁.allBoxDerefPtrPlaces := by simp [SymState.allBoxDerefPtrPlaces, hloc, hanon]
  have hread_iff : ∀ (h : SymHole) w, h.read? Ω₂ = some w ↔ h.read? Ω₁ = some w := fun h w => by
    cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon]
  have hbdp_unfold : BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      ⌜Ω₁.boxDerefPtrsAlive⌝ ∗ BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ := by
    unfold BoxDerefPtrCoherence; iintro ⟨%halive, #Hlist⟩
    isplitr; { ipureintro; exact halive }
    isplitr; { ipureintro; exact halive }
    iexact Hlist
  iintro Hbdp; icases hbdp_unfold $$ Hbdp with ⟨%halive, Hbdp⟩
  iapply (BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty?
    (llbcLoc := llbcLoc) (llbcAnon := llbcAnon) (llbcLoc' := llbcLoc) (llbcAnon' := llbcAnon)
    (fun bp hm => by obtain ⟨hb, inner, hr, hrd⟩ := halive bp (hall ▸ hm); exact ⟨hb, inner, sp_resolvePlace_congr_loc_an hloc hanon hr, (hread_iff hb _).mpr hrd⟩)
    (fun bp hm => hall ▸ hm)
    (fun bp hb inner p_heap inner_v _ hres hread hll hraw =>
      ⟨inner, inner_v, sp_resolvePlace_congr_loc_an hloc hanon hres, (hread_iff hb _).mpr hread, hll,
       fun h_src it hs => hraw h_src it ((hread_iff h_src _).mp hs), fun _ _ _ => ⟨rfl, rfl⟩,
       fun u C hhb => by
         subst hhb; simp only [SymHole.read?] at hread
         cases hget : Ω₁.getAnon? u <;> simp [hget] at hread
         simp only [SymState.getAnon?, ← hanon]; exact Option.isSome_iff_exists.mpr ⟨_, hget⟩⟩))
  iexact Hbdp

theorem sp_updateAbsEntries_proj_body_transport_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hwf_step : StateWF krate sc.opaqueAdts sc.ext Ω → StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)))
    (he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, e ≠ .loanMut ℓ ty))
    (hrepl_none : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, x ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, x ≠ .loanMut ℓ ty))
    (hsym_repl : ∀ s, (∃ x ∈ repl, x.containsSym s = true) → e.containsSym s = true)
    (hsb_repl : ∀ σ, (∃ x ∈ repl, x.containsSymB σ = true) → e.containsSymB σ = true)
    (hiff_ent : InterpAbsEntry sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e ⊢@{IProp GF} InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl)
    (hpb_all : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p (pre ++ repl ++ suf) = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A.entries)
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : StateWF krate sc.opaqueAdts sc.ext Ω → ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd : StateWF krate sc.opaqueAdts sc.ext Ω →
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs')
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin :
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else wit.F_abs id
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  intro Ω'; unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBF, hfAbsF, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hwf' := hwf_step hwf; have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have he_n3 : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e ≠ .loanShr ℓ snap) := ⟨he_none.1, he_none.2.1, he_none.2.2.1⟩
  have hrepl_n3 : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, x ≠ .loanShr ℓ snap) :=
    fun x hx => ⟨(hrepl_none x hx).1, (hrepl_none x hx).2.1, (hrepl_none x hx).2.2.1⟩
  let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
  let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs' else wit.F_abs id
  let gs' := (wit.F_abs_free A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs_free A.id).drop (idx + 1)
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == A.id then gs' else wit.F_abs_free id
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  have hlen_A : A.entries.length = (wit.F_abs A.id).length := hF_len A hA_mem
  have hlen_pre_suf : pre.length + 1 + suf.length = (wit.F_abs A.id).length := by
    rw [← hlen_A, hes]; simp [List.length_append]; omega
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; unfold InterpAbsDag; isplitr; { ipureintro; exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
  ihave Hdag0 := hdag_repack $$ HdagL
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag0 with ⟨HA_dag, Hdag_close⟩
  ihave HA_dag' := hdag_upd hwf $$ %hlen_A HA_dag
  have hperm_upd := sp_abs_update_perm (A' := A') hA huniq
  have hsub_abs : ∀ B ∈ (Ω.updateAbs A.id (fun _ => A')).abs, (B ∈ Ω.abs ∧ B.id ≠ A.id) ∨ B = A' := fun B hB => by
    simp only [SymState.updateAbs, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
    by_cases hid : C.id = A.id
    · right; simp [hid]
    · left; simp [beq_false_of_ne hid, hC, hid]
  have hmem_A'_rev : ∀ {en}, en ∈ A'.entries → en ∉ repl → en ∈ A.entries := fun hm hnr => by
    dsimp only [A'] at hm; rw [List.mem_append, List.mem_append] at hm
    rcases hm with (h1 | hr) | h2; { exact hes ▸ by simp [h1] }; { exact absurd hr hnr }; exact hes ▸ by simp [h2]
  have hno_four_repl : ∀ {en}, en ∈ repl → (∀ ℓ ty, en ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, en ≠ .borrowMut ℓ v) ∧
      (∀ ℓ s, en ≠ .loanShr ℓ s) ∧ (∀ ℓ t, en ≠ .loanMut ℓ t) := fun hr => hrepl_none _ hr
  have hsub_A'_ent : ∀ {ℓ : LLBC.Loan}, ∀ en ∈ A'.entries, en.containsBorrowMut ℓ = true ∨ en.containsLoanMut ℓ = true ∨
      en.containsLoanShr ℓ = true ∨ en.containsBorrowShrRes ℓ = true → en ∈ A.entries := fun en hm hk => hmem_A'_rev hm fun hr => by
    cases en with
    | borrowShr ℓ' t' => exact (hno_four_repl hr).1 ℓ' t' rfl
    | borrowMut ℓ' v' => exact (hno_four_repl hr).2.1 ℓ' v' rfl
    | loanShr ℓ' s' => exact (hno_four_repl hr).2.2.1 ℓ' s' rfl
    | loanMut ℓ' t' => exact (hno_four_repl hr).2.2.2 ℓ' t' rfl
    | _ => rcases hk with h | h | h | h <;> simp [AbsProjEntry.containsBorrowMut, AbsProjEntry.containsLoanMut, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at h
  have hbm_A'_iff : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ A'.entries ↔ AbsProjEntry.borrowMut ℓ v ∈ A.entries := fun ℓ v => by
    dsimp only [A']; rw [hes]; constructor <;> intro hm <;> rw [List.mem_append, List.mem_append] at hm ⊢
    · rcases hm with (h1 | hr) | h2; { exact Or.inl (Or.inl h1) }; { exact absurd rfl ((hno_four_repl hr).2.1 ℓ v) }; exact Or.inr h2
    · rcases hm with (h1 | hm) | h2; { exact Or.inl (Or.inl h1) }; { exact absurd (List.mem_singleton.mp hm).symm (he_none.2.1 ℓ v) }; exact Or.inr h2
  have hlm_A'_iff : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ A'.entries ↔ AbsProjEntry.loanMut ℓ ty ∈ A.entries := fun ℓ ty => by
    dsimp only [A']; rw [hes]; constructor <;> intro hm <;> rw [List.mem_append, List.mem_append] at hm ⊢
    · rcases hm with (h1 | hr) | h2; { exact Or.inl (Or.inl h1) }; { exact absurd rfl ((hno_four_repl hr).2.2.2 ℓ ty) }; exact Or.inr h2
    · rcases hm with (h1 | hm) | h2; { exact Or.inl (Or.inl h1) }; { exact absurd (List.mem_singleton.mp hm).symm (he_none.2.2.2 ℓ ty) }; exact Or.inr h2
  have hsub_ls_A : ∀ ℓ s, AbsProjEntry.loanShr ℓ s ∈ A'.entries ↔ AbsProjEntry.loanShr ℓ s ∈ A.entries := fun ℓ s => by
    dsimp only [A']; rw [hes]; constructor <;> intro hm <;> rw [List.mem_append, List.mem_append] at hm ⊢
    · rcases hm with (h1 | hr) | h2; { exact Or.inl (Or.inl h1) }; { exact absurd rfl ((hno_four_repl hr).2.2.1 ℓ s) }; exact Or.inr h2
    · rcases hm with (h1 | hm) | h2; { exact Or.inl (Or.inl h1) }; { exact absurd (List.mem_singleton.mp hm).symm (he_none.2.2.1 ℓ s) }; exact Or.inr h2
  have hsub_bm : ∀ B ∈ (Ω.updateAbs A.id (fun _ => A')).abs, ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ B.entries →
      ∃ B0 ∈ Ω.abs, B0.id = B.id ∧ B0.canEnd = B.canEnd ∧ AbsProjEntry.borrowMut ℓ v ∈ B0.entries := fun B hB ℓ v hm => by
    rcases hsub_abs B hB with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, rfl, rfl, hm⟩; exact ⟨A, hA_mem, rfl, rfl, (hbm_A'_iff ℓ v).mp hm⟩
  have hhas_loan_sub : ∀ ℓ ty, hasLoanMutAt (Ω.updateAbs A.id (fun _ => A')) ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hl => by
    rcases hl with h1 | h2 | ⟨B, hB, e₀, he₀, hsub⟩; exact Or.inl h1; exact Or.inr (Or.inl h2)
    rcases hsub_abs B hB with ⟨hB0, _⟩ | rfl; exact Or.inr (Or.inr ⟨B, hB0, e₀, he₀, hsub⟩)
    exact Or.inr (Or.inr ⟨A, hA_mem, e₀, hmem_A'_rev he₀ fun hr => by rcases hsub with rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; { exact (hno_four_repl hr).2.2.2 _ _ rfl }; { exact (hno_four_repl hr).2.1 _ _ rfl }; exact (hno_four_repl hr).2.2.1 _ _ rfl, hsub⟩)
  have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs A.id (fun _ => A')) := fun B hB e₁ he₁ ℓ v he hv => by
    obtain ⟨B0, hB0, _, _, he0⟩ := hsub_bm B hB ℓ v (he ▸ he₁); obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d B0 hB0 (.borrowMut ℓ v) he0 ℓ v rfl hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas_loan_sub ℓ ty hty)⟩
    unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢; refine ⟨hcomp.1, fun C hC => ?_⟩
    rcases hsub_abs C hC with ⟨hC0, _⟩ | rfl; exact hcomp.2 C hC0
    intro e' he'; dsimp only [A'] at he'; rw [List.mem_append, List.mem_append] at he'
    rcases he' with (h1 | hr) | h2
    · exact hcomp.2 A hA_mem e' (hes ▸ by simp [h1])
    · cases e' with | loanMut ℓ' t' => exact absurd rfl ((hno_four_repl hr).2.2.2 ℓ' t') | borrowMut ℓ' v' => exact absurd rfl ((hno_four_repl hr).2.1 ℓ' v') | loanShr ℓ' s' => exact absurd rfl ((hno_four_repl hr).2.2.1 ℓ' s') | _ => rfl
    · exact hcomp.2 A hA_mem e' (hes ▸ by simp [h2])
  have hloans_sub : ∀ ℓ ∈ loansInAbs A', ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_loansInAbs_iff] at hℓ; rw [mem_allLoans_iff_containsLoan]; rcases List.any_eq_true.mp hℓ with ⟨x, hx, hc⟩
    exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨x, hmem_A'_rev hx fun hr => by cases x with | borrowShr ℓ' t' => exact (hno_four_repl hr).1 ℓ' t' rfl | loanMut ℓ' t' => exact (hno_four_repl hr).2.2.2 ℓ' t' rfl | borrowMut ℓ' v' => exact (hno_four_repl hr).2.1 ℓ' v' rfl | loanShr ℓ' s' => exact (hno_four_repl hr).2.2.1 ℓ' s' rfl | _ => simp [AbsProjEntry.containsLoan] at hc, hc⟩⟩))
  have hallLoans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢; rcases hℓ with h1 | h2 | h3 | ⟨B, hB, hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; { exact Or.inr (Or.inr (Or.inr ⟨B, hB0, hc⟩)) }; exact (mem_allLoans_iff_containsLoan Ω ℓ).mp (hloans_sub ℓ ((mem_loansInAbs_iff ℓ A').mpr hc))
  have hio_upd : ∀ ℓ ∈ (Ω.updateAbs A.id (fun _ => A')).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => by
    rw [hio_eq]; apply hused_sub; apply hio_d; exact hallLoans_sub ℓ ((mem_allLoans_iff_containsLoan Ω' ℓ).mpr (by
      rcases (mem_allLoans_iff_containsLoan _ ℓ).mp hℓ with h1 | h2 | h3 | ⟨B, hB, hc⟩; { exact Or.inl h1 }; { exact Or.inr (Or.inl h2) }; { exact Or.inr (Or.inr (Or.inl h3)) }; exact Or.inr (Or.inr (Or.inr ⟨B, hperm_upd.symm.subset hB, hc⟩))))
  have hupd_eq : Ω' = Ω.updateAbs A.id (fun _ => A') := by
    dsimp only [Ω', SymState.updateAbsEntries, SymState.updateAbs]; congr 1
    refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = A.id
    · have hBA := sp_uniqueAbs_eq hA huniq hB hid; subst B
      simp only [beq_self_eq_true, ↓reduceIte]; rfl
    · simp [beq_false_of_ne hid]
  have hdag_eq_f : (fun id => if id == A.id then fs' else wit.F_abs id) = F_abs' := rfl
  ihave Hdag' := Hdag_close $$ %A' %fs' %env' %⟨rfl, rfl, hcoh_proj hwf hcoh_d, hmut_upd, hloans_sub, hio_upd, hused_sub, hbacks_ne⟩ HA_dag'
  irevert Hdag'; rw [← hupd_eq, hdag_eq_f]; iintro Hdag'
  have hA'_mem : A' ∈ Ω'.abs := hperm_upd.symm.subset (List.mem_map.mpr ⟨A, hA_mem, by simp; cases A; rfl⟩)
  have hΓ_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBF.2.2 σ).1 fun s hs => by rw [hsymBF.1] at hs; cases hs
  have hiff_free : InterpAbsEntry sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt e ⊢@{IProp GF}
      InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt repl := by
    have hcongr_n3 : ∀ (Γ₁ Γ₂ : SymBValEnv), (∀ σ, Γ₁.get? σ = Γ₂.get? σ) → ∀ (x : AbsProjEntry),
        ((∀ ℓ t, x ≠ .borrowShr ℓ t) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧ (∀ ℓ s, x ≠ .loanShr ℓ s)) →
        (InterpAbsEntry sc.env wit.L wit.Γ Γ₁ wit.S γt x ⊢@{IProp GF}
         InterpAbsEntry sc.env wit.L wit.Γ Γ₂ wit.S γt x) := fun Γ₁ Γ₂ hΓ x hxn => by
      have hf_eq : ∀ Γ₀, InterpAbsEntryF sc.env wit.L wit.Γ Γ₀ wit.S γt x .none ⊣⊢
          ⌜(AbsEntryFrac.none : AbsEntryFrac) = .none⌝ ∗ InterpAbsEntry sc.env wit.L wit.Γ Γ₀ wit.S γt x := fun Γ₀ => by
        cases x with
        | borrowShr ℓ t => exact absurd rfl (hxn.1 ℓ t)
        | borrowMut ℓ v => exact absurd rfl (hxn.2.1 ℓ v)
        | loanShr ℓ s => exact absurd rfl (hxn.2.2 ℓ s)
        | _ => unfold InterpAbsEntryF; exact .rfl
      have hto : InterpAbsEntry sc.env wit.L wit.Γ Γ₁ wit.S γt x ⊢@{IProp GF}
          InterpAbsEntryF sc.env wit.L wit.Γ Γ₁ wit.S γt x .none := by
        iintro Hx; iapply (hf_eq Γ₁).2; isplitr; { ipureintro; rfl }; iexact Hx
      have hfr : InterpAbsEntryF sc.env wit.L wit.Γ Γ₂ wit.S γt x .none ⊢@{IProp GF}
          InterpAbsEntry sc.env wit.L wit.Γ Γ₂ wit.S γt x := by
        iintro HxF; icases (hf_eq Γ₂).1 $$ HxF with ⟨_, Hx₂⟩; iexact Hx₂
      exact hto.trans ((InterpAbsEntryF_congr_ctx sc.env γt .none (fun _ _ => rfl) (fun _ _ => rfl)
        (fun σ _ => hΓ σ) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)).1.trans hfr)
    have h1 := hcongr_n3 wit.Γ_symB_free wit.Γ_symB hΓ_free_eq e he_n3
    have h2 : InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl ⊢@{IProp GF}
        InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt repl := by
      unfold InterpAbsEntries
      exact BigSepL.bigSepL_mono fun {_} {x} hget =>
        hcongr_n3 wit.Γ_symB wit.Γ_symB_free (fun σ => (hΓ_free_eq σ).symm) x (hrepl_n3 x (List.mem_of_getElem? hget))
    exact h1.trans (hiff_ent.trans h2)
  have hmem_s_extract : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ⊢@{IProp GF}
      ⌜∀ B ∈ Ω.abs, ∀ p ∈ wit.shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries⌝ ∗
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
    unfold InterpAbsShrDagEager; iintro ⟨%⟨h1, h2, h3⟩, Hl⟩
    isplitr; { ipureintro; exact h2 }
    isplitr; { ipureintro; exact ⟨h1, h2, h3⟩ }
    iexact Hl
  icases hmem_s_extract $$ HshrDag with ⟨%hmem_s, HshrDag⟩
  icases (sp_interpAbsShrDagEager_focus_abs_update_F hA huniq) $$ HshrDag with ⟨HA_shr, Hshr_close⟩
  ihave HA'_shr := sp_ownAbsShrEntryEager_replace_none sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
    (wit.shrReqs A.id) A pre e repl suf (wit.F_abs_free A.id) hes he_n3 hrepl_n3 hiff_free $$ HA_shr
  irevert HA'_shr; rw [hlen]; iintro HA'_shr
  have hmem_shr : ∀ p ∈ wit.shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A'.entries := fun p hp => by
    obtain ⟨sn, hsn⟩ := hmem_s A hA_mem p hp; rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
    rcases hsn with (h1 | rfl) | h2; { exact ⟨sn, by dsimp only [A']; simp [h1]⟩ }; { exact absurd rfl (he_none.2.2.1 p.1 sn) }; exact ⟨sn, by dsimp only [A']; simp [h2]⟩
  have hshr_eq_f : (fun id => if id == A.id then gs' else wit.F_abs_free id) = F_abs_free' := rfl
  ihave HshrDag' := Hshr_close $$ %A' %gs' %⟨rfl, hmem_shr⟩ HA'_shr
  irevert HshrDag'; rw [← hupd_eq, hshr_eq_f]; iintro HshrDag'
  have hperm_lhs : Ω'.abs.Perm (A' :: (Ω.removeAbs A.id).abs) := hperm_upd.trans (sp_perm_updateAbs_cons hA huniq)
  have hp_orig := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate Ω' wit.Γ_symB L₀ wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L₀ ℓ_p => by
    unfold stateShrFracSumPhys; rw [show Ω'.locals = Ω.locals from rfl, show Ω'.anons = Ω.anons from rfl]; congr 1; congr 1
    rw [sp_rat_perm_sum_eq (hperm_lhs.map _), sp_rat_perm_sum_eq (hp_orig.map _), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; congr 1
    · have ha := sp_absEntries_replace_none_sums o wit.Γ_symB L₀ ℓ_p pre e repl suf (wit.F_abs A.id) hlen_pre_suf he_n3 hrepl_n3
      dsimp only [A', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte, ← hlen]; rw [ha.1, ha.2.1, ← hes, hpb_all L₀ ℓ_p]
    · refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
      have hne : (B.id == A.id) = false := by have h := (List.mem_filter.mp hB).2; simpa [bne] using h
      simp only [F_abs', hne, Bool.false_eq_true, ↓reduceIte]
  have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o Ω' L₀ wit.F_loc wit.F_anon F_abs' ℓ_p =
      stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun o L₀ ℓ_p => by
    unfold stateResOnlyFracSum; rw [show Ω'.locals = Ω.locals from rfl, show Ω'.anons = Ω.anons from rfl]; congr 1
    rw [sp_rat_perm_sum_eq (hperm_lhs.map _), sp_rat_perm_sum_eq (hp_orig.map _), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; congr 1
    · have ha := sp_absEntries_replace_none_sums o wit.Γ_symB L₀ ℓ_p pre e repl suf (wit.F_abs A.id) hlen_pre_suf he_n3 hrepl_n3
      dsimp only [A', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte, ← hlen]; rw [ha.2.2, ← hes]
    · refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
      have hne : (B.id == A.id) = false := by have h := (List.mem_filter.mp hB).2; simpa [bne] using h
      simp only [F_abs', hne, Bool.false_eq_true, ↓reduceIte]
  have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω' ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := fun ℓ_r => by
    constructor <;> rintro (h | h | ⟨B, hB, en, hen, hm⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact Or.inr (Or.inr ⟨B, hB0, en, hen, hm⟩)
      exact Or.inr (Or.inr ⟨A, hA_mem, en, hmem_A'_rev hen (fun hr => by
        cases en with
        | borrowShr ℓ' ty' => exact (hno_four_repl hr).1 ℓ' ty' rfl
        | borrowMut ℓ' v' => exact (hno_four_repl hr).2.1 ℓ' v' rfl
        | loanShr ℓ' s' => exact (hno_four_repl hr).2.2.1 ℓ' s' rfl
        | _ => exact hm), hm⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases hid : B.id = A.id
      · have hBA := sp_uniqueAbs_eq hA huniq hB hid; subst B
        rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hen; rcases hen with (h1 | he_en) | h2
        · exact Or.inr (Or.inr ⟨A', hA'_mem, en, by dsimp only [A']; simp [h1], hm⟩)
        · subst en; exfalso; cases e with | borrowShr ℓ' ty' => exact he_none.1 ℓ' ty' rfl | borrowMut ℓ' v' => exact he_none.2.1 ℓ' v' rfl | loanShr ℓ' s' => exact he_none.2.2.1 ℓ' s' rfl | _ => exact hm
        · exact Or.inr (Or.inr ⟨A', hA'_mem, en, by dsimp only [A']; simp [h2], hm⟩)
      · exact Or.inr (Or.inr ⟨B, hperm_upd.symm.subset (by simp only [SymState.updateAbs, List.mem_map]; exact ⟨B, hB, by simp [beq_false_of_ne hid]⟩), en, hen, hm⟩)
  have hsh_tr : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms := fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ => by
    refine ⟨⟨fun x v hx => (hl x v hx).imp id (hshr_iff ℓ_r).mpr, fun u v hu => (ha u v hu).imp id (hshr_iff ℓ_r).mpr, fun B hB => ?_, hcp.imp id (hshr_iff ℓ_r).mpr⟩,
      ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    · rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, hid_ne⟩ | rfl
      · simp only [F_abs', beq_false_of_ne hid_ne, Bool.false_eq_true, ↓reduceIte]; exact (hab B hB0).imp id (hshr_iff ℓ_r).mpr
      · rcases hab A hA_mem with h0 | hs0
        · left; have hsum_a := sp_absEntries_replace_none_sums wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p pre e repl suf (wit.F_abs A.id) hlen_pre_suf he_n3 hrepl_n3
          dsimp only [A', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte, ← hlen]; rw [hpb_all wit.L ℓ_p, hsum_a.2.1, ← hes]; exact h0
        · right; exact (hshr_iff ℓ_r).mpr hs0
    · rw [show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω' wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_v wit.complSyms =
        stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]
      exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr
  let bag' := wit.callShrBag.spliceEntries A.id idx repl.length
  have hbag_canc : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := by
    funext ℓ_r; exact wit.callShrBag.spliceEntries_cancelledFracSym A.id idx repl.length ℓ_r
  have hbagRet' : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true := fun w hw p hp => by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
  have hbagParked' : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true := fun w hw p hp => by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have hℓ_eq : (if !p₀.isCancelled && (p₀.aid == A.id) && (idx < p₀.idx) then { p₀ with idx := p₀.idx + repl.length - 1 } else p₀).ℓ_in = p₀.ℓ_in := by
      split <;> rfl
    rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
  have hbagSub' := wit.callShrSubpinsPinned
  have hsymBF' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' := hsymBF
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' :=
    CallShrWandsBag.spliceEntries_fAbsFreeCoherent hA huniq hes hlen he_none.1
      he_none.2.2.1 (fun x hx => (hrepl_none x hx).1) hallLoans_sub hfAbsF
  obtain ⟨ledger', hLed, hsn_led, hled_tr⟩ := os_localLedger_transport_full wit.ledger
    (fun e_l _ => ({ ℓ_root := e_l.ℓ_root, snap := e_l.snap, τ_snap := e_l.τ_snap, polyTy := e_l.polyTy, place := e_l.place, ℓ_phys := e_l.ℓ_phys, pin := e_l.pin, q_ret := e_l.q_ret, F_snap := e_l.F_snap, ownSnapRel := e_l.ownSnapRel, hosted := e_l.hosted, hL := e_l.hL, hS := e_l.hS, hsum := by rw [hsum_eq]; exact e_l.hsum, hshadow := hsh_tr e_l.ℓ_root e_l.ℓ_phys e_l.hshadow, unshareWand := e_l.unshareWand, ownSnapToFrac := e_l.ownSnapToFrac } :
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  have hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hqret e he
  have hlocSide' : wit.localShrSide.Covers ledger' (some bag'.addrPins) :=
    hlocSide.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_tr e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨absLedger', hAbsLed, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω') (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs') (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
    (fun _ ⟨B, hB, sn, hs⟩ => by rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA_mem, sn, (hsub_ls_A _ sn).mp hs⟩)
    (fun e_a _ => e_a.hL) (fun e_a _ => e_a.hS)
    (fun e_a _ _ => by
      obtain ⟨B, hB, hid, sn, hs⟩ := e_a.hosted
      by_cases hidA : B.id = A.id
      · have hBA := sp_uniqueAbs_eq hA huniq hB hidA; subst B
        exact ⟨A', hA'_mem, hid, sn, (hsub_ls_A _ sn).mpr hs⟩
      · exact ⟨B, hperm_upd.symm.subset (by simp only [SymState.updateAbs, List.mem_map]; exact ⟨B, hB, by simp [beq_false_of_ne hidA]⟩), hid, sn, hs⟩)
    (fun e_a _ B hB hid hc q hlk => by rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact e_a.hq_tot B hB0 hid hc q hlk; exact e_a.hq_tot A hA_mem hid hc q hlk)
    (fun e_a _ => by
      unfold stateShrFracSumSym
      rw [hsum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id e_a.ℓ_root, hbag_canc])
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some bag'.addrPins) :=
    ⟨fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e₀, he₀, ha, hr, hp_eq, hpin, _⟩ := habs_entries e' he'
      obtain ⟨s, hs, h1, h2, h3, h4⟩ := habsSide.1 (e₀.aid, e₀.ℓ_root, e₀.ℓ_phys, e₀.pin) (List.mem_map_of_mem he₀)
      exact ⟨s, hs, ha ▸ h1, hr ▸ h2, hp_eq ▸ h3, hpin ▸ h4⟩,
     habsSide.2⟩
  have hbm_sub : ∀ B ∈ Ω'.abs, ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ B.entries → ∃ B0 ∈ Ω.abs, B0.id = B.id ∧ B0.canEnd = B.canEnd ∧ AbsProjEntry.borrowMut ℓ v ∈ B0.entries := fun B hB ℓ v hm => hsub_bm B (hperm_upd.subset hB) ℓ v hm
  have hbm_abs_sub : ∀ B ∈ Ω'.abs, ∀ ℓ v, .borrowMut ℓ v ∈ B.entries → ∃ B0 ∈ Ω.abs, .borrowMut ℓ v ∈ B0.entries := fun B hB ℓ v hm =>
    let ⟨B0, hB0, _, _, he0⟩ := hbm_sub B hB ℓ v hm; ⟨B0, hB0, he0⟩
  have hls_abs_sub : ∀ B ∈ Ω'.abs, ∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → ∃ B0 ∈ Ω.abs, .loanShr ℓ sn ∈ B0.entries := fun B hB ℓ sn hm => by
    rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, hm⟩; exact ⟨A, hA_mem, (hsub_ls_A ℓ sn).mp hm⟩
  have hbs_abs_sub : ∀ B ∈ Ω'.abs, ∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries → ∃ B0 ∈ Ω.abs, .borrowShr ℓ ty ∈ B0.entries := fun B hB ℓ ty hm => by
    rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, hm⟩
    refine ⟨A, hA_mem, hmem_A'_rev hm fun hr => (hno_four_repl hr).1 ℓ ty rfl⟩
  have hsb_sub : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ hc => by
    rcases hc with h1 | h2 | ⟨B, hB, hb⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
      simp only [RegionAbs.containsSymB, List.any_eq_true] at hb; rcases hb with ⟨x, hx, hcx⟩
      dsimp only [A'] at hx; rw [List.mem_append, List.mem_append] at hx
      refine Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ?_⟩)
      rcases hx with (h1 | hr) | h2
      · exact ⟨x, hes ▸ List.mem_append_left _ (List.mem_append_left _ h1), hcx⟩
      · exact ⟨e, hes ▸ List.mem_append_left _ (List.mem_append_right _ (.head _)), hsb_repl σ ⟨x, hr, hcx⟩⟩
      · exact ⟨x, hes ▸ List.mem_append_right _ h2, hcx⟩
  have hsym_sub : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with h1 | h2 | ⟨B, hB, hb⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
      simp only [RegionAbs.containsSym, List.any_eq_true] at hb; rcases hb with ⟨x, hx, hcx⟩
      dsimp only [A'] at hx; rw [List.mem_append, List.mem_append] at hx
      refine Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ?_⟩)
      rcases hx with (h1 | hr) | h2
      · exact ⟨x, hes ▸ List.mem_append_left _ (List.mem_append_left _ h1), hcx⟩
      · exact ⟨e, hes ▸ List.mem_append_left _ (List.mem_append_right _ (.head _)), hsym_repl s ⟨x, hr, hcx⟩⟩
      · exact ⟨x, hes ▸ List.mem_append_right _ h2, hcx⟩
  have habs_shr : ∀ ℓ aid₀ idx₀ C₀ sn₀,
      findLoanShr? Ω ℓ = some (.absHole aid₀ idx₀ C₀) →
      (SymReadTarget.absHole aid₀ idx₀ C₀).read? Ω = some (.loanShr ℓ sn₀) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω' = some (.loanShr ℓ sn₀) := fun ℓ aid₀ idx₀ C₀ sn₀ hf0 hr0 => by
    refine sp_findLoanShr?_abs_preserve (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
    simp only [SymReadTarget.read?] at hr0
    cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
    rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr0 <;> try contradiction
    rename_i e₀; simp only [Option.bind_eq_some_iff] at hr0; rcases hr0 with ⟨v₀, hv₀, hex₀⟩
    have hA₀_mem := List.mem_of_find?_eq_some hfa
    by_cases hid : A₀.id = A.id
    · have hA_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀_mem hid; subst hA_eq
      have hne_idx : idx₀ ≠ idx := fun heq => by
        subst heq
        have he_eq : e₀ = e := by
          rw [hes, ← hlen, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hent
          dsimp only [List.singleton_append] at hent; rw [List.getElem?_cons_zero] at hent
          cases hent; rfl
        subst he_eq; cases e₀ with
        | borrowMut ℓ' v' => exact he_none.2.1 ℓ' v' rfl
        | loanShr ℓ' s' => exact he_none.2.2.1 ℓ' s' rfl
        | _ => simp [AbsProjEntry.val?] at hv₀
      by_cases hlt : idx₀ < idx
      · have he' : A'.entries[idx₀]? = some e₀ := by
          dsimp only [A']; rw [List.append_assoc, List.getElem?_append_left (hlen.symm ▸ hlt)]
          rw [hes, List.append_assoc, List.getElem?_append_left (hlen.symm ▸ hlt)] at hent; exact hent
        exact ⟨A', hA'_mem, idx₀, C₀, by simp [he', hv₀, hex₀]⟩
      · have hgt : idx < idx₀ := by omega
        have hidx_pr : (pre ++ repl).length ≤ idx₀ - 1 + repl.length := by simp [hlen]; omega
        have he_suf : suf[idx₀ - 1 - idx]? = some e₀ := by
          rw [hes, List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen] at hent
          dsimp only [List.singleton_append] at hent
          cases hd : idx₀ - idx with | zero => omega | succ d =>
            rw [hd] at hent; simp only [List.getElem?_cons_succ] at hent
            simpa [show idx₀ - 1 - idx = d by omega] using hent
        have he' : A'.entries[idx₀ - 1 + repl.length]? = some e₀ := by
          dsimp only [A']; rw [List.getElem?_append_right hidx_pr, List.length_append, hlen]
          simpa [show idx₀ - 1 + repl.length - (idx + repl.length) = idx₀ - 1 - idx by omega] using he_suf
        exact ⟨A', hA'_mem, idx₀ - 1 + repl.length, C₀, by simp [he', hv₀, hex₀]⟩
    · exact ⟨A₀, hperm_upd.symm.subset (by simp only [SymState.updateAbs, List.mem_map]; exact ⟨A₀, hA₀_mem, by simp [beq_false_of_ne hid]⟩), idx₀, C₀, by simp [hent, hv₀, hex₀]⟩
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env' wit.vals_symB wit.extShrLoans := by
    have hext_shr : ∀ ℓ aid₀ idx₀ C₀ snap,
        findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ = some (.absHole aid₀ idx₀ C₀) →
        (SymReadTarget.absHole aid₀ idx₀ C₀).read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) := fun ℓ aid₀ idx₀ C₀ snap hf hr => by
      have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω wit.extShrLoans ℓ (t := .absHole aid₀ idx₀ C₀) rfl).mp hf
      have hr1 : (SymReadTarget.absHole aid₀ idx₀ C₀).read? Ω = some (.loanShr ℓ snap) := by
        rwa [← SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans rfl]
      obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ aid₀ idx₀ C₀ snap hf1 hr1
      exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
        (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr'⟩
    have hfind_Ω : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap) :=
      fun _ _ _ hf ht hr => sp_findLoanShr?_hole_congr_gen (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl habs_shr hf ht hr
    have hfind_ext : ∀ ℓ t snap,
        findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ = some t → t.isHoleTarget = true →
        t.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) :=
      fun _ _ _ hf ht hr => sp_findLoanShr?_hole_congr_gen
        (Ω₁ := Ω.withGhostStaticLoans wit.extShrLoans) (Ω₂ := Ω'.withGhostStaticLoans wit.extShrLoans) rfl rfl hext_shr hf ht hr
    exact
      { staticSigValid := hcoh.staticSigValid
        staticLoansWf := hcoh.staticLoansWf
        symCoherent := fun σ τ hc => by
          have hc₀ : SymStateContainsEnvSymTy Ω σ τ := by
            rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ⟨ℓ, v, he_b, hv⟩ | ⟨ℓ, sn, he_b, hv⟩⟩
            · exact Or.inl ⟨x, v, hx, hv⟩
            · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
            · obtain ⟨B0, hB0, he0⟩ := hbm_abs_sub B hB ℓ v he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inl ⟨ℓ, v, he0, hv⟩⟩)
            · obtain ⟨B0, hB0, he0⟩ := hls_abs_sub B hB ℓ sn he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inr ⟨ℓ, sn, he0, hv⟩⟩)
          simpa only [← hvals'] using hcoh.symCoherent σ τ hc₀
        symBCoherent := fun σ τ hc => by
          have hc₀ : SymStateContainsEnvSymBTy Ω σ τ := by
            rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ⟨ℓ, v, he_b, hv⟩ | ⟨ℓ, sn, he_b, hv⟩⟩
            · exact Or.inl ⟨x, v, hx, hv⟩
            · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
            · obtain ⟨B0, hB0, he0⟩ := hbm_abs_sub B hB ℓ v he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inl ⟨ℓ, v, he0, hv⟩⟩)
            · obtain ⟨B0, hB0, he0⟩ := hls_abs_sub B hB ℓ sn he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inr ⟨ℓ, sn, he0, hv⟩⟩)
          rcases hcoh.symBCoherent σ τ hc₀ with
            ⟨e_b, a_l1, heq, hget, heq_orig, hv, hev⟩ |
            ⟨elemTy', len, e_b, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen_e, hcast, hev⟩
          · exact Or.inl ⟨e_b, a_l1, heq, hget, heq_orig, hvals'.symm ▸ hv,
              sp_evalSymVal_congr_loc_an_stat_abs (Ω₁ := Ω.withGhostStaticLoans wit.extShrLoans) (Ω₂ := Ω'.withGhostStaticLoans wit.extShrLoans) rfl rfl rfl rfl hfind_ext hev⟩
          · exact Or.inr ⟨elemTy', len, e_b, a_sl, a_arr, heq, rfl, heq_orig, hget, hvals'.symm ▸ hsl, hvals'.symm ▸ harr, hlen_e, hcast,
              sp_evalSymVal_congr_loc_an_stat_abs (Ω₁ := Ω.withGhostStaticLoans wit.extShrLoans) (Ω₂ := Ω'.withGhostStaticLoans wit.extShrLoans) rfl rfl rfl rfl hfind_ext hev⟩
        symBPlainSymCoherent := fun σ_b e_b σ τ₀ hc hg hmem => hcoh.symBPlainSymCoherent σ_b e_b σ τ₀ (hsb_sub σ_b hc) hg hmem
        symBInnerCoherent := fun σ_b e_b hc hg =>
          sp_symBInnerCoherent_congr_loc_an_stat_abs (Ω₁ := Ω.withGhostStaticLoans wit.extShrLoans) (Ω₂ := Ω'.withGhostStaticLoans wit.extShrLoans) rfl rfl rfl hfind_ext
            _ _ _ (hcoh.symBInnerCoherent σ_b e_b (hsb_sub σ_b hc) hg)
        pinCoherent := fun ℓ sn H a w u ⟨h_s, hr⟩ hp => by
          obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h_s, by cases h_s <;> exact hr⟩ hp
          exact ⟨τ_s, hres, a_l1, hrel, sp_evalSymVal_congr_loc_an_stat_abs (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl rfl hvals'.symm hfind_Ω hev⟩
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
          have hc₀ : (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ B ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ B.entries) ∨
                (∃ ℓ' v, .loanShr ℓ' v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
                (∃ ℓ' v, .borrowMut ℓ' v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
            rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, he_b | ⟨ℓ', v, he_b, hv⟩ | ⟨ℓ', v, he_b, hv⟩⟩
            · exact Or.inl ⟨x, v, hx, hv⟩
            · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
            · obtain ⟨B0, hB0, he0⟩ := hbs_abs_sub B hB ℓ ty_b he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inl he0⟩)
            · obtain ⟨B0, hB0, he0⟩ := hls_abs_sub B hB ℓ' v he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inr (Or.inl ⟨ℓ', v, he0, hv⟩)⟩)
            · obtain ⟨B0, hB0, he0⟩ := hbm_abs_sub B hB ℓ' v he_b; exact Or.inr (Or.inr ⟨B0, hB0, Or.inr (Or.inr ⟨ℓ', v, he0, hv⟩)⟩)
          rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc₀ heq hcar with
            ⟨t, sn, hf, ht, hr, a, hev⟩ | hsg | ⟨ty_s, a_st, hst, hns, hvs, heq_s, hcar_s⟩
          · obtain ⟨t', hf', ht', hr'⟩ := hfind_Ω ℓ t sn hf ht hr
            exact Or.inl ⟨t', sn, hf', ht', hr', a, sp_evalSymVal_congr_loc_an_stat_abs (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl rfl hvals'.symm hfind_Ω hev⟩
          · exact Or.inr (Or.inl hsg)
          · exact Or.inr (Or.inr ⟨ty_s, a_st, hst, hns, hvals'.symm ▸ hvs, heq_s, hcar_s⟩)
        resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
          obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc heq hcar
          obtain ⟨t', hf', ht', hr'⟩ := hfind_Ω ℓ t sn hf ht hr
          exact ⟨t', sn, hf', ht', hr', a, sp_evalSymVal_congr_loc_an_stat_abs (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl rfl hvals'.symm hfind_Ω hev⟩ }
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    os_extRootLoanMapInj_of_sub hinj (fun _ _ _ h => h)
      (fun ℓ_r hr => by rcases hr with h1 | h2 | h3 | ⟨he, hbm⟩; { exact Or.inl h1 }; { exact Or.inr (Or.inl h2) }; { exact Or.inr (Or.inr (Or.inl h3)) }; exact Or.inr (Or.inr (Or.inr ⟨he, by
        rcases hbm with h1 | h2 | ⟨B, hB, hm⟩; exact Or.inl h1; exact Or.inr (Or.inl h2)
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hm; rcases hm with ⟨en, hen, hcm⟩
        cases en with
        | borrowMut _ _ => obtain ⟨B0, hB0, _, _, he0⟩ := hbm_sub B hB _ _ hen; exact Or.inr (Or.inr ⟨B0, hB0, List.any_eq_true.mpr ⟨_, he0, hcm⟩⟩)
        | loanShr _ _ => obtain ⟨B0, hB0, he0⟩ := hls_abs_sub B hB _ _ hen; exact Or.inr (Or.inr ⟨B0, hB0, List.any_eq_true.mpr ⟨_, he0, hcm⟩⟩)
        | _ => simp [AbsProjEntry.containsBorrowMut] at hcm⟩)))
      (fun ℓ_r hns => by rcases hns with h1 | h2 | ⟨he, hbm⟩; { exact Or.inl h1 }; { exact Or.inr (Or.inl h2) }; exact Or.inr (Or.inr ⟨he, by
        rcases hbm with h1 | h2 | ⟨B, hB, hm⟩; exact Or.inl h1; exact Or.inr (Or.inl h2)
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hm; rcases hm with ⟨en, hen, hcm⟩
        cases en with
        | borrowMut _ _ => obtain ⟨B0, hB0, _, _, he0⟩ := hbm_sub B hB _ _ hen; exact Or.inr (Or.inr ⟨B0, hB0, List.any_eq_true.mpr ⟨_, he0, hcm⟩⟩)
        | loanShr _ _ => obtain ⟨B0, hB0, he0⟩ := hls_abs_sub B hB _ _ hen; exact Or.inr (Or.inr ⟨B0, hB0, List.any_eq_true.mpr ⟨_, he0, hcm⟩⟩)
        | _ => simp [AbsProjEntry.containsBorrowMut] at hcm⟩))
      (fun _ h => h) (fun _ ⟨B, hB, sn, hs⟩ => by rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA_mem, sn, (hsub_ls_A _ sn).mp hs⟩)
  have hwire_pre : CharonWireCoherent (Ω.updateAbs A.id (fun _ => A')) env'.innerOrigin wit.ectx := by
    rw [hio_eq]
    have hΩ_to_upd : ∀ B ∈ Ω.abs, ∃ B' ∈ (Ω.updateAbs A.id (fun _ => A')).abs, B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.parents = B.parents ∧ B'.regions = B.regions ∧ (∀ ℓ v, .borrowMut ℓ v ∈ B.entries → .borrowMut ℓ v ∈ B'.entries) ∧ (∀ ℓ t, .loanMut ℓ t ∈ B.entries → .loanMut ℓ t ∈ B'.entries) := fun B hB => by
      by_cases hid : B.id = A.id
      · have hBA := sp_uniqueAbs_eq hA huniq hB hid; subst B
        exact ⟨A', List.mem_map.mpr ⟨A, hA_mem, by simp⟩, rfl, rfl, rfl, rfl, fun ℓ v => (hbm_A'_iff ℓ v).mpr, fun ℓ t => (hlm_A'_iff ℓ t).mpr⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩
    have hupd_to_Ω : ∀ B' ∈ (Ω.updateAbs A.id (fun _ => A')).abs, ∃ B ∈ Ω.abs, B.id = B'.id ∧ B.canEnd = B'.canEnd ∧ B.parents = B'.parents ∧ B.regions = B'.regions ∧ (∀ ℓ v, .borrowMut ℓ v ∈ B'.entries → .borrowMut ℓ v ∈ B.entries) ∧ (∀ ℓ t, .loanMut ℓ t ∈ B'.entries → .loanMut ℓ t ∈ B.entries) := fun B' hB' => by
      rcases hsub_abs B' hB' with ⟨hB0, _⟩ | rfl; exact ⟨B', hB0, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩; exact ⟨A, hA_mem, rfl, rfl, rfl, rfl, fun ℓ v => (hbm_A'_iff ℓ v).mp, fun ℓ t => (hlm_A'_iff ℓ t).mp⟩
    refine ⟨fun C' hC' x hx => ?_, fun C' hC' o r τ hx => ?_, fun P' hP' o r τ hx => ?_, fun A₁' hA₁' ℓ₁ ty₁ hm1 A₂' hA₂' ℓ₂ ty₂ hm2 heq => ?_,
      fun A' hA' hc' ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne => ?_,
      fun Ao' hAo' ℓ ty_in hm htb r τ hr hcr hgb ⟨P₀', hP₀', hp0, hr0⟩ => ?_,
      fun P' hP' hc' ℓ v₀ ty₀ hm hpt htb r τ hr hcr hgb ⟨C₀', hC₀', hp0, hr0⟩ => ?_⟩
    · obtain ⟨C, hC, hid, _, hpar, _, _, _⟩ := hupd_to_Ω C' hC'; obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C hC x (hid ▸ hx); obtain ⟨P', hP', hidP, _, _, _, _, _⟩ := hΩ_to_upd P hP; exact ⟨P', hP', hidP.symm ▸ hpar ▸ hp1, hidP.symm ▸ hp2⟩
    · obtain ⟨C, hC, hidC, _, hparC, hregC, _, _⟩ := hupd_to_Ω C' hC'; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC o r τ (hidC ▸ hx); refine ⟨hregC ▸ hr1, hr2, ?_⟩
      rcases hdisj with ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, rest⟩ | ⟨M, hM, hm_par, hcanM⟩
      · obtain ⟨P', hP', hidP, _, _, _, hbm, _⟩ := hΩ_to_upd P hP; exact Or.inl ⟨P', hP', hidP.symm ▸ hparC ▸ hp1, ℓ₀, v₀, ty₀, hbm _ _ he_p, rest⟩
      · obtain ⟨M', hM', hidM, hcanM', _, _, _, _⟩ := hΩ_to_upd M hM; exact Or.inr ⟨M', hM', hidM.symm ▸ hparC ▸ hm_par, hcanM' ▸ hcanM⟩
    · obtain ⟨P, hP, hidP, _, hparP, hregP, _, _⟩ := hupd_to_Ω P' hP'; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP o r τ (hidP ▸ hx); refine ⟨hregP ▸ hr1, hr2, ?_⟩
      rcases hdisj with ⟨Al, hAl, hal, ℓ₀, ty_in, hm_al, rest⟩ | ⟨M, hM, hm_par, hcanM⟩
      · obtain ⟨Al', hAl', hidAl, _, _, _, _, hlm⟩ := hΩ_to_upd Al hAl; exact Or.inl ⟨Al', hAl', hidAl.symm ▸ hparP ▸ hal, ℓ₀, ty_in, hlm _ _ hm_al, rest⟩
      · obtain ⟨M', hM', hidM, hcanM', _, _, _, _⟩ := hΩ_to_upd M hM; exact Or.inr ⟨M', hM', hidM.symm ▸ hparP ▸ hm_par, hcanM' ▸ hcanM⟩
    · obtain ⟨A₁, hA₁, _, _, _, _, _, hlm1⟩ := hupd_to_Ω A₁' hA₁'; obtain ⟨A₂, hA₂, _, _, _, _, _, hlm2⟩ := hupd_to_Ω A₂' hA₂'
      exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ (hlm1 _ _ hm1) A₂ hA₂ ℓ₂ ty₂ (hlm2 _ _ hm2) heq
    · obtain ⟨A₀, hA₀, _, hcan0, _, _, hbm0, _⟩ := hupd_to_Ω A' hA'
      exact hwire.borrowMut_origin_inj A₀ hA₀ (hcan0 ▸ hc') ℓ₁ v₁ ty₁ (hbm0 _ _ hm1) hpt1 htb1 ℓ₂ v₂ ty₂ (hbm0 _ _ hm2) hpt2 htb2 hne
    · obtain ⟨Ao, hAo, hidAo, _, _, _, _, hlm⟩ := hupd_to_Ω Ao' hAo'; obtain ⟨P₀, hP₀, _, _, hpar0, hreg0, _, _⟩ := hupd_to_Ω P₀' hP₀'
      obtain ⟨Pt, hPt, hpt_par, hpt_reg, hout, huniq_t⟩ := hwire.innerOut_unsplit_complete_exact Ao hAo ℓ ty_in (hlm _ _ hm) htb r τ hr hcr hgb ⟨P₀, hP₀, hidAo ▸ hpar0 ▸ hp0, hreg0 ▸ hr0⟩
      obtain ⟨Pt', hPt', hidPt, _, hparPt, hregPt, _, _⟩ := hΩ_to_upd Pt hPt
      exact ⟨Pt', hPt', hidAo ▸ hparPt ▸ hpt_par, hregPt ▸ hpt_reg, hidPt ▸ hout, fun τ₀ h => huniq_t τ₀ (hidPt ▸ h)⟩
    · obtain ⟨P, hP, hidP, hcanP, _, _, hbm, _⟩ := hupd_to_Ω P' hP'; obtain ⟨C₀, hC₀, _, _, hpar0, hreg0, _, _⟩ := hupd_to_Ω C₀' hC₀'
      obtain ⟨Ct, hCt, hct_par, hct_reg, hin, huniq_t⟩ := hwire.innerIn_unreleased_complete_exact P hP (hcanP ▸ hc') ℓ v₀ ty₀ (hbm _ _ hm) hpt htb r τ hr hcr hgb ⟨C₀, hC₀, hidP ▸ hpar0 ▸ hp0, hreg0 ▸ hr0⟩
      obtain ⟨Ct', hCt', hidCt, _, hparCt, hregCt, _, _⟩ := hΩ_to_upd Ct hCt
      exact ⟨Ct', hCt', hidP ▸ hparCt ▸ hct_par, hregCt ▸ hct_reg, hidCt ▸ hin, fun τ₀ h => huniq_t τ₀ (hidCt ▸ h)⟩
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨hpin_all.1, hpin_all.2.1, fun B hB en hen ℓ hlr => ?_, fun σ e_b hc hg => ?_, hsn_led ▸ hpin_all.2.2.2.2⟩
    · rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact hpin_all.2.2.1 B hB0 en hen ℓ hlr; exact hpin_all.2.2.1 A hA_mem en (hsub_A'_ent en hen (Or.inr (Or.inr hlr))) ℓ hlr
    · apply hpin_all.2.2.2.1 σ e_b _ hg; exact hc.imp_left fun h => hsb_sub σ h
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' :=
    have hlm_sub : ∀ B ∈ Ω'.abs, ∀ ℓ' t', .loanMut ℓ' t' ∈ B.entries → ∃ B0 ∈ Ω.abs, .loanMut ℓ' t' ∈ B0.entries := fun B hB ℓ' t' hm => by
      rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, hm⟩; exact ⟨A, hA_mem, (hlm_A'_iff ℓ' t').mp hm⟩
    have hbm_sub' : ∀ B ∈ Ω'.abs, ∀ ℓ' v', .borrowMut ℓ' v' ∈ B.entries → ∃ B0 ∈ Ω.abs, .borrowMut ℓ' v' ∈ B0.entries := fun B hB ℓ' v' hm => by
      rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl; exact ⟨B, hB0, hm⟩; exact ⟨A, hA_mem, (hbm_A'_iff ℓ' v').mp hm⟩
    have hhas : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hl => by
      rcases hl with h1 | h2 | ⟨B, hB, en, hen, hsub⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact hhas_loan_sub ℓ ty (Or.inr (Or.inr ⟨B, hperm_upd.subset hB, en, hen, hsub⟩))
    ⟨fun ℓ e₁ e₂ len ⟨hact, ℓ_a, e_a, l_a, ha_a, hLa⟩ => huns.1 ℓ e₁ e₂ len ⟨hallLoans_sub ℓ hact, ℓ_a, e_a, l_a, hhas _ _ ha_a, hLa⟩,
     fun ℓ₀ e₀ len₀ hm₀ hU B hB => ⟨fun ℓ' ty' e_sl hm' hsl => let ⟨B0, hB0, he0⟩ := hlm_sub B hB ℓ' ty' hm'; (huns.2.1 ℓ₀ e₀ len₀ (hhas _ _ hm₀) hU B0 hB0).1 ℓ' ty' e_sl he0 hsl,
       fun ℓ' v' τ' e_sl hm' hpt hsl => let ⟨B0, hB0, he0⟩ := hbm_sub' B hB ℓ' v' hm'; (huns.2.1 ℓ₀ e₀ len₀ (hhas _ _ hm₀) hU B0 hB0).2 ℓ' v' τ' e_sl he0 hpt hsl⟩,
     fun ℓ e₀ len₀ n hm₀ => huns.2.2.1 ℓ e₀ len₀ n (hhas _ _ hm₀), fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hhas _ _ h1) (hhas _ _ h2)⟩
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' wit.Γ wit.Γ_symB wit.vals_symB env' :=
    sp_symBLeafCoherent_abs_upd hsym_sub hsb_sub rfl hvals'.symm hsbLeaf
  ihave HanonMut' := sp_anonMutPayloads_abs_upd wit.anonTy? wit.placePin (Ω₁ := Ω) (Ω₂ := Ω') wit.anonApp?
    rfl rfl rfl habs_shr hvals'.symm hio_eq.symm wit.llbcAnon $$ HanonMut
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ τ hs => wit.statRes.covers ℓ τ hs }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω')
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e' _ => e'.hpin) (fun _ e' _ => hvals'.symm ▸ e'.hstat)
    (hvals' ▸ wit.dynStatRes.statUniq)
  let wit' : CharonStateWit sc γt Ω' env' :=
    { wit with
      F_abs := F_abs'
      F_abs_free := F_abs_free'
      callShrBag := bag'
      callShrBagRetPinned := hbagRet'
      callShrBagParkedPinned := hbagParked'
      callShrSubpinsPinned := hbagSub'
      ledger := ledger'
      absLedger := absLedger'
      statRes := statRes'
      dynStatRes := dynStatRes' }
  have hp6' : CharonPass6Coh sc γt Ω' env' wit' :=
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun B hB ℓ' sn' hsn => by
        rcases hsub_abs B (hperm_upd.subset hB) with ⟨hB0, _⟩ | rfl
        · exact hp6.absShrAligned B hB0 ℓ' sn' hsn
        · exact hp6.absShrAligned A hA_mem ℓ' sn' ((hsub_ls_A ℓ' sn').mp hsn)
      endableFlatMut := fun B hB hce ℓ' v' ty' hm => by
        obtain ⟨B0, hB0, _, hce0, hm0⟩ := hsub_bm B (hperm_upd.subset hB) ℓ' v' hm
        exact hp6.endableFlatMut B0 hB0 (hce0.trans hce) ℓ' v' ty' hm0
      opaqueBagCoh := hp6.opaqueBagCoh }
  iexists wit'; dsimp only [wit']
  isplitr; { ipureintro; exact hwf' }
  isplitr; { ipureintro; exact hcoh' }
  isplitr; { ipureintro; exact hinj' }
  isplitr; { ipureintro; exact ⟨hwire_pre.perm hperm_upd.symm, hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBF', hfAbsF', hp6', hExtPin hextPin⟩ }
  isplitr; { iexact Hsglob }
  isplitl [Hloc]; { unfold OwnLocalSlots; dsimp only [Ω', SymState.updateAbsEntries]; iexact Hloc }
  isplitl [Han]; { unfold OwnAnonSlots; dsimp only [Ω', SymState.updateAbsEntries]; iexact Han }
  isplitl [Hpoly]; { unfold OwnAnonPolyVals; dsimp only [Ω', SymState.updateAbsEntries]; iexact Hpoly }
  isplitl [HanonMut']; { iexact HanonMut' }
  isplitr; { iapply (sp_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl); iexact Hbdp }
  isplitl [Hdag']; { irevert Hdag'; unfold InterpAbsDag; iintro Hdag'; iexact Hdag' }
  isplitl [HshrDag']; { iexact HshrDag' }
  isplitl [Hbag]; { dsimp only [bag']; iapply (wit.callShrBag.spliceEntries_inv A.id idx repl.length).2; iexact Hbag }
  isplitl [Hled]; { iapply hLed; iexact Hled }
  isplitl [HabsLed]; { iapply hAbsLed; iexact HabsLed }
  isplitl [Hstat]; { unfold StaticShrLoanReserve.inv; dsimp only [statRes']; iexact Hstat }
  isplitl [Hdyn]; { iapply hDyn; iexact Hdyn }
  rw [show bag'.relays = wit.callShrBag.relays from rfl]
  iframe Hcomp Hlb Hret

theorem sp_updateAbsEntries_proj_body_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hwf_step : StateWF krate sc.opaqueAdts sc.ext Ω → StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)))
    (he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, e ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, e ≠ .loanMut ℓ ty))
    (hrepl_none : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧ (∀ ℓ snap, x ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, x ≠ .loanMut ℓ ty))
    (hsym_repl : ∀ s, (∃ x ∈ repl, x.containsSym s = true) → e.containsSym s = true)
    (hsb_repl : ∀ σ, (∃ x ∈ repl, x.containsSymB σ = true) → e.containsSymB σ = true)
    (hiff_ent : InterpAbsEntry sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e ⊢@{IProp GF} InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl)
    (hpb_all : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p (pre ++ repl ++ suf) = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A.entries)
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : StateWF krate sc.opaqueAdts sc.ext Ω → ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd : StateWF krate sc.opaqueAdts sc.ext Ω →
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs') :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' :=
  sp_updateAbsEntries_proj_body_transport_withExtPin sc γt γf fr Ω env_exec env' wit
    hA huniq hes hlen hwf_step he_none hrepl_none hsym_repl hsb_repl hiff_ent hpb_all
    hvals' hio_eq hused_sub hbacks_ne hcoh_proj hdag_upd
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ => trivial)

theorem sp_proj_dag_upd_of_perm
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre repl suf : List AbsProjEntry} {fs : List AbsEntryFrac}
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hperm_in : (absInKeys { A with entries := pre ++ repl ++ suf }).Perm (absInKeys A))
    (hperm_out : (absOutKeys { A with entries := pre ++ repl ++ suf }).Perm (absOutKeys A)) :
    let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
    let fs' := fs.take idx ++ List.replicate repl.length .none ++ fs.drop (idx + 1)
    ⌜A.entries.length = fs.length⌝ -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A' fs' := by
  intro A' fs'; iintro %hlen_A HA_dag
  have hlen_pre_suf : pre.length + 1 + suf.length = fs.length := by rw [← hlen_A, hes]; simp; omega
  have hlen_A' : A'.entries.length = fs'.length := by dsimp only [A', fs']; simp [List.length_append, List.length_take, List.length_drop, ← hlen_pre_suf, hlen]; omega
  have hw_step : ∀ held : IProp GF,
      InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
        A fs (env_exec.backs A.id) held (edgesExtraIn edges A.id) (edgesExtraOut edges A.id) -∗
      InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
        A' fs' (env_exec.backs A'.id) iprop(emp ∗ held) (edgesExtraIn edges A'.id) (edgesExtraOut edges A'.id) := by
    intro held; unfold InterpAbsDagWand; iintro ⟨_, Hwand⟩; isplitr; { ipureintro; exact hlen_A' }
    iintro %m_in %TermPost %Ψ ⟨_, Hh⟩ Hpool Hin Hwin Hpar HexIn Hwp
    ihave Hin_orig := ((InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A'.entries).1.trans
      ((sp_wireSlotBag_perm env bridge L γt slotRes hperm_in m_in).trans
        (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A.entries).2)) $$ Hin
    imod Hwand $$ %m_in %TermPost %Ψ Hh Hpool Hin_orig Hwin Hpar HexIn Hwp with ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    have hdom' : OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out :=
      OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by
        simp only [List.mem_append, List.mem_map] at hk ⊢; rcases hk with ⟨p, hp, rfl⟩ | hret
        · refine Or.inl ⟨p, ?_, rfl⟩; rcases hp with hp1 | hp2
          · exact Or.inl (hperm_out.symm.subset hp1)
          · exact Or.inr hp2
        · exact Or.inr hret) hdom
    isplitr; { ipureintro; exact hdom' }
    iframe Hpool' Hwout Hcons HexOut Hψ
    iapply ((InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen_A).1.trans
      (.trans (sp_wireSlotBag_perm env bridge L γt slotRes hperm_out.symm m_out)
        (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A'.entries fs' hlen_A').2))
    iexact Hout
  iapply (OwnAbsDagEntry_frame_held (iprop(emp) : IProp GF)
    (env_exec' := env_exec) (ectx' := ectx) (edges' := edges) (A' := A') (fs' := fs') hw_step) $$ [] HA_dag
  itrivial

theorem sp_proj_pure_wrap_withExtPin
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (extPin : CharonExtPinHook T GF sc)
    (hstep : ∀ wit : CharonStateWit sc γt Ω env_exec, CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit' extPin) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env' := by
  iintro Hst Hpool Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  imod Hwp with Hψ; imodintro; iexists env_exec; isplitl [Hpool]; { iexact Hpool }
  isplitl [Hst]
  · iapply (CharonStateInterp_elim fun wit => (hstep wit).trans (by iintro ⟨%wit', Hb⟩; iapply (CharonStateInterp_intro wit'); iexact Hb)); iexact Hst
  · iexact Hψ

theorem sp_proj_pure_wrap
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hstep : ∀ wit : CharonStateWit sc γt Ω env_exec, CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env' :=
  sp_proj_pure_wrap_withExtPin (fun _ _ _ _ _ _ _ _ _ _ => True) hstep

theorem sp_proj_coh_upd {Ω : SymState} {A : RegionAbs} {e : AbsProjEntry} {pre repl suf : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (hes : A.entries = pre ++ [e] ++ suf)
    (hrepl_none : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, x ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, x ≠ .loanMut ℓ ty))
    (hmem_repl : ∀ σ₁ r₁ τ₁, ∀ x ∈ repl,
      (match x with
       | .projLoans σ ty rs | .projBorrows σ ty rs | .symProj σ ty rs _ => σ = σ₁ ∧ r₁ ∈ rs ∧ ty = τ₁
       | _ => False) →
      SymStateProjTyAt Ω σ₁ r₁ τ₁)
    (hcoh_d : ProjSlotTyCoherent Ω) :
    ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })) := by
  let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }; have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hsub_abs : ∀ B ∈ (Ω.updateAbs A.id (fun _ => A')).abs, B ∈ Ω.abs ∨ B = A' := fun B hB => by
    simp only [SymState.updateAbs, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩; by_cases hid : C.id = A.id <;> simp [hid, hC]
  have hmem_proj : ∀ σ₁ r₁ τ₁, SymStateProjTyAt (Ω.updateAbs A.id (fun _ => A')) σ₁ r₁ τ₁ →
      SymStateProjTyAt Ω σ₁ r₁ τ₁ := fun σ₁ r₁ τ₁ hp => by
    rcases hp with ⟨B, hB, e₁, he₁, hm⟩ | ⟨hb, hreg⟩
    · rcases hsub_abs B hB with hB0 | rfl; exact Or.inl ⟨B, hB0, e₁, he₁, hm⟩
      dsimp only [A'] at he₁; rw [List.mem_append, List.mem_append] at he₁; rcases he₁ with (h1 | hr) | h2
      · exact Or.inl ⟨A, hA_mem, e₁, hes ▸ by simp [h1], hm⟩
      · exact hmem_repl σ₁ r₁ τ₁ e₁ hr (by cases e₁ <;> exact hm)
      · exact Or.inl ⟨A, hA_mem, e₁, hes ▸ by simp [h2], hm⟩
    · refine Or.inr ⟨?_, hreg⟩; rcases hb with h1 | h2 | ⟨B, hB, e₁, he₁, hsub⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases hsub_abs B hB with hB0 | rfl; exact Or.inr (Or.inr ⟨B, hB0, e₁, he₁, hsub⟩)
        refine Or.inr (Or.inr ⟨A, hA_mem, e₁, ?_, hsub⟩)
        dsimp only [A'] at he₁; rw [List.mem_append, List.mem_append] at he₁; rcases he₁ with (h1 | hr) | h2
        · exact hes ▸ by simp [h1]
        · exfalso; rcases hsub with ⟨ℓ, v, heq, _⟩ | ⟨ℓ, s, heq, _⟩; { exact (hrepl_none e₁ hr).2.1 ℓ v heq }; exact (hrepl_none e₁ hr).2.2.1 ℓ s heq
        · exact hes ▸ by simp [h2]
  intro σ₁ r₁ τ₁ τ₂ h1 h2 heq_r
  exact hcoh_d σ₁ r₁ τ₁ τ₂ (hmem_proj σ₁ r₁ τ₁ h1) (hmem_proj σ₁ r₁ τ₂ h2) heq_r

end SplitProjTransport

end Aeneas.IrisWP
