import Proofs.LLBC.Poly.ReprInversion

/-!
# Soundness of Fuel-Bounded `checkMonoTyWfFuel` & `bundleWitnessedProg`

Proves soundness of `MiniRust.Poly.checkMonoTyWfFuel` against `MiniRust.Ty.checkWf` and
program trait-table inclusion `ProgramTraitsSub (bundleWitnessedProg bundle) prog` for
`Proofs.LLBC.Poly.ResolvePolyWf`.
-/

namespace LLBC.Poly

open Specr MiniRust MiniRust.Poly

private theorem ite_false_left_true {c b : Bool} (h : (if (!c) = true then false else b) = true) :
    c = true ∧ b = true := by
  cases c <;> simp at h ⊢ <;> exact h

private theorem wf_ok_of_isOk {x : WfM Unit} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | error _ => simp [Except.isOk, Except.toBool] at h
  | ok u => cases u; rfl

theorem bool_eq_true_of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h

theorem ensureWfPure_of_eq_true {b : Bool} (h : b = true) (msg : String) :
    ensureWfPure b msg = .ok () := by
  unfold ensureWfPure; simp [h]

theorem except_bind_eq_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {a : α} {b : β} (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  rw [hx]; exact hf

private theorem forIn_cons_yield_ok {α σ : Type} {x : α} {tl : List α} {s s' res : σ}
    {step : α → σ → WfM (ForInStep σ)}
    (h1 : step x s = .ok (.yield s')) (h2 : forIn tl s' step = .ok res) :
    forIn (x :: tl) s step = .ok res := by
  simp only [List.forIn_cons, bind, Except.bind, h1]; exact h2

private theorem nat_fix_ind {α : Type} {h : α → Nat}
    {F : (x : α) → ((y : α) → InvImage (· < ·) h y x → Bool) → Bool}
    (P : α → Prop)
    (hStep : ∀ x, (∀ y, h y < h x → WellFounded.Nat.fix h F y = true → P y) →
      F x (fun y _ => WellFounded.Nat.fix h F y) = true → P x) :
    ∀ x, WellFounded.Nat.fix h F x = true → P x := by
  intro x
  suffices ∀ n x, h x < n → WellFounded.Nat.fix h F x = true → P x from
    this (h x + 1) x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hlt hx
    rw [WellFounded.Nat.fix_eq] at hx
    exact hStep x (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hlt))) hx

theorem forIn_step_unit_ok_of_all {α : Type} (xs : List α)
    (step : α → Unit → WfM (ForInStep Unit))
    (h : ∀ x ∈ xs, step x () = .ok (.yield ())) :
    forIn xs () step = .ok () := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    exact forIn_cons_yield_ok (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

private theorem checkTyLayoutWf_of_bool {T : Type} [Target T] (p : Program) (ty : Ty)
    (h : (match ty.layout? T with
          | none => false
          | some lay => (lay.checkWf T p).isOk && lay.checkAligned.isOk && lay.metaKind == ty.metaKind) = true) :
    (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T p
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok () := by
  cases hl : ty.layout? T with
  | none => rw [hl] at h; cases h
  | some lay =>
    rw [hl] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    exact except_bind_eq_ok (wf_ok_of_isOk h1)
      (except_bind_eq_ok (wf_ok_of_isOk h2) (ensureWfPure_of_eq_true h3 _))

private theorem foldr_ins_perm_local {α : Type} (ins : α → List α → List α)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ∃ b : Bool, ins x (y :: ys) = if b then y :: ins x ys else x :: y :: ys) :
    ∀ l, List.Perm (l.foldr ins []) l := by
  have hins : ∀ x xs, List.Perm (ins x xs) (x :: xs) := by
    intro x xs
    induction xs with
    | nil => rw [hnil]
    | cons y ys ih =>
      obtain ⟨b, hb⟩ := hcons x y ys
      rw [hb]
      cases b
      · exact List.Perm.refl _
      · exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact List.Perm.trans (hins x _) (List.Perm.cons x ih)

private theorem sortByKey_perm_local {α K : Type} [Ord K] (l : SpecList α) (f : α → K) :
    List.Perm (SpecList.sortByKey l f) l := by
  unfold SpecList.sortByKey
  refine foldr_ins_perm_local _ ?_ ?_ l
  · intro _; rfl
  · intro x y _; exact ⟨compare (f x) (f y) == .gt, rfl⟩

private theorem sortByKey_mem_local {α K : Type} [Ord K] (f : α → K) (xs : List α) {x : α}
    (hmem : x ∈ SpecList.sortByKey xs f) : x ∈ xs :=
  (sortByKey_perm_local xs f).mem_iff.mp hmem

private theorem foldr_ins_map_one {α β K : Type} [Ord K] (p : α → β) (k : β → K)
    (insA : α → List α → List α)
    (insB : β → List β → List β)
    (hnilA : ∀ x, insA x [] = [x])
    (hnilB : ∀ y, insB y [] = [y])
    (hconsA : ∀ x y ys, insA x (y :: ys) = if compare (k (p x)) (k (p y)) == .gt then y :: insA x ys else x :: y :: ys)
    (hconsB : ∀ x y ys, insB x (y :: ys) = if compare (k x) (k y) == .gt then y :: insB x ys else x :: y :: ys) :
    ∀ xs : List α, (xs.foldr insA []).map p = (xs.map p).foldr insB [] := by
  have hins : ∀ x (s : List α), (insA x s).map p = insB (p x) (s.map p) := by
    intro x s
    induction s with
    | nil => simp [hnilA, hnilB]
    | cons y ys ih =>
      simp only [List.map_cons, hconsA, hconsB]
      cases compare (k (p x)) (k (p y)) == .gt <;> simp [ih]
  intro xs
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldr_cons, List.map_cons, ← ih]
    exact hins x _

private theorem sortByKey_map_proj {α β K : Type} [Ord K] (p : α → β) (k : β → K) (xs : List α) :
    (SpecList.sortByKey xs (fun x => k (p x))).map p = SpecList.sortByKey (xs.map p) k := by
  unfold SpecList.sortByKey
  refine foldr_ins_map_one p k _ _ ?_ ?_ ?_ ?_ xs
  · intro _; rfl
  · intro _; rfl
  · intro _ _ _; rfl
  · intro _ _ _; rfl

private theorem sortByKey_congr_on {α K : Type} [Ord K] (f g : α → K) (xs : List α)
    (hfg : ∀ x ∈ xs, f x = g x) :
    SpecList.sortByKey xs f = SpecList.sortByKey xs g := by
  unfold SpecList.sortByKey
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldr_cons]
    rw [ih (fun y hy => hfg y (List.Mem.tail _ hy))]
    have hx := hfg x (List.Mem.head _)
    have hperm := sortByKey_perm_local tl g
    unfold SpecList.sortByKey at hperm
    generalize hs : List.foldr _ [] tl = s at hperm ⊢
    have hs_mem : ∀ y ∈ s, f y = g y :=
      fun y hy => hfg y (List.Mem.tail _ (hperm.mem_iff.mp hy))
    clear hperm hs hfg ih
    induction s with
    | nil => rfl
    | cons y ys ihS =>
      have hy := hs_mem y (List.Mem.head _)
      have hcmp : (compare (f x) (f y) == .gt) = (compare (g x) (g y) == .gt) := by rw [hx, hy]
      change (if compare (f x) (f y) == .gt then _ else _) =
        (if compare (g x) (g y) == .gt then _ else _)
      rw [hcmp]
      cases compare (g x) (g y) == .gt
      · rfl
      · simp only [↓reduceIte, List.cons.injEq, true_and]
        exact ihS (fun z hz => hs_mem z (List.Mem.tail _ hz))

private theorem attachTupleFieldsWf_map {T : Type} [Target T] (p : Program) (sfs : List (Offset × Ty)) :
    (Ty.attachTupleFieldsWf T p sfs).map (fun (o, t, _) => (o, t)) = sfs := by
  induction sfs with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨o, t⟩; simp [Ty.attachTupleFieldsWf, ih]

private theorem tupleWithSz_map {T : Type} [Target T] (sfs : List (Offset × Ty)) :
    (sfs.map fun (off, fty) =>
      (off, fty, match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO)).map
      (fun (o, t, _) => (o, t)) = sfs := by
  induction sfs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨o, t⟩
    simp only [List.map_cons, ih]

private theorem attachTupleFieldsWf_action {T : Type} [Target T] (p : Program) (sfs : List (Offset × Ty))
    {o : Offset} {t : Ty} {w : WfM Unit} (h : (o, t, w) ∈ Ty.attachTupleFieldsWf T p sfs) :
    w = Ty.checkWf T p t := by
  induction sfs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨o0, t0⟩
    simp only [Ty.attachTupleFieldsWf, List.mem_cons] at h
    rcases h with h | h
    · cases h; rfl
    · exact ih h

private theorem size_not_lt_ge_decide {a b : Size} (h : ¬ (a < b)) : decide (a ≥ b) = true := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  change ¬ (ra < rb) at h
  change decide (rb ≤ ra) = true
  simp [Nat.not_lt.mp h]

private theorem map_attach_fst_eq {α β : Type} (xs : List (α × β)) :
    (xs.attach.map fun x => x.1.1) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (hd.1 :: ·) ih

private theorem zipIdx_cons_sub {α : Type} {c : α} {rest all : List α} {idx : Nat}
    (h : ∀ e, e ∈ (c :: rest).zipIdx idx → e ∈ all.zipIdx) :
    (c, idx) ∈ all.zipIdx ∧ ∀ e, e ∈ rest.zipIdx (idx + 1) → e ∈ all.zipIdx := by
  simp only [List.zipIdx_cons] at h
  exact ⟨h (c, idx) (List.Mem.head _), fun e he => h e (List.Mem.tail _ he)⟩

local macro "prove_mono_inh_goal" : tactic => `(tactic| (
  intro f0 t0 b0 h0
  induction f0 generalizing t0 b0 with
  | zero => cases h0
  | succ fk0 ihI0 =>
    conv at h0 => lhs; whnf
    cases t0 with
    | Bool | Int _ | Union _ _ _ _ | Slice _ | TraitObject _ | Ptr _ =>
      simp only [Option.some.injEq] at h0; subst h0; unfold Ty.isInhabited; rfl
    | PatternedPrim inner0 pat0 =>
      dsimp only at h0
      split at h0
      · cases h0
      · simp only [Option.some.injEq] at h0; subst h0
        rename_i hinner0
        unfold Ty.isInhabited; rw [ihI0 inner0 false hinner0]; rfl
      · simp only [Option.some.injEq] at h0; subst h0
        rename_i hinner0
        unfold Ty.isInhabited; rw [ihI0 inner0 true hinner0]; simp only [Bool.true_and]
        cases inner0 <;> cases pat0 <;> rfl
    | Array elem0 cnt0 =>
      dsimp only at h0
      unfold Ty.isInhabited
      cases hcnt0 : (cnt0 == 0) with
      | true => rw [hcnt0] at h0; simp only [↓reduceIte, Option.some.injEq] at h0; subst h0; rfl
      | false =>
        rw [hcnt0] at h0; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h0 ⊢
        exact ihI0 elem0 b0 h0
    | Tuple flds0 _ unsized0 =>
      dsimp only at h0
      unfold Ty.isInhabited
      cases hu0 : unsized0.isNone with
      | false => rw [hu0] at h0; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h0; subst h0; rfl
      | true =>
        rw [hu0] at h0; simp only [↓reduceIte, Bool.true_and] at h0 ⊢
        induction flds0 generalizing b0 with
        | nil => simp only [List.foldr_nil, Option.some.injEq] at h0; subst h0; unfold tupleFieldsInhabited; rfl
        | cons fhd0 ftl0 ihF0 =>
          rcases fhd0 with ⟨_, ft0⟩
          simp only [List.foldr_cons] at h0
          unfold tupleFieldsInhabited
          split at h0
          · cases h0
          · simp only [Option.some.injEq] at h0; subst h0
            rename_i hft0
            rw [ihI0 ft0 false hft0]; rfl
          · rename_i hft0
            rw [ihI0 ft0 true hft0]; simp only [Bool.true_and]; exact ihF0 b0 h0
    | Enum evars0 _ _ _ _ =>
      cases evars0 with | mk eentries0 =>
      dsimp only at h0
      unfold Ty.isInhabited
      induction eentries0 generalizing b0 with
      | nil => simp only [List.foldr_nil, Option.some.injEq] at h0; subst h0; unfold enumVariantsInhabited; rfl
      | cons ehd0 etl0 ihE0 =>
        rcases ehd0 with ⟨_, ⟨evty0, _⟩⟩
        simp only [List.foldr_cons] at h0
        unfold enumVariantsInhabited
        split at h0
        · cases h0
        · simp only [Option.some.injEq] at h0; subst h0
          rename_i hev0
          rw [ihI0 evty0 true hev0]; rfl
        · rename_i hev0
          rw [ihI0 evty0 false hev0]; simp only [Bool.false_or]; exact ihE0 b0 h0
))

/-- Direct soundness of `checkMonoTyWfFuel` on a single `Program` `p`. -/
theorem checkMonoTyWfFuel_ok {T : Type} [Target T] (p : Program) :
    ∀ (fuel : Nat) (ty : Ty), checkMonoTyWfFuel T p ty fuel = true → ty.checkWf T p = .ok ()
  | 0, _, h => by simp [checkMonoTyWfFuel] at h
  | fuel' + 1, ty, h => by
    have ih := checkMonoTyWfFuel_ok (T := T) p fuel'
    unfold checkMonoTyWfFuel at h
    dsimp only at h
    obtain ⟨hlay0, hbody⟩ := ite_false_left_true h
    clear h
    have hlay := checkTyLayoutWf_of_bool p ty (by exact hlay0)
    clear hlay0
    cases ty with
    | Int it =>
      dsimp only at hbody
      unfold Ty.checkWf
      exact except_bind_eq_ok (wf_ok_of_isOk hbody) hlay
    | Bool =>
      change _ = Except.ok ()
      unfold Ty.checkWf
      exact hlay
    | Ptr pt =>
      dsimp only at hbody
      unfold Ty.checkWf
      exact except_bind_eq_ok (wf_ok_of_isOk hbody) hlay
    | TraitObject tname =>
      dsimp only at hbody
      unfold Ty.checkWf
      exact except_bind_eq_ok (ensureWfPure_of_eq_true hbody _) hlay
    | PatternedPrim bt pat =>
      dsimp only at hbody
      obtain ⟨hbt, hpat⟩ := ite_false_left_true hbody
      unfold Ty.checkWf
      refine except_bind_eq_ok (ih bt hbt) ?_
      cases bt with
      | Int it =>
        cases pat with
        | PatternedInt niches =>
          dsimp only at hpat ⊢
          refine except_bind_eq_ok (forIn_step_unit_ok_of_all niches _ (fun ⟨s, e⟩ hm => ?_)) hlay
          simp only [List.all_eq_true, Bool.and_eq_true] at hpat
          obtain ⟨⟨h1, h2⟩, h3⟩ := hpat (s, e) hm
          exact except_bind_eq_ok (ensureWfPure_of_eq_true h1 _)
            (except_bind_eq_ok (ensureWfPure_of_eq_true h2 _)
              (except_bind_eq_ok (ensureWfPure_of_eq_true h3 _) rfl))
        | PatternedPtrNonNull => cases hpat
      | Ptr pt =>
        cases pt with
        | Raw mk =>
          cases pat with
          | PatternedPtrNonNull => exact except_bind_eq_ok rfl hlay
          | PatternedInt _ => cases hpat
        | _ => cases hpat
      | _ => cases hpat
    | Array elem cnt =>
      dsimp only at hbody
      simp only [Bool.and_eq_true] at hbody
      rcases hbody with ⟨⟨hcnt, helem⟩, helay⟩
      unfold Ty.checkWf
      refine except_bind_eq_ok (ensureWfPure_of_eq_true hcnt _) (except_bind_eq_ok (ih elem helem) ?_)
      cases hl : elem.layout? T with
      | none => rw [hl] at helay; cases helay
      | some lay =>
        rw [hl] at helay
        cases lay with
        | Sized _ _ => exact except_bind_eq_ok rfl hlay
        | _ => cases helay
    | Slice elem =>
      dsimp only at hbody
      simp only [Bool.and_eq_true] at hbody
      rcases hbody with ⟨helem, helay⟩
      unfold Ty.checkWf
      refine except_bind_eq_ok (ih elem helem) ?_
      cases hl : elem.layout? T with
      | none => rw [hl] at helay; cases helay
      | some lay =>
        rw [hl] at helay
        cases lay with
        | Sized _ _ => exact except_bind_eq_ok rfl hlay
        | _ => cases helay
    | Union fs chunks sz al =>
      dsimp only at hbody
      simp only [Bool.and_eq_true] at hbody
      rcases hbody with ⟨hfs, hchunks⟩
      unfold Ty.checkWf
      have hfs_ok : Ty.checkUnionFieldsWf T p fs sz = .ok () := by
        simp only [List.all_eq_true, Bool.and_eq_true] at hfs
        have haux : ∀ rem, (∀ f ∈ rem, f ∈ fs) → Ty.checkUnionFieldsWf T p rem sz = .ok () := by
          intro rem hsub
          induction rem with
          | nil => unfold Ty.checkUnionFieldsWf; rfl
          | cons f tl ihF =>
            rcases f with ⟨off, fty⟩
            obtain ⟨hfw, hfl⟩ := hfs (off, fty) (hsub _ (List.Mem.head _))
            dsimp only at hfw hfl
            unfold Ty.checkUnionFieldsWf
            refine except_bind_eq_ok (ih fty hfw) ?_
            cases hl : fty.layout? T with
            | none => rw [hl] at hfl; cases hfl
            | some lay =>
              rw [hl] at hfl
              cases lay with
              | Sized fsz _ =>
                exact except_bind_eq_ok (ensureWfPure_of_eq_true hfl _)
                  (ihF (fun y hy => hsub y (List.Mem.tail _ hy)))
              | _ => cases hfl
        exact haux fs (fun _ hx => hx)
      have hch_ok : ∃ finalEnd,
          forIn chunks Size.ZERO (fun (x : Offset × Size) __s => do
            ensureWfPure (decide (x.1 ≥ __s)) "Type::Union: chunks are not stored in ascending order"
            pure (ForInStep.yield (x.1 + x.2))) = .ok finalEnd ∧
          decide (sz ≥ finalEnd) = true := by
        have hgen : ∀ (cs : List (Offset × Size)) (cur : Size),
            Id.run (do
              let mut lastEnd := cur
              for (off, csz) in cs do
                if off < lastEnd then return false
                lastEnd := off + csz
              return decide (sz ≥ lastEnd)) = true →
            ∃ finalEnd,
              forIn cs cur (fun (x : Offset × Size) __s => do
                ensureWfPure (decide (x.1 ≥ __s)) "Type::Union: chunks are not stored in ascending order"
                pure (ForInStep.yield (x.1 + x.2))) = .ok finalEnd ∧
              decide (sz ≥ finalEnd) = true := by
          intro cs
          induction cs with
          | nil => intro cur hc; exact ⟨cur, rfl, hc⟩
          | cons c tl ihC =>
            rcases c with ⟨off, csz⟩
            intro cur hc
            simp only [List.forIn_cons, Id.run, bind, pure] at hc
            by_cases hlt : off < cur
            · simp [hlt] at hc
            · simp only [hlt, ↓reduceIte] at hc
              obtain ⟨fe, hfe, hsz⟩ := ihC (off + csz) hc
              refine ⟨fe, ?_, hsz⟩
              exact forIn_cons_yield_ok
                (except_bind_eq_ok (ensureWfPure_of_eq_true (size_not_lt_ge_decide hlt) _) rfl) hfe
        exact hgen chunks Size.ZERO hchunks
      obtain ⟨finalEnd, hforC, hszOk⟩ := hch_ok
      exact except_bind_eq_ok hfs_ok
        (except_bind_eq_ok hforC
          (except_bind_eq_ok (ensureWfPure_of_eq_true hszOk _) hlay))
    | Tuple sfs head uf? =>
      dsimp only at hbody
      simp only [Bool.and_eq_true] at hbody
      rcases hbody with ⟨⟨⟨hheadOk, htailOk⟩, hheadWf⟩, hpack⟩
      unfold Ty.checkWf
      let keyFn : Offset × Ty → Offset × Size := fun (off, fty) =>
        (off, match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO)
      let p1 : Offset × Ty × Size → Offset × Ty := fun (o, t, _) => (o, t)
      let p2 : Offset × Ty × WfM Unit → Offset × Ty := fun (o, t, _) => (o, t)
      let sorted2 := SpecList.sortByKey (Ty.attachTupleFieldsWf T p sfs) (fun x => keyFn (p2 x))
      have hsorted1_eq : SpecList.sortByKey
            (sfs.map fun (off, fty) => (off, fty, match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO))
            (fun (off, _, sz) => (off, sz)) =
          SpecList.sortByKey
            (sfs.map fun (off, fty) => (off, fty, match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO))
            (fun x => keyFn (p1 x)) :=
        sortByKey_congr_on _ _ _ (fun x hx => by
          obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hx; rfl)
      have hsorted_eq :
          (SpecList.sortByKey
            (sfs.map fun (off, fty) => (off, fty, match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO))
            (fun (off, _, sz) => (off, sz))).map p1 = sorted2.map p2 := by
        rw [hsorted1_eq]
        dsimp only [sorted2]
        rw [sortByKey_map_proj p1 keyFn _,
            sortByKey_map_proj p2 keyFn (Ty.attachTupleFieldsWf T p sfs),
            tupleWithSz_map, attachTupleFieldsWf_map]
      have hmem2 : ∀ o t w, (o, t, w) ∈ sorted2 → w = Ty.checkWf T p t := by
        intro o t w hm
        exact attachTupleFieldsWf_action p sfs (sortByKey_mem_local _ _ hm)
      have htuple_loop : ∀ (l1 : List (Offset × Ty × Size)) (l2 : List (Offset × Ty × WfM Unit)) (cur : Size),
          l1.map p1 = l2.map p2 →
          (∀ o t w, (o, t, w) ∈ l2 → w = Ty.checkWf T p t) →
          Id.run (do
            let mut lastEnd := cur
            for (off, fty, _) in l1 do
              if !checkMonoTyWfFuel T p fty fuel' then return false
              if off < lastEnd then return false
              match fty.layout? T with
              | some (.Sized sz _) => lastEnd := off + sz
              | _ => return false
            return decide (head.«end» ≥ lastEnd)) = true →
          ∃ finalEnd,
            forIn l2 cur (fun (x : Offset × Ty × WfM Unit) __s => do
              x.2.2
              ensureWfPure (decide (x.1 ≥ __s)) "Type::Tuple: overlapping fields"
              let some lay := x.2.1.layout? T | (do
                throwWf "Type::Tuple: invalid field layout"
                pure (ForInStep.yield __s))
              let LayoutStrategy.Sized sz _ := lay | (do
                throwWf "Type::Tuple: unsized field type in head"
                pure (ForInStep.yield __s))
              pure (ForInStep.yield (x.1 + sz))) = .ok finalEnd ∧
            decide (head.«end» ≥ finalEnd) = true := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 cur hm _ hc
          cases l2 with
          | nil => exact ⟨cur, rfl, hc⟩
          | cons _ _ => simp at hm
        | cons x1 r1 ihL =>
          intro l2 cur hm hw hc
          cases l2 with
          | nil => simp at hm
          | cons x2 r2 =>
            rcases x1 with ⟨o1, t1, s1⟩
            rcases x2 with ⟨o2, t2, w2⟩
            simp only [List.map_cons, p1, p2, List.cons.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨⟨rfl, rfl⟩, hrm⟩
            simp only [List.forIn_cons, Id.run, bind, pure] at hc
            cases hfw : checkMonoTyWfFuel T p t1 fuel' with
            | false => simp [hfw] at hc
            | true =>
              simp only [hfw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hlt : o1 < cur
              · simp [hlt] at hc
              · simp only [hlt, ↓reduceIte] at hc
                cases hl : t1.layout? T with
                | none => simp [hl] at hc
                | some flay =>
                  simp only [hl] at hc
                  cases flay with
                  | Sized fsz fal =>
                    dsimp only at hc
                    obtain ⟨fe, hfe, hend⟩ := ihL r2 (o1 + fsz) hrm
                      (fun o t w hm2 => hw o t w (List.Mem.tail _ hm2)) hc
                    refine ⟨fe, ?_, hend⟩
                    have hw2 : w2 = .ok () := by
                      rw [hw o1 t1 w2 (List.Mem.head _)]
                      exact ih t1 hfw
                    refine forIn_cons_yield_ok ?_ hfe
                    refine except_bind_eq_ok hw2 (except_bind_eq_ok (ensureWfPure_of_eq_true (size_not_lt_ge_decide hlt) _) ?_)
                    simp [hl, pure, Except.pure]
                  | _ => simp at hc
      obtain ⟨finalEnd, hforT, hendOk⟩ := htuple_loop _ sorted2 Size.ZERO hsorted_eq hmem2 hheadOk
      have huf_ok : Ty.checkUnsizedFieldWf T p uf? = .ok () := by
        cases uf? with
        | none => unfold Ty.checkUnsizedFieldWf; rfl
        | some u =>
          dsimp only at htailOk
          simp only [Bool.and_eq_true] at htailOk
          obtain ⟨huw, hul⟩ := htailOk
          unfold Ty.checkUnsizedFieldWf
          refine except_bind_eq_ok (ih u huw) ?_
          cases hlu : u.layout? T with
          | none => rw [hlu] at hul; cases hul
          | some ulay =>
            rw [hlu] at hul
            exact ensureWfPure_of_eq_true hul _
      refine except_bind_eq_ok hforT
        (except_bind_eq_ok huf_ok
          (except_bind_eq_ok (wf_ok_of_isOk hheadWf)
            (except_bind_eq_ok (ensureWfPure_of_eq_true hendOk _) ?_)))
      cases hp : head.packed_align with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact hlay
      | some _ =>
        simp only [hp, Option.isNone_some, Bool.false_or] at hpack
        simp only [Option.isSome_some, ↓reduceIte]
        exact except_bind_eq_ok (ensureWfPure_of_eq_true hpack _) hlay
    | Enum vars dty discr sz al =>
      cases vars with | mk vs =>
      dsimp only at hbody
      simp only [Bool.and_eq_true] at hbody
      rcases hbody with ⟨⟨⟨⟨hdty, hvs⟩, hdiscr⟩, hgal⟩, htags⟩
      have hev_ok : Ty.checkEnumVariantsWf T p vs dty sz al = .ok () := by
        simp only [List.all_eq_true, Bool.and_eq_true] at hvs
        have haux : ∀ rem, (∀ v ∈ rem, v ∈ vs) → Ty.checkEnumVariantsWf T p rem dty sz al = .ok () := by
          intro rem hsub
          induction rem with
          | nil => unfold Ty.checkEnumVariantsWf; rfl
          | cons ve tl ihV =>
            rcases ve with ⟨d, ⟨vty, vtagger⟩⟩
            obtain ⟨⟨⟨hdrep, hvtyWf⟩, hvlay⟩, hvtag⟩ := hvs (d, ⟨vty, vtagger⟩) (hsub _ (List.Mem.head _))
            dsimp only at hdrep hvtyWf hvlay hvtag
            unfold Ty.checkEnumVariantsWf
            refine except_bind_eq_ok (ensureWfPure_of_eq_true hdrep _) ?_
            have hvwf : Ty.checkVariantWf T p ⟨vty, vtagger⟩ sz al = .ok () := by
              unfold Ty.checkVariantWf
              refine except_bind_eq_ok (ih vty hvtyWf) ?_
              cases hlv : vty.layout? T with
              | none => rw [hlv] at hvlay; cases hvlay
              | some vlay =>
                rw [hlv] at hvlay
                cases vlay with
                | Sized vsz val =>
                  dsimp only at hvlay
                  simp only [Bool.and_eq_true] at hvlay
                  refine except_bind_eq_ok (ensureWfPure_of_eq_true hvlay.1 _)
                    (except_bind_eq_ok (ensureWfPure_of_eq_true hvlay.2 _) ?_)
                  refine except_bind_eq_ok (forIn_step_unit_ok_of_all vtagger.entries _ (fun ⟨toff, tity, tval⟩ htm => ?_)) rfl
                  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := hvtag (toff, tity, tval) htm
                  exact except_bind_eq_ok (wf_ok_of_isOk ht1)
                    (except_bind_eq_ok (ensureWfPure_of_eq_true ht2 _)
                      (except_bind_eq_ok (ensureWfPure_of_eq_true ht3 _) rfl))
                | _ => cases hvlay
            exact except_bind_eq_ok hvwf (ihV (fun y hy => hsub y (List.Mem.tail _ hy)))
        exact haux vs (fun _ hx => hx)
      have hdisc_ok : discr.checkWf sz ⟨vs⟩ = .ok () := by
        clear ih hlay hdty hvs hgal htags hev_ok
        induction fuel' generalizing discr with
        | zero => cases hdiscr
        | succ k ihD =>
          conv at hdiscr => lhs; whnf
          cases discr with
          | Invalid => unfold Discriminator.checkWf; rfl
          | Known disc =>
            dsimp only at hdiscr
            unfold Discriminator.checkWf
            exact ensureWfPure_of_eq_true hdiscr _
          | Branch offset vty fallback children =>
            cases children with | mk entries =>
            dsimp only at hdiscr
            simp only [Bool.and_eq_true] at hdiscr
            rcases hdiscr with ⟨⟨⟨hvty, hoff⟩, hfb⟩, hch⟩
            unfold Discriminator.checkWf
            refine except_bind_eq_ok (wf_ok_of_isOk hvty)
              (except_bind_eq_ok (ensureWfPure_of_eq_true hoff _)
                (except_bind_eq_ok (ihD fallback hfb) ?_))
            simp only [List.all_eq_true] at hch
            have hch_loop : ∀ (rem : List ((Int × Int) × Discriminator)) (idx : Nat),
                (∀ e, e ∈ rem.zipIdx idx → e ∈ entries.zipIdx) →
                Discriminator.checkChildren sz ⟨vs⟩ entries idx vty rem = .ok () := by
              intro rem
              induction rem with
              | nil => intro _ _; unfold Discriminator.checkChildren; rfl
              | cons c rest ihRem =>
                rcases c with ⟨⟨s, e⟩, sub⟩
                intro idx hsub
                obtain ⟨hhead, htail⟩ := zipIdx_cons_sub hsub
                have hm := hch (((s, e), sub), idx) hhead
                dsimp only at hm
                simp only [Bool.and_eq_true] at hm
                rcases hm with ⟨⟨⟨⟨hs, he⟩, hlt⟩, hallO⟩, hsubWf⟩
                unfold Discriminator.checkChildren
                refine except_bind_eq_ok (ensureWfPure_of_eq_true hs _)
                  (except_bind_eq_ok (ensureWfPure_of_eq_true he _)
                    (except_bind_eq_ok (ensureWfPure_of_eq_true hlt _) ?_))
                have hoverlap : ∀ (oes : List ((Int × Int) × Discriminator)) (oidx : Nat),
                    (∀ oe, oe ∈ oes.zipIdx oidx → oe ∈ entries.zipIdx) →
                    forIn oes oidx (fun (x : (Int × Int) × Discriminator) __s => do
                      ensureWfPure (decide (x.1.2 ≤ s) || decide (x.1.1 ≥ e) || idx == __s)
                        "Discriminator: branch ranges overlap"
                      pure (ForInStep.yield (__s + 1))) = .ok (oidx + oes.length) := by
                  intro oes
                  induction oes with
                  | nil => intro oidx _; simp [pure, Except.pure]
                  | cons oc otl ihO =>
                    rcases oc with ⟨⟨os, oe⟩, osub⟩
                    intro oidx hosub
                    obtain ⟨hohead, hotail⟩ := zipIdx_cons_sub hosub
                    simp only [List.all_eq_true] at hallO
                    have ho1 := hallO (((os, oe), osub), oidx) hohead
                    dsimp only at ho1
                    simp only [List.length_cons]
                    have htailO : forIn otl (oidx + 1) (fun (x : (Int × Int) × Discriminator) __s => do
                        ensureWfPure (decide (x.1.2 ≤ s) || decide (x.1.1 ≥ e) || idx == __s)
                          "Discriminator: branch ranges overlap"
                        pure (ForInStep.yield (__s + 1))) = .ok (oidx + (otl.length + 1)) := by
                      rw [ihO (oidx + 1) hotail]; congr 1; omega
                    exact forIn_cons_yield_ok
                      (except_bind_eq_ok (ensureWfPure_of_eq_true ho1 _) rfl) htailO
                exact except_bind_eq_ok (hoverlap entries 0 (fun _ hx => hx))
                  (except_bind_eq_ok (ihD sub hsubWf) (ihRem (idx + 1) htail))
            exact hch_loop entries 0 (fun _ hx => hx)
      have htags_ok : checkDiscrTagsLeDefined ⟨vs⟩ [] discr = .ok () := by
        clear ih hlay hdty hvs hdiscr hgal hev_ok hdisc_ok
        with_unfolding_all
          refine nat_fix_ind
            (fun (q : (_ : Nat) ×' (_ : SpecMap Int Variant) ×' (_ : ScalarEnv) ×' Discriminator) =>
              checkDiscrTagsLeDefined q.2.1 q.2.2.1 q.2.2.2 = .ok ())
            ?_ ⟨fuel', ⟨⟨vs⟩, ⟨[], discr⟩⟩⟩ htags
        rintro ⟨f, ⟨vars, ⟨env, d⟩⟩⟩ ihT hf
        cases f with
        | zero => cases hf
        | succ f' =>
          dsimp only at ihT hf ⊢
          cases d with
          | Invalid => unfold checkDiscrTagsLeDefined; rfl
          | Known val =>
            unfold checkDiscrTagsLeDefined
            cases hget : vars.get val with
            | none => simp [hget] at hf
            | some var =>
              simp only [hget] at hf
              refine except_bind_eq_ok (forIn_step_unit_ok_of_all var.tagger.entries _ (fun ⟨off, ity, v⟩ hmem => ?_)) rfl
              simp only [List.all_eq_true] at hf
              have hm := hf (off, ity, v) hmem
              cases hlk : lookupScalar env (off, ity.size) with
              | none => simp [hlk] at hm
              | some uivs =>
                simp only [hlk] at hm ⊢
                exact except_bind_eq_ok (ensureWfPure_of_eq_true hm _) rfl
          | Branch off vty fb children =>
            cases children with | mk entries =>
            dsimp only at hf
            simp only [Bool.and_eq_true] at hf
            rcases hf with ⟨hch, hfb⟩
            unfold checkDiscrTagsLeDefined
            have hch_ok : checkDiscrChildrenTagsLeDefined vars env off vty
                ((lookupScalar env (off, vty.size)).getD (fullUnsignedIvs vty.size)) entries = .ok () := by
              simp only [List.all_eq_true] at hch
              have haux : ∀ cs, (∀ c ∈ cs, c ∈ entries) →
                  checkDiscrChildrenTagsLeDefined vars env off vty
                    ((lookupScalar env (off, vty.size)).getD (fullUnsignedIvs vty.size)) cs = .ok () := by
                intro cs hsub
                induction cs with
                | nil => unfold checkDiscrChildrenTagsLeDefined; rfl
                | cons c rest ihCs =>
                  rcases c with ⟨⟨s, e⟩, child⟩
                  unfold checkDiscrChildrenTagsLeDefined
                  have h1 := hch ⟨((s, e), child), hsub _ (List.Mem.head _)⟩ (List.mem_attach _ _)
                  dsimp only at h1 ⊢
                  split at h1
                  · rename_i hne
                    simp only [hne, ↓reduceIte]
                    exact except_bind_eq_ok (ihT ⟨f', ⟨vars, ⟨_, child⟩⟩⟩ (Nat.lt_succ_self _) h1)
                      (ihCs (fun y hy => hsub y (List.Mem.tail _ hy)))
                  · rename_i heq
                    simp only [heq]
                    exact except_bind_eq_ok rfl (ihCs (fun y hy => hsub y (List.Mem.tail _ hy)))
              exact haux entries (fun _ hx => hx)
            refine except_bind_eq_ok hch_ok ?_
            rw [map_attach_fst_eq] at hfb
            split at hfb
            · rename_i hne
              simp only [hne, ↓reduceIte]
              exact ihT ⟨f', ⟨vars, ⟨_, fb⟩⟩⟩ (Nat.lt_succ_self _) hfb
            · rename_i heq
              simp only [heq]
              rfl
      have hgal_ok : checkEnumVariantsLocalGaloisWf T discr vs = .ok () := by
        clear ih hlay hdty hvs hdiscr htags hev_ok hdisc_ok htags_ok
        induction vs with
        | nil => unfold checkEnumVariantsLocalGaloisWf; rfl
        | cons hd tl ihVs =>
          rcases hd with ⟨d, ⟨vty, vtagger⟩⟩
          conv at hgal => lhs; whnf
          split at hgal
          · rename_i ubytes inh hub hinh
            simp only [Bool.and_eq_true] at hgal
            rcases hgal with ⟨⟨htagDisj, hinhBr⟩, hgalTl⟩
            have hinh_eq : vty.isInhabited = inh := by
              clear hub htagDisj hinhBr hgalTl ihVs
              revert fuel' vty inh hinh
              prove_mono_inh_goal
            have hub_eq : vty.usedBytes T = ubytes := by
              clear hinh hinh_eq htagDisj hinhBr hgalTl ihVs
              induction fuel' generalizing vty ubytes with
              | zero => cases hub
              | succ fk ihU =>
                conv at hub => lhs; whnf
                cases vty with
                | Bool | Int _ | Ptr _ | Union _ _ _ _ | Slice _ | TraitObject _ =>
                  simp only [Option.some.injEq] at hub; subst hub; unfold Ty.usedBytes; rfl
                | PatternedPrim inner _ =>
                  dsimp only at hub; unfold Ty.usedBytes; exact ihU inner ubytes hub
                | Array elem count =>
                  dsimp only at hub
                  split at hub
                  · cases hub
                  · rename_i ebytes heb
                    simp only [Option.some.injEq] at hub; subst hub
                    unfold Ty.usedBytes; rw [ihU elem ebytes heb]; rfl
                | Tuple flds _ unsized =>
                  dsimp only at hub
                  unfold Ty.usedBytes
                  cases hu : unsized.isNone with
                  | false => rw [hu] at hub; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hub; subst hub; rfl
                  | true =>
                    rw [hu] at hub; simp only [↓reduceIte] at hub ⊢
                    induction flds generalizing ubytes with
                    | nil => simp only [List.foldr_nil, Option.some.injEq] at hub; subst hub; unfold tupleFieldsUsedBytes; rfl
                    | cons fhd ftl ihF =>
                      rcases fhd with ⟨foff, fty⟩
                      simp only [List.foldr_cons] at hub
                      unfold tupleFieldsUsedBytes
                      split at hub
                      · rename_i fb rb hfb hrb
                        simp only [Option.some.injEq] at hub; subst hub
                        rw [ihU fty fb hfb, ihF rb hrb]
                      · cases hub
                | Enum evars _ _ _ _ =>
                  cases evars with | mk eentries =>
                  dsimp only at hub
                  unfold Ty.usedBytes
                  induction eentries generalizing ubytes with
                  | nil => simp only [List.foldr_nil, Option.some.injEq] at hub; subst hub; unfold enumVariantsUsedBytes; rfl
                  | cons ehd etl ihE =>
                    rcases ehd with ⟨_, ⟨evty, evtag⟩⟩
                    simp only [List.foldr_cons] at hub
                    unfold enumVariantsUsedBytes
                    split at hub
                    · cases hub
                    · rename_i hevInh
                      have hev_eq : evty.isInhabited = false := by
                        clear ihU ihE hub
                        generalize hb : false = b at hevInh ⊢
                        clear hb
                        revert fk evty b hevInh
                        prove_mono_inh_goal
                      rw [hev_eq, ihE ubytes hub]; simp
                    · rename_i hevInh
                      have hev_eq : evty.isInhabited = true := by
                        clear ihU ihE hub
                        generalize hb : true = b at hevInh ⊢
                        clear hb
                        revert fk evty b hevInh
                        prove_mono_inh_goal
                      rw [hev_eq]; simp only [↓reduceIte]
                      split at hub
                      · rename_i vb rb hvb hrb
                        simp only [Option.some.injEq] at hub; subst hub
                        rw [ihU evty vb hvb, ihE rb hrb]
                      · cases hub
            unfold checkEnumVariantsLocalGaloisWf
            rw [hub_eq, hinh_eq]
            refine except_bind_eq_ok (wf_ok_of_isOk htagDisj) ?_
            cases inh with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact except_bind_eq_ok rfl (ihVs hgalTl)
            | true =>
              simp only [↓reduceIte] at hinhBr ⊢
              split at hinhBr
              · cases hinhBr
              · rename_i vscalars hvsOpt
                have hvs_eq : vty.validScalars T = vscalars := by
                  clear hub hinh htagDisj hgalTl ihVs hinh_eq hub_eq hinhBr
                  induction fuel' generalizing vty vscalars with
                  | zero => cases hvsOpt
                  | succ fk ihS =>
                    conv at hvsOpt => lhs; whnf
                    cases vty with
                    | Bool | Int _ | Ptr _ | Union _ _ _ _ | Slice _ | TraitObject _ =>
                      simp only [Option.some.injEq] at hvsOpt; subst hvsOpt; unfold Ty.validScalars; rfl
                    | PatternedPrim inner pat =>
                      dsimp only at hvsOpt
                      cases inner with
                      | Int ity =>
                        cases pat with
                        | PatternedInt niches =>
                          simp only [Option.some.injEq] at hvsOpt; subst hvsOpt
                          unfold Ty.validScalars; rfl
                        | PatternedPtrNonNull =>
                          unfold Ty.validScalars; exact ihS (.Int ity) vscalars hvsOpt
                      | Ptr a =>
                        cases pat with
                        | PatternedPtrNonNull =>
                          dsimp only at hvsOpt
                          unfold Ty.validScalars
                          by_cases hpsz : 0 < (Target.ptrSize T).raw
                          · simp only [hpsz, ↓reduceIte] at hvsOpt ⊢
                            split at hvsOpt
                            · cases hvsOpt
                            · rename_i ptrSc hptrSc
                              simp only [Option.some.injEq] at hvsOpt; subst hvsOpt
                              rw [ihS (.Ptr a) ptrSc hptrSc]
                          · simp only [hpsz, ↓reduceIte, Option.some.injEq] at hvsOpt ⊢
                            exact hvsOpt
                        | PatternedInt _ =>
                          unfold Ty.validScalars; exact ihS (.Ptr a) vscalars hvsOpt
                      | Bool | PatternedPrim _ _ | Tuple _ _ _ | Array _ _ | Slice _
                      | Union _ _ _ _ | Enum _ _ _ _ _ | TraitObject _ =>
                        unfold Ty.validScalars; exact ihS _ vscalars hvsOpt
                    | Array elem count =>
                      dsimp only at hvsOpt
                      split at hvsOpt
                      · cases hvsOpt
                      · rename_i esc hesc
                        simp only [Option.some.injEq] at hvsOpt; subst hvsOpt
                        unfold Ty.validScalars; rw [ihS elem esc hesc]; rfl
                    | Tuple flds _ unsized =>
                      dsimp only at hvsOpt
                      unfold Ty.validScalars
                      cases hu : unsized.isNone with
                      | false => rw [hu] at hvsOpt; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hvsOpt; subst hvsOpt; rfl
                      | true =>
                        rw [hu] at hvsOpt; simp only [↓reduceIte] at hvsOpt ⊢
                        induction flds generalizing vscalars with
                        | nil => simp only [List.foldr_nil, Option.some.injEq] at hvsOpt; subst hvsOpt; unfold tupleFieldsValidScalars; rfl
                        | cons fhd ftl ihF =>
                          rcases fhd with ⟨foff, fty⟩
                          simp only [List.foldr_cons] at hvsOpt
                          unfold tupleFieldsValidScalars
                          split at hvsOpt
                          · rename_i fs1 fs2 hfs1 hfs2
                            simp only [Option.some.injEq] at hvsOpt; subst hvsOpt
                            rw [ihS fty fs1 hfs1, ihF fs2 hfs2]
                          · cases hvsOpt
                    | Enum evars _ _ _ _ =>
                      cases evars with | mk eentries =>
                      dsimp only [Option.map] at hvsOpt
                      split at hvsOpt
                      · rename_i envs henvs
                        simp only [Option.some.injEq] at hvsOpt; subst hvsOpt
                        unfold Ty.validScalars
                        congr 1
                        induction eentries generalizing envs with
                        | nil => simp only [List.foldr_nil, Option.some.injEq] at henvs; subst henvs; unfold enumVariantsValidScalars; rfl
                        | cons ehd etl ihE =>
                          rcases ehd with ⟨_, ⟨evty, evtag⟩⟩
                          simp only [List.foldr_cons] at henvs
                          unfold enumVariantsValidScalars
                          split at henvs
                          · cases henvs
                          · rename_i hevInh
                            have hev_eq : evty.isInhabited = false := by
                              clear ihS ihE henvs
                              generalize hb : false = b at hevInh ⊢
                              clear hb
                              revert fk evty b hevInh
                              prove_mono_inh_goal
                            rw [hev_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
                            exact ihE envs henvs
                          · rename_i hevInh
                            have hev_eq : evty.isInhabited = true := by
                              clear ihS ihE henvs
                              generalize hb : true = b at hevInh ⊢
                              clear hb
                              revert fk evty b hevInh
                              prove_mono_inh_goal
                            rw [hev_eq]; simp only [↓reduceIte]
                            split at henvs
                            · rename_i vs1 rest hvs1 hrest
                              simp only [Option.some.injEq] at henvs; subst henvs
                              rw [ihS evty vs1 hvs1, ihE rest hrest]
                            · cases henvs
                      · cases hvsOpt
                rw [hvs_eq]
                have hdc_ok : checkDiscrComplete d (variantValidScalars vscalars vtagger) discr = .ok () := by
                  clear hub hinh htagDisj hgalTl ihVs hinh_eq hub_eq hvsOpt hvs_eq
                  with_unfolding_all
                    refine nat_fix_ind
                      (fun (q : (_ : Nat) ×' (_ : Int) ×' (_ : ScalarEnv) ×' Discriminator) =>
                        checkDiscrComplete q.2.1 q.2.2.1 q.2.2.2 = .ok ())
                      ?_ ⟨fuel', ⟨d, ⟨variantValidScalars vscalars vtagger, discr⟩⟩⟩ hinhBr
                  rintro ⟨f, ⟨exp, ⟨env, dc⟩⟩⟩ ihC hf
                  cases f with
                  | zero => cases hf
                  | succ f' =>
                    dsimp only at ihC hf ⊢
                    cases dc with
                    | Invalid => cases hf
                    | Known val =>
                      unfold checkDiscrComplete
                      exact ensureWfPure_of_eq_true hf _
                    | Branch off bty fb children =>
                      cases children with | mk entries =>
                      dsimp only at hf
                      cases hlk : lookupScalar env (off, bty.size) with
                      | none => rw [hlk] at hf; cases hf
                      | some uivs =>
                        rw [hlk] at hf
                        dsimp only at hf
                        simp only [Bool.and_eq_true] at hf
                        rcases hf with ⟨hch, hfb⟩
                        unfold checkDiscrComplete
                        rw [hlk]; dsimp only
                        have hch_ok : checkDiscrChildrenComplete exp env off bty uivs entries = .ok () := by
                          simp only [List.all_eq_true] at hch
                          have haux : ∀ cs, (∀ c ∈ cs, c ∈ entries) →
                              checkDiscrChildrenComplete exp env off bty uivs cs = .ok () := by
                            intro cs hsub
                            induction cs with
                            | nil => unfold checkDiscrChildrenComplete; rfl
                            | cons c rest ihCs =>
                              rcases c with ⟨⟨s, e⟩, child⟩
                              unfold checkDiscrChildrenComplete
                              have h1 := hch ⟨((s, e), child), hsub _ (List.Mem.head _)⟩ (List.mem_attach _ _)
                              dsimp only at h1 ⊢
                              split at h1
                              · rename_i hne
                                simp only [hne, ↓reduceIte]
                                exact except_bind_eq_ok (ihC ⟨f', ⟨exp, ⟨_, child⟩⟩⟩ (Nat.lt_succ_self _) h1)
                                  (ihCs (fun y hy => hsub y (List.Mem.tail _ hy)))
                              · rename_i heq
                                simp only [heq]
                                exact except_bind_eq_ok rfl (ihCs (fun y hy => hsub y (List.Mem.tail _ hy)))
                          exact haux entries (fun _ hx => hx)
                        refine except_bind_eq_ok hch_ok ?_
                        rw [map_attach_fst_eq] at hfb
                        split at hfb
                        · rename_i hne
                          simp only [hne, ↓reduceIte]
                          exact ihC ⟨f', ⟨exp, ⟨_, fb⟩⟩⟩ (Nat.lt_succ_self _) hfb
                        · rename_i heq
                          simp only [heq]
                          rfl
                exact except_bind_eq_ok hdc_ok (ihVs hgalTl)
          · cases hgal
      unfold Ty.checkWf
      exact except_bind_eq_ok (wf_ok_of_isOk hdty)
        (except_bind_eq_ok hev_ok
          (except_bind_eq_ok hdisc_ok
            (except_bind_eq_ok hgal_ok
              (except_bind_eq_ok htags_ok hlay))))

private theorem ord_then_eq_self' (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private theorem traitName_compare_eq_def' (a b : TraitName) :
    compare a b = compare a.raw.raw b.raw.raw := by
  cases a with | mk ra => cases ra with | mk ua =>
  cases b with | mk rb => cases rb with | mk ub =>
  change ((compare ua ub).then .eq).then .eq = compare ua ub
  rw [ord_then_eq_self', ord_then_eq_self']

private theorem traitName_eq_of_compare_eq' {a b : TraitName} (h : compare a b = .eq) : a = b := by
  rw [traitName_compare_eq_def'] at h
  have h2 := Std.LawfulEqOrd.eq_of_compare h
  cases a with | mk ra => cases ra with | mk ua =>
  cases b with | mk rb => cases rb with | mk ub =>
  dsimp only at h2
  subst h2; rfl

private theorem specMap_insert_entries_nil' {V : Type} (k : TraitName) (v : V) :
    ((SpecMap.mk ([] : List (TraitName × V))).insert k v).2.entries = [(k, v)] := rfl

private theorem specMap_insert_entries_cons' {V : Type} (ek : TraitName) (ev : V)
    (tl : List (TraitName × V)) (k : TraitName) (v : V) :
    ((SpecMap.mk ((ek, ev) :: tl)).insert k v).2.entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insert k v).2.entries := by
  unfold SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_insert_containsKey_inv' {V : Type}
    (m : SpecMap TraitName V) (k k' : TraitName) (v : V)
    (h : (m.insert k v).2.containsKey k' = true) :
    k = k' ∨ m.containsKey k' = true := by
  cases m with | mk es =>
  induction es with
  | nil =>
    simp only [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_nil', List.find?_cons] at h
    cases hck : compare k k' == .eq
    · simp [hck] at h
    · exact Or.inl (traitName_eq_of_compare_eq' (beq_iff_eq.mp hck))
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_cons'] at h ih ⊢
    cases hcmp : compare k ek with
    | lt =>
      rw [hcmp] at h
      simp only [List.find?] at h ⊢
      cases hck : compare k k' == .eq
      · simp [hck] at h; exact Or.inr h
      · exact Or.inl (traitName_eq_of_compare_eq' (beq_iff_eq.mp hck))
    | eq =>
      rw [hcmp] at h
      simp only [List.find?] at h ⊢
      have hk_eq := traitName_eq_of_compare_eq' hcmp
      cases hck : compare k k' == .eq
      · simp [hck] at h
        subst hk_eq
        exact Or.inr (by simp [hck, h])
      · exact Or.inl (traitName_eq_of_compare_eq' (beq_iff_eq.mp hck))
    | gt =>
      rw [hcmp] at h
      simp only [List.find?] at h ⊢
      cases hck : compare ek k' == .eq
      · simp [hck] at h
        rcases ih h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      · exact Or.inr rfl

/-- Every trait witnessed in `(bundleWitnessedProg bundle).traits` belongs to `prog.traits`
    under the `.DynTrait`, `.VTablePtr`, and `.VTable` hypotheses of `BundlePolyTysWf`. -/
theorem bundleWitnessedProg_traitsSub (prog : Program) (bundle : PolyBundle)
    (hdyn : ∀ tid assocs isFreeze isUnpin {assocTraitArgs},
      PolyTyDef.DynTrait tid assocs isFreeze isUnpin assocTraitArgs ∈ bundle.polyTypes.toList →
      prog.traits.containsKey ⟨mkName tid⟩ = true)
    (hvt : ∀ tid, PolyTyDef.VTablePtr tid ∈ bundle.polyTypes.toList →
      prog.traits.containsKey ⟨mkName tid⟩ = true)
    (hadt : ∀ adt tid, adt ∈ bundle.adts.toList →
      adt.ptrMetadata = some (.VTable tid) → prog.traits.containsKey ⟨mkName tid⟩ = true) :
    ProgramTraitsSub (bundleWitnessedProg bundle) prog := by
  let Sub (m : SpecMap TraitName (SpecSet TraitMethodName)) : Prop :=
    ∀ tn, m.containsKey tn = true → prog.traits.containsKey tn = true
  have hins : ∀ m k, Sub m → prog.traits.containsKey k = true →
      Sub (m.insert k SpecSet.empty).2 := by
    intro m k hm hk tn htn
    rcases specMap_insert_containsKey_inv' m k tn SpecSet.empty htn with rfl | hold
    · exact hk
    · exact hm tn hold
  unfold bundleWitnessedProg
  simp only [Id.run, bind, pure, ← Array.forIn_toList]
  have h1 : Sub (Id.run (forIn bundle.polyTypes.toList SpecMap.empty fun pty traitsMap =>
      match pty with
      | .DynTrait tid .. | .VTablePtr tid => pure (.yield (traitsMap.insert ⟨mkName tid⟩ SpecSet.empty).2)
      | _ => pure (.yield traitsMap))) := by
    have hloop : ∀ (xs : List PolyTyDef) (m : SpecMap TraitName (SpecSet TraitMethodName)),
        (∀ p ∈ xs, p ∈ bundle.polyTypes.toList) → Sub m →
        Sub (Id.run (forIn xs m fun pty traitsMap =>
          match pty with
          | .DynTrait tid .. | .VTablePtr tid => pure (.yield (traitsMap.insert ⟨mkName tid⟩ SpecSet.empty).2)
          | _ => pure (.yield traitsMap))) := by
      intro xs
      induction xs with
      | nil => intro m _ hm; exact hm
      | cons x tl ih =>
        intro m hsub hm
        simp only [List.forIn_cons, Id.run, bind, pure]
        have hx := hsub x (List.Mem.head _)
        have htl := fun p hp => hsub p (List.Mem.tail _ hp)
        cases x with
        | DynTrait tid a f u _ => exact ih _ htl (hins m _ hm (hdyn tid a f u hx))
        | VTablePtr tid => exact ih _ htl (hins m _ hm (hvt tid hx))
        | _ => exact ih _ htl hm
    exact hloop bundle.polyTypes.toList SpecMap.empty (fun _ h => h)
      (fun tn h => by simp [SpecMap.empty, SpecMap.containsKey, SpecMap.get] at h)
  have h2 : ∀ (xs : List PolyAdtDecl) (m : SpecMap TraitName (SpecSet TraitMethodName)),
      (∀ a ∈ xs, a ∈ bundle.adts.toList) → Sub m →
      Sub (Id.run (forIn xs m fun adt traitsMap =>
        match adt.ptrMetadata with
        | some (.VTable tid) => pure (.yield (traitsMap.insert ⟨mkName tid⟩ SpecSet.empty).2)
        | _ => pure (.yield traitsMap))) := by
    intro xs
    induction xs with
    | nil => intro m _ hm; exact hm
    | cons a tl ih =>
      intro m hsub hm
      simp only [List.forIn_cons, Id.run, bind, pure]
      have ha := hsub a (List.Mem.head _)
      have htl := fun x hx => hsub x (List.Mem.tail _ hx)
      cases hpm : a.ptrMetadata with
      | none => exact ih _ htl hm
      | some pm =>
        cases pm with
        | VTable tid => exact ih _ htl (hins m _ hm (hadt a tid ha hpm))
        | _ => exact ih _ htl hm
  exact h2 bundle.adts.toList _ (fun _ h => h) h1

private theorem size_eq_of_beq_local {a b : Size} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Size.mk (Nat.eq_of_beq_eq_true h)

private theorem align_eq_of_beq_local {a b : Align} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Align.mk (Nat.eq_of_beq_eq_true h)

private theorem traitName_eq_of_beq_local {a b : TraitName} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 => cases r1 with | mk u1 =>
  cases b with | mk r2 => cases r2 with | mk u2 =>
  have h' : (u1 == u2) = true := h
  rw [beq_iff_eq] at h'; subst h'; rfl

private theorem option_align_eq_of_beq_local {a b : Option Align} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact congrArg some (align_eq_of_beq_local h)

private theorem tupleHeadLayout_eq_of_beq_local {a b : TupleHeadLayout} (h : (a == b) = true) : a = b := by
  cases a with | mk e1 a1 p1 =>
  cases b with | mk e2 a2 p2 =>
  change MiniRust.instBEqTupleHeadLayout.beq ⟨e1, a1, p1⟩ ⟨e2, a2, p2⟩ = true at h
  unfold MiniRust.instBEqTupleHeadLayout.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨he, ha, hp⟩
  rw [size_eq_of_beq_local he, align_eq_of_beq_local ha, option_align_eq_of_beq_local hp]

private theorem layoutStrategy_eq_of_beq_local {a b : LayoutStrategy} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized s1 a1 =>
    cases b with
    | Sized s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq_local h.1, align_eq_of_beq_local h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h
  | Slice s1 a1 =>
    cases b with
    | Slice s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq_local h.1, align_eq_of_beq_local h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h
  | TraitObject t1 =>
    cases b with
    | TraitObject t2 => exact congrArg LayoutStrategy.TraitObject (traitName_eq_of_beq_local h)
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [tupleHeadLayout_eq_of_beq_local h.1, ih h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h

theorem opt_layout_eq_of_bne_false {o : Option LayoutStrategy} {l : LayoutStrategy}
    (h : (o != some l) = false) : o = some l := by
  cases o with
  | none => cases h
  | some l0 =>
    change (!(l0 == l)) = false at h
    exact congrArg some (layoutStrategy_eq_of_beq_local (bool_eq_true_of_not_eq_false h))

end LLBC.Poly
