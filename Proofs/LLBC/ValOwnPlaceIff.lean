import Proofs.LLBC.ValOwnLaws

/-!
# Place-to-Value Ownership Bridge (`LLBC/ValOwnPlaceIff.lean`)

Proves `evalTyAppPreds_ownPlace_iff_ownVal` and `ownValPlace_iff_ownVal`,
completing the place-to-value ownership bridge started in `LLBC/ValOwnLaws.lean`.
-/

namespace LLBC

local stepindex Nat

open Iris Iris.BI Iris.ProofMode Specr MiniRust MiniRust.Poly MiniRust.Iris

section OwnPlaceIffOwnVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [Target T] in
private theorem match_clean_val_place (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (p : MrPlace) (A D : IProp GF) :
    (match (match v with | .bot => some A | .loanMut ℓ => some iprop(ℓ ↦addr p) | .loanShr ℓ _ => some iprop(ℓ ↦addr p) | _ => none) with
     | some P => P | none => D) = D := by
  cases v <;> simp_all

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem match_clean_val_noAddr (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (A D : IProp GF) :
    (match (match v with | .bot | .loanMut _ | .loanShr _ _ => some A | _ => none) with
     | some P => P | none => D) = D := by
  cases v <;> simp_all

local macro "clean_outer_loan" hno:ident hbot:ident : tactic =>
  `(tactic| (
    split
    { rename_i heq_ol
      split at heq_ol
      { simp [LLBCVal.hasNoBot] at $hbot:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { cases heq_ol } }
    try dsimp only))

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_bind_ok_laws {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_ite_throw_ok_laws {α : Type _} {c : Bool} {msg : String}
    {k : Except String α} {v : α}
    (h : (if c = true then do let _ ← (throw msg : Except String Unit); k else k) = .ok v) : k = .ok v := by
  cases hc : c
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact h
  · simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

section BuildEntrySpecHelpers

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_ite_throw_ok {α : Type _} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : (if c = true then match (throw msg : Except String Unit) with
            | .error err => .error err
            | .ok _ => k
          else k) = .ok x) : k = .ok x := by
  cases c
  · simpa using h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_letFun_ok {α β : Type _} {v : α} {f : α → Except String β} {res : β}
    (h : (have x := v; f x) = .ok res) : f v = .ok res := h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_app_unit_letFun_ok {α β : Type _} {v : α} {f : α → Except String β} {res : β}
    (h : (fun _ : Unit => have x := v; f x) () = .ok res) : f v = .ok res := h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_have_jp_ite_throw_ok {β : Type _} {c : Bool} {msg : String}
    {k : Unit → Except String β} {res : β}
    (h : (have __do_jp : Unit → Except String β := k
          if c = true then (do let __r ← throw msg; __do_jp __r) else __do_jp ()) = .ok res) :
    k () = .ok res := by
  cases c
  · exact h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_app_unit_have_jp_ite_throw_ok {β : Type _} {c : Bool} {msg : String}
    {k : Unit → Except String β} {res : β}
    (h : (fun _ : Unit =>
          have __do_jp : Unit → Except String β := k
          if c = true then (do let __r ← throw msg; __do_jp __r) else __do_jp ()) () = .ok res) :
    k () = .ok res := by
  cases c
  · exact h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_ite_false_ok {β : Type _} {c : Bool} {t f : Except String β} {res : β}
    (hc : c = false) (h : (if c = true then t else f) = .ok res) : f = .ok res := by
  subst hc; exact h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_ite_true_ok {β : Type _} {c : Bool} {t f : Except String β} {res : β}
    (hc : c = true) (h : (if c = true then t else f) = .ok res) : t = .ok res := by
  subst hc; exact h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_app_unit_ite_false_ok {β : Type _} {c : Bool} {t f : Except String β} {res : β}
    (hc : c = false) (h : (fun _ : Unit => if c = true then t else f) () = .ok res) : f = .ok res := by
  subst hc; exact h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_ite_split_ok {β : Type _} {c : Bool} {t f : Except String β} {res : β}
    (h : (if c = true then t else f) = .ok res) :
    (c = true ∧ t = .ok res) ∨ (c = false ∧ f = .ok res) := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_box_match_ok {β : Type _} {ty : Ty} {arg0? : Option ResolvedTy}
    {f : PointeeInfo → ResolvedTy → Except String β} {m1 : String} {m2 : Ty → String} {res : β}
    (h : (match ty, arg0? with
          | .Ptr (.Box innerPi), some rInner => f innerPi rInner
          | .Ptr (.Box _), none => throw m1
          | other, _ => throw (m2 other)) = .ok res) :
    ∃ innerPi rInner, ty = .Ptr (.Box innerPi) ∧ arg0? = some rInner ∧ f innerPi rInner = .ok res := by
  cases ty with
  | Ptr pt => cases pt with
    | Box innerPi => cases arg0? with
      | none => simp [throw, throwThe, MonadExceptOf.throw] at h
      | some rInner => exact ⟨innerPi, rInner, rfl, rfl, h⟩
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_app_unit_ok {β : Type _} {x : Except String β} {res : β}
    (h : (fun _ : Unit => x) () = .ok res) : x = .ok res := h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_app_unit_bind_ok {ε α β : Type _} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : (fun _ : Unit => x >>= f) () = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_bind_throw_jp_false {α β : Type _} {msg : String}
    {jp : α → Except String β} {res : β}
    (h : (do let r ← (throw msg : Except String α); jp r) = .ok res) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem buildEntrySpec?_r_eq_nonpo {bundle : PolyBundle}
    {entry : OracleEntry} {spec : AdtReprSpec} {r : ResolvedTy} {pi : PointeeInfo}
    (hpo : entry.pointeeOnly = false)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r))
    (hpi : entry.pointeeInfo = some pi) :
    r = { ty := entry.monoTy, pointee := pi, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? } := by
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  obtain ⟨⟨⟩, _, hspec⟩ := except_app_unit_bind_ok hspec
  cases hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) with
  | none =>
    rw [hfind] at hspec
    simp [throw, throwThe, MonadExceptOf.throw] at hspec
  | some adt =>
    rw [hfind] at hspec
    replace hspec := except_app_unit_ok (except_have_jp_ite_throw_ok hspec)
    rw [hpi] at hspec
    replace hspec := except_have_jp_ite_throw_ok hspec
    replace hspec := except_app_unit_letFun_ok hspec
    replace hspec := except_have_jp_ite_throw_ok hspec
    replace hspec := except_app_unit_letFun_ok hspec
    replace hspec := except_letFun_ok hspec
    cases hbox : adt.isBox with
    | true =>
      replace hspec := except_ite_true_ok hbox hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      obtain ⟨env, _, hspec⟩ := except_app_unit_bind_ok hspec
      obtain ⟨⟨⟩, _, hspec⟩ := except_bind_ok_laws hspec
      cases hrty : entry.monoTy with
      | Ptr pt =>
        cases pt with
        | Box innerPi =>
          cases harg0 : env.tyArgs[0]? with
          | none =>
            rw [hrty, harg0] at hspec
            exact False.elim (except_bind_throw_jp_false hspec)
          | some rInner =>
            rw [hrty, harg0] at hspec
            replace hspec := except_have_jp_ite_throw_ok hspec
            cases harg1 : env.tyArgs[1]? with
            | none =>
              rw [harg1] at hspec
              replace hspec := except_app_unit_ok hspec
              replace hspec := except_have_jp_ite_throw_ok hspec
              replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
              simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hspec
              exact hspec.2.symm
            | some rAlloc =>
              rw [harg1] at hspec
              replace hspec := except_app_unit_letFun_ok hspec
              replace hspec := except_have_jp_ite_throw_ok hspec
              replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
              replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
              replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
              simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hspec
              exact hspec.2.symm
        | _ =>
          rw [hrty] at hspec
          exact False.elim (except_bind_throw_jp_false hspec)
      | _ =>
        rw [hrty] at hspec
        exact False.elim (except_bind_throw_jp_false hspec)
    | false =>
      replace hspec := except_ite_false_ok hbox hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_app_unit_letFun_ok hspec
      replace hspec := except_letFun_ok hspec
      replace hspec := except_letFun_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_app_unit_letFun_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
      replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
      replace hspec := except_app_unit_ite_false_ok hpo hspec
      obtain ⟨env, _, hrest⟩ := except_bind_ok_laws hspec
      obtain ⟨⟨⟩, _, hrest⟩ := except_bind_ok_laws hrest
      cases hk : adt.kind with
      | Struct fields =>
        rw [hk] at hrest
        replace hrest := except_letFun_ok hrest
        obtain ⟨_, _, hrest⟩ := except_bind_ok_laws hrest
        obtain ⟨w, hw, hret⟩ := except_bind_ok_laws hrest
        replace hw := except_letFun_ok hw
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        obtain ⟨_, _, hret2⟩ := except_bind_ok_laws hret
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
        exact hret2.2.symm
      | Union fields =>
        rw [hk] at hrest
        replace hrest := except_letFun_ok hrest
        obtain ⟨_, _, hrest⟩ := except_bind_ok_laws hrest
        obtain ⟨w, hw, hret⟩ := except_bind_ok_laws hrest
        replace hw := except_letFun_ok hw
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        obtain ⟨_, _, hret2⟩ := except_bind_ok_laws hret
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
        exact hret2.2.symm
      | Enum variants =>
        rw [hk] at hrest
        replace hrest := except_letFun_ok hrest
        replace hrest := except_letFun_ok hrest
        replace hrest := except_letFun_ok hrest
        obtain ⟨_, _, hrest⟩ := except_bind_ok_laws hrest
        obtain ⟨w, hw, hret⟩ := except_bind_ok_laws hrest
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        obtain ⟨_, _, hret2⟩ := except_bind_ok_laws hret
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
        exact hret2.2.symm
      | Opaque =>
        rw [hk] at hrest
        replace hrest := except_letFun_ok hrest
        rcases except_ite_split_ok hrest with ⟨_, hrest⟩ | ⟨_, hrest⟩
        · cases harg0 : env.tyArgs[0]? with
          | none =>
            rw [harg0] at hrest
            simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
          | some inner =>
            rw [harg0] at hrest
            replace hrest := except_have_jp_ite_throw_ok hrest
            replace hrest := except_app_unit_letFun_ok hrest
            obtain ⟨w, hw, hret⟩ := except_bind_ok_laws hrest
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
            subst hw
            obtain ⟨_, _, hret2⟩ := except_bind_ok_laws hret
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
            exact hret2.2.symm
        · cases hpp : adt.isPhantomPinned with
          | false =>
            simp [hpp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
          | true =>
            rw [hpp] at hrest
            obtain ⟨w, hw, hret⟩ := except_bind_ok_laws hrest
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
            subst hw
            obtain ⟨_, _, hret2⟩ := except_bind_ok_laws hret
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
            exact hret2.2.symm
      | Alias inner =>
        rw [hk] at hrest
        replace hrest := except_letFun_ok hrest
        simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem enum_forIn_eq_mapM_laws {α : Type}
    (bundle : PolyBundle) (env : MonoEnv)
    (exFn : (String × Int × List PolyTyId) → List ResolvedTy → List α)
    (variants : List (String × Int × List PolyTyId))
    (accVars : List (Int × List ResolvedTy)) (accEx : List α)
    (resVars : List (Int × List ResolvedTy)) (resEx : List α)
    (h : forIn (m := Except String) variants (accVars, accEx)
      (fun (x : String × Int × List PolyTyId)
           (__s : List (Int × List ResolvedTy) × List α) => do
        let rFs ← x.2.snd.mapM (resolvePoly? T bundle env)
        Pure.pure (ForInStep.yield (__s.fst ++ [(x.2.fst, rFs)], __s.snd ++ exFn x rFs)))
      = (.ok (resVars, resEx) : Except String _)) :
    ∃ vs, variants.mapM (m := Except String)
      (fun ((_, disc, fs) : String × Int × List PolyTyId) => do
        let rFs ← fs.mapM (resolvePoly? T bundle env)
        Pure.pure (disc, rFs)) = .ok vs ∧ resVars = accVars ++ vs := by
  induction variants generalizing accVars accEx with
  | nil =>
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], rfl, by simpa using h.1.symm⟩
  | cons hd tl ih =>
    rcases hd with ⟨vn, disc, fs⟩
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hmap : fs.mapM (resolvePoly? T bundle env) with
    | error e => simp [hmap] at h
    | ok rFs =>
      simp only [hmap, Pure.pure, Except.pure] at h
      obtain ⟨vs, hvs, hres⟩ := ih _ _ h
      refine ⟨(disc, rFs) :: vs, ?_, by simpa [List.append_assoc] using hres⟩
      simp only [List.mapM_cons, bind, Except.bind, hmap, Pure.pure, Except.pure] at hvs ⊢
      rw [hvs]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem buildEntrySpec?_struct_eq_laws {bundle : PolyBundle}
    {entry : OracleEntry} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {spec : AdtReprSpec} {r0 : ResolvedTy}
    (hadt : findAdt? bundle entry.declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hpo : entry.pointeeOnly = false)
    (hkind : adt.kind = .Struct fields)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r0))
    (hpi : entry.pointeeInfo = some r0.pointee) :
    ∃ entryEnv rFields,
      buildEntryEnv? T bundle.withFreshClosures entry = .ok entryEnv ∧
      fields.mapM (resolvePoly? T bundle.withFreshClosures entryEnv) = .ok rFields ∧
      spec = .struct rFields adt.repr (adt.isUnsafeCell || adt.isUnsafePinned)
        adt.isPhantomPinned ((adt.name == "Tuple0") || (adt.name == "()")) := by
  have hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) = some adt := by
    unfold findAdt? at hadt
    cases hf : bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt
    | some a => simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt; subst hadt; exact hf
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  obtain ⟨⟨⟩, _, hspec⟩ := except_app_unit_bind_ok hspec
  rw [hfind] at hspec
  replace hspec := except_app_unit_ok (except_have_jp_ite_throw_ok hspec)
  rw [hpi] at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_ite_false_ok hnotBox hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_ite_false_ok hpo hspec
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_laws hspec
  obtain ⟨⟨⟩, _, hrest⟩ := except_bind_ok_laws hrest
  rw [hkind] at hrest
  replace hrest := except_letFun_ok hrest
  obtain ⟨rFields, hmap, hret⟩ := except_bind_ok_laws hrest
  obtain ⟨w, hw, hret2⟩ := except_bind_ok_laws hret
  replace hw := except_letFun_ok hw
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
  obtain ⟨_, _, hret3⟩ := except_bind_ok_laws hret2
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret3
  refine ⟨entryEnv, rFields, hbuild, hmap, ?_⟩
  rw [← hw] at hret3
  exact hret3.1.symm

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem buildEntrySpec?_union_eq_laws {bundle : PolyBundle}
    {entry : OracleEntry} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {spec : AdtReprSpec} {r0 : ResolvedTy}
    (hadt : findAdt? bundle entry.declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hpo : entry.pointeeOnly = false)
    (hkind : adt.kind = .Union fields)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r0))
    (hpi : entry.pointeeInfo = some r0.pointee) :
    ∃ entryEnv rFields,
      buildEntryEnv? T bundle.withFreshClosures entry = .ok entryEnv ∧
      fields.mapM (resolvePoly? T bundle.withFreshClosures entryEnv) = .ok rFields ∧
      spec = .union rFields adt.repr adt.isPhantomPinned := by
  have hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) = some adt := by
    unfold findAdt? at hadt
    cases hf : bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt
    | some a => simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt; subst hadt; exact hf
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  obtain ⟨⟨⟩, _, hspec⟩ := except_app_unit_bind_ok hspec
  rw [hfind] at hspec
  replace hspec := except_app_unit_ok (except_have_jp_ite_throw_ok hspec)
  rw [hpi] at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_ite_false_ok hnotBox hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_ite_false_ok hpo hspec
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_laws hspec
  obtain ⟨⟨⟩, _, hrest⟩ := except_bind_ok_laws hrest
  rw [hkind] at hrest
  replace hrest := except_letFun_ok hrest
  obtain ⟨rFields, hmap, hret⟩ := except_bind_ok_laws hrest
  obtain ⟨w, hw, hret2⟩ := except_bind_ok_laws hret
  replace hw := except_letFun_ok hw
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
  obtain ⟨_, _, hret3⟩ := except_bind_ok_laws hret2
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret3
  refine ⟨entryEnv, rFields, hbuild, hmap, ?_⟩
  rw [← hw] at hret3
  exact hret3.1.symm

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem buildEntrySpec?_enum_eq_laws {bundle : PolyBundle}
    {entry : OracleEntry} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)}
    {spec : AdtReprSpec} {r0 : ResolvedTy}
    (hadt : findAdt? bundle entry.declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hpo : entry.pointeeOnly = false)
    (hkind : adt.kind = .Enum variants)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r0))
    (hpi : entry.pointeeInfo = some r0.pointee) :
    ∃ entryEnv rVars,
      buildEntryEnv? T bundle.withFreshClosures entry = .ok entryEnv ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (resolvePoly? T bundle.withFreshClosures entryEnv)
        Pure.pure (disc, rFs)) = .ok rVars ∧
      spec = .enum rVars adt.repr adt.isPhantomPinned adt.enumDiscrTy := by
  have hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) = some adt := by
    unfold findAdt? at hadt
    cases hf : bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt
    | some a => simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt; subst hadt; exact hf
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  obtain ⟨⟨⟩, _, hspec⟩ := except_app_unit_bind_ok hspec
  rw [hfind] at hspec
  replace hspec := except_app_unit_ok (except_have_jp_ite_throw_ok hspec)
  rw [hpi] at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_ite_false_ok hnotBox hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_ite_false_ok hpo hspec
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_laws hspec
  obtain ⟨⟨⟩, _, hrest⟩ := except_bind_ok_laws hrest
  rw [hkind] at hrest
  replace hrest := except_letFun_ok hrest
  replace hrest := except_letFun_ok hrest
  replace hrest := except_letFun_ok hrest
  obtain ⟨⟨rVars, _⟩, hfor, hret⟩ := except_bind_ok_laws hrest
  obtain ⟨_, hmap, rfl⟩ :=
    enum_forIn_eq_mapM_laws bundle.withFreshClosures entryEnv _ variants [] [] rVars _ hfor
  obtain ⟨w, hw, hret2⟩ := except_bind_ok_laws hret
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hw
  obtain ⟨_, _, hret3⟩ := except_bind_ok_laws hret2
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret3
  refine ⟨entryEnv, rVars, hbuild, hmap, ?_⟩
  rw [← hw] at hret3
  exact hret3.1.symm

end BuildEntrySpecHelpers

private theorem forIn_zipIdx_resolvePoly_strip_err
    {env : MonoEnv} (adt : PolyAdtDecl) (allowPo needSelfTrees needNiche : Bool)
    (errHandler : String → List ResolvedTy → Except String (ForInStep (List ResolvedTy)))
    (herr : ∀ e acc, ∃ e', errHandler e acc = .error e') :
    ∀ (xs : List (PolyTyId × Nat)) (acc res : List ResolvedTy),
      (forIn xs acc fun (t, idx) acc =>
        match MiniRust.Poly.resolvePoly? T pc.bundle env t
            (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche with
        | .ok r => (Pure.pure r : Except String ResolvedTy) >>= fun v =>
            Pure.pure (ForInStep.yield (acc ++ [v]))
        | .error err => errHandler err acc) = Except.ok res →
      (forIn xs acc fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche
        return ForInStep.yield (acc ++ [rArg])) = Except.ok res
  | [], acc, res, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor ⊢
    exact hfor
  | (t, idx) :: xs, acc, res, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor ⊢
    cases hr : MiniRust.Poly.resolvePoly? T pc.bundle env t
        (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche with
    | error err =>
      simp only [hr] at hfor
      obtain ⟨e', he'⟩ := herr err acc
      simp only [he'] at hfor
      cases hfor
    | ok r1 =>
      simp only [hr] at hfor ⊢
      exact forIn_zipIdx_resolvePoly_strip_err adt allowPo needSelfTrees needNiche errHandler herr xs (acc ++ [r1]) res hfor

private theorem forIn_zipIdx_to_resolveList_laws
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (adt : PolyAdtDecl) (needSelfTrees : Bool) :
    ∀ (xs : List PolyTyId) (off : Nat) (acc res : List ResolvedTy),
      (forIn (xs.zipIdx off) acc fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok res →
      ∃ ys, res = acc ++ ys ∧
        TyApp.resolveList? T pc κ ((xs.zipIdx off).map (fun (tid, idx) =>
          let nst := needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)
          TyApp.polyWith nst tid tyApps cArgs trArgs)) true 64 = .ok ys
  | [], _off, acc, res, hfor => by
    simp only [List.zipIdx] at hfor
    have : acc = res := by simpa [Pure.pure, Except.pure] using hfor
    exact ⟨[], by simp [this], rfl⟩
  | t :: xs, off, acc, res, hfor => by
    simp only [List.zipIdx_cons, List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true)) true with
    | error err => simp only [hr1] at hfor; cases hfor
    | ok r1 =>
      simp only [hr1] at hfor
      have hr1_po := resolvePoly?_allowPo_mono_gen 63
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off)
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true)) true r1 hr1
      have hr1_64 := hFuel.up63 hr1_po
      have hhead : TyApp.resolve? T pc κ
          (TyApp.polyWith (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true))
            t tyApps cArgs trArgs) true 64 = .ok r1 := by
        rw [TyApp.resolve?_polyWith pc κ _ t tyApps cArgs trArgs true 64, hlist]
        dsimp only [bind, Except.bind]; rw [htrs]; exact hr1_64
      obtain ⟨ys, hres, htail⟩ :=
        forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt needSelfTrees xs (off + 1) (acc ++ [r1]) res hfor
      refine ⟨r1 :: ys, ?_, ?_⟩
      · simp [hres, List.append_assoc]
      · simp only [List.zipIdx_cons, List.map_cons, TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure]
        rw [hhead, htail]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ite_true_eq_laws {α : Type _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ite_false_eq_laws {α : Type _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolveConstsAndTraitsLocal_length
    {env : MonoEnv} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    rTraits.length = trArgs.length :=
  (resolveConstsAndTraits_traitRefs_inv h).1

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_adt_entry_direct
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 : List ResolvedTy) (mConsts63 : List Int) (rTraits63 : List ResolvedTraitRef)
      (entry : OracleEntry) (spec : AdtReprSpec),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 ∧
      (∀ r ∈ rTys63, r.isCycleStub = false) ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      entry ∈ pc.bundle.oracle.entries ∧
      entry.matchesKeyDestructCompat declId (rTys63.map (·.ty)) mConsts63 (rTys63.map (·.pointee))
        rTraits63 (rTys63.map (·.isPointeeOnly))
        (normNicheTrees (rTys63.map (·.nicheTree)))
        (normDynAssocs (rTys63.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
        (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
        (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) = true ∧
      entry.declId = declId ∧
      entry.pointeeOnly = false ∧
      entry.pointeeInfo = some rty.pointee ∧
      entry.monoTy = rty.ty ∧
      buildEntrySpec? T pc.bundle entry = .ok (spec,
        { ty := rty.ty, pointee := rty.pointee,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) ∧
      AdtHasRepr T pc.env.prog spec
        { ty := rty.ty, pointee := rty.pointee,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
        pc.bundle.cEnumMinBytes := by
  unfold MiniRust.Poly.resolvePoly? at hpoly
  rw [hget] at hpoly
  dsimp only [bind, Except.bind] at hpoly
  obtain ⟨adt', hadt', hrest1⟩ := except_bind_ok_laws hpoly
  have hadtEq : adt' = adt := by rw [hadt] at hadt'; exact (Except.ok.inj hadt').symm
  cases hadtEq
  obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_laws hrest1
  obtain ⟨mConsts63, hmC, hrest3⟩ := except_bind_ok_laws hrest2
  obtain ⟨⟨rTraits63, _⟩, hforTr, hrest4⟩ := except_bind_ok_laws hrest3
  have hforT' : (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
      let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
        (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
      return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 := by
    refine forIn_zipIdx_resolvePoly_strip_err adt false needSelfTrees true _ ?_ tArgs.zipIdx [] rTys63 hforT
    intro e _acc
    by_cases hst : (e.startsWith "LayoutOracle missing entry" || e.startsWith "LayoutOracle entry for Adt ") = true
    · simp only [hst, ↓reduceIte]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨e, rfl⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact ⟨e, rfl⟩
  have hrTys_nc : ∀ r ∈ rTys63, r.isCycleStub = false := by
    have hgen : ∀ (xs : List (PolyTyId × Nat)) (acc res : List ResolvedTy),
        (∀ r ∈ acc, r.isCycleStub = false) →
        (forIn xs acc fun (t, idx) acc => do
          let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
            (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
          return ForInStep.yield (acc ++ [rArg])) = Except.ok res →
        ∀ r ∈ res, r.isCycleStub = false := by
      intro xs; induction xs with
      | nil =>
        intro acc res hacc hf
        simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf
        subst hf; exact hacc
      | cons p xs ih =>
        rcases p with ⟨t, idx⟩
        intro acc res hacc hf
        simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
        cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle env t
            (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true with
        | error err => simp only [hr1] at hf; cases hf
        | ok r1 =>
          simp only [hr1] at hf
          refine ih (acc ++ [r1]) res (fun x hx => ?_) hf
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hacc x hx
          · exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs henv_nc hr1
    exact hgen tArgs.zipIdx [] rTys63 (fun _ h => by cases h) hforT'
  have hct : resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) := by
    unfold resolveConstsAndTraitsLocal resolveConstsAndTraits
    simp only [bind, Except.bind, Pure.pure, Except.pure] at hmC hforTr ⊢
    rw [hmC]; dsimp only; rw [hforTr]
  have hOracleOk : ∃ entry,
      pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
          (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
          (normNicheTrees (rTys63.map (·.nicheTree)))
          (normDynAssocs (rTys63.map (·.dynAssocs)))
          (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
          (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
          (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) = some entry ∧
        entry.pointeeOnly = false ∧
        entry.pointeeInfo = some rty.pointee ∧
        entry.monoTy = rty.ty := by
    cases hk : adt.kind with
    | Alias inner => exact absurd hk (hnotAlias inner)
    | Struct _ | Union _ | Enum _ =>
      rw [hk] at hrest4; dsimp only at hrest4
      by_cases hunp : (((!adt.isPhantomPinned) && (!adt.isUnsafePinned)) &&
          (((adt.unpinRule == .Unknown) || (adt.unsafeUnpinRule == .Unknown)) ||
            ((!false) && (adt.freezeRule == .Unknown)))) = true
      · rw [ite_true_eq_laws hunp] at hrest4; cases hrest4
      · rw [ite_false_eq_laws hunp] at hrest4
        cases hlook : pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
            (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
            (normNicheTrees (rTys63.map (·.nicheTree)))
            (normDynAssocs (rTys63.map (·.dynAssocs)))
            (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
            (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
            (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) with
        | none =>
          rw [hlook] at hrest4; dsimp only at hrest4
          rw [ite_false_eq_laws hunp] at hrest4
          obtain ⟨_, _, hrest5⟩ := except_bind_ok_laws hrest4
          have hf61 : ((63 : Nat) ≥ 61) := by decide
          rw [ite_true_eq_laws hf61] at hrest5
          obtain ⟨_, _, hrest6⟩ := except_bind_ok_laws hrest5
          split at hrest6 <;> cases hrest6
        | some entry =>
          rw [hlook] at hrest4; dsimp only at hrest4
          cases hpo : entry.pointeeOnly with
          | true => rw [hpo] at hrest4; cases hrest4
          | false =>
            rw [hpo] at hrest4
            rw [ite_false_eq_laws (c := (false && !false) = true) Bool.noConfusion] at hrest4
            cases hpi : entry.pointeeInfo with
            | none => rw [hpi] at hrest4; cases hrest4
            | some pi =>
              rw [hpi] at hrest4; dsimp only [Pure.pure, Except.pure] at hrest4
              split at hrest4
              · simp only [Except.ok.injEq] at hrest4
                exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
              · split at hrest4
                · rename_i hfalse; cases hfalse
                · split at hrest4
                  · split at hrest4
                    · cases h5 : rTys63.head? <;> rw [h5] at hrest4 <;> simp only [Except.ok.injEq] at hrest4 <;>
                        exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                    · obtain ⟨_, _, h5⟩ := except_bind_ok_laws hrest4
                      simp only [Except.ok.injEq] at h5
                      exact ⟨entry, rfl, hpo, by rw [← h5]; exact hpi, by rw [← h5]⟩
                  · simp only [Except.ok.injEq] at hrest4
                    exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
    | Opaque =>
      rw [hk] at hrest4; dsimp only at hrest4
      by_cases hunp : (((!adt.isPhantomPinned) && (!adt.isUnsafePinned)) &&
          (((adt.unpinRule == .Unknown) || (adt.unsafeUnpinRule == .Unknown)) ||
            ((!true) && (adt.freezeRule == .Unknown)))) = true
      · rw [ite_true_eq_laws hunp] at hrest4; cases hrest4
      · rw [ite_false_eq_laws hunp] at hrest4
        cases hlook : pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
            (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
            (normNicheTrees (rTys63.map (·.nicheTree)))
            (normDynAssocs (rTys63.map (·.dynAssocs)))
            (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
            (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
            (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) with
        | none =>
          rw [hlook] at hrest4; dsimp only at hrest4
          rw [ite_false_eq_laws hunp] at hrest4
          obtain ⟨_, _, hrest5⟩ := except_bind_ok_laws hrest4
          have hf61 : ((63 : Nat) ≥ 61) := by decide
          rw [ite_true_eq_laws hf61] at hrest5
          rw [List.forIn_nil] at hrest5
          dsimp only [Pure.pure, Except.pure] at hrest5
          split at hrest5 <;> cases hrest5
        | some entry =>
          rw [hlook] at hrest4; dsimp only at hrest4
          cases hpo : entry.pointeeOnly with
          | true => rw [hpo] at hrest4; cases hrest4
          | false =>
            rw [hpo] at hrest4
            rw [ite_false_eq_laws (c := (false && !false) = true) Bool.noConfusion] at hrest4
            cases hpi : entry.pointeeInfo with
            | none => rw [hpi] at hrest4; cases hrest4
            | some pi =>
              rw [hpi] at hrest4; dsimp only [Pure.pure, Except.pure] at hrest4
              split at hrest4
              · simp only [Except.ok.injEq] at hrest4
                exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
              · split at hrest4
                · rename_i hfalse; cases hfalse
                · split at hrest4
                  · split at hrest4
                    · cases h5 : rTys63.head? <;> rw [h5] at hrest4 <;> simp only [Except.ok.injEq] at hrest4 <;>
                        exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                    · simp only [Except.ok.injEq] at hrest4
                      exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                  · simp only [Except.ok.injEq] at hrest4
                    exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
  rcases hOracleOk with ⟨entry, hlook, hpo, hpiEq, htyEq⟩
  have hpi : entry.pointeeInfo = some rty.pointee := hpiEq
  obtain ⟨hmem, hcompat⟩ := LLBC.Poly.oracle_lookup?_mem hlook
  obtain ⟨spec, r0, hspec, hrepr⟩ := pc.oracleValid.2 entry hmem
  have hr0 :
      r0 = { ty := entry.monoTy, pointee := rty.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? } :=
    buildEntrySpec?_r_eq_nonpo hpo hspec hpiEq
  subst hr0
  have hdeclId : entry.declId = declId := by
    unfold OracleEntry.matchesKeyDestructCompat at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
    exact hcompat.1.1.1.1.1.1.1.1.1.1.1
  refine ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT', hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, htyEq, ?_, ?_⟩
  · simpa [htyEq] using hspec
  · simpa [htyEq] using hrepr

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_struct_fields_direct
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {fields : List PolyTyId} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Struct fields)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 entryTys : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (sizedFields : List (Offset × Ty))
      (head : TupleHeadLayout) (unsizedField : Option Ty),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
        { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits }) = .ok rFields ∧
      (∀ fid ∈ fields, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) ∧
      rty.ty = .Tuple sizedFields head unsizedField ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = true → rty.pointee.freeze = false) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → rty.pointee.freeze = rFields.all (·.pointee.freeze)) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ :=
    resolvePoly?_adt_entry_direct henv_nc needSelfTrees hget hadt hnotAlias hpoly
  have hadtEntry : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rFields, hbuild, hmap, hspecEq⟩ :=
    buildEntrySpec?_struct_eq_laws hadtEntry hnotBox hpo hkind hspec hpiEq
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have htrNL_weak : !entry.resolvedTraitArgs.isEmpty = true ∨ entry.traitRefs = [] :=
    ((Bool.or_eq_true _ _).mp htrNL.1).imp_right List.isEmpty_iff.mp
  obtain ⟨rWs, _, henvEq⟩ := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL_weak hbuild
  rw [LLBC.Poly.mapM_except_congr (fun fid hfid =>
    htrNL.2 entryEnv hbuild fid (by rw [hkind]; exact hfid))] at hmap
  subst entryEnv
  rw [hspecEq] at hrepr
  obtain ⟨sizedFields, head, unsizedField, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_struct hrepr
  refine ⟨rTys63, _, mConsts63, rTraits63, entry.resolvedTraitArgs, rFields, sizedFields, head, unsizedField,
    hforT, hct, hmap, ?_, hinv.1, fun hu => ⟨(hinv.2.2.2.2.1 hu).1, (hinv.2.2.2.2.1 hu).2⟩,
    fun huc => (hinv.2.2.2.2.2.2.2.2.1 huc).1, hinv.2.2.2.2.2.2.2.2.2.1⟩
  intro fid hfid r₁ r₂ hr₁ hr₂
  exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hrTys_nc hcompat fid r₁ r₂
    (by rw [hkind]; exact hfid) hr₁ hr₂

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_enum_fields_direct
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 entryTys : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rVariants : List (Int × List ResolvedTy)) (vmap : SpecMap Int Variant)
      (discTy : IntType) (disc : Discriminator) (size : Size) (align : Align),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits })
        pure (disc, rFs)) = .ok rVariants ∧
      (∀ vn vd fs, (vn, vd, fs) ∈ variants → ∀ fid ∈ fs, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) ∧
      rty.ty = .Enum vmap discTy disc size align ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          vSized.length = rFs.length ∧
          ∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
      rty.pointee.freeze = rVariants.all (fun (_, fs) => fs.all (·.pointee.freeze)) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ :=
    resolvePoly?_adt_entry_direct henv_nc needSelfTrees hget hadt hnotAlias hpoly
  have hadtEntry : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rVariants, hbuild, hmap, hspecEq⟩ :=
    buildEntrySpec?_enum_eq_laws hadtEntry hnotBox hpo hkind hspec hpiEq
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have htrNL_weak : !entry.resolvedTraitArgs.isEmpty = true ∨ entry.traitRefs = [] :=
    ((Bool.or_eq_true _ _).mp htrNL.1).imp_right List.isEmpty_iff.mp
  obtain ⟨rWs, _, henvEq⟩ := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL_weak hbuild
  rw [LLBC.Poly.enum_variants_mapM_except_congr (fun vn vd fs hv fid hfid =>
    htrNL.2 entryEnv hbuild fid (by rw [hkind]; exact ⟨vn, vd, fs, hv, hfid⟩))] at hmap
  subst entryEnv
  rw [hspecEq] at hrepr
  obtain ⟨vmap, discTy, disc, size, align, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_enum hrepr
  refine ⟨rTys63, _, mConsts63, rTraits63, entry.resolvedTraitArgs, rVariants, vmap, discTy, disc, size, align,
    hforT, hct, hmap, ?_, hinv.1, fun d rFs hd => ?_, hinv.2.2.2.2.2.2.2.2.1⟩
  · intro vn vd fs hmem_v fid hfid r₁ r₂ hr₁ hr₂
    exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hrTys_nc hcompat fid r₁ r₂
      (by rw [hkind]; exact ⟨vn, vd, fs, hmem_v, hfid⟩) hr₁ hr₂
  · rcases hinv.2.2.2.2.2.2.1 d rFs hd with ⟨var, vSized, vHead, h1, h2, _, _, h5, h6, _⟩
    exact ⟨var, vSized, vHead, h1, h2, h5, h6⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem mapM_rel_of_pointwise {α β ε : Type _} {R : β → β → Prop}
    {f g : α → Except ε β} :
    ∀ {xs : List α} {rs₁ rs₂ : List β},
      xs.mapM f = .ok rs₁ →
      xs.mapM g = .ok rs₂ →
      (∀ x ∈ xs, ∀ a b, f x = .ok a → g x = .ok b → R a b) →
      rs₁.length = rs₂.length ∧ ∀ (i : Nat) (h1 : i < rs₁.length) (h2 : i < rs₂.length),
        R (rs₁[i]'h1) (rs₂[i]'h2)
  | [], rs₁, rs₂, h1, h2, _ => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | x :: xs, rs₁, rs₂, h1, h2, hagree => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h1 h2
    obtain ⟨a, ha, hrest1⟩ := except_bind_ok_laws h1
    obtain ⟨b, hb, hrest2⟩ := except_bind_ok_laws h2
    obtain ⟨rs1', has, hret1⟩ := except_bind_ok_laws hrest1
    obtain ⟨rs2', hbs, hret2⟩ := except_bind_ok_laws hrest2
    simp only [Except.ok.injEq] at hret1 hret2
    subst hret1; subst hret2
    have hab : R a b := hagree x (by simp) a b ha hb
    have hrest := mapM_rel_of_pointwise (R := R) has hbs (fun y hy => hagree y (by simp [hy]))
    refine ⟨by simp [hrest.1], fun i h1' h2' => ?_⟩
    cases i with
    | zero => exact hab
    | succ j => exact hrest.2 j (Nat.lt_of_succ_lt_succ h1') (Nat.lt_of_succ_lt_succ h2')

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem exists_getElem_error_of_mapM_error {α β ε : Type _}
    {g : α → Except ε β} :
    ∀ {xs : List α} {e : ε},
      xs.mapM g = .error e →
      ∃ (i : Nat) (hi : i < xs.length) (e' : ε), g (xs[i]'hi) = .error e'
  | [], e, h => by
    simp [List.mapM_nil, Pure.pure, Except.pure] at h
  | x :: xs, e, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hx : g x with
    | error e' => exact ⟨0, by simp, e', by simpa using hx⟩
    | ok b =>
      simp only [hx] at h
      cases hxs : xs.mapM g with
      | ok bs => simp [hxs] at h
      | error e' =>
        obtain ⟨j, hj, e'', hgj⟩ := exists_getElem_error_of_mapM_error hxs
        exact ⟨j + 1, Nat.succ_lt_succ hj, e'', by simpa using hgj⟩

private theorem evalOwnPlace_poly_error
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) {e : String}
    (herr : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [evalOwnPlace_poly κ Φ id tyApps cArgs trArgs γt p v aliasFuel]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, herr]
  iintro %h; cases h

private theorem concretizesApp_poly_error
    (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) {e : String}
    (herr : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e) :
    concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [concretizesApp_poly κ id tyApps cArgs trArgs v mv aliasFuel]; unfold concretizesPolyApp
  simp only [TyApp.polyWith_true, herr]
  iintro %h; cases h

private theorem evalOwnPlaceFieldList_poly_error
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (p : MrPlace) (sizedFields : List (Offset × Ty))
      (γt : LLBCThreadId) (vs : List LLBCVal) (i : Nat) (hi : i < fieldApps.length)
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {e : String},
      vs.length = fieldApps.length →
      sizedFields.length = fieldApps.length →
      fieldApps[i]'hi = .poly id tyApps cArgs trArgs →
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e →
      evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, _, _, hi, _, _, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, hsf, _, _ => by simp at hsf
  | _ :: _, _, _ :: _, _, [], _, _, _, _, _, _, _, hvs, _, _, _ => by simp at hvs
  | t :: ts, p, sf :: sfs, γt, v :: vs, 0, _, id, tyApps, cArgs, trArgs, e, _, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    subst hfa
    unfold evalOwnPlaceFieldList
    iintro ⟨Ht, _⟩
    iapply (evalOwnPlace_poly_error κ Φ γt (placeOffset p sf.1) v aliasFuel herr)
    iexact Ht
  | _ :: ts, p, _ :: sfs, γt, _ :: vs, j + 1, hi, id, tyApps, cArgs, trArgs, e, hvs, hsf, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa
    unfold evalOwnPlaceFieldList
    iintro ⟨_, Hrest⟩
    iapply (evalOwnPlaceFieldList_poly_error κ Φ aliasFuel ts p sfs γt vs j (Nat.lt_of_succ_lt_succ hi)
      (by simpa using hvs) (by simpa using hsf) hfa herr)
    iexact Hrest

private theorem concretizesList_poly_error
    (κ : InstCtx T GF pc sem) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
      (i : Nat) (hi : i < fieldApps.length)
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {e : String},
      vs.length = fieldApps.length →
      mvs.length = fieldApps.length →
      fieldApps[i]'hi = .poly id tyApps cArgs trArgs →
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e →
      concretizesList κ aliasFuel fieldApps vs mvs ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, hi, _, _, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, [], _, _, _, _, _, _, _, _, hvs, _, _, _ => by simp at hvs
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, hmvs, _, _ => by simp at hmvs
  | t :: ts, v :: vs, mv :: mvs, 0, _, id, tyApps, cArgs, trArgs, e, _, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    subst hfa
    unfold concretizesList
    iintro ⟨Ht, _⟩
    iapply (concretizesApp_poly_error κ v mv aliasFuel herr)
    iexact Ht
  | _ :: ts, _ :: vs, _ :: mvs, j + 1, hi, id, tyApps, cArgs, trArgs, e, hvs, hmvs, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa
    unfold concretizesList
    iintro ⟨_, Hrest⟩
    iapply (concretizesList_poly_error κ aliasFuel ts vs mvs j (Nat.lt_of_succ_lt_succ hi)
      (by simpa using hvs) (by simpa using hmvs) hfa herr)
    iexact Hrest

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mapM_resolvePoly_getElem
    {bundle : PolyBundle} (env : MonoEnv) :
    ∀ (fids : List PolyTyId) (rs : List ResolvedTy),
      fids.mapM (MiniRust.Poly.resolvePoly? T bundle env) = .ok rs →
      rs.length = fids.length ∧
      ∀ (i : Nat) (hi1 : i < fids.length) (hi2 : i < rs.length),
        MiniRust.Poly.resolvePoly? T bundle env (fids[i]'hi1) false 64 = .ok (rs[i]'hi2)
  | [], rs, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | fid :: fids', rs, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hr0 : MiniRust.Poly.resolvePoly? T bundle env fid false 64 with
    | error _ => simp [hr0] at h
    | ok r0 =>
      simp only [hr0] at h
      cases hrs : fids'.mapM (MiniRust.Poly.resolvePoly? T bundle env) with
      | error _ => simp [hrs] at h
      | ok rs' =>
        simp only [hrs, Except.ok.injEq] at h
        subst h
        have ih := mapM_resolvePoly_getElem env fids' rs' hrs
        refine ⟨by simp [ih.1], fun i hi1 hi2 => ?_⟩
        cases i with
        | zero => exact hr0
        | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem enum_variants_find_mapM
    {bundle : PolyBundle} (env : MonoEnv) (d : Int) (vn : String) (vd : Int) (vFields : List PolyTyId) :
    ∀ (variants : List (String × Int × List PolyTyId)) (rVariants : List (Int × List ResolvedTy)),
      variants.find? (fun (_, d', _) => d' == d) = some (vn, vd, vFields) →
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T bundle env)
        Pure.pure (disc, rFs)) = .ok rVariants →
      ∃ rFs, (d, rFs) ∈ rVariants ∧ vFields.mapM (MiniRust.Poly.resolvePoly? T bundle env) = .ok rFs
  | [], _, hf, _ => by simp at hf
  | (n, disc, fs) :: vs, rVariants, hf, hm => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hm
    cases hfs : fs.mapM (MiniRust.Poly.resolvePoly? T bundle env) with
    | error _ => simp [hfs] at hm
    | ok rFs =>
      simp only [hfs] at hm
      split at hm
      · cases hm
      · rename_i rRest hrest
        simp only [Except.ok.injEq] at hm
        subst hm
        dsimp only [List.find?] at hf
        cases heq : (disc == d) with
        | true =>
          simp only [heq] at hf; cases hf
          have hd : vd = d := beq_iff_eq.mp heq
          subst hd
          exact ⟨rFs, by simp, hfs⟩
        | false =>
          simp only [heq] at hf
          have hrest' : vs.mapM (fun (_, disc, fs) => do
              let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T bundle env)
              Pure.pure (disc, rFs)) = .ok rRest := by
            simpa only [bind, Except.bind, Pure.pure, Except.pure] using hrest
          obtain ⟨rFs', hmem, hmap'⟩ := enum_variants_find_mapM env d vn vd vFields vs rRest hf hrest'
          exact ⟨rFs', by simp [hmem], hmap'⟩

private theorem resolveList?_zip_mem_resolve?
    (κ : InstCtx T GF pc sem) :
    ∀ (ts : List TyApp) (rs : List ResolvedTy),
      TyApp.resolveList? T pc κ ts true 64 = .ok rs →
      ∀ a r, (a, r) ∈ ts.zip rs → TyApp.resolve? T pc κ a true 64 = .ok r
  | [], rs, h, _, _, hm => by simp at hm
  | t :: ts', rs, h, a, r, hm => by
    simp only [TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure] at h
    cases ht : TyApp.resolve? T pc κ t true 64 with
    | error _ => simp [ht] at h
    | ok r0 =>
      simp only [ht] at h
      cases hts : TyApp.resolveList? T pc κ ts' true 64 with
      | error _ => simp [hts] at h
      | ok rs' =>
        simp only [hts, Except.ok.injEq] at h
        subst h
        simp only [List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm'
        · exact ht
        · exact resolveList?_zip_mem_resolve? κ ts' rs' hts a r hm'

private theorem evalOwnPlace_struct_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (p : MrPlace) (γt : LLBCThreadId) (vs : List LLBCVal)
    (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (aliasFuel : Nat)
    (hwf_ty : Ty.Wf T pc.env.prog (.Tuple sizedFields head none))
    (hlen_sf : vs.length = sizedFields.length)
    (hlen_fa : vs.length = fieldApps.length)
    (hfields_iff : evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        ([∗list] f;mv ∈ sizedFields;mvs,
          live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
        concretizesList κ aliasFuel fieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel)) :
    (if tupleFieldsAligned T p sizedFields then
      iprop(∃ id off, place_meta T p (.Tuple sizedFields head none) id off ∗
        evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
     else
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none) ∗
        concretizesList κ aliasFuel fieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel)) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv (.Tuple sizedFields head none) ∗
        (match mv with
         | .Tuple mvs =>
           ⌜vs.length = fieldApps.length ∧ mvs.length = fieldApps.length⌝ ∗
             concretizesList κ aliasFuel fieldApps vs mvs ∗
             val_valid T pc.env (.Tuple mvs) (.Tuple sizedFields head none)
         | _ => ⌜False⌝) ∗
        (⌜vs.length = fieldApps.length⌝ ∗ evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel)) := by
  by_cases halign : tupleFieldsAligned T p sizedFields = true
  · simp only [halign, ↓reduceIte]
    have hsplit := fun mvs => live_place_pts_tuple_split (GF := GF) pc.env p (.own 1) mvs sizedFields head
      hwf_ty (tupleFieldsAligned_implies p sizedFields halign)
    isplit
    · iintro ⟨%id, %off, #Hm, Hfl, Hgaps⟩
      ihave Hfl' := hfields_iff.mp $$ Hfl
      icases Hfl' with ⟨%mvs, %hmvs, Hpts_f, Hc, Hna⟩
      ihave Hpts := (hsplit mvs).mpr $$ [Hm Hpts_f Hgaps]
      · iexists id, off; isplitr; · iexact Hm
        isplitr; · { ipureintro; omega }
        isplitl [Hpts_f]; · iexact Hpts_f
        · iexact Hgaps
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none)) $$ Hpts
      iexists (.Tuple mvs)
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Tuple mvs =>
        icases Hc with ⟨⟨_, %hmvs⟩, Hc, _⟩
        ihave Htup := (hsplit mvs).mp $$ Hpts
        icases Htup with ⟨%id, %off, #Hm, _, Hpts_f, Hgaps⟩
        iexists id, off
        isplitr; · iexact Hm
        isplitr [Hgaps]
        · iapply hfields_iff.mpr
          iexists mvs
          isplitr; · { ipureintro; omega }
          iframe Hpts_f Hc Hna
        · iexact Hgaps
      | _ => icases Hc with %hf; cases hf
  · have halign_f : tupleFieldsAligned T p sizedFields = false := by
      cases h : tupleFieldsAligned T p sizedFields <;> simp_all
    simp only [halign_f, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro ⟨%mvs, %hmvs, Hpts, Hc, Hna⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none)) $$ Hpts
      iexists (.Tuple mvs)
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Tuple mvs =>
        icases Hc with ⟨⟨_, %hmvs⟩, Hc, _⟩
        iexists mvs
        isplitr; · { ipureintro; omega }
        iframe Hpts Hc Hna
      | _ => icases Hc with %hf; cases hf

private theorem evalOwnPlace_enum_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (p : MrPlace) (γt : LLBCThreadId) (d : Int) (vs : List LLBCVal)
    (vFieldApps : List TyApp) (vmap : SpecMap Int Variant)
    (dt : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (var : Variant) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (aliasFuel : Nat)
    (hwf_ty : Ty.Wf T pc.env.prog (.Enum vmap dt disc size align))
    (hvg : vmap.get d = some var)
    (hvt : var.ty = .Tuple vSized vHead none)
    (hlen_vs : vs.length = vSized.length)
    (hlen_fa : vs.length = vFieldApps.length)
    (hfields_iff : evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        ([∗list] f;mv ∈ vSized;mvs,
          live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
        concretizesList κ aliasFuel vFieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)) :
    (if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        tupleFieldsAligned T p vSized then
      iprop(∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs aliasFuel ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
        ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
     else
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) (.Enum vmap dt disc size align) ∗
        concretizesList κ aliasFuel vFieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv (.Enum vmap dt disc size align) ∗
        (match mv with
         | .Variant d' (.Tuple mvs) =>
           if d == d' then
             ⌜vs.length = vFieldApps.length ∧ mvs.length = vFieldApps.length⌝ ∗
               concretizesList κ aliasFuel vFieldApps vs mvs ∗
               val_valid T pc.env (.Variant d' (.Tuple mvs)) (.Enum vmap dt disc size align)
           else ⌜False⌝
         | _ => ⌜False⌝) ∗
        (⌜vs.length = vFieldApps.length⌝ ∗ evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)) := by
  have hif_elim : ∀ (d' : Int) (P : IProp GF),
      (if d == d' then P else iprop(⌜False⌝)) ⊢@{IProp GF} ⌜d = d'⌝ ∗ P := by
    intro d' P
    by_cases hd : (d == d') = true
    · simp only [hd, ↓reduceIte]
      iintro H; isplitr; · { ipureintro; exact beq_iff_eq.mp hd }
      · iexact H
    · have hdf : (d == d') = false := by cases h : (d == d') <;> simp_all
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      iintro %hf; cases hf
  by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
      tupleFieldsAligned T p vSized) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true] at hcond
    isplit
    · iintro ⟨%id, %off, #Hm, Hfl, Htag, Hgaps⟩
      ihave Hfl' := hfields_iff.mp $$ Hfl
      icases Hfl' with ⟨%mvs, %hmvs, Hpts_f, Hc, Hna⟩
      have hsplit := live_place_pts_enum_fields_split (GF := GF) pc.env p d mvs vmap dt disc size align
        var vSized vHead hwf_ty hvg hvt hcond.1 hcond.2
      ihave Hpts := hsplit.mpr $$ [Hm Hpts_f Htag Hgaps]
      · iexists id, off
        isplitr; · iexact Hm
        isplitr; · { ipureintro; omega }
        isplitl [Hpts_f]; · iexact Hpts_f
        isplitl [Htag]; · iexact Htag
        · iexact Hgaps
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Variant d (.Tuple mvs))
        (.Enum vmap dt disc size align)) $$ Hpts
      iexists (.Variant d (.Tuple mvs))
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · simp only [beq_self_eq_true, ↓reduceIte]
        isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Variant d' inner =>
        cases inner with
        | Tuple mvs =>
          ihave ⟨%hdeq, Hc'⟩ := (hif_elim d' _) $$ Hc
          subst hdeq
          icases Hc' with ⟨⟨_, %hmvs⟩, Hc', _⟩
          have hsplit := live_place_pts_enum_fields_split (GF := GF) pc.env p d mvs vmap dt disc size align
            var vSized vHead hwf_ty hvg hvt hcond.1 hcond.2
          ihave Henum := hsplit.mp $$ Hpts
          icases Henum with ⟨%id, %off, #Hm, _, Hpts_f, Htag, Hgaps⟩
          iexists id, off
          isplitr; · iexact Hm
          isplitr [Htag Hgaps]
          · iapply hfields_iff.mpr
            iexists mvs
            isplitr; · { ipureintro; omega }
            iframe Hpts_f Hc' Hna
          · iframe Htag Hgaps
        | _ => icases Hc with %hf; cases hf
      | _ => icases Hc with %hf; cases hf
  · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        tupleFieldsAligned T p vSized) = false := by
      cases h : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
          tupleFieldsAligned T p vSized) <;> simp_all
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro ⟨%mvs, %hmvs, Hpts, Hc, Hna⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Variant d (.Tuple mvs))
        (.Enum vmap dt disc size align)) $$ Hpts
      iexists (.Variant d (.Tuple mvs))
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · simp only [beq_self_eq_true, ↓reduceIte]
        isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Variant d' inner =>
        cases inner with
        | Tuple mvs =>
          ihave ⟨%hdeq, Hc'⟩ := (hif_elim d' _) $$ Hc
          subst hdeq
          icases Hc' with ⟨⟨_, %hmvs⟩, Hc', _⟩
          iexists mvs
          isplitr; · { ipureintro; omega }
          iframe Hpts Hc' Hna
        | _ => icases Hc with %hf; cases hf
      | _ => icases Hc with %hf; cases hf

private theorem map_snd_zip_of_length {α β : Type _} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map (·.2) = ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1; exact map_snd_zip_of_length xs ys (by simpa using h)

private theorem evalOwnNoAddr_adt_nonAlias_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      (match sem.adtEnv declId with
       | some entry =>
         match TyApp.resolveList? T pc κ subApps true 64 with
         | .ok rSub =>
           let argPreds := (subApps.zip rSub).map fun (a, r) =>
             (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                 else { (Φ a).later with concretizes := concretizesApp κ a })
           (entry.mkPreds argPreds mConsts' rty').ownNoAddr γt v
         | .error _ => iprop(⌜False⌝)
       | none =>
         if adt.isBox then
           match tArgs[0]? with
           | some inner =>
             let innerApp := TyApp.poly inner tyApps cArgs trArgs
             match v with
             | .box p' inner_v =>
               iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                 ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                   p'.ptr.metadata = none ∧
                   p'.aligned = true ∧
                   0 < p'.ptr.thin_pointer.addr ∧
                   al.isAligned p'.ptr.thin_pointer.addr = true ∧
                   (match TyApp.resolve? T pc κ innerApp false 64 with
                    | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                    | .error _ => False)⌝ ∗
                 stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                 evalOwnPlace κ Φ innerApp γt p' inner_v 64)
             | _ => iprop(⌜False⌝)
           | none => iprop(⌜False⌝)
         else if adt.isUnsafeCell || adt.isUnsafePinned then
           match v, rty'.ty.layout? T with
           | .unsafeCell cid bs, some (.Sized sz _) =>
             iprop(⌜bs.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs) ∗
               (∃ q_idle, pcellPark cid 1 q_idle))
           | _, _ => iprop(⌜False⌝)
         else
           match adt.kind with
           | .Struct fields =>
             match rty'.ty, v with
             | .Tuple _ _ none, .tuple vs =>
               iprop(⌜vs.length = fields.length⌝ ∗
                 evalOwnNoAddrList κ Φ
                   (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) γt vs aliasFuel)
             | _, _ => iprop(⌜False⌝)
           | .Enum variants =>
             match rty'.ty, v with
             | .Enum vmap _ _ _ _, .variant d vs =>
               match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
               | some (_, _, vFields), some _ =>
                 iprop(⌜vs.length = vFields.length⌝ ∗
                   evalOwnNoAddrList κ Φ
                     (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs))
                     γt vs aliasFuel)
               | _, _ => iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | .Union _ =>
             iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝)
           | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro hno hbot
  rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly
  rw [hres_f, hlist, htrs, hget_p]; dsimp only
  clean_outer_loan hno hbot
  rw [hadt, hct]; dsimp only
  exact match_adtKind_nonAlias adt.kind _ _ hna

private theorem evalOwnPlace_adt_nonAlias_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (match sem.adtEnv declId with
       | some entry =>
         match TyApp.resolveList? T pc κ subApps true 64 with
         | .ok rSub =>
           let argPreds := (subApps.zip rSub).map fun (a, r) =>
             (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                 else { (Φ a).later with concretizes := concretizesApp κ a })
           (entry.mkPreds argPreds mConsts' rty').ownPlace γt p v
         | .error _ => iprop(⌜False⌝)
       | none =>
         if adt.isBox then
           match tArgs[0]? with
           | some inner =>
             let innerApp := TyApp.poly inner tyApps cArgs trArgs
             match v with
             | .box p' inner_v =>
               iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                 ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                   p'.ptr.metadata = none ∧
                   p'.aligned = true ∧
                   0 < p'.ptr.thin_pointer.addr ∧
                   al.isAligned p'.ptr.thin_pointer.addr = true ∧
                   (match TyApp.resolve? T pc κ innerApp false 64 with
                    | .ok irty => irty.ty.layout? T = some (.Sized sz al)
                    | .error _ => False)⌝ ∗
                 live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗
                 stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                 evalOwnPlace κ Φ innerApp γt p' inner_v 64)
             | _ => iprop(⌜False⌝)
           | none => iprop(⌜False⌝)
         else if adt.isUnsafeCell || adt.isUnsafePinned then
           match v, rty'.ty.layout? T with
           | .unsafeCell cid bs, some (.Sized sz _) =>
             iprop(⌜bs.length = sz.bytesNat⌝ ∗
               live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗
               pcellAuth cid (some bs) ∗
               (∃ q_idle, pcellPark cid 1 q_idle))
           | _, _ => iprop(⌜False⌝)
         else
           match adt.kind with
           | .Struct fields =>
             let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
             match rty'.ty, v with
             | .Tuple sizedFields head none, .tuple vs =>
               if vs.length == sizedFields.length && vs.length == fieldApps.length then
                 if tupleFieldsAligned T p sizedFields then
                   iprop(∃ id off, place_meta T p rty'.ty id off ∗
                     evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ∗
                     ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                       ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                         live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                 else
                   iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                     live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty'.ty ∗
                     concretizesList κ aliasFuel fieldApps vs mvs ∗
                     evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel)
               else iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | .Enum variants =>
             match rty'.ty, v with
             | .Enum vmap _ _ size _, .variant d vs =>
               match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
               | some (_, _, vFields), some var =>
                 let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                 match var.ty with
                 | .Tuple vSized _ none =>
                   if vs.length == vSized.length && vs.length == vFieldApps.length then
                     if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                        tupleFieldsAligned T p vSized then
                       iprop(∃ id off, place_meta T p rty'.ty id off ∗
                         evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs aliasFuel ∗
                         ([∗list] e ∈ var.tagger.entries,
                           ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                             live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                         ([∗list] g ∈ complementGaps size
                             (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                           ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                             live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                     else
                       iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                         live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty'.ty ∗
                         concretizesList κ aliasFuel vFieldApps vs mvs ∗
                         evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)
                   else iprop(⌜False⌝)
                 | _ => iprop(⌜False⌝)
               | _, _ => iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | .Union _ =>
             iprop(∃ cs : List (List ByteVal), ⌜v = .union cs⌝ ∗
               live_place_pts T pc.env p (.own 1) (.Union cs) rty'.ty)
           | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro hno hbot
  dsimp only
  conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
  apply Eq.trans
  · exact match_clean_val_place v hno hbot p _ _
  rw [hadt, hct]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hna inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rfl

private theorem concretizesApp_adt_nonAlias_eq
    (κ : InstCtx T GF pc sem) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
      (match sem.adtEnv declId with
       | some entry =>
         match TyApp.resolveList? T pc κ subApps true 64 with
         | .ok rSub =>
           if entry.isContractive then
             iprop(□ entry.concretizesOfTys rSub mConsts' rty' v mv ∗ val_valid T pc.env mv rty'.ty)
           else
             match aliasFuel with
             | 0 => iprop(⌜False⌝)
             | aliasFuel' + 1 =>
               let argPairs := (rSub.zip subApps).map fun (r, s) =>
                 (r, fun v' mv' => concretizesApp κ s v' mv' aliasFuel')
               iprop(□ entry.concretizes argPairs mConsts' rty' v mv ∗ val_valid T pc.env mv rty'.ty)
         | .error _ => iprop(⌜False⌝)
       | none =>
         if adt.isBox then
           iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
             ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
             val_valid T pc.env (.Ptr p'.ptr) rty'.ty)
         else if adt.isUnsafeCell || adt.isUnsafePinned then
           iprop(∃ (cid : CellId) (bs : List ByteVal) (sz : Size) (al : Align),
             ⌜rty'.ty.layout? T = some (.Sized sz al) ∧
               v = .unsafeCell cid bs ∧ bs.length = sz.bytesNat ∧
               OptionT.run (rty'.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
             val_valid T pc.env mv rty'.ty)
         else
           match adt.kind with
           | .Struct fields =>
             match rty'.ty, v, mv with
             | .Tuple _ _ none, .tuple vs, .Tuple mvs =>
               iprop(⌜vs.length = fields.length ∧ mvs.length = fields.length⌝ ∗
                 concretizesList κ aliasFuel
                   (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs mvs ∗
                 val_valid T pc.env (.Tuple mvs) rty'.ty)
             | _, _, _ => iprop(⌜False⌝)
           | .Enum variants =>
             match rty'.ty, v, mv with
             | .Enum vmap _ _ _ _, .variant d vs, .Variant d' (.Tuple mvs) =>
               if d == d' then
                 match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                 | some (_, _, vFields), some _ =>
                   iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                     concretizesList κ aliasFuel
                       (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs mvs ∗
                     val_valid T pc.env (.Variant d' (.Tuple mvs)) rty'.ty)
                 | _, _ => iprop(⌜False⌝)
               else iprop(⌜False⌝)
             | _, _, _ => iprop(⌜False⌝)
           | .Union _ =>
             iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧ mv = .Union cs⌝ ∗
               val_valid T pc.env (.Union cs) rty'.ty)
           | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro subApps subTrArgs
  rw [concretizesApp_polyWith]; unfold concretizesPolyApp
  rw [hres_f, hlist, htrs, hget_p]; dsimp only
  rw [hadt]
  split
  · rename_i adt' mConsts'' rTraits'' hadt' hct'
    cases hadt'
    change resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts'', rTraits'') at hct'
    rw [hct] at hct'
    cases hct'
    exact match_adtKind_nonAlias adt.kind _ _ hna
  · rename_i hne_ct
    exfalso
    apply hne_ct adt mConsts' rTraits' rfl
    change resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits')
    exact hct

private theorem evalOwnPlace_adt_nonAlias_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (hΦ : ∀ (t : TyApp) (rty : ResolvedTy),
      TyApp.TraitRefsWf T pc.env.prog t →
      TyAppNoCycleStubs t →
      TyApp.resolve? T pc κ t true 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
        (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesApp κ t v mv 64 ∗
            (Φ t).ownNoAddr γt v))
    (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty')
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (hsized : rty'.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true)
    (hadt_v : rty'.pointee.freeze = true ∨ v.hasNoOuterAdt = true)
    (aliasFuel : Nat)
    (hstruct : ∀ (fields : List PolyTyId) (rTys63 rFields' : List ResolvedTy)
        (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout) (vs : List LLBCVal),
        adt.isBox = false → (adt.isUnsafeCell || adt.isUnsafePinned) = false →
        adt.kind = .Struct fields →
        TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 = .ok rTys63 →
        fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFields' →
        rty'.ty = .Tuple sizedFields head none →
        v = .tuple vs →
        sizedFields.length = rFields'.length →
        (∀ i (hi : i < rFields'.length) (hs : i < sizedFields.length), (sizedFields[i]'hs).2 = (rFields'[i]'hi).ty) →
        (∀ i (hi : i < rFields'.length), (rFields'[i]'hi).pointee.layout.isSized = true) →
        (∀ i (hi : i < rFields'.length) (hvi : i < vs.length),
          (rFields'[i]'hi).pointee.freeze = true ∨ (vs[i]'hvi).hasNoOuterAdt = true) →
        vs.length = fields.length →
        let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
        let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
        let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
        evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ⊣⊢@{IProp GF}
          iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
            ([∗list] f;mv ∈ sizedFields;mvs,
              live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
            concretizesList κ aliasFuel fieldApps vs mvs ∗
            evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel))
    (henum : ∀ (variants : List (String × Int × List PolyTyId)) (rTys63 : List ResolvedTy)
        (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator) (size : Size) (align : Align)
        (d : Int) (vs : List LLBCVal) (vn : String) (vd : Int) (vFields : List PolyTyId)
        (var : Variant) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout) (rFs' : List ResolvedTy),
        adt.isBox = false → (adt.isUnsafeCell || adt.isUnsafePinned) = false →
        adt.kind = .Enum variants →
        TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 = .ok rTys63 →
        rty'.ty = .Enum vmap dt disc size align →
        v = .variant d vs →
        variants.find? (fun (_, vd, _) => vd == d) = some (vn, vd, vFields) →
        vmap.get d = some var →
        var.ty = .Tuple vSized vHead none →
        vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFs' →
        vSized.length = rFs'.length →
        (∀ i (hi : i < rFs'.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs'[i]'hi).ty) →
        (∀ i (hi : i < rFs'.length), (rFs'[i]'hi).pointee.layout.isSized = true) →
        (∀ i (hi : i < rFs'.length) (hvi : i < vs.length),
          (rFs'[i]'hi).pointee.freeze = true ∨ (vs[i]'hvi).hasNoOuterAdt = true) →
        vs.length = vFields.length →
        let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
        let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
        let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
        evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs aliasFuel ⊣⊢@{IProp GF}
          iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
            ([∗list] f;mv ∈ vSized;mvs,
              live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
            concretizesList κ aliasFuel vFieldApps vs mvs ∗
            evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  have htr_poly := TyApp.traitRefsWf_polyWith.mp htr
  have hnc_poly := tyAppNoCycleStubs_polyWith.mp hnc
  have henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false)
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvAll.of_empty_parents rfl
      (TyApp.resolveList?_isCycleStub_false κ hnc_poly.1 hlist)
      (TyApp.resolveTraitArgs?_noCycleStubs κ hnc_poly.2 htrs)
      (fun _ h => by cases h)
  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
    resolveTraitArgs?_buildTraitArgs κ htrs hct
  have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s :=
    mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr_poly.1 htr_poly.2 nst
  have hnc_sub : ∀ s ∈ subApps, TyAppNoCycleStubs s :=
    mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc_poly.1 hnc_poly.2 nst
  have hona_eq := evalOwnNoAddr_adt_nonAlias_eq κ Φ nst hres_f hlist htrs hget_p hadt hct hna γt v aliasFuel hno hbot
  dsimp only at hona_eq
  have hcon_eq := fun mv => concretizesApp_adt_nonAlias_eq κ nst hres_f hlist htrs hget_p hadt hct hna v mv aliasFuel
  dsimp only at hcon_eq
  have hopl_eq := evalOwnPlace_adt_nonAlias_eq κ Φ nst hres_f hlist htrs hget_p hadt hct hna γt p v aliasFuel hno hbot
  dsimp only at hopl_eq
  rw [hopl_eq, hona_eq]
  simp only [hcon_eq]
  cases hsem : sem.adtEnv declId with
  | some entry =>
    dsimp only
    cases hrsub : TyApp.resolveList? T pc κ subApps true 64 with
    | error _ => dsimp only; exact hfalse
    | ok rSub =>
      dsimp only
      let args := (subApps.zip rSub).map fun (a, r) =>
        (r, { Φ a with concretizes := concretizesApp κ a })
      have heff : (args.map fun (r, P) =>
            (r, if entry.isContractive then P else P.later)) =
          ((subApps.zip rSub).map fun x =>
            (x.2, if entry.isContractive then
                { concretizes := fun v mv => concretizesApp κ x.1 v mv,
                  ownNoAddr := (Φ x.1).ownNoAddr, ownPlace := (Φ x.1).ownPlace, shrPlace := (Φ x.1).shrPlace }
              else
                { concretizes := fun v mv => concretizesApp κ x.1 v mv,
                  ownNoAddr := (Φ x.1).later.ownNoAddr, ownPlace := (Φ x.1).later.ownPlace, shrPlace := (Φ x.1).later.shrPlace })) := by
        simp only [args, List.map_map, Function.comp_def]
        congr 1
      have hmap1 : args.map (·.1) = rSub := by
        simp only [args, List.map_map, Function.comp_def]
        exact map_snd_zip_of_length subApps rSub (TyApp.resolveList?_length pc κ hrsub).symm
      have hargs : ∀ arg ∈ args,
          (∀ v' mv', Persistent (arg.2.concretizes v' mv')) ∧
          (∀ γt p w,
            arg.1.pointee.layout.isSized = true →
            w.hasOuterLoan = false → w.hasNoBot = true → w.hasNoOuterUnsafeCell = true →
            (arg.1.pointee.freeze = true ∨ w.hasNoOuterAdt = true) →
            arg.2.ownPlace γt p w ⊣⊢@{IProp GF}
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv arg.1.ty ∗
                arg.2.concretizes w mv ∗ arg.2.ownNoAddr γt w)) := by
        intro arg harg
        simp only [args, List.mem_map] at harg
        rcases harg with ⟨⟨a, r⟩, hmem, rfl⟩
        refine ⟨fun v' mv' => instPersistentConcretizesApp κ a v' mv' 64,
          fun γt' p' w hsz_arg hw1 hw2 hw3 hadt_arg => ?_⟩
        exact hΦ a r (htr_sub a (List.of_mem_zip hmem).1) (hnc_sub a (List.of_mem_zip hmem).1)
          (resolveList?_zip_mem_resolve? κ subApps rSub hrsub a r hmem) hsz_arg
          γt' p' w hw1 hw2 hw3 hadt_arg
      by_cases hcontr : entry.isContractive = true
      · have hbridge := (hSemWf declId entry hsem).mkPreds_ownPlace_iff_ownVal
          args mConsts' rty' hargs γt p v hsized hno hbot huc hadt_v
        rw [heff] at hbridge
        simp only [hcontr, ↓reduceIte] at hbridge ⊢
        have hconc_eq : ∀ mv,
            entry.concretizes (args.map fun a => (a.1, a.2.concretizes)) mConsts' rty' v mv =
            entry.concretizesOfTys rSub mConsts' rty' v mv := by
          intro mv
          rw [entry.concretizes_eq_concretizesOfTys hcontr, List.map_map]
          change entry.concretizesOfTys (args.map (·.1)) mConsts' rty' v mv = _
          rw [hmap1]
        simp only [hconc_eq] at hbridge
        isplit
        · iintro H
          ihave H' := hbridge.mp $$ H
          icases H' with ⟨%mv, Hpts, #Hc, #Hv, Hna⟩
          iexists mv; iframe Hpts Hc Hv Hna
        · iintro ⟨%mv, Hpts, ⟨#Hc, #Hv⟩, Hna⟩
          iapply hbridge.mpr
          iexists mv; iframe Hpts Hc Hv Hna
      · have hcontr_f : entry.isContractive = false := Bool.eq_false_iff.mpr hcontr
        obtain ⟨hpl_f, hna_f⟩ := (hSemWf declId entry hsem).nonContractive_opaque hcontr_f
          args mConsts' rty' γt p v hsized hno hbot huc hadt_v
        have heff_f : (args.map fun (r, P) => (r, P.later)) =
            ((subApps.zip rSub).map fun x =>
              (x.2, if entry.isContractive then
                  { concretizes := fun v mv => concretizesApp κ x.1 v mv,
                    ownNoAddr := (Φ x.1).ownNoAddr, ownPlace := (Φ x.1).ownPlace, shrPlace := (Φ x.1).shrPlace }
                else
                  { concretizes := fun v mv => concretizesApp κ x.1 v mv,
                    ownNoAddr := (Φ x.1).later.ownNoAddr, ownPlace := (Φ x.1).later.ownPlace, shrPlace := (Φ x.1).later.shrPlace })) := by
          simpa [hcontr_f] using heff
        rw [← heff_f]
        isplit
        · iintro H; ihave %hf := hpl_f.mp $$ H; cases hf
        · iintro ⟨%mv, _, _, Hna⟩; ihave %hf := hna_f.mp $$ Hna; cases hf
  | none =>
    by_cases hbox : adt.isBox = true
    · simp only [hbox, ↓reduceIte]
      cases tArgs[0]? with
      | none =>
        dsimp only
        isplit
        · iintro %hf; cases hf
        · iintro ⟨%mv, _, _, %hf⟩; cases hf
      | some inner =>
        cases v with
        | box p' iv =>
          isplit
          · iintro ⟨%id, %sz, %al, %hp, Hpts, Hss, Hinner⟩
            ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
            iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
            isplitr [Hss Hinner]
            · iexists p', iv; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
              · iexact Hv
            · iexists id, sz, al; isplitr; · { ipureintro; exact hp }
              · iframe Hss Hinner
          · iintro ⟨%mv, Hpts, ⟨%p'', %_iv, ⟨%hv, %hmv⟩, _⟩, ⟨%id, %sz, %al, %hp, Hss, Hinner⟩⟩
            cases hv; subst hmv
            iexists id, sz, al; isplitr; · { ipureintro; exact hp }
            · iframe Hpts Hss Hinner
        | _ =>
          dsimp only
          isplit
          · iintro %hf; cases hf
          · iintro ⟨%mv, _, _, %hf⟩; cases hf
    · have hbox_f : adt.isBox = false := Bool.eq_false_iff.mpr hbox
      simp only [hbox_f, Bool.false_eq_true, ↓reduceIte]
      by_cases huc_adt : (adt.isUnsafeCell || adt.isUnsafePinned) = true
      · simp only [huc_adt, ↓reduceIte]
        cases v with
        | unsafeCell _ _ => simp [LLBCVal.hasNoOuterUnsafeCell] at huc
        | _ =>
          dsimp only
          isplit
          · iintro %hf; cases hf
          · iintro ⟨%mv, _, _, %hf⟩; cases hf
      · have huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr huc_adt
        simp only [huc_f, Bool.false_eq_true, ↓reduceIte]
        cases hkind : adt.kind with
        | Opaque => dsimp only; exact hfalse
        | Alias inner => exact False.elim (hna inner hkind)
        | Union _ =>
          dsimp only
          isplit
          · iintro ⟨%cs, %hv, Hpts⟩
            ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Union cs) rty'.ty) $$ Hpts
            iexists (.Union cs); isplitl [Hpts]; · iexact Hpts
            isplitr
            · iexists cs; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
              · iexact Hv
            · iexists cs; ipureintro; exact hv
          · iintro ⟨%mv, Hpts, ⟨%cs₁, ⟨%hv, %hmv⟩, _⟩, ⟨%cs₂, %hv₂⟩⟩
            subst hmv; rw [hv] at hv₂; cases hv₂
            iexists cs₁; isplitr; · { ipureintro; exact hv }
            · iexact Hpts
        | Struct fields =>
          dsimp only
          obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rFields, sizedFields, head, unsizedField,
            hforT, hct63, hmap, hcongr, hr_ty, hu_none, _, hfrz_struct⟩ :=
            resolvePoly?_struct_fields_direct henv_nc nst hget_p hadt hbox_f hkind hpoly
          rw [hct] at hct63; cases hct63
          have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
            obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt nst tArgs 0 [] rTys63 hforT
            simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
          rw [hr_ty] at hfalse ⊢
          cases unsizedField with
          | some _ => dsimp only; exact hfalse
          | none =>
            obtain ⟨hlen_sf_rf, hfield_tys⟩ := hu_none rfl
            have hwf_ty : Ty.Wf T pc.env.prog (.Tuple sizedFields head none) := by
              rw [← hr_ty]
              exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
            cases v with
            | tuple vs =>
              dsimp only
              let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
              have hlen_fa : fieldApps.length = sizedFields.length := by
                have := (mapM_resolvePoly_getElem
                  { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } fields rFields hmap).1
                simp only [fieldApps, List.length_map]; omega
              by_cases hlen_vs : vs.length = fieldApps.length
              · have hlen_sf : vs.length = sizedFields.length := by omega
                have hlen_f : vs.length = fields.length := by simpa [fieldApps] using hlen_vs
                have h_if : (vs.length == sizedFields.length &&
                    vs.length == (fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = true := by
                  rw [List.length_map, ← hlen_f, ← hlen_sf, beq_self_eq_true, Bool.and_self]
                rw [h_if]; simp only [↓reduceIte]
                cases hmap_adt : fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
                    { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
                | ok rFields' =>
                  obtain ⟨hlen_rf, hrf_rel⟩ := mapM_rel_of_pointwise
                    (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
                    hmap_adt hmap (fun fid hfid a b ha hb =>
                      ⟨(hcongr fid hfid b a hb ha).1.symm, (hcongr fid hfid b a hb ha).2.symm⟩)
                  have hlen_sf_rf' : sizedFields.length = rFields'.length := by omega
                  have hfield_tys' : ∀ i (hi : i < rFields'.length) (hs : i < sizedFields.length),
                      (sizedFields[i]'hs).2 = (rFields'[i]'hi).ty := fun i hi hs => by
                    rw [(hrf_rel i hi (by omega)).1]
                    exact hfield_tys i (by omega) hs
                  have hfields_sz : ∀ i (hi : i < rFields'.length),
                      (rFields'[i]'hi).pointee.layout.isSized = true := by
                    intro i hi
                    have hi_f : i < fields.length := by
                      have := (mapM_resolvePoly_getElem
                        { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields' hmap_adt).1
                      omega
                    have hres_i : TyApp.resolve? T pc κ
                        (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .ok (rFields'[i]'hi) := by
                      unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                      rw [hsubTrs]; exact (mapM_resolvePoly_getElem _ fields rFields' hmap_adt).2 i hi_f hi
                    have htr_i : TyApp.TraitRefsWf T pc.env.prog (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) := by
                      rw [TyApp.traitRefsWf_poly]
                      exact ⟨htr_sub, buildTraitArgs_traitRefsWf htr_poly.1 htr_poly.2
                        (resolveConstsAndTraitsLocal_traitsWf _
                          (LLBC.Poly.MonoEnvWf.of_empty_parents rfl
                            (TyApp.resolveList?_wf pc κ htr_poly.1 hlist)
                            (TyApp.resolveTraitArgs?_wf pc κ htr_poly.2 htrs)
                            (fun _ h => by cases h)) _ _ _ _ hct)⟩
                    have hwf_i := TyApp.resolve?_wf pc κ htr_i hres_i
                    have hs_i : i < sizedFields.length := by omega
                    obtain ⟨_, sz, al, hlay, _⟩ := (Ty.wf_tuple_none T pc.env.prog sizedFields head hwf_ty).1
                      (sizedFields[i]'hs_i) (List.getElem_mem hs_i)
                    rw [hfield_tys' i hi hs_i, hwf_i.layout_eq] at hlay
                    simp only [Option.some.injEq] at hlay
                    rw [hlay]
                    rfl
                  have hfields_adt : ∀ i (hi : i < rFields'.length) (hvi : i < vs.length),
                      (rFields'[i]'hi).pointee.freeze = true ∨ (vs[i]'hvi).hasNoOuterAdt = true := by
                    intro i hi hvi
                    rcases hadt_v with hfrz | hno_outer
                    · left
                      rw [hfrz_struct huc_f, List.all_eq_true] at hfrz
                      have hi_r : i < rFields.length := by omega
                      rw [(hrf_rel i hi hi_r).2]
                      exact hfrz (rFields[i]'hi_r) (List.getElem_mem hi_r)
                    · right
                      simp only [LLBCVal.hasNoOuterAdt, List.all_eq_true] at hno_outer
                      exact hno_outer ⟨vs[i]'hvi, List.getElem_mem hvi⟩ (List.mem_attach _ _)
                  have hfields_iff := hstruct fields rTys63 rFields' sizedFields head vs hbox_f huc_f hkind
                    hsub_list hmap_adt hr_ty rfl hlen_sf_rf' hfield_tys' hfields_sz hfields_adt hlen_f
                  have hres_s := evalOwnPlace_struct_iff_ownVal κ Φ p γt vs fieldApps sizedFields head
                    aliasFuel hwf_ty hlen_sf hlen_vs hfields_iff
                  simp only [fieldApps, List.length_map] at hres_s
                  isplit
                  · iintro H
                    ihave ⟨%mv, Hpts, Hc, Hna⟩ := hres_s.mp $$ H
                    iexists mv; isplitl [Hpts]; · iexact Hpts
                    isplitr [Hna]
                    · cases mv with
                      | Tuple mvs => iexact Hc
                      | _ => iexact Hc
                    · iexact Hna
                  · iintro ⟨%mv, Hpts, Hc, Hna⟩
                    iapply hres_s.mpr
                    iexists mv; isplitl [Hpts]; · iexact Hpts
                    isplitr [Hna]
                    · cases mv with
                      | Tuple mvs => iexact Hc
                      | _ => iexact Hc
                    · iexact Hna
                | error err =>
                  obtain ⟨i, hi_f, err', herr_i⟩ := exists_getElem_error_of_mapM_error hmap_adt
                  have hi_fa : i < fieldApps.length := by simpa [fieldApps] using hi_f
                  have hfa_i : fieldApps[i]'hi_fa = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by
                    simp [fieldApps]
                  have hres_err : TyApp.resolve? T pc κ
                      (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err' := by
                    unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                    rw [hsubTrs]; exact herr_i
                  have hfl_err := evalOwnPlaceFieldList_poly_error κ Φ aliasFuel fieldApps p sizedFields γt vs
                    i hi_fa hlen_vs (by omega) hfa_i hres_err
                  have hcl_err := fun (mvs : List MrValue) (hmvs : mvs.length = fieldApps.length) =>
                    concretizesList_poly_error κ aliasFuel fieldApps vs mvs i hi_fa hlen_vs hmvs hfa_i hres_err
                  isplit
                  · by_cases halign : tupleFieldsAligned T p sizedFields = true
                    · simp only [halign, ↓reduceIte]
                      iintro ⟨%id, %off, _, Hfl, _⟩
                      ihave %hf := hfl_err $$ Hfl
                      cases hf
                    · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
                      simp only [halign_f, Bool.false_eq_true, ↓reduceIte]
                      iintro ⟨%mvs, %hmvs, _, Hc, _⟩
                      ihave %hf := (hcl_err mvs (by omega)) $$ Hc
                      cases hf
                  · iintro ⟨%mv, _, Hmv, _⟩
                    cases mv with
                    | Tuple mvs =>
                      dsimp only
                      icases Hmv with ⟨⟨_, %hlen2⟩, Hc, _⟩
                      ihave %hf := (hcl_err mvs (by simpa [fieldApps] using hlen2)) $$ Hc
                      cases hf
                    | _ => icases Hmv with %hf; cases hf
              · have hne_f : vs.length ≠ fields.length := by simpa [fieldApps] using hlen_vs
                have h_if_f : (vs.length == sizedFields.length &&
                    vs.length == (fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = false := by
                  rw [List.length_map, beq_false_of_ne hne_f, Bool.and_false]
                rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]
                isplit
                · iintro %hf; cases hf
                · iintro ⟨%mv, _, _, %hf, _⟩; exact False.elim (hne_f hf)
            | _ => dsimp only; exact hfalse
        | Enum variants =>
          dsimp only
          obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rVariants, vmap, discTy, disc, size, align,
            hforT, hct63, hmap, hcongr, hr_ty, hvar_inv, hfrz_enum⟩ :=
            resolvePoly?_enum_fields_direct henv_nc nst hget_p hadt hbox_f hkind hpoly
          rw [hct] at hct63; cases hct63
          have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
            obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt nst tArgs 0 [] rTys63 hforT
            simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
          rw [hr_ty] at hfalse ⊢
          have hwf_ty : Ty.Wf T pc.env.prog (.Enum vmap discTy disc size align) := by
            rw [← hr_ty]
            exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
          cases v with
          | variant d vs =>
            dsimp only
            cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
            | none =>
              dsimp only
              isplit
              · iintro %hf; cases hf
              · iintro ⟨%mv, _, _, %hf⟩; cases hf
            | some vd_res =>
              rcases vd_res with ⟨vn, vd, vFields⟩
              cases hvg : vmap.get d with
              | none =>
                dsimp only
                isplit
                · iintro %hf; cases hf
                · iintro ⟨%mv, _, _, %hf⟩; cases hf
              | some var =>
                obtain ⟨rFs, hrFs_mem, hmap_rFs⟩ :=
                  enum_variants_find_mapM { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits }
                    d vn vd vFields variants rVariants hvf hmap
                obtain ⟨var', vSized', vHead', hvg', hvt', hlen_vs_rf, hfield_tys⟩ :=
                  hvar_inv d rFs hrFs_mem
                rw [hvg] at hvg'; cases hvg'
                dsimp only; rw [hvt']; dsimp only
                let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                have hlen_fa : vFieldApps.length = vSized'.length := by
                  have := (mapM_resolvePoly_getElem
                    { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } vFields rFs hmap_rFs).1
                  simp only [vFieldApps, List.length_map]; omega
                by_cases hlen_vs : vs.length = vFieldApps.length
                · have hlen_vs' : vs.length = vSized'.length := by omega
                  have hlen_vf : vs.length = vFields.length := by simpa [vFieldApps] using hlen_vs
                  have h_if : (vs.length == vSized'.length &&
                      vs.length == (vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = true := by
                    rw [List.length_map, ← hlen_vf, ← hlen_vs', beq_self_eq_true, Bool.and_self]
                  rw [h_if]; simp only [↓reduceIte]
                  cases hmap_adt : vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
                      { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
                  | ok rFs' =>
                    have hvf_mem : (vn, vd, vFields) ∈ variants := List.mem_of_find?_eq_some hvf
                    obtain ⟨hlen_rfs, hrfs_rel⟩ := mapM_rel_of_pointwise
                      (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
                      hmap_adt hmap_rFs
                      (fun fid hfid a b ha hb =>
                        ⟨(hcongr vn vd vFields hvf_mem fid hfid b a hb ha).1.symm,
                         (hcongr vn vd vFields hvf_mem fid hfid b a hb ha).2.symm⟩)
                    have hlen_vs_rf' : vSized'.length = rFs'.length := by omega
                    have hfield_tys' : ∀ i (hi : i < rFs'.length) (hs : i < vSized'.length),
                        (vSized'[i]'hs).2 = (rFs'[i]'hi).ty := fun i hi hs => by
                      rw [(hrfs_rel i hi (by omega)).1]
                      exact hfield_tys i (by omega) hs
                    have hfields_sz : ∀ i (hi : i < rFs'.length),
                        (rFs'[i]'hi).pointee.layout.isSized = true := by
                      intro i hi
                      have hi_f : i < vFields.length := by
                        have := (mapM_resolvePoly_getElem
                          { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } vFields rFs' hmap_adt).1
                        omega
                      have hres_i : TyApp.resolve? T pc κ
                          (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .ok (rFs'[i]'hi) := by
                        unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                        rw [hsubTrs]; exact (mapM_resolvePoly_getElem _ vFields rFs' hmap_adt).2 i hi_f hi
                      have htr_i : TyApp.TraitRefsWf T pc.env.prog (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) := by
                        rw [TyApp.traitRefsWf_poly]
                        exact ⟨htr_sub, buildTraitArgs_traitRefsWf htr_poly.1 htr_poly.2
                          (resolveConstsAndTraitsLocal_traitsWf _
                            (LLBC.Poly.MonoEnvWf.of_empty_parents rfl
                              (TyApp.resolveList?_wf pc κ htr_poly.1 hlist)
                              (TyApp.resolveTraitArgs?_wf pc κ htr_poly.2 htrs)
                              (fun _ h => by cases h)) _ _ _ _ hct)⟩
                      have hwf_i := TyApp.resolve?_wf pc κ htr_i hres_i
                      obtain ⟨hvar_wf, _⟩ := enum_variant_wf_props T pc.env.prog vmap discTy disc size align hwf_ty d var hvg
                      rw [hvt'] at hvar_wf
                      have hs_i : i < vSized'.length := by omega
                      obtain ⟨_, sz, al, hlay, _⟩ := (Ty.wf_tuple_none T pc.env.prog vSized' vHead' hvar_wf).1
                        (vSized'[i]'hs_i) (List.getElem_mem hs_i)
                      rw [hfield_tys' i hi hs_i, hwf_i.layout_eq] at hlay
                      simp only [Option.some.injEq] at hlay
                      rw [hlay]
                      rfl
                    have hfields_adt : ∀ i (hi : i < rFs'.length) (hvi : i < vs.length),
                        (rFs'[i]'hi).pointee.freeze = true ∨ (vs[i]'hvi).hasNoOuterAdt = true := by
                      intro i hi hvi
                      rcases hadt_v with hfrz | hno_outer
                      · left
                        rw [hfrz_enum, List.all_eq_true] at hfrz
                        have hrFs_frz := hfrz (d, rFs) hrFs_mem
                        simp only [List.all_eq_true] at hrFs_frz
                        have hi_r : i < rFs.length := by omega
                        rw [(hrfs_rel i hi hi_r).2]
                        exact hrFs_frz (rFs[i]'hi_r) (List.getElem_mem hi_r)
                      · right
                        simp only [LLBCVal.hasNoOuterAdt, List.all_eq_true] at hno_outer
                        exact hno_outer ⟨vs[i]'hvi, List.getElem_mem hvi⟩ (List.mem_attach _ _)
                    have hfields_iff := henum variants rTys63 vmap discTy disc size align d vs vn vd vFields
                      var vSized' vHead' rFs' hbox_f huc_f hkind hsub_list hr_ty rfl hvf hvg hvt'
                      hmap_adt hlen_vs_rf' hfield_tys' hfields_sz hfields_adt hlen_vf
                    have hres_e := evalOwnPlace_enum_iff_ownVal κ Φ p γt d vs vFieldApps vmap discTy disc size align
                      var vSized' vHead' aliasFuel hwf_ty hvg hvt' hlen_vs' hlen_vs hfields_iff
                    simp only [vFieldApps, List.length_map] at hres_e
                    have hc_red : ∀ (d' : Int) (mvs : List MrValue),
                        (if d == d' then
                          match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                          | some (_, _, vFields), some _ =>
                            iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                              concretizesList κ aliasFuel
                                (vFields.map fun fid => TyApp.poly fid subApps mConsts' subTrArgs) vs mvs ∗
                              val_valid T pc.env (.Variant d' (.Tuple mvs)) (.Enum vmap discTy disc size align))
                          | _, _ => iprop(⌜False⌝)
                         else iprop(⌜False⌝)) =
                        (if d == d' then
                          iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                            concretizesList κ aliasFuel
                              (vFields.map fun fid => TyApp.poly fid subApps mConsts' subTrArgs) vs mvs ∗
                            val_valid T pc.env (.Variant d' (.Tuple mvs)) (.Enum vmap discTy disc size align))
                         else iprop(⌜False⌝)) := fun d' mvs => by rw [hvf, hvg]
                    isplit
                    · iintro H
                      ihave ⟨%mv, Hpts, Hc, Hna⟩ := hres_e.mp $$ H
                      iexists mv; isplitl [Hpts]; · iexact Hpts
                      isplitr [Hna]
                      · cases mv with
                        | Variant d' inner => cases inner with
                          | Tuple mvs => dsimp only; rw [hc_red d' mvs]; iexact Hc
                          | _ => iexact Hc
                        | _ => iexact Hc
                      · iexact Hna
                    · iintro ⟨%mv, Hpts, Hc, Hna⟩
                      iapply hres_e.mpr
                      iexists mv; isplitl [Hpts]; · iexact Hpts
                      isplitr [Hna]
                      · cases mv with
                        | Variant d' inner => cases inner with
                          | Tuple mvs =>
                            dsimp only; rw [← hc_red d' mvs]; iexact Hc
                          | _ => iexact Hc
                        | _ => iexact Hc
                      · iexact Hna
                  | error err =>
                    obtain ⟨i, hi_f, err', herr_i⟩ := exists_getElem_error_of_mapM_error hmap_adt
                    have hi_fa : i < vFieldApps.length := by simpa [vFieldApps] using hi_f
                    have hfa_i : vFieldApps[i]'hi_fa = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by
                      simp [vFieldApps]
                    have hres_err : TyApp.resolve? T pc κ
                        (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err' := by
                      unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                      rw [hsubTrs]; exact herr_i
                    have hfl_err := evalOwnPlaceFieldList_poly_error κ Φ aliasFuel vFieldApps p vSized' γt vs
                      i hi_fa hlen_vs (by omega) hfa_i hres_err
                    have hcl_err := fun (mvs : List MrValue) (hmvs : mvs.length = vFieldApps.length) =>
                      concretizesList_poly_error κ aliasFuel vFieldApps vs mvs i hi_fa hlen_vs hmvs hfa_i hres_err
                    isplit
                    · by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) &&
                          tupleFieldsAligned T p vSized') = true
                      · simp only [hcond, ↓reduceIte]
                        iintro ⟨%id, %off, _, Hfl, _⟩
                        ihave %hf := hfl_err $$ Hfl
                        cases hf
                      · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) &&
                            tupleFieldsAligned T p vSized') = false := Bool.eq_false_iff.mpr hcond
                        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
                        iintro ⟨%mvs, %hmvs, _, Hc, _⟩
                        ihave %hf := (hcl_err mvs (by omega)) $$ Hc
                        cases hf
                    · iintro ⟨%mv, _, Hmv, _⟩
                      cases mv with
                      | Variant d' inner =>
                        cases inner with
                        | Tuple mvs =>
                          dsimp only
                          by_cases hd : (d == d') = true
                          · simp only [hd, ↓reduceIte, hvf, hvg]
                            icases Hmv with ⟨⟨_, %hlen2⟩, Hc, _⟩
                            ihave %hf := (hcl_err mvs (by simpa [vFieldApps] using hlen2)) $$ Hc
                            cases hf
                          · have hdf : (d == d') = false := Bool.eq_false_iff.mpr hd
                            simp only [hdf, Bool.false_eq_true, ↓reduceIte]
                            icases Hmv with %hf; cases hf
                        | _ => icases Hmv with %hf; cases hf
                      | _ => icases Hmv with %hf; cases hf
                · have hne_vf : vs.length ≠ vFields.length := by simpa [vFieldApps] using hlen_vs
                  have h_if_f : (vs.length == vSized'.length &&
                      vs.length == (vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = false := by
                    rw [List.length_map, beq_false_of_ne hne_vf, Bool.and_false]
                  rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]
                  isplit
                  · iintro %hf; cases hf
                  · iintro ⟨%mv, _, _, %hf, _⟩; exact False.elim (hne_vf hf)
          | _ => dsimp only; exact hfalse

private theorem evalOwnPlace_ref_mut_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (match v with
       | .borrowMut ℓ v_in =>
         iprop(∃ p' : MrPlace,
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗
           (ℓ ↦addr p') ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
       | .borrowRes ℓ =>
         iprop(∃ p' : MrPlace,
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗ (ℓ ↦addr p'))
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnNoAddr_ref_mut_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      (match v with
       | .borrowMut ℓ v_in =>
         iprop(∃ p' : MrPlace, (ℓ ↦addr p') ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
       | .borrowRes _ => iprop(emp)
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnPlace_box_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (match v with
       | .box p' inner_v =>
         iprop(∃ (id : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
             p'.ptr.metadata = none ∧
             p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧
             al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (.Sized sz al)
              | .error _ => False)⌝ ∗
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗
           stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnNoAddr_box_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      (match v with
       | .box p' inner_v =>
         iprop(∃ (id : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
             p'.ptr.metadata = none ∧
             p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧
             al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (.Sized sz al)
              | .error _ => False)⌝ ∗
           stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnPlace_array_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (match rty'.ty, v with
       | .Array mElem mCount, .array vs =>
         match mElem.layout? T with
         | some (.Sized elemSz _) =>
           if vs.length == mCount.toNat then
             iprop(∃ id off, place_meta T p rty'.ty id off ∗
               evalOwnPlaceArrayElems κ Φ (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz 0 γt vs aliasFuel)
           else iprop(⌜False⌝)
         | _ => iprop(⌜False⌝)
       | _, _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnNoAddr_array_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      (match rty'.ty, v with
       | .Array _ mCount, .array vs =>
         iprop(⌜vs.length = mCount.toNat⌝ ∗
           evalOwnNoAddrList κ Φ
             (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) γt vs aliasFuel)
       | _, _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem concretizesApp_array_eq
    (κ : InstCtx T GF pc sem) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
      (match rty'.ty with
       | .Array _ mCount =>
         match v, mv with
         | .array vs, .Tuple mvs =>
           iprop(⌜vs.length = mCount.toNat ∧ mvs.length = vs.length⌝ ∗
             concretizesList κ aliasFuel
               (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) vs mvs)
         | _, _ => iprop(⌜False⌝)
       | _ => iprop(⌜False⌝)) := by
  rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]; dsimp only; rfl

private theorem evalOwnPlace_ref_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {mutbl : Mutability} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Ref mutbl inner))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  cases mutbl with
  | Immutable =>
    have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ⌝ ∗
          live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗ (ℓ ↦addr p')) := by
      conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
      cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)
    have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
        iprop(∃ (ℓ : Loan), ⌜v = .borrowShr ℓ⌝) := by
      conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
      cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)
    have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ ∧ mv = .Ptr p'.ptr⌝ ∗
          (ℓ ↦addr p') ∗ val_valid T pc.env (.Ptr p'.ptr) rty'.ty) := by
      intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
    rw [hopl_eq, hona_eq]; simp only [hcon_eq]
    isplit
    · iintro ⟨%ℓ, %p', %hv, Hpts, #Htok⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
      iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iexists ℓ, p'; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
        · iframe Htok Hv
      · iexists ℓ; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%ℓ, %p', ⟨%hv, %hmv⟩, #Htok, _⟩, _⟩
      subst hmv; iexists ℓ, p'
      isplitr; · { ipureintro; exact hv }
      · iframe Hpts Htok
  | Mutable =>
    have hopl_eq := evalOwnPlace_ref_mut_eq κ Φ nst hres_f hlist htrs hget_p γt p v aliasFuel hno hbot
    have hona_eq := evalOwnNoAddr_ref_mut_eq κ Φ nst hres_f hlist htrs hget_p γt v aliasFuel hno hbot
    have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
        (match v with
         | .borrowMut ℓ _ =>
           iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
             val_valid T pc.env (.Ptr p'.ptr) rty'.ty)
         | .borrowRes ℓ =>
           iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
             val_valid T pc.env (.Ptr p'.ptr) rty'.ty)
         | _ => iprop(⌜False⌝)) := by
      intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]; cases v <;> rfl
    rw [hopl_eq, hona_eq]; simp only [hcon_eq]
    cases v with
    | borrowMut ℓ v_in =>
      isplit
      · iintro ⟨%p', Hpts, #Htok, Hinner⟩
        ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
        iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
        isplitr [Hinner]
        · iexists p'; isplitr; · { ipureintro; rfl }
          · iframe Htok Hv
        · iexists p'; iframe Htok Hinner
      · iintro ⟨%mv, Hpts, ⟨%p₁, %hmv, #Htok1, _⟩, ⟨%p₂, #Htok2, Hinner⟩⟩
        subst hmv
        ihave %hp := loanAddrTok_agree_wand $$ Htok1 Htok2
        subst hp
        iexists p₁; iframe Hpts Htok1 Hinner
    | borrowRes ℓ =>
      isplit
      · iintro ⟨%p', Hpts, #Htok⟩
        ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
        iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
        isplitr
        · iexists p'; isplitr; · { ipureintro; rfl }
          · iframe Htok Hv
        · itrivial
      · iintro ⟨%mv, Hpts, ⟨%p', %hmv, #Htok, _⟩, _⟩
        subst hmv; iexists p'; iframe Hpts Htok
    | _ =>
      dsimp only
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, _, %hf⟩; cases hf

private theorem evalOwnPlace_box_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hopl_eq := evalOwnPlace_box_eq κ Φ nst hres_f hlist htrs hget_p γt p v aliasFuel hno hbot
  have hona_eq := evalOwnNoAddr_box_eq κ Φ nst hres_f hlist htrs hget_p γt v aliasFuel hno hbot
  have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
      iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
        ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
        val_valid T pc.env (.Ptr p'.ptr) rty'.ty) := by
    intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
  rw [hopl_eq, hona_eq]; simp only [hcon_eq]
  cases v with
  | box p' iv =>
    isplit
    · iintro ⟨%id, %sz, %al, %hp, Hpts, Hss, Hinner⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
      iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
      isplitr [Hss Hinner]
      · iexists p', iv; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
        · iexact Hv
      · iexists id, sz, al; isplitr; · { ipureintro; exact hp }
        · iframe Hss Hinner
    · iintro ⟨%mv, Hpts, ⟨%p'', %_iv, ⟨%hv, %hmv⟩, _⟩, ⟨%id, %sz, %al, %hp, Hss, Hinner⟩⟩
      cases hv; subst hmv
      iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      · iframe Hpts Hss Hinner
  | _ =>
    dsimp only
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, _, %hf⟩; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem all_hasNoOuterUnsafeCell_of_attach {vs : List LLBCVal}
    (h : vs.attach.all (fun ⟨x, _⟩ => x.hasNoOuterUnsafeCell) = true) :
    vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
  rw [List.all_eq_true] at h ⊢
  intro w hw
  exact h ⟨w, hw⟩ (List.mem_attach vs ⟨w, hw⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_zip_of_getElem?_laws {α β : Type _} (xs : List α) (ys : List β) (i : Nat)
    (a : α) (b : β) (ha : xs[i]? = some a) (hb : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  rw [List.getElem?_eq_some_iff] at ha hb
  rcases ha with ⟨hia, rfl⟩; rcases hb with ⟨hib, rfl⟩
  have hlt : i < (xs.zip ys).length := by simp only [List.length_zip]; omega
  have hm := List.getElem_mem hlt
  simpa [List.getElem_zip] using hm

private theorem evalOwnPlace_rawPtr_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {pty : PolyTyDef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok pty)
    (hptr : (∃ pointee, pty = .RawPtr pointee) ∨ (∃ pointee, pty = .DynMetadata pointee) ∨
      (∃ tid, pty = .VTablePtr tid))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  rcases hptr with ⟨pointee, rfl⟩ | ⟨pointee, rfl⟩ | ⟨tid, rfl⟩ <;>
  · rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%ptr, %hv, Hpts⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr ptr) rty'.ty) $$ Hpts
      iexists (.Ptr ptr); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iexists ptr; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
        · iexact Hv
      · iexists ptr; isplitr; · { ipureintro; exact hv }
        · iexact Hv
    · iintro ⟨%mv, Hpts, ⟨%ptr₁, ⟨%hv, %hmv⟩, _⟩, ⟨%ptr₂, %hv₂, _⟩⟩
      subst hmv; rw [hv] at hv₂; cases hv₂
      iexists ptr₁; isplitr; · { ipureintro; exact hv }
      · iexact Hpts

private theorem evalOwnPlace_empty_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok pty)
    (hempty : pty = .Never ∨ (∃ e, pty = .Slice e) ∨
      (∃ tn trId assoc isF isU, pty = .DynTrait tn trId assoc isF isU) ∨
      (∃ msg, pty = .Unsupported msg))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  rcases hempty with rfl | ⟨e, rfl⟩ | ⟨tn, trId, assoc, isF, isU, rfl⟩ | ⟨msg, rfl⟩ <;>
  · have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
      conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
      exact match_clean_val_place v hno hbot p _ _
    have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel = iprop(⌜False⌝) := by
      conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
      exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
    have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel = iprop(⌜False⌝) := by
      intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
    rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse

private theorem evalOwnPlace_ptrMetadata_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {pointee : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.PtrMetadata pointee))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64) := by
    conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
    exact match_clean_val_place v hno hbot p _ _
  have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      iprop(∃ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64) := by
    conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
    exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
  have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64 =
      concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel := by
    intro mv; rw [concretizesApp_polyWith, concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
  rw [hopl_eq, hona_eq]
  isplit
  · iintro ⟨%mv, Hpts, #Hc⟩
    iexists mv; isplitl [Hpts]; · iexact Hpts
    isplitr
    · rw [← hcon_eq mv]; iexact Hc
    · iexists mv; iexact Hc
  · iintro ⟨%mv, Hpts, Hc, _⟩
    iexists mv; isplitl [Hpts]; · iexact Hpts
    rw [hcon_eq mv]; iexact Hc

private theorem evalOwnPlace_pattern_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {base : PolyTyId} {pred : Option PrimPattern}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Pattern base pred))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | aliasFuel' + 1 =>
         iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
           concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (aliasFuel' + 1) ∗
           evalOwnNoAddr κ Φ (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel')) := by
    conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    exact match_clean_val_place v hno hbot p _ _
  have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | aliasFuel' + 1 => evalOwnNoAddr κ Φ (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel') := by
    conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    apply Eq.trans
    · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
    cases aliasFuel <;> dsimp only
  rw [hopl_eq, hona_eq]
  cases aliasFuel with
  | zero =>
    have hcon0 : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 0 = iprop(⌜False⌝) := by
      intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
    simp only [hcon0]; exact hfalse
  | succ af' => exact BIBase.BiEntails.rfl

private theorem evalOwnPlace_prim_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat)
    (hprim : match pty with
      | .Ref _ _ | .Box _ _ | .Array _ _ | .TypeVar _ _ | .TraitType _ _ _ _ _ | .Adt _ _ _ _ => False
      | _ => True) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  cases pty with
  | Ref _ _ | Box _ _ | Array _ _ | TypeVar _ _ | TraitType _ _ _ _ _ | Adt _ _ _ _ => exact False.elim hprim
  | Int it =>
    rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%n, %hv, Hpts⟩
      iexists (.Int n); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists n; ipureintro; exact ⟨hv.1, rfl, hv.2⟩ }
      · iexists n; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%n₁, %hv₁⟩, ⟨%n₂, %hv₂⟩⟩
      rcases hv₁ with ⟨hv1, rfl, hrep⟩
      rw [hv1] at hv₂; cases hv₂.1
      iexists n₁; isplitr; · { ipureintro; exact ⟨hv1, hrep⟩ }
      · iexact Hpts
  | Bool =>
    rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%b, %hv, Hpts⟩
      iexists (.Bool b); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists b; ipureintro; exact ⟨hv, rfl⟩ }
      · iexists b; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%b₁, %hv₁⟩, ⟨%b₂, %hv₂⟩⟩
      rw [hv₁.1] at hv₂; cases hv₂; rw [hv₁.2]
      iexists b₁; isplitr; · { ipureintro; exact hv₁.1 }
      · iexact Hpts
  | Char =>
    rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%c, %hv, Hpts⟩
      iexists (.Int (Int.ofNat c.toNat)); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists c; ipureintro; exact ⟨hv.1, rfl, hv.2⟩ }
      · iexists c; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%c₁, %hv₁⟩, ⟨%c₂, %hv₂⟩⟩
      rcases hv₁ with ⟨hv1, rfl, hrep⟩
      rw [hv1] at hv₂; cases hv₂.1
      iexists c₁; isplitr; · { ipureintro; exact ⟨hv1, hrep⟩ }
      · iexact Hpts
  | RawByte =>
    rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%b, %hv, Hpts⟩
      iexists (.Union [[b]]); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists b; ipureintro; exact ⟨hv, rfl⟩ }
      · iexists b; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%b₁, %hv₁⟩, ⟨%b₂, %hv₂⟩⟩
      rw [hv₁.1] at hv₂; cases hv₂; rw [hv₁.2]
      iexists b₁; isplitr; · { ipureintro; exact hv₁.1 }
      · iexact Hpts
  | FnDef =>
    rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%hv, Hpts⟩
      iexists (.Tuple []); isplitl [Hpts]; · iexact Hpts
      isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
      · ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%hv, %hmv⟩, _⟩
      subst hmv; isplitr; · { ipureintro; exact hv }
      · iexact Hpts
  | FnPtr =>
    rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
    simp only [concretizesApp_polyWith]
    unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%ptr, %hv, Hpts⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr (ptr.widen none)) rty'.ty) $$ Hpts
      iexists (.Ptr (ptr.widen none)); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iexists ptr; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
        · iexact Hv
      · iexists ptr; isplitr; · { ipureintro; exact hv }
        · iexact Hv
    · iintro ⟨%mv, Hpts, ⟨%ptr₁, ⟨%hv, %hmv⟩, _⟩, ⟨%ptr₂, %hv₂, _⟩⟩
      subst hmv; rw [hv] at hv₂; cases hv₂
      iexists ptr₁; isplitr; · { ipureintro; exact hv }
      · iexact Hpts
  | RawPtr pointee =>
    exact evalOwnPlace_rawPtr_iff_ownVal κ Φ nst hres_f hlist htrs hget_p (Or.inl ⟨pointee, rfl⟩) γt p v hno hbot aliasFuel
  | DynMetadata pointee =>
    exact evalOwnPlace_rawPtr_iff_ownVal κ Φ nst hres_f hlist htrs hget_p (Or.inr (Or.inl ⟨pointee, rfl⟩)) γt p v hno hbot aliasFuel
  | VTablePtr tid =>
    exact evalOwnPlace_rawPtr_iff_ownVal κ Φ nst hres_f hlist htrs hget_p (Or.inr (Or.inr ⟨tid, rfl⟩)) γt p v hno hbot aliasFuel
  | Never =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ nst hres_f hlist htrs hget_p (Or.inl rfl) γt p v hno hbot aliasFuel
  | Slice e =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ nst hres_f hlist htrs hget_p (Or.inr (Or.inl ⟨e, rfl⟩)) γt p v hno hbot aliasFuel
  | DynTrait tn trId assoc isF isU =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ nst hres_f hlist htrs hget_p
      (Or.inr (Or.inr (Or.inl ⟨tn, trId, assoc, isF, isU, rfl⟩))) γt p v hno hbot aliasFuel
  | Unsupported msg =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ nst hres_f hlist htrs hget_p
      (Or.inr (Or.inr (Or.inr ⟨msg, rfl⟩))) γt p v hno hbot aliasFuel
  | PtrMetadata _ =>
    exact evalOwnPlace_ptrMetadata_iff_ownVal κ Φ nst hres_f hlist htrs hget_p γt p v hno hbot aliasFuel
  | Pattern _ _ =>
    exact evalOwnPlace_pattern_iff_ownVal κ Φ nst hres_f hlist htrs hget_p γt p v hno hbot aliasFuel

private theorem evalOwnPlace_array_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    {rElem : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (hr_ty : rty'.ty = rElem.ty.Array mCount)
    (hlay_elem : rElem.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : Ty.Wf T pc.env.prog (rElem.ty.Array mCount))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat)
    (hstep_elem : ∀ vs, v = .array vs → vs.length = mCount.toNat → ∀ k w, w ∈ vs →
      evalOwnPlace κ Φ (TyApp.polyWith nst elem tyApps cArgs trArgs) γt
          (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) mv rElem.ty ∗
          concretizesApp κ (TyApp.polyWith nst elem tyApps cArgs trArgs) w mv aliasFuel ∗
          evalOwnNoAddr κ Φ (TyApp.polyWith nst elem tyApps cArgs trArgs) γt w aliasFuel)) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv (rElem.ty.Array mCount) ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  have hopl_eq := evalOwnPlace_array_eq κ Φ nst hres_f hlist htrs hget_p γt p v aliasFuel hno hbot
  have hona_eq := evalOwnNoAddr_array_eq κ Φ nst hres_f hlist htrs hget_p γt v aliasFuel hno hbot
  have hcon_eq := concretizesApp_array_eq κ nst hres_f hlist htrs hget_p v
  rw [hopl_eq, hona_eq]; simp only [hcon_eq _ aliasFuel]
  rw [hr_ty]
  cases v with
  | array vs =>
    dsimp only
    rw [hlay_elem]
    by_cases hlen : vs.length = mCount.toNat
    · have h_if : (vs.length == mCount.toNat) = true := beq_iff_eq.mpr hlen
      rw [h_if]; simp only [↓reduceIte]
      have har_iff := evalOwnPlaceArrayElems_iff_ownVal κ Φ
        (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem.ty p elemSz 0 γt vs
        (hstep_elem vs rfl hlen)
      have hsplit := fun mvs => live_place_pts_array_split (GF := GF) pc.env p (.own 1)
        mvs rElem.ty mCount elemSz elemAl hwf_arr hlay_elem
      isplit
      · iintro ⟨%id, %off, #Hm, Har⟩
        ihave Har' := har_iff.mp $$ Har
        icases Har' with ⟨%mvs, %hmvs, Hpts_e, Hc, Hna⟩
        ihave Hpts := (hsplit mvs).mpr $$ [Hm Hpts_e]
        · iexists id, off; isplitr; · iexact Hm
          isplitr; · { ipureintro; omega }
          · simp only [Nat.zero_add]; iexact Hpts_e
        iexists (.Tuple mvs); isplitl [Hpts]; · iexact Hpts
        isplitr [Hna]
        · isplitr; · { ipureintro; exact ⟨hlen, hmvs⟩ }
          · iexact Hc
        · isplitr; · { ipureintro; exact hlen }
          · iexact Hna
      · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
        cases mv with
        | Tuple mvs =>
          icases Hc with ⟨⟨_, %hmvs⟩, Hc⟩
          ihave Har := (hsplit mvs).mp $$ Hpts
          icases Har with ⟨%id, %off, #Hm, _, Hpts_e⟩
          iexists id, off; isplitr; · iexact Hm
          iapply har_iff.mpr
          iexists mvs; isplitr; · { ipureintro; exact hmvs }
          isplitl [Hpts_e]; · simp only [Nat.zero_add]; iexact Hpts_e
          · iframe Hc Hna
        | _ => icases Hc with %hf; cases hf
    · have hbf : (vs.length == mCount.toNat) = false := beq_false_of_ne hlen
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, Hc, %hf, _⟩; exact False.elim (hlen hf)
  | _ => dsimp only; exact hfalse

private theorem evalOwnPlace_adt_alias_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hkind : adt.kind = .Alias inner)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat)
    (hrec :
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      ∀ af', aliasFuel = af' + 1 →
        TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty' →
        evalOwnPlace κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af' ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
            concretizesApp κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v mv af' ∗
            evalOwnNoAddr κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v af')) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | af' + 1 =>
         guardAliasResolve
           (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty')
           (evalOwnPlace κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af')) := by
    conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    refine (match_clean_val_place v hno hbot p _ _).trans ?_
    rw [hadt, hct]; dsimp only; rw [hkind]
    cases aliasFuel <;> dsimp only
  have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | af' + 1 =>
         guardAliasResolve
           (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty')
           (evalOwnNoAddr κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v af')) := by
    conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    apply Eq.trans
    · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
    rw [hadt, hct]; dsimp only; rw [hkind]
    cases aliasFuel <;> dsimp only
  have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | af' + 1 =>
         iprop(⌜TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty'⌝ ∗
           concretizesApp κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v mv af')) := by
    intro mv
    conv => lhs; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
    dsimp only; rw [hadt]
    split
    · rename_i adt' mConsts'' rTraits'' hadt' hct'
      cases hadt'
      change resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts'', rTraits'') at hct'
      rw [hct] at hct'; cases hct'
      rw [hkind]; dsimp only
      cases aliasFuel <;> dsimp only
    · rename_i hne_ct
      exfalso; apply hne_ct adt mConsts' rTraits' rfl
      change resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits')
      exact hct
  rw [hopl_eq, hona_eq]; simp only [hcon_eq]
  cases aliasFuel with
  | zero => exact hfalse
  | succ af' =>
    dsimp only
    by_cases hf : TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty'
    · rw [guardAliasResolve_true hf, guardAliasResolve_true hf]
      have hr := hrec af' rfl hf
      isplit
      · iintro H
        ihave ⟨%mv, Hpts, Hc, Hna⟩ := hr.mp $$ H
        iexists mv; isplitl [Hpts]; · iexact Hpts
        isplitr [Hna]
        · isplitr; · { ipureintro; exact hf }
          · iexact Hc
        · iexact Hna
      · iintro ⟨%mv, Hpts, ⟨_, Hc⟩, Hna⟩
        iapply hr.mpr
        iexists mv; iframe Hpts Hc Hna
    · rw [guardAliasResolve_false hf, guardAliasResolve_false hf]
      isplit
      · iintro %h; cases h
      · iintro ⟨%mv, _, ⟨%h, _⟩, _⟩; exact False.elim (hf h)

mutual
  private theorem evalOwnPlacePoly_ownPlace_iff_ownVal
      (hFuel : BundleFuelStable T pc.bundle)
      (hSemWf : SemCtxOwnValWf sem)
      (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF)
      (hΦ : ∀ (t : TyApp) (rty : ResolvedTy),
        TyApp.TraitRefsWf T pc.env.prog t →
        TyAppNoCycleStubs t →
        TyApp.resolve? T pc κ t true 64 = .ok rty →
        rty.pointee.layout.isSized = true →
        ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ t v mv 64 ∗
              (Φ t).ownNoAddr γt v))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (rty : ResolvedTy)
      (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
      (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
      (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) true 64 = .ok rty)
      (hsized : rty.pointee.layout.isSized = true)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
      (huc : v.hasNoOuterUnsafeCell = true)
      (hadt_v : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true)
      (aliasFuel : Nat) :
      evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel ∗
          evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel) := by
    have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, %hf, _⟩; cases hf
    cases hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      rw [evalOwnPlace_polyWith (aliasFuel := _), evalOwnNoAddr_polyWith (aliasFuel := _)]
      simp only [concretizesApp_polyWith]
      unfold evalOwnPlacePoly evalOwnNoAddrPoly concretizesPolyApp
      rw [hres_f]; dsimp only; exact hfalse
    | ok rty' =>
      have hr_eq : rty' = rty := by
        have ht' := TyApp.resolve?_allowPo_mono pc κ hres_f
        rw [hres] at ht'; exact (Except.ok.inj ht').symm
      subst hr_eq
      have hres_f' := hres_f
      rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs false 64] at hres_f'
      obtain ⟨rTys, hlist, hrest0⟩ := except_bind_ok_laws hres_f'
      obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_laws hrest0
      have hpoly' := hpoly
      unfold MiniRust.Poly.resolvePoly? at hpoly'
      obtain ⟨pty, hget_p, hrest⟩ := except_bind_ok_laws hpoly'
      have htr_poly := TyApp.traitRefsWf_polyWith.mp htr
      have hnc_poly := tyAppNoCycleStubs_polyWith.mp hnc
      have hrTys_wf : ∀ r ∈ rTys, LLBC.Poly.ResolvedTyWf T pc.env.prog r :=
        TyApp.resolveList?_wf pc κ htr_poly.1 hlist
      have hrTrs_wf : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r :=
        TyApp.resolveTraitArgs?_wf pc κ htr_poly.2 htrs
      have hmonoWf : LLBC.Poly.MonoEnvWf T pc.env.prog
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
        LLBC.Poly.MonoEnvWf.of_empty_parents rfl hrTys_wf hrTrs_wf (fun _ h => by cases h)
      have hrTys_nc : ∀ r ∈ rTys, r.isCycleStub = false :=
        TyApp.resolveList?_isCycleStub_false κ hnc_poly.1 hlist
      have hrTrs_nc : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r :=
        TyApp.resolveTraitArgs?_noCycleStubs κ hnc_poly.2 htrs
      have henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false)
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
        LLBC.Poly.MonoEnvAll.of_empty_parents rfl hrTys_nc hrTrs_nc (fun _ h => by cases h)
      cases hpty : pty with
      | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _
      | Never | Slice _ | DynTrait _ _ _ _ _ | Unsupported _
      | PtrMetadata _ | Pattern _ _ =>
        rw [hpty] at hget_p
        exact evalOwnPlace_prim_iff_ownVal κ Φ nst hres_f hlist htrs hget_p γt p v hno hbot aliasFuel trivial
      | Ref mutbl inner =>
        rw [hpty] at hget_p
        exact evalOwnPlace_ref_iff_ownVal κ Φ nst hres_f hlist htrs hget_p γt p v hno hbot aliasFuel
      | Box inner alloc? =>
        rw [hpty] at hget_p
        exact evalOwnPlace_box_iff_ownVal κ Φ nst hres_f hlist htrs hget_p γt p v hno hbot aliasFuel
      | Array elem count =>
        rw [hpty] at hget_p hrest
        dsimp only at hrest
        obtain ⟨mCount, _, hrest1⟩ := except_bind_ok_laws hrest
        by_cases hneg : mCount < 0
        · simp [hneg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrest1
        · simp only [hneg, ↓reduceIte] at hrest1
          obtain ⟨rElem, helem63, hrest2⟩ := except_bind_ok_laws hrest1
          cases hl : Ty.layout? T (rElem.ty.Array mCount) with
          | none => rw [hl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
          | some lay =>
            rw [hl] at hrest2; dsimp only at hrest2
            cases hlay_arr : lay with
            | Sized arrSz arrAl =>
              rw [hlay_arr] at hrest2; dsimp only at hrest2
              replace hrest2 := except_ite_throw_ok_laws hrest2
              cases hpl : rElem.pointee.layout with
              | Sized elemSz elemAl =>
                rw [hpl] at hrest2; dsimp only at hrest2
                cases huc_r : rElem.pointee.unsafe_cells with
                | Sized _ =>
                  rw [huc_r] at hrest2
                  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest2
                  have hr_ty : rty'.ty = rElem.ty.Array mCount := by rw [← hrest2]
                  have hfrz_eq : rty'.pointee.freeze = rElem.pointee.freeze := by rw [← hrest2]
                  have htr_elem : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst elem tyApps cArgs trArgs) := by
                    rw [TyApp.traitRefsWf_polyWith]; exact htr_poly
                  have hnc_elem : TyAppNoCycleStubs (TyApp.polyWith nst elem tyApps cArgs trArgs) := by
                    rw [tyAppNoCycleStubs_polyWith]; exact hnc_poly
                  have helem_res : TyApp.resolve? T pc κ
                      (TyApp.polyWith nst elem tyApps cArgs trArgs) (false || mCount == 0) 64 = .ok rElem := by
                    rw [TyApp.resolve?_polyWith pc κ nst elem tyApps cArgs trArgs (false || mCount == 0) 64, hlist]
                    dsimp only [bind, Except.bind]; rw [htrs]; exact hFuel.up63 helem63
                  have helem_res_t : TyApp.resolve? T pc κ
                      (TyApp.polyWith nst elem tyApps cArgs trArgs) true 64 = .ok rElem :=
                    TyApp.resolve?_allowPo_mono pc κ helem_res
                  have hsz_elem : rElem.pointee.layout.isSized = true := by rw [hpl]; rfl
                  have hlay_elem : rElem.ty.layout? T = some (.Sized elemSz elemAl) := by
                    have hwf_e := TyApp.resolve?_wf pc κ htr_elem helem_res_t
                    rw [← hpl]; exact hwf_e.layout_eq
                  have hwf_arr : Ty.Wf T pc.env.prog (rElem.ty.Array mCount) := by
                    rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
                  refine evalOwnPlace_array_iff_ownVal κ Φ nst hres_f hlist htrs hget_p hr_ty hlay_elem hwf_arr
                    γt p v hno hbot aliasFuel ?_
                  intro vs hv_eq _hlen k w hw
                  have hlt : sizeOf w < sizeOf v := by
                    rw [hv_eq]
                    have hm := List.sizeOf_lt_of_mem hw
                    simp only [LLBCVal.array.sizeOf_spec]; omega
                  have hno_vs : vs.any LLBCVal.hasOuterLoan = false := by
                    rw [hv_eq] at hno; simpa using hno
                  have hbot_vs : vs.all LLBCVal.hasNoBot = true := by
                    rw [hv_eq] at hbot; simpa using hbot
                  have huc_vs : vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
                    rw [hv_eq] at huc
                    unfold LLBCVal.hasNoOuterUnsafeCell at huc
                    exact all_hasNoOuterUnsafeCell_of_attach huc
                  have hadt_w : rElem.pointee.freeze = true ∨ w.hasNoOuterAdt = true := by
                    rcases hadt_v with hfrz | hno_outer
                    · left; rw [← hfrz_eq]; exact hfrz
                    · right
                      rw [hv_eq] at hno_outer
                      simp only [LLBCVal.hasNoOuterAdt, List.all_eq_true] at hno_outer
                      exact hno_outer ⟨w, hw⟩ (List.mem_attach _ _)
                  exact evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                    (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem htr_elem hnc_elem helem_res_t hsz_elem γt
                    (placeOffset p ⟨k * elemSz.raw⟩) w
                    (hasOuterLoan_mem_of_list hw hno_vs)
                    (hasNoBot_mem_of_list hw hbot_vs)
                    (hasNoOuterUnsafeCell_mem_of_list hw huc_vs) hadt_w aliasFuel
                | _ => rw [huc_r] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
              | _ => rw [hpl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | _ => rw [hlay_arr] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      | TypeVar depth vid =>
        rw [hpty] at hget_p hrest
        dsimp only at hrest
        have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
            (if depth == 0 then
              match tyApps[vid]? with
              | some a => evalOwnPlace κ Φ a γt p v aliasFuel
              | none => iprop(⌜False⌝)
             else iprop(⌜False⌝)) := by
          conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
          dsimp only
          apply Eq.trans
          · exact match_clean_val_place v hno hbot p _ _
          by_cases hd : depth = 0
          · simp only [hd, beq_self_eq_true, ↓reduceIte]; cases tyApps[vid]? <;> rfl
          · simp [hd]
        have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
            (if depth == 0 then
              match tyApps[vid]? with
              | some a => evalOwnNoAddr κ Φ a γt v aliasFuel
              | none => iprop(⌜False⌝)
             else iprop(⌜False⌝)) := by
          conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
          dsimp only
          apply Eq.trans
          · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
          by_cases hd : depth = 0
          · simp only [hd, beq_self_eq_true, ↓reduceIte]; cases tyApps[vid]? <;> rfl
          · simp [hd]
        have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
            (if depth == 0 then
              match tyApps[vid]? with
              | some a => concretizesApp κ a v mv aliasFuel
              | none => iprop(⌜False⌝)
             else iprop(⌜False⌝)) := by
          intro mv
          conv => lhs; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
          dsimp only
          by_cases hd : depth = 0
          · simp only [hd, beq_self_eq_true, ↓reduceIte]; cases tyApps[vid]? <;> rfl
          · simp [hd]
        rw [hopl_eq, hona_eq]; simp only [hcon_eq]
        by_cases hd : depth = 0
        · subst hd
          simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at hrest ⊢
          cases harg : tyApps[vid]? with
          | none =>
            have hlen_r := TyApp.resolveList?_length pc κ hlist
            have hrn : rTys[vid]? = none :=
              List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp harg; omega)
            rw [hrn] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some a =>
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
              have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [TyApp.polyWith_sizeOf]; omega
            simp only
            cases hgetR : rTys[vid]? with
            | none => rw [hgetR] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
            | some r0 =>
              rw [hgetR] at hrest; dsimp only at hrest
              split at hrest
              · simp [Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at hrest
              · rename_i hnotpo
                simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest
                have hty_eq : r0.ty = rty'.ty := by rw [← hrest]
                have hpt_eq : r0.pointee = rty'.pointee := by rw [← hrest]
                have hatrue : TyApp.resolve? T pc κ a true 64 = .ok r0 :=
                  resolveList?_zip_mem_resolve? κ tyApps rTys hlist a r0
                    (mem_zip_of_getElem?_laws tyApps rTys vid a r0 harg hgetR)
                have htr_a : TyApp.TraitRefsWf T pc.env.prog a :=
                  htr_poly.1 a (List.mem_of_getElem? harg)
                have hnc_a : TyAppNoCycleStubs a :=
                  hnc_poly.1 a (List.mem_of_getElem? harg)
                have hsz_a : r0.pointee.layout.isSized = true := by rw [hpt_eq]; exact hsized
                have hadt_a : r0.pointee.freeze = true ∨ v.hasNoOuterAdt = true := by
                  rw [hpt_eq]; exact hadt_v
                have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ a r0 htr_a hnc_a
                  hatrue hsz_a γt p v hno hbot huc hadt_a aliasFuel
                rw [hty_eq] at ih
                exact ih
        · have hne_d : (depth == 0) = false := by simp [hd]
          simp only [hne_d, Bool.false_eq_true, ↓reduceIte]
          exact hfalse
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        rw [hpty] at hget_p
        cases aliasFuel with
        | zero =>
          have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v 0 = iprop(⌜False⌝) := by
            conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
            dsimp only; exact match_clean_val_place v hno hbot p _ _
          have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v 0 = iprop(⌜False⌝) := by
            conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
            dsimp only; exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
          have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 0 = iprop(⌜False⌝) := by
            intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
          rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse
        | succ af' =>
          cases hresTT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
              trId assocId extraTys extraConsts extraTrs nst with
          | none =>
            have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v (af' + 1) =
                (if isPureScalarTy rty'.ty then
                  iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
                    concretizesResolvedTy T pc rty'.ty v mv)
                 else iprop(⌜False⌝)) := by
              conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_place v hno hbot p _ _).trans ?_
              rw [hresTT]
            have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v (af' + 1) =
                (if isPureScalarTy rty'.ty then
                  iprop(∃ mv, concretizesResolvedTy T pc rty'.ty v mv)
                 else iprop(⌜False⌝)) := by
              conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _).trans ?_
              rw [hresTT]
            have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af' + 1) =
                (if isPureScalarTy rty'.ty then concretizesResolvedTy T pc rty'.ty v mv
                 else iprop(⌜False⌝)) := by
              intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
              dsimp only; rw [hresTT]
            rw [hopl_eq, hona_eq]; simp only [hcon_eq]
            by_cases hpure : isPureScalarTy rty'.ty = true
            · simp only [hpure, ↓reduceIte]
              isplit
              · iintro ⟨%mv, Hpts, #Hc⟩
                iexists mv; isplitl [Hpts]; · iexact Hpts
                isplitr; · iexact Hc
                · iexists mv; iexact Hc
              · iintro ⟨%mv, Hpts, Hc, _⟩
                iexists mv; iframe Hpts Hc
            · have hpure_f : isPureScalarTy rty'.ty = false := Bool.eq_false_iff.mpr hpure
              simp only [hpure_f, Bool.false_eq_true, ↓reduceIte]
              exact hfalse
          | some a =>
            have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v (af' + 1) =
                iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                        r_a.ty = rty'.ty ∧ r_a.pointee = rty'.pointee⌝ ∗
                  evalOwnPlace κ Φ a γt p v af') := by
              conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_place v hno hbot p _ _).trans ?_
              rw [hresTT]
            have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v (af' + 1) =
                iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                        r_a.ty = rty'.ty ∧ r_a.pointee = rty'.pointee⌝ ∗
                  evalOwnNoAddr κ Φ a γt v af') := by
              conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _).trans ?_
              rw [hresTT]
            have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af' + 1) =
                iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                        r_a.ty = rty'.ty ∧ r_a.pointee = rty'.pointee⌝ ∗
                  concretizesApp κ a v mv af') := by
              intro mv; conv => lhs; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]
              dsimp only; rw [hresTT]
            rw [hopl_eq, hona_eq]; simp only [hcon_eq]
            have htr_a : TyApp.TraitRefsWf T pc.env.prog a :=
              resolveTraitTypeApp?_traitRefsWf pc hrTys_wf hrTrs_wf htr_poly.1 htr_poly.2 hresTT
            have hnc_a : TyAppNoCycleStubs a :=
              resolveTraitTypeApp?_noCycleStubs pc hrTys_nc hrTrs_nc hnc_poly.1 hnc_poly.2 hresTT
            isplit
            · iintro ⟨⟨%r_a, %ha, %hty_eq, %hpt_eq⟩, Hopl⟩
              have ha_t := TyApp.resolve?_allowPo_mono pc κ ha
              have hsz_a : r_a.pointee.layout.isSized = true := by rw [hpt_eq]; exact hsized
              have hadt_a : r_a.pointee.freeze = true ∨ v.hasNoOuterAdt = true := by
                rw [hpt_eq]; exact hadt_v
              have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ a r_a htr_a hnc_a ha_t
                hsz_a γt p v hno hbot huc hadt_a af'
              rw [hty_eq] at ih
              ihave ⟨%mv, Hpts, Hc, Hna⟩ := ih.mp $$ Hopl
              iexists mv; isplitl [Hpts]; · iexact Hpts
              isplitl [Hc]
              · isplitr; · { ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩ }; iexact Hc
              · isplitr; · { ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩ }; iexact Hna
            · iintro ⟨%mv, Hpts, ⟨⟨%r_a, %ha, %hty_eq, %hpt_eq⟩, Hc⟩, ⟨_, Hna⟩⟩
              have ha_t := TyApp.resolve?_allowPo_mono pc κ ha
              have hsz_a : r_a.pointee.layout.isSized = true := by rw [hpt_eq]; exact hsized
              have hadt_a : r_a.pointee.freeze = true ∨ v.hasNoOuterAdt = true := by
                rw [hpt_eq]; exact hadt_v
              have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ a r_a htr_a hnc_a ha_t
                hsz_a γt p v hno hbot huc hadt_a af'
              rw [hty_eq] at ih
              isplitr; · { ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩ }
              iapply ih.mpr
              iexists mv; iframe Hpts Hc Hna
      | Adt declId tArgs cArgs' trArgs' =>
        rw [hpty] at hget_p hrest
        cases hadt : findAdt? pc.bundle declId with
        | error _ =>
          have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
            conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
            dsimp only
            apply Eq.trans
            · exact match_clean_val_place v hno hbot p _ _
            rw [hadt]
          have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel = iprop(⌜False⌝) := by
            conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
            dsimp only
            apply Eq.trans
            · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
            rw [hadt]
          have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel = iprop(⌜False⌝) := by
            intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]; dsimp only
            rw [hadt]
          rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse
        | ok adt =>
          cases hct : resolveConstsAndTraitsLocal T pc.bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
          | error _ =>
            have hopl_eq : evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
              conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              apply Eq.trans
              · exact match_clean_val_place v hno hbot p _ _
              rw [hadt, hct]
            have hona_eq : evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel = iprop(⌜False⌝) := by
              conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := _)]; unfold evalOwnNoAddrPoly; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              apply Eq.trans
              · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
              rw [hadt, hct]
            have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel = iprop(⌜False⌝) := by
              intro mv; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres_f, hlist, htrs, hget_p]; dsimp only
              rw [hadt]
              split
              · rename_i adt' mConsts'' rTraits'' hadt' hct'
                cases hadt'
                change resolveConstsAndTraitsLocal T pc.bundle
                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
                  .ok (mConsts'', rTraits'') at hct'
                rw [hct] at hct'; cases hct'
              · rfl
            rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse
          | ok cr =>
            rcases cr with ⟨mConsts', rTraits'⟩
            let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
            let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
            have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s :=
              mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr_poly.1 htr_poly.2 nst
            have htr_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr :=
              resolveConstsAndTraitsLocal_traitsWf _ hmonoWf cArgs' trArgs' mConsts' rTraits' hct
            have htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta :=
              buildTraitArgs_traitRefsWf htr_poly.1 htr_poly.2 htr_rt
            have hnc_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr :=
              resolveConstsAndTraitsLocal_traitsNoCycleStubs henv_nc hct
            have hnc_sub : ∀ s ∈ subApps, TyAppNoCycleStubs s :=
              mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc_poly.1 hnc_poly.2 nst
            have hnc_subTrs : ∀ ta ∈ subTrArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta :=
              buildTraitArgs_noCycleStubs hnc_poly.1 hnc_poly.2 hnc_rt
            have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
              resolveTraitArgs?_buildTraitArgs κ htrs hct
            cases hkind : adt.kind with
            | Alias inner =>
              have htr_inner : TyApp.TraitRefsWf T pc.env.prog
                  (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by
                rw [TyApp.traitRefsWf_polyWith]; exact ⟨htr_sub, htr_subTrs⟩
              have hnc_inner : TyAppNoCycleStubs
                  (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by
                rw [tyAppNoCycleStubs_polyWith]; exact ⟨hnc_sub, hnc_subTrs⟩
              refine evalOwnPlace_adt_alias_iff_ownVal κ Φ nst hres_f hlist htrs hget_p hadt hct hkind
                γt p v hno hbot aliasFuel ?_
              dsimp only
              intro af' _haf_eq hinner_f
              have hinner_t := TyApp.resolve?_allowPo_mono pc κ hinner_f
              exact evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                (TyApp.polyWith nst inner subApps mConsts' subTrArgs) rty' htr_inner hnc_inner
                hinner_t hsized γt p v hno hbot huc hadt_v af'
            | _ =>
              have hna : ∀ inner, adt.kind ≠ .Alias inner := by
                intro inner hk; rw [hkind] at hk; cases hk
              refine evalOwnPlace_adt_nonAlias_iff_ownVal hFuel hSemWf κ Φ hΦ nst
                htr hnc hres_f hlist htrs hget_p hpoly hadt hct hna hsized
                γt p v hno hbot huc hadt_v aliasFuel ?_ ?_
              · intro fields rTys63 rFields' sizedFields head vs hbox_f huc_f hkind_s
                  hsub_list hmap_adt hr_ty hv_eq hlen_sf_rf hfield_tys hfields_sz hfields_adt hlen_f
                let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                refine evalOwnPlaceFieldList_iff_ownVal κ Φ fieldApps p sizedFields γt vs ?_
                intro i hi1 hi2 hi3
                have hi_f : i < fields.length := by simpa [fieldApps] using hi1
                have hi_r : i < rFields'.length := by omega
                have hfa_i : fieldApps[i]'hi1 = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by
                  simp [fieldApps]
                have hm_res := mapM_resolvePoly_getElem
                  { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields' hmap_adt
                have hsf_eq : (sizedFields[i]'hi2).2 = (rFields'[i]'hi_r).ty := hfield_tys i hi_r hi2
                have hres_fi : TyApp.resolve? T pc κ (fieldApps[i]'hi1) false 64 = .ok (rFields'[i]'hi_r) := by
                  rw [hfa_i]; unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                  rw [hsubTrs]; exact hm_res.2 i hi_f hi_r
                have hres_fi_t := TyApp.resolve?_allowPo_mono pc κ hres_fi
                have htr_fi : TyApp.TraitRefsWf T pc.env.prog (fieldApps[i]'hi1) := by
                  rw [hfa_i, TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
                have hnc_fi : TyAppNoCycleStubs (fieldApps[i]'hi1) := by
                  rw [hfa_i, tyAppNoCycleStubs_poly]; exact ⟨hnc_sub, hnc_subTrs⟩
                have hlt : sizeOf (vs[i]'hi3) < sizeOf v := by
                  rw [hv_eq]
                  have hm := List.sizeOf_lt_of_mem (List.getElem_mem hi3)
                  simp only [LLBCVal.tuple.sizeOf_spec]; omega
                have hno_vs : vs.any LLBCVal.hasOuterLoan = false := by
                  rw [hv_eq] at hno; simpa using hno
                have hbot_vs : vs.all LLBCVal.hasNoBot = true := by
                  rw [hv_eq] at hbot; simpa using hbot
                have huc_vs : vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
                  rw [hv_eq] at huc
                  unfold LLBCVal.hasNoOuterUnsafeCell at huc
                  exact all_hasNoOuterUnsafeCell_of_attach huc
                have hw_m := List.getElem_mem hi3
                have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                  (fieldApps[i]'hi1) (rFields'[i]'hi_r) htr_fi hnc_fi hres_fi_t
                  (hfields_sz i hi_r) γt
                  (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3)
                  (hasOuterLoan_mem_of_list hw_m hno_vs)
                  (hasNoBot_mem_of_list hw_m hbot_vs)
                  (hasNoOuterUnsafeCell_mem_of_list hw_m huc_vs)
                  (hfields_adt i hi_r hi3) aliasFuel
                rw [hsf_eq]; exact ih
              · intro variants rTys63 vmap dt disc size align d vs vn vd vFields
                  var vSized vHead rFs' hbox_f huc_f hkind_e hsub_list hr_ty hv_eq
                  hvf hvg hvt hmap_adt hlen_vs_rf hfield_tys hfields_sz hfields_adt hlen_vf
                let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                refine evalOwnPlaceFieldList_iff_ownVal κ Φ vFieldApps p vSized γt vs ?_
                intro i hi1 hi2 hi3
                have hi_f : i < vFields.length := by simpa [vFieldApps] using hi1
                have hi_r : i < rFs'.length := by omega
                have hfa_i : vFieldApps[i]'hi1 = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by
                  simp [vFieldApps]
                have hm_res := mapM_resolvePoly_getElem
                  { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } vFields rFs' hmap_adt
                have hsf_eq : (vSized[i]'hi2).2 = (rFs'[i]'hi_r).ty := hfield_tys i hi_r hi2
                have hres_fi : TyApp.resolve? T pc κ (vFieldApps[i]'hi1) false 64 = .ok (rFs'[i]'hi_r) := by
                  rw [hfa_i]; unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                  rw [hsubTrs]; exact hm_res.2 i hi_f hi_r
                have hres_fi_t := TyApp.resolve?_allowPo_mono pc κ hres_fi
                have htr_fi : TyApp.TraitRefsWf T pc.env.prog (vFieldApps[i]'hi1) := by
                  rw [hfa_i, TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
                have hnc_fi : TyAppNoCycleStubs (vFieldApps[i]'hi1) := by
                  rw [hfa_i, tyAppNoCycleStubs_poly]; exact ⟨hnc_sub, hnc_subTrs⟩
                have hlt : sizeOf (vs[i]'hi3) < sizeOf v := by
                  rw [hv_eq]
                  have hm := List.sizeOf_lt_of_mem (List.getElem_mem hi3)
                  simp only [LLBCVal.variant.sizeOf_spec]; omega
                have hno_vs : vs.any LLBCVal.hasOuterLoan = false := by
                  rw [hv_eq] at hno; simpa using hno
                have hbot_vs : vs.all LLBCVal.hasNoBot = true := by
                  rw [hv_eq] at hbot; simpa using hbot
                have huc_vs : vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
                  rw [hv_eq] at huc
                  unfold LLBCVal.hasNoOuterUnsafeCell at huc
                  exact all_hasNoOuterUnsafeCell_of_attach huc
                have hw_m := List.getElem_mem hi3
                have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                  (vFieldApps[i]'hi1) (rFs'[i]'hi_r) htr_fi hnc_fi hres_fi_t
                  (hfields_sz i hi_r) γt
                  (placeOffset p (vSized[i]'hi2).1) (vs[i]'hi3)
                  (hasOuterLoan_mem_of_list hw_m hno_vs)
                  (hasNoBot_mem_of_list hw_m hbot_vs)
                  (hasNoOuterUnsafeCell_mem_of_list hw_m huc_vs)
                  (hfields_adt i hi_r hi3) aliasFuel
                rw [hsf_eq]; exact ih
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; exact hlt)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnPlace_rec_ownPlace_iff_ownVal
      (hFuel : BundleFuelStable T pc.bundle)
      (hSemWf : SemCtxOwnValWf sem)
      (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF)
      (hΦ : ∀ (t : TyApp) (rty : ResolvedTy),
        TyApp.TraitRefsWf T pc.env.prog t →
        TyAppNoCycleStubs t →
        TyApp.resolve? T pc κ t true 64 = .ok rty →
        rty.pointee.layout.isSized = true →
        ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ t v mv 64 ∗
              (Φ t).ownNoAddr γt v))
      (t : TyApp) (rty : ResolvedTy)
      (htr : TyApp.TraitRefsWf T pc.env.prog t)
      (hnc : TyAppNoCycleStubs t)
      (hres : TyApp.resolve? T pc κ t true 64 = .ok rty)
      (hsized : rty.pointee.layout.isSized = true)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
      (huc : v.hasNoOuterUnsafeCell = true)
      (hadt_v : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true)
      (aliasFuel : Nat) :
      evalOwnPlace κ Φ t γt p v aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv aliasFuel ∗
          evalOwnNoAddr κ Φ t γt v aliasFuel) := by
    cases t with
    | base i =>
      unfold TyApp.resolve? at hres
      unfold evalOwnPlace concretizesApp evalOwnNoAddr
      cases hget : κ.tyArgs[i]? with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; dsimp only at hres
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Pure.pure, Except.pure, Except.ok.injEq] at hres
        subst hres
        exact I.ownPlace_iff_ownVal γt p v hsized hno hbot huc hadt_v
    | assoc c a =>
      unfold TyApp.resolve? at hres
      unfold evalOwnPlace concretizesApp evalOwnNoAddr
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; dsimp only at hres
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Pure.pure, Except.pure, Except.ok.injEq] at hres
        subst hres
        exact I.ownPlace_iff_ownVal γt p v hsized hno hbot huc hadt_v
    | poly id tyApps cArgs trArgs =>
      exact evalOwnPlacePoly_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
        true id tyApps cArgs trArgs rty htr hnc hres hsized γt p v hno hbot huc hadt_v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      exact evalOwnPlacePoly_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
        false id tyApps cArgs trArgs rty htr hnc hres hsized γt p v hno hbot huc hadt_v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      (try rename_i ht_rw; try rw [ht_rw])
      simp only [TyApp.polyWith, Bool.false_eq_true, ↓reduceIte]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega
end

private theorem limitPreserving_ownPlace_iff_ownVal
    (κ : InstCtx T GF pc sem) :
    LimitPreserving (fun (Φ : TyApp → SemTyPreds GF) =>
      ∀ (t : TyApp) (rty : ResolvedTy),
        TyApp.TraitRefsWf T pc.env.prog t →
        TyAppNoCycleStubs t →
        TyApp.resolve? T pc κ t true 64 = .ok rty →
        rty.pointee.layout.isSized = true →
        ∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
          v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ t v mv 64 ∗
              (Φ t).ownNoAddr γt v)) := by
  refine LimitPreserving.ext (P := fun (Φ : TyApp → SemTyPreds GF) =>
    ∀ (t : TyApp) (rty : ResolvedTy) (_ : TyApp.TraitRefsWf T pc.env.prog t)
      (_ : TyAppNoCycleStubs t) (_ : TyApp.resolve? T pc κ t true 64 = .ok rty)
      (_ : rty.pointee.layout.isSized = true)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (_ : v.hasOuterLoan = false) (_ : v.hasNoBot = true) (_ : v.hasNoOuterUnsafeCell = true)
      (_ : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true),
      ((Φ t).ownPlace γt p v ⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv 64 ∗
          (Φ t).ownNoAddr γt v)) ∧
      (iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv 64 ∗
          (Φ t).ownNoAddr γt v) ⊢@{IProp GF}
        (Φ t).ownPlace γt p v)) ?_ ?_
  · intro Φ
    constructor
    · intro h t rty htr hnc hres hsz γt p v hno hbot huc hadt_v
      exact ⟨(h t rty htr hnc hres hsz γt p v hno hbot huc hadt_v).1,
             (h t rty htr hnc hres hsz γt p v hno hbot huc hadt_v).2⟩
    · intro h t rty htr hnc hres hsz γt p v hno hbot huc hadt_v
      exact ⟨(h t rty htr hnc hres hsz γt p v hno hbot huc hadt_v).mp,
             (h t rty htr hnc hres hsz γt p v hno hbot huc hadt_v).mpr⟩
  · refine LimitPreserving.forall _ fun t =>
      LimitPreserving.forall _ fun rty =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun γt =>
      LimitPreserving.forall _ fun p =>
      LimitPreserving.forall _ fun v =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ => ?_
    have hne1 : OFE.NonExpansive (fun (Φ : TyApp → SemTyPreds GF) => (Φ t).ownPlace γt p v) :=
      ⟨fun _ _ _ h => (SemTyPreds.dist_iff.mp (h t)).2.2.1 γt p v⟩
    have hne2 : OFE.NonExpansive (fun (Φ : TyApp → SemTyPreds GF) =>
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv 64 ∗ (Φ t).ownNoAddr γt v)) :=
      ⟨fun _ _ _ h => exists_ne fun _ =>
        sep_ne.ne .rfl (sep_ne.ne .rfl ((SemTyPreds.dist_iff.mp (h t)).2.1 γt v))⟩
    haveI := hne1
    haveI := hne2
    exact LimitPreserving.and
      (BI.LimitPreserving.entails _ _)
      (BI.LimitPreserving.entails _ _)

theorem evalTyAppPreds_ownPlace_iff_ownVal_allowPo
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t true 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true)
    (hadt_v : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesApp κ t v mv 64 ∗
        (evalTyAppPreds κ t).ownNoAddr γt v) := by
  have hall : ∀ (t : TyApp) (rty : ResolvedTy),
      TyApp.TraitRefsWf T pc.env.prog t →
      TyAppNoCycleStubs t →
      TyApp.resolve? T pc κ t true 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      ∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
        (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesApp κ t v mv 64 ∗
            (evalTyAppPreds κ t).ownNoAddr γt v) := by
    refine OFE.ContractiveHom.fixpoint_ind (Function.toContractiveHom (evalStep κ))
      (fun Φ => ∀ (t : TyApp) (rty : ResolvedTy),
        TyApp.TraitRefsWf T pc.env.prog t →
        TyAppNoCycleStubs t →
        TyApp.resolve? T pc κ t true 64 = .ok rty →
        rty.pointee.layout.isSized = true →
        ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ t v mv 64 ∗
              (Φ t).ownNoAddr γt v))
      (fun _ => default)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        isplit
        · iintro H; iexfalso; iexact H
        · iintro ⟨%mv, _, _, H⟩; iexact H)
      (fun Φ hΦ t rty htr hnc hres hsz γt p v hno hbot huc hadt_v =>
        evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ t rty htr hnc hres hsz γt p v hno hbot huc hadt_v 64)
      (limitPreserving_ownPlace_iff_ownVal κ)
  exact hall t rty htr hnc hres hsized γt p v hno hbot huc hadt_v

theorem evalTyAppPreds_ownPlace_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true)
    (hadt_v : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesApp κ t v mv 64 ∗
        (evalTyAppPreds κ t).ownNoAddr γt v) :=
  evalTyAppPreds_ownPlace_iff_ownVal_allowPo hFuel hSemWf κ htr hnc
    (TyApp.resolve?_allowPo_mono pc κ hres) hsized γt p v hno hbot huc hadt_v

theorem ownValPlace_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true)
    (hadt_v : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    ownValPlace κ γt p pty v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesPoly κ pty v mv ∗
        ownValNoAddr κ γt pty v) := by
  apply evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ
    (TyApp.traitRefsWf_ofPoly κ pty) (tyAppNoCycleStubs_ofPoly κ pty) _ hsized γt p v hno hbot huc hadt_v
  rw [TyApp.resolve?_ofPoly pc κ pty false 64]
  exact hres

end OwnPlaceIffOwnVal

end LLBC
