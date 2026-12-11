import Proofs.LLBC.Poly.MonoSound
import Proofs.LLBC.Poly.ResolvePolyBeq

/-!
# `MonoIdsFit`, `MonoState.Wf`, and Full `MonoState.Sub` Preservation (Section 4b)

Completes Section 4b of the relational monomorphization soundness proof on top of
`LLBC.Poly.MonoSound`:
1. `MonoIdsFit` and `MonoIdsFit.of_rawSub`.
2. `MonoState.WfPending` / `MonoState.Wf` and full `MonoState.Sub` preservation
   through `resolveCallee?`, `internBuiltinSizedVTable?`, `internVTable?`,
   `internSynthesizedVTable?`, `lowerConst?`, `lowerPlace?`, `lowerValueList?`,
   `lowerValue?`, `lowerStmt?`, `lowerArg?`, `lowerArgsAndRet?`, `lowerTerm?`,
   `instantiateSpecialOp?`, `instantiatePolyFunction?`, and `instantiateFunction?`.
-/

namespace LLBC.Poly

open MiniRust.Poly
open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 1: `MonoIdsFit`, `MonoState.Wf`, and Full `MonoState.Sub` Preservation -/

section WfAndSubPreservation

theorem localName_mkName_ne {n1 n2 : Nat} (h1 : n1 < UInt32.size) (h2 : n2 < UInt32.size)
    (hne : n1 ≠ n2) : (⟨mkName n1⟩ : LocalName) ≠ ⟨mkName n2⟩ :=
  fun h => hne (mkName_inj h1 h2 (congrArg LocalName.raw h))

theorem bbName_mkName_ne {n1 n2 : Nat} (h1 : n1 < UInt32.size) (h2 : n2 < UInt32.size)
    (hne : n1 ≠ n2) : (⟨mkName n1⟩ : BbName) ≠ ⟨mkName n2⟩ :=
  fun h => hne (mkName_inj h1 h2 (congrArg BbName.raw h))

/-- `UInt32` bounds on the three monotonically increasing ID counters in `MonoState`. -/
structure MonoIdsFit (st : MonoState) : Prop where
  fn_lt   : st.nextFnId < UInt32.size
  vt_lt   : st.nextVTableId < UInt32.size
  prom_lt : st.nextPromotedGlobalId < UInt32.size

theorem MonoIdsFit.of_rawSub {st1 st2 : MonoState}
    (hsub : MonoState.RawSub st1 st2) (hfit : MonoIdsFit st2) : MonoIdsFit st1 where
  fn_lt   := Nat.lt_of_le_of_lt hsub.nextFn_le hfit.fn_lt
  vt_lt   := Nat.lt_of_le_of_lt hsub.nextVt_le hfit.vt_lt
  prom_lt := Nat.lt_of_le_of_lt hsub.nextProm_le hfit.prom_lt

theorem list_forIn_except_rel {α β : Type} (xs : List α) (init bFinal : β)
    (f : α → β → Except String (ForInStep β))
    (R : β → β → Prop) (hRefl : ∀ b, R b b) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (hStepMono : ∀ a ∈ xs, ∀ b step, f a b = .ok step →
      match step with | .done b' => R b b' | .yield b' => R b b')
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    R init bFinal := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun; exact hRefl _
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at hRun
    | ok step =>
      have hRx := hStepMono x (List.mem_cons_self ..) init step hf
      simp only [hf, bind, Except.bind] at hRun
      cases step with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hRun
        subst hRun; exact hRx
      | yield b' =>
        have hRest := ih b' (fun a ha b s hs => hStepMono a (List.mem_cons_of_mem _ ha) b s hs) hRun
        exact hTrans _ _ _ hRx hRest

theorem list_forIn_except_inv_fit {α β : Type} (xs : List α) (init bFinal : β)
    (f : α → β → Except String (ForInStep β))
    (R : β → β → Prop) (hRefl : ∀ b, R b b) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (Fit : β → Prop) (hFitAnti : ∀ b1 b2, R b1 b2 → Fit b2 → Fit b1)
    (P : β → Prop)
    (hInit : P init)
    (hStepMono : ∀ a ∈ xs, ∀ b step, f a b = .ok step →
      match step with | .done b' => R b b' | .yield b' => R b b')
    (hStepP : ∀ a ∈ xs, ∀ b, P b → ∀ step, f a b = .ok step →
      match step with | .done b' => Fit b' → P b' | .yield b' => Fit b' → P b')
    (hFitFinal : Fit bFinal)
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    P bFinal := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun; exact hInit
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at hRun
    | ok step =>
      simp only [hf, bind, Except.bind] at hRun
      cases step with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hRun
        subst hRun
        exact hStepP x (List.mem_cons_self ..) init hInit (.done b') hf hFitFinal
      | yield b' =>
        have hRestMono := list_forIn_except_rel rest b' bFinal f R hRefl hTrans
          (fun a ha b s hs => hStepMono a (List.mem_cons_of_mem _ ha) b s hs) hRun
        have hFitB' : Fit b' := hFitAnti b' bFinal hRestMono hFitFinal
        have hPB' : P b' := hStepP x (List.mem_cons_self ..) init hInit (.yield b') hf hFitB'
        exact ih b' hPB'
          (fun a ha b s hs => hStepMono a (List.mem_cons_of_mem _ ha) b s hs)
          (fun a ha b hb s hs => hStepP a (List.mem_cons_of_mem _ ha) b hb s hs)
          hRun

theorem range_forIn_except_inv_fit {β : Type} (range : Std.Legacy.Range) (init bFinal : β)
    (f : Nat → β → Except String (ForInStep β))
    (R : β → β → Prop) (hRefl : ∀ b, R b b) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (Fit : β → Prop) (hFitAnti : ∀ b1 b2, R b1 b2 → Fit b2 → Fit b1)
    (P : β → Prop)
    (hInit : P init)
    (hStepMono : ∀ i ∈ range, ∀ b step, f i b = .ok step →
      match step with | .done b' => R b b' | .yield b' => R b b')
    (hStepP : ∀ i ∈ range, ∀ b, P b → ∀ step, f i b = .ok step →
      match step with | .done b' => Fit b' → P b' | .yield b' => Fit b' → P b')
    (hFitFinal : Fit bFinal)
    (hRun : ForIn.forIn range init f = .ok bFinal) :
    P bFinal := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hRun
  exact list_forIn_except_inv_fit _ init bFinal f R hRefl hTrans Fit hFitAnti P hInit
    (fun i hi b s hs => hStepMono i (Std.Legacy.Range.mem_of_mem_range' hi) b s hs)
    (fun i hi b hb s hs => hStepP i (Std.Legacy.Range.mem_of_mem_range' hi) b hb s hs)
    hFitFinal hRun

/-- Well-formedness invariant on `MonoState`, parameterized by `pendingVt` (the list of
    vtable names currently reserved on the call stack of `internVTable?`/`internSynthesizedVTable?`/
    `internBuiltinSizedVTable?` and not yet inserted into `st.vtables`). -/
structure MonoState.WfPending (T : Type) [Target T] (bundle : PolyBundle)
    (pendingVt : List VTableName) (st : MonoState) : Prop where
  assigned_nodup        : (st.assigned.map Prod.fst).Nodup
  assigned_beq_pw       : st.assigned.Pairwise (fun a b => (a.1 == b.1) = false)
  assigned_ids          : ∀ p ∈ st.assigned, ∃ n < st.nextFnId, p.2 = ⟨mkName n⟩
  assignedByFun_sub     : ∀ fid p, p ∈ st.assignedByFun.getD fid [] → p ∈ st.assigned ∧ p.1.funId = fid
  assignedByFun_compl   : ∀ p ∈ st.assigned, p ∈ st.assignedByFun.getD p.1.funId []
  worklist_sub          : ∀ p ∈ st.worklist, p ∈ st.assigned
  worklist_nodup        : (st.worklist.map Prod.snd).Nodup
  worklist_notin_funs   : ∀ p ∈ st.worklist, st.functions.get p.2 = none
  funs_ids              : ∀ fnName fn, st.functions.get fnName = some fn → ∃ n < st.nextFnId, fnName = ⟨mkName n⟩
  assigned_compl        : ∀ p ∈ st.assigned, p ∈ st.worklist ∨ ∃ fn, st.functions.get p.2 = some fn
  dropShims_nodup       : (st.dropShims.map Prod.fst).Nodup
  dropShims_beq_pw      : st.dropShims.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.1 == b.1.2.1 && a.1.2.2.beqExact b.1.2.2) = false)
  dropShims_funs        : ∀ p ∈ st.dropShims, ∃ fn, st.functions.get p.2 = some fn
  vtableMethodShims_nodup : (st.vtableMethodShims.map Prod.fst).Nodup
  vtableMethodShims_funs  : ∀ p ∈ st.vtableMethodShims, ∃ fn, st.functions.get p.2 = some fn
  superGetters_nodup    : (st.superGetters.map Prod.fst).Nodup
  superGetters_funs     : ∀ p ∈ st.superGetters, ∃ fn, st.functions.get p.2 = some fn
  dynTramp_nodup        : (st.dynTrampolines.map Prod.fst).Nodup
  dynTramp_funs         : ∀ p ∈ st.dynTrampolines, ∃ fn, st.functions.get p.2 = some fn
  staticGetters_nodup   : (st.staticGlobalGetters.map Prod.fst).Nodup
  staticGetters_funs    : ∀ p ∈ st.staticGlobalGetters, ∃ fn, st.functions.get p.2 = some fn
  staticGetters_globals : ∀ p ∈ st.staticGlobalGetters, p.1.1 ∈ st.usedGlobals
  staticInitAddrs_funs     : ∀ p ∈ st.staticInitAddrs, ∃ fn, st.functions.get p.2 = some fn
  staticInitAddrs_nodup    : (st.staticInitAddrs.map Prod.fst).Nodup
  builtinCopyClones_funs   : ∀ p ∈ st.builtinCopyClones, ∃ fn, st.functions.get p.2 = some fn
  builtinCopyClones_beq_pw : st.builtinCopyClones.Pairwise (fun a b => (a.1.1 == b.1.1 && a.1.2.beqExact b.1.2) = false)
  constInitCaches_beq_pw   : st.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false)
  staticInitData_nodup     : (st.staticInitData.map Prod.fst).Nodup
  promoted_ids             : ∀ p ∈ st.promotedGlobals, ∃ n < st.nextPromotedGlobalId, p.1 = ⟨mkName n⟩
  promoted_nodup           : (st.promotedGlobals.map Prod.fst).Nodup
  staticInitLock_prom      : ∀ lockName, st.staticInitLockGlobal? = some lockName →
    (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals
  staticInitData_prom      : ∀ gid bufName flagName, (gid, bufName, flagName) ∈ st.staticInitData →
    (∃ bufG, (bufName, bufG) ∈ st.promotedGlobals) ∧
    (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals ∧
    ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
      resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
      gTy.layout? T = some (.Sized sz al) →
      (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ st.promotedGlobals
  constInitCaches_prom     : ∀ fid env' retBufName flagName, ((fid, env'), retBufName, flagName) ∈ st.constInitCaches →
    EnvNoCycleStubs env' ∧
    EnvDynKeysNorm env' ∧
    (∃ bufG, (retBufName, bufG) ∈ st.promotedGlobals) ∧
    (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals ∧
    ∀ env, (env' == env) = true → EnvNoCycleStubs env → EnvDynKeysNorm env →
      ∀ pf id' retPoly retTy sz al, findFun? bundle fid = .ok pf →
        pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) →
        resolvePolyTy? T bundle env retPoly = .ok retTy →
        retTy.layout? T = some (.Sized sz al) →
        (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st.promotedGlobals
  promoted_cache_disj      :
    (st.staticInitLockGlobal?.toList ++
     st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
     st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2])).Nodup
  assigned_env_noCycle     : ∀ p ∈ st.assigned, EnvNoCycleStubs p.1.env
  assigned_env_norm        : ∀ p ∈ st.assigned, EnvDynKeysNorm p.1.env
  vtAssigned_nodup      : (st.vtableAssigned.map Prod.fst).Nodup
  vtAssigned_beq_pw     : st.vtableAssigned.Pairwise (fun a b => (a.1 == b.1) = false)
  vtAssigned_ids        : ∀ p ∈ st.vtableAssigned, ∃ n < st.nextVTableId, p.2 = ⟨mkName n⟩
  synthVt_nodup         : (st.synthVTables.map Prod.fst).Nodup
  synthVt_beq_pw        : st.synthVTables.Pairwise (fun a b => (a.1 == b.1) = false)
  synthVt_ids           : ∀ p ∈ st.synthVTables, ∃ n < st.nextVTableId, p.2 = ⟨mkName n⟩
  builtinVt_nodup       : (st.builtinSizedVTables.map Prod.fst).Nodup
  builtinVt_beq_pw      : st.builtinSizedVTables.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.1 == b.1.2.1 && optTrBeqExact a.1.2.2 b.1.2.2) = false)
  builtinVt_ids         : ∀ p ∈ st.builtinSizedVTables, ∃ n < st.nextVTableId, p.2 = ⟨mkName n⟩
  vtables_ids           : ∀ vn vt, st.vtables.get vn = some vt → ∃ n < st.nextVTableId, vn = ⟨mkName n⟩
  pending_ids           : ∀ vn ∈ pendingVt, ∃ n < st.nextVTableId, vn = ⟨mkName n⟩
  vtAssigned_compl      : ∀ p ∈ st.vtableAssigned, p.2 ∈ pendingVt ∨ ∃ vt, st.vtables.get p.2 = some vt
  synthVt_compl         : ∀ p ∈ st.synthVTables, p.2 ∈ pendingVt ∨ ∃ vt, st.vtables.get p.2 = some vt
  builtinVt_compl       : ∀ p ∈ st.builtinSizedVTables, p.2 ∈ pendingVt ∨ ∃ vt, st.vtables.get p.2 = some vt

/-- Top-level well-formedness invariant on `MonoState` (no pending uninserted vtables). -/
abbrev MonoState.Wf (T : Type) [Target T] (bundle : PolyBundle) (st : MonoState) : Prop :=
  MonoState.WfPending T bundle [] st

/-- Project `MonoState.WfPending` down to `MonoState.CachesCoherent`. -/
theorem MonoState.WfPending.toCachesCoherent {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {st : MonoState}
    (hwf : MonoState.WfPending T bundle pending st) : MonoState.CachesCoherent T bundle st where
  assignedByFun_sub        := hwf.assignedByFun_sub
  assignedByFun_compl      := hwf.assignedByFun_compl
  assigned_beq_pw          := hwf.assigned_beq_pw
  vtAssigned_beq_pw        := hwf.vtAssigned_beq_pw
  synthVt_beq_pw           := hwf.synthVt_beq_pw
  builtinVt_beq_pw         := hwf.builtinVt_beq_pw
  dropShims_beq_pw         := hwf.dropShims_beq_pw
  vtableMethodShims_nodup  := hwf.vtableMethodShims_nodup
  superGetters_nodup       := hwf.superGetters_nodup
  dynTramp_nodup           := hwf.dynTramp_nodup
  builtinCopyClones_beq_pw := hwf.builtinCopyClones_beq_pw
  staticGetters_nodup      := hwf.staticGetters_nodup
  staticInitAddrs_nodup    := hwf.staticInitAddrs_nodup
  constInitCaches_beq_pw   := hwf.constInitCaches_beq_pw
  staticInitData_nodup     := hwf.staticInitData_nodup
  promoted_ids             := hwf.promoted_ids
  promoted_nodup           := hwf.promoted_nodup
  staticInitLock_prom      := hwf.staticInitLock_prom
  staticInitData_prom      := hwf.staticInitData_prom
  constInitCaches_prom     := hwf.constInitCaches_prom
  promoted_cache_disj      := hwf.promoted_cache_disj

private theorem staticInitLock_prom_mono
    {lock? : Option GlobalName} {prom1 prom2 : List (GlobalName × Global)}
    (hmono : ∀ p, p ∈ prom1 → p ∈ prom2)
    (h : ∀ lockName, lock? = some lockName →
      (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ prom1) :
    ∀ lockName, lock? = some lockName →
      (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ prom2 :=
  fun lockName hl => hmono _ (h lockName hl)

private theorem staticInitData_prom_mono {T : Type} [Target T] {bundle : PolyBundle}
    {data : List (Nat × GlobalName × GlobalName)} {prom1 prom2 : List (GlobalName × Global)}
    (hmono : ∀ p, p ∈ prom1 → p ∈ prom2)
    (h : ∀ gid bufName flagName, (gid, bufName, flagName) ∈ data →
      (∃ bufG, (bufName, bufG) ∈ prom1) ∧
      (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ prom1 ∧
      ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
        gTy.layout? T = some (.Sized sz al) →
        (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ prom1) :
    ∀ gid bufName flagName, (gid, bufName, flagName) ∈ data →
      (∃ bufG, (bufName, bufG) ∈ prom2) ∧
      (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ prom2 ∧
      ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
        gTy.layout? T = some (.Sized sz al) →
        (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ prom2 := by
  intro gid bufName flagName hmem
  rcases h gid bufName flagName hmem with ⟨⟨bufG, hbuf⟩, hflag, hsz⟩
  exact ⟨⟨bufG, hmono _ hbuf⟩, hmono _ hflag, fun g gTy sz al hg hty hlay => hmono _ (hsz g gTy sz al hg hty hlay)⟩

private theorem constInitCaches_prom_mono {T : Type} [Target T] {bundle : PolyBundle}
    {caches : List ((Nat × MonoEnv) × GlobalName × GlobalName)} {prom1 prom2 : List (GlobalName × Global)}
    (hmono : ∀ p, p ∈ prom1 → p ∈ prom2)
    (h : ∀ fid env' retBufName flagName, ((fid, env'), retBufName, flagName) ∈ caches →
      EnvNoCycleStubs env' ∧
      EnvDynKeysNorm env' ∧
      (∃ bufG, (retBufName, bufG) ∈ prom1) ∧
      (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ prom1 ∧
      ∀ env, (env' == env) = true → EnvNoCycleStubs env → EnvDynKeysNorm env →
        ∀ pf id' retPoly retTy sz al, findFun? bundle fid = .ok pf →
          pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) →
          resolvePolyTy? T bundle env retPoly = .ok retTy →
          retTy.layout? T = some (.Sized sz al) →
          (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ prom1) :
    ∀ fid env' retBufName flagName, ((fid, env'), retBufName, flagName) ∈ caches →
      EnvNoCycleStubs env' ∧
      EnvDynKeysNorm env' ∧
      (∃ bufG, (retBufName, bufG) ∈ prom2) ∧
      (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ prom2 ∧
      ∀ env, (env' == env) = true → EnvNoCycleStubs env → EnvDynKeysNorm env →
        ∀ pf id' retPoly retTy sz al, findFun? bundle fid = .ok pf →
          pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) →
          resolvePolyTy? T bundle env retPoly = .ok retTy →
          retTy.layout? T = some (.Sized sz al) →
          (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ prom2 := by
  intro fid env' retBufName flagName hmem
  rcases h fid env' retBufName flagName hmem with ⟨hcyc, hnorm, ⟨bufG, hbuf⟩, hflag, hsz⟩
  exact ⟨hcyc, hnorm, ⟨bufG, hmono _ hbuf⟩, hmono _ hflag,
    fun env hbeq hEnv hNorm pf id' retPoly retTy sz al hpf hloc hty hlay =>
      hmono _ (hsz env hbeq hEnv hNorm pf id' retPoly retTy sz al hpf hloc hty hlay)⟩

private theorem mem_cacheGlobals_mem_promoted {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {st : MonoState}
    (hwf : MonoState.WfPending T bundle pending st) {g : GlobalName}
    (hg : g ∈ st.staticInitLockGlobal?.toList ++
      st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
      st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2])) :
    g ∈ st.promotedGlobals.map Prod.fst := by
  simp only [List.mem_append, List.mem_flatMap, Option.mem_toList] at hg
  rcases hg with (hl | ⟨p, hp, hmem⟩) | ⟨p, hp, hmem⟩
  · exact List.mem_map.mpr ⟨(_, _), hwf.staticInitLock_prom g hl, rfl⟩
  · rcases hwf.staticInitData_prom p.1 p.2.1 p.2.2 hp with ⟨⟨bufG, hbuf⟩, hflag, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact List.mem_map.mpr ⟨(_, bufG), hbuf, rfl⟩
    · exact List.mem_map.mpr ⟨(_, _), hflag, rfl⟩
  · rcases hwf.constInitCaches_prom p.1.1 p.1.2 p.2.1 p.2.2 hp with ⟨_, _, ⟨bufG, hbuf⟩, hflag, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact List.mem_map.mpr ⟨(_, bufG), hbuf, rfl⟩
    · exact List.mem_map.mpr ⟨(_, _), hflag, rfl⟩

private theorem nodup_cons_two_mid {α : Type} {a b : α} {xs ys zs : List α}
    (hnd : (xs ++ ys ++ zs).Nodup) (hne : a ≠ b)
    (ha : a ∉ xs ++ ys ++ zs) (hb : b ∉ xs ++ ys ++ zs) :
    (xs ++ (a :: b :: ys) ++ zs).Nodup := by
  have h1 : (xs ++ a :: b :: ys).Perm (a :: b :: (xs ++ ys)) :=
    List.perm_middle.trans (List.Perm.cons a List.perm_middle)
  have hperm : (a :: b :: (xs ++ ys ++ zs)).Perm (xs ++ (a :: b :: ys) ++ zs) := by
    simpa [List.append_assoc] using h1.symm.append_right zs
  have hnotA : a ∉ b :: (xs ++ ys ++ zs) := by
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hne rfl
    · exact ha hm
  exact hperm.nodup_iff.mp (List.nodup_cons.mpr ⟨hnotA, List.nodup_cons.mpr ⟨hb, hnd⟩⟩)

private theorem nodup_cons_two_right {α : Type} {a b : α} {xs ys zs : List α}
    (hnd : (xs ++ ys ++ zs).Nodup) (hne : a ≠ b)
    (ha : a ∉ xs ++ ys ++ zs) (hb : b ∉ xs ++ ys ++ zs) :
    (xs ++ ys ++ (a :: b :: zs)).Nodup := by
  have h1 : ((xs ++ ys) ++ a :: b :: zs).Perm (a :: b :: ((xs ++ ys) ++ zs)) :=
    List.perm_middle.trans (List.Perm.cons a List.perm_middle)
  have hperm : (a :: b :: (xs ++ ys ++ zs)).Perm (xs ++ ys ++ (a :: b :: zs)) := by
    simpa [List.append_assoc] using h1.symm
  have hnotA : a ∉ b :: (xs ++ ys ++ zs) := by
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hne rfl
    · exact ha hm
  exact hperm.nodup_iff.mp (List.nodup_cons.mpr ⟨hnotA, List.nodup_cons.mpr ⟨hb, hnd⟩⟩)

private theorem except_bind_ok {α β : Type} {e : Except String α}
    {f : α → Except String β} {b : β}
    (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_pure_ok_eq {α : Type} {a b : α}
    (h : (pure a : Except String α) = .ok b) : a = b := by
  cases h; rfl

private theorem except_map_ok {α β : Type} {f : α → β} {e : Except String α} {y : β}
    (h : (f <$> e) = .ok y) : ∃ a, e = .ok a ∧ f a = y := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

private theorem list_mapM_except_all {α β : Type} (f : α → Except String β) (P : β → Prop)
    (hf : ∀ a b, f a = .ok b → P b)
    (xs : List α) (ys : List β) (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hm; cases hm
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := except_bind_ok h
    obtain ⟨ys', hys', hret⟩ := except_bind_ok h
    have hret' := except_pure_ok_eq hret
    subst hret'
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hf x z hv
    · exact ih ys' hys' z hz

private theorem resolvePolyList?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (allowPo : Bool) (ps : List PolyTyId) (rs : List ResolvedTy)
    (h : ps.mapM (fun p => resolvePoly? T bundle env p allowPo) = .ok rs) :
    ∀ r ∈ rs, r.isCycleStub = false :=
  list_mapM_except_all (fun p => resolvePoly? T bundle env p allowPo)
    (fun r => r.isCycleStub = false)
    (fun p r hr => resolvePoly?_noCycleStubs T bundle hOracle env hEnv p allowPo 64 true true r hr) ps rs h

private theorem resolvePolyList?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (allowPo : Bool) (ps : List PolyTyId) (rs : List ResolvedTy)
    (h : ps.mapM (fun p => resolvePoly? T bundle env p allowPo) = .ok rs) :
    ∀ r ∈ rs, ResolvedTyDynKeysNorm r :=
  list_mapM_except_all (fun p => resolvePoly? T bundle env p allowPo)
    ResolvedTyDynKeysNorm
    (fun p r hr => resolvePoly?_dynKeysNorm T bundle env hEnv p allowPo 64 true true r hr) ps rs h

private theorem env_noCycle_norm_of_withParents (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (mConsts : List Int)
    {tArgs : List PolyTyId} {trArgs : List TraitRefId}
    {rTys : List ResolvedTy}
    {mTrs : List ResolvedTraitRef} {mTrParents : List TraitParentWitness}
    (hTys : tArgs.mapM (resolvePoly? T bundle env · true) = .ok rTys)
    (hTrs : resolveTraitRefsWithParents? T bundle env trArgs = .ok (mTrs, mTrParents)) :
    EnvNoCycleStubs { tyArgs := rTys, constArgs := mConsts, traitArgs := mTrs, traitArgParents := mTrParents } ∧
    EnvDynKeysNorm { tyArgs := rTys, constArgs := mConsts, traitArgs := mTrs, traitArgParents := mTrParents } := by
  have ⟨hTrCyc, hPCyc⟩ := resolveTraitRefsWithParents?_noCycleStubs T bundle hOracle env hEnvCyc trArgs 64 mTrs mTrParents hTrs
  have ⟨hTrNorm, hPNorm, hPCan⟩ := resolveTraitRefsWithParents?_dynKeysNorm T bundle env hEnvNorm trArgs 64 mTrs mTrParents hTrs
  exact ⟨⟨resolvePolyList?_noCycleStubs T bundle hOracle env hEnvCyc true _ _ hTys,
          hTrCyc, (fun _ h => nomatch h), hPCyc⟩,
         ⟨resolvePolyList?_dynKeysNorm T bundle env hEnvNorm true _ _ hTys,
          hTrNorm, (fun _ h => nomatch h), hPNorm, hPCan⟩⟩

private theorem extractDirectImplTrParents_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnvCyc : EnvNoCycleStubs env)
    (trId : TraitRefId) (implId : Nat) (implTrs : List ResolvedTraitRef) (fuel : Nat) :
    ∀ w ∈ extractDirectImplTrParents T bundle env trId implId implTrs fuel,
      TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w := by
  cases fuel with
  | zero => intro _ hm; simp [extractDirectImplTrParents] at hm
  | succ fuel' =>
    unfold extractDirectImplTrParents
    cases h : resolveTraitRefWithParents? T bundle env trId fuel' with
    | error _ => intro _ hm; cases hm
    | ok pr =>
      rcases pr with ⟨tr', w'⟩
      cases tr' with
      | Impl _ _ _ _ =>
        dsimp only
        split
        · exact implArgsList_all
            (resolveTraitRefWithParents?_noCycleStubs T bundle hOracle env hEnvCyc trId fuel' _ w' h).2
        · intro _ hm; cases hm
      | _ => intro _ hm; cases hm

private theorem extractDirectImplTrParents_dynKeysNorm_all (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnvNorm : EnvDynKeysNorm env)
    (trId : TraitRefId) (implId : Nat) (implTrs : List ResolvedTraitRef) (fuel : Nat) :
    ∀ w ∈ extractDirectImplTrParents T bundle env trId implId implTrs fuel,
      TraitParentWitnessAll TraitRefDynKeysNorm w := by
  cases fuel with
  | zero => intro _ hm; simp [extractDirectImplTrParents] at hm
  | succ fuel' =>
    unfold extractDirectImplTrParents
    cases h : resolveTraitRefWithParents? T bundle env trId fuel' with
    | error _ => intro _ hm; cases hm
    | ok pr =>
      rcases pr with ⟨tr', w'⟩
      cases tr' with
      | Impl _ _ _ _ =>
        dsimp only
        split
        · exact implArgsList_all
            (resolveTraitRefWithParents?_dynKeysNorm_and_shape T bundle env hEnvNorm trId fuel' _ w' h).2.1
        · intro _ hm; cases hm
      | _ => intro _ hm; cases hm

private theorem resolveCalleeFull?_mono_noCycleStubs_norm (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (callee : PolyCallee) (key : MonoKey)
    (h : resolveCalleeFull? T bundle env callee = .ok (.mono key)) :
    EnvNoCycleStubs key.env ∧ EnvDynKeysNorm key.env := by
  cases callee with
  | StaticInitAddr _ => cases h
  | Fun fref =>
    unfold resolveCalleeFull? at h; dsimp only at h
    obtain ⟨rTys, h1, h⟩ := except_bind_ok h
    obtain ⟨mConsts, _, h⟩ := except_bind_ok h
    obtain ⟨⟨mTrs, mTrParents⟩, h3, hret⟩ := except_bind_ok h
    have hret' := except_pure_ok_eq hret; cases hret'
    exact env_noCycle_norm_of_withParents T bundle hOracle env hEnvCyc hEnvNorm mConsts h1 h3
  | Trait traitRef methodId mTysPoly mConstsPoly mTrsPoly selfTy? =>
    unfold resolveCalleeFull? at h; dsimp only at h
    obtain ⟨resolvedRef, htr, h⟩ := except_bind_ok h
    have htrCyc := resolveTraitRef?_noCycleStubs T bundle hOracle env hEnvCyc traitRef 64 resolvedRef htr
    have htrNorm := resolveTraitRef?_dynKeysNorm T bundle env hEnvNorm traitRef 64 resolvedRef htr
    try dsimp only at h
    cases resolvedRef with
    | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
      cases h
    | Dyn _ _ _ _ _ _ _ _ _ =>
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, hret⟩ := except_map_ok h
      cases hret
    | Builtin tid _ isCopyClone =>
      dsimp only at h
      by_cases hcc : isCopyClone = true
      · simp only [hcc, ↓reduceIte] at h
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        obtain ⟨_, _, h⟩ := except_bind_ok h
        split at h <;> try (cases h; done)
        obtain ⟨_, _, h⟩ := except_bind_ok h
        simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
          throwThe, MonadExceptOf.throw] at h
        repeat' (split at h <;> try (cases h; done))
      · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | Impl implId implTys implConsts implTrs =>
      dsimp only at h
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at htrCyc htrNorm
      obtain ⟨timpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h <;> try (cases h; done)
      rename_i mp _
      obtain ⟨rCallTys, h1, h⟩ := except_bind_ok h
      obtain ⟨mCallConsts, _, h⟩ := except_bind_ok h
      obtain ⟨⟨mCallTrs, mCallTrParents⟩, h3, h⟩ := except_bind_ok h
      have ⟨hmCallTrCyc, hmCallPCyc⟩ :=
        resolveTraitRefsWithParents?_noCycleStubs T bundle hOracle env hEnvCyc mTrsPoly 64 mCallTrs mCallTrParents h3
      have ⟨hmCallTrNorm, hmCallPNorm, hmCallPCan⟩ :=
        resolveTraitRefsWithParents?_dynKeysNorm T bundle env hEnvNorm mTrsPoly 64 mCallTrs mCallTrParents h3
      let implTrParents := extractDirectImplTrParents T bundle env traitRef implId implTrs 64
      let combEnv : MonoEnv := {
        tyArgs := implTys ++ rCallTys
        constArgs := implConsts ++ mCallConsts
        traitArgs := implTrs ++ mCallTrs
        traitArgParents := appendTraitArgParents implTrs.length implTrParents mCallTrs.length mCallTrParents
      }
      have hCombCyc : EnvNoCycleStubs combEnv :=
        ⟨fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact htrCyc.1 r hr
          · exact resolvePolyList?_noCycleStubs T bundle hOracle env hEnvCyc true _ _ h1 r hr,
         fun tr htr' => by
          rcases List.mem_append.mp htr' with htr' | htr'
          · exact htrCyc.2 tr htr'
          · exact hmCallTrCyc tr htr',
         (fun _ h0 => nomatch h0),
         appendTraitArgParents_all _ _
           (extractDirectImplTrParents_noCycleStubs T bundle hOracle env hEnvCyc traitRef implId implTrs 64)
           hmCallPCyc⟩
      obtain ⟨fTys, hf1, h⟩ := except_bind_ok h
      obtain ⟨fConsts, _, h⟩ := except_bind_ok h
      obtain ⟨⟨fTrs, fTrParents⟩, hf3, hret⟩ := except_bind_ok h
      have hret' := except_pure_ok_eq hret; cases hret'
      have hImplCan : EnvTraitParentsCanonical implTrs implTrParents :=
        extractDirectImplTrParents_canonical T bundle env hEnvNorm.2.2.2.2 traitRef implId implTrs 64
      have hCombNorm : EnvDynKeysNorm combEnv :=
        ⟨fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact htrNorm.1 r hr
          · exact resolvePolyList?_dynKeysNorm T bundle env hEnvNorm true _ _ h1 r hr,
         fun tr htr' => by
          rcases List.mem_append.mp htr' with htr' | htr'
          · exact htrNorm.2 tr htr'
          · exact hmCallTrNorm tr htr',
         (fun _ h0 => nomatch h0),
         appendTraitArgParents_all _ _
           (extractDirectImplTrParents_dynKeysNorm_all T bundle env hEnvNorm traitRef implId implTrs 64)
           hmCallPNorm,
         appendTraitArgParents_canonical' hImplCan hmCallPCan⟩
      exact env_noCycle_norm_of_withParents T bundle hOracle combEnv hCombCyc hCombNorm fConsts hf1 hf3
  | TraitConstInit trId cid =>
    unfold resolveCalleeFull? at h; dsimp only at h
    obtain ⟨resolvedRef, htr, h⟩ := except_bind_ok h
    have htrCyc := resolveTraitRef?_noCycleStubs T bundle hOracle env hEnvCyc trId 64 resolvedRef htr
    have htrNorm := resolveTraitRef?_dynKeysNorm T bundle env hEnvNorm trId 64 resolvedRef htr
    try dsimp only at h
    cases resolvedRef with
    | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _
    | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ =>
      cases h
    | Impl implId implTys implConsts implTrs =>
      dsimp only at h
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at htrCyc htrNorm
      obtain ⟨timpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      let implTrParents := extractDirectImplTrParents T bundle env trId implId implTrs 64
      let implEnv : MonoEnv := {
        tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
        traitArgParents := implTrParents
      }
      have hImplCyc : EnvNoCycleStubs implEnv :=
        ⟨htrCyc.1, htrCyc.2, (fun _ h0 => nomatch h0),
         extractDirectImplTrParents_noCycleStubs T bundle hOracle env hEnvCyc trId implId implTrs 64⟩
      have hImplCan : EnvTraitParentsCanonical implTrs implTrParents :=
        extractDirectImplTrParents_canonical T bundle env hEnvNorm.2.2.2.2 trId implId implTrs 64
      have hImplNorm : EnvDynKeysNorm implEnv :=
        ⟨htrNorm.1, htrNorm.2, (fun _ h0 => nomatch h0),
         extractDirectImplTrParents_dynKeysNorm_all T bundle env hEnvNorm trId implId implTrs 64,
         hImplCan⟩
      obtain ⟨gTys, hg1, h⟩ := except_bind_ok h
      obtain ⟨gConsts, _, h⟩ := except_bind_ok h
      obtain ⟨⟨gTrs, gTrParents⟩, hg3, h⟩ := except_bind_ok h
      let gEnv : MonoEnv := {
        tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs, traitArgParents := gTrParents
      }
      have ⟨hgCyc, hgNorm⟩ :=
        env_noCycle_norm_of_withParents T bundle hOracle implEnv hImplCyc hImplNorm gConsts hg1 hg3
      try dsimp only at h
      split at h
      · split at h
        · obtain ⟨initEnv, hinitEnv, hret⟩ := except_bind_ok h
          have hinitEnv' := except_pure_ok_eq hinitEnv; cases hinitEnv'
          have hret' := except_pure_ok_eq hret; cases hret'
          exact ⟨hgCyc, hgNorm⟩
        · obtain ⟨iTys, hi1, h_1⟩ := except_bind_ok h
          obtain ⟨iConsts, _, h_2⟩ := except_bind_ok h_1
          obtain ⟨⟨iTrs, iTrParents⟩, hi3, h_3⟩ := except_bind_ok h_2
          obtain ⟨initEnv, hinitEnv, hret⟩ := except_bind_ok h_3
          have hinitEnv' := except_pure_ok_eq hinitEnv; cases hinitEnv'
          have hret' := except_pure_ok_eq hret; cases hret'
          exact env_noCycle_norm_of_withParents T bundle hOracle gEnv hgCyc hgNorm iConsts hi1 hi3
      · split at h
        · obtain ⟨gTy, _, h⟩ := except_bind_ok h
          split at h <;> cases h
        · cases h

theorem addWarning_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (st : MonoState) (msg : String)
    (hwf : MonoState.WfPending T bundle pending st) :
    MonoState.Sub st (addWarning st msg) ∧ MonoState.WfPending T bundle pending (addWarning st msg) := by
  have hraw := addWarning_rawSub st msg
  by_cases hmem : msg ∈ st.warnings
  · have heq : addWarning st msg = st := by simp [addWarning, hmem]
    rw [heq]; exact ⟨MonoState.Sub.refl st, hwf⟩
  · have heq : addWarning st msg = { st with warnings := msg :: st.warnings } := by
      simp [addWarning, hmem]
    have hraw' : MonoState.RawSub st { st with warnings := msg :: st.warnings } := by
      rw [← heq]; exact hraw
    rw [heq]
    exact ⟨{ toRawSub := hraw', funs_ext := fun _ _ h => h, vtables_ext := fun _ _ h => h }, { hwf with }⟩

theorem markGlobalUsed_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (st : MonoState) (gid : Nat)
    (hwf : MonoState.WfPending T bundle pending st) :
    MonoState.Sub st (markGlobalUsed st gid) ∧ MonoState.WfPending T bundle pending (markGlobalUsed st gid) := by
  have hraw := markGlobalUsed_rawSub st gid
  by_cases hmem : gid ∈ st.usedGlobals
  · have heq : markGlobalUsed st gid = st := by simp [markGlobalUsed, hmem]
    rw [heq]; exact ⟨MonoState.Sub.refl st, hwf⟩
  · have heq : markGlobalUsed st gid = { st with usedGlobals := gid :: st.usedGlobals } := by
      simp [markGlobalUsed, hmem]
    have hraw' : MonoState.RawSub st { st with usedGlobals := gid :: st.usedGlobals } := by
      rw [← heq]; exact hraw
    rw [heq]
    exact ⟨{ toRawSub := hraw', funs_ext := fun _ _ h => h, vtables_ext := fun _ _ h => h },
      { hwf with
        staticGetters_globals := fun p hp => List.mem_cons_of_mem _ (hwf.staticGetters_globals p hp) }⟩

theorem internInst_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (st : MonoState) (key : MonoKey)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit (internInst st key).2)
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env) :
    MonoState.Sub st (internInst st key).2 ∧
    MonoState.WfPending T bundle pending (internInst st key).2 ∧
    (∃ pk, (pk == key) = true ∧ (pk, (internInst st key).1) ∈ (internInst st key).2.assigned) := by
  have hraw := internInst_rawSub st key
  have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
  cases hfind1 : (st.assignedByFun.getD key.funId []).find? (fun p => p.1 == key) with
  | some p =>
    rcases p with ⟨pk, pnm⟩
    have hmem : (pk, pnm) ∈ st.assignedByFun.getD key.funId [] := List.mem_of_find?_eq_some hfind1
    have hpred := List.find?_some hfind1
    dsimp only at hpred
    have hass : (pk, pnm) ∈ st.assigned := (hwf.assignedByFun_sub key.funId (pk, pnm) hmem).1
    have heq : internInst st key = (pnm, st) := by simp [internInst, hfind1]
    rw [heq]
    exact ⟨MonoState.Sub.refl st, hwf, pk, hpred, hass⟩
  | none =>
    cases hfind2 : (if st.assignedByFun.isEmpty then st.assigned.find? (fun p => p.1 == key) else none) with
    | some p =>
      rcases p with ⟨pk, pnm⟩
      have hheq : st.assignedByFun.isEmpty = true ∧ st.assigned.find? (fun p => p.1 == key) = some (pk, pnm) := by
        split at hfind2
        · exact ⟨‹_›, hfind2⟩
        · cases hfind2
      have hmem : (pk, pnm) ∈ st.assigned := List.mem_of_find?_eq_some hheq.2
      have hpred := List.find?_some hheq.2
      dsimp only at hpred
      have heq : internInst st key = (pnm, st) := by
        simp [internInst, hfind1, hheq.1, hheq.2]
      rw [heq]
      exact ⟨MonoState.Sub.refl st, hwf, pk, hpred, hmem⟩
    | none =>
      let nm : FnName := ⟨mkName st.nextFnId⟩
      let st' : MonoState := { st with
        worklist := st.worklist ++ [(key, nm)]
        assigned := (key, nm) :: st.assigned
        assignedByFun := st.assignedByFun.insert key.funId ((key, nm) :: st.assignedByFun.getD key.funId [])
        nextFnId := st.nextFnId + 1 }
      have heq : internInst st key = (nm, st') := by
        simp [internInst, hfind1, hfind2, nm, st']
      rw [heq]
      have hnotMemAss : key ∉ st.assigned.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨⟨pk, pnm⟩, hpa, hpk⟩
        dsimp only at hpk; subst hpk
        have hinB := hwf.assignedByFun_compl (pk, pnm) hpa
        exact absurd (beq_self_eq_true pk) (List.find?_eq_none.mp hfind1 (pk, pnm) hinB)
      have hnmNeWork : ∀ p ∈ st.worklist, p.2 ≠ nm := by
        intro p hp hpeq
        rcases hwf.assigned_ids p (hwf.worklist_sub p hp) with ⟨n, hn, hpn⟩
        rw [hpn] at hpeq
        exact absurd (mkName_inj (Nat.lt_trans hn hfitSt.fn_lt) hfitSt.fn_lt (congrArg FnName.raw hpeq))
          (Nat.ne_of_lt hn)
      have hnmNotInFuns : st.functions.get nm = none := by
        cases hf : st.functions.get nm with
        | none => rfl
        | some fn =>
          rcases hwf.funs_ids nm fn hf with ⟨n, hn, hnm⟩
          exact absurd (mkName_inj hfitSt.fn_lt (Nat.lt_trans hn hfitSt.fn_lt) (congrArg FnName.raw hnm))
            (Nat.ne_of_gt hn)
      have hraw' : MonoState.RawSub st st' := by rw [heq] at hraw; exact hraw
      refine ⟨{ toRawSub := hraw', funs_ext := fun _ _ h => h, vtables_ext := fun _ _ h => h },
        ?_, key, beq_self_eq_true key, List.mem_cons_self ..⟩
      have hnotBeqAss : ∀ p ∈ st.assigned, (key == p.1) = false := by
        intro p hp
        cases hbeq : (key == p.1) with
        | false => rfl
        | true =>
          have hfunId : p.1.funId = key.funId := by
            rcases key with ⟨f1, e1, s1, cg1, ca1⟩
            rcases p with ⟨⟨f2, e2, s2, cg2, ca2⟩, pnm⟩
            change (f1 == f2 && e1 == e2 && s1 == s2 && cg1 == cg2 && ca1 == ca2) = true at hbeq
            simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
            exact hbeq.1.1.1.1.symm
          have hinB : p ∈ st.assignedByFun.getD key.funId [] := by
            rw [← hfunId]; exact hwf.assignedByFun_compl p hp
          exact absurd (BEq.symm hbeq) (List.find?_eq_none.mp hfind1 p hinB)
      exact
        { hwf with
          assigned_nodup := List.nodup_cons.mpr ⟨hnotMemAss, hwf.assigned_nodup⟩
          assigned_beq_pw := List.pairwise_cons.mpr ⟨hnotBeqAss, hwf.assigned_beq_pw⟩
          assigned_ids := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨st.nextFnId, Nat.lt_succ_self _, rfl⟩
            · rcases hwf.assigned_ids p hp with ⟨n, hn, hpn⟩
              exact ⟨n, Nat.lt_succ_of_lt hn, hpn⟩
          assignedByFun_sub := fun fid p hp => by
            rw [Std.HashMap.getD_insert] at hp
            split at hp
            · rename_i heq
              simp only [beq_iff_eq] at heq; subst heq
              rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨List.mem_cons_self .., rfl⟩
              · have hsub := hwf.assignedByFun_sub key.funId p hp
                exact ⟨List.mem_cons_of_mem _ hsub.1, hsub.2⟩
            · have hsub := hwf.assignedByFun_sub fid p hp
              exact ⟨List.mem_cons_of_mem _ hsub.1, hsub.2⟩
          assignedByFun_compl := fun p hp => by
            rw [Std.HashMap.getD_insert]
            rcases List.mem_cons.mp hp with rfl | hp
            · simp
            · split
              · rename_i heq
                simp only [beq_iff_eq] at heq
                rw [heq]
                exact List.mem_cons_of_mem _ (hwf.assignedByFun_compl p hp)
              · exact hwf.assignedByFun_compl p hp
          worklist_sub := fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact List.mem_cons_of_mem _ (hwf.worklist_sub p hp)
            · simp only [List.mem_singleton] at hp; subst hp; exact List.mem_cons_self ..
          worklist_nodup := by
            rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hwf.worklist_nodup, by simp, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
            exact hnmNeWork p hp
          worklist_notin_funs := fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact hwf.worklist_notin_funs p hp
            · simp only [List.mem_singleton] at hp; subst hp; exact hnmNotInFuns
          funs_ids := fun fnName fn hf => by
            rcases hwf.funs_ids fnName fn hf with ⟨n, hn, hnm⟩
            exact ⟨n, Nat.lt_succ_of_lt hn, hnm⟩
          assigned_compl := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
            · rcases hwf.assigned_compl p hp with hw | hf
              · exact Or.inl (List.mem_append.mpr (Or.inl hw))
              · exact Or.inr hf
          assigned_env_noCycle := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hKeyCyc
            · exact hwf.assigned_env_noCycle p hp
          assigned_env_norm := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hKeyNorm
            · exact hwf.assigned_env_norm p hp }

private theorem fresh_fnName_ne_of_funs {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {st : MonoState}
    (hwf : MonoState.WfPending T bundle pending st) (hfit : st.nextFnId < UInt32.size)
    {fnName : FnName} (hf : (st.functions.get fnName).isSome) :
    fnName ≠ ⟨mkName st.nextFnId⟩ := by
  intro heq
  cases hg : st.functions.get fnName with
  | none => rw [hg] at hf; cases hf
  | some fn =>
    rcases hwf.funs_ids fnName fn hg with ⟨n, hn, hnm⟩
    rw [heq] at hnm
    exact Nat.ne_of_gt hn (mkName_inj hfit (Nat.lt_trans hn hfit) (congrArg FnName.raw hnm))

private theorem fresh_fnName_ne_worklist {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {st : MonoState}
    (hwf : MonoState.WfPending T bundle pending st) (hfit : st.nextFnId < UInt32.size)
    {p : MonoKey × FnName} (hp : p ∈ st.worklist) :
    p.2 ≠ ⟨mkName st.nextFnId⟩ := by
  intro heq
  rcases hwf.assigned_ids p (hwf.worklist_sub p hp) with ⟨n, hn, hnm⟩
  rw [heq] at hnm
  exact Nat.ne_of_gt hn (mkName_inj hfit (Nat.lt_trans hn hfit) (congrArg FnName.raw hnm))

private theorem insert_fresh_fn_funs_ext {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {st : MonoState}
    (hwf : MonoState.WfPending T bundle pending st) (hfit : st.nextFnId < UInt32.size)
    (fn : Function) (fnName' : FnName) (fn' : Function)
    (h : st.functions.get fnName' = some fn') :
    (st.functions.insert ⟨mkName st.nextFnId⟩ fn).2.get fnName' = some fn' := by
  have hne : (⟨mkName st.nextFnId⟩ : FnName) ≠ fnName' :=
    Ne.symm (fresh_fnName_ne_of_funs hwf hfit (by simp [h]))
  rw [specMap_get_insert_ne st.functions hne fn, h]

private theorem wfPending_insert_fresh_fn {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {st : MonoState}
    (hwf : MonoState.WfPending T bundle pending st) (hfit : st.nextFnId < UInt32.size)
    (fn : Function) :
    MonoState.WfPending T bundle pending
      { st with
        functions := (st.functions.insert ⟨mkName st.nextFnId⟩ fn).2
        nextFnId := st.nextFnId + 1 } :=
  let fnN : FnName := ⟨mkName st.nextFnId⟩
  have hfunsExt := insert_fresh_fn_funs_ext hwf hfit fn
  { hwf with
    assigned_ids := fun p hp =>
      let ⟨n, hn, hpn⟩ := hwf.assigned_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hpn⟩
    worklist_notin_funs := fun p hp => by
      have hne := fresh_fnName_ne_worklist hwf hfit hp
      rw [specMap_get_insert_ne st.functions (Ne.symm hne) fn]
      exact hwf.worklist_notin_funs p hp
    funs_ids := fun k v hk => by
      by_cases hkn : k = fnN
      · subst hkn; exact ⟨st.nextFnId, Nat.lt_succ_self _, rfl⟩
      · rw [specMap_get_insert_ne st.functions (Ne.symm hkn) fn] at hk
        rcases hwf.funs_ids k v hk with ⟨n, hn, hknm⟩
        exact ⟨n, Nat.lt_succ_of_lt hn, hknm⟩
    assigned_compl := fun p hp => by
      rcases hwf.assigned_compl p hp with hw | ⟨fn0, hfn0⟩
      · exact Or.inl hw
      · exact Or.inr ⟨fn0, hfunsExt _ _ hfn0⟩
    dropShims_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.dropShims_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩
    vtableMethodShims_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.vtableMethodShims_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩
    superGetters_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.superGetters_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩
    dynTramp_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.dynTramp_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩
    staticGetters_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.staticGetters_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩
    staticInitAddrs_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.staticInitAddrs_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩
    builtinCopyClones_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwf.builtinCopyClones_funs p hp; ⟨fn0, hfunsExt _ _ hfn0⟩ }

theorem internStaticGlobalGetter?_sub_wf {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} (gid : Nat) (ty : Ty)
    (st : MonoState) (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit (internStaticGlobalGetter? gid ty st).2) :
    MonoState.Sub st (internStaticGlobalGetter? gid ty st).2 ∧
    MonoState.WfPending T bundle pending (internStaticGlobalGetter? gid ty st).2 ∧
    ((gid, ty), (internStaticGlobalGetter? gid ty st).1) ∈ (internStaticGlobalGetter? gid ty st).2.staticGlobalGetters ∧
    (∃ fn, (internStaticGlobalGetter? gid ty st).2.functions.get (internStaticGlobalGetter? gid ty st).1 = some fn) ∧
    gid ∈ (internStaticGlobalGetter? gid ty st).2.usedGlobals := by
  have hraw := internStaticGlobalGetter?_rawSub gid ty st
  have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
  unfold internStaticGlobalGetter?
  dsimp only
  cases hfind : st.staticGlobalGetters.find? (fun p => p.1 == (gid, ty)) with
  | some p =>
    rcases p with ⟨⟨pgid, pty⟩, pnm⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq, Prod.mk.injEq] at hpred
    rcases hpred with ⟨rfl, rfl⟩
    exact ⟨MonoState.Sub.refl st, hwf, hmem, hwf.staticGetters_funs _ hmem, hwf.staticGetters_globals _ hmem⟩
  | none =>
    dsimp only
    rcases markGlobalUsed_sub_wf st gid hwf with ⟨hsub1, hwf1⟩
    let st1 := markGlobalUsed st gid
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let fn : Function := {
      locals := (SpecMap.empty.insert ⟨mkName 0⟩ ty).2
      args := []
      ret := ⟨mkName 0⟩
      calling_convention := .Rust
      blocks := (SpecMap.empty.insert ⟨mkName 0⟩
        { statements := [.Assign (.Local ⟨mkName 0⟩)
            (.Load (.Deref (.Constant (.GlobalPointer { name := ⟨mkName gid⟩, offset := Size.ZERO })
              (.Ptr (.Raw ty.metaKind))) ty))]
          terminator := .Return
          kind := .Regular }).2
      start := ⟨mkName 0⟩
      implicit_writes := true
    }
    have hst1FnId : st1.nextFnId = st.nextFnId := by
      simp only [st1, markGlobalUsed]; split <;> rfl
    have hgid1 : gid ∈ st1.usedGlobals := by
      simp only [st1, markGlobalUsed]; split
      · rename_i hc; simpa using hc
      · exact List.mem_cons_self ..
    have hnotMem : (gid, ty) ∉ st1.staticGlobalGetters.map Prod.fst := by
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨⟨kg, kt⟩, kn⟩, hkm, hkeq⟩
      dsimp only at hkeq
      have hkm0 : ((kg, kt), kn) ∈ st.staticGlobalGetters := by
        simp only [st1, markGlobalUsed] at hkm; split at hkm <;> exact hkm
      rw [hkeq] at hkm0
      exact absurd (beq_self_eq_true (gid, ty)) (List.find?_eq_none.mp hfind _ hkm0)
    have hfit1 : st1.nextFnId < UInt32.size := by rw [hst1FnId]; exact hfitSt.fn_lt
    have hbase := wfPending_insert_fresh_fn hwf1 hfit1 fn
    have hfunsExt : ∀ k v, st1.functions.get k = some v →
        (st1.functions.insert fnName fn).2.get k = some v := by
      intro k v hk
      have := insert_fresh_fn_funs_ext hwf1 hfit1 fn k v hk
      rwa [hst1FnId] at this
    have hraw' : MonoState.RawSub st { st1 with
        functions := (st1.functions.insert fnName fn).2
        nextFnId := st1.nextFnId + 1
        staticGlobalGetters := ((gid, ty), fnName) :: st1.staticGlobalGetters } := by
      simpa [internStaticGlobalGetter?, hfind, st1, fnName, fn, hst1FnId] using hraw
    refine ⟨{ toRawSub := hraw'
              funs_ext := fun k v hk => hfunsExt k v (hsub1.funs_ext k v hk)
              vtables_ext := hsub1.vtables_ext }, ?_, List.mem_cons_self ..,
      ⟨fn, specMap_get_insert_self ..⟩, hgid1⟩
    rw [← hst1FnId]
    refine { hbase with
      staticGetters_nodup := List.nodup_cons.mpr ⟨hnotMem, hbase.staticGetters_nodup⟩
      staticGetters_funs := fun p hp => ?_
      staticGetters_globals := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hgid1
        · exact hbase.staticGetters_globals p hp }
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨fn, specMap_get_insert_self ..⟩
    · exact hbase.staticGetters_funs p hp

theorem internSuperVTableGetter?_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (superVtName : VTableName) (superTraitId : Nat) (st : MonoState)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit (internSuperVTableGetter? superVtName superTraitId st).2) :
    MonoState.Sub st (internSuperVTableGetter? superVtName superTraitId st).2 ∧
    MonoState.WfPending T bundle pending (internSuperVTableGetter? superVtName superTraitId st).2 := by
  have hraw := internSuperVTableGetter?_rawSub superVtName superTraitId st
  have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
  unfold internSuperVTableGetter?
  dsimp only
  cases hfind : st.superGetters.find? (fun p => p.1 == (superVtName, superTraitId)) with
  | some p => exact ⟨MonoState.Sub.refl st, hwf⟩
  | none =>
    dsimp only
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    have hnotMem : (superVtName, superTraitId) ∉ st.superGetters.map Prod.fst := by
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
      dsimp only at hkeq; rw [hkeq] at hkm
      exact absurd (beq_self_eq_true (superVtName, superTraitId)) (List.find?_eq_none.mp hfind _ hkm)
    let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
    let fn : Function := {
      locals := (SpecMap.empty.insert ⟨mkName 0⟩ retTy).2
      args := []
      ret := ⟨mkName 0⟩
      calling_convention := .Rust
      blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
        statements := [.Assign (.Local ⟨mkName 0⟩) (.Constant (.VTablePointer superVtName) retTy)]
        terminator := .Return
        kind := .Regular
      }).2
      start := ⟨mkName 0⟩
      implicit_writes := true
    }
    have hbase := wfPending_insert_fresh_fn hwf hfitSt.fn_lt fn
    have hfunsExt := insert_fresh_fn_funs_ext hwf hfitSt.fn_lt fn
    have hraw' : MonoState.RawSub st { st with
        functions := (st.functions.insert fnName fn).2
        nextFnId := st.nextFnId + 1
        superGetters := ((superVtName, superTraitId), fnName) :: st.superGetters } := by
      simpa [internSuperVTableGetter?, hfind, fnName, fn, retTy] using hraw
    refine ⟨{ toRawSub := hraw', funs_ext := hfunsExt, vtables_ext := fun _ _ h => h }, ?_⟩
    exact { hbase with
      superGetters_nodup := List.nodup_cons.mpr ⟨hnotMem, hbase.superGetters_nodup⟩
      superGetters_funs := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨fn, specMap_get_insert_self ..⟩
        · exact hbase.superGetters_funs p hp }

theorem internDropShimForDestruct?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (traitId : Nat) (rSelf : ResolvedTy) (destructRef : ResolvedTraitRef)
    (st st' : MonoState) (fnName : FnName)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hDestrCyc : TraitRefAllTy (fun r => r.isCycleStub = false) destructRef)
    (hDestrNorm : TraitRefDynKeysNorm destructRef)
    (h : internDropShimForDestruct? T bundle traitId rSelf destructRef st = .ok (fnName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  have hraw := internDropShimForDestruct?_rawSub T bundle traitId rSelf destructRef st st' fnName h
  have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
  unfold internDropShimForDestruct? at h
  dsimp only at h
  cases hfind : st.dropShims.find? (fun p => p.1.1 == traitId && p.1.2.1 == rSelf.ty && p.1.2.2.beqExact destructRef) with
  | some p =>
    rw [hfind] at h; cases h
    exact ⟨MonoState.Sub.refl st, hwf⟩
  | none =>
    rw [hfind] at h; dsimp only at h
    have hnotMem : ∀ (st0 : MonoState), st0.dropShims = st.dropShims →
        (traitId, rSelf.ty, destructRef) ∉ st0.dropShims.map Prod.fst := by
      intro st0 heq hm
      rw [heq] at hm
      rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
      dsimp only at hkeq
      have hpred : (k.1 == traitId && k.2.1 == rSelf.ty && k.2.2.beqExact destructRef) = true := by
        rw [hkeq]; simp [resolvedTraitRef_beqExact_self]
      exact absurd hpred (List.find?_eq_none.mp hfind _ hkm)
    have hnotBeq : ∀ (st0 : MonoState), st0.dropShims = st.dropShims →
        ∀ p ∈ st0.dropShims,
          (traitId == p.1.1 && rSelf.ty == p.1.2.1 && destructRef.beqExact p.1.2.2) = false := by
      intro st0 heq p hp
      rw [heq] at hp
      have hnone := List.find?_eq_none.mp hfind p hp
      cases h1 : (traitId == p.1.1)
      · rfl
      · cases h2 : (rSelf.ty == p.1.2.1)
        · rfl
        · cases h3 : destructRef.beqExact p.1.2.2
          · rfl
          · exfalso
            have h1' : (p.1.1 == traitId) = true := BEq.symm h1
            have h2' : (p.1.2.1 == rSelf.ty) = true := BEq.symm h2
            have h3' : p.1.2.2.beqExact destructRef = true := resolvedTraitRef_beqExact_symm _ _ h3
            simp [h1', h2', h3'] at hnone
    cases destructRef with
    | NoopDestruct =>
      dsimp only at h; cases h
      let dynRawPtrTy : Ty := .Ptr (.Raw (.VTablePointer ⟨mkName traitId⟩))
      let fn : Function := {
        locals := ((SpecMap.empty.insert ⟨mkName 0⟩ unitTy).2.insert ⟨mkName 1⟩ dynRawPtrTy).2
        args := [⟨mkName 1⟩]
        ret := ⟨mkName 0⟩
        calling_convention := .Rust
        blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := [.Validate (.Local ⟨mkName 1⟩) true, .Assign (.Local ⟨mkName 0⟩) (.Tuple [] unitTy)]
          terminator := .Return
          kind := .Regular
        }).2
        start := ⟨mkName 0⟩
        implicit_writes := true
      }
      have hbase := wfPending_insert_fresh_fn hwf hfitSt.fn_lt fn
      have hfunsExt := insert_fresh_fn_funs_ext hwf hfitSt.fn_lt fn
      refine ⟨{ toRawSub := hraw, funs_ext := hfunsExt, vtables_ext := fun _ _ h => h }, ?_⟩
      exact { hbase with
        dropShims_nodup := List.nodup_cons.mpr ⟨hnotMem st rfl, hbase.dropShims_nodup⟩
        dropShims_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq st rfl, hbase.dropShims_beq_pw⟩
        dropShims_funs := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨fn, specMap_get_insert_self ..⟩
          · exact hbase.dropShims_funs p hp }
    | Impl destructImplId dTys dConsts dTrs =>
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      cases hti : findTraitImpl? bundle destructImplId with
      | error e => rw [hti] at h; cases h
      | ok destructImpl =>
        rw [hti] at h; dsimp only at h
        cases hmf : destructImpl.methods.find? (fun p => p.1 == 0) with
        | none => rw [hmf] at h; cases h
        | some p0 =>
          rw [hmf] at h; dsimp only at h
          cases hf1 : p0.2.typeArgs.mapM (resolvePoly? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } · true) with
          | error e => rw [hf1] at h; cases h
          | ok fTys =>
            rw [hf1] at h; dsimp only at h
            cases hf2 : p0.2.constArgs.mapM (resolveConstInt? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }) with
            | error e => rw [hf2] at h; cases h
            | ok fConsts =>
              rw [hf2] at h; dsimp only at h
              cases hf3 : resolveTraitRefsWithParents? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } p0.2.traitRefs with
              | error e => rw [hf3] at h; cases h
              | ok fTrPair =>
                rcases fTrPair with ⟨fTrs, fTrParents⟩
                rw [hf3] at h; dsimp only at h
                cases h
                let dEnv : MonoEnv := { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }
                simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hDestrCyc hDestrNorm
                have hdCyc : EnvNoCycleStubs dEnv :=
                  EnvNoCycleStubs.of_empty_parents rfl hDestrCyc.1 hDestrCyc.2 (fun _ h => nomatch h)
                have hdNorm : EnvDynKeysNorm dEnv :=
                  EnvDynKeysNorm.of_empty_parents rfl hDestrNorm.1 hDestrNorm.2 (fun _ h => nomatch h)
                let key : MonoKey := {
                  funId := p0.2.funId,
                  env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents }
                }
                have ⟨hKeyCyc, hKeyNorm⟩ :=
                  env_noCycle_norm_of_withParents T bundle hOracle dEnv hdCyc hdNorm fConsts hf1 hf3
                have hfitCur : MonoIdsFit (internInst st key).2 := {
                  fn_lt := Nat.lt_of_le_of_lt (Nat.le_succ _) hfit.fn_lt
                  vt_lt := hfit.vt_lt
                  prom_lt := hfit.prom_lt
                }
                rcases internInst_sub_wf st key hwf hfitCur hKeyCyc hKeyNorm with ⟨hsub1, hwf1, _⟩
                let curSt := (internInst st key).2
                have hdsEq : curSt.dropShims = st.dropShims := by
                  simp only [curSt, internInst]; split
                  · rfl
                  · split <;> rfl
                let dynRawPtrTy : Ty := .Ptr (.Raw (.VTablePointer ⟨mkName traitId⟩))
                let selfRawPtrTy : Ty := .Ptr (.Raw .None)
                let fn : Function := {
                  locals := (((SpecMap.empty.insert ⟨mkName 0⟩ unitTy).2.insert ⟨mkName 1⟩ dynRawPtrTy).2.insert
                    ⟨mkName 2⟩ selfRawPtrTy).2
                  args := [⟨mkName 1⟩]
                  ret := ⟨mkName 0⟩
                  calling_convention := .Rust
                  blocks := ((SpecMap.empty.insert ⟨mkName 0⟩ {
                    statements := [.Validate (.Local ⟨mkName 1⟩) true, .StorageLive ⟨mkName 2⟩,
                      .Assign (.Local ⟨mkName 2⟩) (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩)))]
                    terminator := .Call (.Constant (.FnPointer (internInst st key).1) (.Ptr .FnPtr)) .Rust
                      [.ByValue (.Load (.Local ⟨mkName 2⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
                    kind := .Regular
                  }).2.insert ⟨mkName 1⟩ {
                    statements := [.StorageDead ⟨mkName 2⟩]
                    terminator := .Return
                    kind := .Regular
                  }).2
                  start := ⟨mkName 0⟩
                  implicit_writes := true
                }
                have hbase := wfPending_insert_fresh_fn hwf1 hfitCur.fn_lt fn
                have hfunsExt := insert_fresh_fn_funs_ext hwf1 hfitCur.fn_lt fn
                refine ⟨{ toRawSub := hraw
                          funs_ext := fun k v hk => hfunsExt k v (hsub1.funs_ext k v hk)
                          vtables_ext := hsub1.vtables_ext }, ?_⟩
                exact { hbase with
                  dropShims_nodup := List.nodup_cons.mpr ⟨hnotMem curSt hdsEq, hbase.dropShims_nodup⟩
                  dropShims_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq curSt hdsEq, hbase.dropShims_beq_pw⟩
                  dropShims_funs := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact ⟨fn, specMap_get_insert_self ..⟩
                    · exact hbase.dropShims_funs p hp }
    | Builtin _ _ _ | Dyn _ _ _ _ _ _ | UnknownDestruct | UnsupportedDynAssocBound _ => cases h

private theorem dynTramp_none_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (st : MonoState)
    (cacheKey : Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfind : st.dynTrampolines.find? (fun p => p.1 == cacheKey) = none)
    (hfitFn : st.nextFnId + 1 < UInt32.size) :
    MonoState.Sub st { st with
      functions := (st.functions.insert ⟨mkName st.nextFnId⟩ fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := (cacheKey, ⟨mkName st.nextFnId⟩) :: st.dynTrampolines } ∧
    MonoState.WfPending T bundle pending { st with
      functions := (st.functions.insert ⟨mkName st.nextFnId⟩ fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := (cacheKey, ⟨mkName st.nextFnId⟩) :: st.dynTrampolines } ∧
    (∃ fn0, ({ st with
      functions := (st.functions.insert ⟨mkName st.nextFnId⟩ fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := (cacheKey, ⟨mkName st.nextFnId⟩) :: st.dynTrampolines }).functions.get
        ⟨mkName st.nextFnId⟩ = some fn0) := by
  have hstFnLt : st.nextFnId < UInt32.size := Nat.lt_trans (Nat.lt_succ_self _) hfitFn
  let fnN : FnName := ⟨mkName st.nextFnId⟩
  have hnotMem : cacheKey ∉ st.dynTrampolines.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
    dsimp only at hkeq; rw [hkeq] at hkm
    exact absurd (beq_self_eq_true cacheKey) (List.find?_eq_none.mp hfind _ hkm)
  have hbase := wfPending_insert_fresh_fn hwf hstFnLt fn
  have hfunsExt := insert_fresh_fn_funs_ext hwf hstFnLt fn
  have hraw : MonoState.RawSub st { st with
      functions := (st.functions.insert fnN fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := (cacheKey, fnN) :: st.dynTrampolines } := {
    MonoState.RawSub.refl st with
    nextFn_le := Nat.le_succ _
    dyn_ext := ⟨[(cacheKey, fnN)], rfl⟩
  }
  refine ⟨{ toRawSub := hraw, funs_ext := hfunsExt, vtables_ext := fun _ _ h => h }, ?_,
    ⟨fn, specMap_get_insert_self ..⟩⟩
  exact { hbase with
    dynTramp_nodup := List.nodup_cons.mpr ⟨hnotMem, hbase.dynTramp_nodup⟩
    dynTramp_funs := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨fn, specMap_get_insert_self ..⟩
      · exact hbase.dynTramp_funs p hp }

local macro "dyn_tramp_tail_sub_wf" st:ident "," hwf:ident "," hfit:ident : tactic => `(tactic| (
  intro h
  split at h <;> try (cases h; done)
  split at h
  all_goals
    try dsimp only at h
    try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
      MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    obtain ⟨argTys, _, h⟩ := except_bind_ok h
    obtain ⟨retTy, _, h⟩ := except_bind_ok h
    split at h <;> try (cases h; done)
    split at h
    · try dsimp only at h
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at h
      cases hfind : ($st).dynTrampolines.find? (fun p => p.1 == _)
      · rw [hfind] at h; try dsimp only at h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        split at h
        · have hfn : _ = _ := (congrArg Prod.fst (Except.ok.inj h)).symm
          have hst : _ = _ := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
          dsimp only at hfn hst
          have hfitFn : ($st).nextFnId + 1 < UInt32.size := by
            have h' := ($hfit).fn_lt; rw [hst] at h'; exact h'
          rw [hfn, hst]
          exact dynTramp_none_sub_wf $st _ _ $hwf hfind hfitFn
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          all_goals
            (split at h <;> try (cases h; done)
             have hfn : _ = _ := (congrArg Prod.fst (Except.ok.inj h)).symm
             have hst : _ = _ := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
             dsimp only at hfn hst
             have hfitFn : ($st).nextFnId + 1 < UInt32.size := by
               have h' := ($hfit).fn_lt; rw [hst] at h'; exact h'
             rw [hfn, hst]
             exact dynTramp_none_sub_wf $st _ _ $hwf hfind hfitFn)
      · rw [hfind] at h
        have hfn : _ = _ := (congrArg Prod.fst (Except.ok.inj h)).symm
        have hst : _ = _ := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
        dsimp only at hfn hst; rw [hfn, hst]
        exact ⟨MonoState.Sub.refl $st, $hwf, ($hwf).dynTramp_funs _ (List.mem_of_find?_eq_some hfind)⟩
    · split at h <;> try (cases h; done)
      try dsimp only at h
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at h
      cases hfind : ($st).dynTrampolines.find? (fun p => p.1 == _)
      · rw [hfind] at h; try dsimp only at h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        split at h
        · have hfn : _ = _ := (congrArg Prod.fst (Except.ok.inj h)).symm
          have hst : _ = _ := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
          dsimp only at hfn hst
          have hfitFn : ($st).nextFnId + 1 < UInt32.size := by
            have h' := ($hfit).fn_lt; rw [hst] at h'; exact h'
          rw [hfn, hst]
          exact dynTramp_none_sub_wf $st _ _ $hwf hfind hfitFn
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          all_goals
            (split at h <;> try (cases h; done)
             have hfn : _ = _ := (congrArg Prod.fst (Except.ok.inj h)).symm
             have hst : _ = _ := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
             dsimp only at hfn hst
             have hfitFn : ($st).nextFnId + 1 < UInt32.size := by
               have h' := ($hfit).fn_lt; rw [hst] at h'; exact h'
             rw [hfn, hst]
             exact dynTramp_none_sub_wf $st _ _ $hwf hfind hfitFn)
      · rw [hfind] at h
        have hfn : _ = _ := (congrArg Prod.fst (Except.ok.inj h)).symm
        have hst : _ = _ := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
        dsimp only at hfn hst; rw [hfn, hst]
        exact ⟨MonoState.Sub.refl $st, $hwf, ($hwf).dynTramp_funs _ (List.mem_of_find?_eq_some hfind)⟩))

theorem internDynDispatchTrampoline?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
    (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
    (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
    (dynSuperPath : List Nat := [])
    (dynAssocArgKeys : List (Option DynTraitArgKey) := [])
    (dynAssocValKeys : List NominalTyKey := [])
    (dynNonSelfArgKey? : Option DynTraitArgKey := none)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' ∧
    (∃ fn0, st'.functions.get fnName = some fn0) := by
  unfold internDynDispatchTrampoline? at h
  obtain ⟨td, _, h1⟩ := except_bind_ok h
  clear h
  dsimp (config := { zeta := false }) only at h1
  extract_lets _ _ _ _ _ _ jp at h1
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat)),
      jp x = .ok (fnName, rawRecvTy?, st') →
      MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' ∧
      (∃ fn0, st'.functions.get fnName = some fn0) := by
    intro x hx
    dsimp only [jp] at hx
    revert hx; dyn_tramp_tail_sub_wf st, hwf, hfit
  by_cases hcond : (td.langItem == some "Destruct" && methodId == 0) = true
  · simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
      throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, ↓reduceIte] at h1
    cases h0 : dynTys[0]? with
    | none => simp (config := { zeta := false }) only [h0] at h1; cases h1
    | some dyn0 =>
      simp (config := { zeta := false }) only [h0] at h1
      cases hlay : dyn0.pointee.layout <;>
        simp (config := { zeta := false }) only [hlay] at h1 <;> try (cases h1; done)
      rename_i tn
      cases h2 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
      | none => simp (config := { zeta := false }) only [h2] at h1; cases h1
      | some vtd =>
        simp (config := { zeta := false }) only [h2] at h1
        cases h3 : vtd.dropSlot? with
        | none => simp (config := { zeta := false }) only [h3] at h1; cases h1
        | some dSlot =>
          simp (config := { zeta := false }) only [h3] at h1
          cases h4 : vtd.vtableMethodSlots with
          | some slots =>
            simp (config := { zeta := false }) only [h4] at h1
            by_cases h5 : (!slots.contains dSlot) = true
            · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h1; cases h1
            · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h1
              exact hjp _ h1
          | none =>
            simp (config := { zeta := false }) only [h4] at h1
            by_cases h5 : (!(List.range vtd.methods.length).contains dSlot) = true
            · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h1; cases h1
            · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h1
              exact hjp _ h1
  · simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
      throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, Bool.false_eq_true, ↓reduceIte] at h1
    cases h0 : td.vtableMethodMap.find? (fun p => p.1 == methodId) with
    | none => simp (config := { zeta := false }) only [h0] at h1; cases h1
    | some p =>
      simp (config := { zeta := false }) only [h0] at h1
      cases h1' : dynTys[0]? with
      | none =>
        simp (config := { zeta := false }) only [h1'] at h1
        exact hjp _ h1
      | some dyn0 =>
        simp (config := { zeta := false }) only [h1'] at h1
        cases h2 : dyn0.pointee.layout <;>
          simp (config := { zeta := false }) only [h2] at h1 <;>
          try exact hjp _ h1
        rename_i tn
        by_cases h3 : (tn == ({ raw := mkName tid } : TraitName) && dynSuperPath.isEmpty) = true
        · simp (config := { zeta := false }) only [h3, ↓reduceIte] at h1
          exact hjp _ h1
        · simp (config := { zeta := false }) only [h3, Bool.false_eq_true, ↓reduceIte] at h1
          cases h4 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
          | none => simp (config := { zeta := false }) only [h4] at h1; cases h1
          | some vtd =>
            simp (config := { zeta := false }) only [h4] at h1
            cases h5 : (if (!dynSuperPath.isEmpty) = true then
                resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid
              else
                findSuperTraitSlotPath? bundle vtd.id tid) with
            | none => simp (config := { zeta := false }) only [h5] at h1; cases h1
            | some spath =>
              simp (config := { zeta := false }) only [h5] at h1
              exact hjp _ h1

private theorem fresh_promName_ne_mem {st : MonoState}
    (hids : ∀ p ∈ st.promotedGlobals, ∃ n < st.nextPromotedGlobalId, p.1 = ⟨mkName n⟩)
    {k : Nat} (hk_lt : k < UInt32.size) (hk_ge : st.nextPromotedGlobalId ≤ k) :
    (⟨mkName k⟩ : GlobalName) ∉ st.promotedGlobals.map Prod.fst := by
  intro hm
  rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
  rcases hids p hp with ⟨n, hn, hnm⟩
  have hlt : n < k := Nat.lt_of_lt_of_le hn hk_ge
  rw [hpeq] at hnm
  exact Nat.ne_of_lt hlt (mkName_inj (Nat.lt_trans hlt hk_lt) hk_lt (congrArg GlobalName.raw hnm.symm))

private theorem internInst_staticInitAddrs (st : MonoState) (key : MonoKey) :
    (internInst st key).2.staticInitAddrs = st.staticInitAddrs := by
  unfold internInst; dsimp only; split <;> try rfl
  split <;> rfl

private theorem ensureStaticInitLock_staticInitAddrs (st : MonoState) :
    (ensureStaticInitLock st).2.staticInitAddrs = st.staticInitAddrs := by
  unfold ensureStaticInitLock; dsimp only; split <;> rfl

theorem ensureStaticInitLock_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (st : MonoState)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit (ensureStaticInitLock st).2) :
    MonoState.Sub st (ensureStaticInitLock st).2 ∧
    MonoState.WfPending T bundle pending (ensureStaticInitLock st).2 := by
  refine ⟨{
    toRawSub := ensureStaticInitLock_rawSub st
    funs_ext := fun _ _ h => by simp only [ensureStaticInitLock]; split <;> exact h
    vtables_ext := fun _ _ h => by simp only [ensureStaticInitLock]; split <;> exact h
  }, ?_⟩
  unfold ensureStaticInitLock at hfit ⊢
  dsimp only at hfit ⊢
  cases hlock : st.staticInitLockGlobal? with
  | some nm => exact hwf
  | none =>
    simp only [hlock] at hfit
    have hlt : st.nextPromotedGlobalId < UInt32.size := Nat.lt_trans (Nat.lt_succ_self _) hfit.prom_lt
    have hnot : (⟨mkName st.nextPromotedGlobalId⟩ : GlobalName) ∉ st.promotedGlobals.map Prod.fst :=
      fresh_promName_ne_mem hwf.promoted_ids hlt (Nat.le_refl _)
    exact { hwf with
      promoted_ids := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨st.nextPromotedGlobalId, Nat.lt_succ_self _, rfl⟩
        · let ⟨n, hn, hnm⟩ := hwf.promoted_ids p hp
          exact ⟨n, Nat.lt_succ_of_lt hn, hnm⟩
      promoted_nodup := List.nodup_cons.mpr ⟨hnot, hwf.promoted_nodup⟩
      staticInitLock_prom := fun lockName hl => by
        cases hl; exact List.mem_cons_self ..
      staticInitData_prom := staticInitData_prom_mono (fun _ hp => List.mem_cons_of_mem _ hp)
        hwf.staticInitData_prom
      constInitCaches_prom := constInitCaches_prom_mono (fun _ hp => List.mem_cons_of_mem _ hp)
        hwf.constInitCaches_prom
      promoted_cache_disj := by
        have hnotCache : (⟨mkName st.nextPromotedGlobalId⟩ : GlobalName) ∉
            st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
            st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) := by
          intro hm
          apply hnot
          exact mem_cacheGlobals_mem_promoted hwf (by simp [hlock, hm])
        have hdisj := hwf.promoted_cache_disj
        simp only [hlock, Option.toList_none, List.nil_append] at hdisj
        simp only [Option.toList_some, List.singleton_append]
        exact List.nodup_cons.mpr ⟨hnotCache, hdisj⟩ }

private theorem staticInitAddr_insert_fn_sub_wf {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName}
    (s0 : MonoState) (gid : Nat) (inStaticInit : Bool) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending s0)
    (hnotMem : (gid, inStaticInit) ∉ s0.staticInitAddrs.map Prod.fst)
    (hfit : MonoIdsFit { s0 with
      nextFnId := s0.nextFnId + 1
      staticInitAddrs := ((gid, inStaticInit), ⟨mkName s0.nextFnId⟩) :: s0.staticInitAddrs
      functions := (s0.functions.insert ⟨mkName s0.nextFnId⟩ fn).2 }) :
    MonoState.Sub s0 { s0 with
      nextFnId := s0.nextFnId + 1
      staticInitAddrs := ((gid, inStaticInit), ⟨mkName s0.nextFnId⟩) :: s0.staticInitAddrs
      functions := (s0.functions.insert ⟨mkName s0.nextFnId⟩ fn).2 } ∧
    MonoState.WfPending T bundle pending { s0 with
      nextFnId := s0.nextFnId + 1
      staticInitAddrs := ((gid, inStaticInit), ⟨mkName s0.nextFnId⟩) :: s0.staticInitAddrs
      functions := (s0.functions.insert ⟨mkName s0.nextFnId⟩ fn).2 } := by
  have hfnLt : s0.nextFnId < UInt32.size := Nat.lt_trans (Nat.lt_succ_self _) hfit.fn_lt
  have hbase := wfPending_insert_fresh_fn hwf hfnLt fn
  refine ⟨{
    toRawSub := {
      MonoState.RawSub.refl s0 with
      nextFn_le := Nat.le_succ _
      staticInitAddrs_ext := ⟨[_], rfl⟩ }
    funs_ext := insert_fresh_fn_funs_ext hwf hfnLt fn
    vtables_ext := fun _ _ hv => hv
  }, { hbase with
    staticInitAddrs_funs := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨fn, specMap_get_insert_self ..⟩
      · exact hbase.staticInitAddrs_funs p hp
    staticInitAddrs_nodup := List.nodup_cons.mpr ⟨hnotMem, hbase.staticInitAddrs_nodup⟩ }⟩

local macro "close_static_init_buf_raw" s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact MonoState.RawSub.refl $s0
  all_goals
    cases hBuf
    exact {
      MonoState.RawSub.refl $s0 with
      nextProm_le := by dsimp only; omega
      staticInitData_ext := ⟨[(_, _, _)], rfl⟩
      promoted_ext := ⟨[_, _], rfl⟩
      promoted_new := fun p hp => by
        dsimp only at hp ⊢
        simp only [List.mem_cons] at hp
        rcases hp with h0 | h0 | hp
        · exact Or.inr ⟨($s0).nextPromotedGlobalId, Nat.le_refl _, by omega, congrArg Prod.fst h0⟩
        · exact Or.inr ⟨($s0).nextPromotedGlobalId + 1, Nat.le_succ _, by omega, congrArg Prod.fst h0⟩
        · exact Or.inl hp
    }))

private theorem staticInitBuf_insert_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (s0 : MonoState) {gid : Nat} (sz : Size) (al bufAlign : Align)
    {g : PolyGlobalDecl} {gTy : Ty}
    (hwf : MonoState.WfPending T bundle pending s0)
    (hg : bundle.globals.find? (·.id == gid) = some g)
    (hty : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy)
    (hlay : gTy.layout? T = some (.Sized sz al))
    (halign : bufAlign = if g.align.bytes > al.bytes then g.align else al)
    (hfind : s0.staticInitData.find? (fun p => p.1 == gid) = none)
    (hfit : MonoIdsFit { s0 with
      nextPromotedGlobalId := s0.nextPromotedGlobalId + 1 + 1
      staticInitData := (gid, ⟨mkName s0.nextPromotedGlobalId⟩, ⟨mkName (s0.nextPromotedGlobalId + 1)⟩) :: s0.staticInitData
      promotedGlobals :=
        (⟨mkName s0.nextPromotedGlobalId⟩, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }) ::
        (⟨mkName (s0.nextPromotedGlobalId + 1)⟩, { bytes := [some 0], relocations := [], align := Align.ONE }) ::
        s0.promotedGlobals }) :
    MonoState.Sub s0 { s0 with
      nextPromotedGlobalId := s0.nextPromotedGlobalId + 1 + 1
      staticInitData := (gid, ⟨mkName s0.nextPromotedGlobalId⟩, ⟨mkName (s0.nextPromotedGlobalId + 1)⟩) :: s0.staticInitData
      promotedGlobals :=
        (⟨mkName s0.nextPromotedGlobalId⟩, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }) ::
        (⟨mkName (s0.nextPromotedGlobalId + 1)⟩, { bytes := [some 0], relocations := [], align := Align.ONE }) ::
        s0.promotedGlobals } ∧
    MonoState.WfPending T bundle pending { s0 with
      nextPromotedGlobalId := s0.nextPromotedGlobalId + 1 + 1
      staticInitData := (gid, ⟨mkName s0.nextPromotedGlobalId⟩, ⟨mkName (s0.nextPromotedGlobalId + 1)⟩) :: s0.staticInitData
      promotedGlobals :=
        (⟨mkName s0.nextPromotedGlobalId⟩, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }) ::
        (⟨mkName (s0.nextPromotedGlobalId + 1)⟩, { bytes := [some 0], relocations := [], align := Align.ONE }) ::
        s0.promotedGlobals } := by
  have hpromLt : s0.nextPromotedGlobalId + 1 + 1 < UInt32.size := by
    have := hfit.prom_lt; dsimp only at this; omega
  have hnotData : gid ∉ s0.staticInitData.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨kg, _, _⟩, hkm, hkeq⟩
    dsimp only at hkeq; rw [hkeq] at hkm
    exact absurd (beq_self_eq_true gid) (List.find?_eq_none.mp hfind _ hkm)
  have hnot1 : (⟨mkName s0.nextPromotedGlobalId⟩ : GlobalName) ∉ s0.promotedGlobals.map Prod.fst :=
    fresh_promName_ne_mem hwf.promoted_ids (by omega) (Nat.le_refl _)
  have hnot2 : (⟨mkName (s0.nextPromotedGlobalId + 1)⟩ : GlobalName) ∉ s0.promotedGlobals.map Prod.fst :=
    fresh_promName_ne_mem hwf.promoted_ids (by omega) (Nat.le_succ _)
  have hne12 : (⟨mkName s0.nextPromotedGlobalId⟩ : GlobalName) ≠ ⟨mkName (s0.nextPromotedGlobalId + 1)⟩ :=
    globalName_mkName_ne (by omega) (by omega) (by omega)
  have hpromMono : ∀ p, p ∈ s0.promotedGlobals →
      p ∈ (⟨mkName s0.nextPromotedGlobalId⟩, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }) ::
        (⟨mkName (s0.nextPromotedGlobalId + 1)⟩, { bytes := [some 0], relocations := [], align := Align.ONE }) ::
        s0.promotedGlobals :=
    fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
  refine ⟨{
    toRawSub := {
      MonoState.RawSub.refl s0 with
      nextProm_le := by dsimp only; omega
      staticInitData_ext := ⟨[(_, _, _)], rfl⟩
      promoted_ext := ⟨[_, _], rfl⟩
      promoted_new := fun p hp => by
        dsimp only at hp ⊢
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact Or.inr ⟨s0.nextPromotedGlobalId, Nat.le_refl _, by omega, rfl⟩
        · exact Or.inr ⟨s0.nextPromotedGlobalId + 1, Nat.le_succ _, by omega, rfl⟩
        · exact Or.inl hp
    }
    funs_ext := fun _ _ hf => hf
    vtables_ext := fun _ _ hv => hv
  }, { hwf with
    staticInitData_nodup := List.nodup_cons.mpr ⟨hnotData, hwf.staticInitData_nodup⟩
    promoted_ids := fun p hp => by
      dsimp only at hp ⊢
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨s0.nextPromotedGlobalId, by omega, rfl⟩
      · exact ⟨s0.nextPromotedGlobalId + 1, by omega, rfl⟩
      · let ⟨n, hn, hnm⟩ := hwf.promoted_ids p hp
        exact ⟨n, by omega, hnm⟩
    promoted_nodup := List.nodup_cons.mpr
      ⟨by simp [hne12, hnot1], List.nodup_cons.mpr ⟨hnot2, hwf.promoted_nodup⟩⟩
    staticInitLock_prom := staticInitLock_prom_mono hpromMono hwf.staticInitLock_prom
    staticInitData_prom := fun gid' bn' fn' hmem => by
      rcases List.mem_cons.mp hmem with heq | hmem
      · cases heq
        refine ⟨⟨_, List.mem_cons_self ..⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        intro g' gTy' sz' al' hg' hty' hlay'
        have hgEq : g' = g := Option.some.inj (hg'.symm.trans hg)
        subst hgEq
        have htyEq : gTy' = gTy := Except.ok.inj (hty'.symm.trans hty)
        subst htyEq
        rw [hlay] at hlay'
        cases hlay'
        rw [← halign]
        exact List.mem_cons_self ..
      · exact staticInitData_prom_mono hpromMono hwf.staticInitData_prom gid' bn' fn' hmem
    constInitCaches_prom := constInitCaches_prom_mono hpromMono hwf.constInitCaches_prom
    promoted_cache_disj := by
      have hnot1' : (⟨mkName s0.nextPromotedGlobalId⟩ : GlobalName) ∉
          s0.staticInitLockGlobal?.toList ++
          s0.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
          s0.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) :=
        fun hm => hnot1 (mem_cacheGlobals_mem_promoted hwf hm)
      have hnot2' : (⟨mkName (s0.nextPromotedGlobalId + 1)⟩ : GlobalName) ∉
          s0.staticInitLockGlobal?.toList ++
          s0.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
          s0.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) :=
        fun hm => hnot2 (mem_cacheGlobals_mem_promoted hwf hm)
      simpa only [List.flatMap_cons, List.cons_append, List.singleton_append, List.nil_append] using
        nodup_cons_two_mid hwf.promoted_cache_disj hne12 hnot1' hnot2' }⟩

local macro "close_static_init_buf_sub_wf" T:term "," bundle:term "," s0:term "," hwf:term "," hfit:term "," hOracle:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact ⟨⟨⟨MonoState.Sub.refl $s0, $hwf⟩, rfl⟩,
      env_noCycle_norm_of_withParents $T $bundle $hOracle
        { tyArgs := [], constArgs := [], traitArgs := [] } EnvNoCycleStubs.empty EnvDynKeysNorm.empty _ ‹_› ‹_›⟩
  all_goals
    cases hBuf
    exact ⟨⟨staticInitBuf_insert_sub_wf $T $bundle $s0 _ _ _ $hwf ‹_› ‹_› ‹_› (by first | rw [ite_eq_left ‹_›] | rw [ite_eq_right ‹_›]) ‹_› $hfit, rfl⟩,
      env_noCycle_norm_of_withParents $T $bundle $hOracle
        { tyArgs := [], constArgs := [], traitArgs := [] } EnvNoCycleStubs.empty EnvDynKeysNorm.empty _ ‹_› ‹_›⟩))

local macro "close_static_init_entry_raw" s0:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure] at hEntry
  split at hEntry <;> try (cases hEntry; done)
  rename_i resBuf hBuf
  cases hEntry
  refine MonoState.RawSub.trans ?_ (internInst_rawSub resBuf.2.2.2.2.2.2 _)
  revert hBuf; close_static_init_buf_raw $s0))

private theorem staticInitEntry_finish_sub_wf {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName}
    {s0 sData sInit : MonoState} (initKey : MonoKey)
    (hBufSubWf : (MonoState.Sub s0 sData ∧ MonoState.WfPending T bundle pending sData) ∧ sData.staticInitAddrs = sInit.staticInitAddrs)
    (hfit : MonoIdsFit (internInst sData initKey).2)
    (hKeyCyc : EnvNoCycleStubs initKey.env) (hKeyNorm : EnvDynKeysNorm initKey.env) :
    MonoState.Sub s0 (internInst sData initKey).2 ∧
    MonoState.WfPending T bundle pending (internInst sData initKey).2 ∧
    (internInst sData initKey).2.staticInitAddrs = sInit.staticInitAddrs := by
  rcases internInst_sub_wf sData initKey hBufSubWf.1.2 hfit hKeyCyc hKeyNorm with ⟨hs2, hw2, _⟩
  exact ⟨MonoState.Sub.trans hBufSubWf.1.1 hs2, hw2, (internInst_staticInitAddrs sData initKey).trans hBufSubWf.2⟩

local macro "close_static_init_entry_sub_wf" T:term "," bundle:term "," pending:term "," s0:term "," sInit:term "," hwf:term "," hEqAddr:term "," hfit:term "," hOracle:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure] at hEntry
  split at hEntry <;> try (cases hEntry; done)
  rename_i resBuf hBuf
  suffices hAbs : ∀ (e : StaticInitEntry) (cg : List Nat) (r : StaticInitEntry × MonoState),
      Except.pure (e, (internInst resBuf.2.2.2.2.2.2
        { funId := resBuf.2.2.1, env := resBuf.2.2.2.1, inStaticInit := true, cyclicGids := cg }).2) = .ok r →
      MonoIdsFit r.2 →
      MonoState.Sub $s0 r.2 ∧ MonoState.WfPending $T $bundle $pending r.2 ∧ r.2.staticInitAddrs = ($sInit).staticInitAddrs from
    hAbs _ _ _ hEntry $hfit
  intro e cg r hEntry' hfitR
  cases hEntry'
  have hfitBuf : MonoIdsFit resBuf.2.2.2.2.2.2 :=
    MonoIdsFit.of_rawSub (internInst_rawSub resBuf.2.2.2.2.2.2 _) hfitR
  have hBufAll : ((MonoState.Sub $s0 resBuf.2.2.2.2.2.2 ∧ MonoState.WfPending $T $bundle $pending resBuf.2.2.2.2.2.2) ∧
      resBuf.2.2.2.2.2.2.staticInitAddrs = ($s0).staticInitAddrs) ∧
      EnvNoCycleStubs resBuf.2.2.2.1 ∧ EnvDynKeysNorm resBuf.2.2.2.1 := by
    revert hBuf; close_static_init_buf_sub_wf $T, $bundle, $s0, $hwf, hfitBuf, $hOracle
  have hBufSubWf : (MonoState.Sub $s0 resBuf.2.2.2.2.2.2 ∧ MonoState.WfPending $T $bundle $pending resBuf.2.2.2.2.2.2) ∧
      resBuf.2.2.2.2.2.2.staticInitAddrs = ($sInit).staticInitAddrs :=
    ⟨hBufAll.1.1, hBufAll.1.2.trans $hEqAddr⟩
  exact staticInitEntry_finish_sub_wf _ hBufSubWf hfitR hBufAll.2.1 hBufAll.2.2))

local macro "close_static_init_entries_forIn_raw" xs:term "," initSt:term "," res:term "," hfor:ident : tactic => `(tactic| (
  refine list_forIn_except_inv $xs ($initSt, []) $res _
    (fun p => MonoState.RawSub $initSt p.1)
    (MonoState.RawSub.refl $initSt)
    (fun x _ p hp step hstep => by
      obtain ⟨resEntry, hEntry, hstep⟩ := except_bind_ok hstep
      have hstep' := except_pure_ok_eq hstep; cases hstep'
      refine MonoState.RawSub.trans hp ?_
      revert hEntry; close_static_init_entry_raw p.1)
    $hfor))

local macro "close_static_init_entries_forIn_sub_wf" T:term "," bundle:term "," pending:term "," xs:term "," initSt:term "," res:term "," hwfInit:term "," hfitRes:term "," hOracle:term "," hfor:ident : tactic => `(tactic| (
  refine list_forIn_except_inv_fit $xs ($initSt, []) $res _
    (fun p1 p2 => MonoState.RawSub p1.1 p2.1)
    (fun p => MonoState.RawSub.refl p.1)
    (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
    (fun p => MonoIdsFit p.1)
    (fun p1 p2 hr hf => MonoIdsFit.of_rawSub hr hf)
    (fun p => MonoState.Sub $initSt p.1 ∧ MonoState.WfPending $T $bundle $pending p.1 ∧ p.1.staticInitAddrs = ($initSt).staticInitAddrs)
    ⟨MonoState.Sub.refl $initSt, $hwfInit, rfl⟩
    (fun x _ p step hstep => by
      obtain ⟨resEntry, hEntry, hstep⟩ := except_bind_ok hstep
      have hstep' := except_pure_ok_eq hstep; cases hstep'
      revert hEntry; close_static_init_entry_raw p.1)
    (fun x _ p ⟨hpSub, hpWf, hpAddr⟩ step hstep => by
      obtain ⟨resEntry, hEntry, hstep⟩ := except_bind_ok hstep
      have hstep' := except_pure_ok_eq hstep; cases hstep'
      intro hfitS
      suffices h1 : MonoState.Sub p.1 resEntry.2 ∧ MonoState.WfPending $T $bundle $pending resEntry.2 ∧
          resEntry.2.staticInitAddrs = ($initSt).staticInitAddrs from
        ⟨MonoState.Sub.trans hpSub h1.1, h1.2.1, h1.2.2⟩
      clear hpSub
      revert hEntry
      close_static_init_entry_sub_wf $T, $bundle, $pending, p.1, $initSt, hpWf, hpAddr, hfitS, $hOracle)
    $hfitRes $hfor))

theorem internStaticInitAddr?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (gid : Nat) (inStaticInit : Bool) (st st' : MonoState) (fnName : FnName)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (h : internStaticInitAddr? T bundle gid inStaticInit st = .ok (fnName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold internStaticInitAddr? at h
  cases hfind : st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) with
  | some p =>
    simp only [hfind, pure, Except.pure] at h
    cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
  | none =>
    have hnotMemSt : (gid, inStaticInit) ∉ st.staticInitAddrs.map Prod.fst := by
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
      dsimp only at hkeq; rw [hkeq] at hkm
      exact absurd (beq_self_eq_true (gid, inStaticInit)) (List.find?_eq_none.mp hfind _ hkm)
    simp only [hfind] at h
    try dsimp only at h
    by_cases hIn : inStaticInit = true
    · simp (config := { zeta := false }) only [hIn, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨resBuf, hBuf, hfin⟩ := except_bind_ok h
      have hfin' := except_pure_ok_eq hfin; cases hfin'
      have hfitBuf : MonoIdsFit resBuf.2.2.2.2.2.2 :=
        ⟨Nat.lt_trans (Nat.lt_succ_self _) hfit.fn_lt, hfit.vt_lt, hfit.prom_lt⟩
      have h1 : ((MonoState.Sub st resBuf.2.2.2.2.2.2 ∧ MonoState.WfPending T bundle pending resBuf.2.2.2.2.2.2) ∧
          resBuf.2.2.2.2.2.2.staticInitAddrs = st.staticInitAddrs) ∧
          EnvNoCycleStubs resBuf.2.2.2.1 ∧ EnvDynKeysNorm resBuf.2.2.2.1 := by
        revert hBuf; close_static_init_buf_sub_wf T, bundle, st, hwf, hfitBuf, hOracle
      have hnotMem1 : (gid, true) ∉ resBuf.2.2.2.2.2.2.staticInitAddrs.map Prod.fst := by
        rw [h1.1.2]; simpa [hIn] using hnotMemSt
      rcases staticInitAddr_insert_fn_sub_wf resBuf.2.2.2.2.2.2 gid true _ h1.1.1.2 hnotMem1 hfit with ⟨h2, hwf2⟩
      exact ⟨MonoState.Sub.trans h1.1.1.1 h2, hwf2⟩
    · simp (config := { zeta := false }) only [hIn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨graph, _, h⟩ := except_bind_ok h
      obtain ⟨orderedGids, _, h⟩ := except_bind_ok h
      obtain ⟨resEntries, hforEntries, h⟩ := except_bind_ok h
      split at h <;> try (cases h; done)
      have h' := except_pure_ok_eq h; cases h'
      have hfitEntries : MonoIdsFit resEntries.1 :=
        ⟨Nat.lt_trans (Nat.lt_succ_self _) hfit.fn_lt, hfit.vt_lt, hfit.prom_lt⟩
      have hEntriesRaw : MonoState.RawSub (ensureStaticInitLock st).2 resEntries.1 := by
        close_static_init_entries_forIn_raw orderedGids.zipIdx, (ensureStaticInitLock st).2, resEntries, hforEntries
      have hfitLock : MonoIdsFit (ensureStaticInitLock st).2 := MonoIdsFit.of_rawSub hEntriesRaw hfitEntries
      have hlock := ensureStaticInitLock_sub_wf (T := T) (bundle := bundle) st hwf hfitLock
      have hEntries : MonoState.Sub (ensureStaticInitLock st).2 resEntries.1 ∧
          MonoState.WfPending T bundle pending resEntries.1 ∧
          resEntries.1.staticInitAddrs = (ensureStaticInitLock st).2.staticInitAddrs := by
        close_static_init_entries_forIn_sub_wf T, bundle, pending, orderedGids.zipIdx, (ensureStaticInitLock st).2, resEntries, hlock.2, hfitEntries, hOracle, hforEntries
      have hnotMem1 : (gid, false) ∉ resEntries.1.staticInitAddrs.map Prod.fst := by
        rw [hEntries.2.2, ensureStaticInitLock_staticInitAddrs]
        have hInF : inStaticInit = false := Bool.eq_false_iff.mpr hIn
        simpa [hInF] using hnotMemSt
      rcases staticInitAddr_insert_fn_sub_wf resEntries.1 gid false _ hEntries.2.1 hnotMem1 hfit with ⟨hfinSub, hfinWf⟩
      exact ⟨MonoState.Sub.trans hlock.1 (MonoState.Sub.trans hEntries.1 hfinSub), hfinWf⟩

theorem internBuiltinCopyClone?_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit (internBuiltinCopyClone? isCloneFrom rSelf st).2) :
    MonoState.Sub st (internBuiltinCopyClone? isCloneFrom rSelf st).2 ∧
    MonoState.WfPending T bundle pending (internBuiltinCopyClone? isCloneFrom rSelf st).2 := by
  have hraw := internBuiltinCopyClone?_rawSub isCloneFrom rSelf st
  have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
  unfold internBuiltinCopyClone? at hraw ⊢
  dsimp only at hraw ⊢
  cases hfind : st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some p =>
    dsimp only
    exact ⟨MonoState.Sub.refl st, hwf⟩
  | none =>
    rw [hfind] at hraw
    dsimp only at hraw ⊢
    have hnotBeq : ∀ p ∈ st.builtinCopyClones,
        (isCloneFrom == p.1.1 && rSelf.beqExact p.1.2) = false := by
      intro p hp
      have hnone := List.find?_eq_none.mp hfind p hp
      by_cases h1 : (isCloneFrom == p.1.1) = true
      · by_cases h2 : rSelf.beqExact p.1.2 = true
        · have h1' : (p.1.1 == isCloneFrom) = true := BEq.symm h1
          have h2' : p.1.2.beqExact rSelf = true := resolvedTy_beqExact_symm h2
          simp [h1', h2'] at hnone
        · simp [h2]
      · simp [h1]
    exact ⟨{ toRawSub := hraw
             funs_ext := insert_fresh_fn_funs_ext hwf hfitSt.fn_lt _
             vtables_ext := fun _ _ h => h },
      { wfPending_insert_fresh_fn hwf hfitSt.fn_lt _ with
        builtinCopyClones_funs := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨_, specMap_get_insert_self ..⟩
          · rcases hwf.builtinCopyClones_funs p hp with ⟨fn0, hfn0⟩
            exact ⟨fn0, insert_fresh_fn_funs_ext hwf hfitSt.fn_lt _ _ _ hfn0⟩
        builtinCopyClones_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, hwf.builtinCopyClones_beq_pw⟩ }⟩

theorem internBuiltinCopyClone?_fn_defined {T : Type} [Target T] {bundle : PolyBundle} {pending : List VTableName}
    (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState)
    (hwf : MonoState.WfPending T bundle pending st) :
    ∃ fn, (internBuiltinCopyClone? isCloneFrom rSelf st).2.functions.get
      (internBuiltinCopyClone? isCloneFrom rSelf st).1 = some fn := by
  unfold internBuiltinCopyClone?
  dsimp only
  cases hfind : st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some p =>
    dsimp only
    exact hwf.builtinCopyClones_funs p (List.mem_of_find?_eq_some hfind)
  | none =>
    dsimp only
    exact ⟨_, specMap_get_insert_self ..⟩

theorem resolveCallee?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (callee : PolyCallee)
    (st st' : MonoState) (fnName : FnName)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : resolveCallee? T bundle env callee st = .ok (fnName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold resolveCallee? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  rename_i hrc
  split at h
  · have hpair := Except.ok.inj h
    have hst : st' = (internInst st _).2 := (congrArg Prod.snd hpair).symm
    subst hst
    have ⟨hKeyCyc, hKeyNorm⟩ :=
      resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee _ hrc
    rcases internInst_sub_wf st _ hwf hfit hKeyCyc hKeyNorm with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · split at h <;> try (cases h; done)
    rename_i r htr
    split at h <;> cases h
    rcases internDynDispatchTrampoline?_sub_wf T bundle _ _ _ _ _ _ _ _ _ _ _ _ _ st r.2.2 r.1 r.2.1 hwf hfit htr with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · have hpair := Except.ok.inj h
    have hst : st' = (internBuiltinCopyClone? _ _ st).2 := (congrArg Prod.snd hpair).symm
    subst hst
    exact internBuiltinCopyClone?_sub_wf _ _ st hwf hfit
  · have hpair := Except.ok.inj h
    have hst : st' = (internStaticGlobalGetter? _ _ st).2 := (congrArg Prod.snd hpair).symm
    subst hst
    rcases internStaticGlobalGetter?_sub_wf _ _ st hwf hfit with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · exact internStaticInitAddr?_sub_wf T bundle _ false st st' fnName hwf hfit hOracle h
  · cases h

private theorem vtable_shim_insert_sub_wf {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName}
    (st st1 : MonoState) (concreteKey : MonoKey) (concreteFn : FnName)
    (cacheKey : Nat × FnName × Ty × CallingConvention × Bool) (fn : Function)
    (heq_inst : internInst st concreteKey = (concreteFn, st1))
    (hfind : st1.vtableMethodShims.find? (fun p => p.1 == cacheKey) = none)
    (hwf : MonoState.WfPending T bundle pending st)
    (hfit : MonoIdsFit { st1 with
      functions := (st1.functions.insert ⟨mkName st1.nextFnId⟩ fn).2
      nextFnId := st1.nextFnId + 1
      vtableMethodShims := (cacheKey, ⟨mkName st1.nextFnId⟩) :: st1.vtableMethodShims })
    (hKeyCyc : EnvNoCycleStubs concreteKey.env) (hKeyNorm : EnvDynKeysNorm concreteKey.env) :
    MonoState.Sub st { st1 with
      functions := (st1.functions.insert ⟨mkName st1.nextFnId⟩ fn).2
      nextFnId := st1.nextFnId + 1
      vtableMethodShims := (cacheKey, ⟨mkName st1.nextFnId⟩) :: st1.vtableMethodShims } ∧
    MonoState.WfPending T bundle pending { st1 with
      functions := (st1.functions.insert ⟨mkName st1.nextFnId⟩ fn).2
      nextFnId := st1.nextFnId + 1
      vtableMethodShims := (cacheKey, ⟨mkName st1.nextFnId⟩) :: st1.vtableMethodShims } := by
  have hst1 : st1 = (internInst st concreteKey).2 := (congrArg Prod.snd heq_inst).symm
  subst hst1
  have hfit1 : MonoIdsFit (internInst st concreteKey).2 := {
    fn_lt := Nat.lt_of_le_of_lt (Nat.le_succ _) hfit.fn_lt
    vt_lt := hfit.vt_lt
    prom_lt := hfit.prom_lt
  }
  rcases internInst_sub_wf st concreteKey hwf hfit1 hKeyCyc hKeyNorm with ⟨hsub1, hwf1, _⟩
  have hnotMem : cacheKey ∉ (internInst st concreteKey).2.vtableMethodShims.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
    dsimp only at hkeq; rw [hkeq] at hkm
    exact absurd (beq_self_eq_true cacheKey) (List.find?_eq_none.mp hfind _ hkm)
  have hbase := wfPending_insert_fresh_fn hwf1 hfit1.fn_lt fn
  have hfunsExt := insert_fresh_fn_funs_ext hwf1 hfit1.fn_lt fn
  have hsub2 : MonoState.Sub (internInst st concreteKey).2 { (internInst st concreteKey).2 with
      functions := ((internInst st concreteKey).2.functions.insert ⟨mkName (internInst st concreteKey).2.nextFnId⟩ fn).2
      nextFnId := (internInst st concreteKey).2.nextFnId + 1
      vtableMethodShims := (cacheKey, ⟨mkName (internInst st concreteKey).2.nextFnId⟩) ::
        (internInst st concreteKey).2.vtableMethodShims } := {
    MonoState.RawSub.refl (internInst st concreteKey).2 with
    nextFn_le := Nat.le_succ _
    vtableMethodShims_ext := ⟨[(cacheKey, ⟨mkName (internInst st concreteKey).2.nextFnId⟩)], rfl⟩
    funs_ext := hfunsExt
    vtables_ext := fun _ _ h => h
  }
  exact ⟨MonoState.Sub.trans hsub1 hsub2, { hbase with
    vtableMethodShims_nodup := List.nodup_cons.mpr ⟨hnotMem, hbase.vtableMethodShims_nodup⟩
    vtableMethodShims_funs := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨fn, specMap_get_insert_self ..⟩
      · exact hbase.vtableMethodShims_funs p hp }⟩

local macro "vtable_shim_leaf_wf" st:ident "," concreteKey:ident "," heq_inst:term "," hwf:ident "," hfit:ident "," hKeyCyc:ident "," hKeyNorm:ident : tactic => `(tactic| (
  intro h
  split at h
  · cases h
    have hst1 : _ = (internInst $st $concreteKey).2 := (congrArg Prod.snd $heq_inst).symm
    dsimp only at hst1
    rw [hst1] at $hfit ⊢
    rcases internInst_sub_wf $st $concreteKey $hwf $hfit $hKeyCyc $hKeyNorm with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · split at h <;> try (cases h; done)
    cases h
    exact vtable_shim_insert_sub_wf $st _ $concreteKey _ _ _ $heq_inst ‹_› $hwf $hfit $hKeyCyc $hKeyNorm))

local macro "vtable_self_tail2_wf" bundle:ident "," selfId:ident "," st:ident "," concreteKey:ident "," heq_inst:term "," hwf:ident "," hfit:ident "," hKeyCyc:ident "," hKeyNorm:ident : tactic => `(tactic| (
  intro h
  cases hgp : getPolyTy? $bundle $selfId with
  | error _ =>
    simp (config := { zeta := false }) only [hgp] at h
    cases h
  | ok ptd =>
    simp (config := { zeta := false }) only [hgp] at h
    clear hgp
    cases ptd <;> try (cases h; done)
    rename_i d v
    cases d <;> try (cases h; done)
    cases v <;> try (cases h; done)
    try dsimp (config := { zeta := false }) at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    revert h; vtable_shim_leaf_wf $st, $concreteKey, $heq_inst, $hwf, $hfit, $hKeyCyc, $hKeyNorm))

local macro "vtable_self_tail1_wf" bundle:ident "," selfId:ident "," st:ident "," concreteKey:ident "," heq_inst:term "," hwf:ident "," hfit:ident "," hKeyCyc:ident "," hKeyNorm:ident : tactic => `(tactic| (
  intro h
  cases hgp : getPolyTy? $bundle $selfId with
  | error _ =>
    simp (config := { zeta := false }) only [hgp] at h
    cases h
  | ok ptd =>
    simp (config := { zeta := false }) only [hgp] at h
    clear hgp
    cases ptd <;> try (cases h; done)
    rename_i d v
    cases d <;> try (cases h; done)
    cases v <;> try (cases h; done)
    try dsimp (config := { zeta := false }) at h
    split at h <;> try (cases h; done)
    revert h; vtable_shim_leaf_wf $st, $concreteKey, $heq_inst, $hwf, $hfit, $hKeyCyc, $hKeyNorm))

theorem internVTableMethodShim?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv)
    (methodFun : PolyFunRef) (st st' : MonoState) (fnName : FnName)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs vtEnv) (hEnvNorm : EnvDynKeysNorm vtEnv)
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun st = .ok (fnName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold internVTableMethodShim? at h
  split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done)
  obtain ⟨res, hrc, h⟩ := except_bind_ok h
  cases res
  all_goals (try (dsimp only at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
  rename_i concreteKey
  dsimp only at h
  have ⟨hKeyCyc, hKeyNorm⟩ :=
    resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle vtEnv hEnvCyc hEnvNorm (.Fun methodFun) concreteKey hrc
  cases heq_inst : internInst st concreteKey with
  | mk concreteFn st1 =>
    rw [heq_inst] at h
    dsimp only at h
    obtain ⟨pf, _, h⟩ := except_bind_ok h
    obtain ⟨concreteArgTys, _, h⟩ := except_bind_ok h
    obtain ⟨retLidTy, _, h⟩ := except_bind_ok h
    obtain ⟨concreteRetTy, _, h⟩ := except_bind_ok h
    split at h <;>
      (try (simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    obtain ⟨msigRecvDef, hgp_recv, h⟩ := except_bind_ok h
    clear hgp_recv
    simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
      MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    · rename_i rk selfId
      revert h; vtable_self_tail2_wf bundle, selfId, st, concreteKey, heq_inst, hwf, hfit, hKeyCyc, hKeyNorm
    · rename_i selfId _
      revert h; vtable_self_tail2_wf bundle, selfId, st, concreteKey, heq_inst, hwf, hfit, hKeyCyc, hKeyNorm
    · rename_i selfId
      revert h; vtable_self_tail1_wf bundle, selfId, st, concreteKey, heq_inst, hwf, hfit, hKeyCyc, hKeyNorm
    · split at h <;> try (cases h; done)
      revert h; vtable_shim_leaf_wf st, concreteKey, heq_inst, hwf, hfit, hKeyCyc, hKeyNorm

private theorem wfPending_insert_vt {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} (st0 st1 : MonoState)
    (vtable : VTable) (hfit : MonoIdsFit st1)
    (hwf0 : MonoState.WfPending T bundle pending st0)
    (hwf1 : MonoState.WfPending T bundle (⟨mkName st0.nextVTableId⟩ :: pending) st1)
    (hfuns01 : ∀ fnName fn, st0.functions.get fnName = some fn → st1.functions.get fnName = some fn)
    (hvts01 : ∀ vn vt, st0.vtables.get vn = some vt → st1.vtables.get vn = some vt)
    (hvtLt : st0.nextVTableId < st1.nextVTableId)
    (hrawFinal : MonoState.RawSub st0 { st1 with vtables := (st1.vtables.insert ⟨mkName st0.nextVTableId⟩ vtable).2 }) :
    MonoState.Sub st0 { st1 with vtables := (st1.vtables.insert ⟨mkName st0.nextVTableId⟩ vtable).2 } ∧
    MonoState.WfPending T bundle pending { st1 with vtables := (st1.vtables.insert ⟨mkName st0.nextVTableId⟩ vtable).2 } := by
  let vtName : VTableName := ⟨mkName st0.nextVTableId⟩
  have hfit0 : st0.nextVTableId < UInt32.size := Nat.lt_trans hvtLt hfit.vt_lt
  have hSub : MonoState.Sub st0 { st1 with vtables := (st1.vtables.insert vtName vtable).2 } := {
    toRawSub := hrawFinal
    funs_ext := hfuns01
    vtables_ext := fun vn vt hget => by
      have hne : vtName ≠ vn := by
        intro heq
        rcases hwf0.vtables_ids vn vt hget with ⟨n, hn, hvn⟩
        rw [← heq] at hvn
        exact Nat.ne_of_gt hn (mkName_inj hfit0 (Nat.lt_trans hn hfit0) (congrArg VTableName.raw hvn))
      rw [specMap_get_insert_ne]
      · exact hvts01 vn vt hget
      · exact hne
  }
  have hCompl : ∀ {α : Type} (xs : List (α × VTableName)),
      (∀ p ∈ xs, p.2 ∈ vtName :: pending ∨ ∃ vt, st1.vtables.get p.2 = some vt) →
      ∀ p ∈ xs, p.2 ∈ pending ∨ ∃ vt, (st1.vtables.insert vtName vtable).2.get p.2 = some vt := by
    intro α xs hxs p hp
    rcases hxs p hp with hmem | ⟨vt, hget⟩
    · rcases List.mem_cons.mp hmem with heq | hmem'
      · right; rw [heq]; exact ⟨vtable, specMap_get_insert_self ..⟩
      · left; exact hmem'
    · right
      by_cases heq : p.2 = vtName
      · rw [heq]; exact ⟨vtable, specMap_get_insert_self ..⟩
      · rw [specMap_get_insert_ne]
        · exact ⟨vt, hget⟩
        · exact Ne.symm heq
  refine ⟨hSub, { hwf1 with
    vtables_ids := fun vn vt hget => by
      by_cases heq : vn = vtName
      · exact ⟨st0.nextVTableId, hvtLt, heq⟩
      · rw [specMap_get_insert_ne] at hget
        · exact hwf1.vtables_ids vn vt hget
        · exact Ne.symm heq
    pending_ids := fun vn hmem => hwf1.pending_ids vn (List.mem_cons_of_mem _ hmem)
    vtAssigned_compl := hCompl _ hwf1.vtAssigned_compl
    synthVt_compl := hCompl _ hwf1.synthVt_compl
    builtinVt_compl := hCompl _ hwf1.builtinVt_compl
  }⟩

theorem internBuiltinSizedVTable?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (traitId : Nat) (rSelf : ResolvedTy)
    (selfDestructRef? : Option ResolvedTraitRef) (st st' : MonoState) (vtName : VTableName)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hSdCyc : ∀ d, selfDestructRef? = some d → TraitRefAllTy (fun r => r.isCycleStub = false) d)
    (hSdNorm : ∀ d, selfDestructRef? = some d → TraitRefDynKeysNorm d)
    (h : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st = .ok (vtName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' ∧
    (vtName ∈ pending ∨ ∃ vt, st'.vtables.get vtName = some vt) := by
  have hraw := internBuiltinSizedVTable?_rawSub T bundle traitId rSelf selfDestructRef? st st' vtName h
  have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
  unfold internBuiltinSizedVTable? at h
  dsimp only at h
  split at h
  · rename_i _ nm hfind
    have h' := except_pure_ok_eq h
    cases h'
    exact ⟨MonoState.Sub.refl st, hwf, hwf.builtinVt_compl _ (List.mem_of_find?_eq_some hfind)⟩
  · rename_i hfind
    try dsimp only at h
    cases hlay : rSelf.pointee.layout
    all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    rw [hlay] at h; dsimp only at h
    cases hcell : rSelf.pointee.unsafe_cells
    all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    rw [hcell] at h; dsimp only at h
    obtain ⟨td, _, h⟩ := except_bind_ok h
    let key := (traitId, rSelf.pointee, selfDestructRef?)
    let vtN : VTableName := ⟨mkName st.nextVTableId⟩
    let curSt : MonoState := { st with
      builtinSizedVTables := (key, vtN) :: st.builtinSizedVTables
      nextVTableId := st.nextVTableId + 1 }
    have hnotMem : key ∉ st.builtinSizedVTables.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨pk, pnm⟩, hpm, hpk⟩
      dsimp only at hpk
      have hnone := List.find?_eq_none.mp hfind (pk, pnm) hpm
      dsimp only at hnone; rw [hpk] at hnone
      dsimp only [key] at hnone
      cases hsd : selfDestructRef? with
      | none => simp [hsd] at hnone
      | some d => simp [hsd, resolvedTraitRef_beqExact_self] at hnone
    have hnotBeq : ∀ p ∈ st.builtinSizedVTables,
        (key.1 == p.1.1 && key.2.1 == p.1.2.1 && optTrBeqExact key.2.2 p.1.2.2) = false := by
      intro p hp
      have hnone := List.find?_eq_none.mp hfind p hp
      cases h1 : (key.1 == p.1.1)
      · rfl
      · cases h2 : (key.2.1 == p.1.2.1)
        · rfl
        · cases h3 : optTrBeqExact key.2.2 p.1.2.2
          · rfl
          · exfalso
            have h1' : (p.1.1 == traitId) = true := BEq.symm h1
            have h2' : (p.1.2.1 == rSelf.pointee) = true := BEq.symm h2
            have h3' : optTrBeqExact p.1.2.2 selfDestructRef? = true := optTrBeqExact_symm h3
            dsimp only [optTrBeqExact] at h3'
            simp only [h1', h2', Bool.true_and] at hnone
            exact hnone h3'
    have hwfCur : MonoState.WfPending T bundle (vtN :: pending) curSt :=
      { hwf with
        vtAssigned_ids := fun p hp =>
          let ⟨n, hn, hvn⟩ := hwf.vtAssigned_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
        synthVt_ids := fun p hp =>
          let ⟨n, hn, hvn⟩ := hwf.synthVt_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
        builtinVt_nodup := List.nodup_cons.mpr ⟨hnotMem, hwf.builtinVt_nodup⟩
        builtinVt_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, hwf.builtinVt_beq_pw⟩
        builtinVt_ids := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨st.nextVTableId, Nat.lt_succ_self _, rfl⟩
          · let ⟨n, hn, hvn⟩ := hwf.builtinVt_ids p hp; exact ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
        vtables_ids := fun vn vt hv =>
          let ⟨n, hn, hvn⟩ := hwf.vtables_ids vn vt hv; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
        pending_ids := fun vn hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨st.nextVTableId, Nat.lt_succ_self _, rfl⟩
          · let ⟨n, hn, hvn⟩ := hwf.pending_ids vn hmem; exact ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
        vtAssigned_compl := fun p hp => by
          rcases hwf.vtAssigned_compl p hp with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
        synthVt_compl := fun p hp => by
          rcases hwf.synthVt_compl p hp with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
        builtinVt_compl := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inl (List.mem_cons_self ..)
          · rcases hwf.builtinVt_compl p hp with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2 }
    obtain ⟨loopRes, hforIn, hret⟩ := except_bind_ok h
    have hret' := except_pure_ok_eq hret
    cases hret'
    have hfitLoop : MonoIdsFit loopRes.1 := ⟨hfit.fn_lt, hfit.vt_lt, hfit.prom_lt⟩
    have hloop : MonoState.Sub curSt loopRes.1 ∧ MonoState.WfPending T bundle (vtN :: pending) loopRes.1 := by
      refine list_forIn_except_inv_fit
        (td.vtableMethodSlots.getD (List.range td.methods.length))
        (curSt, SpecMap.empty) loopRes _
        (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
        (fun b => MonoState.RawSub.refl b.1)
        (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun b => MonoIdsFit b.1)
        (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
        (fun b => MonoState.Sub curSt b.1 ∧ MonoState.WfPending T bundle (vtN :: pending) b.1)
        ⟨MonoState.Sub.refl curSt, hwfCur⟩
        (fun slotIdx _ b step hstep => by
          try dsimp only at hstep
          cases hif : (td.dropSlot? == some slotIdx)
          · simp only [hif, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨_, hth, _⟩ := except_bind_ok hstep
            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
          · simp only [hif, ↓reduceIte] at hstep
            cases hsd : selfDestructRef?
            · rw [hsd] at hstep
              obtain ⟨_, hth, _⟩ := except_bind_ok hstep
              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
            · rw [hsd] at hstep; try dsimp only at hstep
              obtain ⟨⟨fnName, nxtSt⟩, hd, hs⟩ := except_bind_ok hstep
              have hs' := except_pure_ok_eq hs; cases hs'
              exact internDropShimForDestruct?_rawSub T bundle traitId rSelf _ b.1 nxtSt fnName hd)
        (fun slotIdx _ b ⟨hsubB, hwfB⟩ step hstep => by
          try dsimp only at hstep
          cases hif : (td.dropSlot? == some slotIdx)
          · simp only [hif, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨_, hth, _⟩ := except_bind_ok hstep
            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
          · simp only [hif, ↓reduceIte] at hstep
            cases hsd : selfDestructRef?
            · rw [hsd] at hstep
              obtain ⟨_, hth, _⟩ := except_bind_ok hstep
              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
            · rw [hsd] at hstep; try dsimp only at hstep
              obtain ⟨⟨fnName, nxtSt⟩, hd, hs⟩ := except_bind_ok hstep
              have hs' := except_pure_ok_eq hs; cases hs'
              intro hfitStep
              rcases internDropShimForDestruct?_sub_wf T bundle traitId rSelf _ b.1 nxtSt fnName hwfB hfitStep
                  hOracle (hSdCyc _ hsd) (hSdNorm _ hsd) hd
                with ⟨hsubNxt, hwfNxt⟩
              exact ⟨MonoState.Sub.trans hsubB hsubNxt, hwfNxt⟩)
        hfitLoop hforIn
    have hvtLt : st.nextVTableId < loopRes.1.nextVTableId :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hloop.1.toRawSub.nextVt_le
    rcases wfPending_insert_vt st loopRes.1 _ hfitLoop hwf hloop.2
        hloop.1.funs_ext hloop.1.vtables_ext hvtLt hraw with ⟨hSubF, hWfF⟩
    exact ⟨hSubF, hWfF, Or.inr ⟨_, specMap_get_insert_self ..⟩⟩

private theorem internVTable_superSlot_step_rawSub (T : Type) [Target T]
    (bundle : PolyBundle) (vt : PolyVTableDecl) (vtEnv : MonoEnv)
    (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (fuel' : Nat)
    (ss : PolyVTableSuperSlot) (b : MonoState × SpecMap TraitMethodName FnName)
    (step : ForInStep (MonoState × SpecMap TraitMethodName FnName))
    (hstep : (do
      let (superVtName, nxtSt) ← match ss.target with
        | .Global gid tArgs cArgs trArgs =>
          let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
          let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
          let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
          let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
          internVTable? T bundle gid subEnv b.1 fuel'
        | .TraitRef trId =>
          match ← resolveTraitRef? T bundle vtEnv trId with
          | .Impl sImplId sImplTys sImplConsts sImplTrs =>
            let sTimpl ← findTraitImpl? bundle sImplId
            let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
            match sTimpl.vtableGlobalId with
            | some sVtGid => internVTable? T bundle sVtGid sEnv b.1 fuel'
            | none => internSynthesizedVTable? T bundle sImplId sEnv b.1 fuel'
          | .Builtin sTid _ _ =>
            internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? b.1
          | other =>
            throw s!"supertrait slot {ss.slotIdx} of VTable `{vt.name}` resolved to {repr other}"
      let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId nxtSt
      pure (ForInStep.yield (nxtSt2, (b.2.insert ⟨mkName ss.slotIdx⟩ getterFn).2)) :
      Except String (ForInStep (MonoState × SpecMap TraitMethodName FnName))) = .ok step) :
    ∀ b', (step = .done b' ∨ step = .yield b') → MonoState.RawSub b.1 b'.1 := by
  intro b' hstepEq
  try dsimp only at hstep
  cases htgt : ss.target with
  | Global gid tArgs cArgs trArgs =>
    rw [htgt] at hstep; try dsimp only at hstep
    obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
    obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
    obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
    obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
    try dsimp only at hrest
    have hrest' := except_pure_ok_eq hrest
    rcases hstepEq with hEq | hEq <;> rw [hEq] at hrest' <;> cases hrest'
    exact MonoState.RawSub.trans
      (internVTable?_rawSub T bundle gid _ b.1 nxtSt superVtName fuel' hsubTgt)
      (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
  | TraitRef trId =>
    rw [htgt] at hstep; try dsimp only at hstep
    obtain ⟨tr, _, hstep⟩ := except_bind_ok hstep
    try dsimp only at hstep
    cases tr with
    | Impl sImplId sImplTys sImplConsts sImplTrs =>
      obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
      try dsimp only at hstep
      cases hvgi : sTimpl.vtableGlobalId with
      | some sVtGid =>
        rw [hvgi] at hstep
        obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
        try dsimp only at hrest
        have hrest' := except_pure_ok_eq hrest
        rcases hstepEq with hEq | hEq <;> rw [hEq] at hrest' <;> cases hrest'
        exact MonoState.RawSub.trans
          (internVTable?_rawSub T bundle sVtGid _ b.1 nxtSt superVtName fuel' hsubTgt)
          (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
      | none =>
        rw [hvgi] at hstep
        obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
        try dsimp only at hrest
        have hrest' := except_pure_ok_eq hrest
        rcases hstepEq with hEq | hEq <;> rw [hEq] at hrest' <;> cases hrest'
        exact MonoState.RawSub.trans
          (internSynthesizedVTable?_rawSub T bundle sImplId _ b.1 nxtSt superVtName fuel' hsubTgt)
          (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
    | Builtin sTid _ _ =>
      obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
      try dsimp only at hrest
      have hrest' := except_pure_ok_eq hrest
      rcases hstepEq with hEq | hEq <;> rw [hEq] at hrest' <;> cases hrest'
      exact MonoState.RawSub.trans
        (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? b.1 nxtSt superVtName hsubTgt)
        (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
    | _ =>
      obtain ⟨_, hth, _⟩ := except_bind_ok hstep
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth

private theorem internVTable_tail_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (globalId : Nat) (vtEnv : MonoEnv)
    (vt : PolyVTableDecl) (rSelf : ResolvedTy) (sz : Size) (al : Align)
    (cells : SpecList (Offset × Size)) (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName) (fuel' : Nat)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hfind : st.vtableAssigned.find? (fun p => p.1 == ({ globalId, env := vtEnv } : VTableMonoKey)) = none)
    (hraw : MonoState.RawSub st st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs vtEnv) (hEnvNorm : EnvDynKeysNorm vtEnv)
    (hSdCyc : ∀ d, selfDestructRef? = some d → TraitRefAllTy (fun r => r.isCycleStub = false) d)
    (hSdNorm : ∀ d, selfDestructRef? = some d → TraitRefDynKeysNorm d)
    (ihVt : ∀ {p : List VTableName} (gid : Nat) (env : MonoEnv) (s0 s1 : MonoState) (vn : VTableName),
      MonoState.WfPending T bundle p s0 → MonoIdsFit s1 →
      EnvNoCycleStubs env → EnvDynKeysNorm env →
      internVTable? T bundle gid env s0 fuel' = .ok (vn, s1) →
      MonoState.Sub s0 s1 ∧ MonoState.WfPending T bundle p s1 ∧ (vn ∈ p ∨ ∃ v, s1.vtables.get vn = some v))
    (ihSynth : ∀ {p : List VTableName} (iid : Nat) (env : MonoEnv) (s0 s1 : MonoState) (vn : VTableName),
      MonoState.WfPending T bundle p s0 → MonoIdsFit s1 →
      EnvNoCycleStubs env → EnvDynKeysNorm env →
      internSynthesizedVTable? T bundle iid env s0 fuel' = .ok (vn, s1) →
      MonoState.Sub s0 s1 ∧ MonoState.WfPending T bundle p s1 ∧ (vn ∈ p ∨ ∃ v, s1.vtables.get vn = some v))
    (h : (do
      let key : VTableMonoKey := { globalId, env := vtEnv }
      let vtN : VTableName := ⟨mkName st.nextVTableId⟩
      let mut curSt : MonoState := {
        st with
          vtableAssigned := (key, vtN) :: st.vtableAssigned
          nextVTableId := st.nextVTableId + 1
      }
      let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
      for (slotIdx, mFun) in vt.methods do
        let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
        curSt := nxtSt
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      for ss in vt.superSlots do
        let (superVtName, nxtSt) ← match ss.target with
          | .Global gid tArgs cArgs trArgs =>
            let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
            let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
            let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
            let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
            internVTable? T bundle gid subEnv curSt fuel'
          | .TraitRef trId =>
            match ← resolveTraitRef? T bundle vtEnv trId with
            | .Impl sImplId sImplTys sImplConsts sImplTrs =>
              let sTimpl ← findTraitImpl? bundle sImplId
              let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
              match sTimpl.vtableGlobalId with
              | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
              | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
            | .Builtin sTid _ _ =>
              internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
            | other =>
              throw s!"supertrait slot {ss.slotIdx} of VTable `{vt.name}` resolved to {repr other}"
        curSt := nxtSt
        let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId curSt
        curSt := nxtSt2
        methodsMap := (methodsMap.insert ⟨mkName ss.slotIdx⟩ getterFn).2
      let vtable : VTable := {
        trait_name := ⟨mkName vt.traitId⟩
        size := sz
        align := al
        cells
        methods := methodsMap
      }
      return (vtN, { curSt with vtables := (curSt.vtables.insert vtN vtable).2 }) : Except String (VTableName × MonoState)) = .ok (vtName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' ∧
    (vtName ∈ pending ∨ ∃ vt, st'.vtables.get vtName = some vt) := by
  dsimp only at h
  let key : VTableMonoKey := { globalId, env := vtEnv }
  let vtN : VTableName := ⟨mkName st.nextVTableId⟩
  let curSt : MonoState := { st with
    vtableAssigned := (key, vtN) :: st.vtableAssigned
    nextVTableId := st.nextVTableId + 1 }
  have hnotMem : key ∉ st.vtableAssigned.map Prod.fst := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨⟨pk, pnm⟩, hpm, hpk⟩
    dsimp only at hpk
    have hnone := List.find?_eq_none.mp hfind (pk, pnm) hpm
    dsimp only at hnone; rw [hpk] at hnone
    exact absurd (beq_self_eq_true key) hnone
  have hnotBeq : ∀ p ∈ st.vtableAssigned, (key == p.1) = false := by
    intro p hp
    cases hbeq : (key == p.1) with
    | false => rfl
    | true => exact absurd (BEq.symm hbeq) (List.find?_eq_none.mp hfind p hp)
  have hwfCur : MonoState.WfPending T bundle (vtN :: pending) curSt :=
    { hwf with
      vtAssigned_nodup := List.nodup_cons.mpr ⟨hnotMem, hwf.vtAssigned_nodup⟩
      vtAssigned_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, hwf.vtAssigned_beq_pw⟩
      vtAssigned_ids := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨st.nextVTableId, Nat.lt_succ_self _, rfl⟩
        · let ⟨n, hn, hvn⟩ := hwf.vtAssigned_ids p hp; exact ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
      synthVt_ids := fun p hp =>
        let ⟨n, hn, hvn⟩ := hwf.synthVt_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
      builtinVt_ids := fun p hp =>
        let ⟨n, hn, hvn⟩ := hwf.builtinVt_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
      vtables_ids := fun vn vt0 hv =>
        let ⟨n, hn, hvn⟩ := hwf.vtables_ids vn vt0 hv; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
      pending_ids := fun vn hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨st.nextVTableId, Nat.lt_succ_self _, rfl⟩
        · let ⟨n, hn, hvn⟩ := hwf.pending_ids vn hmem; exact ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
      vtAssigned_compl := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl (List.mem_cons_self ..)
        · rcases hwf.vtAssigned_compl p hp with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      synthVt_compl := fun p hp => by
        rcases hwf.synthVt_compl p hp with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2
      builtinVt_compl := fun p hp => by
        rcases hwf.builtinVt_compl p hp with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2 }
  obtain ⟨loop1Res, hfor1, h⟩ := except_bind_ok h
  try dsimp only at h
  obtain ⟨loop2Res, hfor2, hret⟩ := except_bind_ok h
  try dsimp only at hret
  have hret' := except_pure_ok_eq hret
  cases hret'
  have hfit2 : MonoIdsFit loop2Res.1 := ⟨hfit.fn_lt, hfit.vt_lt, hfit.prom_lt⟩
  have hraw12 : MonoState.RawSub loop1Res.1 loop2Res.1 :=
    list_forIn_except_rel vt.superSlots loop1Res loop2Res _
      (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
      (fun b => MonoState.RawSub.refl b.1)
      (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun ss _ b step hstep => by
        cases step with
        | done b' => exact internVTable_superSlot_step_rawSub T bundle vt vtEnv rSelf selfDestructRef? fuel' ss b _ hstep b' (Or.inl rfl)
        | yield b' => exact internVTable_superSlot_step_rawSub T bundle vt vtEnv rSelf selfDestructRef? fuel' ss b _ hstep b' (Or.inr rfl))
      hfor2
  have hfit1 : MonoIdsFit loop1Res.1 := MonoIdsFit.of_rawSub hraw12 hfit2
  have hloop1 : MonoState.Sub curSt loop1Res.1 ∧ MonoState.WfPending T bundle (vtN :: pending) loop1Res.1 := by
    refine list_forIn_except_inv_fit vt.methods (curSt, SpecMap.empty) loop1Res _
      (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
      (fun b => MonoState.RawSub.refl b.1)
      (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun b => MonoIdsFit b.1)
      (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
      (fun b => MonoState.Sub curSt b.1 ∧ MonoState.WfPending T bundle (vtN :: pending) b.1)
      ⟨MonoState.Sub.refl curSt, hwfCur⟩
      (fun _ _ b step hstep => by
        try dsimp only at hstep
        obtain ⟨⟨fnName, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
        have hs' := except_pure_ok_eq hs; cases hs'
        exact resolveCallee?_rawSub T bundle vtEnv _ b.1 nxtSt fnName hc)
      (fun _ _ b ⟨hsubB, hwfB⟩ step hstep => by
        try dsimp only at hstep
        obtain ⟨⟨fnName, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
        have hs' := except_pure_ok_eq hs; cases hs'
        intro hfitStep
        rcases resolveCallee?_sub_wf T bundle vtEnv _ b.1 nxtSt fnName hwfB hfitStep hOracle hEnvCyc hEnvNorm hc
          with ⟨hsubNxt, hwfNxt⟩
        exact ⟨MonoState.Sub.trans hsubB hsubNxt, hwfNxt⟩)
      hfit1 hfor1
  have hloop2 : MonoState.Sub loop1Res.1 loop2Res.1 ∧ MonoState.WfPending T bundle (vtN :: pending) loop2Res.1 := by
    refine list_forIn_except_inv_fit vt.superSlots loop1Res loop2Res _
      (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
      (fun b => MonoState.RawSub.refl b.1)
      (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun b => MonoIdsFit b.1)
      (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
      (fun b => MonoState.Sub loop1Res.1 b.1 ∧ MonoState.WfPending T bundle (vtN :: pending) b.1)
      ⟨MonoState.Sub.refl loop1Res.1, hloop1.2⟩
      (fun ss _ b step hstep => by
        cases step with
        | done b' => exact internVTable_superSlot_step_rawSub T bundle vt vtEnv rSelf selfDestructRef? fuel' ss b _ hstep b' (Or.inl rfl)
        | yield b' => exact internVTable_superSlot_step_rawSub T bundle vt vtEnv rSelf selfDestructRef? fuel' ss b _ hstep b' (Or.inr rfl))
      (fun ss _ b ⟨hsubB, hwfB⟩ step hstep => by
        cases htgt : ss.target with
        | Global gid tArgs cArgs trArgs =>
          rw [htgt] at hstep; try dsimp only at hstep
          obtain ⟨sTys, hsTys, hstep⟩ := except_bind_ok hstep
          obtain ⟨sConsts, _, hstep⟩ := except_bind_ok hstep
          obtain ⟨⟨sTrs, sTrParents⟩, hsTrs, hstep⟩ := except_bind_ok hstep
          obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
          try dsimp only at hrest
          have hrest' := except_pure_ok_eq hrest; cases hrest'
          intro hfitStep
          have hfitNxt : MonoIdsFit nxtSt :=
            MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt) hfitStep
          have ⟨hSubCyc, hSubNorm⟩ :=
            env_noCycle_norm_of_withParents T bundle hOracle vtEnv hEnvCyc hEnvNorm sConsts hsTys hsTrs
          rcases ihVt gid _ b.1 nxtSt superVtName hwfB hfitNxt hSubCyc hSubNorm hsubTgt
            with ⟨h1, h2, _⟩
          rcases internSuperVTableGetter?_sub_wf superVtName ss.superTraitId nxtSt h2 hfitStep
            with ⟨hsubGet, hwfGet⟩
          exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
        | TraitRef trId =>
          rw [htgt] at hstep; try dsimp only at hstep
          obtain ⟨tr, htr, hstep⟩ := except_bind_ok hstep
          have htrCyc := resolveTraitRef?_noCycleStubs T bundle hOracle vtEnv hEnvCyc trId 64 tr htr
          have htrNorm := resolveTraitRef?_dynKeysNorm T bundle vtEnv hEnvNorm trId 64 tr htr
          try dsimp only at hstep
          cases tr with
          | Impl sImplId sImplTys sImplConsts sImplTrs =>
            simp only [TraitRefAllTy, TraitRefDynKeysNorm] at htrCyc htrNorm
            obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
            try dsimp only at hstep
            cases hvgi : sTimpl.vtableGlobalId with
            | some sVtGid =>
              rw [hvgi] at hstep
              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
              try dsimp only at hrest
              have hrest' := except_pure_ok_eq hrest; cases hrest'
              intro hfitStep
              have hfitNxt : MonoIdsFit nxtSt :=
                MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt) hfitStep
              rcases ihVt sVtGid _ b.1 nxtSt superVtName hwfB hfitNxt
                  (EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => by cases h))
                  (EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => by cases h)) hsubTgt
                with ⟨h1, h2, _⟩
              rcases internSuperVTableGetter?_sub_wf superVtName ss.superTraitId nxtSt h2 hfitStep
                with ⟨hsubGet, hwfGet⟩
              exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
            | none =>
              rw [hvgi] at hstep
              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
              try dsimp only at hrest
              have hrest' := except_pure_ok_eq hrest; cases hrest'
              intro hfitStep
              have hfitNxt : MonoIdsFit nxtSt :=
                MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt) hfitStep
              rcases ihSynth sImplId _ b.1 nxtSt superVtName hwfB hfitNxt
                  (EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => by cases h))
                  (EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => by cases h)) hsubTgt
                with ⟨h1, h2, _⟩
              rcases internSuperVTableGetter?_sub_wf superVtName ss.superTraitId nxtSt h2 hfitStep
                with ⟨hsubGet, hwfGet⟩
              exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
          | Builtin sTid _ _ =>
            obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
            try dsimp only at hrest
            have hrest' := except_pure_ok_eq hrest; cases hrest'
            intro hfitStep
            have hfitNxt : MonoIdsFit nxtSt :=
              MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt) hfitStep
            rcases internBuiltinSizedVTable?_sub_wf T bundle sTid rSelf selfDestructRef? b.1 nxtSt superVtName
                hwfB hfitNxt hOracle hSdCyc hSdNorm hsubTgt
              with ⟨h1, h2, _⟩
            rcases internSuperVTableGetter?_sub_wf superVtName ss.superTraitId nxtSt h2 hfitStep
              with ⟨hsubGet, hwfGet⟩
            exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
          | _ =>
            obtain ⟨_, hth, _⟩ := except_bind_ok hstep
            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth)
      hfit2 hfor2
  have hsubCur : MonoState.Sub curSt loop2Res.1 := MonoState.Sub.trans hloop1.1 hloop2.1
  have hvtLt : st.nextVTableId < loop2Res.1.nextVTableId :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsubCur.toRawSub.nextVt_le
  rcases wfPending_insert_vt st loop2Res.1 _ hfit2 hwf hloop2.2
      hsubCur.funs_ext hsubCur.vtables_ext hvtLt hraw with ⟨hSubF, hWfF⟩
  exact ⟨hSubF, hWfF, Or.inr ⟨_, specMap_get_insert_self ..⟩⟩

mutual
  theorem internVTable?_sub_wf {pending : List VTableName} (T : Type) [Target T]
      (bundle : PolyBundle) (globalId : Nat) (vtEnv : MonoEnv)
      (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs vtEnv) (hEnvNorm : EnvDynKeysNorm vtEnv)
      (h : internVTable? T bundle globalId vtEnv st fuel = .ok (vtName, st')) :
      MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' ∧
      (vtName ∈ pending ∨ ∃ vt, st'.vtables.get vtName = some vt) := by
    cases fuel with
    | zero =>
      unfold internVTable? at h
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      cases h
    | succ fuel' =>
      have hraw := internVTable?_rawSub T bundle globalId vtEnv st st' vtName (fuel' + 1) h
      have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
      unfold internVTable? at h
      dsimp only at h
      cases hfind : st.vtableAssigned.find? (fun p => p.1 == { globalId, env := vtEnv })
      · rw [hfind] at h; try dsimp only at h
        obtain ⟨vt, _, h⟩ := except_bind_ok h
        obtain ⟨rSelf, _, h⟩ := except_bind_ok h
        try dsimp only at h
        cases hlay : rSelf.pointee.layout
        all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
        rw [hlay] at h; try dsimp only at h
        cases hcell : rSelf.pointee.unsafe_cells
        all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
        rw [hcell] at h; try dsimp only at h
        cases htimpl : bundle.traitImpls.find? (fun ti =>
          ti.vtableGlobalId == some globalId && ti.numTypeVars == vt.numTypeVars &&
          ti.numConstVars == vt.numConstVars && ti.numTraitClauses == vt.numTraitClauses) <;>
          (rw [htimpl] at h; try dsimp only at h)
        rotate_left 1
        rename_i timpl
        obtain ⟨td, _, h⟩ := except_bind_ok h
        try dsimp only at h
        cases hsd : td.selfDestructClauseIdx? <;> (rw [hsd] at h; try dsimp only at h)
        rotate_left 1
        rename_i dIdx
        cases himp : timpl.impliedTraitRefs[dIdx]? <;> (rw [himp] at h; try dsimp only at h)
        rotate_left 1
        obtain ⟨_, _, h⟩ := except_bind_ok h
        all_goals (
          obtain ⟨selfDestructRef?, hsdPure, h⟩ := except_bind_ok h
          have hSdCyc : ∀ d, selfDestructRef? = some d → TraitRefAllTy (fun r => r.isCycleStub = false) d := by
            intro d hd
            first
            | (have hnone := except_pure_ok_eq (hsdPure : (pure none : Except String _) = .ok selfDestructRef?)
               rw [← hnone] at hd; cases hd)
            | (have hsome := except_pure_ok_eq hsdPure
               rw [← hsome] at hd; cases hd
               exact resolveTraitRef?_noCycleStubs T bundle hOracle vtEnv hEnvCyc _ 64 _ ‹_›)
          have hSdNorm : ∀ d, selfDestructRef? = some d → TraitRefDynKeysNorm d := by
            intro d hd
            first
            | (have hnone := except_pure_ok_eq (hsdPure : (pure none : Except String _) = .ok selfDestructRef?)
               rw [← hnone] at hd; cases hd)
            | (have hsome := except_pure_ok_eq hsdPure
               rw [← hsome] at hd; cases hd
               exact resolveTraitRef?_dynKeysNorm T bundle vtEnv hEnvNorm _ 64 _ ‹_›)
          exact internVTable_tail_sub_wf T bundle globalId vtEnv _ rSelf _ _ _
            selfDestructRef? st st' vtName fuel' hwf hfit hfind hraw hOracle hEnvCyc hEnvNorm hSdCyc hSdNorm
            (fun gid env s0 s1 vn h1 h2 hc hn h3 => internVTable?_sub_wf T bundle gid env s0 s1 vn fuel' h1 h2 hOracle hc hn h3)
            (fun iid env s0 s1 vn h1 h2 hc hn h3 => internSynthesizedVTable?_sub_wf T bundle iid env s0 s1 vn fuel' h1 h2 hOracle hc hn h3)
            h)
      · rw [hfind] at h
        have h' := except_pure_ok_eq h
        cases h'
        exact ⟨MonoState.Sub.refl st, hwf, hwf.vtAssigned_compl _ (List.mem_of_find?_eq_some hfind)⟩

  theorem internSynthesizedVTable?_sub_wf {pending : List VTableName} (T : Type) [Target T]
      (bundle : PolyBundle) (implId : Nat) (vtEnv : MonoEnv)
      (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs vtEnv) (hEnvNorm : EnvDynKeysNorm vtEnv)
      (h : internSynthesizedVTable? T bundle implId vtEnv st fuel = .ok (vtName, st')) :
      MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' ∧
      (vtName ∈ pending ∨ ∃ vt, st'.vtables.get vtName = some vt) := by
    cases fuel with
    | zero =>
      unfold internSynthesizedVTable? at h
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      cases h
    | succ fuel' =>
      have hraw := internSynthesizedVTable?_rawSub T bundle implId vtEnv st st' vtName (fuel' + 1) h
      have hfitSt : MonoIdsFit st := MonoIdsFit.of_rawSub hraw hfit
      unfold internSynthesizedVTable? at h
      dsimp only at h
      cases hfind : st.synthVTables.find? (fun p => p.1 == (implId, vtEnv))
      · rw [hfind] at h; try dsimp only at h
        obtain ⟨timpl, _, h⟩ := except_bind_ok h
        obtain ⟨td, _, h⟩ := except_bind_ok h
        try dsimp only at h
        cases hsp : timpl.implTypeArgs[0]?
        · rw [hsp] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · rw [hsp] at h; try dsimp only at h
          obtain ⟨rSelf, _, h⟩ := except_bind_ok h
          try dsimp only at h
          cases hlay : rSelf.pointee.layout
          all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
          rw [hlay] at h; try dsimp only at h
          cases hcell : rSelf.pointee.unsafe_cells
          all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
          rw [hcell] at h; try dsimp only at h
          cases hsd : td.selfDestructClauseIdx? <;> (rw [hsd] at h; try dsimp only at h)
          rotate_left 1
          rename_i dIdx
          cases himp : timpl.impliedTraitRefs[dIdx]? <;> (rw [himp] at h; try dsimp only at h)
          · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
          obtain ⟨_, _, h⟩ := except_bind_ok h
          all_goals (
          obtain ⟨selfDestructRef?, hsdPure, h⟩ := except_bind_ok h
          have hSdCyc : ∀ d, selfDestructRef? = some d → TraitRefAllTy (fun r => r.isCycleStub = false) d := by
            intro d hd
            first
            | (have hnone := except_pure_ok_eq (hsdPure : (pure none : Except String _) = .ok selfDestructRef?)
               rw [← hnone] at hd; cases hd)
            | (have hsome := except_pure_ok_eq hsdPure
               rw [← hsome] at hd; cases hd
               exact resolveTraitRef?_noCycleStubs T bundle hOracle vtEnv hEnvCyc _ 64 _ ‹_›)
          have hSdNorm : ∀ d, selfDestructRef? = some d → TraitRefDynKeysNorm d := by
            intro d hd
            first
            | (have hnone := except_pure_ok_eq (hsdPure : (pure none : Except String _) = .ok selfDestructRef?)
               rw [← hnone] at hd; cases hd)
            | (have hsome := except_pure_ok_eq hsdPure
               rw [← hsome] at hd; cases hd
               exact resolveTraitRef?_dynKeysNorm T bundle vtEnv hEnvNorm _ 64 _ ‹_›)
          try dsimp only at h
          let key := (implId, vtEnv)
          let vtN : VTableName := ⟨mkName st.nextVTableId⟩
          let curSt : MonoState := { st with
            synthVTables := (key, vtN) :: st.synthVTables
            nextVTableId := st.nextVTableId + 1 }
          have hnotMem : key ∉ st.synthVTables.map Prod.fst := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨⟨pk, pnm⟩, hpm, hpk⟩
            dsimp only at hpk
            have hnone := List.find?_eq_none.mp hfind (pk, pnm) hpm
            dsimp only at hnone; rw [hpk] at hnone
            exact absurd (beq_self_eq_true key) hnone
          have hnotBeq : ∀ p ∈ st.synthVTables, (key == p.1) = false := by
            intro p hp
            cases hbeq : (key == p.1) with
            | false => rfl
            | true =>
              rcases p with ⟨⟨pi, pe⟩, pnm⟩
              have hbeq' : (implId == pi && vtEnv == pe) = true := hbeq
              simp only [Bool.and_eq_true] at hbeq'
              have hsym : ((pi, pe) == (implId, vtEnv)) = true := by
                change (pi == implId && pe == vtEnv) = true
                simp [BEq.symm hbeq'.1, BEq.symm hbeq'.2]
              exact absurd hsym (List.find?_eq_none.mp hfind ((pi, pe), pnm) hp)
          have hwfCur : MonoState.WfPending T bundle (vtN :: pending) curSt :=
            { hwf with
              vtAssigned_ids := fun p hp =>
                let ⟨n, hn, hvn⟩ := hwf.vtAssigned_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
              synthVt_nodup := List.nodup_cons.mpr ⟨hnotMem, hwf.synthVt_nodup⟩
              synthVt_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, hwf.synthVt_beq_pw⟩
              synthVt_ids := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨st.nextVTableId, Nat.lt_succ_self _, rfl⟩
                · let ⟨n, hn, hvn⟩ := hwf.synthVt_ids p hp; exact ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
              builtinVt_ids := fun p hp =>
                let ⟨n, hn, hvn⟩ := hwf.builtinVt_ids p hp; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
              vtables_ids := fun vn vt0 hv =>
                let ⟨n, hn, hvn⟩ := hwf.vtables_ids vn vt0 hv; ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
              pending_ids := fun vn hmem => by
                rcases List.mem_cons.mp hmem with rfl | hmem
                · exact ⟨st.nextVTableId, Nat.lt_succ_self _, rfl⟩
                · let ⟨n, hn, hvn⟩ := hwf.pending_ids vn hmem; exact ⟨n, Nat.lt_succ_of_lt hn, hvn⟩
              vtAssigned_compl := fun p hp => by
                rcases hwf.vtAssigned_compl p hp with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem _ h1)
                · exact Or.inr h2
              synthVt_compl := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp
                · exact Or.inl (List.mem_cons_self ..)
                · rcases hwf.synthVt_compl p hp with h1 | h2
                  · exact Or.inl (List.mem_cons_of_mem _ h1)
                  · exact Or.inr h2
              builtinVt_compl := fun p hp => by
                rcases hwf.builtinVt_compl p hp with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem _ h1)
                · exact Or.inr h2 }
          obtain ⟨loopRes, hforIn, hret⟩ := except_bind_ok h
          try dsimp only at hret
          have hret' := except_pure_ok_eq hret
          cases hret'
          have hfitLoop : MonoIdsFit loopRes.1 := ⟨hfit.fn_lt, hfit.vt_lt, hfit.prom_lt⟩
          have hloop : MonoState.Sub curSt loopRes.1 ∧ MonoState.WfPending T bundle (vtN :: pending) loopRes.1 := by
            refine list_forIn_except_inv_fit
              (td.vtableMethodSlots.getD (List.range td.methods.length))
              (curSt, SpecMap.empty) loopRes _
              (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
              (fun b => MonoState.RawSub.refl b.1)
              (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
              (fun b => MonoIdsFit b.1)
              (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
              (fun b => MonoState.Sub curSt b.1 ∧ MonoState.WfPending T bundle (vtN :: pending) b.1)
              ⟨MonoState.Sub.refl curSt, hwfCur⟩
              (fun slotIdx _ b step hstep => by
                try dsimp only at hstep
                cases hvm : td.vtableMethodMap.find? (fun p => p.2 == slotIdx)
                · rw [hvm] at hstep; try dsimp only at hstep
                  cases hnone : td.vtableMethodSlots.isNone
                  · simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hstep
                    cases hdrop : (td.dropSlot? == some slotIdx)
                    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hstep
                      cases hsup : td.superTraitSlots.find? (fun p => p.1 == slotIdx)
                      · rw [hsup] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                      · rw [hsup] at hstep; try dsimp only at hstep
                        rename_i supSlot
                        cases himp : timpl.impliedTraitRefs[supSlot.2.1]?
                        · rw [himp] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                        · rw [himp] at hstep; try dsimp only at hstep
                          obtain ⟨tr, _, hstep⟩ := except_bind_ok hstep
                          try dsimp only at hstep
                          cases tr with
                          | Impl sImplId sImplTys sImplConsts sImplTrs =>
                            obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
                            try dsimp only at hstep
                            cases hvgi : sTimpl.vtableGlobalId with
                            | some sVtGid =>
                              rw [hvgi] at hstep
                              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                              try dsimp only at hrest
                              obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                              have hfn' := except_pure_ok_eq hfn; cases hfn'
                              have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                              exact MonoState.RawSub.trans
                                (internVTable?_rawSub T bundle sVtGid _ b.1 nxtSt superVtName fuel' hsubTgt)
                                (internSuperVTableGetter?_rawSub superVtName _ nxtSt)
                            | none =>
                              rw [hvgi] at hstep
                              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                              try dsimp only at hrest
                              obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                              have hfn' := except_pure_ok_eq hfn; cases hfn'
                              have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                              exact MonoState.RawSub.trans
                                (internSynthesizedVTable?_rawSub T bundle sImplId _ b.1 nxtSt superVtName fuel' hsubTgt)
                                (internSuperVTableGetter?_rawSub superVtName _ nxtSt)
                          | Builtin sTid _ _ =>
                            obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                            try dsimp only at hrest
                            obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                            have hfn' := except_pure_ok_eq hfn; cases hfn'
                            have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                            exact MonoState.RawSub.trans
                              (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? b.1 nxtSt superVtName hsubTgt)
                              (internSuperVTableGetter?_rawSub superVtName _ nxtSt)
                          | _ =>
                            obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
                    · simp only [hdrop, ↓reduceIte] at hstep
                      cases hsd : selfDestructRef?
                      · rw [hsd] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                      · rw [hsd] at hstep; try dsimp only at hstep
                        obtain ⟨⟨nm, nxtSt⟩, hd, hs⟩ := except_bind_ok hstep
                        have hs' := except_pure_ok_eq hs; cases hs'
                        exact internDropShimForDestruct?_rawSub T bundle td.id rSelf _ b.1 nxtSt nm hd
                  · simp only [hnone, ↓reduceIte] at hstep
                    cases hm : timpl.methods.find? (fun p => p.1 == slotIdx)
                    · rw [hm] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                    · rw [hm] at hstep; try dsimp only at hstep
                      obtain ⟨⟨nm, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
                      have hs' := except_pure_ok_eq hs; cases hs'
                      exact internVTableMethodShim?_rawSub T bundle td slotIdx vtEnv _ b.1 nxtSt nm hc
                · rw [hvm] at hstep; try dsimp only at hstep
                  cases hm : timpl.methods.find? (fun p => p.1 == _)
                  · rw [hm] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                  · rw [hm] at hstep; try dsimp only at hstep
                    obtain ⟨⟨nm, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
                    have hs' := except_pure_ok_eq hs; cases hs'
                    exact internVTableMethodShim?_rawSub T bundle td _ vtEnv _ b.1 nxtSt nm hc)
              (fun slotIdx _ b ⟨hsubB, hwfB⟩ step hstep => by
                try dsimp only at hstep
                cases hvm : td.vtableMethodMap.find? (fun p => p.2 == slotIdx)
                · rw [hvm] at hstep; try dsimp only at hstep
                  cases hnone : td.vtableMethodSlots.isNone
                  · simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hstep
                    cases hdrop : (td.dropSlot? == some slotIdx)
                    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hstep
                      cases hsup : td.superTraitSlots.find? (fun p => p.1 == slotIdx)
                      · rw [hsup] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                      · rw [hsup] at hstep; try dsimp only at hstep
                        rename_i supSlot
                        cases himp : timpl.impliedTraitRefs[supSlot.2.1]?
                        · rw [himp] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                        · rw [himp] at hstep; try dsimp only at hstep
                          obtain ⟨tr, htr, hstep⟩ := except_bind_ok hstep
                          have htrCyc := resolveTraitRef?_noCycleStubs T bundle hOracle vtEnv hEnvCyc _ 64 tr htr
                          have htrNorm := resolveTraitRef?_dynKeysNorm T bundle vtEnv hEnvNorm _ 64 tr htr
                          try dsimp only at hstep
                          cases tr with
                          | Impl sImplId sImplTys sImplConsts sImplTrs =>
                            simp only [TraitRefAllTy, TraitRefDynKeysNorm] at htrCyc htrNorm
                            obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
                            try dsimp only at hstep
                            cases hvgi : sTimpl.vtableGlobalId with
                            | some sVtGid =>
                              rw [hvgi] at hstep
                              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                              try dsimp only at hrest
                              obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                              have hfn' := except_pure_ok_eq hfn; cases hfn'
                              have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                              intro hfitStep
                              have hfitNxt : MonoIdsFit nxtSt :=
                                MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName _ nxtSt) hfitStep
                              rcases internVTable?_sub_wf T bundle sVtGid _ b.1 nxtSt superVtName fuel' hwfB hfitNxt
                                  hOracle
                                  (EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => by cases h))
                                  (EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => by cases h)) hsubTgt
                                with ⟨h1, h2, _⟩
                              rcases internSuperVTableGetter?_sub_wf superVtName _ nxtSt h2 hfitStep
                                with ⟨hsubGet, hwfGet⟩
                              exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
                            | none =>
                              rw [hvgi] at hstep
                              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                              try dsimp only at hrest
                              obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                              have hfn' := except_pure_ok_eq hfn; cases hfn'
                              have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                              intro hfitStep
                              have hfitNxt : MonoIdsFit nxtSt :=
                                MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName _ nxtSt) hfitStep
                              rcases internSynthesizedVTable?_sub_wf T bundle sImplId _ b.1 nxtSt superVtName fuel' hwfB hfitNxt
                                  hOracle
                                  (EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => by cases h))
                                  (EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => by cases h)) hsubTgt
                                with ⟨h1, h2, _⟩
                              rcases internSuperVTableGetter?_sub_wf superVtName _ nxtSt h2 hfitStep
                                with ⟨hsubGet, hwfGet⟩
                              exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
                          | Builtin sTid _ _ =>
                            obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                            try dsimp only at hrest
                            obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                            have hfn' := except_pure_ok_eq hfn; cases hfn'
                            have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                            intro hfitStep
                            have hfitNxt : MonoIdsFit nxtSt :=
                              MonoIdsFit.of_rawSub (internSuperVTableGetter?_rawSub superVtName _ nxtSt) hfitStep
                            rcases internBuiltinSizedVTable?_sub_wf T bundle sTid rSelf selfDestructRef? b.1 nxtSt superVtName
                                hwfB hfitNxt hOracle hSdCyc hSdNorm hsubTgt
                              with ⟨h1, h2, _⟩
                            rcases internSuperVTableGetter?_sub_wf superVtName _ nxtSt h2 hfitStep
                              with ⟨hsubGet, hwfGet⟩
                            exact ⟨MonoState.Sub.trans hsubB (MonoState.Sub.trans h1 hsubGet), hwfGet⟩
                          | _ =>
                            obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
                    · simp only [hdrop, ↓reduceIte] at hstep
                      cases hsd : selfDestructRef?
                      · rw [hsd] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                      · rw [hsd] at hstep; try dsimp only at hstep
                        obtain ⟨⟨nm, nxtSt⟩, hd, hs⟩ := except_bind_ok hstep
                        have hs' := except_pure_ok_eq hs; cases hs'
                        intro hfitStep
                        rcases internDropShimForDestruct?_sub_wf T bundle td.id rSelf _ b.1 nxtSt nm hwfB hfitStep
                            hOracle (hSdCyc _ hsd) (hSdNorm _ hsd) hd
                          with ⟨h1, h2⟩
                        exact ⟨MonoState.Sub.trans hsubB h1, h2⟩
                  · simp only [hnone, ↓reduceIte] at hstep
                    cases hm : timpl.methods.find? (fun p => p.1 == slotIdx)
                    · rw [hm] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                    · rw [hm] at hstep; try dsimp only at hstep
                      obtain ⟨⟨nm, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
                      have hs' := except_pure_ok_eq hs; cases hs'
                      intro hfitStep
                      rcases internVTableMethodShim?_sub_wf T bundle td slotIdx vtEnv _ b.1 nxtSt nm hwfB hfitStep
                          hOracle hEnvCyc hEnvNorm hc
                        with ⟨h1, h2⟩
                      exact ⟨MonoState.Sub.trans hsubB h1, h2⟩
                · rw [hvm] at hstep; try dsimp only at hstep
                  cases hm : timpl.methods.find? (fun p => p.1 == _)
                  · rw [hm] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                  · rw [hm] at hstep; try dsimp only at hstep
                    obtain ⟨⟨nm, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
                    have hs' := except_pure_ok_eq hs; cases hs'
                    intro hfitStep
                    rcases internVTableMethodShim?_sub_wf T bundle td _ vtEnv _ b.1 nxtSt nm hwfB hfitStep
                        hOracle hEnvCyc hEnvNorm hc
                      with ⟨h1, h2⟩
                    exact ⟨MonoState.Sub.trans hsubB h1, h2⟩)
              hfitLoop hforIn
          have hvtLt : st.nextVTableId < loopRes.1.nextVTableId :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hloop.1.toRawSub.nextVt_le
          rcases wfPending_insert_vt st loopRes.1 _ hfitLoop hwf hloop.2
              hloop.1.funs_ext hloop.1.vtables_ext hvtLt hraw with ⟨hSubF, hWfF⟩
          exact ⟨hSubF, hWfF, Or.inr ⟨_, specMap_get_insert_self ..⟩⟩)
      · rw [hfind] at h
        have h' := except_pure_ok_eq h
        cases h'
        exact ⟨MonoState.Sub.refl st, hwf, hwf.synthVt_compl _ (List.mem_of_find?_eq_some hfind)⟩
end

theorem lowerConst?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (c : PolyConst) (expectedTy : Ty)
    (st st' : MonoState) (ve : ValueExpr)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : lowerConst? T bundle env c expectedTy st = .ok (ve, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  cases c with
  | Bool _ | PtrNoProvenance _ =>
    unfold lowerConst? at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
  | TypeId _ | Unsupported _ =>
    unfold lowerConst? at h
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | Int _ _ =>
    unfold lowerConst? at h; dsimp only at h
    split at h <;> (simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩)
  | Var _ _ =>
    unfold lowerConst? at h; dsimp only at h
    split at h
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · split at h
      · split at h <;> (simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩)
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | SizeOf _ | AlignOf _ | OffsetOf _ _ _ =>
    unfold lowerConst? at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ⟨MonoState.Sub.refl st, hwf⟩
  | FnPtr _ _ _ _ | TraitFnPtr _ _ _ _ _ =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨⟨fnName, nxtSt⟩, hc, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact resolveCallee?_sub_wf T bundle env _ st nxtSt fnName hwf hfit hOracle hEnvCyc hEnvNorm hc
  | GlobalRef declId _ _ =>
    unfold lowerConst? at h; try dsimp only at h
    split at h
    · split at h
      · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · split at h
        · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · have h' := except_pure_ok_eq h; cases h'
          exact markGlobalUsed_sub_wf st declId hwf
    · split at h
      · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · have h' := except_pure_ok_eq h; cases h'
        exact markGlobalUsed_sub_wf st declId hwf
  | VTablePtr globalId _ tArgs cArgs trArgs =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨rTys, hrTys, h⟩ := except_bind_ok h
    obtain ⟨mConsts, _, h⟩ := except_bind_ok h
    obtain ⟨⟨rTrs, rTrParents⟩, hrTrs, h⟩ := except_bind_ok h
    obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have ⟨hVtCyc, hVtNorm⟩ :=
      env_noCycle_norm_of_withParents T bundle hOracle env hEnvCyc hEnvNorm mConsts hrTys hrTrs
    rcases internVTable?_sub_wf T bundle globalId _ st nxtSt vtName 32 hwf hfit hOracle hVtCyc hVtNorm hv with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  | TraitVTablePtr trId _ =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨resolvedRef, htr, h⟩ := except_bind_ok h
    have htrCyc := resolveTraitRef?_noCycleStubs T bundle hOracle env hEnvCyc trId 64 resolvedRef htr
    have htrNorm := resolveTraitRef?_dynKeysNorm T bundle env hEnvNorm trId 64 resolvedRef htr
    try dsimp only at h
    cases resolvedRef with
    | Impl implId implTys implConsts implTrs =>
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at htrCyc htrNorm
      obtain ⟨timpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      cases hvgi : timpl.vtableGlobalId with
      | some vtGid =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        rcases internVTable?_sub_wf T bundle vtGid _ st nxtSt vtName 32 hwf hfit hOracle
            (EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => by cases h))
            (EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => by cases h)) hv with ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩
      | none =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        rcases internSynthesizedVTable?_sub_wf T bundle implId _ st nxtSt vtName 32 hwf hfit hOracle
            (EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => by cases h))
            (EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => by cases h)) hv with ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩
    | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | TraitConst trId cid =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨resolvedRef, _, h⟩ := except_bind_ok h
    try dsimp only at h
    cases resolvedRef with
    | Impl implId implTys _ _ =>
      obtain ⟨timpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done)
      split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done)
      split at h
      · split at h
        · split at h <;> (simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩)
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · split at h
        · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · simp only [pure, Except.pure] at h; cases h
          exact markGlobalUsed_sub_wf st _ hwf
    | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

mutual
  theorem lowerPlaceCore?_sub_wf {pending : List VTableName} (T : Type) [Target T]
      (bundle : PolyBundle) (env : MonoEnv) (p : PolyPlaceExpr)
      (st st' : MonoState) (pe : PlaceExpr) (tree : PointeeOnlyTree)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (allowPointeeOnly : Bool := false)
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
      (h : lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals allowPointeeOnly localTrees = .ok (pe, tree, st')) :
      MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
    cases p with
    | Local id =>
      unfold lowerPlaceCore? at h; dsimp only at h
      split at h <;> (simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩)
    | Global declId _ _ =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      cases hgf : bundle.globals.find? (·.id == declId)
      · rw [hgf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · rw [hgf] at h; try dsimp only at h
        split at h
        · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · obtain ⟨gRes, _, h⟩ := except_bind_ok h
          try dsimp only at h
          cases hmk : gRes.ty.metaKind with
          | None =>
            rw [hmk] at h
            have h' := except_pure_ok_eq h; cases h'
            exact markGlobalUsed_sub_wf st declId hwf
          | _ =>
            rw [hmk] at h; try dsimp only at h
            split at h
            · obtain ⟨⟨metaVal, st1⟩, hc, h⟩ := except_bind_ok h
              have h' := except_pure_ok_eq h; cases h'
              have hfit1 : MonoIdsFit st1 := MonoIdsFit.of_rawSub (markGlobalUsed_rawSub st1 declId) hfit
              rcases lowerConst?_sub_wf T bundle { tyArgs := [], constArgs := [], traitArgs := [] } _ _ st st1 metaVal
                  hwf hfit1 hOracle EnvNoCycleStubs.empty EnvDynKeysNorm.empty hc with ⟨hs1, hwf1⟩
              rcases markGlobalUsed_sub_wf st1 declId hwf1 with ⟨hs2, hwf2⟩
              exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
            · (try simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h); cases h
    | Deref operand ty =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      obtain ⟨⟨opExpr, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact lowerValue?_sub_wf T bundle env operand st st1 opExpr promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
    | Field root _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r hl
      split at h <;> try (cases h; done)
      all_goals (split at h <;> try (cases h; done))
      all_goals (cases h; exact lowerPlaceCore?_sub_wf T bundle env root st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl)
    | Index root index =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r1 hl1
      split at h <;> try (cases h; done)
      rename_i r2 hl2
      split at h <;> try (cases h; done)
      all_goals (try (split at h <;> try (cases h; done)))
      all_goals
        (cases h
         have hfit1 : MonoIdsFit r1.2.2 :=
           MonoIdsFit.of_rawSub (lowerValue?_rawSub T bundle env index r1.2.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees hl2) hfit
         rcases lowerPlaceCore?_sub_wf T bundle env root st r1.2.2 r1.1 r1.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
         rcases lowerValue?_sub_wf T bundle env index r1.2.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, hwf2⟩
         exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩)
    | Downcast root _ _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r hl
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      all_goals (try (split at h <;> try (cases h; done)))
      all_goals (cases h; exact lowerPlaceCore?_sub_wf T bundle env root st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl)
  termination_by structural p

  theorem lowerValueList?_sub_wf {pending : List VTableName} (T : Type) [Target T]
      (bundle : PolyBundle) (env : MonoEnv) (vs : List PolyValueExpr)
      (st st' : MonoState) (mvs : List ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
      (h : lowerValueList? T bundle env vs st promotedSubs noRetagLocals localTrees = .ok (mvs, st')) :
      MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
    cases vs with
    | nil =>
      unfold lowerValueList? at h
      have h' := except_pure_ok_eq h; cases h'
      exact ⟨MonoState.Sub.refl st, hwf⟩
    | cons v rest =>
      unfold lowerValueList? at h; try dsimp only at h
      obtain ⟨⟨mv, st1⟩, hv, h⟩ := except_bind_ok h
      obtain ⟨⟨mRest, st2⟩, hr, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hfit1 : MonoIdsFit st1 :=
        MonoIdsFit.of_rawSub (lowerValueList?_rawSub T bundle env rest st1 st2 mRest promotedSubs noRetagLocals localTrees hr) hfit
      rcases lowerValue?_sub_wf T bundle env v st st1 mv promotedSubs noRetagLocals localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hv with ⟨hs1, hwf1⟩
      rcases lowerValueList?_sub_wf T bundle env rest st1 st2 mRest promotedSubs noRetagLocals localTrees hwf1 hfit hOracle hEnvCyc hEnvNorm hr with ⟨hs2, hwf2⟩
      exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
  termination_by structural vs

  theorem lowerValue?_sub_wf {pending : List VTableName} (T : Type) [Target T]
      (bundle : PolyBundle) (env : MonoEnv) (v : PolyValueExpr)
      (st st' : MonoState) (ve : ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
      (h : lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees = .ok (ve, st')) :
      MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
    cases v with
    | Constant c pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, _, h⟩ := except_bind_ok h
      try dsimp only at h
      cases mTy
      case Enum variants _ _ _ _ =>
        cases c <;> try exact lowerConst?_sub_wf T bundle env _ _ st st' ve hwf hfit hOracle hEnvCyc hEnvNorm h
        · try dsimp only at h
          split at h
          · simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
          · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · try dsimp only at h
          split at h
          · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
          · split at h
            · split at h
              · simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
              · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
            · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      case Tuple =>
        cases (‹List (Offset × Ty)›)
        · cases c <;> try exact lowerConst?_sub_wf T bundle env _ _ st st' ve hwf hfit hOracle hEnvCyc hEnvNorm h
          · cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
          · cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
        · exact lowerConst?_sub_wf T bundle env _ _ st st' ve hwf hfit hOracle hEnvCyc hEnvNorm h
      all_goals exact lowerConst?_sub_wf T bundle env _ _ st st' ve hwf hfit hOracle hEnvCyc hEnvNorm h
    | Tuple elems pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, _, h⟩ := except_bind_ok h
      obtain ⟨⟨mElems, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact lowerValueList?_sub_wf T bundle env elems st st1 mElems promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
    | Repeat val count pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, _, h⟩ := except_bind_ok h
      obtain ⟨n, _, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        exact lowerValue?_sub_wf T bundle env val st st1 mVal promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
    | Union field expr unionTy =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, _, h⟩ := except_bind_ok h
      obtain ⟨⟨mExpr, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact lowerValue?_sub_wf T bundle env expr st st1 mExpr promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
    | Variant adtId variantIdx data enumTy =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mEnumTy, _, h⟩ := except_bind_ok h
      obtain ⟨disc, _, h⟩ := except_bind_ok h
      try dsimp only at h
      cases mEnumTy
      case Enum =>
        try dsimp only at h
        cases hget : (‹SpecMap Int Variant›).get disc
        · rw [hget] at h
          obtain ⟨_, hth, _⟩ := except_bind_ok h
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
        · rw [hget] at h; try dsimp only at h
          obtain ⟨variantTy, _, h⟩ := except_bind_ok h
          try dsimp only at h
          cases data with
          | Tuple elems _ =>
            obtain ⟨⟨mData, st1⟩, hsub, h⟩ := except_bind_ok h
            have h' := except_pure_ok_eq h; cases h'
            exact lowerValueList?_sub_wf T bundle env elems st st1 mData promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hsub
          | _ =>
            obtain ⟨⟨mData, st1⟩, hl, h⟩ := except_bind_ok h
            have h' := except_pure_ok_eq h; cases h'
            exact lowerValue?_sub_wf T bundle env _ st st1 mData promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
      all_goals (
        obtain ⟨_, hth, _⟩ := except_bind_ok h
        simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth)
    | GetDiscriminant place placeTy? =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r hl
      split at h
      · split at h <;> try (cases h; done)
        split at h <;> (cases h; exact lowerPlaceCore?_sub_wf T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl)
      · split at h <;> (cases h; exact lowerPlaceCore?_sub_wf T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl)
    | Load place =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mPlace, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact lowerPlaceCore?_sub_wf T bundle env place st st1 mPlace rTree promotedSubs noRetagLocals false localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
    | AddrOf target ptrTy =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mTarget, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨mPtrTy, _, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h
      · split at h <;> (
          have h' := except_pure_ok_eq h; cases h'
          exact lowerPlaceCore?_sub_wf T bundle env target st st' mTarget rTree promotedSubs noRetagLocals true localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl)
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | UnOp op operand =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mOperand, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨res, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact lowerValue?_sub_wf T bundle env operand st st1 mOperand promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
    | BinOp op left right =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mLeft, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mRight, st2⟩, hl2, h⟩ := except_bind_ok h
      obtain ⟨res, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hfit1 : MonoIdsFit st1 :=
        MonoIdsFit.of_rawSub (lowerValue?_rawSub T bundle env right st1 st2 mRight promotedSubs noRetagLocals localTrees hl2) hfit
      rcases lowerValue?_sub_wf T bundle env left st st1 mLeft promotedSubs noRetagLocals localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
      rcases lowerValue?_sub_wf T bundle env right st1 st2 mRight promotedSubs noRetagLocals localTrees hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, hwf2⟩
      exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
    | SizeOf _ | AlignOf _ =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ⟨MonoState.Sub.refl st, hwf⟩
  termination_by structural v
end

theorem lowerPlace?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (p : PolyPlaceExpr)
    (st st' : MonoState) (pe : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees = .ok (pe, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold lowerPlace? at h; try dsimp only at h
  obtain ⟨⟨mp, tree, st1⟩, hl, h⟩ := except_bind_ok h
  have h' := except_pure_ok_eq h; cases h'
  exact lowerPlaceCore?_sub_wf T bundle env p st st1 mp tree promotedSubs noRetagLocals false localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl

theorem lowerStmt?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (stmt : PolyStatement)
    (st st' : MonoState) (ms : Statement)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : lowerStmt? T bundle env stmt st promotedSubs noRetagLocals localTrees = .ok (ms, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  cases stmt with
  | Assign dest src =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mDest, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mSrc, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hfit1 : MonoIdsFit st1 :=
      MonoIdsFit.of_rawSub (lowerValue?_rawSub T bundle env src st1 st2 mSrc promotedSubs noRetagLocals localTrees hl2) hfit
    rcases lowerPlace?_sub_wf T bundle env dest st st1 mDest promotedSubs noRetagLocals localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
    rcases lowerValue?_sub_wf T bundle env src st1 st2 mSrc promotedSubs noRetagLocals localTrees hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, hwf2⟩
    exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
  | PlaceMention p | Validate p _ | Deinit p =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mP, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact lowerPlace?_sub_wf T bundle env p st st1 mP promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
  | SetDiscriminant dest _ _ =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mDest, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact lowerPlace?_sub_wf T bundle env dest st st1 mDest promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
  | StorageLive _ | StorageDead _ =>
    unfold lowerStmt? at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩

theorem lowerArg?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (arg : PolyArgumentExpr)
    (st st' : MonoState) (ma : ArgumentExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : lowerArg? T bundle env arg st promotedSubs noRetagLocals localTrees = .ok (ma, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  cases arg with
  | ByValue v =>
    unfold lowerArg? at h; try dsimp only at h
    obtain ⟨⟨mv, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact lowerValue?_sub_wf T bundle env v st st1 mv promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
  | InPlace p =>
    unfold lowerArg? at h; try dsimp only at h
    obtain ⟨⟨mp, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact lowerPlace?_sub_wf T bundle env p st st1 mp promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl

theorem lowerArgsAndRet?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
    (st st' : MonoState) (mArgs : List ArgumentExpr) (mRet : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localTrees = .ok (mArgs, mRet, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold lowerArgsAndRet? at h; try dsimp only at h
  obtain ⟨loopRes, hforIn, h⟩ := except_bind_ok h
  obtain ⟨⟨mRet', st2⟩, hp, hret⟩ := except_bind_ok h
  have hret' := except_pure_ok_eq hret; cases hret'
  have hfitLoop : MonoIdsFit loopRes.1 :=
    MonoIdsFit.of_rawSub (lowerPlace?_rawSub T bundle env ret loopRes.1 st2 mRet' promotedSubs noRetagLocals localTrees hp) hfit
  have hloop : MonoState.Sub st loopRes.1 ∧ MonoState.WfPending T bundle pending loopRes.1 := by
    refine list_forIn_except_inv_fit args (st, []) loopRes _
      (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
      (fun b => MonoState.RawSub.refl b.1)
      (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun b => MonoIdsFit b.1)
      (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
      (fun b => MonoState.Sub st b.1 ∧ MonoState.WfPending T bundle pending b.1)
      ⟨MonoState.Sub.refl st, hwf⟩
      (fun a _ b step hstep => by
        obtain ⟨⟨ma, nxtSt⟩, ha, hs⟩ := except_bind_ok hstep
        have hs' := except_pure_ok_eq hs; cases hs'
        exact lowerArg?_rawSub T bundle env a b.1 nxtSt ma promotedSubs noRetagLocals localTrees ha)
      (fun a _ b ⟨hsubB, hwfB⟩ step hstep => by
        obtain ⟨⟨ma, nxtSt⟩, ha, hs⟩ := except_bind_ok hstep
        have hs' := except_pure_ok_eq hs; cases hs'
        intro hfitStep
        rcases lowerArg?_sub_wf T bundle env a b.1 nxtSt ma promotedSubs noRetagLocals localTrees hwfB hfitStep hOracle hEnvCyc hEnvNorm ha
          with ⟨h1, h2⟩
        exact ⟨MonoState.Sub.trans hsubB h1, h2⟩)
      hfitLoop hforIn
  rcases lowerPlace?_sub_wf T bundle env ret loopRes.1 st2 mRet' promotedSubs noRetagLocals localTrees hloop.2 hfit hOracle hEnvCyc hEnvNorm hp with ⟨hs2, hwf2⟩
  exact ⟨MonoState.Sub.trans hloop.1 hs2, hwf2⟩

theorem lowerResolvedCall?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt unwindOpt : Option BbName) (st st' : MonoState) (mt : Terminator)
    (inStaticInit : Bool := false) (calleeCyclicArgs : List Nat := [])
    (cyclicGids : List Nat := []) (cyclicGraph? : Option StaticDepGraph := none)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hRcCyc : ∀ key, resolvedCallee = .mono key → EnvNoCycleStubs key.env)
    (hRcNorm : ∀ key, resolvedCallee = .mono key → EnvDynKeysNorm key.env)
    (h : lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet nextOpt unwindOpt st
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  cases resolvedCallee with
  | noopDestruct =>
    unfold lowerResolvedCall? at h
    dsimp only at h
    split at h <;> (cases h; exact ⟨MonoState.Sub.refl st, hwf⟩)
  | mono key =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h
    have hKeyCyc := hRcCyc key rfl
    have hKeyNorm := hRcNorm key rfl
    have hEffCyc1 : ∀ k2 : MonoKey, k2.env = key.env → EnvNoCycleStubs k2.env := fun k2 hk2 => by
      rw [hk2]; exact hKeyCyc
    have hEffNorm1 : ∀ k2 : MonoKey, k2.env = key.env → EnvDynKeysNorm k2.env := fun k2 hk2 => by
      rw [hk2]; exact hKeyNorm
    rcases internInst_sub_wf st _ hwf hfit (by split <;> exact hEffCyc1 _ rfl)
        (by split <;> exact hEffNorm1 _ rfl) with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs dynAssocs
      dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    unfold lowerResolvedCall? at h; try dsimp only at h
    obtain ⟨⟨calleeName, byValRawRecvTy?, st1⟩, hd, h⟩ := except_bind_ok h
    have hst1 : st1 = st' := by
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
    subst hst1
    rcases internDynDispatchTrampoline?_sub_wf T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
        st st1 calleeName byValRawRecvTy? hwf hfit hd with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  | builtinCopyClone isCloneFrom rSelf =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h
    exact internBuiltinCopyClone?_sub_wf isCloneFrom rSelf st hwf hfit
  | staticGlobalGetter gid gTy =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h
    rcases internStaticGlobalGetter?_sub_wf gid gTy st hwf hfit with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  | staticInitAddr gid =>
    unfold lowerResolvedCall? at h; try dsimp only at h
    obtain ⟨⟨calleeName, st1⟩, hi, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact internStaticInitAddr?_sub_wf T bundle gid inStaticInit st st1 calleeName hwf hfit hOracle hi

theorem lowerTerm?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (term : PolyTerminator)
    (st st' : MonoState) (mt : Terminator)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (inStaticInit : Bool := false)
    (noRetagLocals : Std.HashSet Nat := {})
    (cyclicGids : List Nat := [])
    {cyclicGraph?}
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (h : lowerTerm? T bundle env term st promotedSubs inStaticInit noRetagLocals cyclicGids cyclicGraph? localTrees = .ok (mt, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  cases term with
  | Goto _ | Unreachable | Return | StopUnwind _ | ResumeUnwind =>
    unfold lowerTerm? at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
  | Drop _ _ _ _ _ _ _ _ =>
    unfold lowerTerm? at h; cases h
  | Switch val casesList fb =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact lowerValue?_sub_wf T bundle env val st st1 mVal promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl
  | Intrinsic intr args ret nextOpt =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mArgs, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hfit1 : MonoIdsFit st1 :=
      MonoIdsFit.of_rawSub (lowerPlace?_rawSub T bundle env ret st1 st2 mRet promotedSubs noRetagLocals localTrees hl2) hfit
    rcases lowerValueList?_sub_wf T bundle env args st st1 mArgs promotedSubs noRetagLocals localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
    rcases lowerPlace?_sub_wf T bundle env ret st1 st2 mRet promotedSubs noRetagLocals localTrees hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, hwf2⟩
    exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
  | Call callee cc args ret nextOpt unwindOpt =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨rc, hrc, h⟩ := except_bind_ok h
    try dsimp only at h
    split at h
    · cases nextOpt <;> (simp only [pure, Except.pure] at h; cases h; exact ⟨MonoState.Sub.refl st, hwf⟩)
    · obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      have hfit1 : MonoIdsFit st1 :=
        MonoIdsFit.of_rawSub (lowerResolvedCall?_rawSub T bundle rc cc mArgs0 mRet _ _ st1 st' mt inStaticInit _ cyclicGids cyclicGraph? h) hfit
      rcases lowerArgsAndRet?_sub_wf T bundle env args ret st st1 mArgs0 mRet promotedSubs noRetagLocals localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hl
        with ⟨hs1, hwf1⟩
      have hRcCyc : ∀ key, rc = .mono key → EnvNoCycleStubs key.env := fun key heq =>
        (resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee key (heq ▸ hrc)).1
      have hRcNorm : ∀ key, rc = .mono key → EnvDynKeysNorm key.env := fun key heq =>
        (resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee key (heq ▸ hrc)).2
      rcases lowerResolvedCall?_sub_wf T bundle rc cc mArgs0 mRet _ _ st1 st' mt inStaticInit _ cyclicGids cyclicGraph?
          hwf1 hfit hOracle hRcCyc hRcNorm h with ⟨hs2, hwf2⟩
      exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
  | CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mFnVal, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mArgs, mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hfit1 : MonoIdsFit st1 :=
      MonoIdsFit.of_rawSub (lowerArgsAndRet?_rawSub T bundle env args ret st1 st2 mArgs mRet promotedSubs noRetagLocals localTrees hl2) hfit
    rcases lowerValue?_sub_wf T bundle env fnVal st st1 mFnVal promotedSubs noRetagLocals localTrees hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
    rcases lowerArgsAndRet?_sub_wf T bundle env args ret st1 st2 mArgs mRet promotedSubs noRetagLocals localTrees hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, hwf2⟩
    exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
  | StartUnwind payload _ =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mPay, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact lowerValue?_sub_wf T bundle env payload st st1 mPay promotedSubs noRetagLocals localTrees hwf hfit hOracle hEnvCyc hEnvNorm hl

private theorem addWarning_sub_wf_step {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {s0 s1 : MonoState}
    (msg : String) (h : MonoState.Sub s0 s1 ∧ MonoState.WfPending T bundle pending s1) :
    MonoState.Sub s0 (addWarning s1 msg) ∧ MonoState.WfPending T bundle pending (addWarning s1 msg) :=
  let ⟨hs, hwf⟩ := addWarning_sub_wf s1 msg h.2
  ⟨MonoState.Sub.trans h.1 hs, hwf⟩

theorem instantiateSpecialOp?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (localsMap : SpecMap LocalName Ty) (sop : String)
    (st st' : MonoState) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold instantiateSpecialOp? at h
  try dsimp (config := { zeta := false }) only at h
  have h0 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h0
  have h1 := except_bind_ok h; clear h; obtain ⟨argTys, _, h⟩ := h1
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none =>
    simp only [hret] at h
    cases h
  | some retTy =>
    simp only [hret] at h
    by_cases hisv : (sop == "is_val_statically_known") = true
    · simp only [hisv, ↓reduceIte, pure, Except.pure] at h
      cases h
      exact addWarning_sub_wf st _ hwf
    · simp only [hisv, Bool.false_eq_true, ↓reduceIte] at h
      try dsimp only at h
      by_cases hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true
      · simp only [hnd, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw,
          MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases hta : key.env.tyArgs.head? with
        | none => simp only [hta] at h; cases h
        | some tyArg =>
          simp only [hta] at h
          split at h
          · split at h
            · cases h; exact ⟨MonoState.Sub.refl st, hwf⟩
            · split at h
              · split at h <;> (cases h; try exact ⟨MonoState.Sub.refl st, hwf⟩)
              · cases h
          · split at h <;> (cases h; try exact ⟨MonoState.Sub.refl st, hwf⟩)
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        all_goals
          simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
            MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          repeat' (first
            | (cases h; done)
            | (have hst := (congrArg Prod.snd (Except.ok.inj h)).symm
               dsimp only at hst
               rw [hst]
               repeat' (first
                 | exact ⟨MonoState.Sub.refl st, hwf⟩
                 | refine addWarning_sub_wf_step _ ?_
                 | split)
               done)
            | (split at h <;> try (cases h; done)))

theorem ensureConstInitCache?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (retTy : Ty) (st st' : MonoState)
    (retBufName flagName lockName : GlobalName)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hEnvCyc : EnvNoCycleStubs key.env) (hEnvNorm : EnvDynKeysNorm key.env)
    (hfunRet : ∀ pf id' retPoly retTy', findFun? bundle key.funId = .ok pf →
      pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) →
      resolvePolyTy? T bundle key.env retPoly = .ok retTy' → retTy' = retTy)
    (h : ensureConstInitCache? T pfun key retTy st = .ok (retBufName, flagName, lockName, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  have hraw := ensureConstInitCache?_rawSub T pfun key retTy st st' retBufName flagName lockName h
  unfold ensureConstInitCache? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  cases hlay : retTy.layout? T with
  | none => rw [hlay] at h; cases h
  | some ls =>
    rw [hlay] at h; try dsimp only at h
    cases ls with
    | Sized sz al =>
      try dsimp only at h
      have hfinish :
          (h0 : (match (ensureStaticInitLock st).2.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) with
            | some (_, rbn, fn) =>
              (Except.ok (rbn, fn, (ensureStaticInitLock st).1, (ensureStaticInitLock st).2) : Except String _)
            | none =>
              let retBufId := (ensureStaticInitLock st).2.nextPromotedGlobalId
              let flagId := retBufId + 1
              let rbn : GlobalName := ⟨mkName retBufId⟩
              let fn : GlobalName := ⟨mkName flagId⟩
              let retBufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
              let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
              Except.ok (rbn, fn, (ensureStaticInitLock st).1, { (ensureStaticInitLock st).2 with
                nextPromotedGlobalId := flagId + 1
                constInitCaches := ((key.funId, key.env), rbn, fn) :: (ensureStaticInitLock st).2.constInitCaches
                promotedGlobals := (rbn, retBufGlobal) :: (fn, flagGlobal) :: (ensureStaticInitLock st).2.promotedGlobals
              })) = .ok (retBufName, flagName, lockName, st')) →
          MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
        intro h0
        split at h0
        · cases h0
          exact ensureStaticInitLock_sub_wf st hwf hfit
        · rename_i hfindNone
          cases h0
          have hpromLt : (ensureStaticInitLock st).2.nextPromotedGlobalId + 1 + 1 < UInt32.size := by
            have := hfit.prom_lt; dsimp only at this; omega
          have hfitLock : MonoIdsFit (ensureStaticInitLock st).2 :=
            ⟨hfit.fn_lt, hfit.vt_lt, Nat.lt_trans (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hpromLt⟩
          have hlock := ensureStaticInitLock_sub_wf (T := T) (bundle := bundle) st hwf hfitLock
          have hnotCache : ∀ p ∈ (ensureStaticInitLock st).2.constInitCaches,
              ((key.funId, key.env) == p.1) = false := by
            intro p hp
            have hnone := List.find?_eq_none.mp hfindNone p hp
            cases hbeq : ((key.funId, key.env) == p.1) with
            | false => rfl
            | true =>
              change (key.funId == p.1.1 && key.env == p.1.2) = true at hbeq
              simp only [Bool.and_eq_true] at hbeq
              have hsym : (p.1 == (key.funId, key.env)) = true := by
                change (p.1.1 == key.funId && p.1.2 == key.env) = true
                simp only [Bool.and_eq_true]
                exact ⟨BEq.symm hbeq.1, BEq.symm hbeq.2⟩
              exact absurd hsym hnone
          have hnot1 : (⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩ : GlobalName) ∉
              (ensureStaticInitLock st).2.promotedGlobals.map Prod.fst :=
            fresh_promName_ne_mem hlock.2.promoted_ids (by omega) (Nat.le_refl _)
          have hnot2 : (⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩ : GlobalName) ∉
              (ensureStaticInitLock st).2.promotedGlobals.map Prod.fst :=
            fresh_promName_ne_mem hlock.2.promoted_ids (by omega) (Nat.le_succ _)
          have hne12 : (⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩ : GlobalName) ≠
              ⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩ :=
            globalName_mkName_ne (by omega) (by omega) (by omega)
          have hpromMono : ∀ p, p ∈ (ensureStaticInitLock st).2.promotedGlobals →
              p ∈ (⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩,
                  { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ::
                (⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩,
                  { bytes := [some 0], relocations := [], align := Align.ONE }) ::
                (ensureStaticInitLock st).2.promotedGlobals :=
            fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
          exact ⟨{ toRawSub := hraw
                   funs_ext := fun k v hf => hlock.1.funs_ext k v hf
                   vtables_ext := fun k v hv => hlock.1.vtables_ext k v hv },
                 { hlock.2 with
                   constInitCaches_beq_pw := List.pairwise_cons.mpr ⟨hnotCache, hlock.2.constInitCaches_beq_pw⟩
                   promoted_ids := fun p hp => by
                     dsimp only at hp ⊢
                     simp only [List.mem_cons] at hp
                     rcases hp with rfl | rfl | hp
                     · exact ⟨(ensureStaticInitLock st).2.nextPromotedGlobalId, by omega, rfl⟩
                     · exact ⟨(ensureStaticInitLock st).2.nextPromotedGlobalId + 1, by omega, rfl⟩
                     · let ⟨n, hn, hnm⟩ := hlock.2.promoted_ids p hp
                       exact ⟨n, by omega, hnm⟩
                   promoted_nodup := List.nodup_cons.mpr
                     ⟨by simp [hne12, hnot1], List.nodup_cons.mpr ⟨hnot2, hlock.2.promoted_nodup⟩⟩
                   staticInitLock_prom := staticInitLock_prom_mono hpromMono hlock.2.staticInitLock_prom
                   staticInitData_prom := staticInitData_prom_mono hpromMono hlock.2.staticInitData_prom
                   constInitCaches_prom := fun fid env' rbn' fn' hmem => by
                     rcases List.mem_cons.mp hmem with heq | hmem
                     · cases heq
                       refine ⟨hEnvCyc, hEnvNorm, ⟨_, List.mem_cons_self ..⟩,
                         List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
                       intro env hbeq hEnv hNorm pf id' retPoly retTy' sz' al' hpf hloc hres hlay'
                       have hEnvEq := monoEnv_eq_of_beq_noCycleStubs_norm hEnvCyc hEnv hEnvNorm hNorm hbeq
                       rw [← hEnvEq] at hres
                       have hretEq := hfunRet pf id' retPoly retTy' hpf hloc hres
                       subst hretEq
                       rw [hlay] at hlay'
                       cases hlay'
                       exact List.mem_cons_self ..
                     · exact constInitCaches_prom_mono hpromMono hlock.2.constInitCaches_prom
                         fid env' rbn' fn' hmem
                   promoted_cache_disj := by
                     have hnot1' : (⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩ : GlobalName) ∉
                         (ensureStaticInitLock st).2.staticInitLockGlobal?.toList ++
                         (ensureStaticInitLock st).2.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
                         (ensureStaticInitLock st).2.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) :=
                       fun hm => hnot1 (mem_cacheGlobals_mem_promoted hlock.2 hm)
                     have hnot2' : (⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩ : GlobalName) ∉
                         (ensureStaticInitLock st).2.staticInitLockGlobal?.toList ++
                         (ensureStaticInitLock st).2.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
                         (ensureStaticInitLock st).2.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) :=
                       fun hm => hnot2 (mem_cacheGlobals_mem_promoted hlock.2 hm)
                     simpa only [List.flatMap_cons, List.cons_append, List.singleton_append, List.nil_append] using
                       nodup_cons_two_right hlock.2.promoted_cache_disj hne12 hnot1' hnot2' }⟩
      split at h
      · split at h
        · split at h
          · cases h
          · exact hfinish h
        · exact hfinish h
      · exact hfinish h
    | _ => cases h

private theorem locals_forIn_reverse_find_get {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    {β : Type} (xs : List (Nat × PolyTyId))
    (init : SpecMap LocalName Ty × β) (res : SpecMap LocalName Ty × β)
    (step : (Nat × PolyTyId) → SpecMap LocalName Ty × β → Except String (ForInStep (SpecMap LocalName Ty × β)))
    (hstep : ∀ x acc s, step x acc = .ok s →
      ∃ r acc', s = .yield acc' ∧ resolvePoly? T bundle env x.2 = .ok r ∧
        acc'.1 = (acc.1.insert ⟨mkName x.1⟩ r.ty).2)
    (k : LocalName)
    (hfor : ForIn.forIn xs init step = .ok res) :
    ∀ id' retPoly, xs.reverse.find? (fun p => mkName p.1 == k.raw) = some (id', retPoly) →
      ∃ r, resolvePoly? T bundle env retPoly = .ok r ∧ res.1.get k = some r.ty := by
  induction xs generalizing init with
  | nil =>
    intro id' retPoly hfind
    simp only [List.reverse_nil, List.find?_nil] at hfind
    cases hfind
  | cons x rest ih =>
    rw [List.forIn_cons] at hfor
    obtain ⟨s, hs, hrest⟩ := except_bind_ok hfor
    obtain ⟨rx, acc', rfl, hrx, hacc1⟩ := hstep x init s hs
    dsimp only at hrest
    intro id' retPoly hfind
    rw [List.reverse_cons, List.find?_append] at hfind
    cases hrestFind : rest.reverse.find? (fun p => mkName p.1 == k.raw) with
    | some q =>
      rw [hrestFind] at hfind
      simp only [Option.some_or, Option.some.injEq] at hfind
      subst hfind
      exact ih acc' hrest id' retPoly hrestFind
    | none =>
      rw [hrestFind] at hfind
      simp only [Option.none_or, List.find?_cons] at hfind
      cases hpred : (mkName x.1 == k.raw) with
      | false =>
        rw [hpred] at hfind
        simp only [List.find?_nil] at hfind
        cases hfind
      | true =>
        rw [hpred] at hfind
        simp only [Option.some.injEq] at hfind
        subst hfind
        have hkEq : (⟨mkName id'⟩ : LocalName) = k := by
          cases k; exact congrArg LocalName.mk (beq_iff_eq.mp hpred)
        refine ⟨rx, hrx, ?_⟩
        have hpres : res.1.get k = acc'.1.get k := by
          refine list_forIn_except_rel rest acc' res step
            (fun a b => b.1.get k = a.1.get k)
            (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) ?_ hrest
          intro y hy b s' hs'
          obtain ⟨ry, acc'', rfl, _, hacc''⟩ := hstep y b s' hs'
          dsimp only
          have hne : (⟨mkName y.1⟩ : LocalName) ≠ k := by
            intro heq
            have hmemRev : y ∈ rest.reverse := List.mem_reverse.mpr hy
            have hnone := List.find?_eq_none.mp hrestFind y hmemRev
            have hbeq : (mkName y.1 == k.raw) = true := by rw [← heq]; exact beq_self_eq_true _
            exact hnone hbeq
          rw [hacc'', specMap_get_insert_ne _ hne]
        rw [hpres, hacc1, hkEq, specMap_get_insert_self]

private theorem localsMap_find_ret_eq {T : Type} [Target T] {bundle : PolyBundle}
    {pfun : PolyFunction} {key : MonoKey}
    {β : Type} {init : SpecMap LocalName Ty × β} {res : SpecMap LocalName Ty × β}
    {step : (Nat × PolyTyId) → SpecMap LocalName Ty × β → Except String (ForInStep (SpecMap LocalName Ty × β))}
    {retTy : Ty}
    (hstep : ∀ x acc s, step x acc = .ok s →
      ∃ r acc', s = .yield acc' ∧ resolvePoly? T bundle key.env x.2 = .ok r ∧
        acc'.1 = (acc.1.insert ⟨mkName x.1⟩ r.ty).2)
    (hfunIn : findFun? bundle key.funId = .ok pfun)
    (hfor : ForIn.forIn pfun.locals init step = .ok res)
    (hget : res.1.get ⟨mkName pfun.ret⟩ = some retTy) :
    ∀ pf id' retPoly retTy',
      findFun? bundle key.funId = .ok pf →
      pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) →
      resolvePolyTy? T bundle key.env retPoly = .ok retTy' →
      retTy' = retTy := by
  intro pf id' retPoly retTy' hpf hfind hres
  have hpfEq : pf = pfun := Except.ok.inj (hpf.symm.trans hfunIn)
  cases hpfEq
  obtain ⟨r, hr, hrget⟩ :=
    locals_forIn_reverse_find_get pfun.locals init res step hstep ⟨mkName pfun.ret⟩ hfor id' retPoly hfind
  rw [hget] at hrget
  have htyEq : r.ty = retTy := (Option.some.inj hrget).symm
  unfold resolvePolyTy? at hres
  simp only [Functor.map, Except.map, hr] at hres
  cases hres
  exact htyEq

private theorem ite_except_elim {α : Type} {c : Prop} {hdec : Decidable c}
    {t e : Except String α} {x : α}
    (h : @ite (Except String α) c hdec t e = .ok x) :
    t = .ok x ∨ e = .ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact Or.inl h
  · rw [ite_eq_right hc] at h; exact Or.inr h

private theorem ite_error_bind_elim {α : Type} {c1 c2 : Prop}
    {hd1 : Decidable c1} {hd2 : Decidable c2}
    {msg : String} {k : Unit → Except String α} {x : α}
    (h : @ite (Except String α) c1 hd1
      (@ite (Except String α) c2 hd2 (bind (throw msg : Except String Unit) k) (k ()))
      (k ()) = .ok x) :
    k () = .ok x := by
  by_cases h1 : c1
  · rw [ite_eq_left h1] at h
    by_cases h2 : c2
    · rw [ite_eq_left h2] at h
      simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      cases h
    · rw [ite_eq_right h2] at h; exact h
  · rw [ite_eq_right h1] at h; exact h

private theorem disc_places_rawSub_lem (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty))
    (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (discPlaces : List PolyPlaceExpr) (st0 cur0 : MonoState) (mStmts0 : List Statement)
    (resDp : MonoState × List Statement)
    (hq : MonoState.RawSub st0 cur0)
    (hforDp : ForIn.forIn discPlaces (cur0, mStmts0) (fun dp __s => do
      let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp])) = .ok resDp) :
    MonoState.RawSub st0 resDp.1 :=
  MonoState.RawSub.trans hq
    (list_forIn_except_inv _ _ _ _ (fun q => MonoState.RawSub cur0 q.1) (MonoState.RawSub.refl cur0)
      (fun dp _ q hq' _ hstep' => by
        have hlp := except_bind_ok hstep'
        obtain ⟨r, hlp', hstep'⟩ := hlp
        cases hstep'
        exact MonoState.RawSub.trans hq'
          (lowerPlace?_rawSub T bundle env dp q.1 r.2 r.1 _ _ _ hlp'))
      hforDp)

private theorem disc_places_sub_wf_lem {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty))
    (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (discPlaces : List PolyPlaceExpr) (st0 cur0 : MonoState) (mStmts0 : List Statement)
    (resDp : MonoState × List Statement)
    (hsub0 : MonoState.Sub st0 cur0) (hwf0 : MonoState.WfPending T bundle pending cur0)
    (hfitDp : MonoIdsFit resDp.1)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hforDp : ForIn.forIn discPlaces (cur0, mStmts0) (fun dp __s => do
      let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp])) = .ok resDp) :
    MonoState.Sub st0 resDp.1 ∧ MonoState.WfPending T bundle pending resDp.1 :=
  list_forIn_except_inv_fit discPlaces (cur0, mStmts0) resDp _
    (fun q1 q2 => MonoState.RawSub q1.1 q2.1)
    (fun q => MonoState.RawSub.refl q.1)
    (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
    (fun q => MonoIdsFit q.1)
    (fun q1 q2 hr hf => MonoIdsFit.of_rawSub hr hf)
    (fun q => MonoState.Sub st0 q.1 ∧ MonoState.WfPending T bundle pending q.1)
    ⟨hsub0, hwf0⟩
    (fun dp _ q _ hstep' => by
      have hlp := except_bind_ok hstep'
      obtain ⟨r, hlp', hstep'⟩ := hlp
      cases hstep'
      exact lowerPlace?_rawSub T bundle env dp q.1 r.2 r.1 _ _ _ hlp')
    (fun dp _ q ⟨hqSub, hqWf⟩ _ hstep' => by
      have hlp := except_bind_ok hstep'
      obtain ⟨r, hlp', hstep'⟩ := hlp
      cases hstep'
      intro hfitS
      rcases lowerPlace?_sub_wf T bundle env dp q.1 r.2 r.1 _ _ _ hqWf hfitS hOracle hEnvCyc hEnvNorm hlp' with ⟨hs1, hwf1⟩
      exact ⟨MonoState.Sub.trans hqSub hs1, hwf1⟩)
    hfitDp hforDp

local macro "disc_places_rawSub_main" T:term "," bundle:term "," env:term "," cur0:term "," hq:term "," hforDp:ident : tactic => `(tactic|
  exact disc_places_rawSub_lem $T $bundle $env _ _ _ _ _ $cur0 _ _ $hq $hforDp)

local macro "disc_places_sub_wf" T:term "," bundle:term "," env:term "," _pending:term "," st0:term "," _cur0:term "," hsub0:term "," hwf0:term "," hfitDp:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hforDp:ident : tactic => `(tactic|
  exact disc_places_sub_wf_lem $T $bundle $env _ _ _ _ $st0 _ _ _ $hsub0 $hwf0 $hfitDp $hOracle $hEnvCyc $hEnvNorm $hforDp)

private theorem throw_ok_false {α : Type} (s : String) (x : α) :
    (throw s : Except String α) = Except.ok x → False := fun h => by cases h

private theorem except_bind_throw_ok_false {α β : Type} (s : String) (f : α → Except String β) (b : β) :
    ((throw s : Except String α) >>= f) = Except.ok b → False := fun h => by
  have ⟨_, hth, _⟩ := except_bind_ok h; cases hth

local macro "poly_fn_drop_need_stage_tail_raw" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbTy := except_bind_ok hs0; clear hs0; obtain ⟨mTy, _, hs0⟩ := hbTy
  cases hlay : mTy.layout? $T with
  | none => rw [hlay] at hs0; cases hs0
  | some lay =>
    cases lay with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hs0; cases hs0
    | Sized _ _ =>
      rw [hlay] at hs0
      try dsimp (config := { zeta := false }) only at hs0
      try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
      split at hs0
      · have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
        have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
        have hDp : MonoState.RawSub $st resDp.1 := by
          disc_places_rawSub_main $T, $bundle, ($key).env, $curIn, $hIn, hforDp
        have hbP := except_bind_ok hs0; clear hs0; obtain ⟨rPlace, hlp, hs0⟩ := hbP
        have hbStage := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbStage
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
        have hStageSub := MonoState.RawSub.trans hDp
          (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 rPlace.2 rPlace.1 _ _ _ hlp)
        split at hs0
        · have hbUw := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbUw
          have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)
        · have hbUw := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbUw
          have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)
      · have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
        have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
        have hDp : MonoState.RawSub $st resDp.1 := by
          disc_places_rawSub_main $T, $bundle, ($key).env, $curIn, $hIn, hforDp
        have hbP := except_bind_ok hs0; clear hs0; obtain ⟨rPlace, hlp, hs0⟩ := hbP
        have hbStage := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbStage
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
        have hStageSub := MonoState.RawSub.trans hDp
          (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 rPlace.2 rPlace.1 _ _ _ hlp)
        split at hs0 <;> (
          have hbUw := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbUw
          have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc))))

local macro "poly_fn_drop_no_stage_tail_raw" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub_main $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbMk := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbMk
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  have hCore := MonoState.RawSub.trans hDp
    (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hlc)
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  split at hs0 <;> (
    have hbUw := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbUw
    have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
    first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
    exact MonoState.RawSub.trans hCore
      (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc))))

local macro "poly_fn_elide_some_place_raw" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub_main $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
  exact MonoState.RawSub.trans hDp
    (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hlc)))

local macro "poly_fn_elide_none_raw" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub_main $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbLt := except_bind_ok hs0; clear hs0; obtain ⟨rt, hlt, hs0⟩ := hbLt
  first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
  exact MonoState.RawSub.trans hDp
    (lowerTerm?_rawSub $T $bundle ($key).env _ resDp.1 rt.2 rt.1 _ _ _ _ _ hlt)))

private theorem drop_place_call_sub_wf_lem {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty))
    (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (discPlaces : List PolyPlaceExpr) (place : PolyPlaceExpr)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (args : List ArgumentExpr) (ret : PlaceExpr) (nextOpt uwBb? : Option BbName)
    (inStaticInit : Bool) (calleeCyclicArgs cyclicGids : List Nat)
    (cyclicGraph? : Option StaticDepGraph)
    (st0 cur0 : MonoState) (mStmts0 : List Statement) (resDp : MonoState × List Statement)
    (mPlace : PlaceExpr) (st1 st2 : MonoState) (mt : Terminator)
    (hIn : MonoIdsFit cur0 → MonoState.Sub st0 cur0 ∧ MonoState.WfPending T bundle pending cur0)
    (hfit : MonoIdsFit st2)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hRcCyc : ∀ k, resolvedCallee = .mono k → EnvNoCycleStubs k.env)
    (hRcNorm : ∀ k, resolvedCallee = .mono k → EnvDynKeysNorm k.env)
    (hforDp : ForIn.forIn discPlaces (cur0, mStmts0) (fun dp __s => do
      let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp])) = .ok resDp)
    (hlp : lowerPlace? T bundle env place resDp.1 promotedSubs noRetagLocals localTrees = .ok (mPlace, st1))
    (hrc : lowerResolvedCall? T bundle resolvedCallee cc args ret nextOpt uwBb? st1
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st2)) :
    MonoState.Sub st0 st2 ∧ MonoState.WfPending T bundle pending st2 := by
  have hfitStage : MonoIdsFit st1 :=
    MonoIdsFit.of_rawSub (lowerResolvedCall?_rawSub T bundle resolvedCallee cc args ret nextOpt uwBb? st1 st2 mt inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? hrc) hfit
  have hfitDp : MonoIdsFit resDp.1 :=
    MonoIdsFit.of_rawSub (lowerPlace?_rawSub T bundle env place resDp.1 st1 mPlace promotedSubs noRetagLocals localTrees hlp) hfitStage
  have hfitIn : MonoIdsFit cur0 :=
    MonoIdsFit.of_rawSub (disc_places_rawSub_lem T bundle env promotedSubs noRetagLocals localTrees discPlaces cur0 cur0 mStmts0 resDp (MonoState.RawSub.refl cur0) hforDp) hfitDp
  have ⟨hsub0, hwf0⟩ := hIn hfitIn
  have hDp := disc_places_sub_wf_lem T bundle env promotedSubs noRetagLocals localTrees discPlaces st0 cur0 mStmts0 resDp hsub0 hwf0 hfitDp hOracle hEnvCyc hEnvNorm hforDp
  rcases lowerPlace?_sub_wf T bundle env place resDp.1 st1 mPlace promotedSubs noRetagLocals localTrees hDp.2 hfitStage hOracle hEnvCyc hEnvNorm hlp with ⟨hP1, hP2⟩
  rcases lowerResolvedCall?_sub_wf T bundle resolvedCallee cc args ret nextOpt uwBb? st1 st2 mt inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? hP2 hfit hOracle hRcCyc hRcNorm hrc with ⟨hR1, hR2⟩
  exact ⟨MonoState.Sub.trans hDp.1 (MonoState.Sub.trans hP1 hR1), hR2⟩

private theorem drop_core_call_sub_wf_lem {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty))
    (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (discPlaces : List PolyPlaceExpr) (place : PolyPlaceExpr)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (args : List ArgumentExpr) (ret : PlaceExpr) (nextOpt uwBb? : Option BbName)
    (inStaticInit : Bool) (calleeCyclicArgs cyclicGids : List Nat)
    (cyclicGraph? : Option StaticDepGraph)
    (st0 cur0 : MonoState) (mStmts0 : List Statement) (resDp : MonoState × List Statement)
    (mPlace : PlaceExpr) (poTree : PointeeOnlyTree) (st1 st2 : MonoState) (mt : Terminator)
    (hIn : MonoIdsFit cur0 → MonoState.Sub st0 cur0 ∧ MonoState.WfPending T bundle pending cur0)
    (hfit : MonoIdsFit st2)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hRcCyc : ∀ k, resolvedCallee = .mono k → EnvNoCycleStubs k.env)
    (hRcNorm : ∀ k, resolvedCallee = .mono k → EnvDynKeysNorm k.env)
    (hforDp : ForIn.forIn discPlaces (cur0, mStmts0) (fun dp __s => do
      let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp])) = .ok resDp)
    (hlc : lowerPlaceCore? T bundle env place resDp.1 promotedSubs noRetagLocals true localTrees = .ok (mPlace, poTree, st1))
    (hrc : lowerResolvedCall? T bundle resolvedCallee cc args ret nextOpt uwBb? st1
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st2)) :
    MonoState.Sub st0 st2 ∧ MonoState.WfPending T bundle pending st2 := by
  have hfitCore : MonoIdsFit st1 :=
    MonoIdsFit.of_rawSub (lowerResolvedCall?_rawSub T bundle resolvedCallee cc args ret nextOpt uwBb? st1 st2 mt inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? hrc) hfit
  have hfitDp : MonoIdsFit resDp.1 :=
    MonoIdsFit.of_rawSub (lowerPlaceCore?_rawSub T bundle env place resDp.1 st1 mPlace poTree promotedSubs noRetagLocals true localTrees hlc) hfitCore
  have hfitIn : MonoIdsFit cur0 :=
    MonoIdsFit.of_rawSub (disc_places_rawSub_lem T bundle env promotedSubs noRetagLocals localTrees discPlaces cur0 cur0 mStmts0 resDp (MonoState.RawSub.refl cur0) hforDp) hfitDp
  have ⟨hsub0, hwf0⟩ := hIn hfitIn
  have hDp := disc_places_sub_wf_lem T bundle env promotedSubs noRetagLocals localTrees discPlaces st0 cur0 mStmts0 resDp hsub0 hwf0 hfitDp hOracle hEnvCyc hEnvNorm hforDp
  rcases lowerPlaceCore?_sub_wf T bundle env place resDp.1 st1 mPlace poTree promotedSubs noRetagLocals true localTrees hDp.2 hfitCore hOracle hEnvCyc hEnvNorm hlc with ⟨hC1, hC2⟩
  rcases lowerResolvedCall?_sub_wf T bundle resolvedCallee cc args ret nextOpt uwBb? st1 st2 mt inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? hC2 hfit hOracle hRcCyc hRcNorm hrc with ⟨hR1, hR2⟩
  exact ⟨MonoState.Sub.trans hDp.1 (MonoState.Sub.trans hC1 hR1), hR2⟩

local macro "poly_fn_drop_need_stage_tail_sub_wf" T:term "," bundle:term "," key:term "," _pending:term "," st0:term "," hIn:ident "," curIn:term "," hRcCyc:ident "," hRcNorm:ident "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfitStep:ident "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbTy := except_bind_ok hs0; clear hs0; obtain ⟨mTy, _, hs0⟩ := hbTy
  cases hlay : mTy.layout? $T with
  | none => rw [hlay] at hs0; cases hs0
  | some lay =>
    cases lay with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hs0; cases hs0
    | Sized _ _ =>
      rw [hlay] at hs0
      try dsimp (config := { zeta := false }) only at hs0
      try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
      split at hs0
      all_goals (
        have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
        have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
        have hbP := except_bind_ok hs0; clear hs0; obtain ⟨rPlace, hlp, hs0⟩ := hbP
        have hbStage := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbStage
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
        split at hs0 <;> (
          have hbUw := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbUw
          have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
          exact drop_place_call_sub_wf_lem $T $bundle ($key).env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            $st0 $curIn _ resDp rPlace.1 rPlace.2 rt.2 rt.1 $hIn $hfitStep $hOracle $hEnvCyc $hEnvNorm $hRcCyc $hRcNorm hforDp hlp hrc))))

local macro "poly_fn_drop_no_stage_tail_sub_wf" T:term "," bundle:term "," key:term "," _pending:term "," st0:term "," hIn:ident "," curIn:term "," hRcCyc:ident "," hRcNorm:ident "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfitStep:ident "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hbMk := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbMk
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  split at hs0 <;> (
    have hbUw := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbUw
    have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
    first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
    exact drop_core_call_sub_wf_lem $T $bundle ($key).env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      $st0 $curIn _ resDp rCore.1 rCore.2.1 rCore.2.2 rt.2 rt.1 $hIn $hfitStep $hOracle $hEnvCyc $hEnvNorm $hRcCyc $hRcNorm hforDp hlc hrc)))

local macro "poly_fn_elide_some_place_sub_wf" T:term "," bundle:term "," key:term "," pending:term "," st0:term "," hIn:ident "," curIn:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfitStep:ident "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
  have hfitDp : MonoIdsFit resDp.1 :=
    MonoIdsFit.of_rawSub (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hlc) $hfitStep
  have hfitIn : MonoIdsFit $curIn :=
    MonoIdsFit.of_rawSub (disc_places_rawSub_lem $T $bundle ($key).env _ _ _ _ _ $curIn _ _ (MonoState.RawSub.refl $curIn) hforDp) hfitDp
  have hDp : MonoState.Sub $st0 resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
    disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st0, $curIn, ($hIn hfitIn).1, ($hIn hfitIn).2, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
  rcases lowerPlaceCore?_sub_wf $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hDp.2 $hfitStep $hOracle $hEnvCyc $hEnvNorm hlc
    with ⟨hC1, hC2⟩
  exact ⟨MonoState.Sub.trans hDp.1 hC1, hC2⟩))

local macro "poly_fn_elide_none_sub_wf" T:term "," bundle:term "," key:term "," pending:term "," st0:term "," hIn:ident "," curIn:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfitStep:ident "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hbLt := except_bind_ok hs0; clear hs0; obtain ⟨rt, hlt, hs0⟩ := hbLt
  first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
  have hfitDp : MonoIdsFit resDp.1 :=
    MonoIdsFit.of_rawSub (lowerTerm?_rawSub $T $bundle ($key).env _ resDp.1 rt.2 rt.1 _ _ _ _ _ hlt) $hfitStep
  have hfitIn : MonoIdsFit $curIn :=
    MonoIdsFit.of_rawSub (disc_places_rawSub_lem $T $bundle ($key).env _ _ _ _ _ $curIn _ _ (MonoState.RawSub.refl $curIn) hforDp) hfitDp
  have hDp : MonoState.Sub $st0 resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
    disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st0, $curIn, ($hIn hfitIn).1, ($hIn hfitIn).2, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
  rcases lowerTerm?_sub_wf $T $bundle ($key).env _ resDp.1 rt.2 rt.1 _ _ _ _ _ hDp.2 $hfitStep $hOracle $hEnvCyc $hEnvNorm hlt
    with ⟨hT1, hT2⟩
  exact ⟨MonoState.Sub.trans hDp.1 hT1, hT2⟩))

local macro "poly_fn_call_noop_ret_tail_raw" T:term "," bundle:term "," key:term "," b0:term "," hSubA:ident "," curA:term "," h0:ident : tactic => `(tactic| (
  revert $h0
  intro hT
  obtain ⟨_, _, hT⟩ := except_bind_ok hT
  obtain ⟨resDp2, hforDp2, hT⟩ := except_bind_ok hT
  have hSubDp2 : MonoState.RawSub $b0 resDp2.1 := by
    disc_places_rawSub_main $T, $bundle, ($key).env, $curA, $hSubA, hforDp2
  obtain ⟨rRet, hlpRet, hT⟩ := except_bind_ok hT
  have hSubRet := MonoState.RawSub.trans hSubDp2
    (lowerPlace?_rawSub $T $bundle ($key).env _ resDp2.1 rRet.2 rRet.1 _ _ _ hlpRet)
  rcases ite_except_elim hT with h1 | h1 <;> (
    obtain ⟨_, hmT, h1⟩ := except_bind_ok h1
    cases except_pure_ok_eq hmT
    cases except_pure_ok_eq h1
    exact hSubRet)))

local macro "poly_fn_call_noop_raw" T:term "," bundle:term "," key:term "," b0:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro h0
  split at h0
  · obtain ⟨_, _, h0⟩ := except_bind_ok h0
    obtain ⟨resDp1, hforDp1, h0⟩ := except_bind_ok h0
    have hSubDp1 : MonoState.RawSub $b0 resDp1.1 := by
      disc_places_rawSub_main $T, $bundle, ($key).env, $curIn, $hIn, hforDp1
    obtain ⟨rCore1, hlc1, h0⟩ := except_bind_ok h0
    have hSubA := MonoState.RawSub.trans hSubDp1
      (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp1.1 rCore1.2.2 rCore1.1 rCore1.2.1 _ _ _ _ hlc1)
    poly_fn_call_noop_ret_tail_raw $T, $bundle, $key, $b0, hSubA, rCore1.2.2, h0
  · poly_fn_call_noop_ret_tail_raw $T, $bundle, $key, $b0, $hIn, $curIn, h0))

local macro "poly_fn_call_noop_ret_tail_sub_wf" T:term "," bundle:term "," key:term "," pending:term "," st0:term "," hInA:ident "," curA:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfitStep:ident "," h0:ident : tactic => `(tactic| (
  revert $h0
  intro hT
  obtain ⟨_, _, hT⟩ := except_bind_ok hT
  obtain ⟨resDp2, hforDp2, hT⟩ := except_bind_ok hT
  obtain ⟨rRet, hlpRet, hT⟩ := except_bind_ok hT
  rcases ite_except_elim hT with h1 | h1 <;> (
    obtain ⟨_, hmT, h1⟩ := except_bind_ok h1
    cases except_pure_ok_eq hmT
    cases except_pure_ok_eq h1
    have hfitDp2 : MonoIdsFit resDp2.1 :=
      MonoIdsFit.of_rawSub (lowerPlace?_rawSub $T $bundle ($key).env _ resDp2.1 rRet.2 rRet.1 _ _ _ hlpRet) $hfitStep
    have hfitA : MonoIdsFit $curA :=
      MonoIdsFit.of_rawSub (disc_places_rawSub_lem $T $bundle ($key).env _ _ _ _ _ $curA _ _ (MonoState.RawSub.refl $curA) hforDp2) hfitDp2
    have hDp2 : MonoState.Sub $st0 resDp2.1 ∧ MonoState.WfPending $T $bundle $pending resDp2.1 := by
      disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st0, $curA, ($hInA hfitA).1, ($hInA hfitA).2, hfitDp2, $hOracle, $hEnvCyc, $hEnvNorm, hforDp2
    rcases lowerPlace?_sub_wf $T $bundle ($key).env _ resDp2.1 rRet.2 rRet.1 _ _ _ hDp2.2 $hfitStep $hOracle $hEnvCyc $hEnvNorm hlpRet
      with ⟨hR1, hR2⟩
    exact ⟨MonoState.Sub.trans hDp2.1 hR1, hR2⟩)))

local macro "poly_fn_call_noop_sub_wf" T:term "," bundle:term "," key:term "," pending:term "," st0:term "," hIn:ident "," curIn:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfitStep:ident "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro h0
  split at h0
  · obtain ⟨_, _, h0⟩ := except_bind_ok h0
    obtain ⟨resDp1, hforDp1, h0⟩ := except_bind_ok h0
    obtain ⟨rCore1, hlc1, h0⟩ := except_bind_ok h0
    have hInA : MonoIdsFit rCore1.2.2 → MonoState.Sub $st0 rCore1.2.2 ∧ MonoState.WfPending $T $bundle $pending rCore1.2.2 := fun hfitCore1 => by
      have hfitDp1 : MonoIdsFit resDp1.1 :=
        MonoIdsFit.of_rawSub (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp1.1 rCore1.2.2 rCore1.1 rCore1.2.1 _ _ _ _ hlc1) hfitCore1
      have hfitIn : MonoIdsFit $curIn :=
        MonoIdsFit.of_rawSub (disc_places_rawSub_lem $T $bundle ($key).env _ _ _ _ _ $curIn _ _ (MonoState.RawSub.refl $curIn) hforDp1) hfitDp1
      have hDp1 : MonoState.Sub $st0 resDp1.1 ∧ MonoState.WfPending $T $bundle $pending resDp1.1 := by
        disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st0, $curIn, ($hIn hfitIn).1, ($hIn hfitIn).2, hfitDp1, $hOracle, $hEnvCyc, $hEnvNorm, hforDp1
      rcases lowerPlaceCore?_sub_wf $T $bundle ($key).env _ resDp1.1 rCore1.2.2 rCore1.1 rCore1.2.1 _ _ _ _ hDp1.2 hfitCore1 $hOracle $hEnvCyc $hEnvNorm hlc1
        with ⟨hC1, hC2⟩
      exact ⟨MonoState.Sub.trans hDp1.1 hC1, hC2⟩
    poly_fn_call_noop_ret_tail_sub_wf $T, $bundle, $key, $pending, $st0, hInA, rCore1.2.2, $hOracle, $hEnvCyc, $hEnvNorm, $hfitStep, h0
  · poly_fn_call_noop_ret_tail_sub_wf $T, $bundle, $key, $pending, $st0, $hIn, $curIn, $hOracle, $hEnvCyc, $hEnvNorm, $hfitStep, h0))

local macro "poly_fn_blk_step_raw" T:term "," bundle:term "," key:term "," b0:term "," hp:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hblk
  obtain ⟨resIn, hforIn, hblk⟩ := except_bind_ok hblk
  have hIn : MonoState.RawSub $b0 resIn.1 :=
    list_forIn_except_inv _ _ resIn _ (fun q => MonoState.RawSub $b0 q.1) $hp
      (fun st_s _hmem q hq sstep hsstep => by
        rcases ite_except_elim hsstep with hs | hs
        · obtain ⟨_, _, hs⟩ := except_bind_ok hs
          obtain ⟨resDp, hforDp, hs⟩ := except_bind_ok hs
          have hDp : MonoState.RawSub $b0 resDp.1 := by
            disc_places_rawSub_main $T, $bundle, ($key).env, q.1, hq, hforDp
          split at hs
          · obtain ⟨mPt, _, hs⟩ := except_bind_ok hs
            split at hs
            · obtain ⟨w1, hlp1, hs⟩ := except_bind_ok hs
              split at hs
              · split at hs
                · obtain ⟨w2, hlp2, hs⟩ := except_bind_ok hs
                  obtain ⟨v, h1, hs⟩ := except_bind_ok hs
                  cases except_pure_ok_eq hs
                  cases except_pure_ok_eq h1
                  exact MonoState.RawSub.trans hDp
                    (MonoState.RawSub.trans
                      (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 w1.2 w1.1 _ _ _ hlp1)
                      (lowerPlace?_rawSub $T $bundle ($key).env _ w1.2 w2.2 w2.1 _ _ _ hlp2))
                · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                  cases except_pure_ok_eq hs
                  exact MonoState.RawSub.trans hDp
                    (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms)
              · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                cases except_pure_ok_eq hs
                exact MonoState.RawSub.trans hDp
                  (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms)
            · obtain ⟨w, hlp, hs⟩ := except_bind_ok hs
              split at hs <;> (
                obtain ⟨v, h1, hs⟩ := except_bind_ok hs
                cases except_pure_ok_eq hs
                cases except_pure_ok_eq h1
                exact MonoState.RawSub.trans hDp
                  (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 w.2 w.1 _ _ _ hlp))
          · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
            cases except_pure_ok_eq hs
            exact MonoState.RawSub.trans hDp
              (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms)
        · cases hs; exact hq)
      hforIn
  split at hblk
  · have hbRc := except_bind_ok hblk; clear hblk; obtain ⟨_, _, hblk⟩ := hbRc
    have hbNd := except_bind_ok hblk; clear hblk; obtain ⟨_, _, hblk⟩ := hbNd
    rcases ite_except_elim hblk with hblk | hblk
    · poly_fn_elide_some_place_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
    · try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
      split at hblk
      · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        split at hblk <;> try ((first | exact absurd hblk (throw_ok_false _ _) | exact absurd hblk (except_bind_throw_ok_false _ _ _)); done)
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
        rcases ite_except_elim hblk with hblk | hblk
        · poly_fn_drop_need_stage_tail_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
        · poly_fn_drop_no_stage_tail_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
      · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
        rcases ite_except_elim hblk with hblk | hblk
        · poly_fn_drop_need_stage_tail_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
        · poly_fn_drop_no_stage_tail_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
  · have hbRc := except_bind_ok hblk; clear hblk; obtain ⟨_, _, hblk⟩ := hbRc
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
    split at hblk
    · poly_fn_call_noop_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
    · poly_fn_elide_none_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk
  · poly_fn_elide_none_raw $T, $bundle, $key, $b0, hIn, resIn.1, hblk))

private theorem list_forIn_except_inv_fit_sep {α β : Type} (xs : List α) (init bFinal : β)
    (f : α → β → Except String (ForInStep β))
    (R : β → β → Prop) (hRefl : ∀ b, R b b) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (Fit : β → Prop) (hFitAnti : ∀ b1 b2, R b1 b2 → Fit b2 → Fit b1)
    (P : β → Prop)
    (hInit : P init)
    (hStepMono : ∀ a ∈ xs, ∀ b step, f a b = .ok step →
      match step with | .done b' => R b b' | .yield b' => R b b')
    (hStepP : ∀ a ∈ xs, ∀ b, P b → ∀ step, f a b = .ok step →
      (match step with | .done b' => Fit b' | .yield b' => Fit b') →
      match step with | .done b' => P b' | .yield b' => P b')
    (hFitFinal : Fit bFinal)
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    P bFinal :=
  list_forIn_except_inv_fit xs init bFinal f R hRefl hTrans Fit hFitAnti P hInit hStepMono
    (fun a ha b hb step hs => by cases step <;> exact hStepP a ha b hb _ hs)
    hFitFinal hRun

def PolyFunction.localIdsFit (pf : PolyFunction) : Bool :=
  decide (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) + 2 * pf.blocks.length < UInt32.size)

def BundleLocalIdsFit (bundle : PolyBundle) : Prop :=
  bundle.functions.toList.all PolyFunction.localIdsFit = true

private theorem PolyFunction.localIdsFit_of_findFun? {bundle : PolyBundle} {id : Nat} {pf : PolyFunction}
    (hLoc : BundleLocalIdsFit bundle) (hf : findFun? bundle id = .ok pf) :
    PolyFunction.localIdsFit pf = true := by
  unfold findFun? at hf
  split at hf
  · cases hf
    have hmem : pf ∈ bundle.functions.toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some ‹_›)
    exact List.all_eq_true.mp hLoc pf hmem
  · cases hf

private theorem foldl_max_ge (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem foldl_max_pair_ge (xs : List (Nat × PolyTyId)) (init : Nat) :
    init ≤ xs.foldl (fun m p => max m p.1) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left init x.1) (ih (max init x.1))

private theorem forIn_blocks_ret_get_eq {α β : Type} (xs : List α) (init bFinal : β)
    (f : α → β → Except String (ForInStep β))
    (nl : β → Nat) (loc : β → SpecMap LocalName Ty)
    (hStep : ∀ a ∈ xs, ∀ b step, f a b = .ok step →
      ∃ b', step = .yield b' ∧ nl b ≤ nl b' ∧ nl b' ≤ nl b + 2 ∧
        (∀ k < nl b, nl b' < UInt32.size → (loc b').get ⟨mkName k⟩ = (loc b).get ⟨mkName k⟩))
    (ret : Nat) (hRetLt : ret < nl init)
    (hBound : nl init + 2 * xs.length < UInt32.size)
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    (loc bFinal).get ⟨mkName ret⟩ = (loc init).get ⟨mkName ret⟩ := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun; rfl
  | cons a as ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hRun⟩ := except_bind_ok hRun
    obtain ⟨b', rfl, hle, hstepLe, hgetEq⟩ := hStep a (List.mem_cons_self ..) init step hstep
    dsimp only at hRun
    have hBound' : nl b' + 2 * as.length < UInt32.size := by
      simp only [List.length_cons] at hBound; omega
    have ih' := ih b' (fun x hx => hStep x (List.mem_cons_of_mem _ hx))
      (Nat.lt_of_lt_of_le hRetLt hle) hBound' hRun
    rw [ih']
    exact hgetEq ret hRetLt (by omega)

local macro "poly_fn_nl_unchanged" : tactic => `(tactic| (
  intro h0
  try dsimp (config := { iota := false, proj := false, decide := false }) only at h0
  obtain ⟨_, _, h0⟩ := except_bind_ok h0
  obtain ⟨_, _, h0⟩ := except_bind_ok h0
  obtain ⟨_, _, h0⟩ := except_bind_ok h0
  first | (cases except_pure_ok_eq h0) | (obtain ⟨_, _, h0⟩ := except_bind_ok h0; cases except_pure_ok_eq h0)
  refine ⟨_, rfl, ?_, ?_, fun _ _ _ => rfl⟩
  · try dsimp only; omega
  · try dsimp only; omega))

local macro "poly_fn_drop_need_stage_nl" T:term : tactic => `(tactic| (
  intro hs0
  obtain ⟨mTy, _, hs0⟩ := except_bind_ok hs0
  cases hlay : mTy.layout? $T with
  | none => rw [hlay] at hs0; cases hs0
  | some lay =>
    cases lay with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hs0; cases hs0
    | Sized _ _ =>
      rw [hlay] at hs0
      try dsimp (config := { zeta := false }) only at hs0
      try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
      split at hs0 <;> (
        obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
        obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
        obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
        obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
        split at hs0 <;> (
          obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
          obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
          first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
          refine ⟨_, rfl, ?_, ?_, fun k hk hlt => ?_⟩
          · try dsimp only; omega
          · try dsimp only; omega
          · try dsimp only at hlt
            rw [specMap_get_insert_ne _ (localName_mkName_ne (by omega) (by omega) (by omega))]
            exact specMap_get_insert_ne _ (localName_mkName_ne (by omega) (by omega) (by omega)) _))))

local macro "poly_fn_drop_no_stage_nl" : tactic => `(tactic| (
  intro hs0
  obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
  obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
  obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
  obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
  try dsimp (config := { iota := false, proj := false, decide := false }) only at hs0
  split at hs0 <;> (
    obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
    obtain ⟨_, _, hs0⟩ := except_bind_ok hs0
    first | (cases except_pure_ok_eq hs0) | (obtain ⟨_, _, hs0⟩ := except_bind_ok hs0; cases except_pure_ok_eq hs0)
    refine ⟨_, rfl, ?_, ?_, fun k hk hlt => ?_⟩
    · try dsimp only; omega
    · try dsimp only; omega
    · try dsimp only at hlt
      exact specMap_get_insert_ne _ (localName_mkName_ne (by omega) (by omega) (by omega)) _)))

local macro "poly_fn_blk_step_nl" T:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hblk
  obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
  split at hblk
  · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
    obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
    rcases ite_except_elim hblk with hblk | hblk
    · revert hblk; poly_fn_nl_unchanged
    · try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
      split at hblk
      · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        split at hblk <;> try ((first | exact absurd hblk (throw_ok_false _ _) | exact absurd hblk (except_bind_throw_ok_false _ _ _)); done)
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
        rcases ite_except_elim hblk with hblk | hblk
        · revert hblk; poly_fn_drop_need_stage_nl $T
        · revert hblk; poly_fn_drop_no_stage_nl
      · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
        rcases ite_except_elim hblk with hblk | hblk
        · revert hblk; poly_fn_drop_need_stage_nl $T
        · revert hblk; poly_fn_drop_no_stage_nl
  · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hblk
    split at hblk
    · split at hblk
      · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        rcases ite_except_elim hblk with h1 | h1 <;> (
          obtain ⟨_, hmT, h1⟩ := except_bind_ok h1
          cases except_pure_ok_eq hmT
          cases except_pure_ok_eq h1
          refine ⟨_, rfl, ?_, ?_, fun _ _ _ => rfl⟩ <;> (try dsimp only; omega))
      · obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        obtain ⟨_, _, hblk⟩ := except_bind_ok hblk
        rcases ite_except_elim hblk with h1 | h1 <;> (
          obtain ⟨_, hmT, h1⟩ := except_bind_ok h1
          cases except_pure_ok_eq hmT
          cases except_pure_ok_eq h1
          refine ⟨_, rfl, ?_, ?_, fun _ _ _ => rfl⟩ <;> (try dsimp only; omega))
    · revert hblk; poly_fn_nl_unchanged
  · revert hblk; poly_fn_nl_unchanged))

local macro "poly_fn_blk_loop_sub_wf" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," pending:term "," st:term "," hcur0:term "," hfit:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfunIn:term "," hforLocals:ident "," hLocFit:ident : tactic => `(tactic| (
  intro h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨resOuter, hforOuter, hret⟩ := except_bind_ok h
  have hfitOuter : MonoIdsFit resOuter.2.1 := by
    by_cases hck : (($pfun).constInitKind == .ConstOrPromoted) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hck)] at hret
      try dsimp (config := { iota := false, proj := false, decide := false }) only at hret
      split at hret <;> try (first | cases hret | (obtain ⟨_, hth, _⟩ := except_bind_ok hret; exact absurd hth (throw_ok_false _ _)); done)
      obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hc, hfin⟩ := except_bind_ok hret
      try dsimp (config := { iota := false, proj := false, decide := false }) only at hfin
      have hfin' := except_pure_ok_eq hfin; cases hfin'
      exact MonoIdsFit.of_rawSub
        (ensureConstInitCache?_rawSub $T $pfun $key _ resOuter.2.1 cur1 retBufName flagName lockName hc) $hfit
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hck)] at hret
      try dsimp (config := { iota := false, proj := false, decide := false }) only at hret
      cases except_pure_ok_eq hret; exact $hfit
  have hloop : MonoState.Sub $st resOuter.2.1 ∧ MonoState.WfPending $T $bundle $pending resOuter.2.1 := by
    refine list_forIn_except_inv_fit_sep ($pfun).blocks _ resOuter _
      (fun b1 b2 => MonoState.RawSub b1.2.1 b2.2.1)
      (fun b => MonoState.RawSub.refl b.2.1)
      (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun b => MonoIdsFit b.2.1)
      (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
      (fun b => MonoState.Sub $st b.2.1 ∧ MonoState.WfPending $T $bundle $pending b.2.1)
      (by first | exact $hcur0 | exact addWarning_sub_wf_step _ $hcur0)
      (fun x _ b step hstep => by
        try dsimp (config := { zeta := false }) only at hstep
        poly_fn_blk_step_raw $T, $bundle, $key, b.2.1, (MonoState.RawSub.refl b.2.1), hstep)
      (fun x _ b ⟨hsubB, hwfB⟩ step hstep => by
        intro hfitStep
        obtain ⟨resIn, hforIn, hstep⟩ := except_bind_ok hstep
        have hIn_raw : ∀ hfitIn : MonoIdsFit resIn.1,
            MonoState.Sub $st resIn.1 ∧ MonoState.WfPending $T $bundle $pending resIn.1 := fun hfitIn =>
          list_forIn_except_inv_fit_sep x.2.statements (b.2.1, []) resIn _
            (fun q1 q2 => MonoState.RawSub q1.1 q2.1)
            (fun q => MonoState.RawSub.refl q.1)
            (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
            (fun q => MonoIdsFit q.1)
            (fun q1 q2 hr hf => MonoIdsFit.of_rawSub hr hf)
            (fun q => MonoState.Sub $st q.1 ∧ MonoState.WfPending $T $bundle $pending q.1)
            ⟨hsubB, hwfB⟩
            (fun st_s _ q stepS hsstep => by
              rcases ite_except_elim hsstep with hs | hs
              · obtain ⟨_, _, hs⟩ := except_bind_ok hs
                obtain ⟨resDp, hforDp, hs⟩ := except_bind_ok hs
                have hDp : MonoState.RawSub q.1 resDp.1 := by
                  disc_places_rawSub_main $T, $bundle, ($key).env, q.1, (MonoState.RawSub.refl q.1), hforDp
                split at hs
                · obtain ⟨mPt, _, hs⟩ := except_bind_ok hs
                  split at hs
                  · obtain ⟨w1, hlp1, hs⟩ := except_bind_ok hs
                    split at hs
                    · split at hs
                      · obtain ⟨w2, hlp2, hs⟩ := except_bind_ok hs
                        obtain ⟨v, h1, hs⟩ := except_bind_ok hs
                        cases except_pure_ok_eq hs
                        cases except_pure_ok_eq h1
                        exact MonoState.RawSub.trans hDp
                          (MonoState.RawSub.trans
                            (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 w1.2 w1.1 _ _ _ hlp1)
                            (lowerPlace?_rawSub $T $bundle ($key).env _ w1.2 w2.2 w2.1 _ _ _ hlp2))
                      · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                        cases except_pure_ok_eq hs
                        exact MonoState.RawSub.trans hDp
                          (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms)
                    · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                      cases except_pure_ok_eq hs
                      exact MonoState.RawSub.trans hDp
                        (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms)
                  · obtain ⟨w, hlp, hs⟩ := except_bind_ok hs
                    split at hs <;> (
                      obtain ⟨v, h1, hs⟩ := except_bind_ok hs
                      cases except_pure_ok_eq hs
                      cases except_pure_ok_eq h1
                      exact MonoState.RawSub.trans hDp
                        (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 w.2 w.1 _ _ _ hlp))
                · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                  cases except_pure_ok_eq hs
                  exact MonoState.RawSub.trans hDp
                    (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms)
              · cases hs; exact MonoState.RawSub.refl q.1)
            (fun st_s _ q ⟨hqSub, hqWf⟩ stepS hsstep => by
              intro hfitS
              rcases ite_except_elim hsstep with hs | hs
              · obtain ⟨_, _, hs⟩ := except_bind_ok hs
                obtain ⟨resDp, hforDp, hs⟩ := except_bind_ok hs
                split at hs
                · obtain ⟨mPt, _, hs⟩ := except_bind_ok hs
                  split at hs
                  · obtain ⟨w1, hlp1, hs⟩ := except_bind_ok hs
                    split at hs
                    · split at hs
                      · obtain ⟨w2, hlp2, hs⟩ := except_bind_ok hs
                        obtain ⟨v, h1, hs⟩ := except_bind_ok hs
                        cases except_pure_ok_eq hs
                        cases except_pure_ok_eq h1
                        have hfitW1 : MonoIdsFit w1.2 :=
                          MonoIdsFit.of_rawSub (lowerPlace?_rawSub $T $bundle ($key).env _ w1.2 w2.2 w2.1 _ _ _ hlp2) hfitS
                        have hfitDp : MonoIdsFit resDp.1 :=
                          MonoIdsFit.of_rawSub (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 w1.2 w1.1 _ _ _ hlp1) hfitW1
                        have hDp : MonoState.Sub $st resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
                          disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st, q.1, hqSub, hqWf, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
                        rcases lowerPlace?_sub_wf $T $bundle ($key).env _ resDp.1 w1.2 w1.1 _ _ _ hDp.2 hfitW1 $hOracle $hEnvCyc $hEnvNorm hlp1 with ⟨hs1, hwf1⟩
                        rcases lowerPlace?_sub_wf $T $bundle ($key).env _ w1.2 w2.2 w2.1 _ _ _ hwf1 hfitS $hOracle $hEnvCyc $hEnvNorm hlp2 with ⟨hs2, hwf2⟩
                        exact ⟨MonoState.Sub.trans hDp.1 (MonoState.Sub.trans hs1 hs2), hwf2⟩
                      · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                        cases except_pure_ok_eq hs
                        have hfitDp : MonoIdsFit resDp.1 :=
                          MonoIdsFit.of_rawSub (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms) hfitS
                        have hDp : MonoState.Sub $st resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
                          disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st, q.1, hqSub, hqWf, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
                        rcases lowerStmt?_sub_wf $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hDp.2 hfitS $hOracle $hEnvCyc $hEnvNorm hms with ⟨hs1, hwf1⟩
                        exact ⟨MonoState.Sub.trans hDp.1 hs1, hwf1⟩
                    · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                      cases except_pure_ok_eq hs
                      have hfitDp : MonoIdsFit resDp.1 :=
                        MonoIdsFit.of_rawSub (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms) hfitS
                      have hDp : MonoState.Sub $st resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
                        disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st, q.1, hqSub, hqWf, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
                      rcases lowerStmt?_sub_wf $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hDp.2 hfitS $hOracle $hEnvCyc $hEnvNorm hms with ⟨hs1, hwf1⟩
                      exact ⟨MonoState.Sub.trans hDp.1 hs1, hwf1⟩
                  · obtain ⟨w, hlp, hs⟩ := except_bind_ok hs
                    split at hs <;> (
                      obtain ⟨v, h1, hs⟩ := except_bind_ok hs
                      cases except_pure_ok_eq hs
                      cases except_pure_ok_eq h1
                      have hfitDp : MonoIdsFit resDp.1 :=
                        MonoIdsFit.of_rawSub (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 w.2 w.1 _ _ _ hlp) hfitS
                      have hDp : MonoState.Sub $st resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
                        disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st, q.1, hqSub, hqWf, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
                      rcases lowerPlace?_sub_wf $T $bundle ($key).env _ resDp.1 w.2 w.1 _ _ _ hDp.2 hfitS $hOracle $hEnvCyc $hEnvNorm hlp with ⟨hs1, hwf1⟩
                      exact ⟨MonoState.Sub.trans hDp.1 hs1, hwf1⟩)
                · obtain ⟨v, hms, hs⟩ := except_bind_ok hs
                  cases except_pure_ok_eq hs
                  have hfitDp : MonoIdsFit resDp.1 :=
                    MonoIdsFit.of_rawSub (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hms) hfitS
                  have hDp : MonoState.Sub $st resDp.1 ∧ MonoState.WfPending $T $bundle $pending resDp.1 := by
                    disc_places_sub_wf $T, $bundle, ($key).env, $pending, $st, q.1, hqSub, hqWf, hfitDp, $hOracle, $hEnvCyc, $hEnvNorm, hforDp
                  rcases lowerStmt?_sub_wf $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hDp.2 hfitS $hOracle $hEnvCyc $hEnvNorm hms with ⟨hs1, hwf1⟩
                  exact ⟨MonoState.Sub.trans hDp.1 hs1, hwf1⟩
              · cases hs; exact ⟨hqSub, hqWf⟩)
            hfitIn hforIn
        split at hstep
        · have hbRc := except_bind_ok hstep; clear hstep; obtain ⟨rc, hrc, hstep⟩ := hbRc
          have hRcCyc : ∀ k, rc = .mono k → EnvNoCycleStubs k.env := fun k hk =>
            (resolveCalleeFull?_mono_noCycleStubs_norm $T $bundle $hOracle ($key).env $hEnvCyc $hEnvNorm _ k (hk ▸ hrc)).1
          have hRcNorm : ∀ k, rc = .mono k → EnvDynKeysNorm k.env := fun k hk =>
            (resolveCalleeFull?_mono_noCycleStubs_norm $T $bundle $hOracle ($key).env $hEnvCyc $hEnvNorm _ k (hk ▸ hrc)).2
          have hbNd := except_bind_ok hstep; clear hstep; obtain ⟨_, _, hstep⟩ := hbNd
          rcases ite_except_elim hstep with hstep | hstep
          · have hIn := fun hf => hIn_raw hf
            poly_fn_elide_some_place_sub_wf $T, $bundle, $key, $pending, $st, hIn, resIn.1, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
          · try dsimp (config := { iota := false, proj := false, decide := false }) only at hstep
            split at hstep
            · obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
              split at hstep <;> try ((first | exact absurd hstep (throw_ok_false _ _) | exact absurd hstep (except_bind_throw_ok_false _ _ _)); done)
              obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
              try dsimp (config := { iota := false, proj := false, decide := false }) only at hstep
              rcases ite_except_elim hstep with hstep | hstep
              · poly_fn_drop_need_stage_tail_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, hRcCyc, hRcNorm, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
              · poly_fn_drop_no_stage_tail_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, hRcCyc, hRcNorm, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
            · obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
              try dsimp (config := { iota := false, proj := false, decide := false }) only at hstep
              rcases ite_except_elim hstep with hstep | hstep
              · poly_fn_drop_need_stage_tail_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, hRcCyc, hRcNorm, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
              · poly_fn_drop_no_stage_tail_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, hRcCyc, hRcNorm, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
        · have hbRc := except_bind_ok hstep; clear hstep; obtain ⟨_, _, hstep⟩ := hbRc
          try dsimp (config := { iota := false, proj := false, decide := false }) only at hstep
          split at hstep
          · poly_fn_call_noop_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
          · poly_fn_elide_none_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep
        · poly_fn_elide_none_sub_wf $T, $bundle, $key, $pending, $st, hIn_raw, resIn.1, $hOracle, $hEnvCyc, $hEnvNorm, hfitStep, hstep)
      hfitOuter hforOuter
  by_cases hck : (($pfun).constInitKind == .ConstOrPromoted) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hck)] at hret
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hret
    split at hret <;> try (first | cases hret | (obtain ⟨_, hth, _⟩ := except_bind_ok hret; exact absurd hth (throw_ok_false _ _)); done)
    rename_i retTy hget
    obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hc, hfin⟩ := except_bind_ok hret
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hfin
    have hfin' := except_pure_ok_eq hfin; cases hfin'
    have hLocFit' : 1 + ($pfun).locals.foldl (fun m p => max m p.1) (($pfun).args.foldl max ($pfun).ret) +
        2 * ($pfun).blocks.length < UInt32.size := by
      have hLocFit0 := $hLocFit
      unfold PolyFunction.localIdsFit at hLocFit0
      exact of_decide_eq_true hLocFit0
    have hRetLt : ($pfun).ret <
        1 + ($pfun).locals.foldl (fun m p => max m p.1) (($pfun).args.foldl max ($pfun).ret) := by
      have h1 := foldl_max_ge ($pfun).args ($pfun).ret
      have h2 := foldl_max_pair_ge ($pfun).locals (($pfun).args.foldl max ($pfun).ret)
      omega
    have hgetBaseEq : resOuter.1.get ⟨mkName ($pfun).ret⟩ = ($localsMap).get ⟨mkName ($pfun).ret⟩ :=
      forIn_blocks_ret_get_eq ($pfun).blocks _ resOuter _
        (fun b => b.2.2.1) (fun b => b.1)
        (fun x _ b step hstep => by
          try dsimp (config := { zeta := false }) only at hstep
          poly_fn_blk_step_nl $T, hstep)
        ($pfun).ret hRetLt hLocFit' hforOuter
    have hgetBase : ($localsMap).get ⟨mkName ($pfun).ret⟩ = some retTy := hgetBaseEq.symm.trans hget
    have hfunRet := localsMap_find_ret_eq
      (fun _ _ _ hs => by
        obtain ⟨r, hr, hs'⟩ := except_bind_ok hs
        split at hs' <;> (have hs'' := except_pure_ok_eq hs'; cases hs''; exact ⟨r, _, rfl, hr, rfl⟩))
      $hfunIn $hforLocals hgetBase
    rcases ensureConstInitCache?_sub_wf $T $bundle $pfun $key _ resOuter.2.1 cur1 retBufName flagName lockName hloop.2 $hfit $hEnvCyc $hEnvNorm hfunRet hc
      with ⟨hsTail, hwfTail⟩
    exact ⟨MonoState.Sub.trans hloop.1 hsTail, hwfTail⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hck)] at hret
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hret
    cases except_pure_ok_eq hret
    exact hloop))

local macro "poly_fn_taint_body_sub_wf" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," pending:term "," st:term "," fn:term "," st':term "," hcur0:term "," hfit:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfunIn:term "," hforLocals:ident "," hLocFit:ident : tactic => `(tactic| (
  intro h
  extract_lets (config := { onlyGivenNames := true, underBinder := false }) nr jp at h
  have hJoin : ∀ (c : MonoState) (nr' : Std.HashSet Nat),
      (MonoState.Sub $st c ∧ MonoState.WfPending $T $bundle $pending c) →
      jp () c nr' = .ok ($fn, $st') →
      MonoState.Sub $st $st' ∧ MonoState.WfPending $T $bundle $pending $st' := by
    intro c nr' hcurC hJ
    dsimp (config := { zeta := false, zetaDelta := false }) only [jp] at hJ
    revert hJ
    poly_fn_blk_loop_sub_wf $T, $bundle, $pfun, $key, $localsMap, $pending, $st, hcurC, $hfit, $hOracle, $hEnvCyc, $hEnvNorm, $hfunIn, $hforLocals, $hLocFit
  by_cases hCyc : (!($key).cyclicGids.isEmpty || !($key).cyclicNoRetagArgs.isEmpty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCyc)] at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨loopRes, _, h⟩ := except_bind_ok h
    by_cases hConv : (!loopRes.2) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hConv)] at h
      obtain ⟨_, hth, _⟩ := except_bind_ok h
      exact absurd hth (throw_ok_false _ _)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hConv)] at h
      by_cases hEmpty : (!loopRes.1.isEmpty) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hEmpty)] at h
        exact hJoin _ _ (addWarning_sub_wf_step _ $hcur0) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hEmpty)] at h
        exact hJoin _ _ $hcur0 h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCyc)] at h
    exact hJoin _ _ $hcur0 h))

private theorem ite_bind_except_ok {α β : Type} {c : Prop} [Decidable c]
    {a b : Except String α} {k : α → Except String β} {r : β}
    (h : (if c then a >>= k else b >>= k) = .ok r) :
    ∃ x, (if c then a = .ok x else b = .ok x) ∧ k x = .ok r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    rcases except_bind_ok h with ⟨x, hx, hk⟩
    exact ⟨x, by simp [hc, hx], hk⟩
  · simp only [hc, ↓reduceIte] at h
    rcases except_bind_ok h with ⟨x, hx, hk⟩
    exact ⟨x, by simp [hc, hx], hk⟩

local macro "poly_fn_taint_and_blk_loop_sub_wf" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," pending:term "," st:term "," fn:term "," st':term "," hcur0:ident "," hfit:term "," hOracle:term "," hEnvCyc:term "," hEnvNorm:term "," hfunIn:term "," hforLocals:ident "," hLocFit:ident : tactic => `(tactic| (
  intro h
  obtain ⟨cyclicGraph?, _, h⟩ := ite_bind_except_ok h
  try dsimp (config := { zeta := false }) only at h
  revert h
  poly_fn_taint_body_sub_wf $T, $bundle, $pfun, $key, $localsMap, $pending, $st, $fn, $st', $hcur0, $hfit, $hOracle, $hEnvCyc, $hEnvNorm, $hfunIn, $hforLocals, $hLocFit))

private theorem list_foldl_sub_wf {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {α : Type} (xs : List α)
    (f : MonoState → α → MonoState)
    (hf : ∀ s a, MonoState.WfPending T bundle pending s →
      MonoState.Sub s (f s a) ∧ MonoState.WfPending T bundle pending (f s a))
    (init : MonoState) (hinit : MonoState.WfPending T bundle pending init) :
    MonoState.Sub init (xs.foldl f init) ∧ MonoState.WfPending T bundle pending (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact ⟨MonoState.Sub.refl init, hinit⟩
  | cons x xs ih =>
    have h1 := hf init x hinit
    have h2 := ih (f init x) h1.2
    exact ⟨MonoState.Sub.trans h1.1 h2.1, h2.2⟩

private theorem list_foldl_sub_wf_step {T : Type} [Target T] {bundle : PolyBundle}
    {pending : List VTableName} {α : Type} (xs : List α)
    (f : MonoState → α → MonoState)
    (hf : ∀ s a, MonoState.WfPending T bundle pending s →
      MonoState.Sub s (f s a) ∧ MonoState.WfPending T bundle pending (f s a))
    {s0 init : MonoState}
    (h1 : MonoState.Sub s0 init ∧ MonoState.WfPending T bundle pending init) :
    MonoState.Sub s0 (xs.foldl f init) ∧ MonoState.WfPending T bundle pending (xs.foldl f init) :=
  let h2 := list_foldl_sub_wf xs f hf init h1.2
  ⟨MonoState.Sub.trans h1.1 h2.1, h2.2⟩

local macro "prove_poly_fn_locals_sub_wf" T:term "," bundle:term "," pending:term "," st:term "," resLocals:term "," hwf:term "," hforLocals:ident : tactic => `(tactic| (
  exact list_forIn_except_inv _ _ $resLocals _
    (fun p => MonoState.Sub $st p.2.2 ∧ MonoState.WfPending $T $bundle $pending p.2.2)
    ⟨MonoState.Sub.refl $st, $hwf⟩
    (fun x _hx p ⟨hpSub, hpWf⟩ step hstep => by
      try dsimp only at hstep
      obtain ⟨mTy, _, hstep⟩ := except_bind_ok hstep
      split at hstep <;> ·
        cases hstep
        dsimp only
        let P (a b : MonoState) : Prop := MonoState.Sub a b ∧ MonoState.WfPending $T $bundle $pending b
        suffices hstep' : P p.2.2 _ from ⟨MonoState.Sub.trans hpSub hstep'.1, hstep'.2⟩
        revert hpWf
        generalize (8 : Nat) = fuel
        generalize x.snd = pid
        generalize p.2.2 = s0
        revert pid s0
        induction fuel with
        | zero =>
          intro pid s0 hpWf
          conv => rhs; whnf
          exact ⟨MonoState.Sub.refl s0, hpWf⟩
        | succ fuel' ih =>
          intro pid s0 hpWf
          conv => rhs; whnf
          split
          · exact ⟨MonoState.Sub.refl s0, hpWf⟩
          · split
            all_goals try exact ⟨MonoState.Sub.refl s0, hpWf⟩
            all_goals try exact ih _ s0 hpWf
            · rename_i pt alloc? _
              have h1 := ih pt s0 hpWf
              cases alloc? with
              | none => exact h1
              | some a =>
                have h2 := ih a _ h1.2
                exact ⟨MonoState.Sub.trans h1.1 h2.1, h2.2⟩
            · rename_i declId tArgs _ _ _
              refine list_foldl_sub_wf_step tArgs _ (fun s t hs => ih t s hs) ?_
              split
              · split
                · exact addWarning_sub_wf s0 _ hpWf
                · exact ⟨MonoState.Sub.refl s0, hpWf⟩
              · exact ⟨MonoState.Sub.refl s0, hpWf⟩)
    $hforLocals))

private theorem staticInitBuf_env_wf (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle)
    {tArgs : List PolyTyId} {trArgs : List TraitRefId}
    {iTys : List ResolvedTy} {iConsts : List Int}
    {iTrs : List ResolvedTraitRef} {iTrParents : List TraitParentWitness}
    (hTys : tArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true) = Except.ok iTys)
    (hTrs : resolveTraitRefsWithParents? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } trArgs = Except.ok (iTrs, iTrParents)) :
    EnvNoCycleStubs { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents } ∧
    EnvDynKeysNorm { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents } :=
  env_noCycle_norm_of_withParents T bundle hOracle
    { tyArgs := [], constArgs := [], traitArgs := [] } EnvNoCycleStubs.empty EnvDynKeysNorm.empty iConsts hTys hTrs

local macro "fast_close_static_init_buf_raw" s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact MonoState.RawSub.refl $s0
  all_goals
    cases hBuf
    exact {
      MonoState.RawSub.refl $s0 with
      nextProm_le := by dsimp only; omega
      staticInitData_ext := ⟨[(_, _, _)], rfl⟩
      promoted_ext := ⟨[_, _], rfl⟩
      promoted_new := fun p hp => by
        dsimp only at hp ⊢
        simp only [List.mem_cons] at hp
        rcases hp with h0 | h0 | hp
        · exact Or.inr ⟨($s0).nextPromotedGlobalId, Nat.le_refl _, by omega, congrArg Prod.fst h0⟩
        · exact Or.inr ⟨($s0).nextPromotedGlobalId + 1, Nat.le_succ _, by omega, congrArg Prod.fst h0⟩
        · exact Or.inl hp
    }))

local macro "fast_close_static_init_entry_raw" s0:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  obtain ⟨resBuf, hBuf, hEntry⟩ := except_bind_ok hEntry
  have hEntry' := except_pure_ok_eq hEntry; cases hEntry'
  refine MonoState.RawSub.trans ?_ (internInst_rawSub resBuf.2.2.2.2.2.2 _)
  revert hBuf; fast_close_static_init_buf_raw $s0))

local macro "fast_close_static_init_entries_forIn_raw" xs:term "," initSt:term "," res:term "," hfor:ident : tactic => `(tactic| (
  refine list_forIn_except_inv $xs ($initSt, []) $res _
    (fun p => MonoState.RawSub $initSt p.1)
    (MonoState.RawSub.refl $initSt)
    (fun x _ p hp step hstep => by
      obtain ⟨resEntry, hEntry, hstep⟩ := except_bind_ok hstep
      have hstep' := except_pure_ok_eq hstep; cases hstep'
      refine MonoState.RawSub.trans hp ?_
      revert hEntry; close_static_init_entry_raw p.1)
    $hfor))

local macro "fast_close_static_init_buf_sub_wf" T:term "," bundle:term "," s0:term "," hwf:term "," hfit:term "," hOracle:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact ⟨⟨⟨MonoState.Sub.refl $s0, $hwf⟩, rfl⟩, staticInitBuf_env_wf $T $bundle $hOracle ‹_› ‹_›⟩
  all_goals
    cases hBuf
    exact ⟨⟨staticInitBuf_insert_sub_wf $T $bundle $s0 _ _ _ $hwf ‹_› ‹_› ‹_› (by first | rw [ite_eq_left ‹_›] | rw [ite_eq_right ‹_›]) ‹_› $hfit, rfl⟩,
      staticInitBuf_env_wf $T $bundle $hOracle ‹_› ‹_›⟩))

local macro "fast_close_static_init_entry_sub_wf" T:term "," bundle:term "," pending:term "," s0:term "," sInit:term "," hwf:term "," hEqAddr:term "," hfit:term "," hOracle:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  obtain ⟨resBuf, hBuf, hEntry⟩ := except_bind_ok hEntry
  suffices hAbs : ∀ (e : StaticInitEntry) (cg : List Nat) (r : StaticInitEntry × MonoState),
      Except.pure (e, (internInst resBuf.2.2.2.2.2.2
        { funId := resBuf.2.2.1, env := resBuf.2.2.2.1, inStaticInit := true, cyclicGids := cg }).2) = .ok r →
      MonoIdsFit r.2 →
      MonoState.Sub $s0 r.2 ∧ MonoState.WfPending $T $bundle $pending r.2 ∧ r.2.staticInitAddrs = ($sInit).staticInitAddrs from
    hAbs _ _ _ hEntry $hfit
  intro e cg r hEntry' hfitR
  have hEntry'' := except_pure_ok_eq hEntry'; cases hEntry''
  have hfitBuf : MonoIdsFit resBuf.2.2.2.2.2.2 :=
    MonoIdsFit.of_rawSub (internInst_rawSub resBuf.2.2.2.2.2.2 _) hfitR
  have hBufAll : ((MonoState.Sub $s0 resBuf.2.2.2.2.2.2 ∧ MonoState.WfPending $T $bundle $pending resBuf.2.2.2.2.2.2) ∧
      resBuf.2.2.2.2.2.2.staticInitAddrs = ($s0).staticInitAddrs) ∧
      EnvNoCycleStubs resBuf.2.2.2.1 ∧ EnvDynKeysNorm resBuf.2.2.2.1 := by
    revert hBuf; fast_close_static_init_buf_sub_wf $T, $bundle, $s0, $hwf, hfitBuf, $hOracle
  have hBufSubWf : (MonoState.Sub $s0 resBuf.2.2.2.2.2.2 ∧ MonoState.WfPending $T $bundle $pending resBuf.2.2.2.2.2.2) ∧
      resBuf.2.2.2.2.2.2.staticInitAddrs = ($sInit).staticInitAddrs :=
    ⟨hBufAll.1.1, hBufAll.1.2.trans $hEqAddr⟩
  exact staticInitEntry_finish_sub_wf _ hBufSubWf hfitR hBufAll.2.1 hBufAll.2.2))

local macro "fast_close_static_init_entries_forIn_sub_wf" T:term "," bundle:term "," pending:term "," xs:term "," initSt:term "," res:term "," hwfInit:term "," hfitRes:term "," hOracle:term "," hfor:ident : tactic => `(tactic| (
  refine list_forIn_except_inv_fit $xs ($initSt, []) $res _
    (fun p1 p2 => MonoState.RawSub p1.1 p2.1)
    (fun p => MonoState.RawSub.refl p.1)
    (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
    (fun p => MonoIdsFit p.1)
    (fun p1 p2 hr hf => MonoIdsFit.of_rawSub hr hf)
    (fun p => MonoState.Sub $initSt p.1 ∧ MonoState.WfPending $T $bundle $pending p.1 ∧ p.1.staticInitAddrs = ($initSt).staticInitAddrs)
    ⟨MonoState.Sub.refl $initSt, $hwfInit, rfl⟩
    (fun x _ p step hstep => by
      obtain ⟨resEntry, hEntry, hstep⟩ := except_bind_ok hstep
      have hstep' := except_pure_ok_eq hstep; cases hstep'
      revert hEntry; close_static_init_entry_raw p.1)
    (fun x _ p ⟨hpSub, hpWf, hpAddr⟩ step hstep => by
      obtain ⟨resEntry, hEntry, hstep⟩ := except_bind_ok hstep
      have hstep' := except_pure_ok_eq hstep; cases hstep'
      intro hfitS
      suffices h1 : MonoState.Sub p.1 resEntry.2 ∧ MonoState.WfPending $T $bundle $pending resEntry.2 ∧
          resEntry.2.staticInitAddrs = ($initSt).staticInitAddrs from
        ⟨MonoState.Sub.trans hpSub h1.1, h1.2.1, h1.2.2⟩
      clear hpSub
      revert hEntry
      fast_close_static_init_entry_sub_wf $T, $bundle, $pending, p.1, $initSt, hpWf, hpAddr, hfitS, $hOracle)
    $hfitRes $hfor))

private theorem instantiatePolyFunction?_const_outer_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs key.env) (hEnvNorm : EnvDynKeysNorm key.env)
    (hfunIn : findFun? bundle key.funId = .ok pfun)
    (hsp : pfun.specialOp? = none)
    (houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  have hloc : MonoState.Sub st resLocals.2.2 ∧ MonoState.WfPending T bundle pending resLocals.2.2 := by
    prove_poly_fn_locals_sub_wf T, bundle, pending, st, resLocals, hwf, hforLocals
  try dsimp (config := { zeta := false }) only at h
  simp only [houter, ↓reduceIte] at h
  cases hget : resLocals.fst.get ⟨mkName pfun.ret⟩
  · rw [hget] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  · rw [hget] at h; try dsimp (config := { zeta := false }) only at h
    obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hc, h⟩ := except_bind_ok h
    obtain ⟨graph, _, h⟩ := except_bind_ok h
    obtain ⟨orderedAll, _, h⟩ := except_bind_ok h
    obtain ⟨resPre, hforPre, h⟩ := except_bind_ok h
    obtain ⟨resPost, hforPost, h⟩ := except_bind_ok h
    have hst : ∃ cg, (internInst resPost.1 { key with inStaticInit := true, cyclicGids := cg, cyclicNoRetagArgs := [] }).2 = st' :=
      ⟨_, congrArg Prod.snd (except_pure_ok_eq h)⟩
    clear h
    obtain ⟨cg, hst⟩ := hst
    subst hst
    have hfitPost : MonoIdsFit resPost.1 :=
      MonoIdsFit.of_rawSub (internInst_rawSub resPost.1 { key with inStaticInit := true, cyclicGids := cg, cyclicNoRetagArgs := [] }) hfit
    have hPostRaw : MonoState.RawSub resPre.1 resPost.1 := by
      fast_close_static_init_entries_forIn_raw _, resPre.1, resPost, hforPost
    have hfitPre : MonoIdsFit resPre.1 := MonoIdsFit.of_rawSub hPostRaw hfitPost
    have hPreRaw : MonoState.RawSub cur1 resPre.1 := by
      fast_close_static_init_entries_forIn_raw _, cur1, resPre, hforPre
    have hfitCur1 : MonoIdsFit cur1 := MonoIdsFit.of_rawSub hPreRaw hfitPre
    have hfunRet := localsMap_find_ret_eq
      (fun _ _ _ hs => by
        obtain ⟨r, hr, hs'⟩ := except_bind_ok hs
        split at hs' <;> (have hs'' := except_pure_ok_eq hs'; cases hs''; exact ⟨r, _, rfl, hr, rfl⟩))
      hfunIn hforLocals hget
    rcases ensureConstInitCache?_sub_wf T bundle pfun key _ resLocals.2.2 cur1 retBufName flagName lockName
        hloc.2 hfitCur1 hEnvCyc hEnvNorm hfunRet hc
      with ⟨hs1, hwf1⟩
    have hPre : MonoState.Sub cur1 resPre.1 ∧ MonoState.WfPending T bundle pending resPre.1 ∧
        resPre.1.staticInitAddrs = cur1.staticInitAddrs := by
      fast_close_static_init_entries_forIn_sub_wf T, bundle, pending, _, cur1, resPre, hwf1, hfitPre, hOracle, hforPre
    have hPost : MonoState.Sub resPre.1 resPost.1 ∧ MonoState.WfPending T bundle pending resPost.1 ∧
        resPost.1.staticInitAddrs = resPre.1.staticInitAddrs := by
      fast_close_static_init_entries_forIn_sub_wf T, bundle, pending, _, resPre.1, resPost, hPre.2.1, hfitPost, hOracle, hforPost
    rcases internInst_sub_wf resPost.1 { key with inStaticInit := true, cyclicGids := cg, cyclicNoRetagArgs := [] }
        hPost.2.1 hfit hEnvCyc hEnvNorm with ⟨hs2, hwf2, _⟩
    exact ⟨MonoState.Sub.trans hloc.1 (MonoState.Sub.trans hs1
      (MonoState.Sub.trans hPre.1 (MonoState.Sub.trans hPost.1 hs2))), hwf2⟩

private theorem instantiatePolyFunction?_none_body_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs key.env) (hEnvNorm : EnvDynKeysNorm key.env)
    (hfunIn : findFun? bundle key.funId = .ok pfun)
    (hsp : pfun.specialOp? = none)
    (houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = false)
    (hprom : (pfun.constInitKind != .None) = false)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st'))
    (hLocFit : PolyFunction.localIdsFit pfun = true := by rfl) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  have hloc : MonoState.Sub st resLocals.2.2 ∧ MonoState.WfPending T bundle pending resLocals.2.2 := by
    prove_poly_fn_locals_sub_wf T, bundle, pending, st, resLocals, hwf, hforLocals
  try dsimp (config := { zeta := false }) only at h
  rw [ite_eq_right (by rw [houter]; decide)] at h
  rw [ite_eq_right (by rw [hprom]; decide)] at h
  try dsimp (config := { zeta := false }) only at h
  revert h
  poly_fn_taint_and_blk_loop_sub_wf T, bundle, pfun, key, resLocals.fst, pending, st, fn, st', hloc, hfit, hOracle, hEnvCyc, hEnvNorm, hfunIn, hforLocals, hLocFit

local macro "poly_fn_blk_loop_raw" T:term "," bundle:term "," pfun:term "," key:term "," _localsMap:term "," st:term "," hp0:term : tactic => `(tactic| (
  intro h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨resOuter, hforOuter, hret⟩ := except_bind_ok h
  have hres : MonoState.RawSub $st resOuter.2.1 :=
    list_forIn_except_inv _ _ resOuter _ (fun p => MonoState.RawSub $st p.2.1) $hp0
      (fun x _hx p hp step hstep => by
        try dsimp (config := { zeta := false }) only at hstep
        poly_fn_blk_step_raw $T, $bundle, $key, $st, hp, hstep)
      hforOuter
  by_cases hck : (($pfun).constInitKind == .ConstOrPromoted) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hck)] at hret
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hret
    split at hret <;> try (first | cases hret | (obtain ⟨_, hth, _⟩ := except_bind_ok hret; exact absurd hth (throw_ok_false _ _)); done)
    obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hc, hfin⟩ := except_bind_ok hret
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hfin
    have hfin' := except_pure_ok_eq hfin; cases hfin'
    exact MonoState.RawSub.trans hres (ensureConstInitCache?_rawSub $T $pfun $key _ resOuter.2.1 cur1 retBufName flagName lockName hc)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hck)] at hret
    try dsimp (config := { iota := false, proj := false, decide := false }) only at hret
    cases except_pure_ok_eq hret; exact hres))

local macro "poly_fn_taint_body_raw" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," st:term "," fn:term "," st':term "," cur0:term "," hcur0:ident : tactic => `(tactic| (
  intro h
  extract_lets (config := { onlyGivenNames := true, underBinder := false }) nr jp at h
  have hJoin : ∀ (c : MonoState) (nr' : Std.HashSet Nat),
      MonoState.RawSub $st c →
      jp () c nr' = .ok ($fn, $st') →
      MonoState.RawSub $st $st' := by
    intro c nr' hcurC hJ
    dsimp (config := { zeta := false, zetaDelta := false }) only [jp] at hJ
    revert hJ
    poly_fn_blk_loop_raw $T, $bundle, $pfun, $key, $localsMap, $st, hcurC
  by_cases hCyc : (!($key).cyclicGids.isEmpty || !($key).cyclicNoRetagArgs.isEmpty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCyc)] at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨loopRes, _, h⟩ := except_bind_ok h
    try dsimp (config := { zeta := false }) only at h
    by_cases hConv : (!loopRes.2) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hConv)] at h
      obtain ⟨_, hth, _⟩ := except_bind_ok h
      exact absurd hth (throw_ok_false _ _)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hConv)] at h
      by_cases hEmpty : (!loopRes.1.isEmpty) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hEmpty)] at h
        exact hJoin _ _ (MonoState.RawSub.trans $hcur0 (addWarning_rawSub $cur0 _)) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hEmpty)] at h
        exact hJoin _ _ $hcur0 h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCyc)] at h
    exact hJoin _ _ $hcur0 h))

private theorem poly_fn_prom_loop_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st cur0 : MonoState)
    (hloc : MonoState.Sub st cur0 ∧ MonoState.WfPending T bundle pending cur0)
    (resProm : MonoState × List (Nat × GlobalName × Ty))
    (hfitProm : MonoIdsFit resProm.1)
    (hforProm : ForIn.forIn pfun.promotedLocals (cur0, []) (fun p __s =>
      let targetLoc := p.1
      let ptPolyId := p.2
      have cur := __s.1
      have promotedSubs := __s.2
      do
      let rPt ← resolvePoly? T bundle key.env ptPolyId
      match rPt.ty.layout? T with
      | some (.Sized sz al) =>
        let bufId := cur.nextPromotedGlobalId
        let bufName : GlobalName := ⟨mkName bufId⟩
        let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
        let cur' := { cur with
          nextPromotedGlobalId := bufId + 1
          promotedGlobals := (bufName, bufGlobal) :: cur.promotedGlobals }
        let promotedSubs' := (targetLoc, bufName, rPt.ty) :: promotedSubs
        pure (ForInStep.yield (cur', promotedSubs'))
      | _ => throw s!"promoted local #{targetLoc} in `{pfun.name}` is not sized: {repr rPt.ty}") = .ok resProm) :
    MonoState.Sub st resProm.1 ∧ MonoState.WfPending T bundle pending resProm.1 :=
  list_forIn_except_inv_fit pfun.promotedLocals (cur0, []) resProm _
    (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
    (fun b => MonoState.RawSub.refl b.1)
    (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
    (fun b => MonoIdsFit b.1)
    (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
    (fun b => MonoState.Sub st b.1 ∧ MonoState.WfPending T bundle pending b.1)
    hloc
    (fun x _ b step hstep => by
      try dsimp only at hstep
      obtain ⟨rPt, _, hstep⟩ := except_bind_ok hstep
      try dsimp only at hstep
      cases hlay : rPt.ty.layout? T
      · rw [hlay] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
      · rw [hlay] at hstep; try dsimp only at hstep
        cases (‹LayoutStrategy›) <;>
          (try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep; done))
        have hstep' := except_pure_ok_eq hstep; cases hstep'
        let bufName : GlobalName := ⟨mkName b.1.nextPromotedGlobalId⟩
        let bufG : Global := { bytes := List.replicate (‹Size›).bytes.toNat none, relocations := [], align := ‹Align› }
        exact {
          MonoState.RawSub.refl b.1 with
          nextProm_le := Nat.le_succ _
          promoted_ext := ⟨[(bufName, bufG)], rfl⟩
          promoted_new := fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact Or.inr ⟨b.1.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl hq
        })
    (fun x _ b ⟨hbSub, hbWf⟩ step hstep => by
      try dsimp only at hstep
      obtain ⟨rPt, _, hstep⟩ := except_bind_ok hstep
      try dsimp only at hstep
      cases hlay : rPt.ty.layout? T
      · rw [hlay] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
      · rw [hlay] at hstep; try dsimp only at hstep
        cases (‹LayoutStrategy›) <;>
          (try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep; done))
        have hstep' := except_pure_ok_eq hstep; cases hstep'
        intro hfitStep
        let bufName : GlobalName := ⟨mkName b.1.nextPromotedGlobalId⟩
        let bufG : Global := { bytes := List.replicate (‹Size›).bytes.toNat none, relocations := [], align := ‹Align› }
        have hpromLt : b.1.nextPromotedGlobalId < UInt32.size :=
          Nat.lt_trans (Nat.lt_succ_self _) hfitStep.prom_lt
        have hnotProm : bufName ∉ b.1.promotedGlobals.map Prod.fst :=
          fresh_promName_ne_mem hbWf.promoted_ids hpromLt (Nat.le_refl _)
        have hrawStep : MonoState.RawSub b.1 { b.1 with
            nextPromotedGlobalId := b.1.nextPromotedGlobalId + 1
            promotedGlobals := (bufName, bufG) :: b.1.promotedGlobals } := {
          MonoState.RawSub.refl b.1 with
          nextProm_le := Nat.le_succ _
          promoted_ext := ⟨[(bufName, bufG)], rfl⟩
          promoted_new := fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact Or.inr ⟨b.1.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl hq
        }
        have hsubStep : MonoState.Sub b.1 { b.1 with
            nextPromotedGlobalId := b.1.nextPromotedGlobalId + 1
            promotedGlobals := (bufName, bufG) :: b.1.promotedGlobals } := {
          toRawSub := hrawStep
          funs_ext := fun _ _ hf => hf
          vtables_ext := fun _ _ hv => hv
        }
        have hpromMono : ∀ p, p ∈ b.1.promotedGlobals → p ∈ (bufName, bufG) :: b.1.promotedGlobals :=
          fun _ hp => List.mem_cons_of_mem _ hp
        exact ⟨MonoState.Sub.trans hbSub hsubStep, { hbWf with
          promoted_ids := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨b.1.nextPromotedGlobalId, Nat.lt_succ_self _, rfl⟩
            · let ⟨n, hn, hnm⟩ := hbWf.promoted_ids p hp
              exact ⟨n, Nat.lt_succ_of_lt hn, hnm⟩
          promoted_nodup := List.nodup_cons.mpr ⟨hnotProm, hbWf.promoted_nodup⟩
          staticInitLock_prom := staticInitLock_prom_mono hpromMono hbWf.staticInitLock_prom
          staticInitData_prom := staticInitData_prom_mono hpromMono hbWf.staticInitData_prom
          constInitCaches_prom := constInitCaches_prom_mono hpromMono hbWf.constInitCaches_prom }⟩)
    hfitProm hforProm

local macro "poly_fn_taint_and_blk_loop_raw" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," st:term "," fn:term "," st':term "," cur0:term "," hcur0:ident : tactic => `(tactic| (
  intro h
  obtain ⟨cyclicGraph?, _, h⟩ := ite_bind_except_ok h
  try dsimp (config := { zeta := false }) only at h
  revert h; poly_fn_taint_body_raw $T, $bundle, $pfun, $key, $localsMap, $st, $fn, $st', $cur0, $hcur0))

private theorem instantiatePolyFunction?_prom_body_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs key.env) (hEnvNorm : EnvDynKeysNorm key.env)
    (hfunIn : findFun? bundle key.funId = .ok pfun)
    (hsp : pfun.specialOp? = none)
    (houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = false)
    (hprom : (pfun.constInitKind != .None) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st'))
    (hLocFit : PolyFunction.localIdsFit pfun = true := by rfl) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  have hloc : MonoState.Sub st resLocals.2.2 ∧ MonoState.WfPending T bundle pending resLocals.2.2 := by
    prove_poly_fn_locals_sub_wf T, bundle, pending, st, resLocals, hwf, hforLocals
  try dsimp (config := { zeta := false }) only at h
  rw [ite_eq_right (by rw [houter]; decide)] at h
  rw [ite_eq_left hprom] at h
  obtain ⟨resProm, hforProm, h⟩ := except_bind_ok h
  try dsimp (config := { zeta := false }) only at h
  have hrawId : MonoState.RawSub resProm.1 resProm.1 := MonoState.RawSub.refl resProm.1
  have hrawTail : MonoState.RawSub resProm.1 st' := by
    revert h
    poly_fn_taint_and_blk_loop_raw T, bundle, pfun, key, resLocals.fst, resProm.1, fn, st', resProm.1, hrawId
  have hfitProm : MonoIdsFit resProm.1 := MonoIdsFit.of_rawSub hrawTail hfit
  have hcurProm : MonoState.Sub st resProm.1 ∧ MonoState.WfPending T bundle pending resProm.1 :=
    poly_fn_prom_loop_sub_wf T bundle pfun key st resLocals.2.2 hloc resProm hfitProm hforProm
  clear hloc hforProm hrawTail hfitProm
  revert h
  poly_fn_taint_and_blk_loop_sub_wf T, bundle, pfun, key, resLocals.fst, pending, st, fn, st', hcurProm, hfit, hOracle, hEnvCyc, hEnvNorm, hfunIn, hforLocals, hLocFit

theorem instantiatePolyFunction?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs key.env) (hEnvNorm : EnvDynKeysNorm key.env)
    (hfunIn : findFun? bundle key.funId = .ok pfun)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st'))
    (hLocFit : PolyFunction.localIdsFit pfun = true := by rfl) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  cases hsp : pfun.specialOp? with
  | some sop =>
    unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
    replace h := ite_error_bind_elim h
    rw [hsp] at h
    try dsimp (config := { zeta := false }) only at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
    have hloc : MonoState.Sub st resLocals.2.2 ∧ MonoState.WfPending T bundle pending resLocals.2.2 := by
      prove_poly_fn_locals_sub_wf T, bundle, pending, st, resLocals, hwf, hforLocals
    try dsimp (config := { zeta := false }) only at h
    rcases instantiateSpecialOp?_sub_wf T bundle pfun key resLocals.fst sop resLocals.2.2 st' fn hloc.2 h with ⟨hspSub, hspWf⟩
    exact ⟨MonoState.Sub.trans hloc.1 hspSub, hspWf⟩
  | none =>
    cases houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) with
    | true =>
      exact instantiatePolyFunction?_const_outer_sub_wf T bundle pfun key st st' fn hwf hfit hOracle hEnvCyc hEnvNorm hfunIn hsp houter h
    | false =>
      cases hprom : (pfun.constInitKind != .None) with
      | false =>
        exact instantiatePolyFunction?_none_body_sub_wf T bundle pfun key st st' fn hwf hfit hOracle hEnvCyc hEnvNorm hfunIn hsp houter hprom h hLocFit
      | true =>
        exact instantiatePolyFunction?_prom_body_sub_wf T bundle pfun key st st' fn hwf hfit hOracle hEnvCyc hEnvNorm hfunIn hsp houter hprom h hLocFit

theorem instantiateFunction?_sub_wf {pending : List VTableName} (T : Type) [Target T]
    (bundle : PolyBundle) (key : MonoKey) (st st' : MonoState) (fn : Function)
    (hwf : MonoState.WfPending T bundle pending st) (hfit : MonoIdsFit st')
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs key.env) (hEnvNorm : EnvDynKeysNorm key.env)
    (h : instantiateFunction? T bundle key st = .ok (fn, st'))
    (hLocFit : BundleLocalIdsFit bundle := by rfl) :
    MonoState.Sub st st' ∧ MonoState.WfPending T bundle pending st' := by
  unfold instantiateFunction? at h
  obtain ⟨pfun, hpfun, h⟩ := except_bind_ok h
  exact instantiatePolyFunction?_sub_wf T bundle pfun key st st' fn hwf hfit hOracle hEnvCyc hEnvNorm hpfun h
    (PolyFunction.localIdsFit_of_findFun? hLocFit hpfun)

end WfAndSubPreservation

end LLBC.Poly

