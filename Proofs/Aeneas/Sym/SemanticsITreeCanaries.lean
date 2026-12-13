import Proofs.Aeneas.Sym.SemanticsITree

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ### 8 Kernel-Checked Litmus Canaries (`private example`) -/

section LitmusCanaries

private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev u64LLBC : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))

private def emptySemCrate : MiniRust.LLBC.Crate :=
  { crateName := "semantics_itree_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: `id_u64` (`{ statements := [0 := Move(1), Return] }`) proves a genuine
    `BorrowChecksCharonGen emptySemCrate idU64Fd idU64Model` certificate (`[P1-1]`, `[P1-2]`). -/
private def idU64Fd : MiniRust.LLBC.FunDecl :=
  { id := 0, itemMeta := { name := "id_u64", shortName := "id_u64" }
    generics := {}
    signature := { inputs := [u64LLBC], output := u64LLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := u64LLBC }, { index := 1, ty := u64LLBC }]
        body := { statements := [.Assign { kind := .Local 0, ty := u64LLBC }
                                  (.Use (.Move { kind := .Local 1, ty := u64LLBC })),
                                 .Return] } } }

private def idU64Model : PolyFnITreeModel EmptyE emptySemCrate idU64Fd :=
  fun _ _ _ d x =>
    have h : ParamTuple emptySemCrate idU64Fd _ _ d =
        ReturnAndBackTuple EmptyE emptySemCrate idU64Fd _ _ d := by cbv
    pure (cast h x)

private theorem idU64Cert :
    ∃ initRes, mkInitSymResult? emptySemCrate idU64Fd = some initRes ∧
      Nonempty (BorrowChecksCharonGen emptySemCrate idU64Fd (f_poly_itree := idU64Model)) := by
  have hinit : (mkInitSymResult? emptySemCrate idU64Fd).isSome = true := by cbv
  obtain ⟨initRes, hres⟩ := Option.isSome_iff_exists.mp hinit
  refine ⟨initRes, hres, ⟨{
    sb := idU64Fd.body.get (by cbv)
    hsb := rfl
    initRes := initRes
    hinit := mkInitSymResult?_sound hres
    hcert := fun tyCarriers constVals layouts dicts => by
      let ctx : PolyTyCtx EmptyE emptySemCrate idU64Fd :=
        { tyCarriers, constVals, layouts, dicts }
      let sglob := StaticGlobalSig.empty ctx
      let Ω_mid : SymState :=
        (SymState.empty.setLocal 0 (.live (.bot u64Sym))).setLocal 1 (.live (.bot u64Sym))
      let Ω_end : SymState :=
        (SymState.empty.setLocal 0 (.live (.sym 1 u64Sym))).setLocal 1 (.live (.bot u64Sym))
      have hst : initRes.state = (SymState.empty.setLocal 0 (.live (.bot u64Sym))).setLocal 1 (.live (.sym 1 u64Sym)) := by
        have hst0 : (mkInitSymResult? emptySemCrate idU64Fd).map (·.state) =
            some ((SymState.empty.setLocal 0 (.live (.bot u64Sym))).setLocal 1 (.live (.sym 1 u64Sym))) := by cbv
        rw [hres] at hst0; exact Option.some.inj hst0
      have hfin0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind
          (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).isSome = true := by cbv
      rw [hres] at hfin0
      obtain ⟨⟨Ω_fin, contract⟩, hfin⟩ := Option.isSome_iff_exists.mp hfin0
      have hfinal : FinalSymDag emptySemCrate initRes Ω_end [] Ω_fin contract :=
        checkFinalSymDag?_sound hfin
      have hinf0 : (mkInitSymResult? emptySemCrate idU64Fd).map (·.info) =
          inferSigSlots? emptySemCrate 64 idU64Fd := by cbv
      have hinfInit : inferSigSlots? emptySemCrate 64 idU64Fd = some initRes.info := by
        rw [← hinf0, hres]; rfl
      have hcInfo : contract.info = initRes.info := by
        cases hfinal; subst contract; rfl
      have hinfC : inferSigSlots? emptySemCrate 64 idU64Fd = some contract.info :=
        hcInfo ▸ hinfInit
      have hcRet : contract.retVal = .sym 1 u64Sym := by
        have hret0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind
            (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.retVal) =
            some (.sym 1 u64Sym) := by cbv
        rw [hres, hfin] at hret0; exact Option.some.inj hret0
      have hcOut : contract.info.sig.output = u64Sym := by
        have hout0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind
            (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.info.sig.output) =
            some u64Sym := by cbv
        rw [hres, hfin] at hout0; exact Option.some.inj hout0
      have hcIn : initRes.info.sig.inputs = [u64Sym] := by
        have hin0 : (mkInitSymResult? emptySemCrate idU64Fd).map (·.info.sig.inputs) = some [u64Sym] := by cbv
        rw [hres] at hin0; exact Option.some.inj hin0
      have hcPar : initRes.paramVals = [.sym 1 u64Sym] := by
        have hp0 : (mkInitSymResult? emptySemCrate idU64Fd).map (·.paramVals) = some [.sym 1 u64Sym] := by cbv
        rw [hres] at hp0; exact Option.some.inj hp0
      have hcMut : contract.info.sig.hasNonStaticMutSignature = false := by
        have hm0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind
            (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map
            (·.2.info.sig.hasNonStaticMutSignature) = some false := by cbv
        rw [hres, hfin] at hm0; exact Option.some.inj hm0
      have hcOrd : contract.info.outlivesDagOrder = [] := by
        have ho0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind
            (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map
            (·.2.info.outlivesDagOrder) = some [] := by cbv
        rw [hres, hfin] at ho0; exact Option.some.inj ho0
      have hpb1 : PlaceBoundsOk initRes.state (SymPlace.ofLocal 1) :=
        PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) (by rw [hst]; cbv)) (fun _ h => by cases h)
      have hres1 : ResolvePlace initRes.state (SymPlace.ofLocal 1) (.localHole 1 .hole) :=
        resolvePlace?_sound (fuel := 16) (by rw [hst]; cbv)
      have hbox1 : noAliasedBoxDerefPtr initRes.state (SymPlace.ofLocal 1) = true := by rw [hst]; cbv
      have hread1 : (SymHole.localHole 1 .hole).read? initRes.state = some (.sym 1 u64Sym) := by rw [hst]; cbv
      have hty1 : placeSymTy? emptySemCrate ctx.aliasFuel { kind := .Local 1, ty := u64LLBC } = some u64Sym := by cbv
      have hw1 : (SymHole.localHole 1 .hole).write? initRes.state (.bot u64Sym) = some Ω_mid := by
        rw [hst]; cbv
      have hpb0 : PlaceBoundsOk Ω_mid (SymPlace.ofLocal 0) :=
        PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) (by cbv)) (fun _ h => by cases h)
      have hres0 : ResolvePlace Ω_mid (SymPlace.ofLocal 0) (.localHole 0 .hole) :=
        resolvePlace?_sound (fuel := 16) (by cbv)
      have hbox0 : noAliasedBoxDerefPtr Ω_mid (SymPlace.ofLocal 0) = true := by cbv
      have hread0 : (SymHole.localHole 0 .hole).read? Ω_mid = some (.bot u64Sym) := by cbv
      have hty0 : placeSymTy? emptySemCrate ctx.aliasFuel { kind := .Local 0, ty := u64LLBC } = some u64Sym := by cbv
      have hw0 : (SymHole.localHole 0 .hole).write? Ω_mid (.sym 1 u64Sym) = some Ω_end := by cbv
      have hret_live : Ω_end.getLocal? 0 = some (.live (.sym 1 u64Sym)) := by cbv
      have halive_end : Ω_end.boxDerefPtrsAlive :=
        SymState.boxDerefPtrsAlive_of_nil (by cbv)
      have hev : SymEvalStmtsCharon emptySemCrate [] ctx sglob
          ({} : CalleeSpecTable EmptyE emptySemCrate idU64Fd).dropOracle
          ({} : CalleeSpecTable EmptyE emptySemCrate idU64Fd).callOracle 1
          initRes.state (idU64Fd.body.get (by cbv)).body.statements (SymPost.ofRet Ω_end) _ :=
        SymEval.cons
          (.assign (.use (EvalOperand.move (symValLookupFn ctx 1 u64Sym)
            (.local initRes.state 1 u64LLBC) hpb1 hres1 hbox1 rfl hread1
            (by cbv) (by cbv) (by cbv) hty1 (by cbv) hw1
            (symValLookupFn_spec (hnoPat := by trivial))))
          (.local Ω_mid 0 u64LLBC) hpb0 hres0 hbox0 rfl hread0 (by cbv) hty0 (by cbv) hw0 rfl
          (.nil Ω_end halive_end))
          (.consDiverge (.«return» hret_live (by cbv) rfl))
      let valOf : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output) :=
        fun env => (symValLookupFn ctx 1 u64Sym env).map (cast (congrArg ctx.carrier hcOut.symm))
      refine ⟨StaticGlobalSig.empty_valid ctx _, Ω_end, Ω_fin, contract, _, valOf, hev, hfinal, ⟨hinfC, ?_⟩, ?_⟩
      · intro env a
        have h_rw : ∀ {τ₁ τ₂ : SymTy} (hτ : τ₁ = τ₂) {v : SymVal} {x : ctx.carrier τ₁},
            EvalSymVal emptySemCrate [] ctx sglob Ω_end env.vals v τ₁ x →
            EvalSymVal emptySemCrate [] ctx sglob Ω_end env.vals v τ₂ (cast (congrArg ctx.carrier hτ) x) := by
          rintro _ _ rfl _ _ hx; exact hx
        have h_rw' : ∀ {τ₁ τ₂ : SymTy} (hτ : τ₁ = τ₂) {v : SymVal} {x : ctx.carrier τ₂},
            EvalSymVal emptySemCrate [] ctx sglob Ω_end env.vals v τ₂ x →
            EvalSymVal emptySemCrate [] ctx sglob Ω_end env.vals v τ₁ (cast (congrArg ctx.carrier hτ.symm) x) := by
          rintro _ _ rfl _ _ hx; exact hx
        dsimp only [valOf]
        rw [hcRet]
        constructor
        · intro h
          obtain ⟨a', ha', hcast⟩ := Option.map_eq_some_iff.mp h
          have hev := (symValLookupFn_spec (opaqueAdts := []) (sglob := sglob) (Ω := Ω_end)
            (hnoPat := by trivial) env a').mp ha'
          subst hcast
          exact h_rw' hcOut hev
        · intro ha
          have ha' := h_rw hcOut ha
          have hlk := (symValLookupFn_spec (opaqueAdts := []) (sglob := sglob) (Ω := Ω_end)
            (hnoPat := by trivial) env (cast (congrArg ctx.carrier hcOut) a)).mpr ha'
          rw [hlk]
          simp only [Option.map_some, cast_cast, cast_eq]
      · intro args env₀ _ _ ⟨_, hparEnv⟩ hinfC'
        cases hparEnv with
        | mk hmatch =>
          have hunpAux : ∀ (ins : List SymTy) (hins : ins = [u64Sym])
              (v : rightProdType (ins.map ctx.carrier)),
              (unpackRightProd ctx ins v)[0]? =
                some ⟨u64Sym, cast (by subst hins; rfl) v⟩ := by
            rintro _ rfl v; rfl
          have hmem := hmatch 0 (.sym 1 u64Sym) u64Sym
            ⟨u64Sym, cast (by rw [hcIn]; rfl) (cast (by simp only [ParamTuple, hinfInit]; rfl) args)⟩
            (by simp [hcPar]) (by simp [hcIn]) (hunpAux _ hcIn _)
          obtain ⟨_, heval⟩ := hmem
          have hlk := (symValLookupFn_spec (hnoPat := by trivial) env₀ _).mpr heval
          dsimp only [idU64Model, evalFinalRetAndBacks, valOf]
          simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
          rw [hlk]
          simp only [LawfulMonad.pure_bind]
          rw [hlk]
          simp only [Option.map_some, hcMut, Bool.false_eq_true, ↓reduceDIte, cast_cast]
  }⟩⟩

/-- Canary 2 (`[G-BoxDerefPtr]` + `[P1-6]`): while `tmp` holds `.boxDerefPtr b u64Sym`, overwriting `b`
    (`SymPlace.ofLocal 0`) is rejected (`noAliasedBoxDerefPtr = false`), whereas accessing `b.deref`
    (`*tmp`, `SymPlace.ofLocal 0 |>.push .deref`) is accepted (`noAliasedBoxDerefPtr = true`),
    `resolvePlace?` routes `(ofLocal 1).push .deref` straight to `b`'s `.box` payload, and
    `Ω_bad.boxDerefPtrsAlive` fails when `b` becomes `.bot` while `.boxDerefPtr` is still live. -/
private example :
    let bPlace := SymPlace.ofLocal 0
    let tmpDeref := (SymPlace.ofLocal 1).push .deref
    let Ω_live : SymState :=
      ((SymState.empty.setLocal 0 (.live (.box (.int (.Unsigned .U64) 42))))
        |>.setLocal 1 (.live (.boxDerefPtr bPlace u64Sym)))
    let Ω_bad : SymState :=
      ((SymState.empty.setLocal 0 (.live (.bot (.box u64Sym))))
        |>.setLocal 1 (.live (.boxDerefPtr bPlace u64Sym)))
    noAliasedBoxDerefPtr Ω_live bPlace = false ∧
    noAliasedBoxDerefPtr Ω_live (bPlace.push .deref) = true ∧
    noAliasedBoxDerefPtr Ω_live tmpDeref = true ∧
    resolvePlace? Ω_live tmpDeref = some (.localHole 0 (.box .hole)) ∧
    Ω_live.checkBoxDerefPtrsAlive 16 = true ∧
    Ω_bad.checkBoxDerefPtrsAlive 16 = false := by
  cbv

/-- Canary 3 (`R3-P1-2` 2-Statement Shallow `Box::drop` + `[P1-7]`):
    `tmp := Rvalue.Ref b .Mut; Call(<Box<u64, Global> as Drop>::drop, [Move(tmp)], dest)`
    on `b ↦ .box (.bot u64Sym)` executes in `0` ops (`pure (.normal env)`), transitioning
    `b ↦ .bot (.box u64Sym)`, `tmp ↦ .bot (&mut Box<u64>)`, and `dest ↦ .tuple []`. -/
private def shallowDropCrate : MiniRust.LLBC.Crate :=
  let boxDropFd : MiniRust.LLBC.FunDecl :=
    { id := 0
      itemMeta := { name := "alloc::boxed::Box::drop", shortName := "drop", langItem := some "drop" }
      generics := {}
      signature := { inputs := [], output := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩ } }
  { emptySemCrate with funDecls := #[some boxDropFd] }

private abbrev boxU64LLBC : MiniRust.LLBC.Ty := .Adt ⟨0, ⟨[u64LLBC], [], [], []⟩, some .Box⟩
private abbrev refBoxLLBC : MiniRust.LLBC.Ty := .Ref boxU64LLBC .Mut .Erased
private abbrev unitLLBC : MiniRust.LLBC.Ty := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩
private def shallowBPl : MiniRust.LLBC.Place := { kind := .Local 1, ty := boxU64LLBC }
private def shallowTmpPl : MiniRust.LLBC.Place := { kind := .Local 2, ty := refBoxLLBC }
private def shallowDestPl : MiniRust.LLBC.Place := { kind := .Local 3, ty := unitLLBC }
private def shallowDropCall : Call :=
  { func := .Regular ⟨.Fun 0, ⟨[], [], [], []⟩⟩, args := [.Move shallowTmpPl] }
private def shallowStmts : List Statement :=
  [.Assign shallowTmpPl (.Ref shallowBPl .Mut), .Call shallowDropCall shallowDestPl { statements := [] }]
private def shallowΩ₀ : SymState :=
  (((SymState.empty.setLocal 1 (.live (.box (.bot u64Sym))))
    |>.setLocal 2 (.live (.bot (.ref .erased (.box u64Sym) .Mut))))
    |>.setLocal 3 (.live (.bot .unit)))
private def shallowΩ₁ : SymState :=
  (((SymState.empty.setLocal 1 (.live (.bot (.box u64Sym))))
    |>.setLocal 2 (.live (.bot (.ref .erased (.box u64Sym) .Mut))))
    |>.setLocal 3 (.live (.bot .unit)))
private def shallowΩ_end : SymState :=
  (((SymState.empty.setLocal 1 (.live (.bot (.box u64Sym))))
    |>.setLocal 2 (.live (.bot (.ref .erased (.box u64Sym) .Mut))))
    |>.setLocal 3 (.live .unit))

private example :
    ∀ {Eff : Effect.{0}} {fd : FunDecl} (ctx : PolyTyCtx Eff shallowDropCrate fd)
      (sglob : StaticGlobalSig Eff shallowDropCrate fd ctx)
      (dropOracle : DropSpecOracle Eff shallowDropCrate ctx)
      (callOracle : CallSpecOracle Eff shallowDropCrate ctx),
      SymEvalStmtsCharon shallowDropCrate [] ctx sglob dropOracle callOracle 1
        shallowΩ₀ shallowStmts (SymPost.ofNormal shallowΩ_end)
        (fun env => do
          let env₁ ← pure env
          let env₂ ← pure env₁
          let env₃ ← pure env₂
          pure (.normal env₃)) := by
  intro Eff fd ctx sglob dropOracle callOracle
  have hdrop : isShallowBoxDropCall shallowDropCrate shallowDropCall.func = true := by cbv
  have hpb1 : PlaceBoundsOk shallowΩ₀ (SymPlace.ofLocal 1) :=
    PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) (by cbv)) (fun _ h => by cases h)
  have hpb2 : PlaceBoundsOk shallowΩ₀ (SymPlace.ofLocal 2) :=
    PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) (by cbv)) (fun _ h => by cases h)
  have hpb3 : PlaceBoundsOk shallowΩ₁ (SymPlace.ofLocal 3) :=
    PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) (by cbv)) (fun _ h => by cases h)
  have hres1 : ResolvePlace shallowΩ₀ (SymPlace.ofLocal 1) (.localHole 1 .hole) := resolvePlace?_sound (fuel := 16) (by cbv)
  have hres2 : ResolvePlace shallowΩ₀ (SymPlace.ofLocal 2) (.localHole 2 .hole) := resolvePlace?_sound (fuel := 16) (by cbv)
  have hres3 : ResolvePlace shallowΩ₁ (SymPlace.ofLocal 3) (.localHole 3 .hole) := resolvePlace?_sound (fuel := 16) (by cbv)
  have hbox1 : noAliasedBoxDerefPtr shallowΩ₀ (SymPlace.ofLocal 1) = true := by cbv
  have hbox2 : noAliasedBoxDerefPtr shallowΩ₀ (SymPlace.ofLocal 2) = true := by cbv
  have hbox3 : noAliasedBoxDerefPtr shallowΩ₁ (SymPlace.ofLocal 3) = true := by cbv
  have htyb : placeSymTy? shallowDropCrate ctx.aliasFuel shallowBPl = some (.box u64Sym) := by cbv
  have hw1 : (SymHole.localHole 1 .hole).write? shallowΩ₀ (.bot (.box u64Sym)) = some shallowΩ₁ := by cbv
  have hw2 : (SymHole.localHole 2 .hole).write? shallowΩ₁ (.bot (.ref .erased (.box u64Sym) .Mut)) = some shallowΩ₁ := by cbv
  have hw3 : (SymHole.localHole 3 .hole).write? shallowΩ₁ (.tuple []) = some shallowΩ_end := by cbv
  exact SymEval.shallowBoxDrop hdrop rfl
    (EvalPlaceExpr.local shallowΩ₀ 1 boxU64LLBC) hpb1 hres1 hbox1 rfl htyb (by cbv)
    (EvalPlaceExpr.local shallowΩ₀ 2 refBoxLLBC) hpb2 hres2 hbox2 rfl ⟨.erased, by cbv⟩ (by cbv) (by cbv)
    hw1 hw2
    (EvalPlaceExpr.local shallowΩ₁ 3 unitLLBC) hpb3 hres3 hbox3 rfl (by cbv) (by cbv) (by cbv)
    hw3 (SymEval.nil rfl)

/-- Canary 4 (`[P1-1]` / `[P1-4]` / `[P1-5]` Type Safety):
    `SymTy.isCopyable` is `false` on un-annotated `.traitType (.clause 0) 0` and `.typeVar 1`
    (and `Option<Box<u64>>`), while `u64Sym.isCopyable = true` and `EvalSymVal` rejects
    `.int (.Unsigned .U64) 42` evaluating to `999999` at `u64Sym`. -/
private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate idU64Fd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    SymTy.isCopyable emptySemCrate [] ctx (.traitType (.clause 0) 0) = false ∧
    SymTy.isCopyable emptySemCrate [] ctx (.typeVar 1) = false ∧
    SymTy.isCopyable emptySemCrate [] ctx u64Sym = true := by
  intro ctx
  exact ⟨rfl, rfl, rfl⟩

private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate idU64Fd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    ¬ EvalSymVal emptySemCrate [] ctx (StaticGlobalSig.empty ctx) SymState.empty (SymValEnv.empty ctx)
      (.int (.Unsigned .U64) 42) u64Sym
      (cast (ctx.carrier_uint .U64).symm (BitVec.ofNat 64 999999 |> UScalar.mk)) := by
  intro ctx h
  generalize ha : cast (ctx.carrier_uint .U64).symm (BitVec.ofNat 64 999999 |> UScalar.mk) = a at h
  cases h with
  | uint =>
    rename_i u hu
    have hval := congrArg (cast (ctx.carrier_uint .U64)) ha
    simp only [cast_cast, cast_eq] at hval
    have h42 : UScalar.ofInt? 64 .U64 42 = some ⟨BitVec.ofNat 64 42⟩ := by decide
    rw [h42, Option.some.injEq] at hu
    subst hu
    have h999 : (BitVec.ofNat 64 999999 : BitVec 64) = BitVec.ofNat 64 42 :=
      congrArg UScalar.bv hval
    revert h999; decide

/-- Canary 5 (`[P1-1]` Deterministic `synthesizeFinalBackTuple` on `fn inc<'a>(x: &'a mut u64) { *x = 99; }`):
    verifies that after `endMutLoanAbs` records `(.loan 2) ↦ 99`, `synthesizeFinalBackTuple`
    deterministically produces the backward closure returning `pure 99` (NOT `pure 0`!). -/
private abbrev refU64LLBC : MiniRust.LLBC.Ty :=
  .Ref u64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })
private abbrev unitRefCanary : MiniRust.LLBC.TypeDeclRef := ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩
private abbrev unitLLBCCanary : MiniRust.LLBC.Ty := .Adt unitRefCanary

private def incFd : MiniRust.LLBC.FunDecl :=
  { id := 1, itemMeta := { name := "inc", shortName := "inc" }
    generics := { numRegions := 1 }
    signature := { inputs := [refU64LLBC], output := unitLLBCCanary }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := unitLLBCCanary }, { index := 1, ty := refU64LLBC }]
        body :=
          { statements :=
              [ .Assign { kind := .Projection { kind := .Local 1, ty := refU64LLBC } .Deref, ty := u64LLBC }
                  (.Use (.Const ⟨.Integer { ty := .Unsigned .U64, value := 99 }, u64LLBC⟩) true)
              , .Assign { kind := .Local 0, ty := unitLLBCCanary }
                  (.Aggregate (.Adt unitRefCanary none none) [])
              , .Return ] } } }

private theorem inc_finalOut_init :
    (mkInitSymResult? emptySemCrate incFd).map
      (fun r => finalSpecOutKeys r (.free 0) false [.borrowMut 1 (.ignored u64Sym)] (some (.tuple []))) =
    some [.loan 1] := by cbv

private def incInfo : InferredSigSlots :=
  { sig := { regions := [.free 0], inputs := [.ref (.free 0) u64Sym .Mut], output := .unit }
    remSlotTys := [], remEdgeSlotTys := [], outlivesDagOrder := [.free 0], isDag := true }

private theorem inc_finalOut_eq :
    finalSpecOutKeys
      { info := incInfo, mainAbsIds := [(.free 0, 0)], pipeAbsIds := [],
        paramVals := [.borrowMut 2 (.sym 1 u64Sym)],
        extEntries := fun r => if r == .free 0 then [.borrowMut 1 (.ignored u64Sym)] else [],
        extEntriesPipe := fun _ => [], state := SymState.empty }
      (.free 0) false [.borrowMut 1 (.ignored u64Sym)] (some (.tuple [])) = [.loan 1] := by cbv

private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate incFd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    ∃ initRes Ω_fin contract,
      let Ω_end : SymState :=
        { (SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1
            (.live (.bot (.ref .erased u64Sym .Mut))) with
          abs := [{ id := 0, regions := [.free 0], parents := [],
                    entries := [.borrowMut 1 (.ignored u64Sym)], canEnd := false }] }
      checkFinalSymDag? emptySemCrate initRes Ω_end = some (Ω_fin, contract) ∧
      let u99 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩
      let env_end : SymExecEnv ctx :=
        { vals := SymValEnv.empty ctx
          slots := (SlotValMap.empty ctx).insert (.loan 2) u64Sym u99
          backs := initParamBacks ctx initRes }
      ∃ hty : BackClosureTuple EmptyE emptySemCrate incFd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap =
          (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)),
        cast hty (synthesizeFinalBackTuple ctx initRes contract env_end) () = pure u99 := by
  intro ctx
  have hinit : (mkInitSymResult? emptySemCrate incFd).isSome = true := by cbv
  obtain ⟨initRes, hres⟩ := Option.isSome_iff_exists.mp hinit
  let Ω_end : SymState :=
    { (SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1
        (.live (.bot (.ref .erased u64Sym .Mut))) with
      abs := [{ id := 0, regions := [.free 0], parents := [],
                entries := [.borrowMut 1 (.ignored u64Sym)], canEnd := false }] }
  have hfin0 : ((mkInitSymResult? emptySemCrate incFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).isSome = true := by cbv
  rw [hres] at hfin0
  obtain ⟨⟨Ω_fin, contract⟩, hfin⟩ := Option.isSome_iff_exists.mp hfin0
  refine ⟨initRes, Ω_fin, contract, hfin, ?_⟩
  have hcInfo : contract.info = incInfo := by
    have h0 : ((mkInitSymResult? emptySemCrate incFd).bind
        (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.info) = some incInfo := by cbv
    rw [hres, hfin] at h0; exact Option.some.inj h0
  have hcSpecs : contract.backClosures =
      [{ region := .free 0, isPipe := false, absId := 0,
         inSlotTys := [], outSlotTys := [u64Sym],
         inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] }] := by
    have h0 : ((mkInitSymResult? emptySemCrate incFd).bind
        (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.backClosures) =
        some [{ region := .free 0, isPipe := false, absId := 0,
                inSlotTys := [], outSlotTys := [u64Sym],
                inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] }] := by cbv
    rw [hres, hfin] at h0; exact Option.some.inj h0
  have hiMain : initRes.mainAbsIds = [(.free 0, 0)] := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.mainAbsIds) = some [(.free 0, 0)] := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  have hiPipe : initRes.pipeAbsIds = [] := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.pipeAbsIds) = some [] := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  have hiExt : initRes.extEntries (.free 0) = [.borrowMut 1 (.ignored u64Sym)] := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.extEntries (.free 0)) = some [.borrowMut 1 (.ignored u64Sym)] := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  have hiAbs : initRes.state.findAbs? 0 =
      some { id := 0, regions := [.free 0], parents := [],
             entries := [.borrowMut 1 (.ignored u64Sym), .loanMut 2 u64Sym], canEnd := false } := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.state.findAbs? 0) =
        some (some { id := 0, regions := [.free 0], parents := [],
                     entries := [.borrowMut 1 (.ignored u64Sym), .loanMut 2 u64Sym], canEnd := false }) := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  have hcRet : contract.retVal = .tuple [] := by
    have h0 : ((mkInitSymResult? emptySemCrate incFd).bind
        (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.retVal) = some (.tuple []) := by cbv
    rw [hres, hfin] at h0; exact Option.some.inj h0
  rcases contract with ⟨cRet, cInfo, cBacks⟩
  dsimp only at hcInfo hcSpecs hcRet ⊢
  subst hcRet; subst hcInfo; subst hcSpecs
  have h_ord : incInfo.outlivesDagOrder = [.free 0] := rfl
  have h_ni : incInfo.sig.nestedInnerRegions = [] := by cbv
  have h_mainIn : mainInSlotTysAt incInfo (.free 0) = [] := by cbv
  have h_mainOut : mainOutSlotTysAt incInfo (.free 0) = [u64Sym] := by cbv
  have h_outl : outlInSlotTysAt incInfo (.free 0) = [] := by cbv
  have hty : BackClosureTuple EmptyE emptySemCrate incFd ctx.tyCarriers ctx.constVals ctx.dicts incInfo ctx.adtMap =
      (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) := by
    dsimp only [BackClosureTuple]
    rw [h_ord]
    dsimp only [List.map, rightProdType, BackRegionClosure]
    rw [h_ni]
    dsimp only [List.contains, List.elem_nil, Bool.false_eq_true, ↓reduceIte]
    rw [h_mainIn, h_mainOut]
    rfl
  refine ⟨hty, ?_⟩
  let env_end : SymExecEnv ctx :=
    { vals := SymValEnv.empty ctx
      slots := (SlotValMap.empty ctx).insert (.loan 2) u64Sym
        (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩)
      backs := initParamBacks ctx initRes }
  have hiInfo : initRes.info = incInfo := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.info) = some incInfo := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  let c₀ : FinalSymContract :=
    { retVal := .tuple [], info := incInfo
      backClosures := [{ region := .free 0, isPipe := false, absId := 0,
                         inSlotTys := [], outSlotTys := [u64Sym],
                         inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] }] }
  have h_inK : finalSpecInKeys incInfo (.free 0) false [] = [] := by cbv
  have h_outK : finalSpecOutKeys initRes (.free 0) false [.borrowMut 1 (.ignored u64Sym)] (some (.tuple [])) = [.loan 1] := by
    have h0 := inc_finalOut_init
    rw [hres] at h0; exact Option.some.inj h0
  have h_find : c₀.backClosures.find? (fun s => s.region == .free 0 && s.isPipe == false) =
      some { region := .free 0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
             inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] } := by cbv
  have h_cl : ∀ (inS outS : List SymTy), inS = [] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end (.free 0) false inS outS)
        (fun _ : Unit => (pure (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl
    apply heq_of_eq
    funext x
    cases x
    dsimp only [synthesizeSlotClosure]
    rw [h_find]
    dsimp only
    rw [h_inK, h_outK]
    dsimp only [c₀, incInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, env_end, initParamBacks]
    rw [hiMain, hiPipe]
    dsimp only [List.foldl]
    rw [hiAbs, hiExt]
    simp only [inSlotKeyOfEntry?, outSlotKeyOfEntry?, List.filterMap, List.zip, List.zipWith,
      List.foldl, readSlotKeysRightProd?, SlotValMap.getTyped?]
    have h00 : ((0 : AbsId) == 0) = true := rfl
    have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
    have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
    have hk12 : (BackSlotKey.loan 1 == BackSlotKey.loan 2) = false := rfl
    simp only [h00, ↓reduceIte, ↓reduceDIte, cast_eq, LawfulMonad.pure_bind]
    dsimp only [SlotValMap.insert]
    simp only [hk22, ↓reduceIte, ↓reduceDIte, cast_eq]
    simp only [SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hk12, hk11, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq]
  have h_aux : ∀ (regs : List RegionVar), regs = [.free 0] →
      HEq (synthesizeFinalBackTupleAux ctx initRes c₀ env_end regs)
        (fun _ : Unit => (pure (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ rfl
    rw [synthesizeFinalBackTupleAux]
    dsimp only [c₀]
    have hniF : incInfo.sig.nestedInnerRegions.contains (.free 0) = false := by rw [h_ni]; rfl
    simp only [hniF, Bool.false_eq_true, ↓reduceDIte]
    exact (cast_heq _ _).trans (h_cl _ _ h_mainIn h_mainOut)
  have h_heq : HEq (synthesizeFinalBackTuple ctx initRes c₀ env_end)
      (fun _ : Unit => (pure (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩) :
        ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) :=
    h_aux incInfo.outlivesDagOrder h_ord
  have h_fn : cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end) =
      fun _ : Unit => pure (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩) :=
    eq_of_heq ((cast_heq hty _).trans h_heq)
  change cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end) () = _
  exact congrFun h_fn ()

/-- Canary 6 (`[P1-1]`/`[P1-2]`/`[P1-3]` Multi-Step Relay on `set_choice<'a>(b: bool, x: &'a mut u64, y: &'a mut u64)`):
    exercises `initParamBacks` → `StateRelStepWithEnv.valToSymB` → `ReorgOneWithEnv.expandSymRefMut` →
    `endMutLoanAbs` → `endAbsFlat` (x2) → `endMutLoanAbs` → `synthesizeFinalBackTuple`
    and proves the backward closure yields `(u77, u10)` (NOT `ITree.ub` or stale `(u5, u10)`). -/
private def setChoiceFd : MiniRust.LLBC.FunDecl :=
  { id := 2, itemMeta := { name := "set_choice", shortName := "set_choice" }
    generics := { numRegions := 1 }
    signature := { inputs := [.Scalar .Bool, refU64LLBC, refU64LLBC], output := unitLLBCCanary }
    body := some
      { argCount := 3
        locals :=
          [ { index := 0, ty := unitLLBCCanary }
          , { index := 1, ty := .Scalar .Bool }
          , { index := 2, ty := refU64LLBC }
          , { index := 3, ty := refU64LLBC } ]
        body := { statements := [.Return] } } }

private def setChoiceInfo : InferredSigSlots :=
  { sig := { regions := [.free 0]
             inputs := [.scalar .Bool, .ref (.free 0) u64Sym .Mut, .ref (.free 0) u64Sym .Mut]
             output := .unit }
    remSlotTys := [], remEdgeSlotTys := [], outlivesDagOrder := [.free 0], isDag := true }

private def setChoiceInitState : SymState :=
  { (SymState.empty.setLocal 0 (.live (.bot .unit)))
      |>.setLocal 1 (.live (.sym 1 (.scalar .Bool)))
      |>.setLocal 2 (.live (.borrowMut 3 (.sym 2 u64Sym)))
      |>.setLocal 3 (.live (.borrowMut 4 (.sym 3 u64Sym))) with
    abs := [{ id := 0, regions := [.free 0], parents := [],
              entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                          .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }] }

private def setChoiceEndState : SymState :=
  { (SymState.empty.setLocal 0 (.live (.tuple [])))
      |>.setLocal 1 (.live (.sym 1 (.scalar .Bool)))
      |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
      |>.setLocal 3 (.live (.bot (.ref .erased u64Sym .Mut))) with
    abs := [{ id := 0, regions := [.free 0], parents := [],
              entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)], canEnd := false }] }

private theorem setChoice_init_some : (mkInitSymResult? emptySemCrate setChoiceFd).isSome = true := by cbv

private theorem setChoice_init_fields :
    (mkInitSymResult? emptySemCrate setChoiceFd).map (fun r =>
      (r.state, r.mainAbsIds, r.pipeAbsIds, r.extEntries (.free 0), r.state.findAbs? 0)) =
    some (setChoiceInitState, [(.free 0, 0)], [],
      [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)],
      some { id := 0, regions := [.free 0], parents := [],
             entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                         .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }) := by cbv

private theorem setChoice_fin_some :
    ((mkInitSymResult? emptySemCrate setChoiceFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r setChoiceEndState)).isSome = true := by cbv

private theorem setChoice_fin_fields :
    ((mkInitSymResult? emptySemCrate setChoiceFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r setChoiceEndState)).map (fun p => (p.2.info, p.2.backClosures)) =
    some (setChoiceInfo,
      [{ region := .free 0, isPipe := false, absId := 0,
         inSlotTys := [], outSlotTys := [u64Sym, u64Sym],
         inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] }]) := by cbv

private theorem setChoice_fin_ret :
    ((mkInitSymResult? emptySemCrate setChoiceFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r setChoiceEndState)).map (·.2.retVal) =
    some (.tuple []) := by cbv

private def setChoiceOmega2 : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.symB 10 (.ref (.free 0) u64Sym .Mut)))).pushAbs
    { id := 1, regions := [.free 0],
      entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] }

private theorem setChoice_o2_fresh :
    setChoiceOmega2.hasLoan 12 = false ∧ setChoiceOmega2.hasSym 11 = false ∧ setChoiceOmega2.hasAbsId 2 = false := by cbv

private theorem setChoice_mutU64_facts :
    (SymVal.borrowMut 3 (.sym 2 u64Sym)).hasNoLoans = true ∧
    (SymVal.borrowMut 3 (.sym 2 u64Sym)).hasNoSymB = true ∧
    (SymVal.borrowMut 3 (.sym 2 u64Sym)).mutBorrowPayloadsPlain = true ∧
    (SymVal.borrowMut 3 (.sym 2 u64Sym)).canMove = true ∧
    (SymTy.ref (.free 0) u64Sym .Mut).hasBorrows = true ∧
    (SymTy.ref (.free 0) u64Sym .Mut).flatMut = true ∧
    valMatchesErasedTy emptySemCrate [] (.borrowMut 3 (.sym 2 u64Sym)) (.ref (.free 0) u64Sym .Mut) = true ∧
    (SymVal.sym 2 u64Sym).hasNoLoansOrBorrows = true ∧
    valMatchesErasedTy emptySemCrate [] (.sym 2 u64Sym) u64Sym = true ∧
    (SymTy.ref (.free 0) u64Sym .Mut).projRegions = [.free 0] := by cbv

private def setChoicePreAbsExp : SymState :=
  ((setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
    { id := 1, regions := [.free 0],
      entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] }).pushAbs
    { id := 2, regions := [.free 0], parents := [],
      entries := [.projBorrows 10 (.ref (.free 0) u64Sym .Mut) [.free 0]], canEnd := true }

private theorem setChoice_preAbsExp_abs :
    setChoicePreAbsExp.abs =
      [ { id := 0, regions := [.free 0], parents := [],
          entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                      .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [.free 0],
          entries := [.borrowMut 3 (.ignored u64Sym),
                      .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] }
      , { id := 2, regions := [.free 0], parents := [],
          entries := [.projBorrows 10 (.ref (.free 0) u64Sym .Mut) [.free 0]], canEnd := true } ] := by cbv

private theorem setChoice_preAbsExp_rm2_abs :
    (setChoicePreAbsExp.removeAbs 2).abs =
      [ { id := 0, regions := [.free 0], parents := [],
          entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                      .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [.free 0],
          entries := [.borrowMut 3 (.ignored u64Sym),
                      .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] } ] := by cbv

private def setChoicePostAbsExp : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
    { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym)] }

private theorem setChoice_postAbsExp_abs :
    setChoicePostAbsExp.abs =
      [ { id := 0, regions := [.free 0], parents := [],
          entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                      .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym)] } ] := by cbv

private theorem setChoice_postAbsExp_fresh :
    (setChoicePostAbsExp.removeAbs 1).AnonFresh 0 ∧
    (setChoicePostAbsExp.removeAbs 1).hasSym 20 = false := by cbv

private def setChoicePostAbsJoin : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0
    (.borrowMut 3 (.sym 20 u64Sym))

private def setChoicePostEnd2Mid : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0
    (.bot (.ref .erased u64Sym .Mut))

private def setChoicePostEnd2 : SymState :=
  { (SymState.empty.setLocal 0 (.live (.bot .unit)))
      |>.setLocal 1 (.live (.sym 1 (.scalar .Bool)))
      |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
      |>.setLocal 3 (.live (.borrowMut 4 (.sym 3 u64Sym)))
      |>.setAnon 0 (.bot (.ref .erased u64Sym .Mut)) with
    abs := [{ id := 0, regions := [.free 0], parents := [],
              entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
              canEnd := false }] }

private theorem setChoice_end2_facts :
    (SymLoanTarget.absHole 0 2 .hole).replaceWithVal? setChoicePostEnd2Mid (.sym 20 u64Sym) =
      some setChoicePostEnd2 ∧
    (SymLoanTarget.absHole 0 2 .hole).read? setChoicePostAbsJoin = some (.loanMut 3 u64Sym) ∧
    (SymHole.anonHole 0 .hole).read? setChoicePostAbsJoin = some (.borrowMut 3 (.sym 20 u64Sym)) ∧
    (SymVal.sym 20 u64Sym).canEndMutBor = true ∧
    setChoicePostAbsJoin.UniqueAbsAt 0 ∧
    (SymVal.sym 20 u64Sym).isPlain = true ∧
    setChoicePostEnd2Mid.hasBorrowMut 3 = false := by
  refine ⟨by cbv, by cbv, by cbv, by cbv, by decide, by cbv, by cbv⟩

private theorem setChoice_preAbsExp_upd_eq :
    (setChoicePreAbsExp.removeAbs 2).updateAbsEntries 1
      ([AbsProjEntry.borrowMut 3 (.ignored u64Sym)] ++ []) =
    setChoicePostAbsExp := by cbv

private theorem setChoice_postAbsJoin_eq :
    (let Ω₁ := (setChoicePostAbsExp.removeAbs 1).setAnon 0 (.borrowMut 3 (.mkSym 20 u64Sym))
     if u64Sym.hasBorrows then { Ω₁ with abs := depositChildProjLoans 1 20 u64Sym Ω₁.abs }
     else Ω₁) =
    setChoicePostAbsJoin := by cbv

private theorem setChoice_postAbsExp_abs1 :
    setChoicePostAbsExp.findAbs? 1 =
      some { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym)] } ∧
    setChoicePostAbsExp.UniqueAbsAt 1 := by
  refine ⟨by cbv, by decide⟩

private theorem setChoice_ignored_clean :
    (SymVal.ignored u64Sym).hasLoans = false ∧
    (SymVal.ignored u64Sym).hasBorrows = false ∧
    u64Sym.hasBorrows = false := by cbv

private theorem setChoice_valToSymB_step
    (ctx : PolyTyCtx EmptyE emptySemCrate setChoiceFd)
    (m : SlotValMap ctx) (a : ctx.carrier u64Sym)
    (hm : m.getTyped? (.proj 10 (.free 0)) u64Sym = some a) :
    valToSymBRelay [] ctx 10 (.ref (.free 0) u64Sym .Mut) (.borrowMut 3 (.sym 2 u64Sym)) m =
    m.insertIfAbsent (.loan 3) u64Sym a := by
  dsimp only [valToSymBRelay, relayValToSymBAtSlot]
  have hpr : (SymTy.ref (.free 0) u64Sym .Mut).projRegions = [.free 0] := by cbv
  have hgb : (SymTy.ref (.free 0) u64Sym .Mut).giveBackSlotTy? [.free 0] = some u64Sym := by cbv
  have hr00 : (RegionVar.free 0 == RegionVar.free 0) = true := rfl
  rw [hpr]
  simp only [List.foldl, hr00, ↓reduceIte, hgb, hm, ↓reduceDIte, cast_eq]

private theorem setChoice_finalOut_init :
    (mkInitSymResult? emptySemCrate setChoiceFd).map
      (fun r => finalSpecOutKeys r (.free 0) false
        [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] (some (.tuple []))) =
    some [.loan 1, .loan 2] := by cbv

private theorem setChoice_slot_facts :
    setChoiceInfo.sig.nestedInnerRegions = [] ∧
    mainInSlotTysAt setChoiceInfo (.free 0) = [] ∧
    mainOutSlotTysAt setChoiceInfo (.free 0) = [u64Sym, u64Sym] ∧
    finalSpecInKeys setChoiceInfo (.free 0) false [] = [] ∧
    (let ext := [AbsProjEntry.borrowMut 1 (.ignored u64Sym), AbsProjEntry.borrowMut 2 (.ignored u64Sym)]
     let allKeys := ext.filterMap (outSlotKeyOfEntry? (.free 0))
     let n_ext := (ext.filterMap (outSlotKeyOfEntry? (.free 0))).length
     (partitionLoanBeforeProj (allKeys.take n_ext) ++ allKeys.drop n_ext).map Prod.fst) = [.loan 1, .loan 2] ∧
    (([{ region := RegionVar.free 0, isPipe := false, absId := 0, inSlotTys := [],
         outSlotTys := [u64Sym, u64Sym], inEntries := [],
         outEntries := [AbsProjEntry.borrowMut 1 (.ignored u64Sym),
                        AbsProjEntry.borrowMut 2 (.ignored u64Sym)] }] : List BackClosureSpec).find?
      (fun s => s.region == RegionVar.free 0 && s.isPipe == false)) =
      some { region := RegionVar.free 0, isPipe := false, absId := 0, inSlotTys := [],
             outSlotTys := [u64Sym, u64Sym], inEntries := [],
             outEntries := [AbsProjEntry.borrowMut 1 (.ignored u64Sym),
                            AbsProjEntry.borrowMut 2 (.ignored u64Sym)] } := by cbv

private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate setChoiceFd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    let r0 : RegionVar := .free 0
    let mutU64Ty : SymTy := .ref r0 u64Sym .Mut
    let u5 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 5⟩
    let u10 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 10⟩
    let u77 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 77⟩
    ∃ initRes Ω_fin contract,
      let Ω_end : SymState :=
        { (SymState.empty.setLocal 0 (.live (.tuple [])))
            |>.setLocal 1 (.live (.sym 1 (.scalar .Bool)))
            |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
            |>.setLocal 3 (.live (.bot (.ref .erased u64Sym .Mut))) with
          abs := [{ id := 0, regions := [r0], parents := [],
                    entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)], canEnd := false }] }
      checkFinalSymDag? emptySemCrate initRes Ω_end = some (Ω_fin, contract) ∧
      ∃ (xf_join xf_exp xf_end1 xf_absExp xf_absJoin xf_end2 :
            SymExecEnv ctx → ITree (termE ⊕ₑ EmptyE) (SymExecEnv ctx)),
        StateRelStepWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx)
          initRes.state (.valToSymB (.localHole 2 .hole) 10 mutU64Ty 1 [r0])
          ((initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty))).pushAbs
            { id := 1, regions := [r0],
              entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }) xf_join ∧
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx)
          ((initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty))).pushAbs
            { id := 1, regions := [r0],
              entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] })
          (((initRes.state.setLocal 2 (.live (.borrowMut 12 (.sym 11 u64Sym)))).pushAbs
            { id := 1, regions := [r0],
              entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
            { id := 2, regions := [r0], parents := [],
              entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true }) xf_exp ∧
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx)
          (((initRes.state.setLocal 2 (.live (.borrowMut 12 (.int (.Unsigned .U64) 77)))).pushAbs
            { id := 1, regions := [r0],
              entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
            { id := 2, regions := [r0], parents := [],
              entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true })
          (((initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
            { id := 1, regions := [r0],
              entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
            { id := 2, regions := [r0], parents := [],
              entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true }) xf_end1 ∧
        let Ω_preAbsExp :=
          ((initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
            { id := 1, regions := [r0],
              entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
            { id := 2, regions := [r0], parents := [],
              entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true }
        let Ω_postAbsExp :=
          (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
            { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym)] }
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_preAbsExp Ω_postAbsExp xf_absExp ∧
        let Ω_postAbsJoin :=
          (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0 (.borrowMut 3 (.sym 20 u64Sym))
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_postAbsExp Ω_postAbsJoin xf_absJoin ∧
        let Ω_postEnd2 :=
          { (SymState.empty.setLocal 0 (.live (.bot .unit)))
              |>.setLocal 1 (.live (.sym 1 (.scalar .Bool)))
              |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
              |>.setLocal 3 (.live (.borrowMut 4 (.sym 3 u64Sym)))
              |>.setAnon 0 (.bot (.ref .erased u64Sym .Mut)) with
            abs := [{ id := 0, regions := [r0], parents := [],
                      entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                                  .loanMut 4 u64Sym], canEnd := false }] }
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_postAbsJoin Ω_postEnd2 xf_end2 ∧
        let env₀ : SymExecEnv ctx :=
          { vals := ((SymValEnv.empty ctx).insert 2 u64Sym u5).insert 3 u64Sym u10
            slots := (SlotValMap.empty ctx).insert (.loan 4) u64Sym u10
            backs := initParamBacks ctx initRes }
        ∃ hty : BackClosureTuple EmptyE emptySemCrate setChoiceFd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap =
            (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)),
          (do
            let e1 ← xf_join env₀
            let e2 ← xf_exp e1
            let e3 ← xf_end1 e2
            let e4 ← xf_absExp e3
            let e5 ← xf_absJoin e4
            let env_end ← xf_end2 e5
            cast hty (synthesizeFinalBackTuple ctx initRes contract env_end) ()) = pure (u77, u10) := by
  intro ctx r0 mutU64Ty u5 u10 u77
  have hinit : (mkInitSymResult? emptySemCrate setChoiceFd).isSome = true := setChoice_init_some
  obtain ⟨initRes, hres⟩ := Option.isSome_iff_exists.mp hinit
  let Ω_end : SymState := setChoiceEndState
  have hfin0 : ((mkInitSymResult? emptySemCrate setChoiceFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).isSome = true := setChoice_fin_some
  rw [hres] at hfin0
  obtain ⟨⟨Ω_fin, contract⟩, hfin⟩ := Option.isSome_iff_exists.mp hfin0
  refine ⟨initRes, Ω_fin, contract, hfin, ?_⟩
  have h_init_all := setChoice_init_fields
  rw [hres] at h_init_all
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h_init_all
  obtain ⟨hst, hiMain, hiPipe, hiExt, hiAbs⟩ := h_init_all
  have h_fin_all := setChoice_fin_fields
  rw [hres, hfin] at h_fin_all
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h_fin_all
  obtain ⟨hcInfo, hcSpecs⟩ := h_fin_all
  let sglob := StaticGlobalSig.empty ctx
  let valOfJoin : SymExecEnv ctx → Option (ctx.carrier mutU64Ty) :=
    fun env => (env.vals 2 u64Sym).map (cast (ctx.carrier_ref r0 u64Sym .Mut).symm)
  have hvalJoin : ∀ env (a : ctx.carrier mutU64Ty),
      valOfJoin env = some a ↔ EvalSymVal emptySemCrate [] ctx sglob initRes.state env.vals
        (.borrowMut 3 (.sym 2 u64Sym)) mutU64Ty a := by
    intro env a
    dsimp only [valOfJoin]; rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a', ha', rfl⟩; exact .borrowMut (.sym ha' (by simp [SymTy.eqUpToErasedRegions]) rfl)
    · intro h
      dsimp only [mutU64Ty] at h
      cases h with
      | borrowMut hi =>
        cases hi with
        | sym hget _ _ => exact ⟨_, hget, rfl⟩
  have hr_join : (SymHole.localHole 2 .hole).read? initRes.state = some (.borrowMut 3 (.sym 2 u64Sym)) := by
    rw [hst]; cbv
  have hw_join : (SymHole.localHole 2 .hole).write? initRes.state (.symB 10 mutU64Ty) =
      some (initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty))) := by
    rw [hst]; rfl
  have hmf := setChoice_mutU64_facts
  have hJoin :=
    StateRelStepWithEnv.valToSymB (h := .localHole 2 .hole) (v := .borrowMut 3 (.sym 2 u64Sym))
      (σ := 10) (ty := mutU64Ty) (aid := 1) (regions := [r0])
      (Ω_mid := initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty)))
      valOfJoin hr_join rfl rfl hmf.1 hmf.2.1 hmf.2.2.1 hmf.2.2.2.1
      hmf.2.2.2.2.1 (by rw [hmf.2.2.2.2.2.2.2.2.2]; simp) hmf.2.2.2.2.2.1 (by dsimp only [r0]; decide) hmf.2.2.2.2.2.2.1
      ((initRes.state.hasSym_false_iff_symFresh 10).mp (by rw [hst]; cbv))
      ((initRes.state.hasAbsId_false_iff_absIdFresh 1).mp (by rw [hst]; cbv))
      (.mutBorrow (v := .sym 2 u64Sym) 1 [r0] u64Sym (.empty (v := .sym 2 u64Sym) hmf.2.2.2.2.2.2.2.1)
        (by simp) hmf.2.2.2.2.2.2.2.2.1 (by dsimp only [r0]; decide))
      hw_join hvalJoin
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmf.2.2.2.2.2.2.2.2.2,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hJoin
  let Ω₂ := (initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty))).pushAbs
    { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }
  have hΩ₂_lit : Ω₂ = setChoiceOmega2 := by
    dsimp only [Ω₂, setChoiceOmega2, mutU64Ty, r0]; rw [hst]
  let Ω₂_mid := (initRes.state.setLocal 2 (.live (.borrowMut 12 (.sym 11 u64Sym)))).pushAbs
    { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }
  have hr_exp : (SymHole.localHole 2 .hole).read? Ω₂ = some (.symB 10 mutU64Ty) := by
    rw [hΩ₂_lit]; dsimp only [mutU64Ty, r0]; cbv
  have hw_exp : (SymHole.localHole 2 .hole).write? Ω₂ (.borrowMut 12 (.sym 11 u64Sym)) = some Ω₂_mid := by
    dsimp only [Ω₂, Ω₂_mid]; rw [hst]; rfl
  have ho2f := setChoice_o2_fresh
  have hExp : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω₂
      (Ω₂_mid.pushAbs
        { id := 2, regions := [r0], parents := [],
          entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true }) _ :=
    ReorgOneWithEnv.expandSymRefMut (h := .localHole 2 .hole) (σ := 10) (σ_in := 11) (ρ := r0)
      (innerTy := u64Sym) (ℓ := 12) (aid := 2) (Ω₁ := Ω₂_mid)
      hr_exp rfl (by cbv) (by dsimp only [r0]; decide)
      (by intro r hr; simp [u64Sym, SymTy.allRegions] at hr)
      ((Ω₂.hasLoan_false_iff_loanFresh 12).mp (by rw [hΩ₂_lit]; exact ho2f.1))
      ((Ω₂.hasSym_false_iff_symFresh 11).mp (by rw [hΩ₂_lit]; exact ho2f.2.1))
      ((Ω₂.hasAbsId_false_iff_absIdFresh 2).mp (by rw [hΩ₂_lit]; exact ho2f.2.2))
      hw_exp
  let Ω₄ :=
    ((initRes.state.setLocal 2 (.live (.borrowMut 12 (.int (.Unsigned .U64) 77)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
      { id := 2, regions := [r0], parents := [],
        entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true }
  let Ω₄_mid :=
    ((initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
      { id := 2, regions := [r0], parents := [],
        entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true }
  let Ω_preAbsExp :=
    ((initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
      { id := 2, regions := [r0], parents := [],
        entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true }
  have hw_end1a : (SymHole.localHole 2 .hole).write? Ω₄ (.bot (.ref .erased u64Sym .Mut)) = some Ω₄_mid := by
    dsimp only [Ω₄, Ω₄_mid]; rw [hst]; rfl
  have hw_end1b : (SymLoanTarget.absHole 2 1 .hole).replaceWithVal? Ω₄_mid (.int (.Unsigned .U64) 77) =
      some Ω_preAbsExp := by
    dsimp only [Ω₄_mid, Ω_preAbsExp]; rw [hst]; cbv
  have hEnd1 : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω₄ Ω_preAbsExp _ :=
    ReorgOneWithEnv.endMutLoanAbs (aid := 2) (idx := 1) (C := .hole) (h_bor := .localHole 2 .hole)
      (Ω₁ := Ω₄_mid) (Ω' := Ω_preAbsExp)
      (scalarLiteralValFn? ctx (.int (.Unsigned .U64) 77) u64Sym)
      (by dsimp only [Ω₄]; rw [hst]; cbv) (by dsimp only [Ω₄]; rw [hst]; cbv)
      rfl ⟨rfl, rfl⟩ (by cbv) (by dsimp only [Ω₄]; rw [hst]; decide) (by cbv) rfl
      hw_end1a
      (SymState.not_containsBorrowMut_of_hasBorrowMut_false (by dsimp only [Ω₄_mid]; rw [hst]; cbv))
      hw_end1b
      (scalarLiteralValFn?_spec (hscalar := rfl))
  let Ω_postAbsExp :=
    (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym)] }
  have hΩ_preAbsExp_lit : Ω_preAbsExp = setChoicePreAbsExp := by
    dsimp only [Ω_preAbsExp, setChoicePreAbsExp, r0, mutU64Ty]; rw [hst]
  have hΩ_postAbsExp_lit : Ω_postAbsExp = setChoicePostAbsExp := by
    dsimp only [Ω_postAbsExp, setChoicePostAbsExp, r0]; rw [hst]
  have h_abs_pre2 : (Ω_preAbsExp.removeAbs 2).abs =
      [ { id := 0, regions := [r0], parents := [],
          entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                      .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [r0],
          entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] } ] := by
    rw [hΩ_preAbsExp_lit]; exact setChoice_preAbsExp_rm2_abs
  have hRel2 : ReleaseAbsEntriesSyms false 2 (Ω_preAbsExp.removeAbs 2) [.projBorrows 10 mutU64Ty [r0]] [] Ω_postAbsExp :=
    .projBorrows (ancId := 1) (pre := [.borrowMut 3 (.ignored u64Sym)]) (suf := [])
      (by dsimp only [Ω_preAbsExp]; rw [hst]; cbv)
      (by dsimp only [Ω_preAbsExp]; rw [hst]; decide) rfl
      (by intro e he; simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at he; subst he; simp [AbsProjEntry.kind])
      (by intro B hB hBne e he
          rw [h_abs_pre2] at hB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with rfl | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl <;> simp [AbsProjEntry.kind]
          · exact False.elim (hBne rfl))
      (by cbv) (by rw [hΩ_preAbsExp_lit, hΩ_postAbsExp_lit, setChoice_preAbsExp_upd_eq]; exact .nil _)
  have hAbsExp : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω_preAbsExp Ω_postAbsExp _ :=
    ReorgOneWithEnv.endAbsFlat (aid := 2) (by dsimp only [Ω_preAbsExp]; rw [hst]; cbv)
      (by dsimp only [Ω_preAbsExp]; rw [hst]; decide) (by cbv)
      (by intro C hC
          have h_abs_full : Ω_preAbsExp.abs =
              [ { id := 0, regions := [r0], parents := [],
                  entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                              .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
              , { id := 1, regions := [r0],
                  entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }
              , { id := 2, regions := [r0], parents := [],
                  entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true } ] := by
            rw [hΩ_preAbsExp_lit]; exact setChoice_preAbsExp_abs
          rw [h_abs_full] at hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl | rfl <;> decide) hRel2
  let Ω_postAbsJoin :=
    (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0 (.borrowMut 3 (.sym 20 u64Sym))
  have h_paf := setChoice_postAbsExp_fresh
  have hΩ_postAbsJoin_lit : Ω_postAbsJoin = setChoicePostAbsJoin := by
    dsimp only [Ω_postAbsJoin, setChoicePostAbsJoin]; rw [hst]
  have hRel1 : ReleaseAbsEntriesSyms false 1 (Ω_postAbsExp.removeAbs 1) [.borrowMut 3 (.ignored u64Sym)]
      [(3, 20, u64Sym)] Ω_postAbsJoin :=
    .borrowMut (u := 0) (σ := 20) (ty := u64Sym) rfl
      ⟨setChoice_ignored_clean.1, setChoice_ignored_clean.2.1⟩ (fun _ => setChoice_ignored_clean.2.2)
      (by rw [hΩ_postAbsExp_lit]; exact h_paf.1)
      ((Ω_postAbsExp.removeAbs 1).hasSym_false_iff_symFresh 20 |>.mp (by rw [hΩ_postAbsExp_lit]; exact h_paf.2))
      (fun h => False.elim (Bool.false_ne_true (setChoice_ignored_clean.2.2.symm.trans h)))
      (by rw [hΩ_postAbsExp_lit, hΩ_postAbsJoin_lit, setChoice_postAbsJoin_eq]; exact .nil _)
  have hAbsJoin : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω_postAbsExp Ω_postAbsJoin _ :=
    ReorgOneWithEnv.endAbsFlat (aid := 1)
      (by rw [hΩ_postAbsExp_lit]; exact setChoice_postAbsExp_abs1.1)
      (by rw [hΩ_postAbsExp_lit]; exact setChoice_postAbsExp_abs1.2)
      rfl
      (by intro C hC
          have h_abs : Ω_postAbsExp.abs =
              [ { id := 0, regions := [r0], parents := [],
                  entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                              .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
              , { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym)] } ] := by
            rw [hΩ_postAbsExp_lit]; exact setChoice_postAbsExp_abs
          rw [h_abs] at hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> decide) hRel1
  let Ω_postEnd2_mid :=
    (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0 (.bot (.ref .erased u64Sym .Mut))
  let Ω_postEnd2 :=
    { (SymState.empty.setLocal 0 (.live (.bot .unit)))
        |>.setLocal 1 (.live (.sym 1 (.scalar .Bool)))
        |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
        |>.setLocal 3 (.live (.borrowMut 4 (.sym 3 u64Sym)))
        |>.setAnon 0 (.bot (.ref .erased u64Sym .Mut)) with
      abs := [{ id := 0, regions := [r0], parents := [],
                entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
                canEnd := false }] }
  have hΩ_postEnd2Mid_lit : Ω_postEnd2_mid = setChoicePostEnd2Mid := by
    dsimp only [Ω_postEnd2_mid, setChoicePostEnd2Mid]; rw [hst]
  have hΩ_postEnd2_lit : Ω_postEnd2 = setChoicePostEnd2 := by
    dsimp only [Ω_postEnd2, setChoicePostEnd2, r0]
  have he2f := setChoice_end2_facts
  have hw_end2a : (SymHole.anonHole 0 .hole).write? Ω_postAbsJoin (.bot (.ref .erased u64Sym .Mut)) =
      some Ω_postEnd2_mid := by
    dsimp only [Ω_postAbsJoin, Ω_postEnd2_mid]; rw [hst]; rfl
  have hw_end2b : (SymLoanTarget.absHole 0 2 .hole).replaceWithVal? Ω_postEnd2_mid (.sym 20 u64Sym) =
      some Ω_postEnd2 := by
    rw [hΩ_postEnd2Mid_lit, hΩ_postEnd2_lit]; exact he2f.1
  have hEnd2 : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω_postAbsJoin Ω_postEnd2 _ :=
    ReorgOneWithEnv.endMutLoanAbs (aid := 0) (idx := 2) (C := .hole) (h_bor := .anonHole 0 .hole)
      (Ω₁ := Ω_postEnd2_mid) (Ω' := Ω_postEnd2) (symValLookupFn ctx 20 u64Sym)
      (by rw [hΩ_postAbsJoin_lit]; exact he2f.2.1) (by rw [hΩ_postAbsJoin_lit]; exact he2f.2.2.1)
      rfl ⟨rfl, rfl⟩ he2f.2.2.2.1 (by rw [hΩ_postAbsJoin_lit]; exact he2f.2.2.2.2.1) he2f.2.2.2.2.2.1 rfl
      hw_end2a
      (SymState.not_containsBorrowMut_of_hasBorrowMut_false (by rw [hΩ_postEnd2Mid_lit]; exact he2f.2.2.2.2.2.2))
      hw_end2b
      (symValLookupFn_spec (hnoPat := by trivial))
  refine ⟨_, _, _, _, _, _, hJoin, hExp, hEnd1, hAbsExp, hAbsJoin, hEnd2, ?_⟩
  have h_fin_ret := setChoice_fin_ret
  rw [hres, hfin] at h_fin_ret
  have hcRet := Option.some.inj h_fin_ret
  rcases contract with ⟨cRet, cInfo, cBacks⟩
  dsimp only at hcInfo hcSpecs hcRet ⊢
  subst hcRet; subst hcInfo; subst hcSpecs
  have h_ord : setChoiceInfo.outlivesDagOrder = [r0] := rfl
  have hscsf := setChoice_slot_facts
  have h_ni : setChoiceInfo.sig.nestedInnerRegions = [] := hscsf.1
  have h_mainIn : mainInSlotTysAt setChoiceInfo r0 = [] := by dsimp only [r0]; exact hscsf.2.1
  have h_mainOut : mainOutSlotTysAt setChoiceInfo r0 = [u64Sym, u64Sym] := by dsimp only [r0]; exact hscsf.2.2.1
  have hty : BackClosureTuple EmptyE emptySemCrate setChoiceFd ctx.tyCarriers ctx.constVals ctx.dicts
      setChoiceInfo ctx.adtMap =
      (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)) := by
    dsimp only [BackClosureTuple]; rw [h_ord]
    dsimp only [List.map, rightProdType, BackRegionClosure]; rw [h_ni]
    dsimp only [List.contains, List.elem_nil, Bool.false_eq_true, ↓reduceIte]
    rw [h_mainIn, h_mainOut]; rfl
  refine ⟨hty, ?_⟩
  let env₀ : SymExecEnv ctx :=
    { vals := ((SymValEnv.empty ctx).insert 2 u64Sym u5).insert 3 u64Sym u10
      slots := (SlotValMap.empty ctx).insert (.loan 4) u64Sym u10
      backs := initParamBacks ctx initRes }
  have heq_mainOut : (finalSpecOutKeys initRes r0 false
      [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] (some (.tuple []))) = [.loan 1, .loan 2] := by
    have h0 := setChoice_finalOut_init
    rw [hres] at h0; exact Option.some.inj h0
  have heq_mainIn : (finalSpecInKeys setChoiceInfo r0 false []) = [] := by
    dsimp only [r0]; exact hscsf.2.2.2.1
  let specChoice : BackClosureSpec :=
    { region := r0, isPipe := false, absId := 0, inSlotTys := [],
      outSlotTys := [u64Sym, u64Sym], inEntries := [],
      outEntries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] }
  let c₀ : FinalSymContract :=
    { retVal := .tuple [], info := setChoiceInfo, backClosures := [specChoice] }
  have h_find : c₀.backClosures.find? (fun s => s.region == r0 && s.isPipe == false) =
      some specChoice := by
    dsimp only [c₀, specChoice, r0]; exact hscsf.2.2.2.2.2
  have hniF : setChoiceInfo.sig.nestedInnerRegions.contains r0 = false := by rw [h_ni]; rfl
  have h_cl_eq : ∀ (inS outS : List SymTy) (env_e : SymExecEnv ctx),
      inS = [] → outS = [u64Sym, u64Sym] →
      env_e.slots (.loan 1) = none →
      env_e.slots (.loan 2) = none →
      env_e.slots (.loan 3) = some ⟨u64Sym, u77⟩ →
      env_e.slots (.loan 4) = some ⟨u64Sym, u10⟩ →
      env_e.backs 0 = (initParamBacks ctx initRes) 0 →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_e r0 false inS outS)
        (fun _ : Unit => (pure (u77, u10) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ _ env_e rfl rfl hs1 hs2 hs3 hs4 hb0
    apply heq_of_eq; funext x; cases x
    dsimp only [synthesizeSlotClosure]; rw [h_find]; dsimp only
    rw [heq_mainIn, heq_mainOut]
    dsimp only [c₀, setChoiceInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?]
    rw [hb0]; dsimp only [initParamBacks]; rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs, hiExt]
    simp only [inSlotKeyOfEntry?, outSlotKeyOfEntry?, List.filterMap, List.zip, List.zipWith, List.foldl,
      SlotValMap.getTyped?]
    have h00 : ((0 : AbsId) == 0) = true := rfl
    simp only [h00, ↓reduceIte, LawfulMonad.pure_bind]
    have hk41 : (BackSlotKey.loan 4 == BackSlotKey.loan 1) = false := rfl
    have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
    have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
    have hk12 : (BackSlotKey.loan 1 == BackSlotKey.loan 2) = false := rfl
    have hk21 : (BackSlotKey.loan 2 == BackSlotKey.loan 1) = false := rfl
    rw [hs3]
    simp only [↓reduceDIte, cast_eq]
    rw [SlotValMap.insertIfAbsent_of_none _ (.loan 1) _ _ hs1]
    simp only [SlotValMap.insert, hk41, Bool.false_eq_true, ↓reduceIte]
    rw [hs4]
    simp only [↓reduceDIte, cast_eq]
    have h2_none : (env_e.slots.insert (.loan 1) u64Sym u77) (.loan 2) = none := by
      simp [SlotValMap.insert, hk21, hs2]
    rw [SlotValMap.insertIfAbsent_of_none _ (.loan 2) _ _ h2_none]
    simp only [SlotValMap.insert, hk11, hk22, hk12, ↓reduceIte, Bool.false_eq_true, ↓reduceDIte, cast_eq, pure]
    rfl
  have h120 : ((1 : AbsId) == 2) = false := rfl
  have h110 : ((1 : AbsId) == 1) = true := rfl
  have h220 : ((2 : AbsId) == 2) = true := rfl
  have hk12_12 : (BackSlotKey.loan 12 == BackSlotKey.loan 12) = true := rfl
  have hk3_3 : (BackSlotKey.loan 3 == BackSlotKey.loan 3) = true := rfl
  have hk4_3 : (BackSlotKey.loan 4 == BackSlotKey.loan 3) = false := rfl
  have hk4_10 : (BackSlotKey.loan 4 == BackSlotKey.proj 10 r0) = false := rfl
  have hk4_12 : (BackSlotKey.loan 4 == BackSlotKey.loan 12) = false := rfl
  have hk3_4 : (BackSlotKey.loan 3 == BackSlotKey.loan 4) = false := rfl
  have hk3_10 : (BackSlotKey.loan 3 == BackSlotKey.proj 10 (.free 0)) = false := rfl
  have hk3_12 : (BackSlotKey.loan 3 == BackSlotKey.loan 12) = false := rfl
  have hk1_3 : (BackSlotKey.loan 1 == BackSlotKey.loan 3) = false := rfl
  have hk1_10 : (BackSlotKey.loan 1 == BackSlotKey.proj 10 r0) = false := rfl
  have hk1_12 : (BackSlotKey.loan 1 == BackSlotKey.loan 12) = false := rfl
  have hk1_4 : (BackSlotKey.loan 1 == BackSlotKey.loan 4) = false := rfl
  have hk2_3 : (BackSlotKey.loan 2 == BackSlotKey.loan 3) = false := rfl
  have hk2_10 : (BackSlotKey.loan 2 == BackSlotKey.proj 10 r0) = false := rfl
  have hk2_12 : (BackSlotKey.loan 2 == BackSlotKey.loan 12) = false := rfl
  have hk2_4 : (BackSlotKey.loan 2 == BackSlotKey.loan 4) = false := rfl
  have h77u : UScalar.ofInt? 64 .U64 77 = some ⟨BitVec.ofNat 64 77⟩ := by decide
  let e1 : SymExecEnv ctx :=
    (env₀.insertVal 10 mutU64Ty (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5)).insertBack 1
      (fun m => pure (valToSymBRelay [] ctx 10 mutU64Ty (.borrowMut 3 (.sym 2 u64Sym)) m))
  let e2 : SymExecEnv ctx :=
    (e1.insertVal 11 u64Sym (cast (ctx.carrier_ref r0 u64Sym .Mut)
      (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5))).insertBack 2
      (fun m => match m.getTyped? (.loan 12) u64Sym with
        | some a => pure (m.insertIfAbsent (.proj 10 r0) u64Sym a)
        | none => pure m)
  let e3 : SymExecEnv ctx := e2.insertSlot (.loan 12) u64Sym u77
  let e4 : SymExecEnv ctx :=
    { e3.removeBack 2 with slots := e3.slots.insert (.proj 10 r0) u64Sym u77 }
  let e5 : SymExecEnv ctx :=
    { e4.removeBack 1 with
      vals := e4.vals.insert 20 u64Sym u77
      slots := e4.slots.insert (.loan 3) u64Sym u77 }
  let e6 : SymExecEnv ctx := e5.insertSlot (.loan 3) u64Sym u77
  have h_e4 : execEndAbsBack ctx 2 [] [] e3 = pure e4 := by
    dsimp only [execEndAbsBack, bindReleasedMutSyms?, e4, e3, e2, e1, env₀,
      SymExecEnv.removeBack, SymExecEnv.insertBack, SymExecEnv.insertSlot, SymExecEnv.insertVal]
    have hkp10_12 : (BackSlotKey.proj 10 r0 == BackSlotKey.loan 12) = false := rfl
    have hkp10_4 : (BackSlotKey.proj 10 r0 == BackSlotKey.loan 4) = false := rfl
    simp only [h220, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insertIfAbsent, SlotValMap.insert,
      SlotValMap.empty, hk12_12, hkp10_12, hkp10_4, Option.isSome, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte, cast_eq, LawfulMonad.pure_bind, List.isEmpty_nil, Bool.true_or]
  have h_e5 : execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] e4 = pure e5 := by
    dsimp only [execEndAbsBack, e5, e4, e3, e2, e1, env₀, SymExecEnv.removeBack, SymExecEnv.insertBack,
      SymExecEnv.insertSlot, SymExecEnv.insertVal, mutU64Ty, r0]
    simp only [h120, h110, Bool.false_eq_true, ↓reduceIte]
    have hkp10f : (BackSlotKey.proj 10 (.free 0) == BackSlotKey.proj 10 (.free 0)) = true := rfl
    have hm10 : (((((SlotValMap.empty ctx).insert (.loan 4) u64Sym u10).insert (.loan 12) u64Sym u77).insert
        (.proj 10 (.free 0)) u64Sym u77).getTyped? (.proj 10 (.free 0)) u64Sym) = some u77 := by
      simp only [SlotValMap.getTyped?, SlotValMap.insert, hkp10f, ↓reduceIte, ↓reduceDIte, cast_eq]
    rw [setChoice_valToSymB_step ctx _ u77 hm10]
    dsimp only [bindReleasedMutSyms?]
    simp only [SlotValMap.getTyped?, SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hk3_3, hk3_10, hk3_12, hk3_4, Option.isSome, ↓reduceIte, ↓reduceDIte, cast_eq,
      setChoice_ignored_clean.2.2, Bool.false_eq_true, LawfulMonad.pure_bind, List.isEmpty_nil, Bool.true_or]
  have h_e6_val : e5.vals 20 u64Sym = some u77 := by
    dsimp only [e5, SymValEnv.insert]; simp
  have hs1_e6 : e6.slots (.loan 1) = none := by
    dsimp only [e6, e5, e4, e3, e2, e1, env₀, SymExecEnv.insertSlot, SymExecEnv.removeBack,
      SymExecEnv.insertBack, SymExecEnv.insertVal, SlotValMap.insert, SlotValMap.empty]
    simp [hk1_3, hk1_10, hk1_12, hk1_4]
  have hs2_e6 : e6.slots (.loan 2) = none := by
    dsimp only [e6, e5, e4, e3, e2, e1, env₀, SymExecEnv.insertSlot, SymExecEnv.removeBack,
      SymExecEnv.insertBack, SymExecEnv.insertVal, SlotValMap.insert, SlotValMap.empty]
    simp [hk2_3, hk2_10, hk2_12, hk2_4]
  have hs3_e6 : e6.slots (.loan 3) = some ⟨u64Sym, u77⟩ := by
    dsimp only [e6, SymExecEnv.insertSlot, SlotValMap.insert]; simp
  have hs4_e6 : e6.slots (.loan 4) = some ⟨u64Sym, u10⟩ := by
    dsimp only [e6, e5, e4, e3, e2, e1, env₀, SymExecEnv.insertSlot, SymExecEnv.removeBack,
      SymExecEnv.insertBack, SymExecEnv.insertVal, SlotValMap.insert]
    simp [hk4_3, hk4_10, hk4_12]
  have hb0_e6 : e6.backs 0 = (initParamBacks ctx initRes) 0 := by
    dsimp only [e6, e5, e4, e3, e2, e1, env₀, SymExecEnv.insertSlot, SymExecEnv.removeBack,
      SymExecEnv.insertBack, SymExecEnv.insertVal]
    simp
  have h_aux : ∀ (regs : List RegionVar), regs = [r0] →
      HEq (synthesizeFinalBackTupleAux ctx initRes c₀ e6 regs)
        (fun _ : Unit => (pure (u77, u10) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ rfl
    rw [synthesizeFinalBackTupleAux]; dsimp only [c₀]
    simp only [hniF, Bool.false_eq_true, ↓reduceDIte]
    exact (cast_heq _ _).trans (h_cl_eq _ _ e6 h_mainIn h_mainOut hs1_e6 hs2_e6 hs3_e6 hs4_e6 hb0_e6)
  have h_fn : cast hty (synthesizeFinalBackTuple ctx initRes c₀ e6) =
      fun _ : Unit => pure (u77, u10) :=
    eq_of_heq ((cast_heq hty _).trans (h_aux setChoiceInfo.outlivesDagOrder h_ord))
  have h_val0 : valOfJoin env₀ = some (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5) := by
    dsimp only [valOfJoin, env₀, SymValEnv.insert]
    simp
  have h_e1_val : e1.vals 10 mutU64Ty = some (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5) := by
    dsimp only [e1, SymExecEnv.insertBack, SymExecEnv.insertVal, SymValEnv.insert]
    simp
  rw [h_val0]
  simp only [LawfulMonad.pure_bind]
  rw [h_e1_val]
  simp only [LawfulMonad.pure_bind]
  dsimp only [scalarLiteralValFn?]
  simp only [h77u, Option.map_some, ↓reduceDIte, LawfulMonad.pure_bind]
  have h_bind3 :
      (execEndAbsBack ctx 2 [] [] e3 >>= fun e4' =>
        execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] e4' >>= fun e5' =>
          (match symValLookupFn ctx 20 u64Sym e5' with
            | some a => pure (e5'.insertSlot (.loan 3) u64Sym a)
            | none => Aeneas.ITree.ub "missing endMutLoan value") >>= fun env_end =>
            cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end) ()) =
      pure (u77, u10) := by
    rw [h_e4, LawfulMonad.pure_bind, h_e5, LawfulMonad.pure_bind]
    dsimp only [symValLookupFn]
    rw [h_e6_val]
    simp only [LawfulMonad.pure_bind]
    exact congrFun h_fn ()
  have hb_cong : ∀ {α β : Type} {x₁ x₂ : ITree (termE ⊕ₑ EmptyE) α}
      {f₁ f₂ : α → ITree (termE ⊕ₑ EmptyE) β},
      x₁ = x₂ → f₁ = f₂ → (x₁ >>= f₁) = (x₂ >>= f₂) := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  have h_eq1 :
      (({ vals := ((SymValEnv.empty ctx).insert 2 u64Sym u5).insert 3 u64Sym u10,
          slots := (SlotValMap.empty ctx).insert (.loan 4) u64Sym u10,
          backs := initParamBacks ctx initRes } : SymExecEnv ctx).insertVal
        10 mutU64Ty (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5)).insertBack 1
        (fun m => pure (valToSymBRelay [] ctx 10 mutU64Ty (.borrowMut 3 (.sym 2 u64Sym)) m)) =
      e1 := rfl
  have h_eq3 : ∀ (f₂ : SlotValMap ctx → ITree (termE ⊕ₑ EmptyE) (SlotValMap ctx)),
      f₂ = (fun m : SlotValMap ctx =>
        (match m.getTyped? (.loan 12) u64Sym with
         | some a => pure (m.insertIfAbsent (.proj 10 r0) u64Sym a)
         | none => pure m : ITree (termE ⊕ₑ EmptyE) (SlotValMap ctx))) →
      ((((({ vals := ((SymValEnv.empty ctx).insert 2 u64Sym u5).insert 3 u64Sym u10,
              slots := (SlotValMap.empty ctx).insert (.loan 4) u64Sym u10,
              backs := initParamBacks ctx initRes } : SymExecEnv ctx).insertVal
            10 mutU64Ty (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5)).insertBack 1
          (fun m => pure (valToSymBRelay [] ctx 10 mutU64Ty (.borrowMut 3 (.sym 2 u64Sym)) m))).insertVal
        11 u64Sym (cast (ctx.carrier_ref r0 u64Sym .Mut) (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5))).insertBack 2
        f₂).insertSlot (.loan 12) u64Sym
        (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 77⟩) =
      e3 := by
    rintro f₂ rfl
    rw [h_eq1]
  refine Eq.mp (congrArg (· = pure (u77, u10)) ?_) h_bind3
  refine hb_cong (congrArg (execEndAbsBack ctx 2 [] [])
    (h_eq3 _ (by funext m; cases m.getTyped? (.loan 12) u64Sym <;> rfl)).symm) ?_
  · funext e4'
    refine hb_cong rfl ?_
    funext e5'
    refine hb_cong ?_ ?_
    · cases symValLookupFn ctx 20 u64Sym e5' <;> rfl
    · funext env_end
      dsimp only [c₀, specChoice, r0]

/-- Canary 7 (`[P1-3]` Nested-Borrow `pipeAbsIds` + `splitPendingMutBorrow` Relay on
    `set_nested<'a, 'b>(pp: &'a mut &'b mut u64, y: &'b mut u64) { *pp = y; }`):
    exercises `initParamBacks` (`main_'a`, `pipe_'b`, `main_'b`) → `ReorgOneWithEnv.splitPendingMutBorrow` →
    `synthesizeFinalBackTuple`, confirming `'a`, `pipe_'b`, and `'b` all relay cleanly without `ITree.ub`. -/
private def r1LLBC : MiniRust.LLBC.Region := .Var { depth := 0, id := 1, isFree := true }
private def refU64B_LLBC : MiniRust.LLBC.Ty := .Ref u64LLBC .Mut r1LLBC
private def refRefLLBC : MiniRust.LLBC.Ty := .Ref refU64B_LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })

private def setNestedFd : MiniRust.LLBC.FunDecl :=
  { id := 3, itemMeta := { name := "set_nested", shortName := "set_nested" }
    generics :=
      { numRegions := 2
        regionsOutlive := [(r1LLBC, .Var { depth := 0, id := 0, isFree := true })] }
    signature := { inputs := [refRefLLBC, refU64B_LLBC], output := unitLLBCCanary }
    body := some
      { argCount := 2
        locals :=
          [ { index := 0, ty := unitLLBCCanary }
          , { index := 1, ty := refRefLLBC }
          , { index := 2, ty := refU64B_LLBC } ]
        body := { statements := [.Return] } } }

private def setNestedInfo : InferredSigSlots :=
  { sig :=
      { regions := [.free 0, .free 1]
        inputs := [.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut, .ref (.free 1) u64Sym .Mut]
        output := .unit
        outlives := [(.free 1, .free 0)] }
    remSlotTys := [(.free 1, [u64Sym])]
    remEdgeSlotTys := []
    outlivesDagOrder := [.free 0, .free 1]
    isDag := true }

private def setNestedEndState : SymState :=
  { (SymState.empty.setLocal 0 (.live (.tuple [])))
      |>.setLocal 1 (.live (.bot (.ref .erased (.ref (.free 1) u64Sym .Mut) .Mut)))
      |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
    abs :=
      [ { id := 0, regions := [.free 0], parents := [],
          entries := [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))], canEnd := false }
      , { id := 2, regions := [.free 1], parents := [0],
          entries := [.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true, .borrowMut 4 (.ignored u64Sym)],
          canEnd := false }
      , { id := 1, regions := [.free 1], parents := [2],
          entries := [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
                      .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
          canEnd := false } ] }

private theorem setNested_init_some : (mkInitSymResult? emptySemCrate setNestedFd).isSome = true := by cbv

private theorem setNested_fin_some :
    ((mkInitSymResult? emptySemCrate setNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r setNestedEndState)).isSome = true := by cbv

private theorem setNested_fin_fields :
    ((mkInitSymResult? emptySemCrate setNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r setNestedEndState)).map (fun p => (p.2.info, p.2.backClosures)) =
    some (setNestedInfo,
      [ { region := .free 0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
          inEntries := [], outEntries := [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))] }
      , { region := .free 1, isPipe := true, absId := 2, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
          inEntries := [.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true],
          outEntries := [.borrowMut 4 (.ignored u64Sym)] }
      , { region := .free 1, isPipe := false, absId := 1, inSlotTys := [u64Sym],
          outSlotTys := [u64Sym, u64Sym], inEntries := [.loanMut 4 u64Sym],
          outEntries := [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
                         .borrowMut 2 (.ignored u64Sym)] } ]) := by cbv

private theorem setNested_fin_ret :
    ((mkInitSymResult? emptySemCrate setNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r setNestedEndState)).map (·.2.retVal) =
    some (.tuple []) := by cbv

private theorem setNested_init_fields :
    (mkInitSymResult? emptySemCrate setNestedFd).map (fun r =>
      (r.mainAbsIds, r.pipeAbsIds, r.extEntries (.free 0), r.extEntries (.free 1),
       r.extEntriesPipe (.free 1), r.info.sig.inputs, r.paramVals,
       r.state.findAbs? 0, r.state.findAbs? 1)) =
    some
      ([(.free 0, 0), (.free 1, 1)], [(.free 1, 2)],
       [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))],
       [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1], .borrowMut 2 (.ignored u64Sym)],
       [.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true],
       [.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut, .ref (.free 1) u64Sym .Mut],
       [.borrowMut 3 (.symB 2 (.ref (.free 1) u64Sym .Mut)), .borrowMut 4 (.sym 3 u64Sym)],
       some { id := 0, regions := [.free 0], parents := [],
              entries := [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut)),
                          .loanMut 3 (.ref (.free 1) u64Sym .Mut)], canEnd := false },
       some { id := 1, regions := [.free 1], parents := [2],
              entries := [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
                          .borrowMut 2 (.ignored u64Sym),
                          .projLoans 2 (.ref (.free 1) u64Sym .Mut) [.free 1],
                          .loanMut 4 u64Sym], canEnd := false }) := by cbv

private theorem setNested_refB_facts :
    (SymTy.ref (.free 1) u64Sym .Mut).hasBorrows = true ∧
    (SymTy.ref (.free 1) u64Sym .Mut).nestedMutShapeOk = true ∧
    (SymTy.ref (.free 1) u64Sym .Mut).containsRegion (.free 1) = true ∧
    (SymTy.ref (.free 1) u64Sym .Mut).giveBackSlotTy? [.free 1] = some u64Sym := by cbv

private theorem setNested_slot_facts :
    setNestedInfo.sig.nestedInnerRegions.contains (.free 0) = false ∧
    setNestedInfo.sig.nestedInnerRegions.contains (.free 1) = true ∧
    mainInSlotTysAt setNestedInfo (.free 0) = [] ∧
    mainOutSlotTysAt setNestedInfo (.free 0) = [u64Sym] ∧
    pipeInSlotTysAt setNestedInfo (.free 1) = [u64Sym] ∧
    pipeOutSlotTysAt setNestedInfo (.free 1) = [u64Sym] ∧
    mainInSlotTysAt setNestedInfo (.free 1) = [u64Sym] ∧
    mainOutSlotTysAt setNestedInfo (.free 1) = [u64Sym, u64Sym] := by
  have hc_u0 : SymTy.collectNestedOuterRegions (.free 0) .unit = [] := by cbv
  have hc_u1 : SymTy.collectNestedOuterRegions (.free 1) .unit = [] := by cbv
  have hc_u64_0 : SymTy.collectNestedOuterRegions (.free 0) u64Sym = [] := by cbv
  have hc_u64_1 : SymTy.collectNestedOuterRegions (.free 1) u64Sym = [] := by cbv
  have hu_hb : u64Sym.hasBorrows = false := by cbv
  have hc_r1_0 : SymTy.collectNestedOuterRegions (.free 0) (.ref (.free 1) u64Sym .Mut) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; dsimp only; rw [hc_u64_0, hu_hb]; simp
  have hc_r1_1 : SymTy.collectNestedOuterRegions (.free 1) (.ref (.free 1) u64Sym .Mut) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; dsimp only; rw [hc_u64_1, hu_hb]; simp
  have hc_r0_0 : SymTy.collectNestedOuterRegions (.free 0) (.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; dsimp only; rw [hc_r1_0]; simp
  have hrb := setNested_refB_facts
  have hc_r0_1 : SymTy.collectNestedOuterRegions (.free 1) (.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut) = [.free 0] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; dsimp only; rw [hc_r1_1]
    simp [hrb.1, hrb.2.1, hrb.2.2.1]; rfl
  have h_outer_0 : setNestedInfo.sig.outerRegionsOfInner (.free 0) = [] := by
    simp only [SymFunSig.outerRegionsOfInner, setNestedInfo, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hc_r0_0, hc_r1_0, hc_u0]; rfl
  have h_outer_1 : setNestedInfo.sig.outerRegionsOfInner (.free 1) = [.free 0] := by
    simp only [SymFunSig.outerRegionsOfInner, setNestedInfo, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hc_r0_1, hc_r1_1, hc_u1]; rfl
  have h_act : setNestedInfo.sig.activeRegions = [.free 0, .free 1] := rfl
  have h_ni_list : setNestedInfo.sig.nestedInnerRegions = [.free 1] := by
    unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion
    rw [h_act, List.filter_cons, List.filter_cons, List.filter_nil, h_outer_0, h_outer_1]
    rfl
  have h_ni0 : setNestedInfo.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [h_ni_list]; decide
  have h_ni1 : setNestedInfo.sig.nestedInnerRegions.contains (.free 1) = true := by
    rw [h_ni_list]; decide
  have h_outl_0 : outlivesChildrenFor setNestedInfo.sig (.free 0) = [] := by
    simp only [outlivesChildrenFor, h_act, h_ni_list]; simp [setNestedInfo]
  have h_outl_1 : outlivesChildrenFor setNestedInfo.sig (.free 1) = [] := by
    simp only [outlivesChildrenFor, h_act, h_ni_list]; rw [h_outer_1]; simp [setNestedInfo]
  have h_mIn0 : mainInSlotTysAt setNestedInfo (.free 0) = [] := by
    dsimp only [mainInSlotTysAt, outlInSlotTysAt]; rw [h_ni0, h_outl_0]
    simp [setNestedInfo, SymTy.mutBorrowSlotTysAt, SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt]
  have h_mOut0 : mainOutSlotTysAt setNestedInfo (.free 0) = [u64Sym] := by
    dsimp only [mainOutSlotTysAt, outerChildSlotTysAt, SymFunSig.backOutSlotTysAt]
    rw [h_ni0, h_ni_list, h_act]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h_f : ([RegionVar.free 1].filter (fun ρ_in => (setNestedInfo.sig.outerRegionsOfInner ρ_in).contains (.free 0))) = [.free 1] := by
      simp [h_outer_1]
    have h_f2 : ([RegionVar.free 0, RegionVar.free 1].filter (fun r_long => (outlivesChildrenFor setNestedInfo.sig r_long).contains (.free 0))) = [] := by
      simp [h_outl_0, h_outl_1]
    rw [h_f, h_f2]; simp only [setNestedInfo, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def,
      SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def, SymTy.dagOuterEdgeSlotTysFor.eq_def]
    simp
  have h_pIn1 : pipeInSlotTysAt setNestedInfo (.free 1) = [u64Sym] := by
    dsimp only [pipeInSlotTysAt]; rw [h_outer_1, h_act]
    simp only [setNestedInfo, List.filter_cons, List.filter_nil, List.contains_cons, beq_self_eq_true,
      ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.dagOuterEdgeSlotTysFor.eq_def]
    simp [hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2]
  have h_pOut1 : pipeOutSlotTysAt setNestedInfo (.free 1) = [u64Sym] := by
    dsimp only [pipeOutSlotTysAt]; rw [SymTy.nestedMutInnerSlotsAt.eq_def]
    simp [setNestedInfo, InferredSigSlots.remSlotTysFor, lookupSlotTys]
  have h_mIn1 : mainInSlotTysAt setNestedInfo (.free 1) = [u64Sym] := by
    dsimp only [mainInSlotTysAt, outlInSlotTysAt]; rw [h_ni1, h_outl_1]
    simp [setNestedInfo, SymTy.mutBorrowSlotTysAt, SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt,
      SymTy.nestedMutInnerSlotsAt, InferredSigSlots.remSlotTysFor, lookupSlotTys]
  have h_mOut1 : mainOutSlotTysAt setNestedInfo (.free 1) = [u64Sym, u64Sym] := by
    dsimp only [mainOutSlotTysAt, outerChildSlotTysAt, SymFunSig.backOutSlotTysAt]
    rw [h_ni1, h_ni_list, h_act]; simp only [↓reduceIte]
    have h_f : ([RegionVar.free 1].filter (fun ρ_in => (setNestedInfo.sig.outerRegionsOfInner ρ_in).contains (.free 1))) = [] := by
      simp [h_outer_1]
    have h_f2 : ([RegionVar.free 0, RegionVar.free 1].filter (fun r_long => (outlivesChildrenFor setNestedInfo.sig r_long).contains (.free 1))) = [] := by
      simp [h_outl_0, h_outl_1]
    rw [h_f, h_f2]; simp only [setNestedInfo, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def,
      SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def,
      SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
    simp [hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2]
  exact ⟨h_ni0, h_ni1, h_mIn0, h_mOut0, h_pIn1, h_pOut1, h_mIn1, h_mOut1⟩

private theorem setNested_finalOut0_init :
    (mkInitSymResult? emptySemCrate setNestedFd).map
      (fun r => finalSpecOutKeys r (.free 0) false [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))]
        (some (.tuple []))) =
    some [.loan 1] := by cbv

private theorem setNested_pipeOut_init :
    (mkInitSymResult? emptySemCrate setNestedFd).map
      (fun r => finalSpecOutKeys r (.free 1) true [.borrowMut 4 (.ignored u64Sym)] (some (.tuple []))) =
    some [.loan 4] := by cbv

private theorem setNested_finalOut1_init :
    (mkInitSymResult? emptySemCrate setNestedFd).map
      (fun r => finalSpecOutKeys r (.free 1) false
        [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1], .borrowMut 2 (.ignored u64Sym)]
        (some (.tuple []))) =
    some [.loan 2, .proj 1 (.free 1)] := by cbv

private theorem symState_opt_eq_of_beq {o : Option SymState} {s : SymState}
    (h : o.map (·.beq s) = some true) : o = some s := by
  obtain ⟨s', hs', hb⟩ := Option.map_eq_some_iff.mp h
  rw [hs', SymState.beq_sound hb]

private theorem setNested_split_facts :
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut
    let v_in : SymVal := .borrowMut 4 (.sym 3 u64Sym)
    let Ω_pre : SymState :=
      { (SymState.empty.setLocal 0 (.live (.bot .unit)))
          |>.setLocal 1 (.live (.borrowMut 3 v_in))
          |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
        abs :=
          [ { id := 0, regions := [r0], parents := [],
              entries := [.borrowMut 1 (.ignored refB), .loanMut 3 refB], canEnd := false }
          , { id := 2, regions := [r1], parents := [0],
              entries := [.symProj 1 refB [r1] true], canEnd := false }
          , { id := 1, regions := [r1], parents := [2],
              entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
              canEnd := false } ] }
    let Ω_s1 : SymState :=
      { (SymState.empty.setLocal 0 (.live (.bot .unit)))
          |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
          |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
        abs := Ω_pre.abs }
    let Ω_s2 : SymState :=
      { (SymState.empty.setLocal 0 (.live (.bot .unit)))
          |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
          |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
        abs :=
          [ { id := 0, regions := [r0], parents := [],
              entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
          , { id := 2, regions := [r1], parents := [0],
              entries := [.symProj 1 refB [r1] true], canEnd := false }
          , { id := 1, regions := [r1], parents := [2],
              entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
              canEnd := false } ] }
    let Ω_post : SymState :=
      { (SymState.empty.setLocal 0 (.live (.bot .unit)))
          |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
          |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
        abs :=
          [ { id := 0, regions := [r0], parents := [],
              entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
          , { id := 2, regions := [r1], parents := [0],
              entries := [.symProj 1 refB [r1] true, .borrowMut 4 (.ignored u64Sym)], canEnd := false }
          , { id := 1, regions := [r1], parents := [2],
              entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
              canEnd := false } ] }
    (SymLoanTarget.absHole 0 1 .hole).read? Ω_pre = some (.loanMut 3 refB) ∧
    (SymHole.localHole 1 .hole).read? Ω_pre = some (.borrowMut 3 v_in) ∧
    (refB.hasBorrows = true ∧ refB.flatMut = true) ∧
    v_in.canSplitPendingMut = true ∧
    splitPendingArgOK [r1] v_in refB = true ∧
    ((SymHole.localHole 1 .hole).write? Ω_pre (.bot (.ref .erased refB .Mut))).map (·.beq Ω_s1) = some true ∧
    Ω_s1.hasBorrowMut 3 = false ∧
    ((SymLoanTarget.absHole 0 1 .hole).replaceWithVal? Ω_s1 (splitPendingByTy [r1] v_in refB).1).map (·.beq Ω_s2) = some true ∧
    Ω_s2.findAbs? 2 = some { id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false } ∧
    (Ω_s2.updateAbsEntries 2
      (({ id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false } : RegionAbs).entries ++
        (splitPendingByTy [r1] v_in refB).2)).beq Ω_post = true := by cbv

private theorem setNested_pipeTargets_v2 :
    (([(SymTy.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut,
        SymVal.borrowMut 3 (.symB 2 (.ref (.free 1) u64Sym .Mut))),
       (SymTy.ref (.free 1) u64Sym .Mut,
        SymVal.borrowMut 4 (.sym 3 u64Sym))]).flatMap fun x =>
      nestedParamPipeSlots (.free 1) x.fst x.snd) =
    [(3, u64Sym)] := by cbv

private theorem setNested_pipeInKeys :
    ([AbsProjEntry.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true].filterMap
      (inSlotKeyOfEntry? (.free 1))) =
    [(BackSlotKey.proj 1 (.free 1), u64Sym)] := by cbv

private theorem setNested_finalIn1 :
    finalSpecInKeys setNestedInfo (.free 1) false [.loanMut 4 u64Sym] = [.loan 4] := by cbv

private theorem setNested_finalIn0 :
    finalSpecInKeys setNestedInfo (.free 0) false [] = [] := by cbv

private theorem setNested_finalOut0 :
    (let allKeys := [AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))].filterMap
        (outSlotKeyOfEntry? (.free 0))
     let n_ext := ([AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))].filterMap
        (outSlotKeyOfEntry? (.free 0))).length
     (partitionLoanBeforeProj (allKeys.take n_ext) ++ allKeys.drop n_ext).map Prod.fst) =
    [.loan 1] := by cbv

private theorem setNested_main1InKeys :
    ([AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
      AbsProjEntry.borrowMut 2 (.ignored u64Sym),
      AbsProjEntry.projLoans 2 (.ref (.free 1) u64Sym .Mut) [.free 1],
      AbsProjEntry.loanMut 4 u64Sym].filterMap (inSlotKeyOfEntry? (.free 1))) =
    [(BackSlotKey.proj 2 (.free 1), u64Sym), (BackSlotKey.loan 4, u64Sym)] := by cbv

private theorem setNested_main1OutKeys :
    ([AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
      AbsProjEntry.borrowMut 2 (.ignored u64Sym)].filterMap (outSlotKeyOfEntry? (.free 1))) =
    [(BackSlotKey.proj 1 (.free 1), u64Sym), (BackSlotKey.loan 2, u64Sym)] := by cbv

private theorem setNested_main0InKeys :
    ([AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut)),
      AbsProjEntry.loanMut 3 (.ref (.free 1) u64Sym .Mut)].filterMap (inSlotKeyOfEntry? (.free 0))) =
    [(BackSlotKey.loan 3, SymTy.ref (.free 1) u64Sym .Mut)] := by cbv

private theorem setNested_main0OutKeys :
    ([AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))].filterMap
      (outSlotKeyOfEntry? (.free 0))) =
    [(BackSlotKey.loan 1, SymTy.ref (.free 1) u64Sym .Mut)] := by cbv

private theorem setNested_finalOut1 :
    (let allKeys := [AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
        AbsProjEntry.borrowMut 2 (.ignored u64Sym)].filterMap (outSlotKeyOfEntry? (.free 1))
     let n_ext := ([AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
        AbsProjEntry.borrowMut 2 (.ignored u64Sym)].filterMap (outSlotKeyOfEntry? (.free 1))).length
     (partitionLoanBeforeProj (allKeys.take n_ext) ++ allKeys.drop n_ext).map Prod.fst) =
    [.loan 2, .proj 1 (.free 1)] := by cbv

private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate setNestedFd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut
    let u11 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 11⟩
    let u42 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 42⟩
    let u888 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 888⟩
    ∃ initRes Ω_fin contract,
      let Ω_end : SymState :=
        { (SymState.empty.setLocal 0 (.live (.tuple [])))
            |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
            |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
          abs :=
            [ { id := 0, regions := [r0], parents := [],
                entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
            , { id := 2, regions := [r1], parents := [0],
                entries := [.symProj 1 refB [r1] true, .borrowMut 4 (.ignored u64Sym)], canEnd := false }
            , { id := 1, regions := [r1], parents := [2],
                entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
                canEnd := false } ] }
      checkFinalSymDag? emptySemCrate initRes Ω_end = some (Ω_fin, contract) ∧
      ∃ xf_split : SymExecEnv ctx → ITree (termE ⊕ₑ EmptyE) (SymExecEnv ctx),
        let Ω_preSplit : SymState :=
          { (SymState.empty.setLocal 0 (.live (.bot .unit)))
              |>.setLocal 1 (.live (.borrowMut 3 (.borrowMut 4 (.sym 3 u64Sym))))
              |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
            abs :=
              [ { id := 0, regions := [r0], parents := [],
                  entries := [.borrowMut 1 (.ignored refB), .loanMut 3 refB], canEnd := false }
              , { id := 2, regions := [r1], parents := [0],
                  entries := [.symProj 1 refB [r1] true], canEnd := false }
              , { id := 1, regions := [r1], parents := [2],
                  entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
                  canEnd := false } ] }
        let Ω_postSplit : SymState :=
          { (SymState.empty.setLocal 0 (.live (.bot .unit)))
              |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
              |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
            abs :=
              [ { id := 0, regions := [r0], parents := [],
                  entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
              , { id := 2, regions := [r1], parents := [0],
                  entries := [.symProj 1 refB [r1] true, .borrowMut 4 (.ignored u64Sym)], canEnd := false }
              , { id := 1, regions := [r1], parents := [2],
                  entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
                  canEnd := false } ] }
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_preSplit Ω_postSplit xf_split ∧
        let env_pre : SymExecEnv ctx :=
          { vals := (SymValEnv.empty ctx).insert 3 u64Sym u42
            slots := (SlotValMap.empty ctx).insert (.proj 2 r1) u64Sym u11
            backs := initParamBacks ctx initRes }
        ∃ hty : BackClosureTuple EmptyE emptySemCrate setNestedFd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap =
            ((Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
             ((ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
              (ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)))),
          (do
            let env_end ← xf_split env_pre
            let backs := cast hty (synthesizeFinalBackTuple ctx initRes contract env_end)
            pure (← backs.1 (), ← backs.2.1 u888, ← backs.2.2 u888)) =
          pure (u42, u888, (u888, u11)) := by
  intro ctx r0 r1 refB u11 u42 u888
  have hinit : (mkInitSymResult? emptySemCrate setNestedFd).isSome = true := setNested_init_some
  obtain ⟨initRes, hres⟩ := Option.isSome_iff_exists.mp hinit
  let Ω_end : SymState := setNestedEndState
  have hfin0 : ((mkInitSymResult? emptySemCrate setNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).isSome = true := setNested_fin_some
  rw [hres] at hfin0
  obtain ⟨⟨Ω_fin, contract⟩, hfin⟩ := Option.isSome_iff_exists.mp hfin0
  refine ⟨initRes, Ω_fin, contract, hfin, ?_⟩
  let sglob := StaticGlobalSig.empty ctx
  let valOfSplit : SymExecEnv ctx → Option (ctx.carrier refB) :=
    fun env => (env.vals 3 u64Sym).map (cast (ctx.carrier_ref r1 u64Sym .Mut).symm)
  let Ω_preSplit : SymState :=
    { (SymState.empty.setLocal 0 (.live (.bot .unit)))
        |>.setLocal 1 (.live (.borrowMut 3 (.borrowMut 4 (.sym 3 u64Sym))))
        |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
      abs :=
        [ { id := 0, regions := [r0], parents := [],
            entries := [.borrowMut 1 (.ignored refB), .loanMut 3 refB], canEnd := false }
        , { id := 2, regions := [r1], parents := [0],
            entries := [.symProj 1 refB [r1] true], canEnd := false }
        , { id := 1, regions := [r1], parents := [2],
            entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
            canEnd := false } ] }
  have hvalSplit : ∀ env (a : ctx.carrier refB),
      valOfSplit env = some a ↔ EvalSymVal emptySemCrate [] ctx sglob Ω_preSplit env.vals
        (.borrowMut 4 (.sym 3 u64Sym)) refB a := by
    intro env a; dsimp only [valOfSplit]; rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a', ha', rfl⟩; exact .borrowMut (.sym ha' (by simp [SymTy.eqUpToErasedRegions]) rfl)
    · intro h; dsimp only [refB] at h; cases h with
      | borrowMut hi => cases hi with | sym hget _ _ => exact ⟨_, hget, rfl⟩
  let Ω_split1 : SymState :=
    { (SymState.empty.setLocal 0 (.live (.bot .unit)))
        |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
        |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
      abs :=
        [ { id := 0, regions := [r0], parents := [],
            entries := [.borrowMut 1 (.ignored refB), .loanMut 3 refB], canEnd := false }
        , { id := 2, regions := [r1], parents := [0],
            entries := [.symProj 1 refB [r1] true], canEnd := false }
        , { id := 1, regions := [r1], parents := [2],
            entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
            canEnd := false } ] }
  let Ω_split2 : SymState :=
    { (SymState.empty.setLocal 0 (.live (.bot .unit)))
        |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
        |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
      abs :=
        [ { id := 0, regions := [r0], parents := [],
            entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
        , { id := 2, regions := [r1], parents := [0],
            entries := [.symProj 1 refB [r1] true], canEnd := false }
        , { id := 1, regions := [r1], parents := [2],
            entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
            canEnd := false } ] }
  have hspf := setNested_split_facts
  have hSplit : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω_preSplit _ _ :=
    ReorgOneWithEnv.splitPendingMutBorrow (outerId := 0) (pipeId := 2) (idx := 1)
      (h_bor := .localHole 1 .hole) (ℓ := 3) (ty_in := refB) (v_inner := .borrowMut 4 (.sym 3 u64Sym))
      (R_reg := [r1]) (Ω₁ := Ω_split1) (Ω₂ := Ω_split2)
      valOfSplit (by decide) hspf.1
      (by decide) hspf.2.1 ⟨rfl, rfl⟩
      hspf.2.2.1 hspf.2.2.2.1 hspf.2.2.2.2.1 (by decide) (symState_opt_eq_of_beq hspf.2.2.2.2.2.1)
      (SymState.not_containsBorrowMut_of_hasBorrowMut_false hspf.2.2.2.2.2.2.1)
      (symState_opt_eq_of_beq hspf.2.2.2.2.2.2.2.1) hspf.2.2.2.2.2.2.2.2.1 (by decide) (by simp) hvalSplit
  let Ω_postSplit_lit : SymState :=
    { (SymState.empty.setLocal 0 (.live (.bot .unit)))
        |>.setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
        |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
      abs :=
        [ { id := 0, regions := [r0], parents := [],
            entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
        , { id := 2, regions := [r1], parents := [0],
            entries := [.symProj 1 refB [r1] true, .borrowMut 4 (.ignored u64Sym)], canEnd := false }
        , { id := 1, regions := [r1], parents := [2],
            entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym],
            canEnd := false } ] }
  have hSplitEq :
      Ω_split2.updateAbsEntries 2
        (({ id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true],
            canEnd := false } : RegionAbs).entries ++
          (splitPendingByTy [r1] (.borrowMut 4 (.sym 3 u64Sym)) refB).2) =
      Ω_postSplit_lit := SymState.beq_sound hspf.2.2.2.2.2.2.2.2.2
  rw [hSplitEq] at hSplit
  refine ⟨_, hSplit, ?_⟩
  have h_fin_all := setNested_fin_fields
  rw [hres, hfin] at h_fin_all
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h_fin_all
  obtain ⟨hcInfo, hcSpecs⟩ := h_fin_all
  have h_init_all := setNested_init_fields
  rw [hres] at h_init_all
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h_init_all
  obtain ⟨hiMain, hiPipe, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams, hiAbs0, hiAbs1⟩ := h_init_all
  have h_fin_ret := setNested_fin_ret
  rw [hres, hfin] at h_fin_ret
  have hcRet := Option.some.inj h_fin_ret
  rcases contract with ⟨cRet, cInfo, cBacks⟩
  dsimp only at hcInfo hcSpecs hcRet ⊢
  subst hcRet; subst hcInfo; subst hcSpecs
  have h_ord : setNestedInfo.outlivesDagOrder = [r0, r1] := rfl
  obtain ⟨h_ni0, h_ni1, h_mIn0, h_mOut0, h_pIn1, h_pOut1, h_mIn1, h_mOut1⟩ := setNested_slot_facts
  have hty : BackClosureTuple EmptyE emptySemCrate setNestedFd ctx.tyCarriers ctx.constVals ctx.dicts
      setNestedInfo ctx.adtMap =
      ((Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
       ((ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
        (ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)))) := by
    dsimp only [BackClosureTuple]; rw [h_ord]
    dsimp only [rightProdType, BackRegionClosure, r0, r1]
    simp only [List.map_cons, List.map_nil, h_ni0, h_ni1, Bool.false_eq_true, ↓reduceIte]
    rw [h_mIn0, h_mOut0, h_pIn1, h_pOut1, h_mIn1, h_mOut1]; rfl
  refine ⟨hty, ?_⟩
  let env_pre : SymExecEnv ctx :=
    { vals := (SymValEnv.empty ctx).insert 3 u64Sym u42
      slots := (SlotValMap.empty ctx).insert (.proj 2 r1) u64Sym u11
      backs := initParamBacks ctx initRes }
  let env_end : SymExecEnv ctx :=
    let env₁ := env_pre.insertSlot (.loan 3) refB (cast (ctx.carrier_ref r1 u64Sym .Mut).symm u42)
    let oldPipe := env₁.backs 2
    env₁.insertBack 2 fun m => do
      let m₁ ← oldPipe m
      pure (splitPendingRelay ctx 3 [r1] (.borrowMut 4 (.sym 3 u64Sym)) refB m₁)
  let c₀ : FinalSymContract :=
    { retVal := .tuple [], info := setNestedInfo,
      backClosures :=
        [ { region := r0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
            inEntries := [], outEntries := [.borrowMut 1 (.ignored refB)] }
        , { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
            inEntries := [.symProj 1 refB [r1] true], outEntries := [.borrowMut 4 (.ignored u64Sym)] }
        , { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
            inEntries := [.loanMut 4 u64Sym],
            outEntries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] } ] }
  have h00 : ((0 : AbsId) == 0) = true := rfl
  have h11 : ((1 : AbsId) == 1) = true := rfl
  have h22 : ((2 : AbsId) == 2) = true := rfl
  have h02 : ((0 : AbsId) == 2) = false := rfl
  have h01 : ((0 : AbsId) == 1) = false := rfl
  have h20 : ((2 : AbsId) == 0) = false := rfl
  have h21 : ((2 : AbsId) == 1) = false := rfl
  have h10 : ((1 : AbsId) == 0) = false := rfl
  have h12 : ((1 : AbsId) == 2) = false := rfl
  have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
  have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
  have hk33 : (BackSlotKey.loan 3 == BackSlotKey.loan 3) = true := rfl
  have hk44 : (BackSlotKey.loan 4 == BackSlotKey.loan 4) = true := rfl
  have hk42 : (BackSlotKey.loan 4 == BackSlotKey.loan 2) = false := rfl
  have hk2_p2 : (BackSlotKey.loan 2 == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hk2_p1 : (BackSlotKey.loan 2 == BackSlotKey.proj 1 (.free 1)) = false := rfl
  have hkp1 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.proj 1 (.free 1)) = true := rfl
  have hkp2 : (BackSlotKey.proj 2 (.free 1) == BackSlotKey.proj 2 (.free 1)) = true := rfl
  have hki3 : (BackSlotKey.loanInner 3 (.free 1) == BackSlotKey.loanInner 3 (.free 1)) = true := rfl
  have hk3_p2 : (BackSlotKey.loan 3 == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hkp1_l2 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.loan 2) = false := rfl
  have hkp2_l3 : (BackSlotKey.proj 2 (.free 1) == BackSlotKey.loan 3) = false := rfl
  have hkp2_l4 : (BackSlotKey.proj 2 (.free 1) == BackSlotKey.loan 4) = false := rfl
  have hki3_l4 : (BackSlotKey.loanInner 3 (.free 1) == BackSlotKey.loan 4) = false := rfl
  have hk4_p1 : (BackSlotKey.loan 4 == BackSlotKey.proj 1 (.free 1)) = false := rfl
  have hk4_p2 : (BackSlotKey.loan 4 == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hk4_i3 : (BackSlotKey.loan 4 == BackSlotKey.loanInner 3 (.free 1)) = false := rfl
  have hk1_3 : (BackSlotKey.loan 1 == BackSlotKey.loan 3) = false := rfl
  have hk1_p2 : (BackSlotKey.loan 1 == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hki3_p1 : (BackSlotKey.loanInner 3 (.free 1) == BackSlotKey.proj 1 (.free 1)) = false := rfl
  have hki3_3 : (BackSlotKey.loanInner 3 (.free 1) == BackSlotKey.loan 3) = false := rfl
  have hki3_p2 : (BackSlotKey.loanInner 3 (.free 1) == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hk4_3 : (BackSlotKey.loan 4 == BackSlotKey.loan 3) = false := rfl
  have hkp1_l4 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.loan 4) = false := rfl
  have hkp1_l3 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.loan 3) = false := rfl
  have hkp1_p2 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hk2_l3 : (BackSlotKey.loan 2 == BackSlotKey.loan 3) = false := rfl
  have hk2_l4 : (BackSlotKey.loan 2 == BackSlotKey.loan 4) = false := rfl
  have h_cl_m0 : ∀ inS outS, inS = [] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r0 false inS outS)
        (fun _ : Unit => (pure u42 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x; cases x
    dsimp only [synthesizeSlotClosure]
    have hf0 : c₀.backClosures.find? (fun s => s.region == r0 && s.isPipe == false) =
        some { region := r0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
               inEntries := [], outEntries := [.borrowMut 1 (.ignored refB)] } := by
      dsimp only [c₀, r0, r1, refB]; cbv
    rw [hf0]; dsimp only
    have hin0 : finalSpecInKeys setNestedInfo r0 false [] = [] := by
      dsimp only [r0]; exact setNested_finalIn0
    have hout0 : finalSpecOutKeys initRes r0 false [.borrowMut 1 (.ignored refB)] (some (.tuple [])) = [.loan 1] := by
      have h0 := setNested_finalOut0_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin0, hout0]
    dsimp only [c₀, setNestedInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, env_end, env_pre,
      SymExecEnv.insertBack, SymExecEnv.insertSlot, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]
    rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams]
    dsimp only [refB, r1, r0]
    rw [setNested_main0InKeys, setNested_main0OutKeys]
    simp only [h02, h01, h00, Bool.false_eq_true, ↓reduceIte, LawfulMonad.pure_bind,
      List.zip, List.zipWith, List.foldl]
    have heq_er : (SymTy.ref (.free 1) u64Sym .Mut).eraseSlotTy = u64Sym.eraseSlotTy := by cbv
    simp only [SlotValMap.getTyped?, SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hk33, hk11, hk1_3, hk1_p2, heq_er, Option.isSome, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte, cast_cast, cast_eq, pure]
    have h_ite : (if h : SymTy.ref (.free 1) u64Sym .Mut = u64Sym then some u42 else some u42) = some u42 := by
      split <;> rfl
    rw [h_ite]
  have h_cl_p1 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 true inS outS)
        (fun x : ctx.carrier u64Sym => (pure x : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    have hf2 : c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == true) =
        some { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
               inEntries := [.symProj 1 refB [r1] true], outEntries := [.borrowMut 4 (.ignored u64Sym)] } := by
      dsimp only [c₀, r0, r1, refB]; cbv
    rw [hf2]; dsimp only
    have hin2 : finalSpecInKeys setNestedInfo r1 true [.symProj 1 refB [r1] true] = [.proj 1 r1] := by
      dsimp only [r1, refB]; cbv
    have hout2 : finalSpecOutKeys initRes r1 true [.borrowMut 4 (.ignored u64Sym)] (some (.tuple [])) = [.loan 4] := by
      have h0 := setNested_pipeOut_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin2, hout2]
    dsimp only [c₀, setNestedInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, env_end, env_pre,
      SymExecEnv.insertBack, SymExecEnv.insertSlot, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams]
    dsimp only [refB, r1, r0, List.zip, List.zipWith]
    rw [setNested_pipeInKeys, setNested_pipeTargets_v2]
    simp only [h22, ↓reduceIte, LawfulMonad.pure_bind, List.zipWith, List.foldl]
    simp only [SlotValMap.getTyped?, SlotValMap.insert, hkp1, ↓reduceDIte, cast_eq]
    dsimp only [splitPendingRelay, splitPendingRelayAtSlot]
    simp only [List.foldl]
    rw [setNested_refB_facts.2.2.2]
    have hr11 : (RegionVar.free 1 == RegionVar.free 1) = true := rfl
    simp only [SlotValMap.getTyped?, SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hki3, hki3_p1, hki3_3, hki3_p2, hk44, hk4_i3, hk4_p1, hk4_3, hk4_p2,
      hr11, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq, pure]
  have h_cl_m1 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym, u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 false inS outS)
        (fun x : ctx.carrier u64Sym => (pure (x, u11) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    have hf1 : c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == false) =
        some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
               inEntries := [.loanMut 4 u64Sym],
               outEntries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] } := by
      dsimp only [c₀, r0, r1, refB]; cbv
    rw [hf1]; dsimp only
    have hin1 : finalSpecInKeys setNestedInfo r1 false [.loanMut 4 u64Sym] = [.loan 4] := by
      dsimp only [r1]; exact setNested_finalIn1
    have hout1 : finalSpecOutKeys initRes r1 false [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] (some (.tuple [])) =
        [.loan 2, .proj 1 r1] := by
      have h0 := setNested_finalOut1_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin1, hout1]
    dsimp only [c₀, setNestedInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, env_end, env_pre,
      SymExecEnv.insertBack, SymExecEnv.insertSlot, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams]
    dsimp only [refB, r1, r0, List.zip, List.zipWith]
    rw [setNested_main1InKeys, setNested_main1OutKeys]
    simp only [h12, h11, Bool.false_eq_true, ↓reduceIte, LawfulMonad.pure_bind, List.zipWith, List.foldl]
    simp only [SlotValMap.getTyped?, SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hk44, hk4_p1, hk22, hk2_p1, hk2_l4, hk2_l3, hk2_p2, hkp2, hkp2_l4, hkp2_l3,
      hkp1, hkp1_l4, hkp1_l3, hkp1_p2, hkp1_l2, Option.isSome_none,
      ↓reduceIte, Bool.false_eq_true, ↓reduceDIte, cast_eq, pure]
    rfl
  have h_aux0 : ∀ regs, regs = [r0, r1] →
      HEq (synthesizeFinalBackTupleAux ctx initRes c₀ env_end regs)
        ((fun _ : Unit => (pure u42 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)),
          (fun x : ctx.carrier u64Sym => (pure x : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)),
           fun x : ctx.carrier u64Sym => (pure (x, u11) :
             ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))))) := by
    rintro _ rfl
    rw [synthesizeFinalBackTupleAux]
    have h_l : synthesizeFinalBackTupleAux ctx initRes c₀ env_end [r0] ≍
        (fun _ : Unit => (pure u42 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
      rw [synthesizeFinalBackTupleAux]; dsimp only [c₀, r0]
      simp only [h_ni0, Bool.false_eq_true, ↓reduceDIte]
      exact (cast_heq _ _).trans (h_cl_m0 _ _ h_mIn0 h_mOut0)
    have h_r : synthesizeFinalBackTupleAux ctx initRes c₀ env_end [r1] ≍
        ((fun x : ctx.carrier u64Sym => (pure x : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)),
          fun x : ctx.carrier u64Sym => (pure (x, u11) :
            ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)))) := by
      rw [synthesizeFinalBackTupleAux]; dsimp only [c₀, r1]
      simp only [h_ni1, ↓reduceDIte]
      refine (cast_heq _ _).trans ?_
      have heq_p : ∀ {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂},
          α₁ = α₂ → β₁ = β₂ → a₁ ≍ a₂ → b₁ ≍ b₂ → (a₁, b₁) ≍ (a₂, b₂) := by
        rintro _ _ _ _ _ _ _ _ rfl rfl ha hb; cases eq_of_heq ha; cases eq_of_heq hb; rfl
      exact heq_p
        (by rw [h_pIn1, h_pOut1]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (by rw [h_mIn1, h_mOut1]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (h_cl_p1 _ _ h_pIn1 h_pOut1) (h_cl_m1 _ _ h_mIn1 h_mOut1)
    have heq_p2 : ∀ {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂},
        α₁ = α₂ → β₁ = β₂ → a₁ ≍ a₂ → b₁ ≍ b₂ → (a₁, b₁) ≍ (a₂, b₂) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl ha hb; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    exact heq_p2
      (by dsimp only [List.map, rightProdType, BackRegionClosure, c₀, r0]
          rw [h_ni0, h_mIn0, h_mOut0]
          dsimp only [BackSlotClosure, rightProdType, List.map]; rfl)
      (by dsimp only [List.map, rightProdType, BackRegionClosure, c₀, r1]
          rw [h_ni1, h_pIn1, h_pOut1, h_mIn1, h_mOut1]
          dsimp only [BackSlotClosure, rightProdType, List.map]; rfl)
      h_l h_r
  have h_fn : cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end) =
      ((fun _ : Unit => pure u42, (fun x => pure x, fun x => pure (x, u11)))) :=
    eq_of_heq ((cast_heq hty _).trans (h_aux0 setNestedInfo.outlivesDagOrder h_ord))
  dsimp only [valOfSplit, SymValEnv.insert]
  simp only [↓reduceDIte, and_self, cast_eq, Option.map_some, LawfulMonad.pure_bind]
  change (do
    let backs := cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end)
    pure (← backs.1 (), ← backs.2.1 u888, ← backs.2.2 u888)) = pure (u42, u888, (u888, u11))
  rw [h_fn]
  simp only [LawfulMonad.pure_bind]

/-- Canary 8 (`[P1-1]` Returned Nested Mutable Borrows on
    `id_nested<'a, 'b>(pp: &'a mut &'b mut u64) -> &'a mut &'b mut u64 { pp }`):
    verifies `mkInitSymResult?`, `SymEvalStmtsCharon`, `checkFinalSymDag?`, and that all 3
    synthesized backward closures `('a, pipe_'b, 'b)` execute end-to-end by `cbv` without `ITree.ub`. -/
private abbrev refR1U64LLBC : MiniRust.LLBC.Ty :=
  .Ref u64LLBC .Mut (.Var { depth := 0, id := 1, isFree := true })
private abbrev refR0RefR1U64LLBC : MiniRust.LLBC.Ty :=
  .Ref refR1U64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })

private def idNestedFd : MiniRust.LLBC.FunDecl :=
  { id := 4, itemMeta := { name := "id_nested", shortName := "id_nested" }
    generics := { numRegions := 2 }
    signature := { inputs := [refR0RefR1U64LLBC], output := refR0RefR1U64LLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := refR0RefR1U64LLBC }, { index := 1, ty := refR0RefR1U64LLBC }]
        body :=
          { statements :=
              [ .Assign { kind := .Local 0, ty := refR0RefR1U64LLBC }
                  (.Use (.Move { kind := .Local 1, ty := refR0RefR1U64LLBC })),
                .Return ] } } }

private def idNestedInfo : InferredSigSlots :=
  let r0 : RegionVar := .free 0
  let r1 : RegionVar := .free 1
  let refB : SymTy := .ref r1 u64Sym .Mut
  let refA : SymTy := .ref r0 refB .Mut
  { sig := { regions := [r0, r1], inputs := [refA], output := refA }
    remSlotTys := [], remEdgeSlotTys := [], outlivesDagOrder := [r0, r1], isDag := true }

private def idNestedInitState : SymState :=
  let r0 : RegionVar := .free 0
  let r1 : RegionVar := .free 1
  let refB : SymTy := .ref r1 u64Sym .Mut
  let refA : SymTy := .ref r0 refB .Mut
  { (SymState.empty.setLocal 0 (.live (.bot refA)))
      |>.setLocal 1 (.live (.borrowMut 2 (.symB 2 refB))) with
    abs :=
      [ { id := 0, regions := [r0], parents := [],
          entries := [.borrowMut 1 (.ignored refB), .loanMut 2 refB], canEnd := false }
      , { id := 2, regions := [r1], parents := [0],
          entries := [.symProj 1 refB [r1] true], canEnd := false }
      , { id := 1, regions := [r1], parents := [2],
          entries := [.projBorrows 1 refB [r1], .projLoans 2 refB [r1]], canEnd := false } ] }

private def idNestedMidState : SymState :=
  let r0 : RegionVar := .free 0
  let r1 : RegionVar := .free 1
  let refB : SymTy := .ref r1 u64Sym .Mut
  let refA : SymTy := .ref r0 refB .Mut
  { (SymState.empty.setLocal 0 (.live (.bot refA)))
      |>.setLocal 1 (.live (.bot refA)) with
    abs := idNestedInitState.abs }

private def idNestedAfterMoveState : SymState :=
  let r0 : RegionVar := .free 0
  let r1 : RegionVar := .free 1
  let refB : SymTy := .ref r1 u64Sym .Mut
  let refA : SymTy := .ref r0 refB .Mut
  { (SymState.empty.setLocal 0 (.live (.borrowMut 2 (.symB 2 refB))))
      |>.setLocal 1 (.live (.bot refA)) with
    abs := idNestedInitState.abs }

private def idNestedEndState : SymState :=
  let r0 : RegionVar := .free 0
  let r1 : RegionVar := .free 1
  let refB : SymTy := .ref r1 u64Sym .Mut
  let refA : SymTy := .ref r0 refB .Mut
  { (SymState.empty.setLocal 0 (.live (.borrowMut 2 (.symB 2 refB))))
      |>.setLocal 1 (.live (.bot refA)) with
    abs :=
      [ { id := 0, regions := [r0], parents := [],
          entries := [.loanMut 2 refB, .borrowMut 1 (.ignored refB)], canEnd := false }
      , { id := 2, regions := [r1], parents := [0],
          entries := [.symProj 1 refB [r1] true], canEnd := false }
      , { id := 1, regions := [r1], parents := [2],
          entries := [.projLoans 2 refB [r1], .projBorrows 1 refB [r1]], canEnd := false } ] }

private theorem idNested_init_some : (mkInitSymResult? emptySemCrate idNestedFd).isSome = true := by cbv

private theorem idNested_init_fields :
    (mkInitSymResult? emptySemCrate idNestedFd).map (fun r =>
      (r.state.beq idNestedInitState, r.info, r.mainAbsIds, r.pipeAbsIds,
       r.extEntries (.free 0), r.extEntries (.free 1), r.extEntriesPipe (.free 1),
       r.paramVals, r.state.findAbs? 0, r.state.findAbs? 1)) =
    some
      (true, idNestedInfo, [(.free 0, 0), (.free 1, 1)], [(.free 1, 2)],
       [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))],
       [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1]],
       [.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true],
       [.borrowMut 2 (.symB 2 (.ref (.free 1) u64Sym .Mut))],
       some { id := 0, regions := [.free 0], parents := [],
              entries := [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut)),
                          .loanMut 2 (.ref (.free 1) u64Sym .Mut)], canEnd := false },
       some { id := 1, regions := [.free 1], parents := [2],
              entries := [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1],
                          .projLoans 2 (.ref (.free 1) u64Sym .Mut) [.free 1]], canEnd := false }) := by cbv

private theorem idNested_fin_some :
    ((mkInitSymResult? emptySemCrate idNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r idNestedEndState)).isSome = true := by cbv

private theorem idNested_fin_fields :
    ((mkInitSymResult? emptySemCrate idNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r idNestedEndState)).map
        (fun p => (p.2.retVal, p.2.info, p.2.backClosures)) =
    some (.borrowMut 2 (.symB 2 (.ref (.free 1) u64Sym .Mut)), idNestedInfo,
      [ { region := .free 0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
          inEntries := [.loanMut 2 (.ref (.free 1) u64Sym .Mut)],
          outEntries := [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))] }
      , { region := .free 1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym],
          inEntries := [.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true],
          outEntries := [] }
      , { region := .free 1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
          inEntries := [.projLoans 2 (.ref (.free 1) u64Sym .Mut) [.free 1]],
          outEntries := [.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1]] } ]) := by cbv

private theorem idNested_slot_facts :
    idNestedInfo.sig.nestedInnerRegions = [.free 1] ∧
    mainInSlotTysAt idNestedInfo (.free 0) = [u64Sym] ∧
    mainOutSlotTysAt idNestedInfo (.free 0) = [u64Sym, u64Sym] ∧
    pipeInSlotTysAt idNestedInfo (.free 1) = [u64Sym, u64Sym] ∧
    pipeOutSlotTysAt idNestedInfo (.free 1) = [u64Sym] ∧
    mainInSlotTysAt idNestedInfo (.free 1) = [u64Sym] ∧
    mainOutSlotTysAt idNestedInfo (.free 1) = [u64Sym] := by cbv

private theorem idNested_key_facts :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut
    let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    let stubInit : InitSymResult :=
      { info := idNestedInfo, mainAbsIds := [(.free 0, 0), (.free 1, 1)], pipeAbsIds := [(.free 1, 2)],
        paramVals := [vRet],
        extEntries := fun r =>
          if r == .free 0 then [.borrowMut 1 (.ignored refB)]
          else if r == .free 1 then [.projBorrows 1 refB [.free 1]] else [],
        extEntriesPipe := fun r => if r == .free 1 then [.symProj 1 refB [.free 1] true] else [],
        state := SymState.empty }
    finalSpecInKeys idNestedInfo (.free 0) false [.loanMut 2 refB] = [.loan 2] ∧
    finalSpecOutKeys stubInit (.free 0) false [.borrowMut 1 (.ignored refB)] (some vRet) =
      [.loan 1, .loanInner 2 (.free 1)] ∧
    finalSpecInKeys idNestedInfo (.free 1) true [.symProj 1 refB [.free 1] true] =
      [.proj 1 (.free 1), .callWire 0 777777 0] ∧
    finalSpecOutKeys stubInit (.free 1) true [] (some vRet) = [.loanInner 2 (.free 1)] ∧
    finalSpecInKeys idNestedInfo (.free 1) false [.projLoans 2 refB [.free 1]] = [.proj 2 (.free 1)] ∧
    finalSpecOutKeys stubInit (.free 1) false [.projBorrows 1 refB [.free 1]] (some vRet) =
      [.proj 1 (.free 1)] ∧
    ((([.borrowMut 1 (.ignored refB), .loanMut 2 refB] : List AbsProjEntry).filterMap (inSlotKeyOfEntry? (.free 0))).zip
      ([.borrowMut 1 (.ignored refB)].filterMap (outSlotKeyOfEntry? (.free 0)))) =
      [((.loan 2, refB), (.loan 1, refB))] ∧
    ((([.projBorrows 1 refB [.free 1], .projLoans 2 refB [.free 1]] : List AbsProjEntry).filterMap (inSlotKeyOfEntry? (.free 1))).zip
      ([.projBorrows 1 refB [.free 1]].filterMap (outSlotKeyOfEntry? (.free 1)))) =
      [((.proj 2 (.free 1), u64Sym), (.proj 1 (.free 1), u64Sym))] ∧
    (([.symProj 1 refB [.free 1] true].filterMap (inSlotKeyOfEntry? (.free 1))).zip
      (([SymTy.ref (.free 0) refB .Mut].zip [vRet]).flatMap
        fun (t, v) => nestedParamPipeSlots (.free 1) t v)) =
      [((.proj 1 (.free 1), u64Sym), (2, u64Sym))] := by cbv

private theorem idNested_find_facts :
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut
    let bs : List BackClosureSpec :=
      [ { region := r0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
          inEntries := [.loanMut 2 refB], outEntries := [.borrowMut 1 (.ignored refB)] }
      , { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym],
          inEntries := [.symProj 1 refB [r1] true], outEntries := [] }
      , { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
          inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } ]
    (bs.find? (fun s => s.region == r0 && s.isPipe == false)) =
      some { region := r0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
             inEntries := [.loanMut 2 refB], outEntries := [.borrowMut 1 (.ignored refB)] } ∧
    (bs.find? (fun s => s.region == r1 && s.isPipe == true)) =
      some { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym],
             inEntries := [.symProj 1 refB [r1] true], outEntries := [] } ∧
    (bs.find? (fun s => s.region == r1 && s.isPipe == false)) =
      some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
             inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } := by cbv

private theorem idNested_out0_init :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut
    let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    (mkInitSymResult? emptySemCrate idNestedFd).map
      (fun r => finalSpecOutKeys r (.free 0) false [.borrowMut 1 (.ignored refB)] (some vRet)) =
    some [.loan 1, .loanInner 2 (.free 1)] := by cbv

private theorem idNested_pipeOut_init :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut
    let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    (mkInitSymResult? emptySemCrate idNestedFd).map
      (fun r => finalSpecOutKeys r (.free 1) true [] (some vRet)) =
    some [.loanInner 2 (.free 1)] := by cbv

private theorem idNested_out1_init :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut
    let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    (mkInitSymResult? emptySemCrate idNestedFd).map
      (fun r => finalSpecOutKeys r (.free 1) false [.projBorrows 1 refB [.free 1]] (some vRet)) =
    some [.proj 1 (.free 1)] := by cbv

private theorem idNested_eval_facts :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut
    let refA : SymTy := .ref (.free 0) refB .Mut
    let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    placeSymTy? emptySemCrate 64 { kind := .Local 1, ty := refR0RefR1U64LLBC } = some refA ∧
    placeSymTy? emptySemCrate 64 { kind := .Local 0, ty := refR0RefR1U64LLBC } = some refA ∧
    noAliasedBoxDerefPtr idNestedInitState (SymPlace.ofLocal 1) = true ∧
    noAliasedBoxDerefPtr idNestedMidState (SymPlace.ofLocal 0) = true ∧
    (SymHole.localHole 1 .hole).read? idNestedInitState = some vRet ∧
    ((SymHole.localHole 1 .hole).write? idNestedInitState (.bot refA)).map (·.beq idNestedMidState) = some true ∧
    (SymHole.localHole 0 .hole).read? idNestedMidState = some (.bot refA) ∧
    ((SymHole.localHole 0 .hole).write? idNestedMidState vRet).map (·.beq idNestedAfterMoveState) = some true ∧
    valMatchesErasedTy emptySemCrate [] vRet refA = true ∧
    vRet.hasLoans = false ∧ vRet.srHasNoBot = true ∧ vRet.hasIgnored = false ∧
    idNestedAfterMoveState.getLocal? 0 = some (.live vRet) ∧
    vRet.isOwnedReturned = true := by cbv

private theorem idNested_route_facts :
    (SymTy.ref (.free 1) u64Sym .Mut).eraseSlotTy = u64Sym.eraseSlotTy ∧
    (RegionVar.free 0 != RegionVar.erased &&
      (SymTy.ref (.free 1) u64Sym .Mut).hasBorrows &&
      (SymTy.ref (.free 1) u64Sym .Mut).nestedMutShapeOk) = true ∧
    (([.free 1] : List RegionVar).filter
      (fun ρ_in => ρ_in != .free 0 && (SymTy.ref (.free 1) u64Sym .Mut).containsRegion ρ_in)) = [.free 1] ∧
    (SymTy.ref (.free 1) u64Sym .Mut).giveBackSlotTy? [.free 1] = some u64Sym ∧
    checkPlaceDerefPrefixInit idNestedInitState (SymPlace.ofLocal 1) 16 = true ∧
    resolvePlace? idNestedInitState (SymPlace.ofLocal 1) 16 = some (.localHole 1 .hole) ∧
    checkPlaceDerefPrefixInit idNestedMidState (SymPlace.ofLocal 0) 16 = true ∧
    resolvePlace? idNestedMidState (SymPlace.ofLocal 0) 16 = some (.localHole 0 .hole) ∧
    idNestedAfterMoveState.checkBoxDerefPtrsAlive 16 = true ∧
    (SymVal.bot (.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut)).hasNoLoansOrBorrows = true ∧
    (SymTy.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut).eqUpToRegions
      (.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut) = true := by cbv

private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate idNestedFd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut
    let u11 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 11⟩
    let u22 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 22⟩
    let u33 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 33⟩
    let u44 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 44⟩
    ∃ initRes Ω_fin contract it,
      SymEvalStmtsCharon emptySemCrate [] ctx (StaticGlobalSig.empty ctx)
        ({} : CalleeSpecTable EmptyE emptySemCrate idNestedFd).dropOracle
        ({} : CalleeSpecTable EmptyE emptySemCrate idNestedFd).callOracle 1
        initRes.state (idNestedFd.body.get (by cbv)).body.statements (SymPost.ofRet idNestedAfterMoveState) it ∧
      checkFinalSymDag? emptySemCrate initRes idNestedEndState = some (Ω_fin, contract) ∧
      let env_end : SymExecEnv ctx :=
        { vals := (SymValEnv.empty ctx).insert 2 refB (cast (ctx.carrier_ref r1 u64Sym .Mut).symm u11)
          slots := SlotValMap.empty ctx
          backs := initParamBacks ctx initRes }
      ∃ hty : BackClosureTuple EmptyE emptySemCrate idNestedFd ctx.tyCarriers ctx.constVals ctx.dicts
          contract.info ctx.adtMap =
          ((ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)) ×
           (((ctx.carrier u64Sym × ctx.carrier u64Sym) → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
            (ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)))),
        (do
          let backs := cast hty (synthesizeFinalBackTuple ctx initRes contract env_end)
          pure (← backs.1 u11, ← backs.2.1 (u22, u33), ← backs.2.2 u44)) =
        pure ((u11, u11), u22, u44) := by
  intro ctx r1 refB u11 u22 u33 u44
  have hinit : (mkInitSymResult? emptySemCrate idNestedFd).isSome = true := idNested_init_some
  obtain ⟨initRes, hres⟩ := Option.isSome_iff_exists.mp hinit
  have hfin0 : ((mkInitSymResult? emptySemCrate idNestedFd).bind
      (fun r => checkFinalSymDag? emptySemCrate r idNestedEndState)).isSome = true := idNested_fin_some
  rw [hres] at hfin0
  obtain ⟨⟨Ω_fin, contract⟩, hfin⟩ := Option.isSome_iff_exists.mp hfin0
  have h_init_all := idNested_init_fields
  rw [hres] at h_init_all
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h_init_all
  obtain ⟨hst_beq, hiInfo, hiMain, hiPipe, hiExt0, hiExt1, hiExtPipe1, hiParams, hiAbs0, hiAbs1⟩ := h_init_all
  have hst : initRes.state = idNestedInitState := SymState.beq_sound hst_beq
  have h_fin_all := idNested_fin_fields
  rw [hres, hfin] at h_fin_all
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h_fin_all
  obtain ⟨hcRet, hcInfo, hcSpecs⟩ := h_fin_all
  let sglob := StaticGlobalSig.empty ctx
  let r0 : RegionVar := .free 0
  let refA : SymTy := .ref r0 refB .Mut
  let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
  let valOf : SymExecEnv ctx → Option (ctx.carrier refA) :=
    fun env => (env.vals 2 refB).map (cast (ctx.carrier_ref r0 refB .Mut).symm)
  have hval : ∀ env (a : ctx.carrier refA),
      valOf env = some a ↔ EvalSymVal emptySemCrate [] ctx sglob initRes.state env.vals vRet refA a := by
    intro env a; dsimp only [valOf]; rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact .borrowMut (.symB ha' (by simp [SymTy.eqUpToErasedRegions]) rfl)
    · intro h; dsimp only [vRet, refA, refB] at h; cases h with
      | borrowMut hi => cases hi with | symB hget _ _ => exact ⟨_, hget, rfl⟩
  have hef := idNested_eval_facts
  have hrf := idNested_route_facts
  have hpb1 : PlaceBoundsOk initRes.state (SymPlace.ofLocal 1) :=
    PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) (by rw [hst]; exact hrf.2.2.2.2.1)) (fun _ h => by cases h)
  have hres1 : ResolvePlace initRes.state (SymPlace.ofLocal 1) (.localHole 1 .hole) :=
    resolvePlace?_sound (fuel := 16) (by rw [hst]; exact hrf.2.2.2.2.2.1)
  have hpb0 : PlaceBoundsOk idNestedMidState (SymPlace.ofLocal 0) :=
    PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) hrf.2.2.2.2.2.2.1) (fun _ h => by cases h)
  have hres0 : ResolvePlace idNestedMidState (SymPlace.ofLocal 0) (.localHole 0 .hole) :=
    resolvePlace?_sound (fuel := 16) hrf.2.2.2.2.2.2.2.1
  have hbox0 : noAliasedBoxDerefPtr idNestedMidState (SymPlace.ofLocal 0) = true := hef.2.2.2.1
  have halive : idNestedAfterMoveState.boxDerefPtrsAlive := SymState.checkBoxDerefPtrsAlive_sound hrf.2.2.2.2.2.2.2.2.1
  have hev : SymEvalStmtsCharon emptySemCrate [] ctx sglob
      ({} : CalleeSpecTable EmptyE emptySemCrate idNestedFd).dropOracle
      ({} : CalleeSpecTable EmptyE emptySemCrate idNestedFd).callOracle 1
      initRes.state (idNestedFd.body.get (by cbv)).body.statements (SymPost.ofRet idNestedAfterMoveState) _ :=
    SymEval.cons
      (.assign (.use (EvalOperand.move valOf (.local initRes.state 1 refR0RefR1U64LLBC)
          hpb1 hres1 (by rw [hst]; exact hef.2.2.1) rfl (by rw [hst]; exact hef.2.2.2.2.1)
          hef.2.2.2.2.2.2.2.2.2.1 hef.2.2.2.2.2.2.2.2.2.2.1 hef.2.2.2.2.2.2.2.2.2.2.2.1
          hef.1 hef.2.2.2.2.2.2.2.2.1 (by rw [hst]; exact symState_opt_eq_of_beq hef.2.2.2.2.2.1) hval))
        (.local idNestedMidState 0 refR0RefR1U64LLBC) hpb0 hres0 hbox0 rfl
        hef.2.2.2.2.2.2.1 hrf.2.2.2.2.2.2.2.2.2.1 hef.2.1 hrf.2.2.2.2.2.2.2.2.2.2 (symState_opt_eq_of_beq hef.2.2.2.2.2.2.2.1) rfl (.nil idNestedAfterMoveState halive))
      (.consDiverge (.«return» hef.2.2.2.2.2.2.2.2.2.2.2.2.1 hef.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl))
  refine ⟨initRes, Ω_fin, contract, _, hev, hfin, ?_⟩
  rcases contract with ⟨cRet, cInfo, cBacks⟩
  dsimp only at hcRet hcInfo hcSpecs ⊢
  subst hcRet; subst hcInfo; subst hcSpecs
  have hsf := idNested_slot_facts
  have hkf := idNested_key_facts
  have h_ord : idNestedInfo.outlivesDagOrder = [r0, r1] := rfl
  have h_ni : idNestedInfo.sig.nestedInnerRegions = [r1] := hsf.1
  have h_ni0 : idNestedInfo.sig.nestedInnerRegions.contains r0 = false := by rw [h_ni]; rfl
  have h_ni1 : idNestedInfo.sig.nestedInnerRegions.contains r1 = true := by rw [h_ni]; rfl
  have hty : BackClosureTuple EmptyE emptySemCrate idNestedFd ctx.tyCarriers ctx.constVals ctx.dicts
      idNestedInfo ctx.adtMap =
      ((ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)) ×
       (((ctx.carrier u64Sym × ctx.carrier u64Sym) → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
        (ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)))) := by
    dsimp only [BackClosureTuple]; rw [h_ord]
    dsimp only [List.map, rightProdType, BackRegionClosure]
    rw [h_ni0, h_ni1]
    dsimp only [Bool.false_eq_true, ↓reduceIte, r0, r1]
    rw [hsf.2.1, hsf.2.2.1, hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2]; rfl
  refine ⟨hty, ?_⟩
  let env_end : SymExecEnv ctx :=
    { vals := (SymValEnv.empty ctx).insert 2 refB (cast (ctx.carrier_ref r1 u64Sym .Mut).symm u11)
      slots := SlotValMap.empty ctx
      backs := initParamBacks ctx initRes }
  let c₀ : FinalSymContract :=
    { retVal := vRet, info := idNestedInfo
      backClosures :=
        [ { region := r0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
            inEntries := [.loanMut 2 refB], outEntries := [.borrowMut 1 (.ignored refB)] }
        , { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym],
            inEntries := [.symProj 1 refB [r1] true], outEntries := [] }
        , { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
            inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } ] }
  have h00 : ((0 : AbsId) == 0) = true := rfl
  have h11 : ((1 : AbsId) == 1) = true := rfl
  have h22 : ((2 : AbsId) == 2) = true := rfl
  have h02 : ((0 : AbsId) == 2) = false := rfl
  have h01 : ((0 : AbsId) == 1) = false := rfl
  have h12 : ((1 : AbsId) == 2) = false := rfl
  have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
  have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
  have hki22 : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.loanInner 2 (.free 1)) = true := rfl
  have hk2_i2 : (BackSlotKey.loan 2 == BackSlotKey.loanInner 2 (.free 1)) = false := rfl
  have hk1_i2 : (BackSlotKey.loan 1 == BackSlotKey.loanInner 2 (.free 1)) = false := rfl
  have hkp11 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.proj 1 (.free 1)) = true := rfl
  have hkp22 : (BackSlotKey.proj 2 (.free 1) == BackSlotKey.proj 2 (.free 1)) = true := rfl
  have hkp1_w : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.callWire 0 777777 0) = false := rfl
  have hff := idNested_find_facts
  have h_cl_m0 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym, u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r0 false inS outS)
        (fun x : ctx.carrier u64Sym => (pure (x, x) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r0 && s.isPipe == false) =
      some { region := r0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
             inEntries := [.loanMut 2 refB], outEntries := [.borrowMut 1 (.ignored refB)] } from hff.1]
    dsimp only
    have hin0 : finalSpecInKeys idNestedInfo r0 false [.loanMut 2 refB] = [.loan 2] := hkf.1
    have hout0 : finalSpecOutKeys initRes r0 false [.borrowMut 1 (.ignored refB)] (some vRet) =
        [.loan 1, .loanInner 2 r1] := by
      have h0 := idNested_out0_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin0, hout0]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, env_end, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiParams]
    dsimp only [c₀]; rw [h_ni]
    dsimp only [idNestedInfo, refB, vRet, r0, r1]
    rw [routeRetNestedLoans.eq_def]; dsimp only
    have heq_refB := hrf.1
    have hcnd := hrf.2.1
    have hfilt := hrf.2.2.1
    have hgb := hrf.2.2.2.1
    have hr11 : (RegionVar.free 1 == RegionVar.free 1) = true := rfl
    have hki2_l2 : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.loan 2) = false := rfl
    have hne_ty : u64Sym ≠ SymTy.ref (.free 1) u64Sym .Mut := by intro h; cases h
    simp only [hcnd, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insert, SlotValMap.empty,
      hk22, hki2_l2, heq_refB, hne_ty, ↓reduceDIte, hfilt, List.foldl, hgb, Bool.false_eq_true]
    rw [extractGiveBackSlotFromCarrier?.eq_def]
    simp only [hr11, ↓reduceIte, heq_refB, ↓reduceDIte, cast_cast, cast_eq]
    rw [hkf.2.2.2.2.2.2.1]
    simp only [h02, h01, h00, Bool.false_eq_true, ↓reduceIte, List.foldl,
      SlotValMap.insert, hk22, hk2_i2, heq_refB, hne_ty, ↓reduceDIte, cast_eq]
    rw [LawfulMonad.pure_bind]
    have hki2_l1 : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.loan 1) = false := rfl
    have hk12 : (BackSlotKey.loan 1 == BackSlotKey.loan 2) = false := rfl
    simp only [SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hk12, hk11, hk1_i2, hki2_l1, hki22, hne_ty.symm, heq_refB, Option.isSome,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_cast, cast_eq]
    rfl
  have h_cl_p1 : ∀ inS outS, inS = [u64Sym, u64Sym] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 true inS outS)
        (fun p : ctx.carrier u64Sym × ctx.carrier u64Sym =>
          (pure p.1 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext p; rcases p with ⟨p1, p2⟩
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == true) =
      some { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym],
             inEntries := [.symProj 1 refB [r1] true], outEntries := [] } from hff.2.1]
    dsimp only
    have hin2 : finalSpecInKeys idNestedInfo r1 true [.symProj 1 refB [r1] true] =
        [.proj 1 r1, .callWire 0 777777 0] := hkf.2.2.1
    have hout2 : finalSpecOutKeys initRes r1 true [] (some vRet) = [.loanInner 2 r1] := by
      have h0 := idNested_pipeOut_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin2, hout2]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, env_end, initParamBacks]
    rw [hiMain, hiPipe, hiInfo]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiParams]
    dsimp only [c₀, idNestedInfo, refB, vRet, r0, r1]
    have hl2_kp1 : (BackSlotKey.loan 2 == BackSlotKey.proj 1 (.free 1)) = false := rfl
    have hl2_kw : (BackSlotKey.loan 2 == BackSlotKey.callWire 0 777777 0) = false := rfl
    have hkp1_kw : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.callWire 0 777777 0) = false := rfl
    have hki2_p1 : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.proj 1 (.free 1)) = false := rfl
    have hki2_l2 : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.loan 2) = false := rfl
    have hki2_kw : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.callWire 0 777777 0) = false := rfl
    rw [routeRetNestedLoans.eq_def]; dsimp only
    have hcnd := hrf.2.1
    simp only [hcnd, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insert, SlotValMap.empty,
      hl2_kp1, hl2_kw, Bool.false_eq_true, ↓reduceIte]
    rw [hkf.2.2.2.2.2.2.2.2]
    simp only [h22, ↓reduceIte, List.foldl,
      SlotValMap.insert, hkp1_kw, hkp11, Bool.false_eq_true, ↓reduceDIte, cast_eq]
    rw [LawfulMonad.pure_bind]
    simp only [SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hki2_p1, hki2_kw, hki22, Option.isSome, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq]
  have h_cl_m1 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 false inS outS)
        (fun x : ctx.carrier u64Sym => (pure x :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == false) =
      some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
             inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } from hff.2.2]
    dsimp only
    have hin1 : finalSpecInKeys idNestedInfo r1 false [.projLoans 2 refB [r1]] = [.proj 2 r1] := hkf.2.2.2.2.1
    have hout1 : finalSpecOutKeys initRes r1 false [.projBorrows 1 refB [r1]] (some vRet) = [.proj 1 r1] := by
      have h0 := idNested_out1_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin1, hout1]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, env_end, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiParams]
    dsimp only [c₀, idNestedInfo, refB, vRet, r0, r1]
    have hl2_kp2 : (BackSlotKey.loan 2 == BackSlotKey.proj 2 (.free 1)) = false := rfl
    have hkp1_kp2 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.proj 2 (.free 1)) = false := rfl
    rw [routeRetNestedLoans.eq_def]; dsimp only
    have hcnd := hrf.2.1
    simp only [hcnd, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insert, SlotValMap.empty,
      hl2_kp2, Bool.false_eq_true, ↓reduceIte]
    rw [hkf.2.2.2.2.2.2.2.1]
    simp only [h12, h11, Bool.false_eq_true, ↓reduceIte, List.foldl,
      SlotValMap.insert, hkp22, ↓reduceDIte, cast_eq]
    rw [LawfulMonad.pure_bind]
    simp only [SlotValMap.insertIfAbsent, SlotValMap.insert, SlotValMap.empty,
      hkp1_kp2, hkp11, Option.isSome, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq]
  have h_aux0 : ∀ regs, regs = [r0, r1] →
      HEq (synthesizeFinalBackTupleAux ctx initRes c₀ env_end regs)
        ((fun x : ctx.carrier u64Sym => (pure (x, x) : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)),
          (fun p : ctx.carrier u64Sym × ctx.carrier u64Sym => (pure p.1 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)),
           fun x : ctx.carrier u64Sym => (pure x : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))))) := by
    rintro _ rfl
    rw [synthesizeFinalBackTupleAux]
    have h_l : synthesizeFinalBackTupleAux ctx initRes c₀ env_end [r0] ≍
        (fun x : ctx.carrier u64Sym => (pure (x, x) : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
      rw [synthesizeFinalBackTupleAux]
      have h_ni0' : c₀.info.sig.nestedInnerRegions.contains r0 = false := h_ni0
      simp only [h_ni0', Bool.false_eq_true, ↓reduceDIte]
      exact (cast_heq _ _).trans (h_cl_m0 _ _ hsf.2.1 hsf.2.2.1)
    have h_r : synthesizeFinalBackTupleAux ctx initRes c₀ env_end [r1] ≍
        ((fun p : ctx.carrier u64Sym × ctx.carrier u64Sym => (pure p.1 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)),
          fun x : ctx.carrier u64Sym => (pure x : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)))) := by
      rw [synthesizeFinalBackTupleAux]
      have h_ni1' : c₀.info.sig.nestedInnerRegions.contains r1 = true := h_ni1
      simp only [h_ni1', ↓reduceDIte]
      refine (cast_heq _ _).trans ?_
      have heq_p : ∀ {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂},
          α₁ = α₂ → β₁ = β₂ → a₁ ≍ a₂ → b₁ ≍ b₂ → (a₁, b₁) ≍ (a₂, b₂) := by
        rintro _ _ _ _ _ _ _ _ rfl rfl ha hb; cases eq_of_heq ha; cases eq_of_heq hb; rfl
      exact heq_p
        (by rw [hsf.2.2.2.1, hsf.2.2.2.2.1]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (by rw [hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (h_cl_p1 _ _ hsf.2.2.2.1 hsf.2.2.2.2.1) (h_cl_m1 _ _ hsf.2.2.2.2.2.1 hsf.2.2.2.2.2.2)
    have heq_p2 : ∀ {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂},
        α₁ = α₂ → β₁ = β₂ → a₁ ≍ a₂ → b₁ ≍ b₂ → (a₁, b₁) ≍ (a₂, b₂) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl ha hb; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    exact heq_p2
      (by dsimp only [List.map, rightProdType, BackRegionClosure, c₀, r0]
          rw [h_ni0, hsf.2.1, hsf.2.2.1]
          dsimp only [BackSlotClosure, rightProdType, List.map]; rfl)
      (by dsimp only [List.map, rightProdType, BackRegionClosure, c₀, r1]
          rw [h_ni1, hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2]
          dsimp only [BackSlotClosure, rightProdType, List.map]; rfl)
      h_l h_r
  have h_fn : cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end) =
      (fun x => pure (x, x), (fun p => pure p.1, fun x => pure x)) :=
    eq_of_heq ((cast_heq hty _).trans (h_aux0 idNestedInfo.outlivesDagOrder h_ord))
  change (do
    let backs := cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end)
    pure (← backs.1 u11, ← backs.2.1 (u22, u33), ← backs.2.2 u44)) = pure ((u11, u11), u22, u44)
  rw [h_fn]
  simp only [LawfulMonad.pure_bind]

end LitmusCanaries

end Aeneas.Sym
