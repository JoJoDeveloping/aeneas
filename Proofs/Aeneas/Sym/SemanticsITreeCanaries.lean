import Proofs.Aeneas.Sym.SemanticsITree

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

/-! ### 8 Kernel-Checked Litmus Canaries (`private example`) -/

section LitmusCanaries

private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev u64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))

private def emptySemCrate : MiniRust.LLBC.Reg.Crate :=
  { crateName := "semantics_itree_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: `id_u64` (`{ statements := [0 := Move(1), Return] }`) proves a genuine
    `BorrowChecksCharonGen emptySemCrate idU64Fd idU64Model` certificate (`[P1-1]`, `[P1-2]`). -/
private def idU64Fd : MiniRust.LLBC.Reg.FunDecl :=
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
        have h0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.retVal) = some (.sym 1 u64Sym) := by cbv
        rw [hres, hfin] at h0; exact Option.some.inj h0
      have hcOut : contract.info.sig.output = u64Sym := by
        have h0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.info.sig.output) = some u64Sym := by cbv
        rw [hres, hfin] at h0; exact Option.some.inj h0
      have hcIn : initRes.info.sig.inputs = [u64Sym] := by
        have h0 : (mkInitSymResult? emptySemCrate idU64Fd).map (·.info.sig.inputs) = some [u64Sym] := by cbv
        rw [hres] at h0; exact Option.some.inj h0
      have hcPar : initRes.paramVals = [.sym 1 u64Sym] := by
        have h0 : (mkInitSymResult? emptySemCrate idU64Fd).map (·.paramVals) = some [.sym 1 u64Sym] := by cbv
        rw [hres] at h0; exact Option.some.inj h0
      have hcMut : contract.info.sig.hasNonStaticMutSignature = false := by
        have h0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.info.sig.hasNonStaticMutSignature) = some false := by cbv
        rw [hres, hfin] at h0; exact Option.some.inj h0
      have hcOrd : contract.info.outlivesDagOrder = [] := by
        have h0 : ((mkInitSymResult? emptySemCrate idU64Fd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.info.outlivesDagOrder) = some [] := by cbv
        rw [hres, hfin] at h0; exact Option.some.inj h0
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
          (.assign (Nat.le_refl _) (.use (EvalOperandRange.move (symValLookupFn ctx 1 u64Sym)
            (EvalPlaceExprRange.local _ initRes.state 1 u64LLBC) hpb1 hres1 hbox1 rfl hread1
            (by cbv) (by cbv) (by cbv) (by cbv) hty1 (by cbv) hw1
            (symValLookupFn_spec (hnoPat := by trivial))))
          (EvalPlaceExprRange.local _ Ω_mid 0 u64LLBC) hpb0 hres0 ⟨hbox0, by cbv⟩ rfl hread0 (by cbv) hty0 (by cbv) hw0 rfl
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
      · intro args env₀ _ _ _ ⟨_, hparEnv⟩ hinfC'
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
private def shallowDropCrate : MiniRust.LLBC.Reg.Crate :=
  let boxDropFd : MiniRust.LLBC.Reg.FunDecl :=
    { id := 0
      itemMeta := { name := "alloc::boxed::Box::drop", shortName := "drop", langItem := some "drop" }
      generics := {}
      signature := { inputs := [], output := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩ } }
  { emptySemCrate with funDecls := #[some boxDropFd] }

private abbrev boxU64LLBC : MiniRust.LLBC.Reg.Ty := .Adt ⟨0, ⟨[u64LLBC], [], [], []⟩, some .Box⟩
private abbrev refBoxLLBC : MiniRust.LLBC.Reg.Ty := .Ref boxU64LLBC .Mut .Erased
private abbrev unitLLBC : MiniRust.LLBC.Reg.Ty := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩
private def shallowBPl : MiniRust.LLBC.Reg.Place := { kind := .Local 1, ty := boxU64LLBC }
private def shallowTmpPl : MiniRust.LLBC.Reg.Place := { kind := .Local 2, ty := refBoxLLBC }
private def shallowDestPl : MiniRust.LLBC.Reg.Place := { kind := .Local 3, ty := unitLLBC }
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
private abbrev refU64LLBC : MiniRust.LLBC.Reg.Ty :=
  .Ref u64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })
private abbrev unitRefCanary : MiniRust.LLBC.Reg.TypeDeclRef := ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩
private abbrev unitLLBCCanary : MiniRust.LLBC.Reg.Ty := .Adt unitRefCanary

private def incFd : MiniRust.LLBC.Reg.FunDecl :=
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
        ({ vals := SymValEnv.empty ctx
           backs := initParamBacks ctx initRes } : SymExecEnv ctx).partialApplyKey 0 (.loan 2) u64Sym u99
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
    have h0 : ((mkInitSymResult? emptySemCrate incFd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.info) = some incInfo := by cbv
    rw [hres, hfin] at h0; exact Option.some.inj h0
  have hcSpecs : contract.backClosures = [{ region := .free 0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym], inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] }] := by
    have h0 : ((mkInitSymResult? emptySemCrate incFd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.backClosures) =
        some [{ region := .free 0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym], inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] }] := by cbv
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
  have hiAbs : initRes.state.findAbs? 0 = some { id := 0, regions := [.free 0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .loanMut 2 u64Sym], canEnd := false } := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.state.findAbs? 0) =
        some (some { id := 0, regions := [.free 0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .loanMut 2 u64Sym], canEnd := false }) := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  have hcRet : contract.retVal = .tuple [] := by
    have h0 : ((mkInitSymResult? emptySemCrate incFd).bind (fun r => checkFinalSymDag? emptySemCrate r Ω_end)).map (·.2.retVal) = some (.tuple []) := by cbv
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
    ({ vals := SymValEnv.empty ctx
       backs := initParamBacks ctx initRes } : SymExecEnv ctx).partialApplyKey 0 (.loan 2) u64Sym
      (cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 99⟩)
  have hiInfo : initRes.info = incInfo := by
    have h0 : (mkInitSymResult? emptySemCrate incFd).map (·.info) = some incInfo := by cbv
    rw [hres] at h0; exact Option.some.inj h0
  let c₀ : FinalSymContract :=
    { retVal := .tuple [], info := incInfo
      backClosures := [{ region := .free 0, isPipe := false, absId := 0,
                         inSlotTys := [], outSlotTys := [u64Sym],
                         inEntries := [], outEntries := [.borrowMut 1 (.ignored u64Sym)] }] }
  have h_inK : finalSpecInKeys incInfo (.free 0) false [] (some (.tuple [])) = [] := by cbv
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
    dsimp only [c₀, env_end, SymExecEnv.partialApplyKey, SymExecEnv.insertBack]
    rw [h_inK, h_outK]
    dsimp only [incInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, initParamBacks]
    rw [hiMain, hiPipe]
    dsimp only [List.foldl]
    rw [hiAbs, hiExt]
    simp only [inSlotKeyOfEntry?, outSlotKeyOfEntry?, List.filterMap, List.zip, List.zipWith,
      List.foldl, readSlotKeysRightProd?, SlotValMap.getTyped?]
    have h00 : ((0 : AbsId) == 0) = true := rfl
    have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
    have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
    simp only [h00, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq, LawfulMonad.pure_bind,
      SlotValMap.union, SlotValMap.insert, hk22, hk11]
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
private def setChoiceFd : MiniRust.LLBC.Reg.FunDecl :=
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

private theorem setChoice_o2_no12 : setChoiceOmega2.allLoans.any (fun x => id x == 12) = false := by cbv

private theorem setChoice_pass3_facts :
    (setChoiceInitState.setLocal 2 (.live (.symB 10 (.ref (.free 0) u64Sym .Mut)))).allBoxDerefPtrPlaces = [] ∧
    fdHoleMatchesStaticTy emptySemCrate 64 setChoiceFd (.localHole 2 .hole) (.ref (.free 0) u64Sym .Mut) = true ∧
    expandSymRefMutReady setChoiceOmega2 10 = true := by cbv

private theorem setChoice_boxEmpty_facts :
    (boxDerefPtrPlacesInVal (.borrowMut 3 (.sym 2 u64Sym))).isEmpty = true ∧
    (boxDerefPtrPlacesInVal (.sym 13 u64Sym)).isEmpty = true := by cbv

private theorem setChoice_join_init_facts :
    (SymHole.localHole 2 .hole).read? setChoiceInitState = some (.borrowMut 3 (.sym 2 u64Sym)) ∧
    setChoiceInitState.hasSym 10 = false ∧ setChoiceInitState.hasAbsId 1 = false ∧
    absListLoanCompat (setChoiceInitState.setLocal 2 (.live (.symB 10 (.ref (.free 0) u64Sym .Mut))))
      [{ id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym)] }] = true := by cbv

private theorem setChoice_mutU64_facts :
    (SymVal.borrowMut 3 (.sym 2 u64Sym)).hasNoLoans = true ∧ (SymVal.borrowMut 3 (.sym 2 u64Sym)).hasNoSymB = true ∧
    (SymVal.borrowMut 3 (.sym 2 u64Sym)).mutBorrowPayloadsPlain = true ∧ (SymVal.borrowMut 3 (.sym 2 u64Sym)).canMove = true ∧
    (SymTy.ref (.free 0) u64Sym .Mut).hasBorrows = true ∧ (SymTy.ref (.free 0) u64Sym .Mut).flatMut = true ∧
    valMatchesErasedTy emptySemCrate [] (.borrowMut 3 (.sym 2 u64Sym)) (.ref (.free 0) u64Sym .Mut) = true ∧
    (SymVal.sym 2 u64Sym).hasNoLoansOrBorrows = true ∧ valMatchesErasedTy emptySemCrate [] (.sym 2 u64Sym) u64Sym = true ∧
    (SymTy.ref (.free 0) u64Sym .Mut).projRegions = [.free 0] := by cbv

private def setChoicePreAbsExp : SymState :=
  ((setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
    { id := 1, regions := [.free 0],
      entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] }).pushAbs
    { id := 2, regions := [.free 0], parents := [],
      entries := [.projBorrows 10 (.ref (.free 0) u64Sym .Mut) [.free 0]], canEnd := true }

private theorem setChoice_preAbsExp_abs :
    setChoicePreAbsExp.abs =
      [ { id := 0, regions := [.free 0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] }
      , { id := 2, regions := [.free 0], parents := [], entries := [.projBorrows 10 (.ref (.free 0) u64Sym .Mut) [.free 0]], canEnd := true } ] := by cbv

private theorem setChoice_preAbsExp_rm2_abs :
    (setChoicePreAbsExp.removeAbs 2).abs =
      [ { id := 0, regions := [.free 0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 (.ref (.free 0) u64Sym .Mut) [.free 0]] } ] := by cbv

private def setChoicePostAbsExp : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
    { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym)] }

private theorem setChoice_postAbsExp_abs :
    setChoicePostAbsExp.abs =
      [ { id := 0, regions := [.free 0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }
      , { id := 1, regions := [.free 0], entries := [.borrowMut 3 (.ignored u64Sym)] } ] := by cbv

private theorem setChoice_postAbsExp_fresh :
    (setChoicePostAbsExp.removeAbs 1).AnonFresh 0 ∧
    (setChoicePostAbsExp.removeAbs 1).hasSym 20 = false := by cbv

private theorem setChoice_postAbsExp_syms_lt :
    ∀ s ∈ (setChoicePostAbsExp.removeAbs 1).allSyms, s < 20 := by
  intro s hs
  rw [mem_allSyms_iff_containsSym] at hs
  rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAs⟩
  · have hx' : (setChoicePostAbsExp.removeAbs 1).getLocal? x = some (.live v) := hx
    simp only [setChoicePostAbsExp, SymState.getLocal?_removeAbs, SymState.getLocal?_pushAbs] at hx'
    by_cases hx2 : x = 2
    · subst hx2; rw [SymState.getLocal?_setLocal_self] at hx'
      injection hx' with h1; injection h1 with h1; subst h1
      simp [SymVal.containsSym] at hv
    · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx2)] at hx'
      dsimp only [setChoiceInitState] at hx'
      change ((((SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1
        (.live (.sym 1 (.scalar .Bool)))).setLocal 2 (.live (.borrowMut 3 (.sym 2 u64Sym)))).setLocal 3
        (.live (.borrowMut 4 (.sym 3 u64Sym)))).getLocal? x = some (.live v) at hx'
      by_cases hx3 : x = 3
      · subst hx3; rw [SymState.getLocal?_setLocal_self] at hx'
        injection hx' with h1; injection h1 with h1; subst h1
        simp [SymVal.containsSym] at hv; subst hv; decide
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx3), SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx2)] at hx'
        by_cases hx1 : x = 1
        · subst hx1; rw [SymState.getLocal?_setLocal_self] at hx'
          injection hx' with h1; injection h1 with h1; subst h1
          simp [SymVal.containsSym] at hv; subst hv; decide
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx1)] at hx'
          by_cases hx0 : x = 0
          · subst hx0; rw [SymState.getLocal?_setLocal_self] at hx'
            injection hx' with h1; injection h1 with h1; subst h1
            simp [SymVal.containsSym] at hv
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx0)] at hx'; simp [SymState.empty, SymState.getLocal?] at hx'
  · dsimp only [setChoicePostAbsExp, setChoiceInitState] at hu
    change SymState.empty.getAnon? u = some v at hu
    simp at hu
  · have hrm : (setChoicePostAbsExp.removeAbs 1).abs =
        [{ id := 0, regions := [.free 0], parents := [],
           entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym),
                       .loanMut 3 u64Sym, .loanMut 4 u64Sym], canEnd := false }] := by cbv
    rw [hrm, List.mem_singleton] at hA; subst hA
    simp [RegionAbs.containsSym, AbsProjEntry.containsSym, SymVal.containsSym] at hAs

private def setChoicePostAbsJoin : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0
    (.borrowMut 3 (.sym 20 u64Sym))

private def setChoicePostEnd2Mid : SymState :=
  (setChoiceInitState.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0
    (.bot (.ref .erased u64Sym .Mut))

private def setChoicePostEnd2 : SymState :=
  { (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.sym 1 (.scalar .Bool)))
      |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
      |>.setLocal 3 (.live (.borrowMut 4 (.sym 3 u64Sym))) |>.setAnon 0 (.bot (.ref .erased u64Sym .Mut)) with
    abs := [{ id := 0, regions := [.free 0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym], canEnd := false }] }

private theorem setChoice_end2_facts :
    (SymLoanTarget.absHole 0 2 .hole).replaceWithVal? setChoicePostEnd2Mid (.sym 20 u64Sym) = some setChoicePostEnd2 ∧
    (SymLoanTarget.absHole 0 2 .hole).read? setChoicePostAbsJoin = some (.loanMut 3 u64Sym) ∧
    (SymHole.anonHole 0 .hole).read? setChoicePostAbsJoin = some (.borrowMut 3 (.sym 20 u64Sym)) ∧
    (SymVal.sym 20 u64Sym).canEndMutBor = true ∧ setChoicePostAbsJoin.UniqueAbsAt 0 ∧
    (SymVal.sym 20 u64Sym).isPlain = true ∧ setChoicePostEnd2Mid.hasBorrowMut 3 = false := by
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
    (SlotValMap.empty ctx).insert (.loan 3) u64Sym a := by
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
    setChoiceInfo.sig.nestedInnerRegions = [] ∧ mainInSlotTysAt setChoiceInfo (.free 0) = [] ∧
    mainOutSlotTysAt setChoiceInfo (.free 0) = [u64Sym, u64Sym] ∧
    finalSpecInKeys setChoiceInfo (.free 0) false [] (some (.tuple [])) = [] ∧
    (let ext := [AbsProjEntry.borrowMut 1 (.ignored u64Sym), AbsProjEntry.borrowMut 2 (.ignored u64Sym)]
     let allKeys := ext.filterMap (outSlotKeyOfEntry? (.free 0))
     (partitionLoanBeforeProj (allKeys.take allKeys.length) ++ allKeys.drop allKeys.length).map Prod.fst) = [.loan 1, .loan 2] ∧
    (([{ region := RegionVar.free 0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym, u64Sym],
         inEntries := [], outEntries := [AbsProjEntry.borrowMut 1 (.ignored u64Sym), AbsProjEntry.borrowMut 2 (.ignored u64Sym)] }] :
       List BackClosureSpec).find? (fun s => s.region == RegionVar.free 0 && s.isPipe == false)) =
      some { region := RegionVar.free 0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym, u64Sym],
             inEntries := [], outEntries := [AbsProjEntry.borrowMut 1 (.ignored u64Sym), AbsProjEntry.borrowMut 2 (.ignored u64Sym)] } := by cbv

private theorem execEndAbsBack_1_u64
    {ctx : PolyTyCtx EmptyE emptySemCrate setChoiceFd}
    (e : SymExecEnv ctx) (v : ctx.carrier u64Sym)
    (hb : e.backs 1 (SlotValMap.empty ctx) = pure ((SlotValMap.empty ctx).insert (.loan 3) u64Sym v)) :
    execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] [] e =
      pure { e.removeBack 1 with vals := e.vals.insert 20 u64Sym v } := by
  rw [execEndAbsBack, hb, LawfulMonad.pure_bind]
  have hk3_3 : (BackSlotKey.loan 3 == BackSlotKey.loan 3) = true := rfl
  simp only [bindReleasedMutSyms?, SlotValMap.getTyped?, SlotValMap.insert,
    hk3_3, ↓reduceIte, ↓reduceDIte, cast_eq, List.foldl]

private theorem mintFreshLoan_fresh_id
    {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (e : SymExecEnv ctx) (ls : List LLBC.Loan) (ℓ : LLBC.Loan)
    (ho : e.innerOrigin = id) (hu : e.usedOrigins = [])
    (hn : ls.any (fun x => id x == ℓ) = false) :
    e.mintFreshLoan ls ℓ = { e with usedOrigins := [ℓ] } := by
  dsimp only [SymExecEnv.mintFreshLoan]
  rw [ho, hu, hn]
  simp only [id, bne_self_eq_false, List.contains_nil, Bool.or_self, Bool.not_false, ↓reduceIte]

private theorem backs_partialApplyMap_removeBack_1
    {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (e : SymExecEnv ctx) (m_p : SlotValMap ctx) :
    ((e.removeBack 2).partialApplyMap 1 m_p).backs 1 (SlotValMap.empty ctx) =
    e.backs 1 (m_p.union (SlotValMap.empty ctx)) := by
  dsimp only [SymExecEnv.partialApplyMap, SymExecEnv.removeBack, SymExecEnv.insertBack]
  simp only [show ((1 : AbsId) == 1) = true from rfl, show ((1 : AbsId) == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]

private theorem backs_partialApplyKey_2
    {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (e : SymExecEnv ctx) (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) (m : SlotValMap ctx) :
    (e.partialApplyKey 2 k τ a).backs 1 m = e.backs 1 m := by
  dsimp only [SymExecEnv.partialApplyKey, SymExecEnv.insertBack]
  simp only [show ((1 : AbsId) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]

private theorem backs_insertBack_2
    {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (e : SymExecEnv ctx) (f : LocalBackClosure ctx) (m : SlotValMap ctx) :
    (e.insertBack 2 f).backs 1 m = e.backs 1 m := by
  dsimp only [SymExecEnv.insertBack]
  simp only [show ((1 : AbsId) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]

private theorem backs_insertBack_1
    {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (e : SymExecEnv ctx) (f : LocalBackClosure ctx) (m : SlotValMap ctx) :
    (e.insertBack 1 f).backs 1 m = f m := by
  dsimp only [SymExecEnv.insertBack]
  simp only [show ((1 : AbsId) == 1) = true from rfl, ↓reduceIte]

private theorem setChoice_tail_eq
    (ctx : PolyTyCtx EmptyE emptySemCrate setChoiceFd)
    (initRes : InitSymResult)
    (u10 u77 : ctx.carrier u64Sym)
    (hu77 : u77 = cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 77⟩)
    (heq_mainOut : finalSpecOutKeys initRes (.free 0) false
      [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] (some (.tuple [])) = [.loan 1, .loan 2])
    (e3 e4 : SymExecEnv ctx)
    (h_e4 : execEndAbsBack ctx 2 [] [(1, 10, [.free 0])] [] e3 = pure e4)
    (he4_b1 : e4.backs 1 (SlotValMap.empty ctx) =
      pure ((SlotValMap.empty ctx).insert (.loan 3) u64Sym u77))
    (hb0_e6 : ({ e4.removeBack 1 with vals := e4.vals.insert 20 u64Sym u77 }.partialApplyKey
      0 (.loan 3) u64Sym u77).backs 0 (SlotValMap.empty ctx) =
      pure (((SlotValMap.empty ctx).insert (.loan 1) u64Sym u77).insert (.loan 2) u64Sym u10))
    (horig_e4 : e4.innerOrigin = id) :
    ∃ hty : BackClosureTuple EmptyE emptySemCrate setChoiceFd ctx.tyCarriers ctx.constVals ctx.dicts setChoiceInfo ctx.adtMap =
        (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)),
      (do
        let e4' ← execEndAbsBack ctx 2 [] [(1, 10, [.free 0])] [] e3
        let e5' ← execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] [] e4'
        let env_end ← (match symValLookupFn ctx 20 u64Sym e5' with
          | some a => pure (e5'.partialApplyKey 0 (.loan 3) u64Sym a)
          | none => Aeneas.ITree.ub "missing endMutLoan value")
        cast hty (synthesizeFinalBackTuple ctx initRes
          { retVal := .tuple [], info := setChoiceInfo,
            backClosures := [{ region := .free 0, isPipe := false, absId := 0, inSlotTys := [],
                               outSlotTys := [u64Sym, u64Sym], inEntries := [],
                               outEntries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] }] }
          env_end) ()) = pure (u77, u10) := by
  subst hu77
  let r0 : RegionVar := .free 0
  let u77 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 77⟩
  let c₀ : FinalSymContract :=
    { retVal := .tuple [], info := setChoiceInfo,
      backClosures := [{ region := r0, isPipe := false, absId := 0, inSlotTys := [],
                         outSlotTys := [u64Sym, u64Sym], inEntries := [],
                         outEntries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] }] }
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
  have heq_mainIn : (finalSpecInKeys setChoiceInfo r0 false [] (some (.tuple []))) = [] := by
    dsimp only [r0]; exact hscsf.2.2.2.1
  let specChoice : BackClosureSpec :=
    { region := r0, isPipe := false, absId := 0, inSlotTys := [],
      outSlotTys := [u64Sym, u64Sym], inEntries := [],
      outEntries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] }
  have h_find : c₀.backClosures.find? (fun s => s.region == r0 && s.isPipe == false) =
      some specChoice := by
    dsimp only [c₀, specChoice, r0]; exact hscsf.2.2.2.2.2
  have hniF : setChoiceInfo.sig.nestedInnerRegions.contains r0 = false := by rw [h_ni]; rfl
  have h_cl_eq : ∀ (inS outS : List SymTy) (env_e : SymExecEnv ctx),
      inS = [] → outS = [u64Sym, u64Sym] →
      env_e.innerOrigin = id →
      env_e.backs 0 (SlotValMap.empty ctx) =
        pure (((SlotValMap.empty ctx).insert (.loan 1) u64Sym u77).insert (.loan 2) u64Sym u10) →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_e r0 false inS outS)
        (fun _ : Unit => (pure (u77, u10) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ _ env_e rfl rfl horig hb0
    apply heq_of_eq; funext x; cases x
    dsimp only [synthesizeSlotClosure]; rw [h_find]
    dsimp only [c₀, specChoice]
    rw [horig, heq_mainIn, heq_mainOut]
    dsimp only [setChoiceInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?]
    rw [hb0, LawfulMonad.pure_bind]
    have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
    have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
    have hk12 : (BackSlotKey.loan 1 == BackSlotKey.loan 2) = false := rfl
    simp only [SlotValMap.getTyped?, SlotValMap.union, SlotValMap.insert,
      hk12, hk11, hk22, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq, pure]
    rfl
  let e5 : SymExecEnv ctx := { e4.removeBack 1 with vals := e4.vals.insert 20 u64Sym u77 }
  let e6 : SymExecEnv ctx := e5.partialApplyKey 0 (.loan 3) u64Sym u77
  have h_e5 : execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] [] e4 = pure e5 :=
    execEndAbsBack_1_u64 e4 u77 he4_b1
  have h_e6_val : e5.vals 20 u64Sym = some u77 := by
    dsimp only [e5, SymValEnv.insert]; simp
  have h_aux : ∀ (regs : List RegionVar), regs = [r0] →
      HEq (synthesizeFinalBackTupleAux ctx initRes c₀ e6 regs)
        (fun _ : Unit => (pure (u77, u10) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ rfl
    rw [synthesizeFinalBackTupleAux]; dsimp only [c₀]
    simp only [hniF, Bool.false_eq_true, ↓reduceDIte]
    exact (cast_heq _ _).trans (h_cl_eq _ _ e6 h_mainIn h_mainOut horig_e4 hb0_e6)
  have h_fn : cast hty (synthesizeFinalBackTuple ctx initRes c₀ e6) =
      fun _ : Unit => pure (u77, u10) :=
    eq_of_heq ((cast_heq hty _).trans (h_aux setChoiceInfo.outlivesDagOrder h_ord))
  rw [h_e4, LawfulMonad.pure_bind, h_e5, LawfulMonad.pure_bind]
  dsimp only [symValLookupFn]
  rw [h_e6_val]
  simp only [LawfulMonad.pure_bind]
  dsimp only [c₀, u77, r0] at h_fn
  exact congrFun h_fn ()

private theorem setChoice_mutU64_noErased :
    (SymTy.ref (.free 0) u64Sym .Mut).allRegions.all (· != .erased) = true := by cbv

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
            { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
            { id := 2, regions := [r0], parents := [], entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true }
        let Ω_postAbsExp :=
          (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
            { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym)] }
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_preAbsExp Ω_postAbsExp xf_absExp ∧
        let Ω_postAbsJoin :=
          (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0 (.borrowMut 3 (.sym 20 u64Sym))
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_postAbsExp Ω_postAbsJoin xf_absJoin ∧
        let Ω_postEnd2 :=
          { (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.sym 1 (.scalar .Bool)))
              |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))
              |>.setLocal 3 (.live (.borrowMut 4 (.sym 3 u64Sym))) |>.setAnon 0 (.bot (.ref .erased u64Sym .Mut)) with
            abs := [{ id := 0, regions := [r0], parents := [], entries := [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym], canEnd := false }] }
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx) Ω_postAbsJoin Ω_postEnd2 xf_end2 ∧
        let env₀ : SymExecEnv ctx :=
          ({ vals := ((SymValEnv.empty ctx).insert 2 u64Sym u5).insert 3 u64Sym u10
             backs := initParamBacks ctx initRes } : SymExecEnv ctx).partialApplyKey 0 (.loan 4) u64Sym u10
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
    rw [hst]; exact setChoice_join_init_facts.1
  have hw_join : (SymHole.localHole 2 .hole).write? initRes.state (.symB 10 mutU64Ty) =
      some (initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty))) := by
    rw [hst]; rfl
  have hmf := setChoice_mutU64_facts
  have hJoin :=
    StateRelStepWithEnv.valToSymB (h := .localHole 2 .hole) (v := .borrowMut 3 (.sym 2 u64Sym))
      (σ := 10) (ty := mutU64Ty) (aid := 1) (regions := [r0])
      (Ω_mid := initRes.state.setLocal 2 (.live (.symB 10 mutU64Ty)))
      valOfJoin hr_join rfl ⟨rfl, SymState.boxDerefPtrsAlive_of_nil (by rw [hst]; exact setChoice_pass3_facts.1)⟩
      hmf.1 setChoice_boxEmpty_facts.1 hmf.2.1 hmf.2.2.1 hmf.2.2.2.1
      hmf.2.2.2.2.1 (by rw [hmf.2.2.2.2.2.2.2.2.2]; simp) hmf.2.2.2.2.2.1 (by dsimp only [r0]; decide)
      setChoice_mutU64_noErased
      ⟨hmf.2.2.2.2.2.2.1, setChoice_pass3_facts.2.1⟩
      (by rw [hst]; cbv)
      ((initRes.state.hasSym_false_iff_symFresh 10).mp (by rw [hst]; exact setChoice_join_init_facts.2.1))
      ((initRes.state.hasAbsId_false_iff_absIdFresh 1).mp (by rw [hst]; exact setChoice_join_init_facts.2.2.1))
      (.mutBorrow (v := .sym 2 u64Sym) 1 [r0] u64Sym (.empty (v := .sym 2 u64Sym) hmf.2.2.2.2.2.2.2.1)
        (by simp) hmf.2.2.2.2.2.2.2.2.1 (by dsimp only [r0]; decide))
      hw_join hvalJoin (by rw [hst]; dsimp only [mutU64Ty, r0]; exact setChoice_join_init_facts.2.2.2)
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
      hw_exp (by rw [hΩ₂_lit]; exact setChoice_pass3_facts.2.2)
  let Ω₄ :=
    ((initRes.state.setLocal 2 (.live (.borrowMut 12 (.int (.Unsigned .U64) 77)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
      { id := 2, regions := [r0], parents := [], entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true }
  let Ω₄_mid :=
    ((initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
      { id := 2, regions := [r0], parents := [], entries := [.projBorrows 10 mutU64Ty [r0], .loanMut 12 u64Sym], canEnd := true }
  let Ω_preAbsExp :=
    ((initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).pushAbs
      { id := 1, regions := [r0], entries := [.borrowMut 3 (.ignored u64Sym), .projLoans 10 mutU64Ty [r0]] }).pushAbs
      { id := 2, regions := [r0], parents := [], entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true }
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
  have hRel2' : ReleaseAbsEntriesSyms false 2 (setChoicePreAbsExp.removeAbs 2) [.projBorrows 10 mutU64Ty [r0]] [] [(1, 10, [r0])] setChoicePostAbsExp :=
    .projBorrows (ancId := 1) (pre := [.borrowMut 3 (.ignored u64Sym)]) (suf := [])
      (by cbv) (by decide) rfl
      (by intro e he; simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at he; subst he; simp [AbsProjEntry.kind])
      (by intro B hB hBne e he
          rw [setChoice_preAbsExp_rm2_abs] at hB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with rfl | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl <;> simp [AbsProjEntry.kind]
          · exact False.elim (hBne rfl))
      (by cbv) (by rw [setChoice_preAbsExp_upd_eq]; exact .nil _)
  have hAbsExp' : ReorgOneWithEnv emptySemCrate [] ctx sglob setChoicePreAbsExp setChoicePostAbsExp
      (execEndAbsBack ctx 2 [] [(1, 10, [r0])] []) :=
    ReorgOneWithEnv.endAbsFlat (aid := 2)
      (A := { id := 2, regions := [r0], parents := [], entries := [.projBorrows 10 mutU64Ty [r0]], canEnd := true })
      (by cbv) (by decide) rfl
      (by intro C hC
          rw [setChoice_preAbsExp_abs] at hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl | rfl <;> decide) hRel2'
  have hAbsExp : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω_preAbsExp Ω_postAbsExp
      (execEndAbsBack ctx 2 [] [(1, 10, [r0])] []) := by
    rw [hΩ_preAbsExp_lit, hΩ_postAbsExp_lit]
    exact hAbsExp'
  let Ω_postAbsJoin :=
    (initRes.state.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut)))).setAnon 0 (.borrowMut 3 (.sym 20 u64Sym))
  have h_paf := setChoice_postAbsExp_fresh
  have hΩ_postAbsJoin_lit : Ω_postAbsJoin = setChoicePostAbsJoin := by
    dsimp only [Ω_postAbsJoin, setChoicePostAbsJoin]; rw [hst]
  have hRel1 : ReleaseAbsEntriesSyms false 1 (Ω_postAbsExp.removeAbs 1) [.borrowMut 3 (.ignored u64Sym)]
      [(3, 20, u64Sym)] [] Ω_postAbsJoin :=
    .borrowMut (u := 0) (σ := 20) (ty := u64Sym) rfl
      ⟨setChoice_ignored_clean.1, setChoice_ignored_clean.2.1⟩ (fun _ => setChoice_ignored_clean.2.2)
      (by rw [hΩ_postAbsExp_lit]; exact h_paf.1)
      ((Ω_postAbsExp.removeAbs 1).hasSym_false_iff_symFresh 20 |>.mp (by rw [hΩ_postAbsExp_lit]; exact h_paf.2))
      (by rw [hΩ_postAbsExp_lit]; exact setChoice_postAbsExp_syms_lt)
      (fun h => False.elim (Bool.false_ne_true (setChoice_ignored_clean.2.2.symm.trans h)))
      (by rw [hΩ_postAbsExp_lit, hΩ_postAbsJoin_lit, setChoice_postAbsJoin_eq]; exact .nil _)
  have hRel1' : ReleaseAbsEntriesSyms false 1 (setChoicePostAbsExp.removeAbs 1) [.borrowMut 3 (.ignored u64Sym)]
      [(3, 20, u64Sym)] [] setChoicePostAbsJoin := by
    rw [← hΩ_postAbsExp_lit, ← hΩ_postAbsJoin_lit]
    exact hRel1
  have hAbsJoin' : ReorgOneWithEnv emptySemCrate [] ctx sglob setChoicePostAbsExp setChoicePostAbsJoin
      (execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] []) :=
    ReorgOneWithEnv.endAbsFlat (aid := 1)
      setChoice_postAbsExp_abs1.1
      setChoice_postAbsExp_abs1.2
      rfl
      (by intro C hC
          rw [setChoice_postAbsExp_abs] at hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> decide) hRel1'
  have hAbsJoin : ReorgOneWithEnv emptySemCrate [] ctx sglob Ω_postAbsExp Ω_postAbsJoin
      (execEndAbsBack ctx 1 [(3, 20, u64Sym)] [] []) := by
    rw [hΩ_postAbsExp_lit, hΩ_postAbsJoin_lit]
    exact hAbsJoin'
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
  have heq_mainOut : (finalSpecOutKeys initRes r0 false
      [.borrowMut 1 (.ignored u64Sym), .borrowMut 2 (.ignored u64Sym)] (some (.tuple []))) = [.loan 1, .loan 2] := by
    have h0 := setChoice_finalOut_init
    rw [hres] at h0; exact Option.some.inj h0
  let env₀ : SymExecEnv ctx :=
    ({ vals := ((SymValEnv.empty ctx).insert 2 u64Sym u5).insert 3 u64Sym u10
       backs := initParamBacks ctx initRes } : SymExecEnv ctx).partialApplyKey 0 (.loan 4) u64Sym u10
  have h77u : UScalar.ofInt? 64 .U64 77 = some ⟨BitVec.ofNat 64 77⟩ := by decide
  let e1 : SymExecEnv ctx :=
    (env₀.insertVal 10 mutU64Ty (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5)).insertBack 1
      (fun m => pure (valToSymBRelay [] ctx 10 mutU64Ty (.borrowMut 3 (.sym 2 u64Sym)) m))
  let e2 : SymExecEnv ctx :=
    ({ (e1.insertVal 11 u64Sym (cast (ctx.carrier_ref r0 u64Sym .Mut)
        (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5))) with
       usedOrigins := [12] }).insertBack 2
      (fun m_in => match m_in.getTyped? (.loan 12) u64Sym with
        | some a => pure ((SlotValMap.empty ctx).insert (.proj 10 r0) u64Sym a)
        | none => Aeneas.ITree.ub "missing expandSymRefMut input")
  let e3 : SymExecEnv ctx := e2.partialApplyKey 2 (.loan 12) u64Sym u77
  let m_out2 : SlotValMap ctx := (SlotValMap.empty ctx).insert (.proj 10 r0) u64Sym u77
  let m_proj2 : SlotValMap ctx := fun
    | .proj σ' r => if σ' == 10 && [r0].contains r then m_out2 (.proj σ' r) else none
    | _ => none
  let e4 : SymExecEnv ctx := (e3.removeBack 2).partialApplyMap 1 m_proj2
  have h_val0 : valOfJoin env₀ = some (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5) := by
    dsimp only [valOfJoin, env₀, SymExecEnv.partialApplyKey, SymExecEnv.insertBack, SymValEnv.insert]; simp
  have h_e1_val : e1.vals 10 mutU64Ty = some (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5) := by
    dsimp only [e1, SymExecEnv.insertBack, SymExecEnv.insertVal, SymValEnv.insert]; simp
  have h_allL₂ : Ω₂.allLoans.any (fun x => id x == 12) = false := by
    rw [hΩ₂_lit]; exact setChoice_o2_no12
  have h_mint := mintFreshLoan_fresh_id
    (e1.insertVal 11 u64Sym (cast (ctx.carrier_ref r0 u64Sym .Mut) (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5)))
    Ω₂.allLoans 12 rfl rfl h_allL₂
  rw [h_val0]
  simp only [LawfulMonad.pure_bind]
  rw [h_e1_val]
  simp only [LawfulMonad.pure_bind]
  dsimp only [scalarLiteralValFn?]
  simp only [h77u, Option.map_some, ↓reduceDIte, LawfulMonad.pure_bind]
  rw [h_mint]
  have he4_b1 : e4.backs 1 (SlotValMap.empty ctx) =
      pure ((SlotValMap.empty ctx).insert (.loan 3) u64Sym u77) := by
    have hm10 : ((m_proj2.union (SlotValMap.empty ctx)).getTyped? (.proj 10 (.free 0)) u64Sym) = some u77 := by
      have hr0c : ([RegionVar.free 0] : List RegionVar).contains (.free 0) = true := rfl
      dsimp only [m_proj2, m_out2, r0, SlotValMap.getTyped?, SlotValMap.union, SlotValMap.insert, SlotValMap.empty]
      simp only [beq_self_eq_true, hr0c, Bool.and_self, ↓reduceIte, ↓reduceDIte, cast_eq]
    have hstep := setChoice_valToSymB_step ctx (m_proj2.union (SlotValMap.empty ctx)) u77 hm10
    change ((e3.removeBack 2).partialApplyMap 1 m_proj2).backs 1 (SlotValMap.empty ctx) = _
    rw [backs_partialApplyMap_removeBack_1, show e3 = e2.partialApplyKey 2 (.loan 12) u64Sym u77 from rfl,
      backs_partialApplyKey_2, show e2.backs 1 (m_proj2.union (SlotValMap.empty ctx)) = _ from backs_insertBack_2 _ _ _,
      show ({ (e1.insertVal 11 u64Sym (cast (ctx.carrier_ref r0 u64Sym .Mut) (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5))) with usedOrigins := [12] } : SymExecEnv ctx).backs 1 = e1.backs 1 from rfl,
      show e1 = (env₀.insertVal 10 mutU64Ty (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5)).insertBack 1 _ from rfl,
      backs_insertBack_1]
    dsimp only [m_proj2, m_out2, mutU64Ty, r0] at hstep ⊢; rw [hstep]
  have hb0_e6 : ({ e4.removeBack 1 with vals := e4.vals.insert 20 u64Sym u77 }.partialApplyKey
      0 (.loan 3) u64Sym u77).backs 0 (SlotValMap.empty ctx) =
      pure (((SlotValMap.empty ctx).insert (.loan 1) u64Sym u77).insert (.loan 2) u64Sym u10) := by
    have h00 : ((0 : AbsId) == 0) = true := rfl; have h01 : ((0 : AbsId) == 1) = false := rfl
    have h02 : ((0 : AbsId) == 2) = false := rfl
    dsimp only [e4, e3, e2, e1, env₀, SymExecEnv.partialApplyKey, SymExecEnv.partialApplyMap,
      SymExecEnv.removeBack, SymExecEnv.insertBack, SymExecEnv.insertVal, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs, hiExt]
    simp only [h01, h02, h00, Bool.false_eq_true, ↓reduceIte, inSlotKeyOfEntry?, outSlotKeyOfEntry?,
      List.filterMap, List.zip, List.zipWith, List.foldl, SlotValMap.getTyped?, SlotValMap.insert,
      SlotValMap.empty]
    have hk33 : (BackSlotKey.loan 3 == BackSlotKey.loan 3) = true := rfl
    have hk44 : (BackSlotKey.loan 4 == BackSlotKey.loan 4) = true := rfl
    have hk34 : (BackSlotKey.loan 3 == BackSlotKey.loan 4) = false := rfl
    simp only [hk34, hk44, hk33, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq]
  let e2_base := e1.insertVal 11 u64Sym (cast (ctx.carrier_ref r0 u64Sym .Mut)
    (cast (ctx.carrier_ref r0 u64Sym .Mut).symm u5))
  let e3_goal : SymExecEnv ctx :=
    (({ vals := e2_base.vals, backs := e2_base.backs, innerOrigin := e2_base.innerOrigin, usedOrigins := [12] } :
        SymExecEnv ctx).insertBack 2
      fun m_in => match m_in.getTyped? (.loan 12) u64Sym with
        | some a => pure ((SlotValMap.empty ctx).insert (.proj 10 r0) u64Sym a)
        | none => Aeneas.ITree.ub "missing expandSymRefMut input").partialApplyKey 2 (.loan 12) u64Sym u77
  have h_e4_goal : execEndAbsBack ctx 2 [] [(1, 10, [.free 0])] [] e3_goal = pure e4 := by
    dsimp only [execEndAbsBack, e4, e3_goal, e2_base, e3, e2, e1, env₀, m_out2, m_proj2,
      SymExecEnv.partialApplyKey, SymExecEnv.insertBack]
    have h220 : ((2 : AbsId) == 2) = true := rfl
    have hk12_12 : (BackSlotKey.loan 12 == BackSlotKey.loan 12) = true := rfl
    simp only [h220, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insert, hk12_12,
      ↓reduceDIte, cast_eq, LawfulMonad.pure_bind, bindReleasedMutSyms?, List.foldl]; rfl
  obtain ⟨hty, h_ex⟩ := setChoice_tail_eq ctx initRes u10 u77 rfl heq_mainOut e3_goal e4 h_e4_goal he4_b1 hb0_e6 rfl
  refine ⟨hty, ?_⟩
  dsimp only [e3_goal, e2_base] at h_ex
  have h_r0_eq : r0 = .free 0 := rfl
  have h_u77_eq : u77 = cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 77⟩ := rfl
  rw [h_r0_eq] at h_ex
  rw [h_r0_eq, ← h_u77_eq]
  refine Eq.mp (congrArg (· = _) ?_) h_ex
  have hbc : ∀ {α β : Type} {x₁ x₂ : ITree (termE ⊕ₑ EmptyE) α}
      {f₁ f₂ : α → ITree (termE ⊕ₑ EmptyE) β},
      x₁ = x₂ → (∀ y, f₁ y = f₂ y) → (x₁ >>= f₁) = (x₂ >>= f₂) := by
    rintro _ _ _ _ _ _ rfl hf; exact congrArg _ (funext hf)
  refine hbc ?_ fun e4' => hbc rfl fun e5' => hbc ?_ fun env_end => ?_
  · congr 6; funext m_in; cases m_in.getTyped? (.loan 12) u64Sym <;> rfl
  · cases symValLookupFn ctx 20 u64Sym e5' <;> rfl
  · rfl

/-- Canary 7 (`[P1-3]` Nested-Borrow `pipeAbsIds` + `splitPendingMutBorrow` Relay on
    `set_nested<'a, 'b>(pp: &'a mut &'b mut u64, y: &'b mut u64) { *pp = y; }`):
    exercises `initParamBacks` (`main_'a`, `pipe_'b`, `main_'b`) → `ReorgOneWithEnv.splitPendingMutBorrow` →
    `synthesizeFinalBackTuple`, confirming `'a`, `pipe_'b`, and `'b` all relay cleanly without `ITree.ub`. -/
private def r1LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 1, isFree := true }
private def refU64B_LLBC : MiniRust.LLBC.Reg.Ty := .Ref u64LLBC .Mut r1LLBC
private def refRefLLBC : MiniRust.LLBC.Reg.Ty := .Ref refU64B_LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })

private def setNestedFd : MiniRust.LLBC.Reg.FunDecl :=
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

private theorem heq_prod {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (ha : a₁ ≍ a₂) (hb : b₁ ≍ b₂) : (a₁, b₁) ≍ (a₂, b₂) := by
  subst hα hβ; cases eq_of_heq ha; cases eq_of_heq hb; rfl

private def setNestedPreSplit : SymState :=
  let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1; let refB : SymTy := .ref r1 u64Sym .Mut
  { (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 3 (.borrowMut 4 (.sym 3 u64Sym))))
      |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
    abs := [ { id := 0, regions := [r0], parents := [], entries := [.borrowMut 1 (.ignored refB), .loanMut 3 refB], canEnd := false }
           , { id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false }
           , { id := 1, regions := [r1], parents := [2], entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym], canEnd := false } ] }

private def setNestedSplit1 : SymState :=
  let refB : SymTy := .ref (.free 1) u64Sym .Mut
  { (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.bot (.ref .erased refB .Mut)))
      |>.setLocal 2 (.live (.bot (.ref .erased u64Sym .Mut))) with
    abs := setNestedPreSplit.abs }

private def setNestedSplit2 : SymState :=
  let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1; let refB : SymTy := .ref r1 u64Sym .Mut
  { setNestedSplit1 with
    abs := [ { id := 0, regions := [r0], parents := [], entries := [.borrowMut 1 (.ignored refB)], canEnd := false }
           , { id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false }
           , { id := 1, regions := [r1], parents := [2], entries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym), .loanMut 4 u64Sym], canEnd := false } ] }

private def setNestedPostSplit : SymState := { setNestedSplit1 with abs := setNestedEndState.abs }

private theorem setNested_split_facts :
    let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut
    let v_in : SymVal := .borrowMut 4 (.sym 3 u64Sym)
    (SymLoanTarget.absHole 0 1 .hole).read? setNestedPreSplit = some (.loanMut 3 refB) ∧
    (SymHole.localHole 1 .hole).read? setNestedPreSplit = some (.borrowMut 3 v_in) ∧
    (refB.hasBorrows = true ∧ refB.flatMut = true) ∧
    v_in.canSplitPendingMut = true ∧
    splitPendingArgOK [r1] v_in refB = true ∧
    ((SymHole.localHole 1 .hole).write? setNestedPreSplit (.bot (.ref .erased refB .Mut))).map (·.beq setNestedSplit1) = some true ∧
    setNestedSplit1.hasBorrowMut 3 = false ∧
    ((SymLoanTarget.absHole 0 1 .hole).replaceWithVal? setNestedSplit1 (splitPendingByTy [r1] v_in refB).1).map (·.beq setNestedSplit2) = some true ∧
    setNestedSplit2.findAbs? 2 = some { id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false } ∧
    (setNestedSplit2.updateAbsEntries 2
      (({ id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false } : RegionAbs).entries ++
        (splitPendingByTy [r1] v_in refB).2)).beq setNestedPostSplit = true := by cbv

private theorem setNested_find_facts :
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut
    let bs : List BackClosureSpec :=
      [ { region := r0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
          inEntries := [], outEntries := [.borrowMut 1 (.ignored refB)] }
      , { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
          inEntries := [.symProj 1 refB [r1] true], outEntries := [.borrowMut 4 (.ignored u64Sym)] }
      , { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
          inEntries := [.loanMut 4 u64Sym], outEntries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] } ]
    bs.find? (fun s => s.region == r0 && s.isPipe == false) =
      some { region := r0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
             inEntries := [], outEntries := [.borrowMut 1 (.ignored refB)] } ∧
    bs.find? (fun s => s.region == r1 && s.isPipe == true) =
      some { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
             inEntries := [.symProj 1 refB [r1] true], outEntries := [.borrowMut 4 (.ignored u64Sym)] } ∧
    bs.find? (fun s => s.region == r1 && s.isPipe == false) =
      some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
             inEntries := [.loanMut 4 u64Sym], outEntries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] } ∧
    finalSpecInKeys setNestedInfo r1 true [.symProj 1 refB [r1] true] (some (.tuple [])) = [.proj 1 r1] ∧
    (SymTy.ref (.free 1) u64Sym .Mut).eraseSlotTy = u64Sym.eraseSlotTy := by cbv

private theorem setNested_pipeTargets_v2 :
    (([(SymTy.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut, SymVal.borrowMut 3 (.symB 2 (.ref (.free 1) u64Sym .Mut))),
       (SymTy.ref (.free 1) u64Sym .Mut, SymVal.borrowMut 4 (.sym 3 u64Sym))]).flatMap fun x =>
      nestedParamPipeSlots (.free 1) x.fst x.snd) = [(3, u64Sym)] := by cbv
private theorem setNested_pipeInKeys :
    ([AbsProjEntry.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true].filterMap (inSlotKeyOfEntry? (.free 1))) =
    [(BackSlotKey.proj 1 (.free 1), u64Sym)] := by cbv
private theorem setNested_finalIn1 :
    finalSpecInKeys setNestedInfo (.free 1) false [.loanMut 4 u64Sym] (some (.tuple [])) = [.loan 4] := by cbv
private theorem setNested_finalIn0 :
    finalSpecInKeys setNestedInfo (.free 0) false [] (some (.tuple [])) = [] := by cbv
private theorem setNested_finalOut0 :
    (let allKeys := [AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))].filterMap (outSlotKeyOfEntry? (.free 0))
     (partitionLoanBeforeProj (allKeys.take allKeys.length) ++ allKeys.drop allKeys.length).map Prod.fst) = [.loan 1] := by cbv
private theorem setNested_main1InKeys :
    ([AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1], AbsProjEntry.borrowMut 2 (.ignored u64Sym),
      AbsProjEntry.projLoans 2 (.ref (.free 1) u64Sym .Mut) [.free 1], AbsProjEntry.loanMut 4 u64Sym].filterMap (inSlotKeyOfEntry? (.free 1))) =
    [(BackSlotKey.proj 2 (.free 1), u64Sym), (BackSlotKey.loan 4, u64Sym)] := by cbv
private theorem setNested_main1OutKeys :
    ([AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1], AbsProjEntry.borrowMut 2 (.ignored u64Sym)].filterMap (outSlotKeyOfEntry? (.free 1))) =
    [(BackSlotKey.proj 1 (.free 1), u64Sym), (BackSlotKey.loan 2, u64Sym)] := by cbv
private theorem setNested_main0InKeys :
    ([AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut)), AbsProjEntry.loanMut 3 (.ref (.free 1) u64Sym .Mut)].filterMap (inSlotKeyOfEntry? (.free 0))) =
    [(BackSlotKey.loan 3, SymTy.ref (.free 1) u64Sym .Mut)] := by cbv
private theorem setNested_main0OutKeys :
    ([AbsProjEntry.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut))].filterMap (outSlotKeyOfEntry? (.free 0))) =
    [(BackSlotKey.loan 1, SymTy.ref (.free 1) u64Sym .Mut)] := by cbv
private theorem setNested_finalOut1 :
    (let allKeys := [AbsProjEntry.projBorrows 1 (.ref (.free 1) u64Sym .Mut) [.free 1], AbsProjEntry.borrowMut 2 (.ignored u64Sym)].filterMap (outSlotKeyOfEntry? (.free 1))
     (partitionLoanBeforeProj (allKeys.take allKeys.length) ++ allKeys.drop allKeys.length).map Prod.fst) = [.loan 2, .proj 1 (.free 1)] := by cbv

private example :
    let ctx : PolyTyCtx EmptyE emptySemCrate setNestedFd :=
      { tyCarriers := fun i => Fin.elim0 i
        constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i
        dicts := PUnit.unit }
    let r1 : RegionVar := .free 1
    let u11 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 11⟩
    let u42 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 42⟩
    let u888 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 888⟩
    ∃ initRes Ω_fin contract,
      checkFinalSymDag? emptySemCrate initRes setNestedEndState = some (Ω_fin, contract) ∧
      ∃ xf_split : SymExecEnv ctx → ITree (termE ⊕ₑ EmptyE) (SymExecEnv ctx),
        ReorgOneWithEnv emptySemCrate [] ctx (StaticGlobalSig.empty ctx)
          setNestedPreSplit setNestedPostSplit xf_split ∧
        let env_pre : SymExecEnv ctx :=
          ({ vals := (SymValEnv.empty ctx).insert 3 u64Sym u42
             backs := initParamBacks ctx initRes } : SymExecEnv ctx).partialApplyKey 1 (.proj 2 r1) u64Sym u11
        ∃ hty : BackClosureTuple EmptyE emptySemCrate setNestedFd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap =
            ((Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
             ((ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) ×
              (ctx.carrier u64Sym → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym)))),
          (do
            let env_end ← xf_split env_pre
            let backs := cast hty (synthesizeFinalBackTuple ctx initRes contract env_end)
            pure (← backs.1 (), ← backs.2.1 u888, ← backs.2.2 u888)) =
          pure (u42, u888, (u888, u11)) := by
  intro ctx r1 u11 u42 u888
  let r0 : RegionVar := .free 0; let refB : SymTy := .ref r1 u64Sym .Mut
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
  have hvalSplit : ∀ env (a : ctx.carrier refB),
      valOfSplit env = some a ↔ EvalSymVal emptySemCrate [] ctx sglob setNestedPreSplit env.vals
        (.borrowMut 4 (.sym 3 u64Sym)) refB a := by
    intro env a; dsimp only [valOfSplit]; rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a', ha', rfl⟩; exact .borrowMut (.sym ha' (by simp [SymTy.eqUpToErasedRegions]) rfl)
    · intro h; dsimp only [refB] at h; cases h with
      | borrowMut hi => cases hi with | sym hget _ _ => exact ⟨_, hget, rfl⟩
  have hspf := setNested_split_facts
  have hSplit : ReorgOneWithEnv emptySemCrate [] ctx sglob setNestedPreSplit _ _ :=
    ReorgOneWithEnv.splitPendingMutBorrow (outerId := 0) (pipeId := 2) (idx := 1)
      (h_bor := .localHole 1 .hole) (ℓ := 3) (ty_in := refB) (v_inner := .borrowMut 4 (.sym 3 u64Sym))
      (R_reg := [r1]) (Ω₁ := setNestedSplit1) (Ω₂ := setNestedSplit2)
      valOfSplit (by decide) hspf.1
      (by decide) hspf.2.1 ⟨rfl, rfl⟩
      hspf.2.2.1 ⟨hspf.2.2.2.1, by cbv, by cbv⟩ hspf.2.2.2.2.1 (by decide) (symState_opt_eq_of_beq hspf.2.2.2.2.2.1)
      (SymState.not_containsBorrowMut_of_hasBorrowMut_false hspf.2.2.2.2.2.2.1)
      (symState_opt_eq_of_beq hspf.2.2.2.2.2.2.2.1) hspf.2.2.2.2.2.2.2.2.1 (by decide) (by simp)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; decide)
      ⟨{ id := 2, regions := [.free 1], parents := [0],
         entries := [.symProj 1 (.ref (.free 1) u64Sym .Mut) [.free 1] true], canEnd := false },
       by cbv, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only [r1]; simp⟩
      ⟨{ id := 0, regions := [.free 0], parents := [],
         entries := [.borrowMut 1 (.ignored (.ref (.free 1) u64Sym .Mut)),
                     .loanMut 3 (.ref (.free 1) u64Sym .Mut)], canEnd := false },
       by cbv, fun r hr _ _ => by dsimp only [refB, r1] at hr ⊢; simp only [SymTy.allRegions, u64Sym, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; simp⟩
      (fun outerEs h => by dsimp only [r1, refB] at h; cbv at h; cases h; rfl)
      hvalSplit
  have hSplitEq :
      setNestedSplit2.updateAbsEntries 2
        (({ id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true],
            canEnd := false } : RegionAbs).entries ++
          (splitPendingByTy [r1] (.borrowMut 4 (.sym 3 u64Sym)) refB).2) =
      setNestedPostSplit := SymState.beq_sound hspf.2.2.2.2.2.2.2.2.2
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
    ({ vals := (SymValEnv.empty ctx).insert 3 u64Sym u42
       backs := initParamBacks ctx initRes } : SymExecEnv ctx).partialApplyKey 1 (.proj 2 r1) u64Sym u11
  let env_end : SymExecEnv ctx :=
    (env_pre.partialApplyKey 0 (.loan 3) refB (cast (ctx.carrier_ref r1 u64Sym .Mut).symm u42)).postMapBack 2
      (splitPendingPostMap ctx (env_pre.innerOrigin 3) [r1] (.borrowMut 4 (.sym 3 u64Sym)) refB)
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
  have h00 : ((0 : AbsId) == 0) = true := rfl; have h11 : ((1 : AbsId) == 1) = true := rfl
  have h22 : ((2 : AbsId) == 2) = true := rfl; have h02 : ((0 : AbsId) == 2) = false := rfl
  have h01 : ((0 : AbsId) == 1) = false := rfl; have h20 : ((2 : AbsId) == 0) = false := rfl
  have h21 : ((2 : AbsId) == 1) = false := rfl; have h10 : ((1 : AbsId) == 0) = false := rfl
  have h12 : ((1 : AbsId) == 2) = false := rfl
  have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl; have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl
  have hk33 : (BackSlotKey.loan 3 == BackSlotKey.loan 3) = true := rfl; have hk44 : (BackSlotKey.loan 4 == BackSlotKey.loan 4) = true := rfl
  have hkp1 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.proj 1 (.free 1)) = true := rfl
  have hkp2 : (BackSlotKey.proj 2 (.free 1) == BackSlotKey.proj 2 (.free 1)) = true := rfl
  have hki3 : (BackSlotKey.loanInner 3 (.free 1) == BackSlotKey.loanInner 3 (.free 1)) = true := rfl
  have hkp1_l2 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.loan 2) = false := rfl
  have hk4_p2 : (BackSlotKey.loan 4 == BackSlotKey.proj 2 (.free 1)) = false := rfl
  have hff_sn := setNested_find_facts
  have h_cl_m0 : ∀ inS outS, inS = [] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r0 false inS outS)
        (fun _ : Unit => (pure u42 : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x; cases x
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r0 && s.isPipe == false) =
      some { region := r0, isPipe := false, absId := 0, inSlotTys := [], outSlotTys := [u64Sym],
             inEntries := [], outEntries := [.borrowMut 1 (.ignored refB)] } from hff_sn.1]
    dsimp only [c₀, env_end, env_pre, SymExecEnv.postMapBack, SymExecEnv.partialApplyKey, SymExecEnv.insertBack]
    have hin0 : finalSpecInKeys setNestedInfo r0 false [] (some (.tuple [])) = [] := by
      dsimp only [r0]; exact setNested_finalIn0
    have hout0 : finalSpecOutKeys initRes r0 false [.borrowMut 1 (.ignored refB)] (some (.tuple [])) = [.loan 1] := by
      have h0 := setNested_finalOut0_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin0, hout0]
    dsimp only [setNestedInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]
    rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams]
    dsimp only [refB, r1, r0]
    rw [setNested_main0InKeys, setNested_main0OutKeys]
    simp only [h02, h01, h00, Bool.false_eq_true, ↓reduceIte, LawfulMonad.pure_bind,
      List.zip, List.zipWith, List.foldl]
    have heq_er : (SymTy.ref (.free 1) u64Sym .Mut).eraseSlotTy = u64Sym.eraseSlotTy := hff_sn.2.2.2.2
    simp only [SlotValMap.getTyped?, SlotValMap.union, SlotValMap.insert,
      hk33, hk11, heq_er, ↓reduceIte, ↓reduceDIte, cast_cast, cast_eq, pure]
    have h_ite : (if h : SymTy.ref (.free 1) u64Sym .Mut = u64Sym then some u42 else some u42) = some u42 := by
      split <;> rfl
    rw [h_ite]
  have h_cl_p1 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 true inS outS)
        (fun x : ctx.carrier u64Sym => (pure x : ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == true) =
      some { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
             inEntries := [.symProj 1 refB [r1] true], outEntries := [.borrowMut 4 (.ignored u64Sym)] } from hff_sn.2.1]
    dsimp only [c₀, env_end, env_pre, SymExecEnv.postMapBack, SymExecEnv.partialApplyKey, SymExecEnv.insertBack]
    have hin2 : finalSpecInKeys setNestedInfo r1 true [.symProj 1 refB [r1] true] (some (.tuple [])) = [.proj 1 r1] :=
      hff_sn.2.2.2.1
    have hout2 : finalSpecOutKeys initRes r1 true [.borrowMut 4 (.ignored u64Sym)] (some (.tuple [])) = [.loan 4] := by
      have h0 := setNested_pipeOut_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin2, hout2]
    dsimp only [setNestedInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams]
    dsimp only [refB, r1, r0, List.zip, List.zipWith]
    rw [setNested_pipeInKeys, setNested_pipeTargets_v2]
    simp only [h20, h21, h22, Bool.false_eq_true, ↓reduceIte, List.zipWith, List.foldl]
    simp only [SlotValMap.getTyped?, SlotValMap.insert, hkp1, ↓reduceDIte, cast_eq, LawfulMonad.pure_bind]
    dsimp only [splitPendingPostMap, splitPendingRelayAtSlot, id]
    simp only [List.foldl]
    rw [setNested_refB_facts.2.2.2]
    have hr11 : (RegionVar.free 1 == RegionVar.free 1) = true := rfl
    simp only [SlotValMap.getTyped?, SlotValMap.insert,
      hki3, hk44, hr11, ↓reduceIte, ↓reduceDIte, cast_eq, pure]
  have h_cl_m1 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym, u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 false inS outS)
        (fun x : ctx.carrier u64Sym => (pure (x, u11) :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym × ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == false) =
      some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym],
             inEntries := [.loanMut 4 u64Sym],
             outEntries := [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] } from hff_sn.2.2.1]
    dsimp only [c₀, env_end, env_pre, SymExecEnv.postMapBack, SymExecEnv.partialApplyKey, SymExecEnv.insertBack]
    have hin1 : finalSpecInKeys setNestedInfo r1 false [.loanMut 4 u64Sym] (some (.tuple [])) = [.loan 4] := by
      dsimp only [r1]; exact setNested_finalIn1
    have hout1 : finalSpecOutKeys initRes r1 false [.projBorrows 1 refB [r1], .borrowMut 2 (.ignored u64Sym)] (some (.tuple [])) =
        [.loan 2, .proj 1 r1] := by
      have h0 := setNested_finalOut1_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin1, hout1]
    dsimp only [setNestedInfo]
    simp only [routeRetNestedLoans_unit]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiInputs, hiParams]
    dsimp only [refB, r1, r0, List.zip, List.zipWith]
    rw [setNested_main1InKeys, setNested_main1OutKeys]
    simp only [h12, h10, h11, Bool.false_eq_true, ↓reduceIte, List.zipWith, List.foldl]
    simp only [SlotValMap.getTyped?, SlotValMap.insert,
      hk44, hk4_p2, hkp2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq]
    rw [LawfulMonad.pure_bind]
    simp only [SlotValMap.union, SlotValMap.insert,
      hk22, hkp1, hkp1_l2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq, pure]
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
      exact heq_prod
        (by rw [h_pIn1, h_pOut1]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (by rw [h_mIn1, h_mOut1]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (h_cl_p1 _ _ h_pIn1 h_pOut1) (h_cl_m1 _ _ h_mIn1 h_mOut1)
    exact heq_prod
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
  dsimp only [valOfSplit, env_pre, SymExecEnv.partialApplyKey, SymExecEnv.insertBack, SymValEnv.insert]
  simp only [↓reduceDIte, and_self, cast_eq, Option.map_some, LawfulMonad.pure_bind]
  have h_vo_noBor : (splitPendingByTy [r1] (.borrowMut 4 (.sym 3 u64Sym)) refB).1.hasBorrows = false := by cbv
  rw [h_vo_noBor]
  simp only [Bool.false_eq_true, ↓reduceIte, id]
  change (do
    let backs := cast hty (synthesizeFinalBackTuple ctx initRes c₀ env_end)
    pure (← backs.1 (), ← backs.2.1 u888, ← backs.2.2 u888)) = pure (u42, u888, (u888, u11))
  rw [h_fn]
  simp only [LawfulMonad.pure_bind]

/-- Canary 8 (`[P1-1]` Returned Nested Mutable Borrows on
    `id_nested<'a, 'b>(pp: &'a mut &'b mut u64) -> &'a mut &'b mut u64 { pp }`):
    verifies `mkInitSymResult?`, `SymEvalStmtsCharon`, `checkFinalSymDag?`, and that all 3
    synthesized backward closures `('a, pipe_'b, 'b)` execute end-to-end by `cbv` without `ITree.ub`. -/
private abbrev refR1U64LLBC : MiniRust.LLBC.Reg.Ty :=
  .Ref u64LLBC .Mut (.Var { depth := 0, id := 1, isFree := true })
private abbrev refR0RefR1U64LLBC : MiniRust.LLBC.Reg.Ty :=
  .Ref refR1U64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true })

private def idNestedFd : MiniRust.LLBC.Reg.FunDecl :=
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
  let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1; let refA : SymTy := .ref r0 (.ref r1 u64Sym .Mut) .Mut
  { sig := { regions := [r0, r1], inputs := [refA], output := refA }
    remSlotTys := [], remEdgeSlotTys := [], outlivesDagOrder := [r0, r1], isDag := true }

private def idNestedInitState : SymState :=
  let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1
  let refB : SymTy := .ref r1 u64Sym .Mut; let refA : SymTy := .ref r0 refB .Mut
  { (SymState.empty.setLocal 0 (.live (.bot refA))).setLocal 1 (.live (.borrowMut 2 (.symB 2 refB))) with
    abs := [ { id := 0, regions := [r0], parents := [], entries := [.borrowMut 1 (.ignored refB), .loanMut 2 refB], canEnd := false }
           , { id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false }
           , { id := 1, regions := [r1], parents := [2], entries := [.projBorrows 1 refB [r1], .projLoans 2 refB [r1]], canEnd := false } ] }

private def idNestedMidState : SymState :=
  let refA : SymTy := .ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut
  { (SymState.empty.setLocal 0 (.live (.bot refA))).setLocal 1 (.live (.bot refA)) with abs := idNestedInitState.abs }

private def idNestedAfterMoveState : SymState :=
  let refB : SymTy := .ref (.free 1) u64Sym .Mut; let refA : SymTy := .ref (.free 0) refB .Mut
  { (SymState.empty.setLocal 0 (.live (.borrowMut 2 (.symB 2 refB)))).setLocal 1 (.live (.bot refA)) with abs := idNestedInitState.abs }

private def idNestedEndState : SymState :=
  let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1; let refB : SymTy := .ref r1 u64Sym .Mut
  { idNestedAfterMoveState with
    abs := [ { id := 0, regions := [r0], parents := [], entries := [.loanMut 2 refB, .borrowMut 1 (.ignored refB)], canEnd := false }
           , { id := 2, regions := [r1], parents := [0], entries := [.symProj 1 refB [r1] true], canEnd := false }
           , { id := 1, regions := [r1], parents := [2], entries := [.projLoans 2 refB [r1], .projBorrows 1 refB [r1]], canEnd := false } ] }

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
    idNestedInfo.sig.nestedInnerRegions = [.free 1] ∧ mainInSlotTysAt idNestedInfo (.free 0) = [u64Sym] ∧
    mainOutSlotTysAt idNestedInfo (.free 0) = [u64Sym, u64Sym] ∧ pipeInSlotTysAt idNestedInfo (.free 1) = [u64Sym, u64Sym] ∧
    pipeOutSlotTysAt idNestedInfo (.free 1) = [u64Sym] ∧ mainInSlotTysAt idNestedInfo (.free 1) = [u64Sym] ∧
    mainOutSlotTysAt idNestedInfo (.free 1) = [u64Sym] := by cbv

private theorem idNested_key_facts :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut; let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    let stubInit : InitSymResult :=
      { info := idNestedInfo, mainAbsIds := [(.free 0, 0), (.free 1, 1)], pipeAbsIds := [(.free 1, 2)], paramVals := [vRet],
        extEntries := fun r => if r == .free 0 then [.borrowMut 1 (.ignored refB)] else if r == .free 1 then [.projBorrows 1 refB [.free 1]] else [],
        extEntriesPipe := fun r => if r == .free 1 then [.symProj 1 refB [.free 1] true] else [], state := SymState.empty }
    finalSpecInKeys idNestedInfo (.free 0) false [.loanMut 2 refB] (some vRet) = [.loan 2] ∧
    finalSpecOutKeys stubInit (.free 0) false [.borrowMut 1 (.ignored refB)] (some vRet) = [.loan 1, .outerToPipe 2 (.free 1)] ∧
    finalSpecInKeys idNestedInfo (.free 1) true [.symProj 1 refB [.free 1] true] (some vRet) = [.proj 1 (.free 1), .outerToPipe 2 (.free 1)] ∧
    finalSpecOutKeys stubInit (.free 1) true [] (some vRet) = [.loanInner 2 (.free 1)] ∧
    finalSpecInKeys idNestedInfo (.free 1) false [.projLoans 2 refB [.free 1]] (some vRet) = [.proj 2 (.free 1)] ∧
    finalSpecOutKeys stubInit (.free 1) false [.projBorrows 1 refB [.free 1]] (some vRet) = [.proj 1 (.free 1)] ∧
    ((([.borrowMut 1 (.ignored refB), .loanMut 2 refB] : List AbsProjEntry).filterMap (inSlotKeyOfEntry? (.free 0))).zip
      ([.borrowMut 1 (.ignored refB)].filterMap (outSlotKeyOfEntry? (.free 0)))) = [((.loan 2, refB), (.loan 1, refB))] ∧
    ((([.projBorrows 1 refB [.free 1], .projLoans 2 refB [.free 1]] : List AbsProjEntry).filterMap (inSlotKeyOfEntry? (.free 1))).zip
      ([.projBorrows 1 refB [.free 1]].filterMap (outSlotKeyOfEntry? (.free 1)))) = [((.proj 2 (.free 1), u64Sym), (.proj 1 (.free 1), u64Sym))] ∧
    (([.symProj 1 refB [.free 1] true].filterMap (inSlotKeyOfEntry? (.free 1))).zip
      (([SymTy.ref (.free 0) refB .Mut].zip [vRet]).flatMap fun (t, v) => nestedParamPipeSlots (.free 1) t v)) =
      [((.proj 1 (.free 1), u64Sym), (2, u64Sym))] := by cbv

private theorem idNested_find_facts :
    let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1; let refB : SymTy := .ref r1 u64Sym .Mut
    let bs : List BackClosureSpec :=
      [ { region := r0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym], inEntries := [.loanMut 2 refB], outEntries := [.borrowMut 1 (.ignored refB)] }
      , { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym], inEntries := [.symProj 1 refB [r1] true], outEntries := [] }
      , { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym], inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } ]
    (bs.find? (fun s => s.region == r0 && s.isPipe == false)) =
      some { region := r0, isPipe := false, absId := 0, inSlotTys := [u64Sym], outSlotTys := [u64Sym, u64Sym], inEntries := [.loanMut 2 refB], outEntries := [.borrowMut 1 (.ignored refB)] } ∧
    (bs.find? (fun s => s.region == r1 && s.isPipe == true)) =
      some { region := r1, isPipe := true, absId := 2, inSlotTys := [u64Sym, u64Sym], outSlotTys := [u64Sym], inEntries := [.symProj 1 refB [r1] true], outEntries := [] } ∧
    (bs.find? (fun s => s.region == r1 && s.isPipe == false)) =
      some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym], inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } := by cbv

private theorem idNested_out0_init :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut; let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    (mkInitSymResult? emptySemCrate idNestedFd).map (fun r => finalSpecOutKeys r (.free 0) false [.borrowMut 1 (.ignored refB)] (some vRet)) =
    some [.loan 1, .outerToPipe 2 (.free 1)] := by cbv
private theorem idNested_pipeOut_init :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut; let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    (mkInitSymResult? emptySemCrate idNestedFd).map (fun r => finalSpecOutKeys r (.free 1) true [] (some vRet)) =
    some [.loanInner 2 (.free 1)] := by cbv
private theorem idNested_out1_init :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut; let vRet : SymVal := .borrowMut 2 (.symB 2 refB)
    (mkInitSymResult? emptySemCrate idNestedFd).map (fun r => finalSpecOutKeys r (.free 1) false [.projBorrows 1 refB [.free 1]] (some vRet)) =
    some [.proj 1 (.free 1)] := by cbv

private theorem idNested_eval_facts :
    let refB : SymTy := .ref (.free 1) u64Sym .Mut; let refA : SymTy := .ref (.free 0) refB .Mut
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
    idNestedAfterMoveState.getLocal? 0 = some (.live vRet) ∧ vRet.isOwnedReturned = true := by cbv

private theorem idNested_route_facts :
    (SymTy.ref (.free 1) u64Sym .Mut).eraseSlotTy = u64Sym.eraseSlotTy ∧
    (RegionVar.free 0 != RegionVar.erased && (SymTy.ref (.free 1) u64Sym .Mut).hasBorrows &&
      (SymTy.ref (.free 1) u64Sym .Mut).nestedMutShapeOk) = true ∧
    (([.free 1] : List RegionVar).filter (fun ρ_in => ρ_in != .free 0 && (SymTy.ref (.free 1) u64Sym .Mut).containsRegion ρ_in)) = [.free 1] ∧
    (SymTy.ref (.free 1) u64Sym .Mut).giveBackSlotTy? [.free 1] = some u64Sym ∧
    checkPlaceDerefPrefixInit idNestedInitState (SymPlace.ofLocal 1) 16 = true ∧
    resolvePlace? idNestedInitState (SymPlace.ofLocal 1) 16 = some (.localHole 1 .hole) ∧
    checkPlaceDerefPrefixInit idNestedMidState (SymPlace.ofLocal 0) 16 = true ∧
    resolvePlace? idNestedMidState (SymPlace.ofLocal 0) 16 = some (.localHole 0 .hole) ∧
    idNestedAfterMoveState.checkBoxDerefPtrsAlive 16 = true ∧
    (SymVal.bot (.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut)).hasNoLoansOrBorrows = true ∧
    (SymTy.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut).eqUpToRegions (.ref (.free 0) (.ref (.free 1) u64Sym .Mut) .Mut) = true := by cbv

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
      (.assign (Nat.le_refl _) (.use (EvalOperandRange.move valOf (EvalPlaceExprRange.local _ initRes.state 1 refR0RefR1U64LLBC)
          hpb1 hres1 (by rw [hst]; exact hef.2.2.1) rfl (by rw [hst]; exact hef.2.2.2.2.1)
          hef.2.2.2.2.2.2.2.2.2.1 hef.2.2.2.2.2.2.2.2.2.2.1 hef.2.2.2.2.2.2.2.2.2.2.2.1 (by cbv)
          hef.1 hef.2.2.2.2.2.2.2.2.1 (by rw [hst]; exact symState_opt_eq_of_beq hef.2.2.2.2.2.1) hval))
        (EvalPlaceExprRange.local _ idNestedMidState 0 refR0RefR1U64LLBC) hpb0 hres0 ⟨hbox0, by cbv⟩ rfl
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
  have h00 : ((0 : AbsId) == 0) = true := rfl; have h11 : ((1 : AbsId) == 1) = true := rfl
  have h22 : ((2 : AbsId) == 2) = true := rfl; have h02 : ((0 : AbsId) == 2) = false := rfl
  have h01 : ((0 : AbsId) == 1) = false := rfl; have h12 : ((1 : AbsId) == 2) = false := rfl
  have hk22 : (BackSlotKey.loan 2 == BackSlotKey.loan 2) = true := rfl; have hk11 : (BackSlotKey.loan 1 == BackSlotKey.loan 1) = true := rfl
  have hki22 : (BackSlotKey.loanInner 2 (.free 1) == BackSlotKey.loanInner 2 (.free 1)) = true := rfl
  have hk2_i2 : (BackSlotKey.loan 2 == BackSlotKey.loanInner 2 (.free 1)) = false := rfl
  have hk1_i2 : (BackSlotKey.loan 1 == BackSlotKey.loanInner 2 (.free 1)) = false := rfl
  have hkp11 : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.proj 1 (.free 1)) = true := rfl
  have hkp22 : (BackSlotKey.proj 2 (.free 1) == BackSlotKey.proj 2 (.free 1)) = true := rfl
  have hkp1_w : (BackSlotKey.proj 1 (.free 1) == BackSlotKey.outerToPipe 2 (.free 1)) = false := rfl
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
    dsimp only [c₀, env_end]
    have hin0 : finalSpecInKeys idNestedInfo r0 false [.loanMut 2 refB] (some vRet) = [.loan 2] := hkf.1
    have hout0 : finalSpecOutKeys initRes r0 false [.borrowMut 1 (.ignored refB)] (some vRet) =
        [.loan 1, .outerToPipe 2 r1] := by
      have h0 := idNested_out0_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin0, hout0]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiParams]
    rw [h_ni]
    dsimp only [idNestedInfo, refB, vRet, r0, r1]
    rw [routeRetNestedLoans.eq_def, routeRetNestedLoansAux.eq_def]; dsimp only [id]
    have heq_refB := hrf.1
    have hcnd := hrf.2.1
    have hfilt := hrf.2.2.1
    have hgb := hrf.2.2.2.1
    have hr11 : (RegionVar.free 1 == RegionVar.free 1) = true := rfl
    have hko2_l1 : (BackSlotKey.outerToPipe 2 (.free 1) == BackSlotKey.loan 1) = false := rfl
    have hko22 : (BackSlotKey.outerToPipe 2 (.free 1) == BackSlotKey.outerToPipe 2 (.free 1)) = true := rfl
    have hne_ty : u64Sym ≠ SymTy.ref (.free 1) u64Sym .Mut := by intro h; cases h
    simp only [hcnd, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insert, SlotValMap.empty,
      hk22, heq_refB, hne_ty, ↓reduceDIte, hfilt, List.foldl, hgb, Bool.false_eq_true]
    rw [extractGiveBackSlotFromCarrier?.eq_def]
    simp only [hr11, ↓reduceIte, heq_refB, ↓reduceDIte, cast_cast, cast_eq]
    rw [hkf.2.2.2.2.2.2.1]
    simp only [h02, h01, h00, Bool.false_eq_true, ↓reduceIte, List.foldl,
      SlotValMap.insert, hk22, heq_refB, hne_ty, ↓reduceDIte, cast_eq]
    rw [LawfulMonad.pure_bind]
    simp only [SlotValMap.union, SlotValMap.insert, SlotValMap.empty,
      hk11, hko2_l1, hko22, heq_refB, hne_ty.symm,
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
    dsimp only [c₀, env_end]
    have hin2 : finalSpecInKeys idNestedInfo r1 true [.symProj 1 refB [r1] true] (some vRet) =
        [.proj 1 r1, .outerToPipe 2 r1] := hkf.2.2.1
    have hout2 : finalSpecOutKeys initRes r1 true [] (some vRet) = [.loanInner 2 r1] := by
      have h0 := idNested_pipeOut_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin2, hout2]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, initParamBacks]
    rw [hiMain, hiPipe, hiInfo]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiParams]
    dsimp only [idNestedInfo, refB, vRet, r0, r1]
    rw [hkf.2.2.2.2.2.2.2.2]
    simp only [h22, ↓reduceIte, List.foldl, SlotValMap.getTyped?, SlotValMap.insert,
      hkp11, hkp1_w, hki22, Bool.false_eq_true, ↓reduceDIte, cast_eq,
      LawfulMonad.pure_bind]
  have h_cl_m1 : ∀ inS outS, inS = [u64Sym] → outS = [u64Sym] →
      HEq (synthesizeSlotClosure ctx initRes c₀ env_end r1 false inS outS)
        (fun x : ctx.carrier u64Sym => (pure x :
          ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))) := by
    rintro _ _ rfl rfl; apply heq_of_eq; funext x
    dsimp only [synthesizeSlotClosure]
    rw [show c₀.backClosures.find? (fun s => s.region == r1 && s.isPipe == false) =
      some { region := r1, isPipe := false, absId := 1, inSlotTys := [u64Sym], outSlotTys := [u64Sym],
             inEntries := [.projLoans 2 refB [r1]], outEntries := [.projBorrows 1 refB [r1]] } from hff.2.2]
    dsimp only [c₀, env_end]
    have hin1 : finalSpecInKeys idNestedInfo r1 false [.projLoans 2 refB [r1]] (some vRet) = [.proj 2 r1] := hkf.2.2.2.2.1
    have hout1 : finalSpecOutKeys initRes r1 false [.projBorrows 1 refB [r1]] (some vRet) = [.proj 1 r1] := by
      have h0 := idNested_out1_init; rw [hres] at h0; exact Option.some.inj h0
    rw [hin1, hout1]
    dsimp only [writeSlotKeysRightProd, readSlotKeysRightProd?, initParamBacks]
    rw [hiMain, hiPipe]; dsimp only [List.foldl]; rw [hiAbs0, hiAbs1, hiExt0, hiExt1, hiExtPipe1, hiParams]
    dsimp only [idNestedInfo, refB, vRet, r0, r1]
    have hl2_kp2 : (BackSlotKey.loan 2 == BackSlotKey.proj 2 (.free 1)) = false := rfl
    rw [routeRetNestedLoans.eq_def, routeRetNestedLoansAux.eq_def]; dsimp only [id]
    have hcnd := hrf.2.1
    simp only [hcnd, ↓reduceIte, SlotValMap.getTyped?, SlotValMap.insert, SlotValMap.empty,
      hl2_kp2, Bool.false_eq_true, ↓reduceIte]
    rw [hkf.2.2.2.2.2.2.2.1]
    simp only [h12, h11, Bool.false_eq_true, ↓reduceIte, List.foldl,
      SlotValMap.insert, hkp22, ↓reduceDIte, cast_eq]
    rw [LawfulMonad.pure_bind]
    simp only [SlotValMap.union, SlotValMap.insert,
      hkp11, ↓reduceIte, ↓reduceDIte, cast_eq]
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
      exact heq_prod
        (by rw [hsf.2.2.2.1, hsf.2.2.2.2.1]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (by rw [hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2]; dsimp only [BackSlotClosure, rightProdType, List.map])
        (h_cl_p1 _ _ hsf.2.2.2.1 hsf.2.2.2.2.1) (h_cl_m1 _ _ hsf.2.2.2.2.2.1 hsf.2.2.2.2.2.2)
    exact heq_prod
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

/-- Canary 9 (Hybrid C 2-iteration `&mut` call loop regression canary):
    constructs a concrete `SymEval.loop` calling `foo(&mut x)` (`*p += 1`) across Iteration 1
    and Iteration 2 with `endAbsFlat` + `endMutLoanLocal` + `valToSym`, and proves in the kernel
    that Iteration 2 re-executes `foo`'s backward closure and updates `x` twice (`10 → 11 → 12`). -/
private def loopCanaryFooCall : Call :=
  { func := .Regular ⟨.Fun 1, ⟨[], [], [], []⟩⟩, args := [.Move { kind := .Local 3, ty := refU64LLBC }] }

private def loopCanaryCmpSt : Statement :=
  .Assign { kind := .Local 2, ty := .Scalar .Bool }
    (.BinaryOp .Eq (.Copy { kind := .Local 1, ty := u64LLBC })
      (.Const ⟨.Integer { ty := .Unsigned .U64, value := 12 }, u64LLBC⟩))

private def loopCanarySwSt : Statement :=
  .Switch
    { scrutinee := .Move { kind := .Local 2, ty := .Scalar .Bool }
      branches := [(⟨.Bool false, .Scalar .Bool⟩, 1)], fallback := 0 }
    [ { statements := [.Break 0] }
    , { statements :=
          [ .Assign { kind := .Local 3, ty := refU64LLBC } (.Ref { kind := .Local 1, ty := u64LLBC } .Mut)
          , .Call loopCanaryFooCall { kind := .Local 4, ty := unitLLBCCanary } { statements := [] } ] } ]

private def loopCanaryBody : Block := { statements := [loopCanaryCmpSt, loopCanarySwSt] }

private def loopΩ_inv : SymState :=
  ((((SymState.empty.setLocal 0 (.live (.bot .unit)))
      |>.setLocal 1 (.live (.sym 10 u64Sym)))
      |>.setLocal 2 (.live (.bot (.scalar .Bool))))
      |>.setLocal 3 (.live (.bot (.ref (.free 0) u64Sym .Mut))))
      |>.setLocal 4 (.live (.tuple []))

private def loopΩ_cmp : SymState := loopΩ_inv.setLocal 2 (.live (.sym 12 (.scalar .Bool)))
private def loopΩ_ref : SymState :=
  (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))).setLocal 3 (.live (.borrowMut 20 (.sym 10 u64Sym)))
private def loopΩ_callPre : SymState :=
  (loopΩ_ref.setLocal 4 (.live (.bot .unit))).setLocal 3 (.live (.bot (.ref (.free 0) u64Sym .Mut)))
private def loopΩ_callDest : SymState :=
  { loopΩ_callPre.setLocal 4 (.live (.tuple [])) with
    abs := [{ id := 1, regions := [.free 0], entries := [.borrowMut 20 (.ignored u64Sym)], canEnd := true }] }
private def loopΩ_postAbs : SymState :=
  { loopΩ_callDest with abs := [] }.setAnon 0 (.borrowMut 20 (.sym 13 u64Sym))
private def loopΩ_postEnd1 : SymState := loopΩ_postAbs.setAnon 0 (.bot (.ref .erased u64Sym .Mut))
private def loopΩ_postEnd : SymState := loopΩ_postEnd1.setLocal 1 (.live (.sym 13 u64Sym))
private def loopΩ_erased : SymState := loopΩ_postEnd.eraseAnon 0

private theorem loop_callDest_syms_lt :
    ∀ s ∈ (loopΩ_callDest.removeAbs 1).allSyms, s < 13 := by
  intro s hs
  rw [mem_allSyms_iff_containsSym] at hs
  rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAs⟩
  · have hx' : (loopΩ_callDest.removeAbs 1).getLocal? x = some (.live v) := hx
    simp only [SymState.getLocal?_removeAbs] at hx'
    change (loopΩ_callPre.setLocal 4 (.live (.tuple []))).getLocal? x = some (.live v) at hx'
    by_cases hx4 : x = 4
    · subst hx4; rw [SymState.getLocal?_setLocal_self] at hx'
      injection hx' with h1; injection h1 with h1; subst h1
      simp [SymVal.containsSym] at hv
    · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx4)] at hx'
      dsimp only [loopΩ_callPre, loopΩ_ref, loopΩ_inv] at hx'
      by_cases hx3 : x = 3
      · subst hx3; rw [SymState.getLocal?_setLocal_self] at hx'
        injection hx' with h1; injection h1 with h1; subst h1
        simp [SymVal.containsSym] at hv
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx3), SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx4),
          SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx3)] at hx'
        by_cases hx1 : x = 1
        · subst hx1
          rw [SymState.getLocal?_setLocal_self] at hx'
          injection hx' with h1; injection h1 with h1; subst h1
          simp [SymVal.containsSym] at hv
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx1), SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx4),
            SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx3)] at hx'
          by_cases hx2 : x = 2
          · subst hx2; rw [SymState.getLocal?_setLocal_self] at hx'
            injection hx' with h1; injection h1 with h1; subst h1
            simp [SymVal.containsSym] at hv
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx2)] at hx'
            by_cases hx1' : (1 : LocalId) = x
            · exact absurd hx1'.symm hx1
            · rw [SymState.getLocal?_setLocal_ne _ _ hx1'] at hx'
              by_cases hx0 : x = 0
              · subst hx0; rw [SymState.getLocal?_setLocal_self] at hx'
                injection hx' with h1; injection h1 with h1; subst h1
                simp [SymVal.containsSym] at hv
              · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx0)] at hx'; simp [SymState.empty, SymState.getLocal?] at hx'
  · dsimp only [loopΩ_callDest, loopΩ_callPre, loopΩ_ref, loopΩ_inv] at hu
    change SymState.empty.getAnon? u = some v at hu
    simp at hu
  · have hrm : (loopΩ_callDest.removeAbs 1).abs = [] := by cbv
    rw [hrm] at hA; cases hA

private theorem loopCanary_facts :
    placeSymTy? emptySemCrate 64 { kind := .Local 1, ty := u64LLBC } = some u64Sym ∧
    placeSymTy? emptySemCrate 64 { kind := .Local 2, ty := .Scalar .Bool } = some (.scalar .Bool) ∧
    placeSymTy? emptySemCrate 64 { kind := .Local 3, ty := refU64LLBC } = some (.ref (.free 0) u64Sym .Mut) ∧
    placeSymTy? emptySemCrate 64 { kind := .Local 4, ty := unitLLBCCanary } = some .unit ∧
    loopΩ_inv.allBoxDerefPtrPlaces = [] ∧ loopΩ_inv.hasSym 11 = false ∧ loopΩ_inv.hasSym 12 = false ∧
    loopΩ_inv.hasLoan 20 = false ∧ loopΩ_callPre.hasAbsId 1 = false ∧ (loopΩ_callDest.removeAbs 1).AnonFresh 0 ∧
    (loopΩ_callDest.removeAbs 1).hasSym 13 = false ∧ loopΩ_erased.hasSym 10 = false ∧
    ((SymHole.localHole 2 .hole).write? loopΩ_inv (.sym 12 (.scalar .Bool))).map (·.beq loopΩ_cmp) = some true ∧
    ((SymHole.localHole 2 .hole).write? loopΩ_cmp (.bot (.scalar .Bool))).map (·.beq loopΩ_inv) = some true ∧
    ((SymHole.localHole 1 .hole).write? loopΩ_inv (.loanMut 20 u64Sym)).map (·.beq (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym)))) = some true ∧
    ((SymHole.localHole 3 .hole).write? (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))) (.borrowMut 20 (.sym 10 u64Sym))).map (·.beq loopΩ_ref) = some true ∧
    ((SymHole.localHole 4 .hole).write? loopΩ_ref (.bot .unit)).map (·.beq (loopΩ_ref.setLocal 4 (.live (.bot .unit)))) = some true ∧
    ((SymHole.localHole 3 .hole).write? (loopΩ_ref.setLocal 4 (.live (.bot .unit))) (.bot (.ref (.free 0) u64Sym .Mut))).map (·.beq loopΩ_callPre) = some true ∧
    ((SymHole.localHole 4 .hole).write? { loopΩ_callPre with abs := loopΩ_callDest.abs } (.tuple [])).map (·.beq loopΩ_callDest) = some true ∧
    ((loopΩ_callDest.removeAbs 1).setAnon 0 (.borrowMut 20 (.sym 13 u64Sym))).beq loopΩ_postAbs = true ∧
    ((SymHole.anonHole 0 .hole).write? loopΩ_postAbs (.bot (.ref .erased u64Sym .Mut))).map (·.beq loopΩ_postEnd1) = some true ∧
    loopΩ_postEnd1.hasBorrowMut 20 = false ∧
    ((SymLoanTarget.symHole (.localHole 1 .hole)).replaceWithVal? loopΩ_postEnd1 (.sym 13 u64Sym)).map (·.beq loopΩ_postEnd) = some true ∧
    ((SymHole.localHole 1 .hole).write? loopΩ_erased (.sym 10 u64Sym)).map (·.beq loopΩ_inv) = some true := by cbv

private theorem loopCanary_facts2 :
    incInfo.sig.hasNonStaticMutSignature = true ∧ incInfo.sig.nestedInnerRegions = [] ∧
    mainInSlotTysAt incInfo (.free 0) = [] ∧ mainOutSlotTysAt incInfo (.free 0) = [u64Sym] ∧
    buildDagAbsList incInfo [(.free 0, 1)] [] (fun _ => [])
      (fun r => dagAppendDedupLoanShr ((if r == .free 0 then [.borrowMut 20 (.ignored u64Sym)] else []) ++ []) []) true =
      [{ id := 1, regions := [.free 0], entries := [.borrowMut 20 (.ignored u64Sym)], canEnd := true }] ∧
    loopΩ_cmp.allBoxDerefPtrPlaces = [] ∧ (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))).allBoxDerefPtrPlaces = [] ∧
    loopΩ_ref.allBoxDerefPtrPlaces = [] ∧ loopΩ_callDest.allBoxDerefPtrPlaces = [] ∧ loopΩ_postEnd.allBoxDerefPtrPlaces = [] ∧
    checkPlaceDerefPrefixInit loopΩ_inv (.ofLocal 1) 16 = true ∧ resolvePlace? loopΩ_inv (.ofLocal 1) 16 = some (.localHole 1 .hole) ∧
    noAliasedBoxDerefPtr loopΩ_inv (.ofLocal 1) = true ∧
    checkPlaceDerefPrefixInit loopΩ_inv (.ofLocal 2) 16 = true ∧ resolvePlace? loopΩ_inv (.ofLocal 2) 16 = some (.localHole 2 .hole) ∧
    noAliasedBoxDerefPtr loopΩ_inv (.ofLocal 2) = true ∧
    checkPlaceDerefPrefixInit loopΩ_cmp (.ofLocal 2) 16 = true ∧ resolvePlace? loopΩ_cmp (.ofLocal 2) 16 = some (.localHole 2 .hole) ∧
    noAliasedBoxDerefPtr loopΩ_cmp (.ofLocal 2) = true ∧
    checkPlaceDerefPrefixInit (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))) (.ofLocal 3) 16 = true ∧
    resolvePlace? (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))) (.ofLocal 3) 16 = some (.localHole 3 .hole) ∧
    noAliasedBoxDerefPtr (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))) (.ofLocal 3) = true ∧
    checkPlaceDerefPrefixInit loopΩ_ref (.ofLocal 4) 16 = true ∧ resolvePlace? loopΩ_ref (.ofLocal 4) 16 = some (.localHole 4 .hole) ∧
    noAliasedBoxDerefPtr loopΩ_ref (.ofLocal 4) = true ∧
    checkPlaceDerefPrefixInit (loopΩ_ref.setLocal 4 (.live (.bot .unit))) (.ofLocal 3) 16 = true ∧
    resolvePlace? (loopΩ_ref.setLocal 4 (.live (.bot .unit))) (.ofLocal 3) 16 = some (.localHole 3 .hole) ∧
    noAliasedBoxDerefPtr (loopΩ_ref.setLocal 4 (.live (.bot .unit))) (.ofLocal 3) = true ∧
    resolvePlace? { loopΩ_callPre with abs := loopΩ_callDest.abs } (.ofLocal 4) 16 = some (.localHole 4 .hole) ∧
    (SymHole.localHole 1 .hole).read? loopΩ_inv = some (.sym 10 u64Sym) ∧
    (SymHole.localHole 2 .hole).read? loopΩ_inv = some (.bot (.scalar .Bool)) ∧
    (SymHole.localHole 2 .hole).read? loopΩ_cmp = some (.sym 12 (.scalar .Bool)) ∧
    (SymHole.localHole 3 .hole).read? (loopΩ_inv.setLocal 1 (.live (.loanMut 20 u64Sym))) = some (.bot (.ref (.free 0) u64Sym .Mut)) ∧
    (SymHole.localHole 4 .hole).read? loopΩ_ref = some (.tuple []) ∧
    (SymHole.localHole 3 .hole).read? (loopΩ_ref.setLocal 4 (.live (.bot .unit))) = some (.borrowMut 20 (.sym 10 u64Sym)) ∧
    (SymLoanTarget.symHole (.localHole 1 .hole)).read? loopΩ_postAbs = some (.loanMut 20 u64Sym) ∧
    (SymHole.anonHole 0 .hole).read? loopΩ_postAbs = some (.borrowMut 20 (.sym 13 u64Sym)) ∧
    (SymHole.localHole 1 .hole).read? loopΩ_erased = some (.sym 13 u64Sym) := by cbv

private theorem loopCanary_ty_facts :
    valMatchesErasedTy emptySemCrate [] (.sym 10 u64Sym) u64Sym = true ∧
    valMatchesErasedTy emptySemCrate [] (.sym 12 (.scalar .Bool)) (.scalar .Bool) = true ∧
    valMatchesErasedTy emptySemCrate [] (.sym 13 u64Sym) u64Sym = true ∧
    valMatchesErasedTy emptySemCrate [] (.borrowMut 20 (.sym 10 u64Sym)) (.ref (.free 0) u64Sym .Mut) = true ∧
    (SymTy.ref (.free 0) u64Sym .Mut).eqUpToRegions (.ref (.free 0) u64Sym .Mut) = true ∧
    u64Sym.eqUpToRegions u64Sym = true ∧ (.scalar .Bool : SymTy).eqUpToRegions (.scalar .Bool) = true ∧ SymTy.unit.eqUpToRegions .unit = true ∧
    (SymVal.sym 10 u64Sym).hasLoans = false ∧ (SymVal.sym 10 u64Sym).hasBorrows = false ∧ (SymVal.sym 10 u64Sym).hasMutOrResBorrows = false ∧
    (SymVal.sym 10 u64Sym).hasNoBot = true ∧ (SymVal.sym 10 u64Sym).srHasNoBot = true ∧
    (SymVal.sym 10 u64Sym).hasIgnored = false ∧ (SymVal.sym 10 u64Sym).hasResBorrow = false ∧
    (SymVal.bot (.scalar .Bool)).hasNoLoansOrBorrows = true ∧
    (SymVal.sym 12 (.scalar .Bool)).hasLoans = false ∧ (SymVal.sym 12 (.scalar .Bool)).srHasNoBot = true ∧
    (SymVal.sym 12 (.scalar .Bool)).hasIgnored = false ∧
    (SymVal.bot (.ref (.free 0) u64Sym .Mut)).hasNoLoansOrBorrows = true ∧ (SymVal.tuple []).hasNoLoansOrBorrows = true ∧
    (SymVal.borrowMut 20 (.sym 10 u64Sym)).hasLoans = false ∧ (SymVal.borrowMut 20 (.sym 10 u64Sym)).srHasNoBot = true ∧
    (SymVal.borrowMut 20 (.sym 10 u64Sym)).hasIgnored = false ∧
    (SymVal.ignored u64Sym).hasLoans = false ∧ (SymVal.ignored u64Sym).hasBorrows = false ∧ u64Sym.hasBorrows = false ∧
    (SymVal.sym 13 u64Sym).canEndMutBor = true ∧ (SymVal.bot (.ref .erased u64Sym .Mut)).hasNoLoansOrBorrows = true ∧
    (SymVal.sym 13 u64Sym).hasNoLoansOrBorrows = true ∧ (SymVal.sym 13 u64Sym).isPlain = true := by cbv

private theorem loopCallMutTwice_canary :
    let ctx : PolyTyCtx EmptyE emptySemCrate idU64Fd :=
      { tyCarriers := fun i => Fin.elim0 i, constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i, dicts := PUnit.unit }
    let sglob := StaticGlobalSig.empty ctx
    let mkU64 (n : Nat) : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 n⟩
    let fooSpec : CallSpecEntry EmptyE emptySemCrate ctx :=
      { info := incInfo, isDag := rfl, inputTys := [.ref (.free 0) u64Sym .Mut], outputTy := .unit
        hsigIn := rfl, hsigOut := rfl
        callModel := fun a_in =>
          let x := cast (ctx.carrier_uint .U64) (cast (ctx.carrier_ref (.free 0) u64Sym .Mut) a_in)
          let hty : BackClosureTuple EmptyE emptySemCrate idU64Fd ctx.tyCarriers ctx.constVals ctx.dicts incInfo ctx.adtMap =
              (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) := by
            dsimp only [BackClosureTuple]; rw [show incInfo.outlivesDagOrder = [.free 0] from rfl]
            dsimp only [List.map, rightProdType, BackRegionClosure]
            rw [loopCanary_facts2.2.1]
            simp only [List.contains, List.elem_nil, Bool.false_eq_true, ↓reduceIte]
            rw [loopCanary_facts2.2.2.1, loopCanary_facts2.2.2.2.1]; rfl
          let res : ctx.carrier .unit × BackClosureTuple EmptyE emptySemCrate idU64Fd
              ctx.tyCarriers ctx.constVals ctx.dicts incInfo ctx.adtMap :=
            (cast ctx.carrier_unit.symm (), cast hty.symm fun _ => pure (cast (ctx.carrier_uint .U64).symm ⟨x.bv + 1#64⟩))
          pure (cast (by simp [CallSpecResult, loopCanary_facts2.1]) res) }
    let callOracle : CallSpecOracle EmptyE emptySemCrate ctx := fun _ => some fooSpec
    let dropOracle : DropSpecOracle EmptyE emptySemCrate ctx :=
      { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () }
    ∃ it_loop,
      SymEval emptySemCrate [] ctx sglob dropOracle callOracle 1 loopΩ_inv
        (.stmt (.Loop loopCanaryBody)) (SymPost.ofNormal loopΩ_inv) it_loop ∧
      (let env₀ : SymExecEnv ctx := { vals := (SymValEnv.empty ctx).insert 10 u64Sym (mkU64 10) }
       (it_loop env₀ >>= fun | .normal e => pure (e.vals 10 u64Sym) | _ => Aeneas.ITree.ub "bad") =
         ITree.tau (ITree.tau (pure (some (mkU64 12))))) := by
  intro ctx sglob mkU64 fooSpec callOracle dropOracle
  obtain ⟨ht1, ht2, ht3, ht4, hal, hf11, hf12, hf20, hfA1, hfAn, hf13, hf10,
    hwCmp, hwInv, hwR1, hwR2, hwC1, hwC2, hwC3, hpAbs, hwE1, hb20, hwE2, hwBack⟩ := loopCanary_facts
  obtain ⟨_, _, _, _, hDagL, hnbCmp, hnbR1, hnbRef, hnbCD, hnbPE,
    hp1, hr1, hbx1, hp2i, hr2i, hbx2i, hp2c, hr2c, hbx2c, hp3r, hr3r, hbx3r,
    hp4r, hr4r, hbx4r, hp3c, hr3c, hbx3c, hr4d,
    hrd1i, hrd2i, hrd2c, hrd3r, hrd4r, hrd3c, hrdL1, hrdAn, hrd1e⟩ := loopCanary_facts2
  obtain ⟨hv10, hv12, hv13, hvb20, heqrRef, heqr64, heqrB, heqrU,
    hl10, hbr10, hm10, hnb10, hsb10, hi10, hrb10, hlb2, hl12, hsb12, hi12,
    hlbr, hlbt, hlb20, hsb20, hi20, hli, hbi, hbu, hce13, hlbe, hlb13, hpl13⟩ := loopCanary_ty_facts
  have hpb : ∀ {Ω : SymState} {x : LocalId}, checkPlaceDerefPrefixInit Ω (.ofLocal x) 16 = true →
      PlaceBoundsOk Ω (.ofLocal x) := fun h =>
    PlaceBoundsOk.of_no_index (checkPlaceDerefPrefixInit_sound (fuel := 16) h) (fun _ hm => by cases hm)
  have hsv10 : semValMatchesErasedTy emptySemCrate [] (.sym 10 u64Sym) u64Sym = true := by cbv
  have hfr_inv : loopΩ_inv.freshSym ≤ 11 := by cbv
  have hcopy : EvalOperandRange emptySemCrate [] ctx sglob 11 12 loopΩ_inv (.Copy { kind := .Local 1, ty := u64LLBC })
      (.sym 11 u64Sym) u64Sym loopΩ_inv _ :=
    ⟨1, .copy (τ := u64Sym) (v := .sym 10 u64Sym) (symValLookupFn ctx 10 u64Sym) (.local (Nat.le_refl _) loopΩ_inv 1 u64LLBC)
      (hpb hp1) (resolvePlace?_sound (fuel := 16) hr1).to_read
      (.hole (v_raw := .sym 10 u64Sym) rfl hrd1i rfl hsv10) ⟨u64Sym, ht1, heqr64⟩ hl10 hm10 hnb10 rfl
      (.sym ((loopΩ_inv.hasSym_false_iff_symFresh 11).mp hf11) ⟨Nat.le_refl _, by decide⟩) (symValLookupFn_spec (hnoPat := by trivial))⟩
  have hcmp : SymEval emptySemCrate [] ctx sglob dropOracle callOracle 1 loopΩ_inv
      (.stmt loopCanaryCmpSt) (((SymPost.ofNormal loopΩ_inv).enterLoop loopΩ_inv).withNormal loopΩ_cmp) _ :=
    .assign hfr_inv (.binaryScalar (s₁ := 13) hcopy ⟨0, .constUInt (Nat.le_refl _) .U64 12 u64LLBC ⟨BitVec.ofNat 64 12⟩ (by decide)⟩
      ⟨by decide, by decide, by decide, by decide⟩ ((loopΩ_inv.hasSym_false_iff_symFresh 12).mp hf12) ⟨Nat.le_refl _, by decide⟩)
      (EvalPlaceExprRange.local _ loopΩ_inv 2 (.Scalar .Bool)) (hpb hp2i) (resolvePlace?_sound (fuel := 16) hr2i)
      ⟨hbx2i, by cbv⟩ rfl hrd2i hlb2 ht2 heqrB (symState_opt_eq_of_beq hwCmp) rfl (.nil _ (SymState.boxDerefPtrsAlive_of_nil hnbCmp))
  have hmv2 : EvalOperand emptySemCrate [] ctx sglob loopΩ_cmp (.Move { kind := .Local 2, ty := .Scalar .Bool })
      (.sym 12 (.scalar .Bool)) (.scalar .Bool) loopΩ_inv _ :=
    .move (symValLookupFn ctx 12 (.scalar .Bool)) (.local loopΩ_cmp 2 (.Scalar .Bool))
      (hpb hp2c) (resolvePlace?_sound (fuel := 16) hr2c) hbx2c rfl hrd2c hl12 hsb12 hi12 (by cbv)
      ht2 hv12 (symState_opt_eq_of_beq hwInv) (symValLookupFn_spec (hnoPat := by trivial))
  let matchAbs : CallSiteAbsMatch emptySemCrate [] idU64Fd loopΩ_callPre
      { loopΩ_callPre with abs := loopΩ_callDest.abs } incInfo [.borrowMut 20 (.sym 10 u64Sym)] (.tuple []) :=
    { mainPairs := [(.free 0, 1)], pipePairs := []
      A_in := fun r => (if r == .free 0 then [.borrowMut 20 (.ignored u64Sym)] else []) ++ []
      P_in := fun _ => [] ++ [], A_out := fun _ => [], P_out := fun _ => [], S_ret := []
      pipeEntries := fun _ => [], mainEntries := fun r => dagAppendDedupLoanShr ((if r == .free 0 then [.borrowMut 20 (.ignored u64Sym)] else []) ++ []) []
      hmain_keys := rfl, hpipe_keys := loopCanary_facts2.2.1.symm, hall_nd := (by decide)
      hargs_abs := .cons (.«mut» (ρ := .free 0) (v_in := .sym 10 u64Sym) (by decide) hbu ⟨hl10, hbr10⟩ hv10) .nil
      hret_proj := .tuple .nil
      hdisjLoan := (fun _ _ => ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h)⟩)
      hdisjSym := (fun _ _ => ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h)⟩)
      hdisjInRet := ⟨(fun _ _ => by cbv), (fun _ _ => ⟨by cbv, (fun h => by cases h)⟩)⟩
      hstat_nd := .nil, hmain_ent := (fun _ => rfl), hpipe_ent := (fun _ => rfl)
      habs_fresh := (fun A hA => by
        rw [hDagL] at hA; simp only [List.mem_singleton] at hA; subst hA
        exact (loopΩ_callPre.hasAbsId_false_iff_absIdFresh 1).mp hfA1)
      hret_fresh := (fun _ h => by cbv at h), hret_loans := (fun _ h => by cbv at h), hstat_fresh := (fun _ h => by cases h)
      hpost_loc := rfl, hpost_anon := rfl, hpost_stat := rfl, hpost_abs := (by cbv), houtlives := (fun _ h => by cases h) }
  let valOfRef : SymExecEnv ctx → Option (ctx.carrier u64Sym) := symValLookupFn ctx 10 u64Sym
  let valOfMov : SymExecEnv ctx → Option (ctx.carrier (.ref (.free 0) u64Sym .Mut)) :=
    fun env => (env.vals 10 u64Sym).map (cast (ctx.carrier_ref (.free 0) u64Sym .Mut).symm)
  have hvalMov : ∀ env a, valOfMov env = some a ↔ EvalSymVal emptySemCrate [] ctx sglob (loopΩ_ref.setLocal 4 (.live (.bot .unit))) env.vals (.borrowMut 20 (.sym 10 u64Sym)) (.ref (.free 0) u64Sym .Mut) a := by
    intro env a; dsimp only [valOfMov]; rw [Option.map_eq_some_iff]; constructor
    · rintro ⟨a', ha', rfl⟩; exact .borrowMut (.sym ha' (by simp [SymTy.eqUpToErasedRegions]) rfl)
    · intro h; cases h with | borrowMut hi => cases hi with | sym hg _ _ => exact ⟨_, hg, rfl⟩
  have href : SymEval emptySemCrate [] ctx sglob dropOracle callOracle 1 loopΩ_inv
      (.stmt (.Assign { kind := .Local 3, ty := refU64LLBC } (.Ref { kind := .Local 1, ty := u64LLBC } .Mut)))
      (((SymPost.ofNormal loopΩ_inv).enterLoop loopΩ_inv).withNormal loopΩ_ref) _ :=
    SymEval.assign (Nat.le_refl _) (.refMut valOfRef (.inl rfl) (EvalPlaceExprRange.local _ loopΩ_inv 1 u64LLBC) (hpb hp1)
      (resolvePlace?_sound (fuel := 16) hr1) hbx1 rfl rfl hrd1i ⟨⟨u64Sym, ht1, heqr64⟩, by cbv⟩ hsv10 hl10 hsb10 hrb10 hi10
      ((loopΩ_inv.hasLoan_false_iff_loanFresh 20).mp hf20) (symState_opt_eq_of_beq hwR1) (symValLookupFn_spec (hnoPat := by trivial)))
    (EvalPlaceExprRange.local _ _ 3 refU64LLBC) (hpb hp3r) (resolvePlace?_sound (fuel := 16) hr3r) ⟨hbx3r, by cbv⟩ rfl hrd3r hlbr ht3 heqrRef
    (symState_opt_eq_of_beq hwR2) rfl (.nil _ (SymState.boxDerefPtrsAlive_of_nil hnbRef))
  have hcall : SymEval emptySemCrate [] ctx sglob dropOracle callOracle 1 loopΩ_ref
      (.stmt (Statement.Call loopCanaryFooCall { kind := .Local 4, ty := unitLLBCCanary } { statements := [] }))
      (((SymPost.ofNormal loopΩ_inv).enterLoop loopΩ_inv).withNormal loopΩ_callDest) _ :=
    .call (matchAbs := matchAbs) rfl (.local loopΩ_ref 4 unitLLBCCanary) (hpb hp4r)
      (resolvePlace?_sound (fuel := 16) hr4r) hbx4r rfl hrd4r hlbt ht4 (symState_opt_eq_of_beq hwC1)
      ⟨_, _, Nat.le_refl _, .single (EvalOperandRange.move valOfMov (EvalPlaceExprRange.local _ _ 3 refU64LLBC) (hpb hp3c) (resolvePlace?_sound (fuel := 16) hr3c) hbx3c rfl hrd3c hlb20 hsb20 hi20 (by cbv) ht3 hvb20 (symState_opt_eq_of_beq hwC2) hvalMov)⟩
      (resolvePlace?_sound (fuel := 16) hr4d) rfl heqrU (symState_opt_eq_of_beq hwC3) rfl (.nil _ (SymState.boxDerefPtrsAlive_of_nil hnbCD))
  have hRelEnd : ReleaseAbsEntriesSyms false 1 (loopΩ_callDest.removeAbs 1) [.borrowMut 20 (.ignored u64Sym)] [(20, 13, u64Sym)] [] loopΩ_postAbs :=
    .borrowMut (u := 0) (σ := 13) (ty := u64Sym) rfl ⟨hli, hbi⟩ (fun _ => hbu) hfAn
      (((loopΩ_callDest.removeAbs 1).hasSym_false_iff_symFresh 13).mp hf13)
      (loop_callDest_syms_lt) (fun h => by cases hbu.symm.trans h)
      (by simp only [hbu, Bool.false_eq_true, ↓reduceIte, SymVal.mkSym]; rw [SymState.beq_sound hpAbs]; exact .nil _)
  have hReorgTail : ReorgWithEnv emptySemCrate [] ctx sglob loopΩ_callDest loopΩ_postEnd _ :=
    .cons (.endAbsFlat (aid := 1) rfl (by decide) rfl (fun C hC => by simp only [loopΩ_callDest, List.mem_singleton] at hC; subst hC; decide) hRelEnd)
      (.cons (.endMutLoanLocal rfl hrdL1 hrdAn rfl ⟨rfl, rfl⟩ hce13 rfl (symState_opt_eq_of_beq hwE1)
        (SymState.not_containsBorrowMut_of_hasBorrowMut_false hb20) (symState_opt_eq_of_beq hwE2))
        (.nil _ (SymState.boxDerefPtrsAlive_of_nil hnbPE)))
  have hRelTail : StateRelWithEnv emptySemCrate [] ctx sglob loopΩ_postEnd loopΩ_inv _ :=
    .cons (.pureStep (.eraseAnon (u := 0) (v := .bot (.ref .erased u64Sym .Mut)) rfl hlbe) trivial trivial)
      (.cons (.valToSym (symValLookupFn ctx 13 u64Sym) hrd1e hlb13 setChoice_boxEmpty_facts.2
        ⟨hpl13, SymState.boxDerefPtrsAlive_of_nil hal, .inl rfl⟩ hbu ⟨hv13, by cbv⟩
        ((loopΩ_erased.hasSym_false_iff_symFresh 10).mp hf10) (symState_opt_eq_of_beq hwBack)
        (symValLookupFn_spec (hnoPat := by trivial))) (.nil _ (SymState.boxDerefPtrsAlive_of_nil hal)))
  have hbody : SymEval emptySemCrate [] ctx sglob dropOracle callOracle 1 loopΩ_inv (.stmts loopCanaryBody.statements)
      ((SymPost.ofNormal loopΩ_inv).enterLoop loopΩ_inv) _ :=
    .cons hcmp (.cons (.switchSymBool hmv2 rfl rfl (.consDiverge (.«break» 0 rfl))
      (.cons href (.cons hcall (.reorgPre hReorgTail (.stateRelPre hRelTail (.nil rfl)))))) (.nil rfl))
  refine ⟨_, .loop (.nil loopΩ_inv (SymState.boxDerefPtrsAlive_of_nil hal)) hbody, ?_⟩
  dsimp only
  rw [LawfulMonad.pure_bind]
  have h10_12 : (compare (⟨BitVec.ofNat 64 10⟩ : UScalar 64 .U64).val (⟨BitVec.ofNat 64 12⟩ : UScalar 64 .U64).val == .eq) = false := rfl
  have h11_12 : (compare (⟨BitVec.ofNat 64 11⟩ : UScalar 64 .U64).val (⟨BitVec.ofNat 64 12⟩ : UScalar 64 .U64).val == .eq) = false := rfl
  have h12_12 : (compare (⟨BitVec.ofNat 64 12⟩ : UScalar 64 .U64).val (⟨BitVec.ofNat 64 12⟩ : UScalar 64 .U64).val == .eq) = true := rfl
  have hk20 : (BackSlotKey.loan 20 == BackSlotKey.loan 20) = true := rfl; have h11 : ((1 : AbsId) == 1) = true := rfl
  have hord : incInfo.outlivesDagOrder = [.free 0] := rfl
  have hni := loopCanary_facts2.2.1; have hmi := loopCanary_facts2.2.2.1
  have hmo := loopCanary_facts2.2.2.2.1; have hmut := loopCanary_facts2.1
  have hi11 : ∀ (Γ : SymValEnv ctx) (a : ctx.carrier u64Sym), (Γ.insert 11 u64Sym a) 10 u64Sym = Γ 10 u64Sym :=
    fun Γ a => SymValEnv.insert_ne Γ u64Sym u64Sym a (Or.inl (by decide))
  have hi12 : ∀ (Γ : SymValEnv ctx) (a : ctx.carrier (.scalar .Bool)), (Γ.insert 12 (.scalar .Bool) a) 10 u64Sym = Γ 10 u64Sym :=
    fun Γ a => SymValEnv.insert_ne Γ (.scalar .Bool) u64Sym a (Or.inl (by decide))
  have stepSimp : ∀ (n : Nat), (n = 10 ∨ n = 11) → (BitVec.ofNat 64 n + 1#64) = BitVec.ofNat 64 (n + 1) := by
    rintro _ (rfl | rfl) <;> rfl
  have hty_inc : BackClosureTuple EmptyE emptySemCrate idU64Fd ctx.tyCarriers ctx.constVals ctx.dicts incInfo ctx.adtMap =
      (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) := by
    dsimp only [BackClosureTuple]; rw [hord]
    dsimp only [List.map, rightProdType, BackRegionClosure]
    rw [hni]; simp only [List.contains, List.elem_nil, Bool.false_eq_true, ↓reduceIte]
    rw [hmi, hmo]; rfl
  have h_reg_aux : ∀ (regs : List RegionVar), regs = [.free 0] →
      ∀ (b : rightProdType (regs.map (BackRegionClosure EmptyE emptySemCrate idU64Fd ctx.tyCarriers ctx.constVals ctx.dicts incInfo · ctx.adtMap)))
        (cl : Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) (env : SymExecEnv ctx),
        b ≍ cl →
        (registerCallBacksAux ctx incInfo matchAbs.mainPairs matchAbs.pipePairs matchAbs.A_in
          matchAbs.P_in matchAbs.A_out matchAbs.P_out (some [.borrowMut 20 (.sym 10 u64Sym)]) (some (.tuple []))
          regs b env).backs 1 (SlotValMap.empty ctx) =
        (do let a_out ← cl ()
            pure ((SlotValMap.empty ctx).insert (.loan 20) u64Sym a_out)) := by
    rintro _ rfl b cl env hb; rw [registerCallBacksAux]; dsimp only [matchAbs, lookupDagAbsId?]
    simp only [List.findSome?, beq_self_eq_true, ↓reduceIte]
    have hnif : incInfo.sig.nestedInnerRegions.contains (.free 0) = false := by rw [hni]; rfl
    rw [dite_eq_right (fun h => False.elim (Bool.false_ne_true (hnif.symm.trans h)))]
    have hmk : ∀ (inKeys outKeys : List BackSlotKey) (inTys outTys : List SymTy),
        inKeys = [] → outKeys = [.loan 20] → inTys = [] → outTys = [u64Sym] →
        ∀ (f : BackSlotClosure EmptyE emptySemCrate idU64Fd ctx.tyCarriers ctx.constVals ctx.dicts
          inTys outTys ctx.adtMap), f ≍ cl →
        makeCallBack ctx inKeys outKeys inTys outTys f (SlotValMap.empty ctx) =
        (do let a_out ← cl (); pure ((SlotValMap.empty ctx).insert (.loan 20) u64Sym a_out)) := by
      rintro _ _ _ _ rfl rfl rfl rfl f hf; obtain rfl := eq_of_heq hf
      dsimp only [makeCallBack, writeSlotKeysRightProd, readSlotKeysRightProd?]; rfl
    dsimp only [SymExecEnv.insertBack]; simp only [h11, ↓reduceIte]
    exact hmk _ _ _ _ (by cbv) (by cbv) hmi hmo _ ((cast_heq _ _).trans hb)
  have h_reg : ∀ (cl : Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym)) (env : SymExecEnv ctx)
      (h_ty : BackClosureTuple EmptyE emptySemCrate idU64Fd ctx.tyCarriers ctx.constVals ctx.dicts incInfo ctx.adtMap =
        (Unit → ITree (termE ⊕ₑ EmptyE) (ctx.carrier u64Sym))),
      (registerCallBacks ctx incInfo matchAbs.mainPairs matchAbs.pipePairs matchAbs.A_in
        matchAbs.P_in matchAbs.A_out matchAbs.P_out (cast h_ty.symm cl) env
        (some [.borrowMut 20 (.sym 10 u64Sym)]) (some (.tuple []))).backs 1 (SlotValMap.empty ctx) =
      (do let a_out ← cl (); pure ((SlotValMap.empty ctx).insert (.loan 20) u64Sym a_out)) :=
    fun cl env h_ty => h_reg_aux incInfo.outlivesDagOrder hord (cast h_ty.symm cl) cl env (cast_heq _ _)
  have hmint_vals : ∀ (e : SymExecEnv ctx) ls ℓ, (e.mintFreshLoan ls ℓ).vals = e.vals :=
    fun e ls ℓ => by dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl
  have hmint_sym : ∀ (e : SymExecEnv ctx) ls ℓ s t, (e.mintFreshLoan ls ℓ).vals.sym s t = e.vals.sym s t :=
    fun e ls ℓ s t => by rw [hmint_vals]
  have halias_10 : ∀ (Γ : SymValEnv ctx), (Γ.aliasSymTyped 10 u64Sym 11).sym 10 u64Sym = Γ.sym 10 u64Sym :=
    fun Γ => by change (Γ.aliasSymTyped 10 u64Sym 11) 10 u64Sym = Γ 10 u64Sym; simp [show ((10 : SymId) == 11) = false from rfl]
  have halias_11 : ∀ (Γ : SymValEnv ctx), (Γ.aliasSymTyped 10 u64Sym 11).sym 11 u64Sym = Γ.sym 10 u64Sym :=
    fun Γ => by change (Γ.aliasSymTyped 10 u64Sym 11) 11 u64Sym = Γ 10 u64Sym; simp [SymTy.eqUpToErasedRegions]
  have hi12_sym : ∀ (Γ : SymValEnv ctx) (a : ctx.carrier (.scalar .Bool)), (Γ.insert 12 (.scalar .Bool) a).sym 10 u64Sym = Γ.sym 10 u64Sym :=
    fun Γ a => hi12 Γ a
  have h_loans_unit : (loansInVal (.tuple []) ++
      (incInfo.outlivesDagOrder.flatMap fun ρ => (matchAbs.A_out ρ).flatMap loansInAbsEntry) ++
      matchAbs.S_ret.map Prod.fst).eraseDups = [] := by cbv
  rw [Aeneas.ITree.loop_ret_inl]; rotate_right 1
  · dsimp only [symValLookupFn, SymExecEnv.withVals, SymExecEnv.insertVal, carrierToScalarVal?, evalIntBinOpITree,
      liftScalarResult, evalIntBinOp, evalRelBinOp, scalarValToCarrier?, valOfRef, valOfMov, fooSpec,
      execEndAbsBack, endMutLoanLocalEnv, bindReleasedMutSyms?, List.foldl]
    simp only [hmint_sym, h_loans_unit, List.foldl, hi12_sym, halias_10,
      SymValEnv.insert_self, hmut, h10_12, Bool.false_eq_true, ↓reduceIte,
      ↓reduceDIte, cast_cast, cast_eq, Option.map_some, LawfulMonad.pure_bind, mkU64]
    rw [h_reg _ _ hty_inc, LawfulMonad.pure_bind]
    simp only [stepSimp 10 (Or.inl rfl), SlotValMap.getTyped?, SlotValMap.insert, hk20,
      SymValEnv.insert_self, ↓reduceIte, ↓reduceDIte, cast_eq, LawfulMonad.pure_bind]; rfl
  · rw [ITree.tau_bind, Aeneas.ITree.loop_ret_inl]; rotate_right 1
    · dsimp only [symValLookupFn, SymExecEnv.withVals, SymExecEnv.insertVal, carrierToScalarVal?, evalIntBinOpITree,
        liftScalarResult, evalIntBinOp, evalRelBinOp, scalarValToCarrier?, valOfRef, valOfMov, fooSpec,
        execEndAbsBack, endMutLoanLocalEnv, bindReleasedMutSyms?, List.foldl]
      simp only [hmint_sym, h_loans_unit, List.foldl, hi12_sym, halias_10,
        SymValEnv.insert_self, hmut, h11_12, Bool.false_eq_true, ↓reduceIte,
        ↓reduceDIte, cast_cast, cast_eq, Option.map_some, LawfulMonad.pure_bind]
      rw [h_reg _ _ hty_inc, LawfulMonad.pure_bind]
      simp only [stepSimp 11 (Or.inr rfl), SlotValMap.getTyped?, SlotValMap.insert, hk20,
        SymValEnv.insert_self, ↓reduceIte, ↓reduceDIte, cast_eq, LawfulMonad.pure_bind]; rfl
    · rw [ITree.tau_bind, Aeneas.ITree.loop_ret_inr]; rotate_right 1
      · dsimp only [symValLookupFn, SymExecEnv.withVals, SymExecEnv.insertVal, carrierToScalarVal?, evalIntBinOpITree,
          liftScalarResult, evalIntBinOp, evalRelBinOp, scalarValToCarrier?, mkU64]
        simp only [SymValEnv.insert_self, h12_12, ↓reduceIte, ↓reduceDIte, cast_cast, cast_eq, LawfulMonad.pure_bind]; rfl
      · rw [show ∀ (x : SymExitVal (SymExecEnv ctx))
              (f : SymExitVal (SymExecEnv ctx) → ITree (termE ⊕ₑ EmptyE) (Option (ctx.carrier u64Sym))),
              (ITree.ret x >>= f) = f x from fun x f => LawfulMonad.pure_bind x f]
        dsimp only
        rw [hi12_sym]
        simp only [halias_10, SymValEnv.insert_self, mkU64]

/-- Canary 10 (Hybrid C `freshMutLoanAbs` + `endAbsFlat` regression canary):
    verifies `StateRelStepWithEnv.freshMutLoanAbs` captures `valOf` into an output-only closure
    and `ReorgOneWithEnv.endAbsFlat` binds the captured Layer-1 value (`42`) without `ITree.ub`. -/
private theorem freshMutLoanAbs_endAbs_canary :
    let ctx : PolyTyCtx EmptyE emptySemCrate idU64Fd :=
      { tyCarriers := fun i => Fin.elim0 i, constVals := fun i => Fin.elim0 i
        layouts := fun i => Fin.elim0 i, dicts := PUnit.unit }
    let sglob := StaticGlobalSig.empty ctx
    let u42 : ctx.carrier u64Sym := cast (ctx.carrier_uint .U64).symm ⟨BitVec.ofNat 64 42⟩
    let Ω₀ : SymState := SymState.empty.setLocal 1 (.live (.sym 1 u64Sym))
    let Ω₁ : SymState := (SymState.empty.setLocal 1 (.live (.loanMut 10 u64Sym))).pushAbs
      { id := 0, regions := [.free 0], entries := [.borrowMut 10 (.ignored u64Sym)] }
    let Ω₂ : SymState := (SymState.empty.setLocal 1 (.live (.loanMut 10 u64Sym))).setAnon 0
      (.borrowMut 10 (.sym 2 u64Sym))
    ∃ xf_fresh xf_end,
      StateRelStepWithEnv emptySemCrate [] ctx sglob Ω₀
        (.freshMutLoanAbs (.localHole 1 .hole) 10 0 [.free 0] (some u64Sym)) Ω₁ xf_fresh ∧
      ReorgOneWithEnv emptySemCrate [] ctx sglob Ω₁ Ω₂ xf_end ∧
      (let env₀ : SymExecEnv ctx := { vals := (SymValEnv.empty ctx).insert 1 u64Sym u42 }
       (do let e1 ← xf_fresh env₀; let e2 ← xf_end e1; pure (e2.vals 2 u64Sym)) = pure (some u42)) := by
  intro ctx sglob u42 Ω₀ Ω₁ Ω₂
  have hrel : ReleaseAbsEntriesSyms false 0 (Ω₁.removeAbs 0) [.borrowMut 10 (.ignored u64Sym)]
      [(10, 2, u64Sym)] [] Ω₂ :=
    .borrowMut (u := 0) (σ := 2) (ty := u64Sym) rfl ⟨by cbv, by cbv⟩ (fun _ => by cbv)
      (by cbv) (((Ω₁.removeAbs 0).hasSym_false_iff_symFresh 2).mp (by cbv))
      (fun s hs => by
        exfalso
        rw [mem_allSyms_iff_containsSym] at hs
        rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, _⟩
        · have hx' : (Ω₁.removeAbs 0).getLocal? x = some (.live v) := hx
          simp only [SymState.getLocal?_removeAbs] at hx'
          change (SymState.empty.setLocal 1 (.live (.loanMut 10 u64Sym))).getLocal? x = some (.live v) at hx'
          by_cases hx1 : x = 1
          · subst hx1; rw [SymState.getLocal?_setLocal_self] at hx'
            injection hx' with h1; injection h1 with h1; subst h1; simp [SymVal.containsSym] at hv
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hx1)] at hx'; simp [SymState.empty, SymState.getLocal?] at hx'
        · dsimp only [Ω₁] at hu
          change SymState.empty.getAnon? u = some v at hu
          simp at hu
        · have hrm : (Ω₁.removeAbs 0).abs = [] := by cbv
          rw [hrm] at hA; cases hA) (fun h => by cases (by cbv : u64Sym.hasBorrows = false).symm.trans h)
      (by rw [show (if u64Sym.hasBorrows then _ else _) = Ω₂ by cbv]; exact .nil _)
  refine ⟨_, _, .freshMutLoanAbs (symValLookupFn ctx 1 u64Sym) rfl rfl
    ⟨rfl, SymState.checkBoxDerefPtrsAlive_sound (fuel := 16) (by cbv)⟩ (by cbv) (by cbv) rfl (by cbv) ⟨by cbv, by cbv⟩
    (by decide) ((Ω₀.hasLoan_false_iff_loanFresh 10).mp (by cbv))
    ((Ω₀.hasAbsId_false_iff_absIdFresh 0).mp (by cbv)) rfl (symValLookupFn_spec (hnoPat := by trivial)),
    .endAbsFlat (aid := 0) (by cbv) (by decide) (by cbv)
      (fun C hC => by
        simp only [Ω₁, SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with h | rfl
        · cases h
        · decide) hrel, ?_⟩
  have h_no10 : Ω₀.allLoans.any (fun x => id x == 10) = false := by cbv
  dsimp only
  rw [mintFreshLoan_fresh_id _ Ω₀.allLoans 10 rfl rfl h_no10]
  dsimp only [symValLookupFn, execEndAbsBack, bindReleasedMutSyms?, SymExecEnv.insertBack,
    SymExecEnv.removeBack]
  have hk10 : (BackSlotKey.loan 10 == BackSlotKey.loan 10) = true := rfl
  have h00 : ((0 : AbsId) == 0) = true := rfl
  simp only [↓reduceDIte, cast_eq, LawfulMonad.pure_bind, h00, ↓reduceIte,
    SlotValMap.getTyped?, SlotValMap.insert, hk10, List.foldl, SymValEnv.insert_self]

/-- Canary 11 (Seam-1 `CallArgToAbs.refMutNestedSym` + `P_in = fun _ => []` regression canary):
    verifies forwarding an existing symbolic `&'a mut &'r mut u64` parameter to a nested helper call
    uses `CallArgToAbs.refMutNestedSym` with empty `P_in` and routes `.loan 2` (`'a`) and `.proj 2 'r` (`'r`). -/
private theorem nestedCallArgToAbs_canary :
    let r0 : RegionVar := .free 0; let r1 : RegionVar := .free 1
    let refB : SymTy := .ref r1 u64Sym .Mut; let refA : SymTy := .ref r0 refB .Mut
    let vArg : SymVal := .borrowMut 2 (.symB 2 refB)
    ∃ A_in, CallArgToAbs emptySemCrate [] SymState.empty refA vArg A_in (fun _ => []) ∧
      A_in r0 = [.borrowMut 2 (.ignored refB)] ∧
      A_in r1 = [.projBorrows 2 refB [r1]] ∧
      callPipeArgKeysAt id r1 refA vArg = [.loanInner 2 r1] ∧
      callOuterToPipeKeysAt id r0 r1 refA vArg = [.outerToPipe 2 r1] ∧
      callDirectMutKeysAt r0 refA vArg = [.loan 2] ∧
      callNestedMutInnerKeysAt r1 refA vArg = [.proj 2 r1] := by
  intro r0 r1 refB refA vArg
  refine ⟨_, CallArgToAbs.refMutNestedSym (ρ' := r0) (τ_in := refB) (τ_sv := refB) (ℓ := 2) (σ := 2)
    (by decide) (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) rfl,
    by cbv, by cbv, by cbv, by cbv, by cbv, by cbv⟩

end LitmusCanaries

end Aeneas.Sym
