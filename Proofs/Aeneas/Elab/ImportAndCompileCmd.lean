/-
  Single-Command `.llbc` Importer, Certificate Synthesizer, and Shallow Compiler
  (`Aeneas.Elab.ImportAndCompileCmd`).

  Provides `#aeneas_import`, collapsing the ~480-line two-file `*Defs.lean` + `*L1.lean`
  boilerplate into a single command:
  ```lean
  #aeneas_import (allowHarnessIntrinsics := true)
    "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc" as PureBorrows
  ```
  In a single JSON parse + elaboration pass (with automatic reachable-slice pruning on large
  `--extract-opaque-bodies` crates), `#aeneas_import` emits inside `namespace <Ns>`:
  1. Clean user ADTs (`<Ns>.<Adt>`), carrier isomorphisms, `<Ns>.crate`, `<Ns>.crateAdtMap`,
     `<Ns>.crateL1Env`, first-class curried shallow Lean functions `<Ns>.<fn>`, `<Ns>.<fn>_poly`,
     `<Ns>.<fn>_model_eq`, and `<Ns>.<fn>_borrowChecks` (via `CompileCrateShallow`).
  2. `<Ns>.erasedCrate`, `<Ns>.crate_erase_eq`, `<Ns>.bundle`, `<Ns>.prog`, `<Ns>.monoCert`,
     `<Ns>.tbl` (`:= MonoTables.ofCert <Ns>.monoCert`), and `<Ns>.safeFunIds`.
  3. Kernel-checked LLBC/MiniRust certificates (`0` `sorry`, `0` `unsafe`, `0` `native_decide`,
     `0` `bv_decide`): `<Ns>.prog_initOk`, `<Ns>.bundle_oracleValid`, `<Ns>.bundle_polyTysWf`,
     `<Ns>.bundle_oracleExact`, `<Ns>.bundle_noCycleStubs`, `<Ns>.mkProgCtx`,
     `<Ns>.safeFuns_lowered`, `<Ns>.certs` (`CrateLoweringAndMonoCertsCore`, when `entryPoint?`
     is present), and `<Ns>.importCerts` (`AeneasImportedCrateCerts`).
-/
import Tools.ImportMeta
import Proofs.PolyMiniRust.MonoCert
import Proofs.LLBC.Poly.ResolvePolyWf
import Proofs.LLBC.Adequacy
import Proofs.LLBC.AstLower
import Proofs.LLBC.AstMonoInst
import Proofs.Aeneas.Showcases.ShowcaseCertHelpersCore
import Proofs.Aeneas.Elab.CompileCrateShallow

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (FunDeclId TypeDeclId GlobalDeclId TraitDeclId TraitImplId)
open _root_.LLBC _root_.LLBC.Poly _root_.Aeneas.Showcases

/-! ## Section 1: Pure Kernel Certificate Combinators & `AeneasImportedCrateCerts` -/

section KernelCertCombinators

/-- Explicit-witness `MonoInstWith` corollary of `MiniRust.Poly.checkMonoInst`. -/
theorem checkMonoInstWith_sound (T : Type) [Target T]
    (bundle : PolyBundle) (mono : Program) (cert : MonoCert)
    (h : checkMonoInst T bundle mono cert = true) :
    MonoInstWith T bundle mono (MonoTables.ofCert cert) cert.mainId cert.mainName := by
  unfold checkMonoInst at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hstart⟩, hmain⟩, hstartFn⟩, htraits⟩, hfns⟩, hglobs⟩, hvts⟩, hsynth⟩, hbuilts⟩
  let tbl := MonoTables.ofCert cert
  have hstart' : bundle.startFn = some cert.mainId := by
    cases hbs : bundle.startFn with
    | none => simp [hbs] at hstart
    | some id => simp only [hbs] at hstart; exact congrArg some (Nat.eq_of_beq_eq_true hstart)
  have hmain' : tbl.fnOfKey { funId := cert.mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
      some cert.mainName := by
    dsimp only [tbl]
    cases hl : (MonoTables.ofCert cert).fnOfKey
        { funId := cert.mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } with
    | none => simp [hl] at hmain
    | some nm => simp only [hl] at hmain; rw [fnName_eq_of_beq hmain]
  have hstartFn' : mono.functions.get mono.start = some (makeStartFunction cert.mainName) := by
    cases hg : mono.functions.get mono.start with
    | none => simp [hg] at hstartFn
    | some sfn => simp only [hg] at hstartFn; rw [fastEqFunction_eq certEqFuel hstartFn]
  refine {
    prog_wf := checkProgramWfFuel_sound T mono cert.wfFuel hwf
    start_id := hstart'
    main_entry := hmain'
    start_fn := hstartFn'
    traits_eq := fastEqTraitMap_eq htraits
    fns_ok := ?_
    globals_ok := ?_
    vtables_ok := ⟨?_, ?_, ?_⟩
  }
  · intro key fnName hlook
    change (cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 key)).map (·.2.1) = some fnName at hlook
    cases hf : cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 key) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨k, fnm, promSubs⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hkeyEq⟩ := list_find?_some_mem _ _ hf
      have hk : k = key := fastEqMonoKey_eq certEqFuel hkeyEq
      subst hk
      have hall := hfns (k, fnm, promSubs) hmem
      dsimp only [] at hall
      cases hpf : findFun? bundle k.funId with
      | error _ => simp [hpf] at hall
      | ok pf =>
        cases hfn : mono.functions.get fnm with
        | none => simp [hpf, hfn] at hall
        | some fn =>
          simp only [hpf, hfn] at hall
          exact ⟨pf, fn, rfl, rfl,
            checkFunInst_sound T bundle mono tbl cert pf k promSubs fn hall⟩
  · intro gid gName hlook
    change (cert.globals.find? (fun p => p.1 == gid)).map (·.2) = some gName at hlook
    cases hf : cert.globals.find? (fun p => p.1 == gid) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨gId', gnm⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hgidEq⟩ := list_find?_some_mem _ _ hf
      have hgid : gId' = gid := beq_iff_eq.mp hgidEq
      subst hgid
      have hall := hglobs (gId', gnm) hmem
      simp only at hall
      rcases hall with ⟨hgnm, hrest⟩
      have hgnm' := globalName_eq_of_beq hgnm
      cases hg : bundle.globals.find? (·.id == gId') with
      | none => simp [hg] at hrest
      | some g =>
        cases hmg : mono.globals.get gnm with
        | none => simp [hg, hmg] at hrest
        | some mg =>
          simp only [hg, hmg] at hrest
          have hg' : bundle.globals.toList.find? (·.id == gId') = some g := by
            simpa [Array.find?_toList] using hg
          obtain ⟨hgMem, hgId⟩ := list_find?_some_mem _ _ hg'
          exact ⟨g, mg, hgMem, beq_iff_eq.mp hgId, hgnm', rfl,
            checkGlobalInst_sound T bundle tbl g mg hrest⟩
  · intro k vn hlook
    change (cert.vtables.find? (fun p => fastEqVTableMonoKey certEqFuel p.1 k)).map (·.2) = some vn at hlook
    cases hf : cert.vtables.find? (fun p => fastEqVTableMonoKey certEqFuel p.1 k) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨k', vn'⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hkEq⟩ := list_find?_some_mem _ _ hf
      have hk : k' = k := fastEqVTableMonoKey_eq certEqFuel hkEq
      subst hk
      have hall := hvts (k', vn') hmem
      dsimp only [] at hall
      cases hvt : mono.vtables.get vn' with
      | none => simp [hvt] at hall
      | some vt =>
        simp only [hvt] at hall
        exact ⟨vt, rfl,
          checkDeclaredVTableInst_sound T bundle mono tbl cert k'.globalId k'.env vt hall⟩
  · intro implId env vn hlook
    change (cert.synthVTables.find? (fun p => p.1 == implId && fastEqMonoEnv certEqFuel p.2.1 env)).map (·.2.2) =
      some vn at hlook
    cases hf : cert.synthVTables.find? (fun p => p.1 == implId && fastEqMonoEnv certEqFuel p.2.1 env) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨iid', env', vn'⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hpairEq⟩ := list_find?_some_mem _ _ hf
      simp only [Bool.and_eq_true] at hpairEq
      have hiid : iid' = implId := beq_iff_eq.mp hpairEq.1
      have henv : env' = env := fastEqMonoEnv_eq certEqFuel hpairEq.2
      subst hiid; subst henv
      have hall := hsynth (iid', env', vn') hmem
      dsimp only [] at hall
      cases hvt : mono.vtables.get vn' with
      | none => simp [hvt] at hall
      | some vt =>
        simp only [hvt] at hall
        exact ⟨vt, rfl,
          checkSynthesizedVTableInst_sound T bundle mono tbl cert iid' env' vt hall⟩
  · intro tid selfTy pi dRef? vn hlook
    change (cert.builtinVTs.find? (fun p =>
      p.1 == tid && fastEqTy certEqFuel p.2.1 selfTy && p.2.2.1 == pi &&
      fastEqOption (fastEqResolvedTraitRef certEqFuel) p.2.2.2.1 dRef?)).map (·.2.2.2.2) = some vn at hlook
    cases hf : cert.builtinVTs.find? (fun p =>
      p.1 == tid && fastEqTy certEqFuel p.2.1 selfTy && p.2.2.1 == pi &&
      fastEqOption (fastEqResolvedTraitRef certEqFuel) p.2.2.2.1 dRef?) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨tid', selfTy', pi', dRef'?, vn'⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hkeyEq⟩ := list_find?_some_mem _ _ hf
      simp only [Bool.and_eq_true] at hkeyEq
      have htid : tid' = tid := beq_iff_eq.mp hkeyEq.1.1.1
      have hty : selfTy' = selfTy := fastEqTy_eq certEqFuel hkeyEq.1.1.2
      have hpi : pi' = pi := pointeeInfo_eq_of_beq hkeyEq.1.2
      have hdr : dRef'? = dRef? :=
        fastEqOption_eq _ (fun _ _ hx => fastEqResolvedTraitRef_eq certEqFuel hx) hkeyEq.2
      subst htid; subst hty; subst hpi; subst hdr
      have hall := hbuilts (tid', selfTy', pi', dRef'?, vn') hmem
      dsimp only [] at hall
      cases hvt : mono.vtables.get vn' with
      | none => simp [hvt] at hall
      | some vt =>
        simp only [hvt] at hall
        exact ⟨vt, rfl,
          checkBuiltinSizedVTableInst_sound T bundle mono tbl tid' selfTy' pi' dRef'? vt hall⟩

private theorem list_find?_eq_filter_find? {α : Type} (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), xs.find? p = (xs.filter q).find? p
  | [] => rfl
  | x :: xs => by
    cases hp : p x with
    | true =>
      have hq : q x = true := hpq x hp
      simp [List.find?, List.filter, hp, hq]
    | false =>
      cases hq : q x <;>
        simp [List.find?, List.filter, hp, hq, list_find?_eq_filter_find? p q hpq xs]

/-- Per-instantiation `AstFunInst` witness list for all `MonoCert.fns` entries of a single `FunDeclId`. -/
inductive AllCertListAstInst (T : Type) [Target T]
    (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) :
    List (MonoKey × FnName × List (Nat × GlobalName × Ty)) → Prop where
  | nil : AllCertListAstInst T bundle prog tbl pf []
  | cons {k : MonoKey} {fnName : FnName} {ps : List (Nat × GlobalName × Ty)}
      {rest : List (MonoKey × FnName × List (Nat × GlobalName × Ty))}
      {mfn : Function}
      (hget : prog.functions.get fnName = some mfn)
      (hinst : LLBC.AstFunInst T bundle prog tbl pf k.env mfn)
      (hrest : AllCertListAstInst T bundle prog tbl pf rest) :
      AllCertListAstInst T bundle prog tbl pf ((k, fnName, ps) :: rest)

private theorem astFunInst_of_entries {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {pf : PolyFunction} {fid : FunDeclId}
    {entries : List (MonoKey × FnName × List (Nat × GlobalName × Ty))}
    (hall : AllCertListAstInst T bundle prog tbl pf entries) :
    ∀ {env : MonoEnv} {fnName : FnName} {mfn : Function},
      (entries.find? (fun p => fastEqMonoKey certEqFuel p.1 { funId := fid, env })).map (·.2.1) =
        some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.AstFunInst T bundle prog tbl pf env mfn := by
  induction hall with
  | nil =>
    intro env fnName mfn hfind _
    simp at hfind
  | @cons k fnName₀ ps rest mfn₀ hget₀ hinst₀ _ ih =>
    intro env fnName mfn hfind hmfn
    simp only [List.find?] at hfind
    cases hfeq : fastEqMonoKey certEqFuel k { funId := fid, env } with
    | true =>
      rw [hfeq] at hfind
      simp only [Option.map_some, Option.some.injEq] at hfind
      subst hfind
      have hk : k = { funId := fid, env } := fastEqMonoKey_eq certEqFuel hfeq
      have henv : k.env = env := congrArg MonoKey.env hk
      have hmfnEq : mfn₀ = mfn := Option.some.inj (hget₀.symm.trans hmfn)
      rw [← henv, ← hmfnEq]
      exact hinst₀
    | false =>
      rw [hfeq] at hfind
      exact ih hfind hmfn

/-- Discharges universal `(MonoTables.ofCert cert).fnOfKey { funId := fid, env }` `AstFunInst`
    directly from the filtered per-`fid` list of `cert.fns` entries (supports 0, 1, or `N`
    polymorphic instantiations uniformly). -/
theorem astFunInst_of_allCertList {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {cert : MonoCert}
    {pf : PolyFunction} {fid : FunDeclId}
    {entries : List (MonoKey × FnName × List (Nat × GlobalName × Ty))}
    (hfilter : cert.fns.filter (fun p => p.1.funId == fid) = entries)
    (hall : AllCertListAstInst T bundle prog (MonoTables.ofCert cert) pf entries) :
    ∀ env fnName mfn,
      (MonoTables.ofCert cert).fnOfKey { funId := fid, env } = some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.AstFunInst T bundle prog (MonoTables.ofCert cert) pf env mfn := by
  intro env fnName mfn hkey hmfn
  change (cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 { funId := fid, env })).map (·.2.1) =
    some fnName at hkey
  have hfeq :
      cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 { funId := fid, env }) =
      (cert.fns.filter (fun p => p.1.funId == fid)).find?
        (fun p => fastEqMonoKey certEqFuel p.1 { funId := fid, env }) := by
    refine list_find?_eq_filter_find? _ _ ?_ cert.fns
    intro x hx
    have hkx : x.1 = { funId := fid, env } := fastEqMonoKey_eq certEqFuel hx
    rw [hkx]; simp
  rw [hfeq, hfilter] at hkey
  exact astFunInst_of_entries hall hkey hmfn

/-- Inductive list witness packaging `(fd, pf, AstFunLowered, ∀ env, AstFunInst)` for `safeFunIds`. -/
inductive AllSafeFunsLowered (T : Type) [Target T]
    (krate : MiniRust.LLBC.Reg.Crate) (erasedKrate : MiniRust.LLBC.Crate)
    (bundle : PolyBundle) (prog : Program) (tbl : MonoTables) :
    List FunDeclId → Prop where
  | nil : AllSafeFunsLowered T krate erasedKrate bundle prog tbl []
  | cons {fid : FunDeclId} {rest : List FunDeclId}
      {fd : MiniRust.LLBC.Reg.FunDecl} {erasedFd : MiniRust.LLBC.FunDecl}
      {pf : PolyFunction}
      (hfd : krate.funDecls[fid]? = some (some fd))
      (hfdErase : fd.erase = erasedFd)
      (hlow : LLBC.AstFunLowered erasedKrate (Target.ptrSize T).bytesNat bundle erasedFd pf)
      (hinst : ∀ env fnName mfn,
        tbl.fnOfKey { funId := fid, env } = some fnName →
        prog.functions.get fnName = some mfn →
        LLBC.AstFunInst T bundle prog tbl pf env mfn)
      (hrest : AllSafeFunsLowered T krate erasedKrate bundle prog tbl rest) :
      AllSafeFunsLowered T krate erasedKrate bundle prog tbl (fid :: rest)

theorem allSafeFunsLowered_to_forall {T : Type} [Target T]
    {krate : MiniRust.LLBC.Reg.Crate} {erasedKrate : MiniRust.LLBC.Crate}
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {safeFunIds : List FunDeclId}
    (hKrateErase : krate.erase = erasedKrate)
    (hall : AllSafeFunsLowered T krate erasedKrate bundle prog tbl safeFunIds) :
    ∀ fid ∈ safeFunIds, ∃ fd pf,
      krate.funDecls[fid]? = some (some fd) ∧
      LLBC.AstFunLowered krate.erase (Target.ptrSize T).bytesNat bundle fd.erase pf ∧
      ∀ env fnName mfn,
        tbl.fnOfKey { funId := fid, env } = some fnName →
        prog.functions.get fnName = some mfn →
        LLBC.AstFunInst T bundle prog tbl pf env mfn := by
  induction hall with
  | nil =>
    intro fid hmem; cases hmem
  | @cons fid₀ rest fd erasedFd pf hfd hfdErase hlow hinst _ ih =>
    intro fid hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · refine ⟨fd, pf, hfd, ?_, hinst⟩
      rw [hKrateErase, hfdErase]
      exact hlow
    · exact ih fid htl

/-- Decidable boolean check for `LLBC.MainFnAbiOk`. -/
def checkMainFnAbiOkBool (mainFn : Function) : Bool :=
  (mainFn.calling_convention == .Rust) &&
  mainFn.args.isEmpty &&
  match mainFn.locals.get mainFn.ret with
  | some retTy =>
    match checkAbiCompatibility MiniRust.unitTy retTy with
    | .ret b => b
    | .vis _ _ => false
  | none => false

theorem checkMainFnAbiOkBool_sound {mainFn : Function}
    (h : checkMainFnAbiOkBool mainFn = true) :
    LLBC.MainFnAbiOk mainFn := by
  unfold checkMainFnAbiOkBool at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨hcc, hargs⟩, hret⟩
  have hcc' : mainFn.calling_convention = .Rust := callingConvention_eq_of_beq hcc
  cases hg : mainFn.locals.get mainFn.ret with
  | none => simp [hg] at hret
  | some rty =>
    simp only [hg] at hret
    refine ⟨hcc', hargs, rty, hg, ?_⟩
    cases hc : checkAbiCompatibility MiniRust.unitTy rty with
    | vis _ _ => rw [hc] at hret; cases hret
    | ret b =>
      rw [hc] at hret
      cases b with
      | true => rfl
      | false => cases hret

/-- Entry-point `main` lowering and monomorphization bundle (present when `krate.entryPoint? = some _`). -/
structure AeneasImportedMainCerts (T : Type) [Target T]
    (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) where
  mainFunId  : FunDeclId
  mainName   : FnName
  mainFn     : Function
  monoInst?  : Option (PLift (MonoInstWith T bundle prog tbl mainFunId mainName)) := none
  hEntry     : krate.entryPoint? = some mainFunId
  hMainKey   : tbl.fnOfKey
                 { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
               some mainName
  hStartWrap : prog.functions.get prog.start = some (makeStartFunction mainName)
  hMainFn    : prog.functions.get mainName = some mainFn
  mainAbiOk  : LLBC.MainFnAbiOk mainFn

/-- Crate-level certificate bundle emitted by `#aeneas_import` for both executable crates
    (`main? = some _`) and library crates (`main? = none`). -/
structure AeneasImportedCrateCerts (T : Type) [Target T]
    (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle) (prog : Program)
    (safeFunIds : List FunDeclId) where
  initOk         : prog.InitOk T = true
  oracleValid    : OracleValid T prog bundle
  polyTysWf      : BundlePolyTysWf T prog bundle
  oracleExact    : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId
  noCycleStubs   : OracleNoCycleStubs bundle
  tbl            : MonoTables
  main?          : Option (AeneasImportedMainCerts T krate bundle prog tbl) := none
  safeFunLowered : ∀ fid ∈ safeFunIds, ∃ fd pf,
    krate.funDecls[fid]? = some (some fd) ∧
    LLBC.AstFunLowered krate.erase (Target.ptrSize T).bytesNat bundle fd.erase pf ∧
    ∀ env fnName mfn,
      tbl.fnOfKey { funId := fid, env } = some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.AstFunInst T bundle prog tbl pf env mfn

/-- Construct `LLBC.ProgCtx T` directly from an `AeneasImportedCrateCerts` witness. -/
def AeneasImportedCrateCerts.mkProgCtx {T : Type} [Target T]
    {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle} {prog : Program}
    {safeFunIds : List FunDeclId}
    (c : AeneasImportedCrateCerts T krate bundle prog safeFunIds)
    (env : GlobalEnv (BasicMem T)) (hprog : env.prog = prog) :
    LLBC.ProgCtx T :=
  LLBC.mkProgCtx bundle prog env hprog c.oracleValid c.polyTysWf c.oracleExact c.noCycleStubs

end KernelCertCombinators

/-! ## Section 2: Automatic Reachable-Slice Pruner for Large `--extract-opaque-bodies` Crates -/

section ReachableCratePruner

private def trimTrailingNones {α : Type} (arr : Array (Option α)) : Array (Option α) := Id.run do
  let mut hi := arr.size
  while hi > 0 do
    match arr[hi - 1]? with
    | some none => hi := hi - 1
    | _ => break
  return arr.extract 0 hi

private partial def collectRegTyAdts (acc : Std.HashSet Nat) :
    MiniRust.LLBC.Reg.Ty → Std.HashSet Nat
  | .Adt r =>
    let acc := acc.insert r.id
    r.generics.types.foldl collectRegTyAdts acc
  | .Array elem _ | .Slice elem | .Ref elem _ _ | .RawPtr elem _
  | .Pattern elem _ | .PtrMetadata elem =>
    collectRegTyAdts acc elem
  | .FnPtr _ recv? _ inputs out? _ _ =>
    let acc := match recv? with | some r => collectRegTyAdts acc r | none => acc
    let acc := inputs.foldl collectRegTyAdts acc
    match out? with | some o => collectRegTyAdts acc o | none => acc
  | .FnDef fnPtr =>
    fnPtr.generics.types.foldl collectRegTyAdts acc
  | .DynTrait _ assocs _ assocTrs =>
    let acc := assocs.foldl (fun a (_, _, _, t?) =>
      match t? with | some t => collectRegTyAdts a t | none => a) acc
    assocTrs.foldl (fun a opt =>
      match opt with | some (ts, _) => ts.foldl collectRegTyAdts a | none => a) acc
  | .TraitType tr _ ga =>
    let acc := tr.traitGenerics.types.foldl collectRegTyAdts acc
    ga.types.foldl collectRegTyAdts acc
  | _ => acc

mutual
  private partial def collectRegPlaceRefs (adts : Std.HashSet Nat) (globs : Std.HashSet Nat)
      (p : MiniRust.LLBC.Reg.Place) : Std.HashSet Nat × Std.HashSet Nat :=
    let adts := collectRegTyAdts adts p.ty
    match p.kind with
    | .Local _ => (adts, globs)
    | .Global gid ga => (ga.types.foldl collectRegTyAdts adts, globs.insert gid)
    | .Projection base elem =>
      let (adts, globs) := collectRegPlaceRefs adts globs base
      match elem with
      | .Index op _ | .Offset op _ => collectRegOperandRefs adts globs op
      | .Subslice fromOp toOp _ =>
        let (adts, globs) := collectRegOperandRefs adts globs fromOp
        collectRegOperandRefs adts globs toOp
      | _ => (adts, globs)

  private partial def collectRegConstRefs (adts : Std.HashSet Nat) (globs : Std.HashSet Nat)
      (funs : Std.HashSet Nat) (c : MiniRust.LLBC.Reg.ConstExpr) :
      Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat :=
    let adts := collectRegTyAdts adts c.ty
    match c.kind with
    | .Global gid ga | .RefGlobal gid ga =>
      (ga.types.foldl collectRegTyAdts adts, globs.insert gid, funs)
    | .FnPtr fp | .FnDef fp =>
      let funs := match fp.kind with | .Fun fid => funs.insert fid | _ => funs
      (fp.generics.types.foldl collectRegTyAdts adts, globs, funs)
    | .SizeOf ty | .AlignOf ty | .TypeId ty => (collectRegTyAdts adts ty, globs, funs)
    | .OffsetOf tr _ _ | .Discriminant tr _ =>
      (tr.generics.types.foldl collectRegTyAdts (adts.insert tr.id), globs, funs)
    | .Adt _ fields =>
      fields.foldl (fun (a, g, f) ce => collectRegConstRefs a g f ce) (adts, globs, funs)
    | .Repeat v cnt =>
      let (a, g, f) := collectRegConstRefs adts globs funs v
      collectRegConstRefs a g f cnt
    | .Call fp args =>
      let funs := match fp.kind with | .Fun fid => funs.insert fid | _ => funs
      let adts := fp.generics.types.foldl collectRegTyAdts adts
      args.foldl (fun (a, g, f) ce => collectRegConstRefs a g f ce) (adts, globs, funs)
    | .Cast inner => collectRegConstRefs adts globs funs inner
    | _ => (adts, globs, funs)

  private partial def collectRegOperandRefs (adts : Std.HashSet Nat) (globs : Std.HashSet Nat) :
      MiniRust.LLBC.Reg.Operand → Std.HashSet Nat × Std.HashSet Nat
    | .Copy p | .Move p => collectRegPlaceRefs adts globs p
    | .Const c =>
      let (a, g, _) := collectRegConstRefs adts globs {} c
      (a, g)
end

private partial def collectRegStmtRefs
    (adts : Std.HashSet Nat) (globs : Std.HashSet Nat) (funs : Std.HashSet Nat) :
    MiniRust.LLBC.Reg.Statement → Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat
  | .Assign dst rv =>
    let (adts, globs) := collectRegPlaceRefs adts globs dst
    match rv with
    | .Use op _ | .UnaryOp _ op =>
      let (adts, globs) := collectRegOperandRefs adts globs op
      (adts, globs, funs)
    | .Repeat op elemTy _ | .ShallowInitBox op elemTy =>
      let (adts, globs) := collectRegOperandRefs (collectRegTyAdts adts elemTy) globs op
      (adts, globs, funs)
    | .Ref p _ | .RawPtr p _ | .Discriminant p =>
      let (adts, globs) := collectRegPlaceRefs adts globs p
      (adts, globs, funs)
    | .Len p ty _ =>
      let (adts, globs) := collectRegPlaceRefs (collectRegTyAdts adts ty) globs p
      (adts, globs, funs)
    | .BinaryOp _ l r =>
      let (adts, globs) := collectRegOperandRefs adts globs l
      let (adts, globs) := collectRegOperandRefs adts globs r
      (adts, globs, funs)
    | .NullaryOp _ ty => (collectRegTyAdts adts ty, globs, funs)
    | .Aggregate kind ops =>
      let adts := match kind with
        | .Adt r _ _ => r.generics.types.foldl collectRegTyAdts (adts.insert r.id)
        | .Array ty _ => collectRegTyAdts adts ty
        | .RawPtr ty _ => collectRegTyAdts adts ty
      let (adts, globs) := ops.foldl (fun (a, g) op => collectRegOperandRefs a g op) (adts, globs)
      (adts, globs, funs)
    | .Unsupported _ => (adts, globs, funs)
  | .SetDiscriminant p _ | .PlaceMention p =>
    let (adts, globs) := collectRegPlaceRefs adts globs p
    (adts, globs, funs)
  | .Drop p fp _ uw =>
    let (adts, globs) := collectRegPlaceRefs adts globs p
    let funs := match fp.kind with | .Fun fid => funs.insert fid | _ => funs
    let adts := fp.generics.types.foldl collectRegTyAdts adts
    uw.statements.foldl (fun (a, g, f) s => collectRegStmtRefs a g f s) (adts, globs, funs)
  | .Assert d uw =>
    let (adts, globs) := collectRegOperandRefs adts globs d.cond
    uw.statements.foldl (fun (a, g, f) s => collectRegStmtRefs a g f s) (adts, globs, funs)
  | .Call call dst uw =>
    let (adts, globs) := collectRegPlaceRefs adts globs dst
    let (adts, globs) := call.args.foldl (fun (a, g) op => collectRegOperandRefs a g op) (adts, globs)
    let (adts, globs, funs) := match call.func with
      | .Regular fp =>
        let f := match fp.kind with | .Fun fid => funs.insert fid | _ => funs
        (fp.generics.types.foldl collectRegTyAdts adts, globs, f)
      | .Move p =>
        let (a, g) := collectRegPlaceRefs adts globs p
        (a, g, funs)
      | .Const c => collectRegConstRefs adts globs funs c
    uw.statements.foldl (fun (a, g, f) s => collectRegStmtRefs a g f s) (adts, globs, funs)
  | .Panic call uw =>
    let (adts, globs) := call.args.foldl (fun (a, g) op => collectRegOperandRefs a g op) (adts, globs)
    let (adts, globs, funs) := match call.func with
      | .Regular fp =>
        let f := match fp.kind with | .Fun fid => funs.insert fid | _ => funs
        (fp.generics.types.foldl collectRegTyAdts adts, globs, f)
      | .Move p =>
        let (a, g) := collectRegPlaceRefs adts globs p
        (a, g, funs)
      | .Const c => collectRegConstRefs adts globs funs c
    uw.statements.foldl (fun (a, g, f) s => collectRegStmtRefs a g f s) (adts, globs, funs)
  | .Switch d brs =>
    let (adts, globs) := collectRegOperandRefs adts globs d.scrutinee
    brs.foldl (fun (a, g, f) b => b.statements.foldl (fun (a2, g2, f2) s => collectRegStmtRefs a2 g2 f2 s) (a, g, f))
      (adts, globs, funs)
  | .Loop body =>
    body.statements.foldl (fun (a, g, f) s => collectRegStmtRefs a g f s) (adts, globs, funs)
  | _ => (adts, globs, funs)

private partial def collectNominalKeyAdts (acc : Std.HashSet Nat) :
    NominalTyKey → Std.HashSet Nat
  | .adt d ts _ => ts.foldl collectNominalKeyAdts (acc.insert d)
  | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
  | .pattern p _ | .ptrMetadata p => collectNominalKeyAdts acc p
  | .box p a? =>
    let acc := collectNominalKeyAdts acc p
    match a? with | some a => collectNominalKeyAdts acc a | none => acc
  | .fnPtr _ ins out? _ =>
    let acc := ins.foldl collectNominalKeyAdts acc
    match out? with | some o => collectNominalKeyAdts acc o | none => acc
  | .fnDef k =>
    match k with
    | .fun _ ts _ | .builtin _ ts _ => ts.foldl collectNominalKeyAdts acc
    | .trait _ _ s? ts _ =>
      let acc := ts.foldl collectNominalKeyAdts acc
      match s? with | some s => collectNominalKeyAdts acc s | none => acc
    | .generic => acc
  | .dynTrait _ _ _ _ _ _ assocs assocTrs =>
    let acc := assocs.foldl (fun a (_, _, _, k?) =>
      match k? with | some k => collectNominalKeyAdts a k | none => a) acc
    assocTrs.foldl (fun a opt =>
      match opt with | some (ts, _) => ts.foldl collectNominalKeyAdts a | none => a) acc
  | _ => acc

private partial def collectResolvedTraitRefIds
    (adts : Std.HashSet Nat) (impls : Std.HashSet Nat) :
    ResolvedTraitRef → Std.HashSet Nat × Std.HashSet Nat
  | .Impl iid tys _ trs =>
    let adts := tys.foldl (fun a r => collectNominalKeyAdts a r.nominalKey) adts
    trs.foldl (fun (a, im) tr => collectResolvedTraitRefIds a im tr) (adts, impls.insert iid)
  | .Builtin _ assocs _ =>
    (assocs.foldl (fun a (_, r) => collectNominalKeyAdts a r.nominalKey) adts, impls)
  | .Dyn _ tys _ _ _ _ _ _ =>
    (tys.foldl (fun a r => collectNominalKeyAdts a r.nominalKey) adts, impls)
  | _ => (adts, impls)

private def collectMonoEnvIds (adts : Std.HashSet Nat) (impls : Std.HashSet Nat)
    (env : MonoEnv) : Std.HashSet Nat × Std.HashSet Nat :=
  let adts := env.tyArgs.foldl (fun a r => collectNominalKeyAdts a r.nominalKey) adts
  let (adts, impls) := env.traitArgs.foldl (fun (a, im) tr => collectResolvedTraitRefIds a im tr) (adts, impls)
  match env.selfTraitRef? with
  | some tr => collectResolvedTraitRefIds adts impls tr
  | none => (adts, impls)

private def singleOracleEntryValid (prog : Program) (bundle : PolyBundle) (e : OracleEntry) : Bool :=
  !e.isCycleStub && !e.isCycleScratch &&
  (match buildEntrySpec? X86_64 bundle e with
   | .ok (spec, r) => checkAdtHasReprFuel X86_64 prog spec r bundle.cEnumMinBytes 128
   | .error _ => false) &&
  (match findAdt? bundle e.declId with
   | .error _ => true
   | .ok adt =>
     (e.typeArgKeys.length == adt.numTypeVars) &&
     (e.constArgs.length == adt.numConstVars) &&
     if e.pointeeOnly then true
     else match buildEntryEnv? X86_64 bundle e with
       | .error _ => true
       | .ok entryEnv =>
         checkMonoEnvWfBool X86_64 prog entryEnv &&
         entryEnv.tyArgs.all (fun x => !x.isCycleStub))

mutual
  private partial def collectPolyPlaceIds
      (ptys : Array Nat) (adts : Std.HashSet Nat) (globs : Std.HashSet Nat) :
      PolyPlaceExpr → Array Nat × Std.HashSet Nat × Std.HashSet Nat
    | .Local _ => (ptys, adts, globs)
    | .Global gid ts cs =>
      let ptys := ts.foldl Array.push ptys
      let (ptys, adts, globs, _) :=
        cs.foldl (fun (p, a, g, f) c => collectPolyConstIds p a g f c) (ptys, adts, globs, {})
      (ptys, adts, globs.insert gid)
    | .Deref op ty =>
      let (ptys, adts, globs, _) := collectPolyValIds (ptys.push ty) adts globs {} op
      (ptys, adts, globs)
    | .Field r _ => collectPolyPlaceIds ptys adts globs r
    | .Index r idx =>
      let (ptys, adts, globs) := collectPolyPlaceIds ptys adts globs r
      let (ptys, adts, globs, _) := collectPolyValIds ptys adts globs {} idx
      (ptys, adts, globs)
    | .Downcast r aid _ => collectPolyPlaceIds ptys (adts.insert aid) globs r

  private partial def collectPolyConstIds (ptys : Array Nat) (adts : Std.HashSet Nat)
      (globs : Std.HashSet Nat) (funs : Std.HashSet Nat) :
      PolyConst → Array Nat × Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat
    | .SizeOf t | .AlignOf t | .TypeId t => (ptys.push t, adts, globs, funs)
    | .OffsetOf t _ _ => (ptys.push t, adts, globs, funs)
    | .FnPtr fid ts cs _ =>
      let ptys := ts.foldl Array.push ptys
      cs.foldl (fun (p, a, g, f) c => collectPolyConstIds p a g f c) (ptys, adts, globs, funs.insert fid)
    | .TraitFnPtr _ _ ts cs _ st? =>
      let ptys := ts.foldl Array.push ptys
      let ptys := match st? with | some s => ptys.push s | none => ptys
      cs.foldl (fun (p, a, g, f) c => collectPolyConstIds p a g f c) (ptys, adts, globs, funs)
    | .GlobalRef gid ts cs =>
      let ptys := ts.foldl Array.push ptys
      cs.foldl (fun (p, a, g, f) c => collectPolyConstIds p a g f c) (ptys, adts, globs.insert gid, funs)
    | .VTablePtr vgid _ ts cs _ =>
      let ptys := ts.foldl Array.push ptys
      cs.foldl (fun (p, a, g, f) c => collectPolyConstIds p a g f c) (ptys, adts, globs.insert vgid, funs)
    | _ => (ptys, adts, globs, funs)

  private partial def collectPolyValIds (ptys : Array Nat) (adts : Std.HashSet Nat)
      (globs : Std.HashSet Nat) (funs : Std.HashSet Nat) :
      PolyValueExpr → Array Nat × Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat
    | .Constant c ty => collectPolyConstIds (ptys.push ty) adts globs funs c
    | .Tuple es ty =>
      es.foldl (fun (p, a, g, f) e => collectPolyValIds p a g f e) (ptys.push ty, adts, globs, funs)
    | .Repeat v cnt ty =>
      let (ptys, adts, globs, funs) := collectPolyConstIds (ptys.push ty) adts globs funs cnt
      collectPolyValIds ptys adts globs funs v
    | .Union _ e uty => collectPolyValIds (ptys.push uty) adts globs funs e
    | .Variant aid _ d ety => collectPolyValIds (ptys.push ety) (adts.insert aid) globs funs d
    | .GetDiscriminant p pty? =>
      let ptys := match pty? with | some t => ptys.push t | none => ptys
      let (ptys, adts, globs) := collectPolyPlaceIds ptys adts globs p
      (ptys, adts, globs, funs)
    | .Load p =>
      let (ptys, adts, globs) := collectPolyPlaceIds ptys adts globs p
      (ptys, adts, globs, funs)
    | .AddrOf p pty =>
      let (ptys, adts, globs) := collectPolyPlaceIds (ptys.push pty) adts globs p
      (ptys, adts, globs, funs)
    | .UnOp op e =>
      let ptys := match op with
        | .Cast (.Transmute t) => ptys.push t
        | .Cast (.RawPtrCast s t) => (ptys.push s).push t
        | .GetUserMetadata t | .ComputeSize t | .ComputeAlign t => ptys.push t
        | _ => ptys
      collectPolyValIds ptys adts globs funs e
    | .BinOp op l r =>
      let ptys := match op with
        | .ConstructWidePointer t _ => ptys.push t
        | _ => ptys
      let (ptys, adts, globs, funs) := collectPolyValIds ptys adts globs funs l
      collectPolyValIds ptys adts globs funs r
    | .SizeOf ty | .AlignOf ty => (ptys.push ty, adts, globs, funs)
end

private def collectPolyFunRefs (pf : PolyFunction) :
    Array Nat × Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat := Id.run do
  let mut ptys : Array Nat := #[]
  let mut adts : Std.HashSet Nat := {}
  let mut globs : Std.HashSet Nat := {}
  let mut funs : Std.HashSet Nat := {}
  for (_, pty) in pf.locals do
    ptys := ptys.push pty
  for (_, pty) in pf.promotedLocals do
    ptys := ptys.push pty
  for (_, bb) in pf.blocks do
    for st in bb.statements do
      match st with
      | .Assign dst src =>
        let (p1, a1, g1) := collectPolyPlaceIds ptys adts globs dst
        let (p2, a2, g2, f2) := collectPolyValIds p1 a1 g1 funs src
        ptys := p2; adts := a2; globs := g2; funs := f2
      | .PlaceMention pl | .Validate pl _ | .Deinit pl =>
        let (p1, a1, g1) := collectPolyPlaceIds ptys adts globs pl
        ptys := p1; adts := a1; globs := g1
      | .SetDiscriminant pl aid _ =>
        let (p1, a1, g1) := collectPolyPlaceIds ptys (adts.insert aid) globs pl
        ptys := p1; adts := a1; globs := g1
      | .StorageLive _ | .StorageDead _ => pure ()
    let collectCallee (c : PolyCallee) (p0 : Array Nat) (f0 : Std.HashSet Nat) :
        Array Nat × Std.HashSet Nat :=
      match c with
      | .Fun fr => (fr.typeArgs.foldl Array.push p0, f0.insert fr.funId)
      | .Trait _ _ ts _ _ st? =>
        let p1 := ts.foldl Array.push p0
        (match st? with | some s => p1.push s | none => p1, f0)
      | _ => (p0, f0)
    match bb.terminator with
    | .Switch v _ _ | .StartUnwind v _ =>
      let (p1, a1, g1, f1) := collectPolyValIds ptys adts globs funs v
      ptys := p1; adts := a1; globs := g1; funs := f1
    | .Intrinsic _ args ret _ =>
      let (p1, a1, g1) := collectPolyPlaceIds ptys adts globs ret
      let (p2, a2, g2, f2) := args.foldl (fun (p, a, g, f) v => collectPolyValIds p a g f v) (p1, a1, g1, funs)
      ptys := p2; adts := a2; globs := g2; funs := f2
    | .Call cal _ args ret _ _ =>
      let (p0, f0) := collectCallee cal ptys funs
      let (p1, a1, g1) := collectPolyPlaceIds p0 adts globs ret
      let (p2, a2, g2, f2) := args.foldl (fun (p, a, g, f) (arg : PolyArgumentExpr) =>
        match arg with
        | .ByValue v => collectPolyValIds p a g f v
        | .InPlace pl =>
          let (pp, aa, gg) := collectPolyPlaceIds p a g pl
          (pp, aa, gg, f)) (p1, a1, g1, f0)
      ptys := p2; adts := a2; globs := g2; funs := f2
    | .CallIndirect fv _ args ret _ _ =>
      let (p0, a0, g0, f0) := collectPolyValIds ptys adts globs funs fv
      let (p1, a1, g1) := collectPolyPlaceIds p0 a0 g0 ret
      let (p2, a2, g2, f2) := args.foldl (fun (p, a, g, f) (arg : PolyArgumentExpr) =>
        match arg with
        | .ByValue v => collectPolyValIds p a g f v
        | .InPlace pl =>
          let (pp, aa, gg) := collectPolyPlaceIds p a g pl
          (pp, aa, gg, f)) (p1, a1, g1, f0)
      ptys := p2; adts := a2; globs := g2; funs := f2
    | .Drop pl pty cal _ _ _ _ _ =>
      let (p0, f0) := collectCallee cal (ptys.push pty) funs
      let (p1, a1, g1) := collectPolyPlaceIds p0 adts globs pl
      ptys := p1; adts := a1; globs := g1; funs := f0
    | _ => pure ()
  return (ptys, adts, globs, funs)

private def isImportPrintDecl (fd : MiniRust.LLBC.Reg.FunDecl) : Bool :=
  fd.body.isNone &&
  Bool.or (fd.itemMeta.shortName == "minirust_print")
    (fd.itemMeta.name.endsWith "::minirust_print")

/-- Computes a compact reachable `(vRegCrate, vErasedCrate, vBundle)` slice for large
    `--extract-opaque-bodies` crates while preserving 100% of lowering, monomorphization,
    and shallow-compilation invariants. -/
private def buildReachableCrateAndBundle
    (rawRegCrate : MiniRust.LLBC.Reg.Crate)
    (rawBundle : PolyBundle) (monoProg : Program) (monoCert : MonoCert)
    (safeFunIds : List FunDeclId) (opaqueAdts : List TypeDeclId) (doPrune : Bool) :
    MiniRust.LLBC.Reg.Crate × MiniRust.LLBC.Crate × PolyBundle := Id.run do
  let rawAllValid :=
    checkBundleOracleFuel X86_64 monoProg rawBundle 128 &&
    checkBundlePolyTysWfBool X86_64 monoProg rawBundle &&
    checkOracleDeclExactBool X86_64 monoProg rawBundle &&
    rawBundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch)
  if Bool.or (!doPrune) (rawRegCrate.funDecls.size <= 64 && rawAllValid) then
    return (rawRegCrate, rawRegCrate.erase, rawBundle)

  let printFids : List FunDeclId :=
    rawRegCrate.funDecls.toList.filterMap fun fd? =>
      fd?.bind fun fd => if isImportPrintDecl fd then some fd.id else none

  -- 1. Seed kept function IDs (full-body vs signature-only) & MonoCert IDs:
  let mut bodyFids : Std.HashSet Nat := {}
  for fid in safeFunIds do bodyFids := bodyFids.insert fid
  for fid in printFids do bodyFids := bodyFids.insert fid
  if let some ep := rawRegCrate.entryPoint? then bodyFids := bodyFids.insert ep
  if let some sf := rawBundle.startFn then bodyFids := bodyFids.insert sf
  for fd? in rawRegCrate.funDecls do
    if let some fd := fd? then
      if fd.itemMeta.isLocal then bodyFids := bodyFids.insert fd.id

  let mut monoFids : Std.HashSet Nat := bodyFids
  for (k, _, _) in monoCert.fns do monoFids := monoFids.insert k.funId

  let mut adtSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert 0
  for tid in opaqueAdts do adtSet := adtSet.insert tid
  for td? in rawRegCrate.typeDecls do
    if let some td := td? then
      if Bool.or td.itemMeta.isLocal td.itemMeta.isBuiltinTuple then
        adtSet := adtSet.insert td.id

  let mut globSet : Std.HashSet Nat := {}
  for (gid, _) in monoCert.globals do globSet := globSet.insert gid
  for (vk, _) in monoCert.vtables do globSet := globSet.insert vk.globalId
  let mut implSet : Std.HashSet Nat := {}
  for (iid, env, _) in monoCert.synthVTables do
    implSet := implSet.insert iid
    let (a1, im1) := collectMonoEnvIds adtSet implSet env
    adtSet := a1; implSet := im1
  for (k, _, _) in monoCert.fns do
    let (a1, im1) := collectMonoEnvIds adtSet implSet k.env
    adtSet := a1; implSet := im1
  for (vk, _) in monoCert.vtables do
    let (a1, im1) := collectMonoEnvIds adtSet implSet vk.env
    adtSet := a1; implSet := im1

  -- 2. Collect callees, ADTs, and globals from kept `Reg.FunDecl`s:
  let mut sigFids : Std.HashSet Nat := monoFids
  for fid in monoFids.toArray do
    if let some (some fd) := rawRegCrate.funDecls[fid]? then
      for t in fd.signature.inputs do adtSet := collectRegTyAdts adtSet t
      adtSet := collectRegTyAdts adtSet fd.signature.output
      if bodyFids.contains fid then
        if let some sb := fd.body then
          for ld in sb.locals do adtSet := collectRegTyAdts adtSet ld.ty
          for st in sb.body.statements do
            let (a1, g1, f1) := collectRegStmtRefs adtSet globSet sigFids st
            adtSet := a1; globSet := g1; sigFids := f1

  for fid in sigFids.toArray do
    if let some (some fd) := rawRegCrate.funDecls[fid]? then
      for t in fd.signature.inputs do adtSet := collectRegTyAdts adtSet t
      adtSet := collectRegTyAdts adtSet fd.signature.output

  -- 3. Collect PolyFunction references for all `monoFids`:
  let mut seedPtys : Array Nat := #[]
  let mut bundleFids : Std.HashSet Nat := sigFids
  for pf in rawBundle.functions do
    if monoFids.contains pf.id then
      let (p1, a1, g1, f1) := collectPolyFunRefs pf
      seedPtys := seedPtys ++ p1
      adtSet := adtSet.insertMany a1.toArray
      globSet := globSet.insertMany g1.toArray
      bundleFids := bundleFids.insertMany f1.toArray

  -- 4. Close `adtSet` transitively over `Reg.Crate.typeDecls` & `PolyBundle.adts`:
  let mut adtWork : Array Nat := adtSet.toArray
  while !adtWork.isEmpty do
    let tid := adtWork.back!
    adtWork := adtWork.pop
    if let some (some td) := rawRegCrate.typeDecls[tid]? then
      let mut sub : Std.HashSet Nat := {}
      match td.kind with
      | .Struct fs | .Union fs =>
        for f in fs do sub := collectRegTyAdts sub f.ty
      | .Enum vs =>
        for v in vs do
          for f in v.fields do sub := collectRegTyAdts sub f.ty
      | .Alias t => sub := collectRegTyAdts sub t
      | .Opaque | .Error _ => pure ()
      for s in sub.toArray do
        if !adtSet.contains s then
          adtSet := adtSet.insert s
          adtWork := adtWork.push s
    if let some padt := rawBundle.adts.find? (·.id == tid) then
      match padt.kind with
      | .Struct fs | .Union fs => seedPtys := seedPtys ++ fs.toArray
      | .Enum vs =>
        for (_, _, fs) in vs do seedPtys := seedPtys ++ fs.toArray
      | .Alias p => seedPtys := seedPtys.push p
      | .Opaque => pure ()

  -- 5. Filter `oracle.entries` to valid entries for `adtSet`:
  let keptOracleEntries := rawBundle.oracle.entries.filter fun e =>
    adtSet.contains e.declId && singleOracleEntryValid monoProg rawBundle e
  for e in keptOracleEntries do
    for k in e.typeArgKeys do
      for s in (collectNominalKeyAdts {} k).toArray do
        adtSet := adtSet.insert s

  -- Re-run one final ADT closure pass if `typeArgKeys` added any ADTs:
  let keptOracleEntries2 := rawBundle.oracle.entries.filter fun e =>
    adtSet.contains e.declId && singleOracleEntryValid monoProg rawBundle e

  for g in rawBundle.globals do
    if globSet.contains g.id then
      seedPtys := seedPtys.push g.ty
      seedPtys := seedPtys ++ g.initTypeArgs.toArray
      if let some initId := g.initFun? then bundleFids := bundleFids.insert initId

  for vt in rawBundle.vtables do
    seedPtys := seedPtys.push vt.selfTy
    for (_, mf) in vt.methods do
      bundleFids := bundleFids.insert mf.funId
      seedPtys := seedPtys ++ mf.typeArgs.toArray

  for timpl in rawBundle.traitImpls do
    if Bool.or (implSet.contains timpl.id) (timpl.id < 64) then
      implSet := implSet.insert timpl.id
      seedPtys := seedPtys ++ timpl.implTypeArgs.toArray
      for (_, mf) in timpl.methods do
        bundleFids := bundleFids.insert mf.funId
        seedPtys := seedPtys ++ mf.typeArgs.toArray

  -- 6. Build pruned `vRegCrate`:
  let prunedFunDecls := trimTrailingNones <| rawRegCrate.funDecls.mapIdx fun idx fd? =>
    match fd? with
    | none => none
    | some fd =>
      if Bool.or (bodyFids.contains idx) (bodyFids.contains fd.id) then some fd
      else if Bool.or (bundleFids.contains idx) (bundleFids.contains fd.id) then
        some { fd with body := none }
      else none
  let prunedTypeDecls := trimTrailingNones <| rawRegCrate.typeDecls.mapIdx fun idx td? =>
    match td? with
    | none => none
    | some td => if Bool.or (adtSet.contains idx) (adtSet.contains td.id) then some td else none
  let prunedGlobalDecls := trimTrailingNones <| rawRegCrate.globalDecls.mapIdx fun idx gd? =>
    match gd? with
    | none => none
    | some gd => if Bool.or (globSet.contains idx) (globSet.contains gd.id) then some gd else none
  let prunedTraitDecls :=
    if rawRegCrate.traitDecls.size <= 64 then rawRegCrate.traitDecls
    else trimTrailingNones (rawRegCrate.traitDecls.extract 0 64)
  let prunedTraitImpls := trimTrailingNones <| rawRegCrate.traitImpls.mapIdx fun idx ti? =>
    match ti? with
    | none => none
    | some ti =>
      if Bool.or (Bool.or (implSet.contains idx) (implSet.contains ti.id)) (idx < 32) then some ti
      else none

  let vRegCrate : MiniRust.LLBC.Reg.Crate :=
    { rawRegCrate with
      typeDecls := prunedTypeDecls
      funDecls := prunedFunDecls
      globalDecls := prunedGlobalDecls
      traitDecls := prunedTraitDecls
      traitImpls := prunedTraitImpls }
  let vErasedCrate := vRegCrate.erase

  -- 7. Compute transitive `PolyTyId` / `TraitRefId` bound for `vBundle`:
  let mut maxPty : Nat := 0
  let mut maxTr : Nat := 0
  let mut ptySeen : Std.HashSet Nat := {}
  let mut trSeen : Std.HashSet Nat := {}
  let mut ptyWork : Array Nat := seedPtys
  let mut trWork : Array Nat := #[]
  for e in keptOracleEntries2 do
    trWork := trWork ++ e.traitRefs.toArray

  while Bool.or (!ptyWork.isEmpty) (!trWork.isEmpty) do
    while !ptyWork.isEmpty do
      let pid := ptyWork.back!
      ptyWork := ptyWork.pop
      if hpid : pid < rawBundle.polyTypes.size then
        if !ptySeen.contains pid then
          ptySeen := ptySeen.insert pid
          if pid > maxPty then maxPty := pid
          let pdef : PolyTyDef := rawBundle.polyTypes[pid]
          match pdef with
          | PolyTyDef.Ref _ inner | PolyTyDef.RawPtr _ inner | PolyTyDef.Slice inner
          | PolyTyDef.Pattern inner _ | PolyTyDef.PtrMetadata inner | PolyTyDef.DynMetadata inner =>
            ptyWork := ptyWork.push inner
          | PolyTyDef.Box inner alloc? =>
            ptyWork := ptyWork.push inner
            if let some a := alloc? then ptyWork := ptyWork.push a
          | PolyTyDef.Array inner c =>
            ptyWork := ptyWork.push inner
            let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
            ptyWork := ptyWork ++ p1
          | PolyTyDef.Adt d ts cs trs =>
            adtSet := adtSet.insert d
            ptyWork := ptyWork ++ ts.toArray
            trWork := trWork ++ trs.toArray
            for c in cs do
              let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
              ptyWork := ptyWork ++ p1
          | PolyTyDef.TraitType trId _ ts cs trs =>
            trWork := (trWork.push trId) ++ trs.toArray
            ptyWork := ptyWork ++ ts.toArray
            for c in cs do
              let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
              ptyWork := ptyWork ++ p1
          | PolyTyDef.FnPtr _ ins out? _ =>
            ptyWork := ptyWork ++ ins.toArray
            if let some out := out? then ptyWork := ptyWork.push out
          | PolyTyDef.FnDef (some (.Fun fr)) =>
            ptyWork := ptyWork ++ fr.typeArgs.toArray
            trWork := trWork ++ fr.traitRefs.toArray
          | PolyTyDef.FnDef (some (.Trait trId _ ts _ trs st?)) =>
            trWork := (trWork.push trId) ++ trs.toArray
            ptyWork := ptyWork ++ ts.toArray
            if let some s := st? then ptyWork := ptyWork.push s
          | PolyTyDef.FnDef (some (.TraitConstInit trId _)) =>
            trWork := trWork.push trId
          | PolyTyDef.DynTrait _ assocs _ _ assocTrs _ _ _ =>
            for (_, _, _, t?) in assocs do
              if let some t := t? then ptyWork := ptyWork.push t
            for opt in assocTrs do
              if let some (ts, cs) := opt then
                ptyWork := ptyWork ++ ts.toArray
                for c in cs do
                  let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
                  ptyWork := ptyWork ++ p1
          | _ => pure ()
    while !trWork.isEmpty do
      let trid := trWork.back!
      trWork := trWork.pop
      if htrid : trid < rawBundle.traitRefs.size then
        if !trSeen.contains trid then
          trSeen := trSeen.insert trid
          if trid > maxTr then maxTr := trid
          let trdef : PolyTraitRefDef := rawBundle.traitRefs[trid]
          match trdef with
          | PolyTraitRefDef.TraitImpl iid _ ts cs trs =>
            implSet := implSet.insert iid
            ptyWork := ptyWork ++ ts.toArray
            trWork := trWork ++ trs.toArray
            for c in cs do
              let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
              ptyWork := ptyWork ++ p1
          | PolyTraitRefDef.ParentClause sub _ _ pTys pCs =>
            trWork := trWork.push sub
            ptyWork := ptyWork ++ pTys.toArray
            for c in pCs do
              let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
              ptyWork := ptyWork ++ p1
          | PolyTraitRefDef.ItemClause sub _ _ _ eTys eCs eTrs tTys tCs =>
            trWork := (trWork.push sub) ++ eTrs.toArray
            ptyWork := ptyWork ++ eTys.toArray ++ tTys.toArray
            for c in eCs ++ tCs do
              let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
              ptyWork := ptyWork ++ p1
          | PolyTraitRefDef.BuiltinOrAuto _ _ parents assocs selfPt? _ =>
            trWork := trWork ++ parents.toArray
            for (_, t) in assocs do ptyWork := ptyWork.push t
            if let some pt := selfPt? then ptyWork := ptyWork.push pt
          | PolyTraitRefDef.Dyn _ ts cs =>
            ptyWork := ptyWork ++ ts.toArray
            for c in cs do
              let (p1, _, _, _) := collectPolyConstIds #[] {} {} {} c
              ptyWork := ptyWork ++ p1
          | _ => pure ()

  let ptySliceLen := Nat.min rawBundle.polyTypes.size (maxPty + 1)
  let slicedPolyTypes := (rawBundle.polyTypes.extract 0 ptySliceLen).mapIdx fun idx pdef =>
    if ptySeen.contains idx then pdef else PolyTyDef.Bool
  let trSliceLen := Nat.min rawBundle.traitRefs.size (maxTr + 1)
  let slicedTraitRefs := rawBundle.traitRefs.extract 0 trSliceLen
  let keptAdts := rawBundle.adts.filter fun a => adtSet.contains a.id
  let keptOracleFinal := rawBundle.oracle.entries.filter fun e =>
    adtSet.contains e.declId && singleOracleEntryValid monoProg rawBundle e
  let keptFns := rawBundle.functions.filter fun pf => bundleFids.contains pf.id
  let keptGlobals := rawBundle.globals.filter fun g => globSet.contains g.id
  let keptImpls := rawBundle.traitImpls.filter fun ti => implSet.contains ti.id

  let vBundle0 : PolyBundle :=
    { rawBundle with
      polyTypes := slicedPolyTypes
      monoTypes := #[]
      traitRefs := slicedTraitRefs
      oracle := { entries := keptOracleFinal }
      adts := keptAdts
      traitImpls := keptImpls
      globals := keptGlobals
      functions := keptFns
      skippedFns := #[]
      hasPointeeOnly := keptOracleFinal.any (·.pointeeOnly)
      noopDestructAdtIds := rawBundle.noopDestructAdtIds.filter fun d => adtSet.contains d
      rustcOracleEntries := [] }

  -- Verify our candidate `vBundle0` against all required checkers in memory:
  let rawMonoOk := rawBundle.startFn.isSome && checkMonoInst X86_64 rawBundle monoProg monoCert
  let v0MonoOk := Bool.or (!rawMonoOk) (checkMonoInst X86_64 vBundle0 monoProg monoCert)
  let v0ChecksOk :=
    v0MonoOk &&
    checkBundleOracleFuel X86_64 monoProg vBundle0 128 &&
    checkBundlePolyTysWfBool X86_64 monoProg vBundle0 &&
    checkOracleDeclExactBool X86_64 monoProg vBundle0 &&
    vBundle0.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) &&
    safeFunIds.all fun fid =>
      match ((vErasedCrate.funDecls.toList[fid]?).join), vBundle0.functions.find? (·.id == fid) with
      | some efd, some pf => (LLBC.buildAstFunCert? vErasedCrate 8 vBundle0 efd pf).isSome
      | _, _ => false

  if v0ChecksOk then
    return (vRegCrate, vErasedCrate, vBundle0)
  else
    -- Conservative fallback keeping full arrays with valid oracle entries:
    let vBundleFallback : PolyBundle :=
      { rawBundle with
        oracle := { entries := rawBundle.oracle.entries.filter (singleOracleEntryValid monoProg rawBundle) } }
    return (vRegCrate, vErasedCrate, vBundleFallback)

end ReachableCratePruner

/-! ## Section 3: `#aeneas_import` Elaborator -/

section ImportAndCompileElab

open Lean Elab Command Meta

private def addImportDef (stx : Syntax) (declName : Lean.Name) (typeExpr valueExpr : Expr)
    (compile : Bool := false) : CommandElabM Unit := do
  liftTermElabM <| withOptions (fun opts =>
    let opts := maxRecDepth.set opts (max (maxRecDepth.get opts) 1000000)
    maxHeartbeats.set opts (max (maxHeartbeats.get opts) 4000000)) do
    let ty ← instantiateMVars typeExpr
    let val ← instantiateMVars valueExpr
    let env ← getEnv
    let height := val.foldConsts 0 fun c h =>
      match env.find? c with
      | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
      | _ => h
    let decl := Declaration.defnDecl {
      name := declName
      levelParams := []
      type := ty
      value := val
      hints := .regular height
      safety := .safe
    }
    if compile then
      addAndCompile decl
    else
      addDecl decl
      modifyEnv (Lean.addNoncomputable · declName)
    Lean.enableRealizationsForConst declName
    addDeclarationRangesFromSyntax declName stx

private def addImportThm (stx : Syntax) (declName : Lean.Name) (typeExpr valueExpr : Expr) :
    CommandElabM Unit := do
  liftTermElabM <| withOptions (fun opts =>
    let opts := maxRecDepth.set opts (max (maxRecDepth.get opts) 1000000)
    maxHeartbeats.set opts (max (maxHeartbeats.get opts) 4000000)) do
    let ty ← instantiateMVars typeExpr
    let pf ← instantiateMVars valueExpr
    addDecl (.thmDecl {
      name := declName
      levelParams := []
      type := ty
      value := pf
    })
    addDeclarationRangesFromSyntax declName stx

private def resolveWorkspaceLlbcPath (raw : String) : CommandElabM System.FilePath := do
  let p : System.FilePath := raw
  if p.isAbsolute then
    throwError "#aeneas_import: absolute paths are not allowed (`{raw}`); use a workspace-relative `.llbc` path"
  let root ← IO.FS.realPath "."
  let full := root / p
  if !(← full.pathExists) then
    throwError "#aeneas_import: file not found: `{full}`"
  let resolved ← IO.FS.realPath full
  let rootStr := root.toString
  let rootPrefix := if rootStr.endsWith "/" then rootStr else rootStr ++ "/"
  let resStr := resolved.toString
  if resStr != rootStr && !resStr.startsWith rootPrefix then
    throwError "#aeneas_import: path `{raw}` resolves outside workspace root `{root}`"
  return resolved

syntax aeneasImportOpt := "(" ident " := " ident ")"

/-- `#aeneas_import [(opt := true|false)]* "<path>.llbc" as <Ns> [opaque [tid, ...]] [safe [fid, ...]] [l1env <env>]`:
    single-command `.llbc` importer, lowering/monomorphization certificate synthesizer, and
    clean shallow Lean function compiler.

    Supported boolean options:
    - `(allowHarnessIntrinsics := true|false)` (default `false`): lower harness shims such as `minirust_print`.
    - `(compile := true|false)`: override LCNF compilation of reflected AST constants.
    - `(quietWarnings := true|false)` (default `true`): log importer/mono warnings as info messages.
    - `(prune := true|false)` (default `true`): slice unreachable `--extract-opaque-bodies` stdlib bloat.
    - `(certs := true|false)` (default `true`): synthesize and kernel-verify LLBC/MiniRust certificates. -/
syntax (name := aeneasImportCmd)
  "#aeneas_import " (aeneasImportOpt)* str &" as " ident
  (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? (" l1env " ident)? : command

private def runAeneasImport (stx : Syntax) (rawPath : String) (nsIdent : Ident)
    (allowHarnessIntrinsics : Bool) (compile? : Option Bool)
    (quietWarnings : Bool) (doPrune : Bool) (emitCerts : Bool)
    (opaqueAdts : List TypeDeclId) (safeOpt : Option (List FunDeclId))
    (customEnv? : Option Ident) : CommandElabM Unit := do
  -- 1. Single-pass JSON parse, region-erasure check, LLBC lowering, and monomorphization:
  let resolved ← resolveWorkspaceLlbcPath rawPath
  let rawJson ← IO.FS.readFile resolved
  let json ← match Lean.Json.parse rawJson with
    | .ok j => pure j
    | .error err => throwError "#aeneas_import: JSON parse error in `{resolved}`: {err}"
  let rawCrate ← match MiniRust.LLBC.parseLlbcJson json with
    | .ok c => pure c
    | .error err => throwError "#aeneas_import: parseLlbcJson error in `{resolved}`: {err}"
  let rawRegCrate ← match MiniRust.LLBC.Reg.parseLlbcRegJson json with
    | .ok r =>
      let sameErase : Bool :=
        open Tools.ImportMeta in
        r.erase == rawCrate
      if sameErase then pure r
      else throwError "#aeneas_import: Reg.Crate.erase != Crate in `{resolved}`"
    | .error err => throwError "#aeneas_import: parseLlbcRegJson error in `{resolved}`: {err}"
  if let .error err := Tools.ImportMeta.checkSingleTargetCrate? rawCrate then
    throwError "#aeneas_import: {err}"
  for w in rawCrate.importWarnings do
    if quietWarnings then Lean.logInfo m!"#aeneas_import: {w}"
    else Lean.logWarning m!"#aeneas_import: {w}"
  if rawCrate.hasErrors then
    throwError "#aeneas_import: Charon crate `{resolved}` has `hasErrors = true`"

  let preferredTriple? : Option String :=
    (rawCrate.targets.find? fun t => t.triple.startsWith "x86_64").map (·.triple)
    <|> (rawCrate.targets.find? fun t => t.ptrSize == 8).map (·.triple)
  let rawBundle ← match MiniRust.LLBC.importLlbcStrict? X86_64 rawCrate preferredTriple? allowHarnessIntrinsics with
    | .ok b => pure b
    | .error err => throwError "#aeneas_import: importLlbcStrict? error in `{resolved}`: {err}"

  let (monoProg, monoCert, monoWarnings) ←
    if rawBundle.startFn.isSome then
      match MiniRust.Poly.monomorphizeWithCert? X86_64 rawBundle 8000 with
      | .ok res => pure res
      | .error err => throwError "#aeneas_import: monomorphizeWithCert? error in `{resolved}`: {err}"
    else
      let rootIds := (rawBundle.functions.filter fun pf =>
        pf.numTypeVars == 0 && pf.numConstVars == 0 && pf.numTraitClauses == 0 &&
        ((rawCrate.funDecls[pf.id]?).join.map (·.itemMeta.isLocal) == some true)).toList.map (·.id)
      match MiniRust.Poly.monomorphizeRootsWithCert? X86_64 rawBundle rootIds 8000 with
      | .ok res => pure res
      | .error err => throwError "#aeneas_import: monomorphizeRootsWithCert? error in `{resolved}`: {err}"
  for w in monoWarnings do
    if Bool.or quietWarnings (w.startsWith "atomic:") then Lean.logInfo m!"#aeneas_import: {w}"
    else Lean.logWarning m!"#aeneas_import: {w}"
  if let .error err := monoProg.checkWf X86_64 then
    throwError "#aeneas_import: Program.checkWf failed in `{resolved}`: {err}"
  if let .error err := MiniRust.Poly.checkBundleOracle X86_64 monoProg rawBundle then
    throwError "#aeneas_import: checkBundleOracle failed in `{resolved}`: {err}"

  -- 2. Resolve `safeFunIds` (defaulting to local functions with bodies on large crates):
  let safeFunIds : List FunDeclId :=
    match safeOpt with
    | some ids => ids
    | none =>
      let allWithBody := defaultSafeFunIds rawRegCrate []
      if rawRegCrate.funDecls.size > 64 then
        allWithBody.filter fun fid =>
          match (rawRegCrate.funDecls[fid]?).join with
          | some fd => fd.itemMeta.isLocal
          | none => false
      else
        allWithBody

  -- 3. Compute compact reachable `(vRegCrate, vErasedCrate, vBundle)`:
  let (vRegCrate, vErasedCrate, vBundle) :=
    buildReachableCrateAndBundle rawRegCrate rawBundle monoProg monoCert safeFunIds opaqueAdts doPrune

  let shouldCompile := compile?.getD (vBundle.functions.size <= 250)
  let currNs ← getCurrNamespace
  let nsFull := currNs ++ nsIdent.getId

  -- 4. Emit `<Ns>._verifiedRegCrate` so `emitCompileShallowCommands` links `<Ns>.crate_eq` (`rfl`),
  --    then run `emitCompileShallowCommands` to generate ADTs, clean shallow functions, and `BorrowChecksCharonGen`:
  let vRegName := nsFull ++ `_verifiedRegCrate
  addImportDef stx vRegName (mkConst ``MiniRust.LLBC.Reg.Crate) (toExpr vRegCrate) false
  let vRegIdent := mkIdentFrom nsIdent vRegName

  let resolvedEnv? ← customEnv?.mapM fun eid => do
    let full ← liftTermElabM (Lean.resolveGlobalConstNoOverload eid)
    pure (mkIdentFrom eid full)
  emitCompileShallowCommands stx vRegCrate (.inl vRegIdent) nsIdent opaqueAdts (some safeFunIds) resolvedEnv?

  -- 5. Emit `<Ns>.erasedCrate`, `<Ns>.crate_erase_eq`, `<Ns>.bundle`, `<Ns>.prog`, `<Ns>.monoCert`,
  --    `<Ns>.tbl`, and `<Ns>.safeFunIds`:
  let erasedName := nsFull ++ `erasedCrate
  let vEraseAuxName := nsFull ++ `_verifiedRegCrate_erase
  let crateEraseEqName := nsFull ++ `crate_erase_eq
  let bundleName := nsFull ++ `bundle
  let progName := nsFull ++ `prog
  let monoCertName := nsFull ++ `monoCert
  let safeIdsName := nsFull ++ `safeFunIds

  addImportDef stx erasedName (mkConst ``MiniRust.LLBC.Crate) (toExpr vErasedCrate) shouldCompile
  let crateTy := mkConst ``MiniRust.LLBC.Crate
  addImportThm stx vEraseAuxName
    (mkApp3 (mkConst ``Eq [Level.one]) crateTy
      (mkApp (mkConst ``MiniRust.LLBC.Reg.Crate.erase) (mkConst vRegName))
      (mkConst erasedName))
    (mkApp2 (mkConst ``Eq.refl [Level.one]) crateTy (mkConst erasedName))

  let nsCrateConst := mkConst (nsFull ++ `crate)
  let nsCrateEqConst := mkConst (nsFull ++ `crate_eq)
  let congrErase ← liftTermElabM <|
    mkCongrArg (mkConst ``MiniRust.LLBC.Reg.Crate.erase) nsCrateEqConst
  let fullErasePf ← liftTermElabM <| mkEqTrans congrErase (mkConst vEraseAuxName)
  addImportThm stx crateEraseEqName
    (mkApp3 (mkConst ``Eq [Level.one]) crateTy
      (mkApp (mkConst ``MiniRust.LLBC.Reg.Crate.erase) nsCrateConst)
      (mkConst erasedName))
    fullErasePf

  addImportDef stx bundleName (mkConst ``MiniRust.Poly.PolyBundle) (toExpr vBundle) shouldCompile
  addImportDef stx progName (mkConst ``MiniRust.Program) (toExpr monoProg) shouldCompile
  addImportDef stx monoCertName (mkConst ``MiniRust.Poly.MonoCert) (toExpr monoCert) shouldCompile
  addImportDef stx safeIdsName
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``MiniRust.LLBC.FunDeclId))
    (toExpr safeFunIds) true

  elabCommand (← `(command| namespace $nsIdent:ident))
  try
    let tblId := mkIdent `tbl
    let monoCertId := mkIdent `monoCert
    elabCommand (← `(command|
      def $tblId:ident : MiniRust.Poly.MonoTables :=
        MiniRust.Poly.MonoTables.ofCert $monoCertId))

    if emitCerts then
      let progId := mkIdent `prog
      let bundleId := mkIdent `bundle
      let crateId := mkIdent `crate
      let erasedCrateId := mkIdent `erasedCrate
      let crateEraseEqId := mkIdent `crate_erase_eq
      let safeFunIdsId := mkIdent `safeFunIds

      let initOkId := mkIdent `prog_initOk
      let oracleValidId := mkIdent `bundle_oracleValid
      let polyTysWfId := mkIdent `bundle_polyTysWf
      let noCycleStubsId := mkIdent `bundle_noCycleStubs
      let allAdtClausesId := mkIdent `_bundle_allPolyAdtClauses
      let oracleEntriesExactId := mkIdent `_bundle_oracleEntriesExact
      let oracleExactId := mkIdent `bundle_oracleExact
      let mkProgCtxId := mkIdent `mkProgCtx

      elabCommand (← `(command|
        theorem $initOkId:ident : ($progId).InitOk MiniRust.X86_64 = true := by
          unfold MiniRust.Program.InitOk
          rw [show (($progId).checkWf MiniRust.X86_64).isOk = true from
            MiniRust.Poly.checkProgramWfFuel_sound MiniRust.X86_64 $progId 128 (by decide +kernel)]
          decide +kernel))

      elabCommand (← `(command|
        set_option Elab.async false in
        theorem $oracleValidId:ident :
            MiniRust.Poly.OracleValid MiniRust.X86_64 $progId $bundleId :=
          MiniRust.Poly.checkBundleOracleFuel_sound MiniRust.X86_64 $progId $bundleId 128 (by
            unfold MiniRust.Poly.checkBundleOracleFuel
            rw [Bool.and_eq_true]
            exact ⟨by aeneas_kernel_cbv, by aeneas_kernel_cbv⟩)))

      elabCommand (← `(command|
        theorem $polyTysWfId:ident :
            LLBC.Poly.BundlePolyTysWf MiniRust.X86_64 $progId $bundleId :=
          Aeneas.Showcases.checkBundlePolyTysWfBool_sound (by first | decide +kernel | aeneas_kernel_cbv)))

      elabCommand (← `(command|
        theorem $noCycleStubsId:ident : LLBC.Poly.OracleNoCycleStubs $bundleId :=
          Aeneas.Showcases.oracleNoCycleStubs_of_all (by decide +kernel)))

      elabCommand (← `(command|
        theorem $allAdtClausesId:ident :
            Aeneas.Showcases.checkAllPolyAdtClausesBool $bundleId = true := by
          decide +kernel))

      elabCommand (← `(command|
        set_option Elab.async false in
        theorem $oracleEntriesExactId:ident :
            Aeneas.Showcases.checkOracleEntriesExactBool MiniRust.X86_64 $progId $bundleId = true := by
          aeneas_kernel_cbv))

      elabCommand (← `(command|
        theorem $oracleExactId:ident :
            ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy MiniRust.X86_64 $progId $bundleId declId :=
          Aeneas.Showcases.checkBundleOracleExactBool_sound $allAdtClausesId $oracleEntriesExactId))

      elabCommand (← `(command|
        noncomputable def $mkProgCtxId:ident
            (env : MiniRust.GlobalEnv (MiniRust.BasicMem MiniRust.X86_64))
            (hprog : env.prog = $progId) : LLBC.ProgCtx MiniRust.X86_64 :=
          LLBC.mkProgCtx $bundleId $progId env hprog
            $oracleValidId $polyTysWfId $oracleExactId $noCycleStubsId))

      -- 6. Synthesize & kernel-verify `AstFunLowered` + per-MonoKey `AstFunInst` for all `safeFunIds`:
      let tblVal := MonoTables.ofCert monoCert
      let mut perFunData : Array (FunDeclId × Ident × Ident × Ident × Ident × Ident) := #[]
      for fid in safeFunIds do
        let some (some regFd) := vRegCrate.funDecls[fid]?
          | throwError "#aeneas_import: missing safe FunDecl {fid} in `vRegCrate`"
        let erasedFd := regFd.erase
        let some pf := vBundle.functions.find? (·.id == fid)
          | throwError "#aeneas_import: missing PolyFunction {fid} in `vBundle`"
        let some lowerCert := LLBC.buildAstFunCert? vErasedCrate 8 vBundle erasedFd pf
          | throwError "#aeneas_import: `buildAstFunCert?` failed for safe function `{regFd.itemMeta.shortName}` (id={fid})"

        let regFdConstName := nsFull ++ Name.mkSimple s!"crate_fd_{fid}"
        let fdLookupName := Name.mkSimple s!"_crate_getElem_fd_{fid}"
        let erasedFdName := Name.mkSimple s!"_erased_fd_{fid}"
        let fdEraseEqName := Name.mkSimple s!"_fd_erase_eq_{fid}"
        let pfName := Name.mkSimple s!"_poly_pf_{fid}"
        let lowCertName := Name.mkSimple s!"_ast_lower_cert_{fid}"
        let lowThmName := Name.mkSimple s!"_ast_lowered_{fid}"

        let someOptTy := mkApp (mkConst ``Option [Level.zero])
          (mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.LLBC.Reg.FunDecl))
        let someSomeFd :=
          mkApp2 (mkConst ``Option.some [Level.zero])
            (mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.LLBC.Reg.FunDecl))
            (mkApp2 (mkConst ``Option.some [Level.zero])
              (mkConst ``MiniRust.LLBC.Reg.FunDecl) (mkConst regFdConstName))
        let lhsGetElem ← liftTermElabM <|
          mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``MiniRust.LLBC.Reg.Crate.funDecls) nsCrateConst, toExpr fid]
        addImportThm stx (nsFull ++ fdLookupName)
          (mkApp3 (mkConst ``Eq [Level.zero]) someOptTy lhsGetElem someSomeFd)
          (mkApp2 (mkConst ``Eq.refl [Level.one]) someOptTy someSomeFd)

        addImportDef stx (nsFull ++ erasedFdName)
          (mkConst ``MiniRust.LLBC.FunDecl) (toExpr erasedFd) shouldCompile
        let efdTy := mkConst ``MiniRust.LLBC.FunDecl
        addImportThm stx (nsFull ++ fdEraseEqName)
          (mkApp3 (mkConst ``Eq [Level.one]) efdTy
            (mkApp (mkConst ``MiniRust.LLBC.Reg.FunDecl.erase) (mkConst regFdConstName))
            (mkConst (nsFull ++ erasedFdName)))
          (mkApp2 (mkConst ``Eq.refl [Level.one]) efdTy (mkConst (nsFull ++ erasedFdName)))

        addImportDef stx (nsFull ++ pfName)
          (mkConst ``MiniRust.Poly.PolyFunction) (toExpr pf) shouldCompile
        addImportDef stx (nsFull ++ lowCertName)
          (mkConst ``LLBC.AstFunCert) (toExpr lowerCert) shouldCompile

        let erasedFdId := mkIdent erasedFdName
        let pfId := mkIdent pfName
        let lowCertId := mkIdent lowCertName
        let lowThmId := mkIdent lowThmName
        elabCommand (← `(command|
          set_option Elab.async false in
          theorem $lowThmId:ident :
              LLBC.AstFunLowered $erasedCrateId 8 $bundleId $erasedFdId $pfId :=
            LLBC.checkAstFunLowers_sound (cert := $lowCertId)
              (by first | decide +kernel | aeneas_kernel_cbv)))

        -- Filter `monoCert.fns` to entries with `k.funId == fid`:
        let fidEntries := monoCert.fns.filter (fun p => p.1.funId == fid)
        let entriesDefName := Name.mkSimple s!"_cert_entries_{fid}"
        let entriesEqName := Name.mkSimple s!"_cert_entries_eq_{fid}"
        let entryElemTy := toTypeExpr (MonoKey × FnName × List (Nat × GlobalName × Ty))
        addImportDef stx (nsFull ++ entriesDefName)
          (mkApp (mkConst ``List [Level.zero]) entryElemTy)
          (toExpr fidEntries) shouldCompile
        let entriesDefId := mkIdent entriesDefName
        let entriesEqId := mkIdent entriesEqName
        let fidLit : Term := Syntax.mkNumLit (toString fid)
        elabCommand (← `(command|
          theorem $entriesEqId:ident :
              ($monoCertId).fns.filter (fun p => p.1.funId == $fidLit) = $entriesDefId := by
            decide +kernel))

        let mut instStepIds : Array (Ident × Ident) := #[]
        for ((k, fnNm, _), j) in fidEntries.zipIdx do
          let some mfn := monoProg.functions.get fnNm
            | throwError "#aeneas_import: missing monomorphized function `{repr fnNm}` in `prog`"
          let some instCert := LLBC.buildAstFunInstCert? X86_64 vBundle monoProg tblVal pf k.env mfn
            | throwError "#aeneas_import: `buildAstFunInstCert?` failed for `{regFd.itemMeta.shortName}` (fid={fid}, inst={j})"

          let mfnDefName := Name.mkSimple s!"_mono_fn_{fid}_{j}"
          let mfnGetName := Name.mkSimple s!"_mono_fn_get_{fid}_{j}"
          let envDefName := Name.mkSimple s!"_mono_env_{fid}_{j}"
          let instCertName := Name.mkSimple s!"_ast_inst_cert_{fid}_{j}"
          let instThmName := Name.mkSimple s!"_ast_inst_{fid}_{j}"

          addImportDef stx (nsFull ++ mfnDefName)
            (mkConst ``MiniRust.Function) (toExpr mfn) shouldCompile
          addImportDef stx (nsFull ++ envDefName)
            (mkConst ``MiniRust.Poly.MonoEnv) (toExpr k.env) shouldCompile
          addImportDef stx (nsFull ++ instCertName)
            (mkConst ``LLBC.StandardFunInstCert) (toExpr instCert) shouldCompile

          let fnNmExpr := toExpr fnNm
          let optFnTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.Function)
          let someMfnExpr := mkApp2 (mkConst ``Option.some [Level.zero])
            (mkConst ``MiniRust.Function) (mkConst (nsFull ++ mfnDefName))
          let getLhs ← liftTermElabM <|
            mkAppM ``Specr.SpecMap.get #[mkApp (mkConst ``MiniRust.Program.functions) (mkConst progName), fnNmExpr]
          addImportThm stx (nsFull ++ mfnGetName)
            (mkApp3 (mkConst ``Eq [Level.one]) optFnTy getLhs someMfnExpr)
            (mkApp2 (mkConst ``Eq.refl [Level.one]) optFnTy someMfnExpr)

          let mfnDefId := mkIdent mfnDefName
          let envDefId := mkIdent envDefName
          let instCertId := mkIdent instCertName
          let instThmId := mkIdent instThmName
          elabCommand (← `(command|
            set_option Elab.async false in
            theorem $instThmId:ident :
                LLBC.AstFunInst MiniRust.X86_64 $bundleId $progId $tblId $pfId $envDefId $mfnDefId :=
              LLBC.checkAstFunInst_sound MiniRust.X86_64 (cert := $instCertId)
                (by first | aeneas_kernel_cbv | cbv)))
          instStepIds := instStepIds.push (mkIdent mfnGetName, instThmId)

        let mut allListTerm : Term ← `(Aeneas.Elab.AllCertListAstInst.nil)
        for idx in (List.range instStepIds.size).reverse do
          let (getId, instId) := instStepIds[idx]!
          allListTerm ← `(Aeneas.Elab.AllCertListAstInst.cons $getId $instId $allListTerm)

        let allInstThmName := Name.mkSimple s!"_ast_all_inst_{fid}"
        let allInstThmId := mkIdent allInstThmName
        elabCommand (← `(command|
          theorem $allInstThmId:ident :
              ∀ env fnName mfn,
                ($tblId).fnOfKey { funId := $fidLit, env := env } = some fnName →
                ($progId).functions.get fnName = some mfn →
                LLBC.AstFunInst MiniRust.X86_64 $bundleId $progId $tblId $pfId env mfn :=
            Aeneas.Elab.astFunInst_of_allCertList $entriesEqId $allListTerm))

        perFunData := perFunData.push
          (fid, mkIdent fdLookupName, mkIdent fdEraseEqName, lowThmId, allInstThmId, pfId)

      let mut allSafeTerm : Term ← `(Aeneas.Elab.AllSafeFunsLowered.nil)
      for idx in (List.range perFunData.size).reverse do
        let (_, fdLookId, fdErId, lowId, instAllId, _) := perFunData[idx]!
        allSafeTerm ← `(Aeneas.Elab.AllSafeFunsLowered.cons $fdLookId $fdErId $lowId $instAllId $allSafeTerm)

      let safeFunsLoweredId := mkIdent `safeFuns_lowered
      elabCommand (← `(command|
        theorem $safeFunsLoweredId:ident :
            ∀ fid ∈ $safeFunIdsId, ∃ fd pf,
              ($crateId).funDecls[fid]? = some (some fd) ∧
              LLBC.AstFunLowered ($crateId).erase 8 $bundleId fd.erase pf ∧
              ∀ env fnName mfn,
                ($tblId).fnOfKey { funId := fid, env := env } = some fnName →
                ($progId).functions.get fnName = some mfn →
                LLBC.AstFunInst MiniRust.X86_64 $bundleId $progId $tblId pf env mfn :=
          Aeneas.Elab.allSafeFunsLowered_to_forall (T := MiniRust.X86_64) $crateEraseEqId $allSafeTerm))

      -- 7. Emit `mainCerts` + `certs : CrateLoweringAndMonoCertsCore` when `entryPoint? = some mainFunId`,
      --    and `importCerts : AeneasImportedCrateCerts`:
      let importCertsId := mkIdent `importCerts
      match vRegCrate.entryPoint? with
      | some mainFunId =>
        let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
        let some mainNm := tblVal.fnOfKey { funId := mainFunId, env := emptyEnv }
          | throwError "#aeneas_import: entryPoint FunDeclId {mainFunId} not found in `MonoTables.ofCert`"
        let some mainMfn := monoProg.functions.get mainNm
          | throwError "#aeneas_import: entryPoint `{repr mainNm}` not found in `prog.functions`"

        let mainNameDef := Name.mkSimple "mainName"
        let mainFnDef := Name.mkSimple "mainFn"
        let mainEntryThm := Name.mkSimple "hEntry_eq"
        let mainKeyThm := Name.mkSimple "hMainKey_eq"
        let startWrapThm := Name.mkSimple "hStartWrap_eq"
        let mainFnGetThm := Name.mkSimple "hMainFn_eq"
        let mainAbiThm := Name.mkSimple "mainFn_abiOk"

        addImportDef stx (nsFull ++ mainNameDef) (mkConst ``MiniRust.FnName) (toExpr mainNm) true
        addImportDef stx (nsFull ++ mainFnDef) (mkConst ``MiniRust.Function) (toExpr mainMfn) shouldCompile

        let mainFidLit : Term := Syntax.mkNumLit (toString mainFunId)
        let mainNameId := mkIdent mainNameDef
        let mainFnId := mkIdent mainFnDef
        let mainEntryId := mkIdent mainEntryThm
        let mainKeyId := mkIdent mainKeyThm
        let startWrapId := mkIdent startWrapThm
        let mainFnGetId := mkIdent mainFnGetThm
        let mainAbiId := mkIdent mainAbiThm

        elabCommand (← `(command|
          theorem $mainEntryId:ident : ($crateId).entryPoint? = some $mainFidLit := rfl))
        elabCommand (← `(command|
          theorem $mainKeyId:ident :
              ($tblId).fnOfKey
                { funId := $mainFidLit, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
              some $mainNameId := by
            decide +kernel))
        elabCommand (← `(command|
          theorem $startWrapId:ident :
              ($progId).functions.get ($progId).start =
                some (MiniRust.Poly.makeStartFunction $mainNameId) := by
            first | rfl | aeneas_kernel_rfl))
        elabCommand (← `(command|
          theorem $mainFnGetId:ident :
              ($progId).functions.get $mainNameId = some $mainFnId := rfl))
        elabCommand (← `(command|
          theorem $mainAbiId:ident : LLBC.MainFnAbiOk $mainFnId :=
            Aeneas.Elab.checkMainFnAbiOkBool_sound (by decide +kernel)))

        let hasMonoInst :=
          vBundle.startFn == some monoCert.mainId &&
          monoCert.mainId == mainFunId &&
          monoCert.mainName == mainNm &&
          checkMonoInst X86_64 vBundle monoProg monoCert
        let monoInstOptTerm : Term ←
          if hasMonoInst then
            let monoInstId := mkIdent `monoInst
            elabCommand (← `(command|
              set_option Elab.async false in
              theorem $monoInstId:ident :
                  MiniRust.Poly.MonoInstWith MiniRust.X86_64 $bundleId $progId $tblId
                    $mainFidLit $mainNameId :=
                Aeneas.Elab.checkMonoInstWith_sound MiniRust.X86_64 $bundleId $progId $monoCertId
                  (by first | aeneas_kernel_cbv | decide +kernel)))
            `(some ⟨$monoInstId⟩)
          else
            `(none)

        let mainCertsId := mkIdent `mainCerts
        let certsId := mkIdent `certs
        elabCommand (← `(command|
          def $mainCertsId:ident :
              Aeneas.Elab.AeneasImportedMainCerts MiniRust.X86_64 $crateId $bundleId $progId $tblId where
            mainFunId := $mainFidLit
            mainName := $mainNameId
            mainFn := $mainFnId
            monoInst? := $monoInstOptTerm
            hEntry := $mainEntryId
            hMainKey := $mainKeyId
            hStartWrap := $startWrapId
            hMainFn := $mainFnGetId
            mainAbiOk := $mainAbiId))

        elabCommand (← `(command|
          def $certsId:ident :
              Aeneas.Showcases.CrateLoweringAndMonoCertsCore MiniRust.X86_64
                $crateId $bundleId $progId $safeFunIdsId where
            oracleValid := $oracleValidId
            polyTysWf := $polyTysWfId
            oracleExact := $oracleExactId
            noCycleStubs := $noCycleStubsId
            tbl := $tblId
            mainFunId := $mainFidLit
            mainName := $mainNameId
            mainFn := $mainFnId
            monoInst? := $monoInstOptTerm
            hEntry := $mainEntryId
            hMainKey := $mainKeyId
            hStartWrap := $startWrapId
            hMainFn := $mainFnGetId
            mainAbiOk := $mainAbiId
            safeFunLowered := $safeFunsLoweredId))

        elabCommand (← `(command|
          def $importCertsId:ident :
              Aeneas.Elab.AeneasImportedCrateCerts MiniRust.X86_64
                $crateId $bundleId $progId $safeFunIdsId where
            initOk := $initOkId
            oracleValid := $oracleValidId
            polyTysWf := $polyTysWfId
            oracleExact := $oracleExactId
            noCycleStubs := $noCycleStubsId
            tbl := $tblId
            main? := some $mainCertsId
            safeFunLowered := $safeFunsLoweredId))

      | none =>
        elabCommand (← `(command|
          def $importCertsId:ident :
              Aeneas.Elab.AeneasImportedCrateCerts MiniRust.X86_64
                $crateId $bundleId $progId $safeFunIdsId where
            initOk := $initOkId
            oracleValid := $oracleValidId
            polyTysWf := $polyTysWfId
            oracleExact := $oracleExactId
            noCycleStubs := $noCycleStubsId
            tbl := $tblId
            main? := none
            safeFunLowered := $safeFunsLoweredId))
  finally
    elabCommand (← `(command| end $nsIdent:ident))

@[command_elab aeneasImportCmd]
def elabAeneasImport : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_import $opts:aeneasImportOpt* $pathStx:str as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]? $[l1env $envId:ident]?) =>
    let mut allowHarness? : Option Bool := none
    let mut compile? : Option Bool := none
    let mut quietWarnings? : Option Bool := none
    let mut prune? : Option Bool := none
    let mut certs? : Option Bool := none
    for opt in opts do
      match opt with
      | `(aeneasImportOpt| ( $k:ident := $v:ident )) =>
        let kId := k.getId.eraseMacroScopes
        let vId := v.getId.eraseMacroScopes
        let valBool ← match vId with
          | `true => pure true
          | `false => pure false
          | other => throwErrorAt v "#aeneas_import: `{kId}` must be `true` or `false`, got `{other}`"
        if kId == `allowHarnessIntrinsics then
          if allowHarness?.isSome then throwErrorAt k "#aeneas_import: duplicate option `allowHarnessIntrinsics`"
          allowHarness? := some valBool
        else if kId == `compile then
          if compile?.isSome then throwErrorAt k "#aeneas_import: duplicate option `compile`"
          compile? := some valBool
        else if kId == `quietWarnings then
          if quietWarnings?.isSome then throwErrorAt k "#aeneas_import: duplicate option `quietWarnings`"
          quietWarnings? := some valBool
        else if kId == `prune then
          if prune?.isSome then throwErrorAt k "#aeneas_import: duplicate option `prune`"
          prune? := some valBool
        else if kId == `certs then
          if certs?.isSome then throwErrorAt k "#aeneas_import: duplicate option `certs`"
          certs? := some valBool
        else
          throwErrorAt k "#aeneas_import: unknown option `{kId}` (expected `allowHarnessIntrinsics`, `compile`, `quietWarnings`, `prune`, or `certs`)"
      | _ => throwUnsupportedSyntax
    let opqList := match opqs with | some arr => arr.toList.map fun (n : TSyntax `num) => n.getNat | none => []
    let safeOpt := safes.map fun arr => arr.toList.map fun (n : TSyntax `num) => n.getNat
    runAeneasImport stx pathStx.getString ns
      (allowHarness?.getD false) compile? (quietWarnings?.getD true)
      (prune?.getD true) (certs?.getD true) opqList safeOpt envId
  | _ => throwUnsupportedSyntax

end ImportAndCompileElab

end Aeneas.Elab
