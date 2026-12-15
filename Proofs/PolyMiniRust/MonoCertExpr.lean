import PolyMiniRust.MonoSpec
import Tools.Monomorphize
import Proofs.PolyMiniRust.Proofs
import Proofs.PolyMiniRust.MonoCertBeq

/-!
# Kernel-Checked Monomorphization Certificate Verifier (`checkMonoInst_sound`)

Connects the untrusted monomorphizer certificate (`MonoCert` in `Tools/Monomorphize.lean`)
to the TCB declarative specification (`MonoInst` in `tcb/PolyMiniRust/MonoSpec.lean`):
- `MonoTables.ofCert`: pure, kernel-transparent `List.find?` witness tables using
  strict propositional `fastEq*` equality (zero `Std.HashMap`, zero `partial`).
- `checkMonoInst`: total, kernel-reducible (`Nat.rec` / `List.rec`) certificate checker.
- `checkMonoInst_sound`: zero-sorry, strict-axiom (`propext`, `Classical.choice`, `Quot.sound`)
  soundness theorem `checkMonoInst T bundle mono cert = true → MonoInst T bundle mono`.
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

def certEqFuel : Nat := 256

/-! ## Section 1: Pure `MonoTables.ofCert` -/

def MonoTables.ofCert (cert : MonoCert) : MonoTables where
  fnOfKey k :=
    (cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 k)).map (·.2.1)
  globalOfId gid :=
    (cert.globals.find? (fun p => p.1 == gid)).map (·.2)
  vtOfKey k :=
    (cert.vtables.find? (fun p => fastEqVTableMonoKey certEqFuel p.1 k)).map (·.2)
  synthVtOf implId env :=
    (cert.synthVTables.find? (fun p => p.1 == implId && fastEqMonoEnv certEqFuel p.2.1 env)).map (·.2.2)
  builtinVtOf tid selfTy pi dRef? :=
    (cert.builtinVTs.find? (fun p =>
      p.1 == tid && fastEqTy certEqFuel p.2.1 selfTy && p.2.2.1 == pi &&
      fastEqOption (fastEqResolvedTraitRef certEqFuel) p.2.2.2.1 dRef?)).map (·.2.2.2.2)
  dynTrampoline k :=
    (cert.dynTramps.find? (fun p => fastEqDynTrampKey certEqFuel p.1 k)).map (·.2)
  builtinCopyClone isCloneFrom rSelf :=
    (cert.copyClones.find? (fun p => p.1 == isCloneFrom && fastEqResolvedTy certEqFuel p.2.1 rSelf)).map (·.2.2)
  dropShim tid selfTy dRef :=
    (cert.dropShims.find? (fun p =>
      p.1 == tid && fastEqTy certEqFuel p.2.1 selfTy && fastEqResolvedTraitRef certEqFuel p.2.2.1 dRef)).map (·.2.2.2)
  vtableMethodShim tid concreteFn dynRecvTy abi isByVal :=
    (cert.vtableShims.find? (fun p =>
      p.1 == tid && p.2.1 == concreteFn && fastEqTy certEqFuel p.2.2.1 dynRecvTy &&
      p.2.2.2.1 == abi && p.2.2.2.2.1 == isByVal)).map (·.2.2.2.2.2)
  superGetter vt stid :=
    (cert.superGetters.find? (fun p => p.1 == vt && p.2.1 == stid)).map (·.2.2)
  staticGetter gid ty :=
    (cert.staticGetters.find? (fun p => p.1 == gid && fastEqTy certEqFuel p.2.1 ty)).map (·.2.2)
  staticInitAddr gid inStaticInit :=
    (cert.staticInits.find? (fun p => p.1 == gid && p.2.1 == inStaticInit)).map (·.2.2)
  staticInitLock := cert.staticLock?
  constInitCache fid env :=
    (cert.constInitCaches.find? (fun p => p.1 == fid && fastEqMonoEnv certEqFuel p.2.1 env)).map (·.2.2)
  staticInitData gid :=
    (cert.staticInitData.find? (fun p => p.1 == gid)).map (·.2)

/-! ## Section 2: `StaticInitEntryOk` & `StaticInitAddrInst` -/

private def buildStaticInitEntry? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (gid : Nat) (cyclicGids : List Nat) : Option StaticInitEntry := do
  let g ← bundle.globals.find? (·.id == gid)
  if !g.isStatic || g.isThreadLocal then none
  let initFid ← g.initFun?
  let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let gTy ← (resolvePolyTy? T bundle emptyEnv g.ty).toOption
  let (.Sized sz al) ← gTy.layout? T | none
  let initPf ← (findFun? bundle initFid).toOption
  if !initPf.args.isEmpty then none
  let iTys ← (g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)).toOption
  let iConsts ← (g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)).toOption
  let iTrs ← (g.initTraitRefs.mapM (resolveTraitRef? T bundle emptyEnv)).toOption
  let initEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
  let (_, initRetPoly) ← initPf.locals.find? (·.1 == initPf.ret)
  let initRetTy ← (resolvePolyTy? T bundle initEnv initRetPoly).toOption
  if !fastEqTy certEqFuel initRetTy gTy then none
  let (bufName, flagName) ← tbl.staticInitData gid
  let bufAlign := if g.align.bytes > al.bytes then g.align else al
  if !Target.validSize T ⟨bufAlign.bytes.toNat⟩ then none
  let expectedBuf : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }
  let expectedFlag : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
  let bufG ← prog.globals.get bufName
  let flagG ← prog.globals.get flagName
  if !fastEqGlobal bufG expectedBuf || !fastEqGlobal flagG expectedFlag then none
  let initKey : MonoKey := { funId := initFid, env := initEnv, inStaticInit := true, cyclicGids }
  let initFnName ← tbl.fnOfKey initKey
  some { gid, bufName, flagName, initFnName, initCc := initPf.callingConvention, gTy }

private theorem buildStaticInitEntry?_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (gid : Nat) (cyclicGids : List Nat) (e : StaticInitEntry)
    (h : buildStaticInitEntry? T bundle prog tbl gid cyclicGids = some e) :
    e.gid = gid ∧ StaticInitEntryOk T bundle prog tbl e cyclicGids := by
  unfold buildStaticInitEntry? at h
  cases hg : bundle.globals.find? (·.id == gid) with
  | none => simp [hg] at h
  | some g =>
    simp only [hg, Option.bind_eq_bind, Option.bind_some] at h
    cases hst : (!g.isStatic || g.isThreadLocal)
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      have hgStatic : g.isStatic = true := by
        cases hs : g.isStatic <;> simp_all
      have hgNotTls : g.isThreadLocal = false := by
        cases ht : g.isThreadLocal <;> simp_all
      cases hif : g.initFun? with
      | none => simp [hif] at h
      | some initFid =>
        simp only [hif, Option.bind_some] at h
        cases hgt : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
        | error _ => simp [hgt, Except.toOption] at h
        | ok gTy =>
          simp only [hgt, Except.toOption, Option.bind_some] at h
          cases hlay : gTy.layout? T with
          | none => simp [hlay] at h
          | some lay =>
            cases lay with
            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hlay] at h
            | Sized sz al =>
              simp only [hlay, Option.bind_some] at h
              cases hpf : findFun? bundle initFid with
              | error _ => simp [hpf] at h
              | ok initPf =>
                simp only [hpf, Option.bind_some] at h
                cases hargs : initPf.args.isEmpty
                · simp [hargs] at h
                · have hArgsEmpty : initPf.args = [] := List.isEmpty_iff.mp hargs
                  simp only [hargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hit : g.initTypeArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true) with
                  | error _ => simp [hit] at h
                  | ok iTys =>
                    cases hic : g.initConstArgs.mapM (resolveConstInt? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) with
                    | error _ => simp [hit, hic] at h
                    | ok iConsts =>
                      cases hir : g.initTraitRefs.mapM (resolveTraitRef? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) with
                      | error _ => simp [hit, hic, hir] at h
                      | ok iTrs =>
                        simp only [hit, hic, hir, Option.bind_some] at h
                        cases hrp : initPf.locals.find? (·.1 == initPf.ret) with
                        | none => simp [hrp] at h
                        | some rp =>
                          rcases rp with ⟨rpid, initRetPoly⟩
                          simp only [hrp, Option.bind_some] at h
                          have hrpid : rpid = initPf.ret :=
                            Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ hrp).2
                          subst hrpid
                          cases hrt : resolvePolyTy? T bundle { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs } initRetPoly with
                          | error _ => simp [hrt] at h
                          | ok initRetTy =>
                            simp only [hrt, Option.bind_some] at h
                            cases heqTy : fastEqTy certEqFuel initRetTy gTy
                            · simp [heqTy] at h
                            · simp only [heqTy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                              have hRetEq := fastEqTy_eq certEqFuel heqTy
                              cases hsid : tbl.staticInitData gid with
                              | none => simp [hsid] at h
                              | some bf =>
                                rcases bf with ⟨bufName, flagName⟩
                                simp only [hsid, Option.bind_some] at h
                                cases hvs : Target.validSize T ⟨(if g.align.bytes > al.bytes then g.align else al).bytes.toNat⟩
                                · simp [hvs] at h
                                · simp only [hvs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                  cases hbg : prog.globals.get bufName with
                                  | none => simp [hbg] at h
                                  | some bufG =>
                                    cases hfg : prog.globals.get flagName with
                                    | none => simp [hbg, hfg] at h
                                    | some flagG =>
                                      simp only [hbg, hfg, Option.bind_some] at h
                                      cases heqBg : fastEqGlobal bufG { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }
                                      · simp [heqBg] at h
                                      · cases heqFg : fastEqGlobal flagG { bytes := [some 0], relocations := [], align := Align.ONE }
                                        · simp [heqBg, heqFg] at h
                                        · simp only [heqBg, heqFg, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte] at h
                                          cases hfn : tbl.fnOfKey { funId := initFid, env := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }, inStaticInit := true, cyclicGids } with
                                          | none => simp [hfn] at h
                                          | some initFnName =>
                                            simp only [hfn, Option.bind_some, Option.some.injEq] at h
                                            subst h
                                            refine ⟨rfl, g, sz, al, initFid, initPf, { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs },
                                              hg, hgStatic, hgNotTls, hif, hgt, hlay, hpf, hArgsEmpty,
                                              ⟨iTys, iConsts, iTrs, hit, hic, hir, rfl⟩,
                                              ⟨initRetPoly, initRetTy, hrp, hrt, hRetEq⟩, rfl, hsid,
                                              ⟨hvs, by rw [← fastEqGlobal_eq heqBg]; exact hbg, by rw [← fastEqGlobal_eq heqFg]; exact hfg⟩, hfn⟩
    · simp [hst] at h

def buildStaticInitEntries? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) : List (Nat × List Nat) → Option (List StaticInitEntry)
  | [] => some []
  | (sgid, cgs) :: rest => do
    let e ← buildStaticInitEntry? T bundle prog tbl sgid cgs
    let es ← buildStaticInitEntries? T bundle prog tbl rest
    some (e :: es)

theorem buildStaticInitEntries?_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) :
    ∀ (specs : List (Nat × List Nat)) (entries : List StaticInitEntry),
      buildStaticInitEntries? T bundle prog tbl specs = some entries →
      entries.length = specs.length ∧
      (∀ p ∈ entries.zip (specs.map Prod.snd), StaticInitEntryOk T bundle prog tbl p.1 p.2)
  | [], entries, h => by
    simp [buildStaticInitEntries?] at h; subst h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | (sgid, cgs) :: rest, entries, h => by
    simp only [buildStaticInitEntries?, Option.bind_eq_bind] at h
    cases he : buildStaticInitEntry? T bundle prog tbl sgid cgs with
    | none => simp [he] at h
    | some e =>
      cases hes : buildStaticInitEntries? T bundle prog tbl rest with
      | none => simp [he, hes] at h
      | some es =>
        simp only [he, hes, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hrest⟩ := buildStaticInitEntries?_sound T bundle prog tbl rest es hes
        refine ⟨by simp [hlen], ?_⟩
        intro p hp
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact (buildStaticInitEntry?_sound T bundle prog tbl sgid cgs e he).2
        · exact hrest p hp

def checkStaticInitAddrInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (gid : Nat) (inStaticInit : Bool) (fn : Function) : Bool :=
  if inStaticInit then
    match bundle.globals.find? (·.id == gid) with
    | none => false
    | some g =>
      match g.initFun? with
      | none => false
      | some initFid =>
        let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
        match (g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)).toOption,
              (g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)).toOption,
              (g.initTraitRefs.mapM (resolveTraitRef? T bundle emptyEnv)).toOption with
        | some iTys, some iConsts, some iTrs =>
          let initEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
          match cert.fns.find? (fun (k, _, _) =>
              k.funId == initFid && fastEqMonoEnv certEqFuel k.env initEnv && k.inStaticInit) with
          | none => false
          | some (k, _, _) =>
            match buildStaticInitEntry? T bundle prog tbl gid k.cyclicGids with
            | none => false
            | some e =>
              let rawPtrTy : Ty := .Ptr (.Raw .None)
              let expected : Function := {
                locals := (SpecMap.empty.insert ⟨mkName 0⟩ rawPtrTy).2
                args := []
                ret := ⟨mkName 0⟩
                calling_convention := .Rust
                blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
                  statements := [.Assign (.Local ⟨mkName 0⟩) (.Constant (.GlobalPointer { name := e.bufName, offset := Size.ZERO }) rawPtrTy)]
                  terminator := .Return
                  kind := .Regular
                }).2
                start := ⟨mkName 0⟩
                implicit_writes := true
              }
              fastEqFunction certEqFuel fn expected
        | _, _, _ => false
  else
    match tbl.staticInitLock with
    | none => false
    | some lockName =>
      match prog.globals.get lockName with
      | none => false
      | some lockG =>
        fastEqGlobal lockG { bytes := [some 0], relocations := [], align := Align.ONE } &&
        match cert.staticInitChains.find? (·.1 == gid) with
        | none => false
        | some (_, chainSpec) =>
          match buildStaticInitEntries? T bundle prog tbl chainSpec with
          | none => false
          | some entries =>
            match entries.find? (·.gid == gid) with
            | none => false
            | some targetEntry =>
              fastEqFunction certEqFuel fn (buildOuterStaticInitAddrFn lockName targetEntry entries)

theorem checkStaticInitAddrInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (gid : Nat) (inStaticInit : Bool) (fn : Function)
    (h : checkStaticInitAddrInst T bundle prog tbl cert gid inStaticInit fn = true) :
    StaticInitAddrInst T bundle prog tbl gid inStaticInit fn := by
  unfold checkStaticInitAddrInst at h
  cases inStaticInit with
  | true =>
    simp only [↓reduceIte] at h
    cases hg : bundle.globals.find? (·.id == gid) with
    | none => simp [hg] at h
    | some g =>
      cases hif : g.initFun? with
      | none => simp [hg, hif] at h
      | some initFid =>
        simp only [hg, hif] at h
        cases hit : (g.initTypeArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true)).toOption with
        | none => simp [hit] at h
        | some iTys =>
          cases hic : (g.initConstArgs.mapM (resolveConstInt? T bundle { tyArgs := [], constArgs := [], traitArgs := [] })).toOption with
          | none => simp [hit, hic] at h
          | some iConsts =>
            cases hir : (g.initTraitRefs.mapM (resolveTraitRef? T bundle { tyArgs := [], constArgs := [], traitArgs := [] })).toOption with
            | none => simp [hit, hic, hir] at h
            | some iTrs =>
              simp only [hit, hic, hir] at h
              cases hf : cert.fns.find? (fun (k, _, _) =>
                  k.funId == initFid && fastEqMonoEnv certEqFuel k.env { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs } && k.inStaticInit) with
              | none => simp [hf] at h
              | some entry =>
                rcases entry with ⟨k, fnm, psubs⟩
                simp only [hf] at h
                cases he : buildStaticInitEntry? T bundle prog tbl gid k.cyclicGids with
                | none => simp [he] at h
                | some e =>
                  simp only [he] at h
                  obtain ⟨hgid, hok⟩ := buildStaticInitEntry?_sound T bundle prog tbl gid k.cyclicGids e he
                  rw [fastEqFunction_eq certEqFuel h]
                  exact .inner e k.cyclicGids hgid hok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hl : tbl.staticInitLock with
    | none => simp [hl] at h
    | some lockName =>
      simp only [hl] at h
      cases hlg : prog.globals.get lockName with
      | none => simp [hlg] at h
      | some lockG =>
        simp only [hlg, Bool.and_eq_true] at h
        have hLockEq : lockG = { bytes := [some 0], relocations := [], align := Align.ONE } := fastEqGlobal_eq h.1
        have hrest := h.2
        cases hc : cert.staticInitChains.find? (·.1 == gid) with
        | none => simp [hc] at hrest
        | some cs =>
          rcases cs with ⟨cgid, chainSpec⟩
          simp only [hc] at hrest
          cases hes : buildStaticInitEntries? T bundle prog tbl chainSpec with
          | none => simp [hes] at hrest
          | some entries =>
            simp only [hes] at hrest
            cases hte : entries.find? (·.gid == gid) with
            | none => simp [hte] at hrest
            | some targetEntry =>
              simp only [hte] at hrest
              obtain ⟨hlen, hAll⟩ := buildStaticInitEntries?_sound T bundle prog tbl chainSpec entries hes
              obtain ⟨htMem, htGid⟩ := list_find?_some_mem _ _ hte
              have htGid' : targetEntry.gid = gid := Nat.eq_of_beq_eq_true htGid
              rw [fastEqFunction_eq certEqFuel hrest]
              exact .outer lockName targetEntry entries (chainSpec.map Prod.snd) hl
                (by rw [← hLockEq]; exact hlg) (by simp [hlen]) hAll htMem htGid'

/-! ## Section 3: `CalleeInst` and `ConstInst` -/

def checkIntConstExprOk (val : Int) (expectedTy : Ty) (e : ValueExpr) : Bool :=
  match expectedTy, e with
  | .Int it, .Constant (.Int val') (.Int it') =>
    it.canRepresent val && val == val' && it == it'
  | .PatternedPrim (.Int it) pat, .UnOp (.Cast (.Transmute expectedTy')) (.Constant (.Int val') (.Int it')) =>
    it.canRepresent val && val == val' && it == it' &&
    fastEqTy certEqFuel expectedTy' (.PatternedPrim (.Int it) pat)
  | _, _ => false

theorem checkIntConstExprOk_sound (val : Int) (expectedTy : Ty) (e : ValueExpr)
    (h : checkIntConstExprOk val expectedTy e = true) :
    IntConstExprOk val expectedTy e := by
  cases expectedTy <;> cases e <;> try (simp [checkIntConstExprOk] at h; done)
  · rename_i it c ty
    cases c <;> cases ty <;> try (simp [checkIntConstExprOk] at h; done)
    simp only [checkIntConstExprOk, Bool.and_eq_true] at h
    rcases h with ⟨⟨hrep, hv⟩, hit⟩
    have hv' : val = _ := beq_iff_eq.mp hv
    have hit' := intType_eq_of_beq hit
    subst hv'; subst hit'
    exact Or.inl ⟨it, rfl, hrep, rfl⟩
  · rename_i base pat op arg
    cases base <;> cases op <;> try (simp [checkIntConstExprOk] at h; done)
    rename_i it cop
    cases cop <;> cases arg <;> try (simp [checkIntConstExprOk] at h; done)
    rename_i expectedTy' c ty
    cases c <;> cases ty <;> try (simp [checkIntConstExprOk] at h; done)
    simp only [checkIntConstExprOk, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hrep, hv⟩, hit⟩, heq⟩
    have hv' : val = _ := beq_iff_eq.mp hv
    have hit' := intType_eq_of_beq hit
    have heq' := fastEqTy_eq certEqFuel heq
    subst hv'; subst hit'; subst heq'
    exact Or.inr ⟨it, pat, rfl, hrep, rfl⟩

def checkFnPtrExprOk (fnName : FnName) (expectedTy : Ty) (e : ValueExpr) : Bool :=
  match expectedTy, e with
  | .Ptr .FnPtr, .Constant (.FnPointer fnName') (.Ptr .FnPtr) => fnName == fnName'
  | .PatternedPrim (.Ptr .FnPtr) pat, .UnOp (.Cast (.Transmute expectedTy')) (.Constant (.FnPointer fnName') (.Ptr .FnPtr)) =>
    fnName == fnName' && fastEqTy certEqFuel expectedTy' (.PatternedPrim (.Ptr .FnPtr) pat)
  | _, _ => false

theorem checkFnPtrExprOk_sound (fnName : FnName) (expectedTy : Ty) (e : ValueExpr)
    (h : checkFnPtrExprOk fnName expectedTy e = true) :
    FnPtrExprOk fnName expectedTy e := by
  cases expectedTy <;> cases e <;> try (simp [checkFnPtrExprOk] at h; done)
  · rename_i pt c ty
    cases pt <;> cases c <;> cases ty <;> try (simp [checkFnPtrExprOk] at h; done)
    rename_i fnName' pt'
    cases pt' <;> try (simp [checkFnPtrExprOk] at h; done)
    simp only [checkFnPtrExprOk] at h
    rw [fnName_eq_of_beq h]
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i base pat op arg
    cases base <;> cases op <;> try (simp [checkFnPtrExprOk] at h; done)
    rename_i pt cop
    cases pt <;> cases cop <;> cases arg <;> try (simp [checkFnPtrExprOk] at h; done)
    rename_i expectedTy' c ty
    cases c <;> cases ty <;> try (simp [checkFnPtrExprOk] at h; done)
    rename_i fnName' pt'
    cases pt' <;> try (simp [checkFnPtrExprOk] at h; done)
    simp only [checkFnPtrExprOk, Bool.and_eq_true] at h
    have hfn := fnName_eq_of_beq h.1
    have hty := fastEqTy_eq certEqFuel h.2
    subst hfn; subst hty
    exact Or.inr ⟨pat, rfl, rfl⟩

def checkPtrNoProvExprOk (T : Type) [Target T] (addr : Int) (expectedTy : Ty) (e : ValueExpr) : Bool :=
  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) &&
  match expectedTy, e with
  | .Ptr pt, .Constant (.PointerWithoutProvenance addr') (.Ptr pt') =>
    pt.metaKind == .None && addr == addr' && pt == pt'
  | .PatternedPrim (.Ptr pt) pat, .UnOp (.Cast (.Transmute expectedTy')) (.Constant (.PointerWithoutProvenance addr') (.Ptr pt')) =>
    pt.metaKind == .None && addr == addr' && pt == pt' &&
    fastEqTy certEqFuel expectedTy' (.PatternedPrim (.Ptr pt) pat)
  | _, _ => false

theorem checkPtrNoProvExprOk_sound (T : Type) [Target T] (addr : Int) (expectedTy : Ty) (e : ValueExpr)
    (h : checkPtrNoProvExprOk T addr expectedTy e = true) :
    PtrNoProvExprOk T addr expectedTy e := by
  simp only [checkPtrNoProvExprOk, Bool.and_eq_true] at h
  rcases h with ⟨hbnd, h⟩
  refine ⟨hbnd, ?_⟩
  cases expectedTy <;> cases e <;> try (simp at h; done)
  · rename_i pt c ty
    cases c <;> cases ty <;> try (simp at h; done)
    rename_i addr' pt'
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hmk, had⟩, hpt⟩
    have had' : addr = addr' := beq_iff_eq.mp had
    have hpt' := ptrType_eq_of_beq hpt
    subst had'; subst hpt'
    exact Or.inl ⟨pt, rfl, pointerMetaKind_eq_of_beq hmk, rfl⟩
  · rename_i base pat op arg
    cases base <;> cases op <;> try (simp at h; done)
    rename_i pt cop
    cases cop <;> cases arg <;> try (simp at h; done)
    rename_i expectedTy' c ty
    cases c <;> cases ty <;> try (simp at h; done)
    rename_i addr' pt'
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hmk, had⟩, hpt⟩, heq⟩
    have had' : addr = addr' := beq_iff_eq.mp had
    have hpt' := ptrType_eq_of_beq hpt
    have heq' := fastEqTy_eq certEqFuel heq
    subst had'; subst hpt'; subst heq'
    exact Or.inr ⟨pt, pat, rfl, pointerMetaKind_eq_of_beq hmk, rfl⟩

def checkCalleeInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv) (inStaticInit : Bool)
    (callee : PolyCallee) (fnName? : Option FnName) : Bool :=
  match resolveCalleeFull? T bundle env callee with
  | .error _ => false
  | .ok .noopDestruct => fnName?.isNone
  | .ok (.mono baseKey) =>
    match fnName? with
    | none => false
    | some fnName =>
      let effKey? : Option MonoKey :=
        if !inStaticInit then some baseKey
        else
          (cert.fns.find? (fun (k, nm, _) =>
            k.funId == baseKey.funId && fastEqMonoEnv certEqFuel k.env baseKey.env && nm == fnName)).map (·.1)
      match effKey? with
      | none => false
      | some effKey =>
        effKey.funId == baseKey.funId &&
        fastEqMonoEnv certEqFuel effKey.env baseKey.env &&
        (match tbl.fnOfKey effKey with | some nm => nm == fnName | none => false) &&
        (prog.functions.get fnName).isSome
  | .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) =>
    match fnName? with
    | none => false
    | some fnName =>
      match buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
          mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
          dynAssocTraitArgs dynNonSelfArgKey? with
      | .ok (cacheKey, none, trampFn) =>
        (match tbl.dynTrampoline cacheKey with | some nm => nm == fnName | none => false) &&
        match prog.functions.get fnName with
        | some fn => fastEqFunction certEqFuel fn trampFn
        | none => false
      | _ => false
  | .ok (.builtinCopyClone isCloneFrom rSelf) =>
    match fnName? with
    | none => false
    | some fnName =>
      (match tbl.builtinCopyClone isCloneFrom rSelf with | some nm => nm == fnName | none => false) &&
      match prog.functions.get fnName with
      | some fn => fastEqFunction certEqFuel fn (buildBuiltinCopyCloneFn isCloneFrom rSelf)
      | none => false
  | .ok (.staticGlobalGetter gid gTy) =>
    match fnName? with
    | none => false
    | some fnName =>
      (match tbl.staticGetter gid gTy with | some nm => nm == fnName | none => false) &&
      (match tbl.globalOfId gid with | some gn => gn == ⟨mkName gid⟩ | none => false) &&
      match prog.functions.get fnName with
      | some fn => fastEqFunction certEqFuel fn (buildStaticGlobalGetterFn gid gTy)
      | none => false
  | .ok (.staticInitAddr gid) =>
    match fnName? with
    | none => false
    | some fnName =>
      (match tbl.staticInitAddr gid inStaticInit with | some nm => nm == fnName | none => false) &&
      match prog.functions.get fnName with
      | some fn => checkStaticInitAddrInst T bundle prog tbl cert gid inStaticInit fn
      | none => false

theorem checkCalleeInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv) (inStaticInit : Bool)
    (callee : PolyCallee) (fnName? : Option FnName)
    (h : checkCalleeInst T bundle prog tbl cert env inStaticInit callee fnName? = true) :
    CalleeInst T bundle prog tbl env inStaticInit callee fnName? := by
  unfold checkCalleeInst at h
  cases hres : resolveCalleeFull? T bundle env callee with
  | error _ => simp [hres] at h
  | ok rc =>
    simp only [hres] at h
    cases rc with
    | noopDestruct =>
      cases fnName? with
      | none => exact .noopDestruct callee hres
      | some _ => simp at h
    | mono baseKey =>
      cases fnName? with
      | none => simp at h
      | some fnName =>
        dsimp only [] at h
        split at h
        · simp at h
        · rename_i effKey heff
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
          rcases h with ⟨⟨⟨hfid, henv⟩, htbl⟩, ⟨fn, hfn⟩⟩
          have hfid' : effKey.funId = baseKey.funId := beq_iff_eq.mp hfid
          have henv' : effKey.env = baseKey.env := fastEqMonoEnv_eq certEqFuel henv
          have hnoInit : inStaticInit = false → effKey = baseKey := by
            intro hi; subst hi
            simp at heff; exact heff.symm
          have htbl' : tbl.fnOfKey effKey = some fnName := by
            cases hlook : tbl.fnOfKey effKey with
            | none => simp [hlook] at htbl
            | some nm =>
              simp only [hlook] at htbl
              rw [fnName_eq_of_beq htbl]
          exact .mono callee baseKey effKey fnName fn hres hfid' henv' hnoInit htbl' hfn
    | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? =>
      cases fnName? with
      | none => simp at h
      | some fnName =>
        dsimp only [] at h
        cases hb : buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
            mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
            dynAssocTraitArgs dynNonSelfArgKey? with
        | error _ => simp [hb] at h
        | ok spec =>
          rcases spec with ⟨cacheKey, byVal?, trampFn⟩
          cases byVal? with
          | some _ => simp [hb] at h
          | none =>
            simp only [hb, Bool.and_eq_true] at h
            rcases h with ⟨htbl, hfn⟩
            have htbl' : tbl.dynTrampoline cacheKey = some fnName := by
              cases hl : tbl.dynTrampoline cacheKey with
              | none => simp [hl] at htbl
              | some nm => simp only [hl] at htbl; rw [fnName_eq_of_beq htbl]
            cases hget : prog.functions.get fnName with
            | none => simp [hget] at hfn
            | some fn =>
              simp only [hget] at hfn
              rw [fastEqFunction_eq certEqFuel hfn] at hget
              exact .dynDispatch callee tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
                dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?
                cacheKey fnName trampFn hres hb htbl' hget
    | builtinCopyClone isCloneFrom rSelf =>
      cases fnName? with
      | none => simp at h
      | some fnName =>
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨htbl, hfn⟩
        have htbl' : tbl.builtinCopyClone isCloneFrom rSelf = some fnName := by
          cases hl : tbl.builtinCopyClone isCloneFrom rSelf with
          | none => simp [hl] at htbl
          | some nm => simp only [hl] at htbl; rw [fnName_eq_of_beq htbl]
        cases hget : prog.functions.get fnName with
        | none => simp [hget] at hfn
        | some fn =>
          simp only [hget] at hfn
          rw [fastEqFunction_eq certEqFuel hfn] at hget
          exact .builtinCopyClone callee isCloneFrom rSelf fnName hres htbl' hget
    | staticGlobalGetter gid gTy =>
      cases fnName? with
      | none => simp at h
      | some fnName =>
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨⟨htbl, hg⟩, hfn⟩
        have htbl' : tbl.staticGetter gid gTy = some fnName := by
          cases hl : tbl.staticGetter gid gTy with
          | none => simp [hl] at htbl
          | some nm => simp only [hl] at htbl; rw [fnName_eq_of_beq htbl]
        have hgn' : tbl.globalOfId gid = some ⟨mkName gid⟩ := by
          cases hl : tbl.globalOfId gid with
          | none => simp [hl] at hg
          | some gn => simp only [hl] at hg; rw [globalName_eq_of_beq hg]
        cases hget : prog.functions.get fnName with
        | none => simp [hget] at hfn
        | some fn =>
          simp only [hget] at hfn
          rw [fastEqFunction_eq certEqFuel hfn] at hget
          exact .staticGlobalGetter callee gid gTy fnName ⟨mkName gid⟩ hres htbl' hgn' rfl hget
    | staticInitAddr gid =>
      cases fnName? with
      | none => simp at h
      | some fnName =>
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨htbl, hfn⟩
        have htbl' : tbl.staticInitAddr gid inStaticInit = some fnName := by
          cases hl : tbl.staticInitAddr gid inStaticInit with
          | none => simp [hl] at htbl
          | some nm => simp only [hl] at htbl; rw [fnName_eq_of_beq htbl]
        cases hget : prog.functions.get fnName with
        | none => simp [hget] at hfn
        | some fn =>
          simp only [hget] at hfn
          exact .staticInitAddr callee gid fnName fn hres htbl' hget
            (checkStaticInitAddrInst_sound T bundle prog tbl cert gid inStaticInit fn hfn)

private def extractFnPointerName? : ValueExpr → Option FnName
  | .Constant (.FnPointer nm) _ => some nm
  | .UnOp (.Cast (.Transmute _)) (.Constant (.FnPointer nm) _) => some nm
  | _ => none

def checkConstInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (c : PolyConst) (ty : Ty) (e : ValueExpr) : Bool :=
  match c with
  | .Bool b => fastEqValueExpr certEqFuel e (.Constant (.Bool b) .Bool)
  | .Int v _ => checkIntConstExprOk v ty e
  | .Var 0 vid =>
    match env.constArgs[vid]? with
    | none => false
    | some n =>
      if ty == .Bool then
        fastEqValueExpr certEqFuel e (.Constant (.Bool (n != 0)) .Bool)
      else
        checkIntConstExprOk n ty e
  | .SizeOf pty =>
    match resolveConstInt? T bundle env (.SizeOf pty) with
    | .ok sz => checkIntConstExprOk sz ty e
    | .error _ => false
  | .AlignOf pty =>
    match resolveConstInt? T bundle env (.AlignOf pty) with
    | .ok al => checkIntConstExprOk al ty e
    | .error _ => false
  | .OffsetOf adtTy vIdx? fIdx =>
    match resolveConstInt? T bundle env (.OffsetOf adtTy vIdx? fIdx) with
    | .ok off => checkIntConstExprOk off ty e
    | .error _ => false
  | .FnPtr funId tArgs cArgs trArgs =>
    match extractFnPointerName? e with
    | none => false
    | some fnName =>
      checkCalleeInst T bundle prog tbl cert env false
        (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName) &&
      checkFnPtrExprOk fnName ty e
  | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    match extractFnPointerName? e with
    | none => false
    | some fnName =>
      checkCalleeInst T bundle prog tbl cert env false
        (.Trait tr mid tArgs cArgs trArgs selfTy?) (some fnName) &&
      checkFnPtrExprOk fnName ty e
  | .PtrNoProvenance addr => checkPtrNoProvExprOk T addr ty e
  | .GlobalRef declId _ _ =>
    (match bundle.globals.find? (·.id == declId) with | some g => !g.isThreadLocal | none => true) &&
    (ty.metaKind == .None) &&
    (match tbl.globalOfId declId with | some gn => gn == ⟨mkName declId⟩ | none => false) &&
    fastEqValueExpr certEqFuel e
      (.Load (.Deref (.Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))) ty))
  | .VTablePtr globalId _ tArgs cArgs trArgs =>
    match (tArgs.mapM (resolvePoly? T bundle env · true)).toOption,
          (cArgs.mapM (resolveConstInt? T bundle env)).toOption,
          (trArgs.mapM (resolveTraitRef? T bundle env)).toOption with
    | some rTys, some mConsts, some rTrs =>
      let vtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
      match tbl.vtOfKey { globalId, env := vtEnv } with
      | none => false
      | some vtName =>
        (prog.vtables.get vtName).isSome &&
        fastEqValueExpr certEqFuel e (.Constant (.VTablePointer vtName) ty)
    | _, _, _ => false
  | .TraitVTablePtr trId _ =>
    match resolveTraitRef? T bundle env trId with
    | .ok (.Impl implId implTys implConsts implTrs) =>
      let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      match findTraitImpl? bundle implId with
      | .ok timpl =>
        match timpl.vtableGlobalId with
        | some vtGid =>
          match tbl.vtOfKey { globalId := vtGid, env := vtEnv } with
          | none => false
          | some vtName =>
            (prog.vtables.get vtName).isSome &&
            fastEqValueExpr certEqFuel e (.Constant (.VTablePointer vtName) ty)
        | none =>
          match tbl.synthVtOf implId vtEnv with
          | none => false
          | some vtName =>
            (prog.vtables.get vtName).isSome &&
            fastEqValueExpr certEqFuel e (.Constant (.VTablePointer vtName) ty)
      | .error _ => false
    | _ => false
  | .TraitConst trId cid =>
    match resolveTraitRef? T bundle env trId with
    | .ok (.Impl implId implTys _ _) =>
      match findTraitImpl? bundle implId with
      | .ok timpl =>
        match timpl.consts.find? (fun p => p.1 == cid) with
        | some gref =>
          match bundle.globals.find? (·.id == gref.2.declId) with
          | some g =>
            if g.bytes.isNone then
              if !g.isLocal && g.isStdSizedTypeProp then
                match evalSizedTypePropInt? T g.name implTys ty with
                | some n =>
                  if ty == .Bool then
                    fastEqValueExpr certEqFuel e (.Constant (.Bool (n != 0)) .Bool)
                  else
                    checkIntConstExprOk n ty e
                | none => false
              else false
            else
              (ty.metaKind == .None) &&
              (match tbl.globalOfId gref.2.declId with | some gn => gn == ⟨mkName gref.2.declId⟩ | none => false) &&
              fastEqValueExpr certEqFuel e
                (.Load (.Deref (.Constant (.GlobalPointer { name := ⟨mkName gref.2.declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))) ty))
          | none => false
        | none => false
      | .error _ => false
    | _ => false
  | _ => false

theorem checkConstInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (c : PolyConst) (ty : Ty) (e : ValueExpr)
    (h : checkConstInst T bundle prog tbl cert env c ty e = true) :
    ConstInst T bundle prog tbl env c ty e := by
  cases c with
  | Bool b =>
    simp only [checkConstInst] at h
    rw [fastEqValueExpr_eq certEqFuel h]
    exact .bool b ty
  | Int v it =>
    simp only [checkConstInst] at h
    exact .int v it ty e (checkIntConstExprOk_sound v ty e h)
  | Var depth vid =>
    cases depth with
    | succ _ => simp [checkConstInst] at h
    | zero =>
      simp only [checkConstInst] at h
      cases hn : env.constArgs[vid]? with
      | none => simp [hn] at h
      | some n =>
        simp only [hn] at h
        cases hty : (ty == .Bool)
        · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h
          have hne : ty ≠ .Bool := fun heq => by subst heq; simp [BEq.beq, Ty.beq] at hty
          exact .varNonBool vid n ty e hne hn (checkIntConstExprOk_sound n ty e h)
        · simp only [hty, ↓reduceIte] at h
          have hty' : ty = .Bool := by
            cases ty <;> try (simp [BEq.beq, Ty.beq] at hty; done)
            rfl
          subst hty'
          rw [fastEqValueExpr_eq certEqFuel h]
          exact .varBool vid n hn
  | SizeOf pty =>
    simp only [checkConstInst] at h
    cases hr : resolveConstInt? T bundle env (.SizeOf pty) with
    | error _ => simp [hr] at h
    | ok sz =>
      simp only [hr] at h
      exact .sizeOf pty sz ty e hr (checkIntConstExprOk_sound sz ty e h)
  | AlignOf pty =>
    simp only [checkConstInst] at h
    cases hr : resolveConstInt? T bundle env (.AlignOf pty) with
    | error _ => simp [hr] at h
    | ok al =>
      simp only [hr] at h
      exact .alignOf pty al ty e hr (checkIntConstExprOk_sound al ty e h)
  | OffsetOf adtTy vIdx? fIdx =>
    simp only [checkConstInst] at h
    cases hr : resolveConstInt? T bundle env (.OffsetOf adtTy vIdx? fIdx) with
    | error _ => simp [hr] at h
    | ok off =>
      simp only [hr] at h
      exact .offsetOf adtTy vIdx? fIdx off ty e hr (checkIntConstExprOk_sound off ty e h)
  | FnPtr funId tArgs cArgs trArgs =>
    simp only [checkConstInst] at h
    cases hx : extractFnPointerName? e with
    | none => simp [hx] at h
    | some fnName =>
      simp only [hx, Bool.and_eq_true] at h
      exact .fnPtr funId tArgs cArgs trArgs ty fnName e
        (checkCalleeInst_sound T bundle prog tbl cert env false _ (some fnName) h.1)
        (checkFnPtrExprOk_sound fnName ty e h.2)
  | TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    simp only [checkConstInst] at h
    cases hx : extractFnPointerName? e with
    | none => simp [hx] at h
    | some fnName =>
      simp only [hx, Bool.and_eq_true] at h
      exact .traitFnPtr tr mid tArgs cArgs trArgs selfTy? ty fnName e
        (checkCalleeInst_sound T bundle prog tbl cert env false _ (some fnName) h.1)
        (checkFnPtrExprOk_sound fnName ty e h.2)
  | PtrNoProvenance addr =>
    simp only [checkConstInst] at h
    exact .ptrNoProv addr ty e (checkPtrNoProvExprOk_sound T addr ty e h)
  | GlobalRef declId tArgs cArgs =>
    simp only [checkConstInst, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨htls, hmk⟩, htbl⟩, heq⟩
    have htls' : (match bundle.globals.find? (·.id == declId) with
        | some g => g.isThreadLocal = false | none => true) := by
      cases hg : bundle.globals.find? (·.id == declId) with
      | none => trivial
      | some g => simp [hg] at htls; exact htls
    have hmk' : ty.metaKind = .None := pointerMetaKind_eq_of_beq hmk
    have htbl' : tbl.globalOfId declId = some ⟨mkName declId⟩ := by
      cases hl : tbl.globalOfId declId with
      | none => simp [hl] at htbl
      | some gn => simp only [hl] at htbl; rw [globalName_eq_of_beq htbl]
    rw [fastEqValueExpr_eq certEqFuel heq]
    exact .globalRef declId tArgs cArgs ty ⟨mkName declId⟩ htls' hmk' htbl' rfl
  | VTablePtr globalId tid tArgs cArgs trArgs =>
    simp only [checkConstInst] at h
    cases hts : tArgs.mapM (resolvePoly? T bundle env · true) with
    | error _ => simp [hts, Except.toOption] at h
    | ok rTys =>
      cases hcs : cArgs.mapM (resolveConstInt? T bundle env) with
      | error _ => simp [hts, hcs, Except.toOption] at h
      | ok mConsts =>
        cases htrs : trArgs.mapM (resolveTraitRef? T bundle env) with
        | error _ => simp [hts, hcs, htrs, Except.toOption] at h
        | ok rTrs =>
          simp only [hts, hcs, htrs, Except.toOption] at h
          cases hvt : tbl.vtOfKey { globalId, env := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs } } with
          | none => simp [hvt] at h
          | some vtName =>
            simp only [hvt, Bool.and_eq_true, Option.isSome_iff_exists] at h
            rcases h with ⟨⟨vt, hget⟩, heq⟩
            rw [fastEqValueExpr_eq certEqFuel heq]
            exact .vtablePtr globalId tid tArgs cArgs trArgs
              { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs } ty vtName vt
              ⟨rTys, mConsts, rTrs, hts, hcs, htrs, rfl⟩ hvt hget
  | TraitVTablePtr trId tid =>
    simp only [checkConstInst] at h
    cases htr : resolveTraitRef? T bundle env trId with
    | error _ => simp [htr] at h
    | ok rref =>
      cases rref with
      | Impl implId implTys implConsts implTrs =>
        simp only [htr] at h
        cases hti : findTraitImpl? bundle implId with
        | error _ => simp [hti] at h
        | ok timpl =>
          simp only [hti] at h
          cases hvg : timpl.vtableGlobalId with
          | some vtGid =>
            simp only [hvg] at h
            cases hvt : tbl.vtOfKey { globalId := vtGid, env := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } } with
            | none => simp [hvt] at h
            | some vtName =>
              simp only [hvt, Bool.and_eq_true, Option.isSome_iff_exists] at h
              rcases h with ⟨⟨vt, hget⟩, heq⟩
              rw [fastEqValueExpr_eq certEqFuel heq]
              exact .traitVtablePtrImpl trId tid implId
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } ty vtGid vtName vt
                htr ⟨timpl, hti, hvg⟩ hvt hget
          | none =>
            simp only [hvg] at h
            cases hvt : tbl.synthVtOf implId { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } with
            | none => simp [hvt] at h
            | some vtName =>
              simp only [hvt, Bool.and_eq_true, Option.isSome_iff_exists] at h
              rcases h with ⟨⟨vt, hget⟩, heq⟩
              rw [fastEqValueExpr_eq certEqFuel heq]
              exact .traitVtablePtrSynth trId tid implId
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } ty vtName vt
                htr ⟨timpl, hti, hvg⟩ hvt hget
      | _ => simp [htr] at h
  | TraitConst trId cid =>
    simp only [checkConstInst] at h
    cases htr : resolveTraitRef? T bundle env trId with
    | error _ => simp [htr] at h
    | ok rref =>
      cases rref with
      | Impl implId implTys implConsts implTrs =>
        simp only [htr] at h
        cases hti : findTraitImpl? bundle implId with
        | error _ => simp [hti] at h
        | ok timpl =>
          simp only [hti] at h
          cases hgc : timpl.consts.find? (fun p => p.1 == cid) with
          | none => simp [hgc] at h
          | some gref =>
            simp only [hgc] at h
            cases hgl : bundle.globals.find? (·.id == gref.2.declId) with
            | none => simp [hgl] at h
            | some g =>
              simp only [hgl] at h
              cases hby : g.bytes.isNone
              · simp only [hby, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
                rcases h with ⟨⟨hmk, htbl⟩, heq⟩
                have hmk' : ty.metaKind = .None := pointerMetaKind_eq_of_beq hmk
                have htbl' : tbl.globalOfId gref.2.declId = some ⟨mkName gref.2.declId⟩ := by
                  cases hl : tbl.globalOfId gref.2.declId with
                  | none => simp [hl] at htbl
                  | some gn => simp only [hl] at htbl; rw [globalName_eq_of_beq htbl]
                have hSome : g.bytes.isSome = true := by
                  cases hb : g.bytes <;> simp_all
                rw [fastEqValueExpr_eq certEqFuel heq]
                exact .traitConstGlobal trId cid ty gref.2.declId ⟨mkName gref.2.declId⟩
                  ⟨implId, implTys, implConsts, implTrs, timpl, gref, g,
                    htr, hti, hgc, hgl, hSome, rfl⟩ hmk' htbl' rfl
              · simp only [hby, ↓reduceIte] at h
                have hNone : g.bytes = none := by
                  cases hb : g.bytes <;> simp_all
                cases hpr : (!g.isLocal && g.isStdSizedTypeProp)
                · simp [hpr] at h
                · simp only [hpr, ↓reduceIte] at h
                  simp only [Bool.and_eq_true] at hpr
                  cases hev : evalSizedTypePropInt? T g.name implTys ty with
                  | none => simp [hev] at h
                  | some n =>
                    simp only [hev] at h
                    cases hty : (ty == .Bool)
                    · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h
                      have hne : ty ≠ .Bool := fun heq => by subst heq; simp [BEq.beq, Ty.beq] at hty
                      exact .traitConstEvalNonBool trId cid ty n e hne
                        ⟨implId, implTys, implConsts, implTrs, timpl, gref, g,
                          htr, hti, hgc, hgl, hNone, hpr.1, hpr.2, hev⟩
                        (checkIntConstExprOk_sound n ty e h)
                    · simp only [hty, ↓reduceIte] at h
                      have hty' : ty = .Bool := by
                        cases ty <;> try (simp [BEq.beq, Ty.beq] at hty; done)
                        rfl
                      subst hty'
                      rw [fastEqValueExpr_eq certEqFuel h]
                      exact .traitConstEvalBool trId cid n
                        ⟨implId, implTys, implConsts, implTrs, timpl, gref, g,
                          htr, hti, hgc, hgl, hNone, hpr.1, hpr.2, hev⟩
      | _ => simp [htr] at h
  | TypeId _ | Unsupported _ => simp [checkConstInst] at h

/-! ## Section 4: Untrusted Witness Synthesis + `PlaceInstCore` / `ValueInst` -/

private def synthCalleeFn? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (cert : MonoCert) (env : MonoEnv) (inStaticInit : Bool) (callee : PolyCallee) : Option FnName :=
  match (resolveCalleeFull? T bundle env callee).toOption with
  | some (.mono baseKey) =>
    if !inStaticInit then tbl.fnOfKey baseKey
    else
      (cert.fns.find? (fun (k, _, _) =>
        k.funId == baseKey.funId && fastEqMonoEnv certEqFuel k.env baseKey.env && k.inStaticInit)).map (·.2.1)
  | some (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) =>
    match (buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocTraitArgs dynNonSelfArgKey?).toOption with
    | some (cacheKey, none, _) => tbl.dynTrampoline cacheKey
    | _ => none
  | some (.builtinCopyClone isCloneFrom rSelf) => tbl.builtinCopyClone isCloneFrom rSelf
  | some (.staticGlobalGetter gid gTy) => tbl.staticGetter gid gTy
  | some (.staticInitAddr gid) => tbl.staticInitAddr gid inStaticInit
  | _ => none

private def synthConst? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (cert : MonoCert) (env : MonoEnv) (c : PolyConst) (expectedTy : Ty) : Option ValueExpr :=
  let mkInt (v : Int) : Option ValueExpr := match expectedTy with
    | .Int it => some (.Constant (.Int v) (.Int it))
    | .PatternedPrim (.Int it) _ => some (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.Int v) (.Int it)))
    | _ => none
  match c with
  | .Bool b => some (.Constant (.Bool b) .Bool)
  | .Int v _ => mkInt v
  | .Var 0 vid => env.constArgs[vid]?.bind fun n =>
    if expectedTy == .Bool then some (.Constant (.Bool (n != 0)) .Bool) else mkInt n
  | .SizeOf pty => (resolveConstInt? T bundle env (.SizeOf pty)).toOption.bind mkInt
  | .AlignOf pty => (resolveConstInt? T bundle env (.AlignOf pty)).toOption.bind mkInt
  | .OffsetOf adtTy vIdx? fIdx => (resolveConstInt? T bundle env (.OffsetOf adtTy vIdx? fIdx)).toOption.bind mkInt
  | .FnPtr fid tArgs cArgs trArgs =>
    (synthCalleeFn? T bundle tbl cert env false (.Fun { funId := fid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs })).bind fun fnName =>
      match expectedTy with
      | .Ptr .FnPtr => some (.Constant (.FnPointer fnName) expectedTy)
      | .PatternedPrim (.Ptr .FnPtr) _ => some (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.FnPointer fnName) (.Ptr .FnPtr)))
      | _ => none
  | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    (synthCalleeFn? T bundle tbl cert env false (.Trait tr mid tArgs cArgs trArgs selfTy?)).bind fun fnName =>
      match expectedTy with
      | .Ptr .FnPtr => some (.Constant (.FnPointer fnName) expectedTy)
      | .PatternedPrim (.Ptr .FnPtr) _ => some (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.FnPointer fnName) (.Ptr .FnPtr)))
      | _ => none
  | .PtrNoProvenance addr => match expectedTy with
    | .Ptr pt => some (.Constant (.PointerWithoutProvenance addr) (.Ptr pt))
    | .PatternedPrim (.Ptr pt) _ => some (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.PointerWithoutProvenance addr) (.Ptr pt)))
    | _ => none
  | .GlobalRef declId _ _ =>
    (tbl.globalOfId declId).map fun gn =>
      .Load (.Deref (.Constant (.GlobalPointer { name := gn, offset := Size.ZERO }) (.Ptr (.Raw .None))) expectedTy)
  | .VTablePtr globalId _ tArgs cArgs trArgs => do
    let rTys ← (tArgs.mapM (resolvePoly? T bundle env · true)).toOption
    let mConsts ← (cArgs.mapM (resolveConstInt? T bundle env)).toOption
    let rTrs ← (trArgs.mapM (resolveTraitRef? T bundle env)).toOption
    let vtName ← tbl.vtOfKey { globalId, env := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs } }
    some (.Constant (.VTablePointer vtName) expectedTy)
  | .TraitVTablePtr trId _ => do
    let .Impl implId implTys implConsts implTrs ← (resolveTraitRef? T bundle env trId).toOption | none
    let timpl ← (findTraitImpl? bundle implId).toOption
    let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
    let vtName ← match timpl.vtableGlobalId with
      | some vtGid => tbl.vtOfKey { globalId := vtGid, env := vtEnv }
      | none => tbl.synthVtOf implId vtEnv
    some (.Constant (.VTablePointer vtName) expectedTy)
  | .TraitConst trId cid => do
    let .Impl implId implTys _ _ ← (resolveTraitRef? T bundle env trId).toOption | none
    let timpl ← (findTraitImpl? bundle implId).toOption
    let (_, gref) ← timpl.consts.find? (·.1 == cid)
    let g ← bundle.globals.find? (·.id == gref.declId)
    if g.bytes.isNone then
      let n ← evalSizedTypePropInt? T g.name implTys expectedTy
      if expectedTy == .Bool then some (.Constant (.Bool (n != 0)) .Bool) else mkInt n
    else
      let gn ← tbl.globalOfId gref.declId
      some (.Load (.Deref (.Constant (.GlobalPointer { name := gn, offset := Size.ZERO }) (.Ptr (.Raw .None))) expectedTy))
  | _ => none

mutual
  private def synthPlaceFuel? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
      (cert : MonoCert) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
      (fuel : Nat) (allowPo : Bool) (p : PolyPlaceExpr) : Option PlaceExpr :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match p with
      | .Local id =>
        match promotedSubs.find? (·.1 == id) with
        | some (_, bufName, ptTy) =>
          some (.Deref (.Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))) ptTy)
        | none => some (.Local ⟨mkName id⟩)
      | .Global declId _ _ => do
        let g ← bundle.globals.find? (·.id == declId)
        let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
        let gty ← (resolvePolyTy? T bundle emptyEnv g.ty).toOption
        let gn ← tbl.globalOfId declId
        let thin := ValueExpr.Constant (.GlobalPointer { name := gn, offset := Size.ZERO }) (.Ptr (.Raw .None))
        match gty.metaKind with
        | .None => some (.Deref thin gty)
        | mk =>
          let pm ← g.ptrMetadata?
          let mv ← synthConst? T bundle tbl cert emptyEnv pm (mk.ty T)
          some (.Deref (.BinOp (.ConstructWidePointer (.Raw mk)) thin mv) gty)
      | .Deref operand pty => do
        let mo ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' operand
        let r ← (resolvePoly? T bundle env pty allowPo).toOption
        some (.Deref mo r.ty)
      | .Field root f => do
        let mr ← synthPlaceFuel? T bundle tbl cert env promotedSubs fuel' allowPo root
        some (.Field mr (Int.ofNat f))
      | .Index root idx => do
        let mr ← synthPlaceFuel? T bundle tbl cert env promotedSubs fuel' allowPo root
        let mi ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' idx
        some (.Index mr mi)
      | .Downcast root adtId vIdx => do
        let mr ← synthPlaceFuel? T bundle tbl cert env promotedSubs fuel' allowPo root
        let disc ← (variantDiscriminant? bundle adtId vIdx).toOption
        some (.Downcast mr disc)
  termination_by structural fuel

  private def synthValueListFuel? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
      (cert : MonoCert) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
      (fuel : Nat) (vs : List PolyValueExpr) : Option (List ValueExpr) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match vs with
      | [] => some []
      | v :: rest => do
        let mv ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' v
        let mvs ← synthValueListFuel? T bundle tbl cert env promotedSubs fuel' rest
        some (mv :: mvs)
  termination_by structural fuel

  private def synthValueFuel? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
      (cert : MonoCert) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
      (fuel : Nat) (v : PolyValueExpr) : Option ValueExpr :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match v with
      | .Constant c pty => do
        let mTy ← (resolvePolyTy? T bundle env pty).toOption
        match mTy, c with
        | .Enum variants _ _ _ _, .Int disc _ =>
          let var ← variants.get disc
          some (.Variant disc (.Tuple [] var.ty) mTy)
        | .Enum variants _ _ _ _, .Var 0 vid =>
          let disc ← env.constArgs[vid]?
          let var ← variants.get disc
          some (.Variant disc (.Tuple [] var.ty) mTy)
        | .Tuple [] _ _, .Int _ _ | .Tuple [] _ _, .Var _ _ =>
          some (.Tuple [] mTy)
        | _, _ => synthConst? T bundle tbl cert env c mTy
      | .Tuple es pty => do
        let mTy ← (resolvePolyTy? T bundle env pty).toOption
        let mes ← synthValueListFuel? T bundle tbl cert env promotedSubs fuel' es
        some (.Tuple mes mTy)
      | .Repeat val count pty => do
        let mTy ← (resolvePolyTy? T bundle env pty).toOption
        let n ← (resolveConstInt? T bundle env count).toOption
        let mv ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' val
        some (.Tuple (List.replicate n.toNat mv) mTy)
      | .Union f expr uty => do
        let mTy ← (resolvePolyTy? T bundle env uty).toOption
        let me ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' expr
        some (.Union (Int.ofNat f) me mTy)
      | .Variant adtId vIdx data enumTy => do
        let mEnumTy ← (resolvePolyTy? T bundle env enumTy).toOption
        let disc ← (variantDiscriminant? bundle adtId vIdx).toOption
        match mEnumTy with
        | .Enum variants _ _ _ _ =>
          let var ← variants.get disc
          match data with
          | .Tuple es _ =>
            let mes ← synthValueListFuel? T bundle tbl cert env promotedSubs fuel' es
            some (.Variant disc (.Tuple mes var.ty) mEnumTy)
          | _ =>
            let md ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' data
            some (.Variant disc md mEnumTy)
        | _ => none
      | .GetDiscriminant place placeTy? => do
        let mp ← synthPlaceFuel? T bundle tbl cert env promotedSubs fuel' false place
        match placeTy? with
        | none => some (.GetDiscriminant mp)
        | some ptId =>
          let mPt ← (resolvePolyTy? T bundle env ptId).toOption
          match mPt with
          | .Enum .. => some (.GetDiscriminant mp)
          | _ => some (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }))
      | .Load place => do
        let mp ← synthPlaceFuel? T bundle tbl cert env promotedSubs fuel' false place
        some (.Load mp)
      | .AddrOf target ptrTy => do
        let mp ← synthPlaceFuel? T bundle tbl cert env promotedSubs fuel' true target
        let mPtrTy ← (resolvePolyTy? T bundle env ptrTy).toOption
        match mPtrTy with
        | .Ptr pt => some (.AddrOf mp pt)
        | _ => none
      | .UnOp op operand => do
        let mo ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' operand
        (lowerUnOpExpr? T bundle env op mo).toOption
      | .BinOp op left right => do
        let ml ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' left
        let mr ← synthValueFuel? T bundle tbl cert env promotedSubs fuel' right
        (lowerBinOpExpr? T bundle env op ml mr).toOption
      | .SizeOf pty => do
        let sz ← (resolveConstInt? T bundle env (.SizeOf pty)).toOption
        some (.Constant (.Int sz) (.Int (IntType.usizeTy T)))
      | .AlignOf pty => do
        let al ← (resolveConstInt? T bundle env (.AlignOf pty)).toOption
        some (.Constant (.Int al) (.Int (IntType.usizeTy T)))
  termination_by structural fuel
end

def synthPlace? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (cert : MonoCert) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (allowPo : Bool) (p : PolyPlaceExpr) : Option PlaceExpr :=
  synthPlaceFuel? T bundle tbl cert env promotedSubs certEqFuel allowPo p

def synthValue? (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (cert : MonoCert) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (v : PolyValueExpr) : Option ValueExpr :=
  synthValueFuel? T bundle tbl cert env promotedSubs certEqFuel v

def checkPlacePoSafe (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localPolyTys : List (Nat × PolyTyId)) (allowPo : Bool) (p : PolyPlaceExpr) : Bool :=
  if !bundle.hasPointeeOnly then true
  else match p with
  | .Field root _ =>
    (match placeNominalKey? T bundle env localPolyTys root with
     | some rnk => !isPointeeOnlyNominalKey bundle rnk
     | none => true) &&
    (allowPo || match placeNominalKey? T bundle env localPolyTys p with
     | some nnk => !isPointeeOnlyNominalKey bundle nnk
     | none => true)
  | .Index _ _ =>
    allowPo || match placeNominalKey? T bundle env localPolyTys p with
    | some nnk => !isPointeeOnlyNominalKey bundle nnk
    | none => true
  | .Downcast root _ _ =>
    match placeNominalKey? T bundle env localPolyTys root with
    | some rnk => !isPointeeOnlyNominalKey bundle rnk
    | none => true
  | _ => true

theorem checkPlacePoSafe_sound (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localPolyTys : List (Nat × PolyTyId)) (allowPo : Bool) (p : PolyPlaceExpr)
    (h : checkPlacePoSafe T bundle env localPolyTys allowPo p = true) :
    PlacePoSafe T bundle env localPolyTys allowPo p := by
  unfold checkPlacePoSafe at h
  cases hpo : bundle.hasPointeeOnly
  · cases p <;> simp [PlacePoSafe, hpo]
  · simp only [hpo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases p with
    | Local _ | Global _ _ _ | Deref _ _ => exact trivial
    | Field root f =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      right
      refine ⟨?_, ?_⟩
      · cases hr : placeNominalKey? T bundle env localPolyTys root <;> simp_all
      · cases allowPo
        · right; cases hp : placeNominalKey? T bundle env localPolyTys (.Field root f) <;> simp_all
        · left; rfl
    | Index root idx =>
      simp only [Bool.or_eq_true] at h
      right
      cases allowPo
      · right; cases hp : placeNominalKey? T bundle env localPolyTys (.Index root idx) <;> simp_all
      · left; rfl
    | Downcast root adtId vIdx =>
      right
      cases hr : placeNominalKey? T bundle env localPolyTys root <;> simp_all

private def extractUnOpOperand? : PolyUnOp → ValueExpr → Option ValueExpr
  | .Int _, .UnOp (.Int _) mOperand => some mOperand
  | .BoolNot, .BinOp (.Rel .Eq) mOperand (.Constant (.Bool false) .Bool) => some mOperand
  | .Cast (.IntToInt _), .UnOp (.Cast (.IntToInt _)) mOperand => some mOperand
  | .Cast (.Transmute _), .UnOp (.Cast (.Transmute _)) mOperand => some mOperand
  | .Cast (.RawPtrCast _ _), .UnOp .GetThinPointer mOperand => some mOperand
  | .Cast (.RawPtrCast _ _), .UnOp (.Cast (.Transmute _)) mOperand => some mOperand
  | .GetThinPointer, .UnOp .GetThinPointer mOperand => some mOperand
  | .GetMetadata, .UnOp .GetMetadata mOperand => some mOperand
  | .GetUserMetadata _, .UnOp (.Cast (.Transmute _)) (.UnOp .GetMetadata mOperand) => some mOperand
  | .GetUserMetadata _, .UnOp .GetMetadata mOperand => some mOperand
  | .VTableMethodLookup _, .UnOp (.VTableMethodLookup _) mOperand => some mOperand
  | .ComputeSize _, .UnOp (.ComputeSize _) mOperand => some mOperand
  | .ComputeAlign _, .UnOp (.ComputeAlign _) mOperand => some mOperand
  | _, _ => none

private def extractBinOpOperands? : PolyBinOp → ValueExpr → Option (ValueExpr × ValueExpr)
  | .BoolXor, .BinOp (.Rel .Ne) l r => some (l, r)
  | .BoolBitAnd, .UnOp (.Cast (.Transmute .Bool)) (.BinOp (.Int .BitAnd) (.UnOp (.Cast (.Transmute _)) l) (.UnOp (.Cast (.Transmute _)) r)) =>
    some (l, r)
  | .BoolBitOr, .UnOp (.Cast (.Transmute .Bool)) (.BinOp (.Int .BitOr) (.UnOp (.Cast (.Transmute _)) l) (.UnOp (.Cast (.Transmute _)) r)) =>
    some (l, r)
  | .ConstructWidePointer _ true, .BinOp (.ConstructWidePointer _) l (.UnOp (.Cast (.Transmute (.Ptr (.VTablePtr _)))) r) =>
    some (l, r)
  | _, .BinOp _ l r => some (l, r)
  | _, _ => none

mutual
  def checkPlaceInstCoreFuel (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
      (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
      (fuel : Nat) (allowPo : Bool) (p : PolyPlaceExpr) (mp : PlaceExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p, mp with
      | .Local id, .Local nm =>
        promotedSubs.find? (·.1 == id) == none && nm == ⟨mkName id⟩
      | .Local id, .Deref (.Constant (.GlobalPointer { name := bufName, offset := off }) (.Ptr (.Raw .None))) ptTy =>
        match promotedSubs.find? (·.1 == id) with
        | some (_, bufName', ptTy') =>
          bufName == bufName' && off == Size.ZERO && fastEqTy certEqFuel ptTy ptTy'
        | none => false
      | .Global declId _ _, .Deref (.Constant (.GlobalPointer { name := gName, offset := off }) (.Ptr (.Raw .None))) gty =>
        match bundle.globals.find? (·.id == declId) with
        | none => false
        | some g =>
          !g.isThreadLocal &&
          match resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
          | .ok gty' =>
            gty'.metaKind == .None &&
            fastEqTy certEqFuel gty gty' &&
            (match tbl.globalOfId declId with | some gn => gn == ⟨mkName declId⟩ | none => false) &&
            gName == ⟨mkName declId⟩ && off == Size.ZERO
          | .error _ => false
      | .Global declId _ _, .Deref (.BinOp (.ConstructWidePointer (.Raw mk)) (.Constant (.GlobalPointer { name := gName, offset := off }) (.Ptr (.Raw .None))) metaVal) gty =>
        match bundle.globals.find? (·.id == declId) with
        | none => false
        | some g =>
          !g.isThreadLocal &&
          match resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty, g.ptrMetadata? with
          | .ok gty', some pm =>
            gty'.metaKind != .None &&
            mk == gty'.metaKind &&
            fastEqTy certEqFuel gty gty' &&
            (match tbl.globalOfId declId with | some gn => gn == ⟨mkName declId⟩ | none => false) &&
            gName == ⟨mkName declId⟩ && off == Size.ZERO &&
            checkConstInst T bundle prog tbl cert { tyArgs := [], constArgs := [], traitArgs := [] }
              pm (gty'.metaKind.ty T) metaVal
          | _, _ => false
      | .Deref operand pty, .Deref mOperand mTy =>
        checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' operand mOperand &&
        match (resolvePoly? T bundle env pty allowPo).map (·.ty) with
        | .ok ty' => fastEqTy certEqFuel mTy ty'
        | .error _ => false
      | .Field root field, .Field mRoot mField =>
        mField == Int.ofNat field &&
        checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' allowPo root mRoot &&
        checkPlacePoSafe T bundle env localPolyTys allowPo (.Field root field)
      | .Index root index, .Index mRoot mIdx =>
        checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' allowPo root mRoot &&
        checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' index mIdx &&
        checkPlacePoSafe T bundle env localPolyTys allowPo (.Index root index)
      | .Downcast root adtId variantIdx, .Downcast mRoot disc =>
        checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' allowPo root mRoot &&
        checkPlacePoSafe T bundle env localPolyTys allowPo (.Downcast root adtId variantIdx) &&
        match variantDiscriminant? bundle adtId variantIdx with
        | .ok d => disc == d
        | .error _ => false
      | _, _ => false
  termination_by structural fuel

  def checkValueListInstFuel (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
      (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
      (fuel : Nat) (vs : List PolyValueExpr) (mvs : List ValueExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match vs, mvs with
      | [], [] => true
      | v :: rest, mv :: mrest =>
        checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' v mv &&
        checkValueListInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' rest mrest
      | _, _ => false
  termination_by structural fuel

  def checkValueInstFuel (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
      (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
      (fuel : Nat) (v : PolyValueExpr) (mv : ValueExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match v with
      | .Constant c pty =>
        match resolvePolyTy? T bundle env pty with
        | .error _ => false
        | .ok mTy =>
          match mTy, c with
          | .Enum variants dt d sz al, .Int disc _ =>
            match variants.get disc with
            | some var =>
              fastEqValueExpr certEqFuel mv (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al))
            | none => false
          | .Enum variants dt d sz al, .Var 0 vid =>
            match env.constArgs[vid]? with
            | some disc =>
              match variants.get disc with
              | some var =>
                fastEqValueExpr certEqFuel mv (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al))
              | none => false
            | none => false
          | .Enum .., .Var (_ + 1) _ => false
          | .Tuple [] hl ut, .Int _ _ | .Tuple [] hl ut, .Var _ _ =>
            fastEqValueExpr certEqFuel mv (.Tuple [] (.Tuple [] hl ut))
          | _, _ => checkConstInst T bundle prog tbl cert env c mTy mv
      | .Tuple elems pty =>
        match mv with
        | .Tuple mElems mTy =>
          match resolvePolyTy? T bundle env pty with
          | .ok ty' =>
            fastEqTy certEqFuel mTy ty' &&
            checkValueListInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' elems mElems
          | .error _ => false
        | _ => false
      | .Repeat val count pty =>
        match mv with
        | .Tuple mElems mTy =>
          match resolvePolyTy? T bundle env pty, resolveConstInt? T bundle env count with
          | .ok ty', .ok n =>
            fastEqTy certEqFuel mTy ty' &&
            decide (0 ≤ n) &&
            match mElems with
            | mVal :: _ =>
              checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' val mVal &&
              fastEqList (fastEqValueExpr certEqFuel) mElems (List.replicate n.toNat mVal)
            | [] =>
              n.toNat == 0 &&
              match synthValue? T bundle tbl cert env promotedSubs val with
              | some mVal => checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' val mVal
              | none => false
          | _, _ => false
        | _ => false
      | .Union field expr unionTy =>
        match mv with
        | .Union mField mExpr mTy =>
          mField == Int.ofNat field &&
          match resolvePolyTy? T bundle env unionTy with
          | .ok ty' =>
            fastEqTy certEqFuel mTy ty' &&
            checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' expr mExpr
          | .error _ => false
        | _ => false
      | .Variant adtId variantIdx data enumTy =>
        match mv with
        | .Variant disc mData mEnumTy =>
          match resolvePolyTy? T bundle env enumTy, variantDiscriminant? bundle adtId variantIdx with
          | .ok mEnumTy', .ok disc' =>
            disc == disc' &&
            fastEqTy certEqFuel mEnumTy mEnumTy' &&
            match mEnumTy' with
            | .Enum variants _ _ _ _ =>
              match variants.get disc' with
              | none => false
              | some var =>
                match data, mData with
                | .Tuple elems _, .Tuple mElems variantTy =>
                  fastEqTy certEqFuel variantTy var.ty &&
                  checkValueListInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' elems mElems
                | .Tuple _ _, _ => false
                | _, _ => checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' data mData
            | _ => false
          | _, _ => false
        | _ => false
      | .GetDiscriminant place placeTy? =>
        match placeTy?, mv with
        | none, .GetDiscriminant mPlace =>
          checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' false place mPlace
        | some ptId, .GetDiscriminant mPlace =>
          match resolvePolyTy? T bundle env ptId with
          | .ok (.Enum ..) =>
            checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' false place mPlace
          | _ => false
        | some ptId, .Constant (.Int 0) (.Int it) =>
          it == { signed := .Unsigned, size := ⟨1⟩ } &&
          match resolvePolyTy? T bundle env ptId with
          | .ok mPt =>
            (match mPt with | .Enum .. => false | _ => true) &&
            match synthPlace? T bundle tbl cert env promotedSubs false place with
            | some mPlace => checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' false place mPlace
            | none => false
          | .error _ => false
        | _, _ => false
      | .Load place =>
        match mv with
        | .Load mPlace => checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' false place mPlace
        | _ => false
      | .AddrOf target ptrTy =>
        match mv with
        | .AddrOf mTarget pt =>
          checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' true target mTarget &&
          match resolvePolyTy? T bundle env ptrTy with
          | .ok ty' => fastEqTy certEqFuel ty' (.Ptr pt)
          | .error _ => false
        | _ => false
      | .UnOp op operand =>
        match extractUnOpOperand? op mv with
        | none => false
        | some mOperand =>
          checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' operand mOperand &&
          match lowerUnOpExpr? T bundle env op mOperand with
          | .ok res => fastEqValueExpr certEqFuel res mv
          | .error _ => false
      | .BinOp op left right =>
        match extractBinOpOperands? op mv with
        | none => false
        | some (mLeft, mRight) =>
          checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' left mLeft &&
          checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel' right mRight &&
          match lowerBinOpExpr? T bundle env op mLeft mRight with
          | .ok res => fastEqValueExpr certEqFuel res mv
          | .error _ => false
      | .SizeOf pty =>
        match mv with
        | .Constant (.Int sz) (.Int usizeIt) =>
          match resolveConstInt? T bundle env (.SizeOf pty) with
          | .ok sz' =>
            sz == sz' && usizeIt == IntType.usizeTy T && usizeIt.canRepresent sz'
          | .error _ => false
        | _ => false
      | .AlignOf pty =>
        match mv with
        | .Constant (.Int al) (.Int usizeIt) =>
          match resolveConstInt? T bundle env (.AlignOf pty) with
          | .ok al' =>
            al == al' && usizeIt == IntType.usizeTy T && usizeIt.canRepresent al'
          | .error _ => false
        | _ => false
  termination_by structural fuel
end

def checkPlaceInstCore (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (allowPo : Bool) (p : PolyPlaceExpr) (mp : PlaceExpr) : Bool :=
  checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys certEqFuel allowPo p mp

def checkValueListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (vs : List PolyValueExpr) (mvs : List ValueExpr) : Bool :=
  checkValueListInstFuel T bundle prog tbl cert env promotedSubs localPolyTys certEqFuel vs mvs

def checkValueInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (v : PolyValueExpr) (mv : ValueExpr) : Bool :=
  checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys certEqFuel v mv

private theorem checkPlaceValueFuel_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (fuel : Nat) :
    (∀ (allowPo : Bool) (p : PolyPlaceExpr) (mp : PlaceExpr),
      checkPlaceInstCoreFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel allowPo p mp = true →
      PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo p mp) ∧
    (∀ (vs : List PolyValueExpr) (mvs : List ValueExpr),
      checkValueListInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel vs mvs = true →
      ValueListInst T bundle prog tbl env promotedSubs localPolyTys vs mvs) ∧
    (∀ (v : PolyValueExpr) (mv : ValueExpr),
      checkValueInstFuel T bundle prog tbl cert env promotedSubs localPolyTys fuel v mv = true →
      ValueInst T bundle prog tbl env promotedSubs localPolyTys v mv) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ h; simp [checkPlaceInstCoreFuel] at h
    · intro _ _ h; simp [checkValueListInstFuel] at h
    · intro _ _ h; simp [checkValueInstFuel] at h
  | succ fuel ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro allowPo p mp h
      cases p with
      | Local id =>
        cases mp with
        | Local nm =>
          simp only [checkPlaceInstCoreFuel, Bool.and_eq_true] at h
          have hnone : promotedSubs.find? (·.1 == id) = none := by
            cases hf : promotedSubs.find? (·.1 == id)
            · rfl
            · rw [hf] at h; simp at h
          rw [localName_eq_of_beq h.2]
          exact .local id hnone
        | Deref operand ty =>
          cases operand <;> try (simp [checkPlaceInstCoreFuel] at h; done)
          rename_i c ptrTy
          cases c <;> cases ptrTy <;> try (simp [checkPlaceInstCoreFuel] at h; done)
          rename_i rel pt
          cases rel with | mk bufName off =>
          cases pt with
          | Raw mk =>
            cases mk with
            | None =>
              simp only [checkPlaceInstCoreFuel] at h
              cases hf : promotedSubs.find? (·.1 == id) with
              | none => simp [hf] at h
              | some sub =>
                rcases sub with ⟨id', bufName', ptTy'⟩
                simp only [hf, Bool.and_eq_true] at h
                have hid : id' = id := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ hf).2
                rw [hid] at hf
                rw [globalName_eq_of_beq h.1.1, size_eq_of_beq h.1.2, fastEqTy_eq certEqFuel h.2]
                exact .localPromoted id bufName' ptTy' hf
            | _ => simp [checkPlaceInstCoreFuel] at h
          | _ => simp [checkPlaceInstCoreFuel] at h
        | _ => simp [checkPlaceInstCoreFuel] at h
      | Global declId tArgs cArgs =>
        cases mp with
        | Deref ptr gty =>
          cases ptr with
          | Constant c ptrTy =>
            cases c <;> cases ptrTy <;> try (simp [checkPlaceInstCoreFuel] at h; done)
            rename_i rel pt
            cases rel with | mk gName off =>
            cases pt with
            | Raw mk =>
              cases mk with
              | None =>
                simp only [checkPlaceInstCoreFuel] at h
                cases hg : bundle.globals.find? (·.id == declId) with
                | none => simp [hg] at h
                | some g =>
                  simp only [hg, Bool.and_eq_true] at h
                  rcases h with ⟨hnotTls, hrest⟩
                  cases hr : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
                  | error _ => simp [hr] at hrest
                  | ok gty' =>
                    simp only [hr, Bool.and_eq_true] at hrest
                    rcases hrest with ⟨⟨⟨⟨hmk, hgty⟩, htbl⟩, hgn⟩, hoff⟩
                    have hnotTls' : g.isThreadLocal = false := by
                      cases htl : g.isThreadLocal <;> simp_all
                    have hmk' := pointerMetaKind_eq_of_beq hmk
                    have hgty' := fastEqTy_eq certEqFuel hgty
                    have htbl' : tbl.globalOfId declId = some ⟨mkName declId⟩ := by
                      cases hl : tbl.globalOfId declId with
                      | none => simp [hl] at htbl
                      | some gn => simp only [hl] at htbl; rw [globalName_eq_of_beq htbl]
                    rw [globalName_eq_of_beq hgn, size_eq_of_beq hoff, hgty']
                    exact .global declId tArgs cArgs g gty' ⟨mkName declId⟩ hg hnotTls' hr hmk' htbl' rfl
              | _ => simp [checkPlaceInstCoreFuel] at h
            | _ => simp [checkPlaceInstCoreFuel] at h
          | BinOp op lhs metaVal =>
            cases op <;> cases lhs <;> try (simp [checkPlaceInstCoreFuel] at h; done)
            rename_i pt c ptrTy
            cases pt <;> cases c <;> cases ptrTy <;> try (simp [checkPlaceInstCoreFuel] at h; done)
            rename_i mk rel pt'
            cases rel with | mk gName off =>
            cases pt' with
            | Raw mk' =>
              cases mk' with
              | None =>
                simp only [checkPlaceInstCoreFuel] at h
                cases hg : bundle.globals.find? (·.id == declId) with
                | none => simp [hg] at h
                | some g =>
                  simp only [hg, Bool.and_eq_true] at h
                  rcases h with ⟨hnotTls, hrest⟩
                  cases hr : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
                  | error _ => simp [hr] at hrest
                  | ok gty' =>
                    cases hpm : g.ptrMetadata? with
                    | none => simp [hr, hpm] at hrest
                    | some pm =>
                      simp only [hr, hpm, Bool.and_eq_true] at hrest
                      rcases hrest with ⟨⟨⟨⟨⟨⟨hmkNe, hmk⟩, hgty⟩, htbl⟩, hgn⟩, hoff⟩, hmeta⟩
                      have hnotTls' : g.isThreadLocal = false := by
                        cases htl : g.isThreadLocal <;> simp_all
                      have hmkNe' : gty'.metaKind ≠ .None := by
                        intro heq; rw [heq] at hmkNe; exact Bool.noConfusion hmkNe
                      have hmk' := pointerMetaKind_eq_of_beq hmk
                      have hgty' := fastEqTy_eq certEqFuel hgty
                      have htbl' : tbl.globalOfId declId = some ⟨mkName declId⟩ := by
                        cases hl : tbl.globalOfId declId with
                        | none => simp [hl] at htbl
                        | some gn => simp only [hl] at htbl; rw [globalName_eq_of_beq htbl]
                      rw [hmk', globalName_eq_of_beq hgn, size_eq_of_beq hoff, hgty']
                      exact .globalWide declId tArgs cArgs g gty' ⟨mkName declId⟩ pm metaVal
                        hg hnotTls' hr hmkNe' hpm
                        (checkConstInst_sound T bundle prog tbl cert _ pm (gty'.metaKind.ty T) metaVal hmeta)
                        htbl' rfl
              | _ => simp [checkPlaceInstCoreFuel] at h
            | _ => simp [checkPlaceInstCoreFuel] at h
          | _ => simp [checkPlaceInstCoreFuel] at h
        | _ => simp [checkPlaceInstCoreFuel] at h
      | Deref operand pty =>
        cases mp with
        | Deref mOperand mTy =>
          simp only [checkPlaceInstCoreFuel, Bool.and_eq_true] at h
          cases hres : (resolvePoly? T bundle env pty allowPo).map (·.ty) with
          | error _ => simp [hres] at h
          | ok ty' =>
            simp only [hres] at h
            rw [fastEqTy_eq certEqFuel h.2]
            exact .deref operand pty mOperand ty' (ih.2.2 operand mOperand h.1) hres
        | _ => simp [checkPlaceInstCoreFuel] at h
      | Field root field =>
        cases mp with
        | Field mRoot mField =>
          simp only [checkPlaceInstCoreFuel, Bool.and_eq_true] at h
          have hmf : mField = Int.ofNat field := beq_iff_eq.mp h.1.1
          subst hmf
          exact .field root field mRoot (ih.1 allowPo root mRoot h.1.2)
            (checkPlacePoSafe_sound T bundle env localPolyTys allowPo (.Field root field) h.2)
        | _ => simp [checkPlaceInstCoreFuel] at h
      | Index root index =>
        cases mp with
        | Index mRoot mIdx =>
          simp only [checkPlaceInstCoreFuel, Bool.and_eq_true] at h
          exact .index root index mRoot mIdx (ih.1 allowPo root mRoot h.1.1) (ih.2.2 index mIdx h.1.2)
            (checkPlacePoSafe_sound T bundle env localPolyTys allowPo (.Index root index) h.2)
        | _ => simp [checkPlaceInstCoreFuel] at h
      | Downcast root adtId variantIdx =>
        cases mp with
        | Downcast mRoot disc =>
          simp only [checkPlaceInstCoreFuel, Bool.and_eq_true] at h
          cases hvd : variantDiscriminant? bundle adtId variantIdx with
          | error _ => simp [hvd] at h
          | ok d =>
            simp only [hvd] at h
            have hd : disc = d := beq_iff_eq.mp h.2
            subst hd
            exact .downcast root adtId variantIdx mRoot disc (ih.1 allowPo root mRoot h.1.1)
              (checkPlacePoSafe_sound T bundle env localPolyTys allowPo (.Downcast root adtId variantIdx) h.1.2)
              hvd
        | _ => simp [checkPlaceInstCoreFuel] at h
    · intro vs mvs h
      cases vs with
      | nil =>
        cases mvs with
        | nil => exact .nil
        | cons _ _ => simp [checkValueListInstFuel] at h
      | cons v rest =>
        cases mvs with
        | nil => simp [checkValueListInstFuel] at h
        | cons mv mrest =>
          simp only [checkValueListInstFuel, Bool.and_eq_true] at h
          exact .cons v rest mv mrest (ih.2.2 v mv h.1) (ih.2.1 rest mrest h.2)
    · intro v mv h
      cases v with
      | Constant c pty =>
        simp only [checkValueInstFuel] at h
        cases hm : resolvePolyTy? T bundle env pty with
        | error _ => simp [hm] at h
        | ok mTy =>
          simp only [hm] at h
          have fallback : checkConstInst T bundle prog tbl cert env c mTy mv = true →
              (((∀ variants dt d sz al, mTy ≠ .Enum variants dt d sz al) ∧
                (∀ hl ut, mTy ≠ .Tuple [] hl ut)) ∨
               ((∀ v it, c ≠ .Int v it) ∧ (∀ depth vid, c ≠ .Var depth vid))) →
              ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Constant c pty) mv :=
            fun hc hcond => .constant c pty mTy mv hm hcond
              (checkConstInst_sound T bundle prog tbl cert env c mTy mv hc)
          cases mTy with
          | Enum variants dt d sz al =>
            cases c with
            | Int disc it =>
              simp only [] at h
              cases hvg : variants.get disc with
              | none => simp [hvg] at h
              | some var =>
                simp only [hvg] at h
                rw [fastEqValueExpr_eq certEqFuel h]
                exact .constantEnumInt disc it pty variants dt d sz al var hm hvg
            | Var depth vid =>
              cases depth with
              | succ _ => simp at h
              | zero =>
                simp only [] at h
                cases hca : env.constArgs[vid]? with
                | none => simp [hca] at h
                | some disc =>
                  simp only [hca] at h
                  cases hvg : variants.get disc with
                  | none => simp [hvg] at h
                  | some var =>
                    simp only [hvg] at h
                    rw [fastEqValueExpr_eq certEqFuel h]
                    exact .constantEnumVar vid disc pty variants dt d sz al var hm hca hvg
            | _ =>
              exact fallback h (Or.inr ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩)
          | Tuple fields hl ut =>
            cases fields with
            | nil =>
              cases c with
              | Int val it =>
                rw [fastEqValueExpr_eq certEqFuel h]
                exact .constantUnitInt val it pty hl ut hm
              | Var depth vid =>
                rw [fastEqValueExpr_eq certEqFuel h]
                exact .constantUnitVar depth vid pty hl ut hm
              | _ =>
                exact fallback h (Or.inr ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩)
            | cons hd tl =>
              exact fallback h (Or.inl ⟨(fun _ _ _ _ _ heq => nomatch heq), (fun _ _ heq => nomatch heq)⟩)
          | _ =>
            exact fallback h (Or.inl ⟨(fun _ _ _ _ _ heq => nomatch heq), (fun _ _ heq => nomatch heq)⟩)
      | Tuple elems pty =>
        cases mv with
        | Tuple mElems mTy =>
          simp only [checkValueInstFuel] at h
          cases hm : resolvePolyTy? T bundle env pty with
          | error _ => simp [hm] at h
          | ok ty' =>
            simp only [hm, Bool.and_eq_true] at h
            rw [fastEqTy_eq certEqFuel h.1]
            exact .tuple elems pty mElems ty' hm (ih.2.1 elems mElems h.2)
        | _ => simp [checkValueInstFuel] at h
      | Repeat val count pty =>
        cases mv with
        | Tuple mElems mTy =>
          simp only [checkValueInstFuel] at h
          cases hm : resolvePolyTy? T bundle env pty with
          | error _ => simp [hm] at h
          | ok ty' =>
            cases hc : resolveConstInt? T bundle env count with
            | error _ => simp [hm, hc] at h
            | ok n =>
              simp only [hm, hc, Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨⟨hty, hn⟩, hrest⟩
              rw [fastEqTy_eq certEqFuel hty]
              cases mElems with
              | nil =>
                simp only [Bool.and_eq_true] at hrest
                have hn0 : n.toNat = 0 := beq_iff_eq.mp hrest.1
                cases hs : synthValue? T bundle tbl cert env promotedSubs val with
                | none => simp [hs] at hrest
                | some mVal =>
                  simp only [hs] at hrest
                  have hv := ih.2.2 val mVal hrest.2
                  have hnil : ([] : List ValueExpr) = List.replicate n.toNat mVal := by simp [hn0]
                  rw [hnil]
                  exact .repeat val count pty mVal n ty' hm hc hn hv
              | cons mVal mRest =>
                simp only [Bool.and_eq_true] at hrest
                have hv := ih.2.2 val mVal hrest.1
                have hrep := fastEqList_eq _ (fun _ _ hx => fastEqValueExpr_eq certEqFuel hx) hrest.2
                rw [hrep]
                exact .repeat val count pty mVal n ty' hm hc hn hv
        | _ => simp [checkValueInstFuel] at h
      | Union field expr unionTy =>
        cases mv with
        | Union mField mExpr mTy =>
          simp only [checkValueInstFuel, Bool.and_eq_true] at h
          have hmf : mField = Int.ofNat field := beq_iff_eq.mp h.1
          subst hmf
          cases hm : resolvePolyTy? T bundle env unionTy with
          | error _ => simp [hm] at h
          | ok ty' =>
            simp only [hm, Bool.and_eq_true] at h
            rw [fastEqTy_eq certEqFuel h.2.1]
            exact .union field expr unionTy mExpr ty' hm (ih.2.2 expr mExpr h.2.2)
        | _ => simp [checkValueInstFuel] at h
      | Variant adtId variantIdx data enumTy =>
        cases mv with
        | Variant disc mData mEnumTy =>
          simp only [checkValueInstFuel] at h
          cases hm : resolvePolyTy? T bundle env enumTy with
          | error _ => simp [hm] at h
          | ok mEnumTy' =>
            cases hvd : variantDiscriminant? bundle adtId variantIdx with
            | error _ => simp [hm, hvd] at h
            | ok disc' =>
              simp only [hm, hvd, Bool.and_eq_true] at h
              rcases h with ⟨⟨hd, hty⟩, hrest⟩
              have hd' : disc = disc' := beq_iff_eq.mp hd
              subst hd'
              rw [fastEqTy_eq certEqFuel hty]
              cases mEnumTy' with
              | Enum variants dt d sz al =>
                simp only [] at hrest
                cases hvg : variants.get disc with
                | none => simp [hvg] at hrest
                | some var =>
                  simp only [hvg] at hrest
                  cases data with
                  | Tuple elems pty =>
                    cases mData with
                    | Tuple mElems variantTy =>
                      simp only [Bool.and_eq_true] at hrest
                      rw [fastEqTy_eq certEqFuel hrest.1]
                      exact .variantTuple adtId variantIdx elems enumTy pty _ var.ty disc mElems
                        hm hvd ⟨variants, dt, d, sz, al, var, rfl, hvg, rfl⟩
                        (ih.2.1 elems mElems hrest.2)
                    | _ => simp at hrest
                  | _ =>
                    exact .variantOther adtId variantIdx _ enumTy _ disc mData
                      (fun _ _ heq => nomatch heq) hm hvd
                      ⟨variants, dt, d, sz, al, var, rfl, hvg⟩ (ih.2.2 _ mData hrest)
              | _ => simp at hrest
        | _ => simp [checkValueInstFuel] at h
      | GetDiscriminant place placeTy? =>
        cases placeTy? with
        | none =>
          cases mv with
          | GetDiscriminant mPlace =>
            simp only [checkValueInstFuel] at h
            exact .getDiscriminant place none mPlace (ih.1 false place mPlace h) (Or.inl rfl)
          | _ => simp [checkValueInstFuel] at h
        | some ptId =>
          cases mv with
          | GetDiscriminant mPlace =>
            simp only [checkValueInstFuel] at h
            cases hm : resolvePolyTy? T bundle env ptId with
            | error _ => simp [hm] at h
            | ok mPt =>
              cases mPt with
              | Enum variants dt d sz al =>
                simp only [hm] at h
                exact .getDiscriminant place (some ptId) mPlace (ih.1 false place mPlace h)
                  (Or.inr ⟨ptId, variants, dt, d, sz, al, rfl, hm⟩)
              | _ => simp [hm] at h
          | Constant c ty =>
            cases c <;> cases ty <;> try (simp [checkValueInstFuel] at h; done)
            rename_i val it
            by_cases hval0 : val = 0
            · subst hval0
              simp only [checkValueInstFuel, Bool.and_eq_true] at h
              rcases h with ⟨hit, hrest⟩
              rw [intType_eq_of_beq hit]
              cases hm : resolvePolyTy? T bundle env ptId with
              | error _ => simp [hm] at hrest
              | ok mPt =>
                simp only [hm, Bool.and_eq_true] at hrest
                have hnonEnum : ∀ variants dt d sz al, mPt ≠ .Enum variants dt d sz al := by
                  intro variants dt d sz al heq
                  rw [heq] at hrest; simp at hrest
                cases hs : synthPlace? T bundle tbl cert env promotedSubs false place with
                | none => simp [hs] at hrest
                | some mPlace =>
                  simp only [hs] at hrest
                  exact .getDiscriminantNonEnum place ptId mPt mPlace
                    (ih.1 false place mPlace hrest.2) hm hnonEnum
            · cases val with
              | ofNat n =>
                cases n with
                | zero => exact absurd rfl hval0
                | succ _ => simp only [checkValueInstFuel] at h; exact Bool.noConfusion h
              | negSucc _ => simp only [checkValueInstFuel] at h; exact Bool.noConfusion h
          | _ => simp [checkValueInstFuel] at h
      | Load place =>
        cases mv with
        | Load mPlace =>
          simp only [checkValueInstFuel] at h
          exact .load place mPlace (ih.1 false place mPlace h)
        | _ => simp [checkValueInstFuel] at h
      | AddrOf target ptrTy =>
        cases mv with
        | AddrOf mTarget pt =>
          simp only [checkValueInstFuel, Bool.and_eq_true] at h
          cases hm : resolvePolyTy? T bundle env ptrTy with
          | error _ => simp [hm] at h
          | ok ty' =>
            simp only [hm] at h
            rw [fastEqTy_eq certEqFuel h.2] at hm
            exact .addrOf target ptrTy mTarget pt (ih.1 true target mTarget h.1) hm
        | _ => simp [checkValueInstFuel] at h
      | UnOp op operand =>
        simp only [checkValueInstFuel] at h
        cases hx : extractUnOpOperand? op mv with
        | none => simp [hx] at h
        | some mOperand =>
          simp only [hx, Bool.and_eq_true] at h
          cases hl : lowerUnOpExpr? T bundle env op mOperand with
          | error _ => simp [hl] at h
          | ok res =>
            simp only [hl] at h
            rw [← fastEqValueExpr_eq certEqFuel h.2]
            exact .unOp op operand mOperand res (ih.2.2 operand mOperand h.1) hl
      | BinOp op left right =>
        simp only [checkValueInstFuel] at h
        cases hx : extractBinOpOperands? op mv with
        | none => simp [hx] at h
        | some lr =>
          rcases lr with ⟨mLeft, mRight⟩
          simp only [hx, Bool.and_eq_true] at h
          cases hl : lowerBinOpExpr? T bundle env op mLeft mRight with
          | error _ => simp [hl] at h
          | ok res =>
            simp only [hl] at h
            rw [← fastEqValueExpr_eq certEqFuel h.2]
            exact .binOp op left right mLeft mRight res
              (ih.2.2 left mLeft h.1.1) (ih.2.2 right mRight h.1.2) hl
      | SizeOf pty =>
        cases mv with
        | Constant c ty =>
          cases c <;> cases ty <;> try (simp [checkValueInstFuel] at h; done)
          rename_i sz usizeIt
          simp only [checkValueInstFuel] at h
          cases hr : resolveConstInt? T bundle env (.SizeOf pty) with
          | error _ => simp [hr] at h
          | ok sz' =>
            simp only [hr, Bool.and_eq_true] at h
            have hsz : sz = sz' := beq_iff_eq.mp h.1.1
            have hit' := intType_eq_of_beq h.1.2
            subst hsz; subst hit'
            exact .sizeOf pty sz (IntType.usizeTy T) hr rfl h.2
        | _ => simp [checkValueInstFuel] at h
      | AlignOf pty =>
        cases mv with
        | Constant c ty =>
          cases c <;> cases ty <;> try (simp [checkValueInstFuel] at h; done)
          rename_i al usizeIt
          simp only [checkValueInstFuel] at h
          cases hr : resolveConstInt? T bundle env (.AlignOf pty) with
          | error _ => simp [hr] at h
          | ok al' =>
            simp only [hr, Bool.and_eq_true] at h
            have hal : al = al' := beq_iff_eq.mp h.1.1
            have hit' := intType_eq_of_beq h.1.2
            subst hal; subst hit'
            exact .alignOf pty al (IntType.usizeTy T) hr rfl h.2
        | _ => simp [checkValueInstFuel] at h

theorem checkPlaceInstCore_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (allowPo : Bool) (p : PolyPlaceExpr) (mp : PlaceExpr)
    (h : checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys allowPo p mp = true) :
    PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo p mp :=
  (checkPlaceValueFuel_sound T bundle prog tbl cert env promotedSubs localPolyTys certEqFuel).1 allowPo p mp h

theorem checkValueListInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (vs : List PolyValueExpr) (mvs : List ValueExpr)
    (h : checkValueListInst T bundle prog tbl cert env promotedSubs localPolyTys vs mvs = true) :
    ValueListInst T bundle prog tbl env promotedSubs localPolyTys vs mvs :=
  (checkPlaceValueFuel_sound T bundle prog tbl cert env promotedSubs localPolyTys certEqFuel).2.1 vs mvs h

theorem checkValueInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (v : PolyValueExpr) (mv : ValueExpr)
    (h : checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys v mv = true) :
    ValueInst T bundle prog tbl env promotedSubs localPolyTys v mv :=
  (checkPlaceValueFuel_sound T bundle prog tbl cert env promotedSubs localPolyTys certEqFuel).2.2 v mv h


end MiniRust.Poly
