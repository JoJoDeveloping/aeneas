import MiniRustSpec.Lang.Step.Expressions

namespace MiniRust

open Specr

namespace GlobalEnv

/-- Store a typed value into `place`, checking alignment (`spec/lang/step/statements.md`). -/
def placeStore {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem : ConcurrentMemory M)
    (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    ResultPanicM (ConcurrentMemory M) := do
  if !place.aligned then
    throwUb "storing to a place based on a misaligned pointer"
  self.typedStore mem place.ptr.thin_pointer val ty Align.ONE .None

end GlobalEnv

namespace ThreadExec

def placeStore {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    ResultPanicM (ThreadExec M) := do
  let mem' ← env.placeStore self.mem place val ty
  return { self with mem := mem' }

mutual
  /-- Recursively validate and retag all pointers within a `Value` on `ThreadExec M` (`spec/lang/step/statements.md`). -/
  def retagVal {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
      (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool) :
      ResultPanicM (Value inst.Provenance × ThreadExec M) := do
    match val, ty with
    | .Int _, _ | .Bool _, _ | .Union _, _ => return (val, self)
    | .Ptr ptr, .Ptr ptr_type =>
      let lookup := env.vtableLookup
      let (newPtr, self') ← self.mutateCurFrame fun frame mem => do
        let (ptr', mem', extra') ← mem.retagPtr frame.extra ptr ptr_type fn_entry frame.func.implicit_writes lookup
        return (ptr', { frame with extra := extra' }, mem')
      return (.Ptr newPtr, self')
    | v, .PatternedPrim innerTy _ =>
      retagVal self env v innerTy fn_entry
    | .Tuple vals, .Tuple sized_fields _ _ =>
      let (vals', self') ← retagTupleFields self env vals sized_fields fn_entry
      return (.Tuple vals', self')
    | .Tuple vals, .Array elem _ =>
      let (vals', self') ← retagArrayVals self env vals elem fn_entry
      return (.Tuple vals', self')
    | .Variant discriminant data, .Enum variants _ _ _ _ =>
      match hvar : variants.get discriminant with
      | none => liftM (specPanic "Map::index_at: missing key")
      | some ⟨vty, _vtagger⟩ =>
        have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
        let (data', self') ← retagVal self env data vty fn_entry
        return (.Variant discriminant data', self')
    | _, _ => liftM (specPanic "this value does not have that type")
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  /-- Retag tuple fields left-to-right for `retagVal`. -/
  def retagTupleFields {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M) :
      List (Value inst.Provenance) → (fields : List (Offset × Ty)) → Bool →
      ResultPanicM (List (Value inst.Provenance) × ThreadExec M)
    | [], _, _ => pure ([], self)
    | _, [], _ => pure ([], self)
    | v :: vs, (_off, fty) :: fs, fn_entry => do
      let (v', self1) ← retagVal self env v fty fn_entry
      let (vs', self2) ← retagTupleFields self1 env vs fs fn_entry
      return (v' :: vs', self2)
  termination_by _ fields _ => (sizeOf fields, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  /-- Retag array elements left-to-right for `retagVal`. -/
  def retagArrayVals {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M) :
      (vals : List (Value inst.Provenance)) → (elem : Ty) → Bool →
      ResultPanicM (List (Value inst.Provenance) × ThreadExec M)
    | [], _, _ => pure ([], self)
    | v :: vs, elem, fn_entry => do
      let (v', self1) ← retagVal self env v elem fn_entry
      let (vs', self2) ← retagArrayVals self1 env vs elem fn_entry
      return (v' :: vs', self2)
  termination_by vals elem _ => (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

/-- Evaluate a single MIR-level `Statement` on `ThreadExec M` (`spec/lang/step/statements.md`). -/
def evalStatement {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (stmt : Statement) : NdResultM inst.Provenance (ThreadExec M) := do
  match stmt with
  | .Assign destination source =>
    let ((place, ty), self1) ← liftM (self.evalPlace env destination)
    let ((val, _), self2) ← liftM (self1.evalValue env source)
    liftM (self2.placeStore env place val ty)
  | .PlaceMention place =>
    let (_, self1) ← liftM (self.evalPlace env place)
    return self1
  | .SetDiscriminant destination value =>
    let ((place, ty), self1) ← liftM (self.evalPlace env destination)
    let .Enum variants _ _ _ _ := ty
      | liftM (specPanic "setting the discriminant type of a non-enum contradicts well-formedness")
    if !place.aligned then
      throwUb "setting the discriminant of a place based on a misaligned pointer"
    let some variant := variants.get value
      | liftM (specPanic s!"setting an invalid discriminant ({value})")
    let accessor : Offset → SpecList (AbstractByte inst.Provenance) → StateT (ThreadExec M) ResultPanicM Unit :=
      fun offset bytes => do
        let ex ← get
        let ptr ← StateT.lift (env.ptrOffsetInbounds ex.mem place.ptr.thin_pointer offset.bytes)
        let mem' ← StateT.lift (ex.mem.store ptr bytes Align.ONE .None)
        set { ex with mem := mem' }
    let ((), self2) ← liftM (StateT.run (encodeDiscriminant inst.T accessor variant.tagger) self1)
    return self2
  | .Validate place fn_entry =>
    let ((p, ty), self1) ← liftM (self.evalPlace env place)
    let (val0, self2) ← liftM (self1.placeLoad env p ty)
    let (val1, self3) ← liftM (self2.retagVal env val0 ty fn_entry)
    liftM (self3.placeStore env p val1 ty)
  | .Deinit place =>
    let ((p, ty), self1) ← liftM (self.evalPlace env place)
    if !p.aligned then
      throwUb "de-initializing a place based on a misaligned pointer"
    let lay ← liftM (ty.layout inst.T)
    let sz ← liftM (lay.expectSize "WF ensures deinits are sized")
    let mem' ← liftM (self1.mem.deinit p.ptr.thin_pointer sz Align.ONE)
    return { self1 with mem := mem' }
  | .StorageLive loc =>
    let ((), self1) ← self.mutateCurFrame fun frame mem => do
      let (frame', mem') ← frame.storageLive mem loc
      return ((), frame', mem')
    return self1
  | .StorageDead loc =>
    let ((), self1) ← self.mutateCurFrame fun frame mem => do
      let (frame', mem') ← liftM (frame.storageDead mem loc)
      return ((), frame', mem')
    return self1

end ThreadExec

namespace Machine

def placeStore {M : Type} [inst : Memory M] (self : Machine M)
    (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    ResultPanicM (Machine M) := do
  let mem' ← self.toGlobalEnv.placeStore self.mem place val ty
  return { self with mem := mem' }

def retagVal {M : Type} [inst : Memory M] (self : Machine M)
    (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool) :
    ResultPanicM (Value inst.Provenance × Machine M) := do
  let exec ← liftM self.extractActive
  let (v', exec') ← exec.retagVal self.toGlobalEnv val ty fn_entry
  return (v', self.applyThreadExec exec')

def evalStatement {M : Type} [inst : Memory M] (self : Machine M) (stmt : Statement) :
    NdResultM inst.Provenance (Machine M) := do
  let exec ← liftM self.extractActive
  let exec' ← exec.evalStatement self.toGlobalEnv stmt
  return self.applyThreadExec exec'

end Machine

end MiniRust
